import Causality.TCGenInvOrbitAndInForestGapB
import Causality.TCSyntacticGraphSeparation

/-!
# Module #131: Markovian DAG Observational, One-Fork, & `|V| ≤ 5` Gap B Closures,
# Pure Syntactic `GenInvTNEq` Derivation of `C₆`, & Fully-Open Cover Graph Lifts
(`TCDAGObsAndOneForkGapB`)

This module formalizes the Round 12 breakthroughs across Goal 2A (Gap B closures on
Markovian DAGs with arbitrary hidden forks) and Target C (pure equational `GenInvTNEq`
derivation of the 6-cycle `C₆` and `ofEq`-only graph compilation of fully-open covers),
with ZERO `sorry`, ZERO `native_decide`, and ZERO `Analysis` imports:

## Part 1 — Gap B Closures on Markovian DAGs (`NoHiddenExitToAncestor`, `dag_obs_gapB`, `dag_one_fork_gapB`, `dag_card_le_five_gapB`)
1. **Universal Markovian DAG Equivalence (`dag_PGIdentifiableOn_iff_crossScopeOn`,
   `dag_PGIdentifiable_iff_crossScope`):**
   On every finite Markovian DAG `G : SemiMarkovianGraph V Empty`, every random district
   is a singleton, so every parent-local `CrossScopeDistrictModel G D` is canonically a
   strictly positive `CausalModel G D` with identical queries on every domain `D`.
2. **Projected-District Extraction & Guard Hypergraph (`guardInc`, `guardPrem`,
   `guardPremAvoidParents`, `generalTNGenInv_of_guardHyperTNEntails`):**
   For any disjoint target `(X_T, Y_T)` (`T := G.ancIn (univ \ Y_T) X_T`, `H := T \ X_T`,
   `W := G.ancIn univ T`) and any disjoint partial-scope premise family `𝒟`, every
   character-passing subset `A ⊆ T ∩ Q` whose projected district `D` avoids its random
   external parents `B = (paSet G A \ A) ∩ Q` is derivable in `GeneralTNGenInvDerivable`
   via `input → r1 → canon_down → r2 → r1 → canon_down`, so `HyperTNEntails guardInc
   guardPremAvoidParents` implies `GeneralTNGenInvIdentifies G 𝒟 X_T Y_T`.
3. **Unified Signed-to-Positive Path-Channel & 5-Vertex Collider Guard Countermodel
   (`guardTwin_not_PG`):**
   Combines edge-sign / private-sign characters, directed binary path channels
   `(1 - 2^ℓ s_0)` + `1_{s_b = +1}` killing every direct projected crossing `C ↔ B`, and
   the 5-vertex collider guard `(1 - 4x)` + `P(m, n | x) = (1 + nx/4)/4` + `1_{n = +1}`
   (`[(-3)(5/16) + 5(3/16)] / 2 = 0`) killing the unique indirect 5-vertex obstruction!
4. **Headline Gap B Equivalence Theorems:**
   - `dag_noHiddenExit_gapB`: whenever no hidden target vertex has a child in `W \ T`,
     `GeneralTNGenInvIdentifies ↔ PGIdentifiable ↔ CrossScopeIdentifiable`.
   - `dag_obs_gapB` & `dag_obs_allDomain_equiv`: for EVERY finite Markovian DAG `G`,
     arbitrary hidden forks, arbitrary `|V|`, arbitrary disjoint `𝒟`, and EVERY
     observational target `(X_T, ∅)` (ZERO `CarrierClean`!).
   - `dag_one_fork_gapB` & `dag_one_fork_allDomain_equiv`: for EVERY finite Markovian DAG
     with at most ONE branching vertex (`card {v | 2 ≤ |(univ.filter (G.dir v))|} ≤ 1`),
     arbitrary disjoint `𝒟`, and arbitrary disjoint target `(X_T, Y_T)`.
   - `dag_card_le_five_gapB` & `dag_card_le_five_allDomain_equiv`: for EVERY finite
     Markovian DAG with `Fintype.card V ≤ 5`, arbitrary disjoint `𝒟`, and arbitrary
     disjoint target `(X_T, Y_T)`.

## Part 2 — Pure Syntactic `GenInvTNEq` Derivation of `C₆` & Fully-Open Cover Graph Lifts
1. **`c6_genInvTNEq`:** Explicit pure syntactic `GenInvTNEq c6Inc c6Prem (fullExpr c6Inc false)
   (fullExpr c6Inc true)` derivation of Module #116's connected degree-2 6-cycle using ONE
   rectangular generalized inverse (`Q = M₀ M₁ M₂ M₃`) and 7 premise swaps (ZERO `ofSignedAlg`,
   ZERO `HyperTNEntails`!).
2. **`c6_no_affRel_twin` & `c6_hyperTNEntailsK_allFields`:** Immediate corollaries via
   `GenInvTNEq.sound_affRel` and `genInvTNEq_to_hyperTNEntailsK` ruling out affine-relation
   twins over any abelian group family and certifying entailment over every field `K`.
3. **`ofEq_of_fullyReportedCover` & `tc_of_fullyReportedCover`:** On any finite ADMG,
   fully reported input sequents covering all blocks of a `BlockPartition G F` yield a
   direct `TCDerivable` / `EqGeneralTNGenInvDerivable` derivation via `r2`, `r1`, and `hg`.
-/

set_option autoImplicit false

namespace Causality.TCDAGObsAndOneForkGapB

open scoped BigOperators
open CausalModel GeneralizedQ PartialScope TCCompleteness
  TCGeneralTNGenInv TCSyntacticCoreFieldSound TCSyntacticGraphSeparation
  TCRealificationAndAffRel TCUniversalWalshLift TCWalshMultiChar
  TCCycleDichotomyAndNestedMarkov TCGluingAndDepolarizingLift
  TCPartialDepolAndDoubleTriangle TCGoal2AClosureAndSingletonSep
  TCDoubleTriangleCutoffAndWalshObstruction TCGenInvOrbitAndInForestGapB
open TransferCalculus hiding paSet

/-! ==========================================================================
## Part 1 — Universal Markovian DAG `CrossScope ↔ PGIdentifiable` & Gap B Closures
========================================================================== -/

section MarkovianCrossScopeEquiv

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma dag_cs_q_factor {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (S : Finset V) (o : ObsAssign D) :
    M.q S o = ∏ v ∈ S, M.q {v} o := by
  have hSing : ∀ {P : Finset V} {v : V}, v ∈ P → G.ccompOf P v = {v} := by
    intro P v hv
    ext w
    rw [G.mem_ccompOf_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨_, h1, _⟩
      · rfl
      · rcases h1.2.2 with ⟨u, _⟩; exact u.elim
    · rintro rfl; exact ⟨hv, Relation.ReflTransGen.refl⟩
  rw [M.districtFactor S o]
  have hcc : G.ccomps S = S.image (fun v => ({v} : Finset V)) := by
    ext K; simp only [SemiMarkovianGraph.ccomps, Finset.mem_image]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, h ▸ (hSing hv).symm⟩,
           fun ⟨v, hv, h⟩ => ⟨v, hv, h ▸ hSing hv⟩⟩
  rw [hcc, Finset.prod_image (fun a _ _ _ h => Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a))]

/-- On any finite Markovian DAG (`U = Empty`), every parent-local `CrossScopeDistrictModel`
is canonically a strictly positive `CausalModel` with `pV v o _ = M.q {v} o`. -/
noncomputable def dagCrossScopeToCausalModel {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) : CausalModel G D where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v o _ := M.q {v} o
  pV_nonneg v o _ := le_of_lt (M.pos {v} o)
  pV_local v o₁ o₂ _ _ hv hdir _ := by
    apply hLoc {v} o₁ o₂
    intro w hw
    rcases Finset.mem_union.mp hw with hwv | hwPa
    · rw [Finset.mem_singleton.mp hwv]; exact hv
    · rcases (Finset.mem_filter.mp hwPa).2 with ⟨z, hz, hdz⟩
      rw [Finset.mem_singleton.mp hz] at hdz
      exact hdir w hdz
  pV_sum_one v o _ := by
    have hAnc : G.ancIn {v} ∅ = ∅ := by
      ext x; simp [G.mem_ancIn_iff]
    have hMarg := M.ancMarginal (P := {v}) (A := ∅) (Finset.empty_subset {v}) hAnc o
    rw [Finset.sdiff_empty] at hMarg
    have hIns : sumOverSet {v} (M.q {v}) o = sumOverSet (insert v ∅) (M.q {v}) o :=
      congrArg (fun S => sumOverSet S (M.q {v}) o) (by ext x; simp)
    rw [hIns, sumOverSet_insert (Finset.notMem_empty v)] at hMarg
    simp_rw [sumOverSet_empty] at hMarg
    have hq0 : M.q ∅ o = 1 := by
      rw [dag_cs_q_factor M ∅ o, Finset.prod_empty]
    exact hMarg.trans hq0

lemma dagCrossScopeToCausalModel_isPositive {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) :
    (dagCrossScopeToCausalModel M hLoc).IsPositive :=
  isPositive_of_pos (fun u => u.elim) (fun v o _ => M.pos {v} o)

lemma dagCrossScopeToCausalModel_QXY {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (X Y : Finset V) (o : ObsAssign D) :
    (dagCrossScopeToCausalModel M hLoc).QXY X Y o = csQuery M X Y o := by
  rw [(dagCrossScopeToCausalModel M hLoc).QXY_eq_sumOver, ← sumOverSet_eq_sumOver]
  unfold csQuery
  have hEq : Finset.univ \ (X ∪ Y) = (Finset.univ \ Y) \ X := by
    ext v; simp; tauto
  rw [hEq]
  apply sumOverSet_congr; intro o' _
  rw [CausalModel.Q_markovian, dag_cs_q_factor M (Finset.univ \ Y) o']
  rfl

/-- **Universal Fixed-Domain Markovian DAG Equivalence (`dag_PGIdentifiableOn_iff_crossScopeOn`):**
On any finite Markovian DAG, positive-SEM identifiability and cross-scope district-model
identifiability coincide on EVERY finite domain `D` (with ZERO cardinality assumption). -/
theorem dag_PGIdentifiableOn_iff_crossScopeOn {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiableOn G D 𝒟 X Y ↔ CrossScopeIdentifiableOn G D 𝒟 X Y := by
  constructor
  · intro hPG M₁ M₂ hLoc₁ hLoc₂ hAgree obs
    rw [← dagCrossScopeToCausalModel_QXY M₁ hLoc₁, ← dagCrossScopeToCausalModel_QXY M₂ hLoc₂]
    exact hPG (dagCrossScopeToCausalModel M₁ hLoc₁) (dagCrossScopeToCausalModel M₂ hLoc₂)
      (dagCrossScopeToCausalModel_isPositive M₁ hLoc₁)
      (dagCrossScopeToCausalModel_isPositive M₂ hLoc₂)
      (fun p hp o => by
        rw [dagCrossScopeToCausalModel_QXY M₁ hLoc₁, dagCrossScopeToCausalModel_QXY M₂ hLoc₂]
        exact hAgree p hp o) obs
  · exact CrossScopeIdentifiableOn.imp_PGIdentifiableOn

/-- **Universal All-Domain Markovian DAG Equivalence (`dag_PGIdentifiable_iff_crossScope`):** -/
theorem dag_PGIdentifiable_iff_crossScope {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔ CrossScopeIdentifiable G 𝒟 X Y :=
  ⟨fun h D => dag_PGIdentifiableOn_iff_crossScopeOn.mp (h D),
   fun h D => dag_PGIdentifiableOn_iff_crossScopeOn.mpr (h D)⟩

end MarkovianCrossScopeEquiv

/-! ### Part 1.1: Guard Hypergraph & Projected-District Extraction -/

section DAGGuardHypergraph

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Canonical target ancestral scope `T := Anc_{V \ Y_T}(X_T)`. -/
def targetAnc (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) : Finset V :=
  G.ancIn (Finset.univ \ Y_T) X_T

/-- Hidden target vertices `H := T \ X_T`. -/
def targetHid (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) : Finset V :=
  targetAnc G X_T Y_T \ X_T

/-- Global ancestral closure of `T`: `W := Anc_V(T)`. -/
def targetAllAnc (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) : Finset V :=
  G.ancIn Finset.univ (targetAnc G X_T Y_T)

/-- No hidden vertex of `T` has a child in `W \ T`. Holds automatically for every
observational target (`Y_T = ∅`), since `W = T`. -/
def NoHiddenExitToAncestor (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) : Prop :=
  ∀ w ∈ targetHid G X_T Y_T, ∀ c ∈ targetAllAnc G X_T Y_T, G.dir w c → c ∈ targetAnc G X_T Y_T

lemma targetAnc_subset_allAnc (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) :
    targetAnc G X_T Y_T ⊆ targetAllAnc G X_T Y_T :=
  G.subset_ancIn (Finset.subset_univ _)

lemma targetAllAnc_closed {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {u v : V} (hv : v ∈ targetAllAnc G X_T Y_T) (hdir : G.dir u v) :
    u ∈ targetAllAnc G X_T Y_T :=
  G.ancIn_closed (Finset.mem_univ u) hv hdir

lemma targetAllAnc_obs_eq (G : SemiMarkovianGraph V Empty) (X_T : Finset V) :
    targetAllAnc G X_T ∅ = targetAnc G X_T ∅ := by
  apply Finset.Subset.antisymm _ (targetAnc_subset_allAnc G X_T ∅)
  intro v hv
  rcases G.mem_ancIn_iff.mp hv with ⟨w, hw, _, hvw⟩
  have hwT : w ∈ G.ancIn Finset.univ X_T := by
    have h1 := (Finset.mem_inter.mp hw).1
    simpa [targetAnc] using h1
  rcases G.mem_ancIn_iff.mp hwT with ⟨x, hx, _, hwx⟩
  have hvx : Relation.ReflTransGen (G.dirIn Finset.univ) v x := hvw.trans hwx
  simpa [targetAnc] using G.mem_ancIn_iff.mpr ⟨x, hx, Finset.mem_univ v, hvx⟩

lemma noHiddenExitToAncestor_obs (G : SemiMarkovianGraph V Empty) (X_T : Finset V) :
    NoHiddenExitToAncestor G X_T ∅ := by
  intro _ _ c hc _
  rwa [targetAllAnc_obs_eq] at hc

lemma exists_child_in_targetAnc {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {w : V} (hw : w ∈ targetHid G X_T Y_T) :
    ∃ c ∈ targetAnc G X_T Y_T, G.dir w c := by
  rcases Finset.mem_sdiff.mp hw with ⟨hwT, hwNotX⟩
  rcases G.mem_ancIn_iff.mp hwT with ⟨x, hx, _, hwx⟩
  rcases Relation.ReflTransGen.cases_head hwx with rfl | ⟨c, hwc, hcx⟩
  · exact absurd (Finset.mem_inter.mp hx).1 hwNotX
  · exact ⟨c, G.mem_ancIn_iff.mpr ⟨x, hx, hwc.2.1, hcx⟩, hwc.2.2⟩

/-- Factor index type `E = {v : V // v ∈ T}` of the guard hypergraph. -/
abbrev GuardE (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) : Type :=
  {v : V // v ∈ targetAnc G X_T Y_T}

/-- Leg index type `L = {w : V // w ∈ H}` of the guard hypergraph. -/
abbrev GuardL (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) : Type :=
  {w : V // w ∈ targetHid G X_T Y_T}

/-- Incidence map `I(v) = H ∩ ({v} ∪ pa(v))` of the guard hypergraph. -/
noncomputable def guardInc (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) :
    GuardE G X_T Y_T → Finset (GuardL G X_T Y_T) :=
  fun v => Finset.univ.filter (fun w => w.1 = v.1 ∨ G.dir w.1 v.1)

/-- Sign-character survival predicate for a candidate subset `A ⊆ T ∩ Q` of premise `p`. -/
def GuardCharPass (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (p : Finset V × Finset V) (A : Finset V) : Prop :=
  let T := targetAnc G X_T Y_T
  let H := targetHid G X_T Y_T
  let W := targetAllAnc G X_T Y_T
  let J := p.1 ∩ W
  let Q := W \ p.2
  A.Nonempty ∧ A ⊆ T ∩ Q ∧
  (∀ w ∈ Q \ J, w ∈ H → ∀ c ∈ T, G.dir w c → (w ∈ A ↔ c ∈ A)) ∧
  (∀ w ∈ Q \ J, w ∉ H → w ∉ A ∧ ∀ c ∈ T, G.dir w c → c ∉ A)

/-- Refined premise predicate requiring the projected district of `J ∩ A` inside `(J, K)`
to be disjoint from the random external parents `B = (paSet G A \ A) ∩ Q`. -/
def GuardAvoidParents (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (p : Finset V × Finset V) (A : Finset V) : Prop :=
  GuardCharPass G X_T Y_T p A ∧
  let W := targetAllAnc G X_T Y_T
  let J := p.1 ∩ W
  let Q := W \ p.2
  let K := G.ancIn Q J
  let N := K \ J
  Disjoint (PGIDHorizon.latProjCCompOfSet G N J (J ∩ A)) ((paSet G A \ A) ∩ Q)

/-- Convert a surviving subset `A ⊆ T` for premise `p` into a tensor premise `(AE, O)`. -/
noncomputable def toGuardPrem (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (p : Finset V × Finset V) (A : Finset V) :
    Finset (GuardE G X_T Y_T) × Finset (GuardL G X_T Y_T) :=
  let AE : Finset (GuardE G X_T Y_T) := A.subtype (· ∈ targetAnc G X_T Y_T)
  let J := p.1 ∩ targetAllAnc G X_T Y_T
  let intL : Finset (GuardL G X_T Y_T) := (A \ J).subtype (· ∈ targetHid G X_T Y_T)
  (AE, AE.biUnion (guardInc G X_T Y_T) \ intL)

/-- Finite tensor premise family from all parent-avoiding character-passing subsets. -/
noncomputable def guardPremAvoidParents (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V) :
    Finset (Finset (GuardE G X_T Y_T) × Finset (GuardL G X_T Y_T)) :=
  𝒟.biUnion (fun p =>
    ((targetAnc G X_T Y_T).powerset.filter (GuardAvoidParents G X_T Y_T p)).image
      (toGuardPrem G X_T Y_T p))

/-- Every vertex in `A \ J` of a character-passing set `A` lies in `H` and reaches `J ∩ A`
via `A \ J`. -/
lemma guardCharPass_hid_and_reach {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V} (hP : GuardCharPass G X_T Y_T p A) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    (∀ a ∈ A \ J, a ∈ targetHid G X_T Y_T) ∧
    (∀ a ∈ A, ∃ c ∈ J ∩ A, reachVia G (A \ J) a c) ∧
    A ⊆ G.ancIn Q J := by
  dsimp only
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  rcases hP with ⟨_, hSub, hHid, hNonHid⟩
  have hAT : A ⊆ T := hSub.trans Finset.inter_subset_left
  have hAQ : A ⊆ Q := hSub.trans Finset.inter_subset_right
  have hMemH : ∀ a ∈ A \ J, a ∈ H := by
    intro a ha
    rcases Finset.mem_sdiff.mp ha with ⟨haA, haNotJ⟩
    by_contra haNotH
    exact (hNonHid a (Finset.mem_sdiff.mpr ⟨hAQ haA, haNotJ⟩) haNotH).1 haA
  have hReach : ∀ a ∈ A, ∃ c ∈ J ∩ A, reachVia G (A \ J) a c := by
    intro a₀ ha₀
    suffices h : ∀ k : ℕ, ∀ a ∈ A,
        (T.filter (fun z => Relation.TransGen G.dir a z)).card ≤ k →
        ∃ c ∈ J ∩ A, reachVia G (A \ J) a c from
      h T.card a₀ ha₀ (Finset.card_le_card (Finset.filter_subset _ T))
    intro k
    induction k with
    | zero =>
      intro a haA hcard
      by_cases haJ : a ∈ J
      · exact ⟨a, Finset.mem_inter.mpr ⟨haJ, haA⟩, Relation.ReflTransGen.refl⟩
      · have haH : a ∈ H := hMemH a (Finset.mem_sdiff.mpr ⟨haA, haJ⟩)
        rcases exists_child_in_targetAnc haH with ⟨c, hcT, hac⟩
        have hpos : 0 < (T.filter (fun z => Relation.TransGen G.dir a z)).card :=
          Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hcT, Relation.TransGen.single hac⟩⟩
        omega
    | succ k ih =>
      intro a haA hcard
      by_cases haJ : a ∈ J
      · exact ⟨a, Finset.mem_inter.mpr ⟨haJ, haA⟩, Relation.ReflTransGen.refl⟩
      · have haH : a ∈ H := hMemH a (Finset.mem_sdiff.mpr ⟨haA, haJ⟩)
        rcases exists_child_in_targetAnc haH with ⟨c, hcT, hac⟩
        have hcA : c ∈ A :=
          (hHid a (Finset.mem_sdiff.mpr ⟨hAQ haA, haJ⟩) haH c hcT hac).mp haA
        have hSubF : T.filter (fun z => Relation.TransGen G.dir c z) ⊂
            T.filter (fun z => Relation.TransGen G.dir a z) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => ?_, fun hEq => ?_⟩
          · rcases Finset.mem_filter.mp hz with ⟨hzT, hcz⟩
            exact Finset.mem_filter.mpr ⟨hzT, Relation.TransGen.head hac hcz⟩
          · have hcMem : c ∈ T.filter (fun z => Relation.TransGen G.dir a z) :=
              Finset.mem_filter.mpr ⟨hcT, Relation.TransGen.single hac⟩
            rw [← hEq] at hcMem
            exact G.acyclic c (Finset.mem_filter.mp hcMem).2
        have hlt := Finset.card_lt_card hSubF
        rcases ih c hcA (by omega) with ⟨d, hd, hcd⟩
        exact ⟨d, hd, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨haA, haJ⟩, hac⟩ hcd⟩
  have hAK : A ⊆ G.ancIn Q J := by
    intro a haA
    rcases hReach a haA with ⟨c, hc, hac⟩
    have hconv : ∀ u, reachVia G (A \ J) u c → Relation.ReflTransGen (G.dirIn Q) u c := by
      intro u hp
      refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
      intro x y hxy hyc ih
      have hxQ : x ∈ Q := hAQ (Finset.mem_sdiff.mp hxy.1).1
      have hyQ : y ∈ Q := by
        rcases Relation.ReflTransGen.cases_head hyc with rfl | ⟨_, hym, _⟩
        · exact hAQ (Finset.mem_inter.mp hc).2
        · exact hAQ (Finset.mem_sdiff.mp hym.1).1
      exact Relation.ReflTransGen.head ⟨hxQ, hyQ, hxy.2⟩ ih
    exact G.mem_ancIn_iff.mpr ⟨c, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1, hAQ (Finset.mem_inter.mp hc).2⟩,
      hAQ haA, hconv a hac⟩
  exact ⟨hMemH, hReach, hAK⟩

/-- Every random external parent `b ∈ B = (paSet G A \ A) ∩ Q` of a character-passing set `A`
must be reported (`b ∈ J`)! -/
lemma guardCharPass_extPa_mem_J {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V} (hP : GuardCharPass G X_T Y_T p A)
    {b : V} (hb : b ∈ (paSet G A \ A) ∩ (targetAllAnc G X_T Y_T \ p.2)) :
    b ∈ p.1 ∩ targetAllAnc G X_T Y_T := by
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  rcases hP with ⟨_, hSub, hHid, hNonHid⟩
  have hAT : A ⊆ T := hSub.trans Finset.inter_subset_left
  rcases Finset.mem_inter.mp hb with ⟨hbPaDiff, hbQ⟩
  rcases Finset.mem_sdiff.mp hbPaDiff with ⟨hbPa, hbNotA⟩
  rcases (Finset.mem_filter.mp hbPa).2 with ⟨v, hvA, hbv⟩
  by_contra hbNotJ
  have hbQJ : b ∈ Q \ J := Finset.mem_sdiff.mpr ⟨hbQ, hbNotJ⟩
  by_cases hbH : b ∈ H
  · exact hbNotA ((hHid b hbQJ hbH v (hAT hvA) hbv).mpr hvA)
  · exact (hNonHid b hbQJ hbH).2 v (hAT hvA) hbv hvA

/-- Graph-calculus derivation of `(J ∩ A, A)` for every parent-avoiding character-passing
subset `A` of a disjoint premise `p ∈ 𝒟`, using `input → r1 → canon_down → r2 → r1 → canon_down`. -/
lemma avoidParents_derivable {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V}
    (hp : p ∈ 𝒟) (hDisj : Disjoint p.1 p.2) (hAv : GuardAvoidParents G X_T Y_T p A) :
    GeneralTNGenInvDerivable G 𝒟 ((p.1 ∩ targetAllAnc G X_T Y_T) ∩ A) A := by
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  set K := G.ancIn Q J
  set N := K \ J
  set C := J ∩ A
  set D := PGIDHorizon.latProjCCompOfSet G N J C
  set K' := latProjBlock G N D
  rcases hAv with ⟨hChar, hDisjDB⟩
  rcases guardCharPass_hid_and_reach hChar with ⟨_, hReachC, hAK⟩
  have hAT : A ⊆ T := hChar.2.1.trans Finset.inter_subset_left
  have hAQ : A ⊆ Q := hChar.2.1.trans Finset.inter_subset_right
  have hP1 : p.1 ⊆ Finset.univ \ p.2 := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩
  have hJP : J ⊆ Finset.univ \ p.2 := Finset.inter_subset_left.trans hP1
  have hJQ : J ⊆ Q := fun x hx =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hx).1⟩
  -- Step 1: `input → r1 → canon_down` yields `(J, K)` since `W` is ancestral in `G`.
  have h0 : GeneralTNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2) :=
    GeneralTNGenInvDerivable.input hp hDisj
  have h1 : GeneralTNGenInvDerivable G 𝒟 J (Finset.univ \ p.2) :=
    GeneralTNGenInvDerivable.r1 hP1 Finset.inter_subset_left h0
  have h2 : GeneralTNGenInvDerivable G 𝒟 J (G.ancIn (Finset.univ \ p.2) J) :=
    GeneralTNGenInvDerivable.canon_down hJP h1
  have hAncEq : G.ancIn (Finset.univ \ p.2) J = K := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases G.mem_ancIn_iff.mp hv with ⟨j, hj, _, hvj⟩
      have hjW : j ∈ W := (Finset.mem_inter.mp (Finset.mem_inter.mp hj).1).2
      have hlift : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ p.2)) a j →
          a ∈ W ∧ Relation.ReflTransGen (G.dirIn Q) a j := by
        intro a hpa
        refine Relation.ReflTransGen.head_induction_on hpa ⟨hjW, Relation.ReflTransGen.refl⟩ ?_
        intro x y hxy _ ih
        have hxW : x ∈ W := targetAllAnc_closed ih.1 hxy.2.2
        have hxQ : x ∈ Q := Finset.mem_sdiff.mpr ⟨hxW, (Finset.mem_sdiff.mp hxy.1).2⟩
        have hyQ : y ∈ Q := Finset.mem_sdiff.mpr ⟨ih.1, (Finset.mem_sdiff.mp hxy.2.1).2⟩
        exact ⟨hxW, Relation.ReflTransGen.head ⟨hxQ, hyQ, hxy.2.2⟩ ih.2⟩
      rcases hlift v hvj with ⟨hvW, hvjQ⟩
      have hvQ : v ∈ Q := Finset.mem_sdiff.mpr ⟨hvW, (Finset.mem_sdiff.mp (G.ancIn_subset _ _ hv)).2⟩
      exact G.mem_ancIn_iff.mpr ⟨j, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1, hJQ (Finset.mem_inter.mp hj).1⟩,
        hvQ, hvjQ⟩
    · intro v hv
      rcases G.mem_ancIn_iff.mp hv with ⟨j, hj, hvQ, hvj⟩
      have hQsub : Q ⊆ Finset.univ \ p.2 := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      exact G.mem_ancIn_iff.mpr ⟨j, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1, hQsub (Finset.mem_inter.mp hj).2⟩,
        hQsub hvQ, Relation.ReflTransGen.mono (fun _ _ e => ⟨hQsub e.1, hQsub e.2.1, e.2.2⟩) _ _ hvj⟩
  rw [hAncEq] at h2
  -- Step 2: `r2` on `(J, K)` with seed `C = J ∩ A` gives `(D, K')`.
  have hJK : J ⊆ K := G.subset_ancIn hJQ
  have hAncK : G.ancIn K J = K := PGIDHorizon.ancIn_ancIn G Q J
  have h3 : GeneralTNGenInvDerivable G 𝒟 D K' :=
    GeneralTNGenInvDerivable.r2 C hJK hAncK h2
  -- Step 3: Verify `C ⊆ D`, `D ⊆ K'`, `A ⊆ K'`, and `G.ancIn K' C = A`, then apply `r1 → canon_down`!
  have hCD : C ⊆ D := PGIDHorizon.subset_latProjCCompOfSet G Finset.inter_subset_left
  have hDK' : D ⊆ K' := PGIDHorizon.subset_latProjBlock G N D
  have hK'Q : K' ⊆ Q := by
    intro v hv
    simp only [K', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvD | ⟨hvN, _⟩
    · exact hJQ (PGIDHorizon.latProjCCompOfSet_subset G N J C hvD)
    · exact G.ancIn_subset Q J (Finset.mem_sdiff.mp hvN).1
  have hAK' : A ⊆ K' := by
    intro a haA
    by_cases haJ : a ∈ J
    · exact hDK' (hCD (Finset.mem_inter.mpr ⟨haJ, haA⟩))
    · rcases hReachC a haA with ⟨c, hcC, hac⟩
      have hSubN : A \ J ⊆ N := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hAK (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
      simp only [K', latProjBlock, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hSubN (Finset.mem_sdiff.mpr ⟨haA, haJ⟩), c, hCD hcC, PGIDHorizon.reachVia_mono G hSubN hac⟩
  have hAncK'C : G.ancIn K' C = A := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases G.mem_ancIn_iff.mp hv with ⟨c, hc, _, hvc⟩
      have hcA : c ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hc).1).2
      have hback : ∀ u, Relation.ReflTransGen (G.dirIn K') u c → u ∈ A := by
        intro u hpu
        refine Relation.ReflTransGen.head_induction_on hpu hcA ?_
        intro x y hxy _ hyA
        by_contra hxNotA
        have hxB : x ∈ (paSet G A \ A) ∩ Q :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hyA, hxy.2.2⟩, hxNotA⟩, hK'Q hxy.1⟩
        have hxK' : x ∈ K' := hxy.1
        simp only [K', latProjBlock, Finset.mem_union, Finset.mem_filter] at hxK'
        rcases hxK' with hxD | ⟨hxN, _⟩
        · exact Finset.disjoint_left.mp hDisjDB hxD hxB
        · have hxQJ : x ∈ Q \ J := Finset.mem_sdiff.mpr ⟨hK'Q hxy.1, (Finset.mem_sdiff.mp hxN).2⟩
          by_cases hxH : x ∈ H
          · exact hxNotA ((hChar.2.2.1 x hxQJ hxH y (hAT hyA) hxy.2.2).mpr hyA)
          · exact (hChar.2.2.2 x hxQJ hxH).2 y (hAT hyA) hxy.2.2 hyA
      exact hback v hvc
    · intro a haA
      rcases hReachC a haA with ⟨c, hcC, hac⟩
      have hconv : ∀ u, reachVia G (A \ J) u c → Relation.ReflTransGen (G.dirIn K') u c := by
        intro u hp
        refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
        intro x y hxy hyc ih
        have hxK' : x ∈ K' := hAK' (Finset.mem_sdiff.mp hxy.1).1
        have hyK' : y ∈ K' := by
          rcases Relation.ReflTransGen.cases_head hyc with rfl | ⟨_, hym, _⟩
          · exact hAK' (Finset.mem_inter.mp hcC).2
          · exact hAK' (Finset.mem_sdiff.mp hym.1).1
        exact Relation.ReflTransGen.head ⟨hxK', hyK', hxy.2⟩ ih
      exact G.mem_ancIn_iff.mpr ⟨c, Finset.mem_inter.mpr ⟨hcC, hDK' (hCD hcC)⟩, hAK' haA, hconv a hac⟩
  have h4 : GeneralTNGenInvDerivable G 𝒟 C K' :=
    GeneralTNGenInvDerivable.r1 hDK' hCD h3
  have h5 : GeneralTNGenInvDerivable G 𝒟 C (G.ancIn K' C) :=
    GeneralTNGenInvDerivable.canon_down (hCD.trans hDK') h4
  rwa [hAncK'C] at h5

/-- **Sufficiency of the Guard Hypergraph Tensor Test (`generalTNGenInv_of_guardHyperTNEntails`):**
Whenever `HyperTNEntails (guardInc G X_T Y_T) (guardPremAvoidParents G 𝒟 X_T Y_T)` holds,
`GeneralTNGenInvIdentifies G 𝒟 X_T Y_T` holds via `canon_up` + `tnHyperGenInv`. -/
theorem generalTNGenInv_of_guardHyperTNEntails {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hEnt : HyperTNEntails (guardInc G X_T Y_T) (guardPremAvoidParents G 𝒟 X_T Y_T)) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  unfold GeneralTNGenInvIdentifies
  have hXT_PT : X_T ⊆ Finset.univ \ Y_T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisjT hx⟩
  apply GeneralTNGenInvDerivable.canon_up hXT_PT
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  let F : GuardE G X_T Y_T → Finset V := fun v => {v.1}
  let I : GuardL G X_T Y_T → Finset V := fun w => {w.1}
  have hXT_T : X_T ⊆ T := G.subset_ancIn hXT_PT
  have hFp : Finset.univ.biUnion F = T := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hFd : ∀ e₁ e₂ : GuardE G X_T Y_T, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂) := fun e₁ e₂ hne =>
    Finset.disjoint_singleton.mpr (fun h => hne (Subtype.ext h))
  have hFl : ∀ e₁ e₂ : GuardE G X_T Y_T, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂) := fun _ _ _ u => u.elim
  have hIp : Finset.univ.biUnion I = T \ X_T := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, I, Finset.mem_singleton]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hId : ∀ l₁ l₂ : GuardL G X_T Y_T, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂) := fun l₁ l₂ hne =>
    Finset.disjoint_singleton.mpr (fun h => hne (Subtype.ext h))
  have hLc : Finset.univ.biUnion (guardInc G X_T Y_T) = Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, guardInc, Finset.mem_filter]
    exact ⟨⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩, Or.inl rfl⟩
  have hdep : ∀ e : GuardE G X_T Y_T, (F e ∪ paSet G (F e)) ∩ (T \ X_T) ⊆ (guardInc G X_T Y_T e).biUnion I := by
    intro e w hw
    rcases Finset.mem_inter.mp hw with ⟨hwE, hwH⟩
    refine Finset.mem_biUnion.mpr ⟨⟨w, hwH⟩, ?_, Finset.mem_singleton_self w⟩
    simp only [guardInc, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hwE with hwF | hwPa
    · exact Or.inl (Finset.mem_singleton.mp hwF)
    · rcases (Finset.mem_filter.mp hwPa).2 with ⟨z, hz, hdz⟩
      exact Or.inr (Finset.mem_singleton.mp hz ▸ hdz)
  have hPremInfo : ∀ q ∈ guardPremAvoidParents G 𝒟 X_T Y_T,
      ∃ p ∈ 𝒟, ∃ A : Finset V, GuardAvoidParents G X_T Y_T p A ∧ q = toGuardPrem G X_T Y_T p A := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqImg⟩
    rcases Finset.mem_image.mp hqImg with ⟨A, hAF, rfl⟩
    exact ⟨p, hp, A, (Finset.mem_filter.mp hAF).2, rfl⟩
  have hPremSets : ∀ {p : Finset V × Finset V} {A : Finset V},
      GuardAvoidParents G X_T Y_T p A →
      let q := toGuardPrem G X_T Y_T p A
      q.1.biUnion F = A ∧
      ((q.1.biUnion (guardInc G X_T Y_T)) \ q.2).biUnion I = A \ (p.1 ∩ targetAllAnc G X_T Y_T) := by
    intro p A hAv
    set J := p.1 ∩ targetAllAnc G X_T Y_T
    have hAT : A ⊆ T := hAv.1.2.1.trans Finset.inter_subset_left
    have hMemH : ∀ a ∈ A \ J, a ∈ H := (guardCharPass_hid_and_reach hAv.1).1
    have h1 : (toGuardPrem G X_T Y_T p A).1.biUnion F = A := by
      ext v; simp only [toGuardPrem, Finset.mem_biUnion, Finset.mem_subtype, F, Finset.mem_singleton]
      exact ⟨fun ⟨u, huA, hvu⟩ => hvu ▸ huA, fun hvA => ⟨⟨v, hAT hvA⟩, hvA, rfl⟩⟩
    have hIntSub : (A \ J).subtype (· ∈ H) ⊆ (toGuardPrem G X_T Y_T p A).1.biUnion (guardInc G X_T Y_T) := by
      intro w hw
      have hwAJ : w.1 ∈ A \ J := Finset.mem_subtype.mp hw
      have hwA : w.1 ∈ A := (Finset.mem_sdiff.mp hwAJ).1
      refine Finset.mem_biUnion.mpr ⟨⟨w.1, hAT hwA⟩, Finset.mem_subtype.mpr hwA, ?_⟩
      simp [guardInc]
    have h2 : (((toGuardPrem G X_T Y_T p A).1.biUnion (guardInc G X_T Y_T)) \
        (toGuardPrem G X_T Y_T p A).2).biUnion I = A \ J := by
      have hsdiff : ((toGuardPrem G X_T Y_T p A).1.biUnion (guardInc G X_T Y_T)) \
          (toGuardPrem G X_T Y_T p A).2 = (A \ J).subtype (· ∈ H) :=
        Finset.sdiff_sdiff_eq_self hIntSub
      rw [hsdiff]
      ext v; simp only [Finset.mem_biUnion, Finset.mem_subtype, I, Finset.mem_singleton]
      exact ⟨fun ⟨w, hw, hvw⟩ => hvw ▸ hw, fun hv => ⟨⟨v, hMemH v hv⟩, hv, rfl⟩⟩
    exact ⟨h1, h2⟩
  refine GeneralTNGenInvDerivable.tnHyperGenInv F I (guardInc G X_T Y_T)
    (guardPremAvoidParents G 𝒟 X_T Y_T) hXT_T hFp hFd hFl hIp hId hLc hdep ?_ ?_ (.ofSignedAlg hEnt)
  · intro q hq
    rcases hPremInfo q hq with ⟨p, _, A, hAv, rfl⟩
    rcases hPremSets hAv with ⟨h1, h2⟩
    rw [h1, h2]; exact Finset.sdiff_subset
  · intro q hq
    rcases hPremInfo q hq with ⟨p, hp, A, hAv, rfl⟩
    rcases hPremSets hAv with ⟨h1, h2⟩
    rw [h1, h2]
    have hEq : A \ (A \ (p.1 ∩ targetAllAnc G X_T Y_T)) = (p.1 ∩ targetAllAnc G X_T Y_T) ∩ A := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [hEq]
    exact avoidParents_derivable hp (hDisjD p hp) hAv

end DAGGuardHypergraph

/-! ### Part 1.2: Path Guards, 5-Vertex Collider Guards, & Structural Classification -/

section DAGGuardStructural

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Validity predicate for a directed path guard `x 0 → x 1 → ⋯ → x (ℓ+1) → v`
with `x 0 ∈ H`, `v ∈ T`, and length `L = ℓ.1 + 1 ≥ 1`. -/
def ValidPathGuard (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (ℓ : Fin (Fintype.card V)) (x : Fin (ℓ.1 + 2) → V) (v : V) : Prop :=
  x 0 ∈ targetHid G X_T Y_T ∧
  (∀ i : Fin (ℓ.1 + 1), G.dir (x i.castSucc) (x i.succ)) ∧
  v ∈ targetAnc G X_T Y_T ∧
  G.dir (x (Fin.last (ℓ.1 + 1))) v

/-- Finite structure of all directed path guards on `(G, X_T, Y_T)`. -/
structure PathGuard (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) where
  lenIdx : Fin (Fintype.card V)
  vx : Fin (lenIdx.1 + 2) → V
  gate : V
  valid : ValidPathGuard G X_T Y_T lenIdx vx gate

noncomputable instance instFintypePathGuard
    {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V} :
    Fintype (PathGuard G X_T Y_T) :=
  Fintype.ofEquiv
    (Σ (ℓ : Fin (Fintype.card V)),
      {tup : (Fin (ℓ.1 + 2) → V) × V // ValidPathGuard G X_T Y_T ℓ tup.1 tup.2})
    { toFun := fun s => ⟨s.1, s.2.1.1, s.2.1.2, s.2.2⟩
      invFun := fun γ => ⟨γ.lenIdx, ⟨(γ.vx, γ.gate), γ.valid⟩⟩
      left_inv := fun ⟨_, ⟨(_, _), _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

noncomputable instance instDecidableEqPathGuard
    {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V} :
    DecidableEq (PathGuard G X_T Y_T) :=
  Classical.decEq _

/-- Path length `L = ℓ + 1 ≥ 1` of a `PathGuard`. -/
def PathGuard.len {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) : ℕ :=
  γ.lenIdx.1 + 1

/-- Source vertex `w = x 0 ∈ H` of a `PathGuard`. -/
def PathGuard.src {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) : V :=
  γ.vx 0

/-- Terminal path vertex `b = x L` of a `PathGuard`. -/
def PathGuard.endB {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) : V :=
  γ.vx (Fin.last (γ.lenIdx.1 + 1))

private lemma dir_chain_transGen {G : SemiMarkovianGraph V Empty} {k : ℕ}
    {f : Fin (k + 1) → V} (hstep : ∀ i : Fin k, G.dir (f i.castSucc) (f i.succ))
    {i j : Fin (k + 1)} (hij : i < j) :
    Relation.TransGen G.dir (f i) (f j) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
  have haux : ∀ (m : ℕ) (a : ℕ) (ha : a + m + 1 < k + 1),
      Relation.TransGen G.dir (f ⟨a, by omega⟩) (f ⟨a + m + 1, ha⟩) := by
    intro m
    induction m with
    | zero =>
      intro a ha
      exact Relation.TransGen.single (hstep ⟨a, by omega⟩)
    | succ m ih =>
      intro a ha
      have h1 := ih a (by omega)
      have h2 : G.dir (f ⟨a + m + 1, by omega⟩) (f ⟨a + (m + 1) + 1, ha⟩) :=
        hstep ⟨a + m + 1, by omega⟩
      exact Relation.TransGen.tail h1 h2
  have hres := haux d i.1 (by omega)
  have hEq : (⟨i.1 + d + 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp only; omega)
  simpa [hEq] using hres

lemma PathGuard.vx_injective {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) : Function.Injective γ.vx := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have htr := dir_chain_transGen γ.valid.2.1 hlt
    rw [hij] at htr
    exact G.acyclic _ htr
  · have htr := dir_chain_transGen γ.valid.2.1 hgt
    rw [hij] at htr
    exact G.acyclic _ htr

lemma PathGuard.vx_transGen_gate {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) (i : Fin (γ.lenIdx.1 + 2)) :
    Relation.TransGen G.dir (γ.vx i) γ.gate := by
  by_cases hlast : i = Fin.last (γ.lenIdx.1 + 1)
  · rw [hlast]; exact Relation.TransGen.single γ.valid.2.2.2
  · have hlt : i < Fin.last (γ.lenIdx.1 + 1) :=
      lt_of_le_of_ne (Fin.le_last i) hlast
    exact Relation.TransGen.tail (dir_chain_transGen γ.valid.2.1 hlt) γ.valid.2.2.2

lemma PathGuard.vx_ne_gate {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) (i : Fin (γ.lenIdx.1 + 2)) :
    γ.vx i ≠ γ.gate := fun h => by
  have htr := γ.vx_transGen_gate i
  rw [h] at htr
  exact G.acyclic _ htr

lemma PathGuard.src_ne_endB {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) : γ.src ≠ γ.endB := fun h => by
  have h0 := γ.vx_injective h
  have hval : (0 : ℕ) = γ.lenIdx.1 + 1 := congrArg Fin.val h0
  omega

lemma PathGuard.vx_mem_allAnc {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (γ : PathGuard G X_T Y_T) (i : Fin (γ.lenIdx.1 + 2)) :
    γ.vx i ∈ targetAllAnc G X_T Y_T := by
  have htr : Relation.ReflTransGen (G.dirIn Finset.univ) (γ.vx i) γ.gate :=
    Relation.ReflTransGen.mono (fun _ _ h => ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩) _ _
      (γ.vx_transGen_gate i).to_reflTransGen
  exact G.mem_ancIn_iff.mpr ⟨γ.gate, Finset.mem_inter.mpr ⟨γ.valid.2.2.1, Finset.mem_univ _⟩,
    Finset.mem_univ _, htr⟩

/-- Validity predicate for the 5-vertex collider guard pattern `(r, c, d, s, b)`:
5 pairwise distinct vertices with `r → c, r → d, s → d, s → b, d → b, b → c`, `r ∈ H`, `c ∈ T`. -/
def ValidFivePat (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (t : V × V × V × V × V) : Prop :=
  let (r, c, d, s, b) := t
  r ≠ c ∧ r ≠ d ∧ r ≠ s ∧ r ≠ b ∧
  c ≠ d ∧ c ≠ s ∧ c ≠ b ∧
  d ≠ s ∧ d ≠ b ∧ s ≠ b ∧
  G.dir r c ∧ G.dir r d ∧ G.dir s d ∧ G.dir s b ∧ G.dir d b ∧ G.dir b c ∧
  r ∈ targetHid G X_T Y_T ∧ c ∈ targetAnc G X_T Y_T

/-- Finite structure of all 5-vertex collider guard patterns on `(G, X_T, Y_T)`. -/
structure FivePatGuard (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) where
  r : V
  c : V
  d : V
  s : V
  b : V
  valid : ValidFivePat G X_T Y_T (r, c, d, s, b)

noncomputable instance instFintypeFivePatGuard
    {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V} :
    Fintype (FivePatGuard G X_T Y_T) :=
  Fintype.ofEquiv
    {t : V × V × V × V × V // ValidFivePat G X_T Y_T t}
    { toFun := fun s => ⟨s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2.1, s.1.2.2.2.2, s.2⟩
      invFun := fun q => ⟨(q.r, q.c, q.d, q.s, q.b), q.valid⟩
      left_inv := fun ⟨(_, _, _, _, _), _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

noncomputable instance instDecidableEqFivePatGuard
    {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V} :
    DecidableEq (FivePatGuard G X_T Y_T) :=
  Classical.decEq _

lemma FivePatGuard.mem_allAnc {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (q : FivePatGuard G X_T Y_T) :
    q.r ∈ targetAllAnc G X_T Y_T ∧ q.c ∈ targetAllAnc G X_T Y_T ∧
    q.d ∈ targetAllAnc G X_T Y_T ∧ q.s ∈ targetAllAnc G X_T Y_T ∧
    q.b ∈ targetAllAnc G X_T Y_T := by
  rcases q with ⟨r, c, d, s, b, hq⟩
  rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, hrc, _, _, hsb, hdb, hbc, _, hcT⟩
  have hcW : c ∈ targetAllAnc G X_T Y_T := targetAnc_subset_allAnc G X_T Y_T hcT
  have hbW : b ∈ targetAllAnc G X_T Y_T := targetAllAnc_closed hcW hbc
  have hdW : d ∈ targetAllAnc G X_T Y_T := targetAllAnc_closed hbW hdb
  have hsW : s ∈ targetAllAnc G X_T Y_T := targetAllAnc_closed hbW hsb
  have hrW : r ∈ targetAllAnc G X_T Y_T := targetAllAnc_closed hcW hrc
  exact ⟨hrW, hcW, hdW, hsW, hbW⟩

/-- **Case 1 (`NoHiddenExitToAncestor`):** Every character-passing subset `A` automatically
satisfies `GuardAvoidParents` (i.e., `Disjoint D B`). -/
lemma noHiddenExit_avoidParents {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    (hNoExit : NoHiddenExitToAncestor G X_T Y_T)
    {p : Finset V × Finset V} {A : Finset V}
    (hChar : GuardCharPass G X_T Y_T p A) :
    GuardAvoidParents G X_T Y_T p A := by
  refine ⟨hChar, ?_⟩
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  set K := G.ancIn Q J
  set N := K \ J
  have hAT : A ⊆ T := hChar.2.1.trans Finset.inter_subset_left
  have hStep : ∀ {u v : V}, u ∈ N → v ∈ Q → G.dir u v → (u ∈ A ↔ v ∈ A) := by
    intro u v huN hvQ huv
    have huQJ : u ∈ Q \ J :=
      Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp huN).1, (Finset.mem_sdiff.mp huN).2⟩
    by_cases huH : u ∈ H
    · have hvT : v ∈ T := hNoExit u huH v (Finset.mem_sdiff.mp hvQ).1 huv
      exact hChar.2.2.1 u huQJ huH v hvT huv
    · have hnh := hChar.2.2.2 u huQJ huH
      exact ⟨fun h => absurd h hnh.1, fun hvA => absurd hvA (hnh.2 v (hAT hvA) huv)⟩
  have hReachIff : ∀ {u v : V}, v ∈ Q → reachVia G N u v → (u ∈ A ↔ v ∈ A) := by
    intro u v hvQ hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact Iff.rfl
    | @head x y hxy hyv ih =>
      have hyQ : y ∈ Q := by
        rcases Relation.ReflTransGen.cases_head hyv with rfl | ⟨_, hym, _⟩
        · exact hvQ
        · exact G.ancIn_subset Q J (Finset.mem_sdiff.mp hym.1).1
      exact (hStep hxy.1 hyQ hxy.2).trans ih
  have hDsubA : PGIDHorizon.latProjCCompOfSet G N J (J ∩ A) ⊆ A := by
    intro y hy
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy with ⟨x, hx, hxy⟩
    clear hy
    have hxA : x ∈ A := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2
    induction hxy with
    | refl => exact hxA
    | @tail a b _ hab haA =>
      rcases hab.2.2 with ⟨_, ⟨w, hwN, hwa, hwb⟩ | ⟨u, _⟩⟩
      · have haQ : a ∈ Q := (Finset.mem_inter.mp (hChar.2.1 haA)).2
        have hwA : w ∈ A := (hReachIff haQ hwa).mpr haA
        -- And `b` is reached from `w ∈ A ∩ N`; walk forward from `w` to `b`!
        have hFwd : ∀ u, reachVia G N u b → u ∈ A → b ∈ A := by
          intro u hp huA
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => exact huA
          | @head r s hrs hsb ih2 =>
            have hrQJ : r ∈ Q \ J :=
              Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp hrs.1).1,
                (Finset.mem_sdiff.mp hrs.1).2⟩
            have hrH : r ∈ H := by
              by_contra hrNotH
              exact (hChar.2.2.2 r hrQJ hrNotH).1 huA
            have hsW : s ∈ W := by
              rcases Relation.ReflTransGen.cases_head hsb with rfl | ⟨_, hsm, _⟩
              · exact (Finset.mem_inter.mp hab.2.1).2
              · exact (Finset.mem_sdiff.mp (G.ancIn_subset Q J (Finset.mem_sdiff.mp hsm.1).1)).1
            have hsT : s ∈ T := hNoExit r hrH s hsW hrs.2
            exact ih2 ((hChar.2.2.1 r hrQJ hrH s hsT hrs.2).mp huA)
        exact hFwd w hwb hwA
      · exact u.elim
  rw [Finset.disjoint_left]
  intro v hvD hvB
  exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvB).1).2 (hDsubA hvD)

/-- Convert any `reachVia G N a b` into a finite vertex vector `f : Fin (k + 1) → V`. -/
private lemma reachVia_to_vec {G : SemiMarkovianGraph V Empty} {N : Finset V} {a b : V}
    (hp : reachVia G N a b) :
    ∃ (k : ℕ) (f : Fin (k + 1) → V),
      f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, f i.castSucc ∈ N ∧ G.dir (f i.castSucc) (f i.succ) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨0, fun _ => b, rfl, rfl, fun i => Fin.elim0 i⟩
  | @head x y hxy _ ih =>
    rcases ih with ⟨k, f, hf0, hflast, hstep⟩
    refine ⟨k + 1, Fin.cons x f, rfl, ?_, ?_⟩
    · rw [show Fin.last (k + 1) = (Fin.last k).succ from Fin.ext (by simp [Fin.last]),
          Fin.cons_succ, hflast]
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hxy.1, by simpa [hf0] using hxy.2⟩
      · intro j
        exact hstep j

/-- **Direct-Cross Extraction (`directCross_gives_pathGuard`):**
Any direct projected edge `latProjBi G N c b` between `c ∈ J ∩ A` and `b ∈ B = (paSet G A \ A) ∩ Q`
yields an explicit `γ : PathGuard G X_T Y_T` whose source lies in `A \ J`, strict interior lies
in `N \ A`, terminal vertex is `b ∈ J \ A`, and gate lies in `A`! -/
lemma directCross_gives_pathGuard {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V}
    (hChar : GuardCharPass G X_T Y_T p A)
    {c b : V} (hc : c ∈ (p.1 ∩ targetAllAnc G X_T Y_T) ∩ A)
    (hb : b ∈ (paSet G A \ A) ∩ (targetAllAnc G X_T Y_T \ p.2))
    (hBi : latProjBi G (G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
      (p.1 ∩ targetAllAnc G X_T Y_T)) c b) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    let N := G.ancIn Q J \ J
    ∃ γ : PathGuard G X_T Y_T,
      γ.src ∈ A \ J ∧
      (∀ i : Fin (γ.lenIdx.1 + 1), i.succ ≠ Fin.last (γ.lenIdx.1 + 1) → γ.vx i.succ ∈ N \ A) ∧
      γ.endB = b ∧ γ.endB ∈ Q \ A ∧ γ.endB ∈ J ∧ γ.gate ∈ A := by
  dsimp only
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  set K := G.ancIn Q J
  set N := K \ J
  have hAT : A ⊆ T := hChar.2.1.trans Finset.inter_subset_left
  rcases hBi with ⟨_, ⟨u, huN, huc, hub⟩ | ⟨u, _⟩⟩
  · -- First show `u ∈ A` by backward induction along `reachVia G N u c`.
    have huA : u ∈ A := by
      have hback : ∀ a, reachVia G N a c → a ∈ A := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp (Finset.mem_inter.mp hc).2 ?_
        intro x y hxy _ hyA
        have hxQJ : x ∈ Q \ J :=
          Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp hxy.1).1,
            (Finset.mem_sdiff.mp hxy.1).2⟩
        by_cases hxH : x ∈ H
        · exact (hChar.2.2.1 x hxQJ hxH y (hAT hyA) hxy.2).mpr hyA
        · exact absurd hyA ((hChar.2.2.2 x hxQJ hxH).2 y (hAT hyA) hxy.2)
      exact hback u huc
    -- Extract a finite path vector `f : Fin (k + 1) → V` from `u` to `b`.
    rcases reachVia_to_vec hub with ⟨k, f, hf0, hflast, hstep⟩
    have hbNotA : b ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
    have hbQ : b ∈ Q := (Finset.mem_inter.mp hb).2
    have hbJ : b ∈ J := guardCharPass_extPa_mem_J hChar hb
    -- Let `m` be the LAST index on `f` with `f m ∈ A`.
    let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun i => f i ∈ A)
    have h0S : (0 : Fin (k + 1)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf0]; exact huA⟩
    let m : Fin (k + 1) := S.max' ⟨0, h0S⟩
    have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hmA : f m ∈ A := (Finset.mem_filter.mp hmS).2
    have hm_ne_last : m ≠ Fin.last k := fun h => hbNotA (by rw [← hflast, ← h]; exact hmA)
    have hm_lt : m.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp m.2) (fun h => hm_ne_last (Fin.ext h))
    have hAfter : ∀ j : Fin (k + 1), m < j → f j ∉ A := by
      intro j hj hjA
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
      exact not_lt_of_ge (Finset.le_max' S j hjS) hj
    -- Suffix vector `g : Fin ((k - m.1) + 1) → V`, length `L = k - m.1 ≥ 1`.
    let L : ℕ := k - m.1
    have hLpos : 1 ≤ L := by omega
    let g : Fin (L + 1) → V := fun t => f ⟨m.1 + t.1, by omega⟩
    have hgStep : ∀ t : Fin L, g t.castSucc ∈ N ∧ G.dir (g t.castSucc) (g t.succ) := by
      intro t
      have hst := hstep ⟨m.1 + t.1, by omega⟩
      exact ⟨hst.1, hst.2⟩
    have hgInj : Function.Injective g := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have htr := dir_chain_transGen (fun t => (hgStep t).2) hlt
        rw [hij] at htr; exact G.acyclic _ htr
      · have htr := dir_chain_transGen (fun t => (hgStep t).2) hgt
        rw [hij] at htr; exact G.acyclic _ htr
    have hLcard : L + 1 ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective g hgInj
    let ℓ : Fin (Fintype.card V) := ⟨L - 1, by omega⟩
    have hLeq : ℓ.1 + 1 = L := by dsimp only [ℓ]; omega
    let x : Fin (ℓ.1 + 2) → V := fun t => g ⟨t.1, by omega⟩
    have hx0_N : x 0 ∈ N := (hgStep ⟨0, by omega⟩).1
    have hx0_A : x 0 ∈ A := by
      have : x 0 = f m := congrArg f (Fin.ext (Nat.add_zero m.1))
      rw [this]; exact hmA
    have hx0_AJ : x 0 ∈ A \ J := Finset.mem_sdiff.mpr ⟨hx0_A, (Finset.mem_sdiff.mp hx0_N).2⟩
    have hx0_H : x 0 ∈ H := (guardCharPass_hid_and_reach hChar).1 (x 0) hx0_AJ
    have hxLast : x (Fin.last (ℓ.1 + 1)) = b := by
      have : x (Fin.last (ℓ.1 + 1)) = f (Fin.last k) := by
        dsimp only [x, g]; congr 1; exact Fin.ext (by dsimp only [Fin.last]; omega)
      rw [this, hflast]
    -- Pick a child `v ∈ A` of `b ∈ paSet G A`.
    rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).1).2 with ⟨v, hvA, hbv⟩
    have hValid : ValidPathGuard G X_T Y_T ℓ x v := by
      refine ⟨hx0_H, ?_, hAT hvA, by rw [hxLast]; exact hbv⟩
      intro i
      exact (hgStep ⟨i.1, by omega⟩).2
    refine ⟨⟨ℓ, x, v, hValid⟩, hx0_AJ, ?_, hxLast,
      by rw [PathGuard.endB]; dsimp only; rw [hxLast]; exact Finset.mem_sdiff.mpr ⟨hbQ, hbNotA⟩,
      by rw [PathGuard.endB]; dsimp only; rw [hxLast]; exact hbJ, hvA⟩
    intro i hiNe
    have hi_lt : i.1 + 1 < L := by
      have hne : i.1 + 1 ≠ ℓ.1 + 1 := fun h => hiNe (Fin.ext h)
      have hi_le : i.1 < ℓ.1 + 1 := i.2
      omega
    have hMemN : x i.succ ∈ N := (hgStep ⟨i.1 + 1, hi_lt⟩).1
    have hNotA : x i.succ ∉ A := by
      apply hAfter ⟨m.1 + (i.1 + 1), by omega⟩
      exact Fin.lt_def.mpr (by dsimp only; omega)
    exact Finset.mem_sdiff.mpr ⟨hMemN, hNotA⟩
  · exact u.elim

/-- Every projected bidirected edge `latProjBi G N x y` (`x, y ∈ J`, `Disjoint N J`) in a
Markovian DAG diverges at a branching vertex `f ∈ N` with out-degree `≥ 2`. -/
private lemma latProjBi_exists_fork {G : SemiMarkovianGraph V Empty} {N J : Finset V}
    (hDisj : Disjoint N J) {x y : V} (hx : x ∈ J) (hy : y ∈ J) (hBi : latProjBi G N x y) :
    ∃ f ∈ N, 2 ≤ (Finset.univ.filter (G.dir f)).card ∧ reachVia G N f x ∧ reachVia G N f y := by
  rcases hBi with ⟨hxy, ⟨w₀, hw₀N, hw₀x, hw₀y⟩ | ⟨u, _⟩⟩
  · suffices h : ∀ k : ℕ, ∀ w ∈ N,
        (N.filter (fun z => Relation.TransGen G.dir w z)).card ≤ k →
        reachVia G N w x → reachVia G N w y →
        ∃ f ∈ N, 2 ≤ (Finset.univ.filter (G.dir f)).card ∧ reachVia G N f x ∧ reachVia G N f y from
      h N.card w₀ hw₀N (Finset.card_le_card (Finset.filter_subset _ N)) hw₀x hw₀y
    intro k
    induction k with
    | zero =>
      intro w hwN hcard hwx hwy
      rcases Relation.ReflTransGen.cases_head hwx with rfl | ⟨a, hwa, hax⟩
      · exact absurd hx (Finset.disjoint_left.mp hDisj hwN)
      · rcases Relation.ReflTransGen.cases_head hwy with rfl | ⟨a', hwa', ha'y⟩
        · exact absurd hy (Finset.disjoint_left.mp hDisj hwN)
        · by_cases haa' : a = a'
          · subst haa'
            rcases Relation.ReflTransGen.cases_head hax with rfl | ⟨_, haN, _⟩
            · rcases Relation.ReflTransGen.cases_head ha'y with rfl | ⟨_, haN', _⟩
              · exact absurd rfl hxy
              · exact absurd hx (Finset.disjoint_left.mp hDisj haN'.1)
            · have hpos : 0 < (N.filter (fun z => Relation.TransGen G.dir w z)).card :=
                Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haN.1, Relation.TransGen.single hwa.2⟩⟩
              omega
          · refine ⟨w, hwN, ?_, hwx, hwy⟩
            have hSub : ({a, a'} : Finset V) ⊆ Finset.univ.filter (G.dir w) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa'.2⟩
            have hle := Finset.card_le_card hSub
            rw [Finset.card_pair haa'] at hle
            exact hle
    | succ k ih =>
      intro w hwN hcard hwx hwy
      rcases Relation.ReflTransGen.cases_head hwx with rfl | ⟨a, hwa, hax⟩
      · exact absurd hx (Finset.disjoint_left.mp hDisj hwN)
      · rcases Relation.ReflTransGen.cases_head hwy with rfl | ⟨a', hwa', ha'y⟩
        · exact absurd hy (Finset.disjoint_left.mp hDisj hwN)
        · by_cases haa' : a = a'
          · subst haa'
            rcases Relation.ReflTransGen.cases_head hax with rfl | ⟨_, haN, _⟩
            · rcases Relation.ReflTransGen.cases_head ha'y with rfl | ⟨_, haN', _⟩
              · exact absurd rfl hxy
              · exact absurd hx (Finset.disjoint_left.mp hDisj haN'.1)
            · have hSubF : N.filter (fun z => Relation.TransGen G.dir a z) ⊂
                  N.filter (fun z => Relation.TransGen G.dir w z) := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun z hz => ?_, fun hEq => ?_⟩
                · rcases Finset.mem_filter.mp hz with ⟨hzN, haz⟩
                  exact Finset.mem_filter.mpr ⟨hzN, Relation.TransGen.head hwa.2 haz⟩
                · have haMem : a ∈ N.filter (fun z => Relation.TransGen G.dir w z) :=
                    Finset.mem_filter.mpr ⟨haN.1, Relation.TransGen.single hwa.2⟩
                  rw [← hEq] at haMem
                  exact G.acyclic a (Finset.mem_filter.mp haMem).2
              have hlt := Finset.card_lt_card hSubF
              exact ih a haN.1 (by omega) hax ha'y
          · refine ⟨w, hwN, ?_, hwx, hwy⟩
            have hSub : ({a, a'} : Finset V) ⊆ Finset.univ.filter (G.dir w) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa.2⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa'.2⟩
            have hle := Finset.card_le_card hSub
            rw [Finset.card_pair haa'] at hle
            exact hle
  · exact u.elim

/-- **Case 2 (One-Fork Clique Lemma, `oneFork_directCross`):**
If `G` has at most ONE branching vertex (`card {v | 2 ≤ |(univ.filter (G.dir v))|} ≤ 1`),
then any non-disjointness between `D` and `B` yields a DIRECT projected edge `latProjBi G N c b`. -/
lemma oneFork_directCross {G : SemiMarkovianGraph V Empty}
    (hOneFork : (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (G.dir v)).card)).card ≤ 1)
    {X_T Y_T : Finset V} {p : Finset V × Finset V} {A : Finset V}
    (hNotAv : ¬ Disjoint
      (PGIDHorizon.latProjCCompOfSet G
        (G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
          (p.1 ∩ targetAllAnc G X_T Y_T))
        (p.1 ∩ targetAllAnc G X_T Y_T) ((p.1 ∩ targetAllAnc G X_T Y_T) ∩ A))
      ((paSet G A \ A) ∩ (targetAllAnc G X_T Y_T \ p.2))) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    let N := G.ancIn Q J \ J
    ∃ c ∈ J ∩ A, ∃ b ∈ (paSet G A \ A) ∩ Q, latProjBi G N c b := by
  dsimp only
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  set N := G.ancIn Q J \ J
  set C := J ∩ A
  set B := (paSet G A \ A) ∩ Q
  rw [Finset.not_disjoint_iff] at hNotAv
  rcases hNotAv with ⟨b, hbD, hbB⟩
  rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hbD with ⟨c, hcCJ, hcb⟩
  have hcC : c ∈ C := (Finset.mem_inter.mp hcCJ).1
  have hcb_ne : c ≠ b := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hbB).1).2 (h ▸ (Finset.mem_inter.mp hcC).2)
  rcases Relation.ReflTransGen.cases_head hcb with rfl | ⟨e₁, hce₁, _⟩
  · exact absurd rfl hcb_ne
  · rcases Relation.ReflTransGen.cases_tail hcb with rfl | ⟨e₂, _, he₂b⟩
    · exact absurd rfl hcb_ne
    · rcases latProjBi_exists_fork Finset.sdiff_disjoint hce₁.1 hce₁.2.1 hce₁.2.2 with ⟨f₁, hf₁N, hf₁deg, hf₁c, _⟩
      rcases latProjBi_exists_fork Finset.sdiff_disjoint he₂b.1 he₂b.2.1 he₂b.2.2 with ⟨f₂, hf₂N, hf₂deg, _, hf₂b⟩
      have hf12 : f₁ = f₂ := Finset.card_le_one.mp hOneFork
        f₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₁deg⟩)
        f₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₂deg⟩)
      subst hf12
      exact ⟨c, hcC, b, hbB, hcb_ne, Or.inl ⟨f₁, hf₁N, hf₁c, hf₂b⟩⟩

private lemma latProjBiIn_to_vec {G : SemiMarkovianGraph V Empty} {N J : Finset V} {a b : V}
    (hp : Relation.ReflTransGen (PGIDHorizon.latProjBiIn G N J) a b) :
    ∃ (k : ℕ) (f : Fin (k + 1) → V),
      f 0 = a ∧ f (Fin.last k) = b ∧
      ∀ i : Fin k, PGIDHorizon.latProjBiIn G N J (f i.castSucc) (f i.succ) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => b, rfl, rfl, fun i => Fin.elim0 i⟩
  | @head x y hxy _ ih =>
    rcases ih with ⟨k, f, hf0, hflast, hstep⟩
    refine ⟨k + 1, Fin.cons x f, rfl,
      by rw [show Fin.last (k + 1) = (Fin.last k).succ from Fin.ext (by simp [Fin.last]),
             Fin.cons_succ, hflast],
      fun i => ?_⟩
    refine Fin.cases ?_ ?_ i
    · simpa [hf0] using hxy
    · intro j; exact hstep j

/-- **Case 3 (`|V| ≤ 5` Classification, `card_le_five_directCross_or_fivePat`):**
When `Fintype.card V ≤ 5`, any character-passing `A` failing `Disjoint D B` EITHER has a direct
projected crossing `latProjBi G N c b` OR is the exact 5-vertex collider pattern `A = {r, c}`! -/
lemma card_le_five_directCross_or_fivePat {G : SemiMarkovianGraph V Empty}
    (hCard : Fintype.card V ≤ 5) {X_T Y_T : Finset V} {p : Finset V × Finset V} {A : Finset V}
    (hDisj : Disjoint p.1 p.2)
    (hChar : GuardCharPass G X_T Y_T p A)
    (hNotAv : ¬ Disjoint
      (PGIDHorizon.latProjCCompOfSet G
        (G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
          (p.1 ∩ targetAllAnc G X_T Y_T))
        (p.1 ∩ targetAllAnc G X_T Y_T) ((p.1 ∩ targetAllAnc G X_T Y_T) ∩ A))
      ((paSet G A \ A) ∩ (targetAllAnc G X_T Y_T \ p.2))) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    let N := G.ancIn Q J \ J
    (∃ c ∈ J ∩ A, ∃ b ∈ (paSet G A \ A) ∩ Q, latProjBi G N c b) ∨
    (∃ q : FivePatGuard G X_T Y_T,
      A = {q.r, q.c} ∧ Q = Finset.univ ∧ J = {q.c, q.d, q.b} ∧ N = {q.r, q.s}) := by
  dsimp only
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  set K := G.ancIn Q J
  set N := K \ J
  set C := J ∩ A
  set B := (paSet G A \ A) ∩ Q
  by_cases hDirect : ∃ c ∈ C, ∃ b ∈ B, latProjBi G N c b
  · exact Or.inl hDirect
  · right
    rw [Finset.not_disjoint_iff] at hNotAv
    rcases hNotAv with ⟨b₀, hb₀D, hb₀B⟩
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hb₀D with ⟨c₀, hc₀CJ, hc₀b₀⟩
    have hEx : ∃ k : ℕ, ∃ y : Fin (k + 1) → V,
        y 0 ∈ C ∧ y (Fin.last k) ∈ B ∧
        ∀ i : Fin k, PGIDHorizon.latProjBiIn G N J (y i.castSucc) (y i.succ) := by
      rcases latProjBiIn_to_vec hc₀b₀ with ⟨k, y, hy0, hylast, hstep⟩
      exact ⟨k, y, hy0.symm ▸ (Finset.mem_inter.mp hc₀CJ).1, hylast.symm ▸ hb₀B, hstep⟩
    obtain ⟨k, hkSpec, hkMin⟩ : ∃ k : ℕ,
        (∃ y : Fin (k + 1) → V, y 0 ∈ C ∧ y (Fin.last k) ∈ B ∧
          ∀ i : Fin k, PGIDHorizon.latProjBiIn G N J (y i.castSucc) (y i.succ)) ∧
        (∀ m < k, ¬ ∃ y : Fin (m + 1) → V, y 0 ∈ C ∧ y (Fin.last m) ∈ B ∧
          ∀ i : Fin m, PGIDHorizon.latProjBiIn G N J (y i.castSucc) (y i.succ)) :=
      ⟨Nat.find hEx, Nat.find_spec hEx, fun m hm => Nat.find_min hEx hm⟩
    rcases hkSpec with ⟨y, hy0, hyLast, hstep⟩
    have hk_ne0 : k ≠ 0 := by
      intro hk0; subst hk0
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyLast).1).2 (Finset.mem_inter.mp hy0).2
    have hk_ne1 : k ≠ 1 := by
      intro hk1; subst hk1
      exact hDirect ⟨y 0, hy0, y (Fin.last 1), hyLast, (hstep 0).2.2⟩
    have hk_ge2 : 2 ≤ k := by omega
    -- Minimality forces `y` to be injective!
    have hyInj : Function.Injective y := by
      intro i j hij
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      let d := j.1 - i.1
      have hdpos : 0 < d := by dsimp only [d]; omega
      let m := k - d
      have hmk : m < k := by dsimp only [m, d]; omega
      let y' : Fin (m + 1) → V := fun t =>
        if h : t.1 ≤ i.1 then y ⟨t.1, by omega⟩ else y ⟨t.1 + d, by omega⟩
      apply hkMin m hmk
      refine ⟨y', ?_, ?_, ?_⟩
      · simpa [y'] using hy0
      · have hL : y' (Fin.last m) = y (Fin.last k) := by
          dsimp only [y', Fin.last]
          split_ifs with h
          · have hjlast : j = Fin.last k := Fin.ext (by dsimp only [d, m, Fin.last] at h ⊢; omega)
            have hilast : (⟨m, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by dsimp only [d, m] at h ⊢; omega)
            rw [hilast, hij, hjlast]; rfl
          · congr 1; exact Fin.ext (by dsimp only [d, m]; omega)
        rw [hL]; exact hyLast
      · intro t
        dsimp only [y']
        simp only [Fin.val_castSucc, Fin.val_succ]
        by_cases h1 : t.1 + 1 ≤ i.1
        · have h0 : t.1 ≤ i.1 := by omega
          rw [dite_eq_left h0, dite_eq_left h1]
          exact hstep ⟨t.1, by dsimp only [m, d] at *; omega⟩
        · by_cases h0 : t.1 ≤ i.1
          · have hti : (⟨t.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by dsimp only; omega)
            rw [dite_eq_left h0, dite_eq_right h1, hti, hij]
            have hst := hstep ⟨j.1, by dsimp only [m, d] at *; omega⟩
            have heq1 : (⟨j.1, by dsimp only [m, d] at *; omega⟩ : Fin k).castSucc = j := Fin.ext rfl
            have heq2 : (⟨j.1, by dsimp only [m, d] at *; omega⟩ : Fin k).succ =
                ⟨t.1 + 1 + d, by dsimp only [m, d] at *; omega⟩ := Fin.ext (by simp [d]; omega)
            rwa [heq1, heq2] at hst
          · rw [dite_eq_right h0, dite_eq_right h1]
            have hst := hstep ⟨t.1 + d, by dsimp only [m, d] at *; omega⟩
            have heq1 : (⟨t.1 + d, by dsimp only [m, d] at *; omega⟩ : Fin k).castSucc =
                ⟨t.1 + d, by dsimp only [m, d] at *; omega⟩ := Fin.ext rfl
            have heq2 : (⟨t.1 + d, by dsimp only [m, d] at *; omega⟩ : Fin k).succ =
                ⟨t.1 + 1 + d, by dsimp only [m, d] at *; omega⟩ := Fin.ext (by simp; omega)
            rwa [heq1, heq2] at hst
    -- Extract witnesses `r ∈ N` for `(y 0, y 1)` and `s ∈ N` for `(y 1, y 2)`.
    have h01 := hstep ⟨0, by omega⟩
    have h12 := hstep ⟨1, by omega⟩
    rcases h01.2.2 with ⟨_, ⟨r, hrN, hry0, hry1⟩ | ⟨u, _⟩⟩
    · rcases h12.2.2 with ⟨_, ⟨s, hsN, hsy1, hsy2⟩ | ⟨u, _⟩⟩
      · have hrs : r ≠ s := by
          intro heq; subst heq
          -- Shortcut `(y 0, y 2)` contradicts minimality `k`!
          have hy02_ne : y ⟨0, by omega⟩ ≠ y ⟨2, by omega⟩ := fun h => by
            have hval := congrArg Fin.val (hyInj h)
            dsimp only at hval; omega
          have hBi02 : PGIDHorizon.latProjBiIn G N J (y ⟨0, by omega⟩) (y ⟨2, by omega⟩) :=
            ⟨h01.1, h12.2.1, hy02_ne, Or.inl ⟨r, hrN, hry0, hsy2⟩⟩
          let y' : Fin k → V := fun t =>
            if t.1 = 0 then y 0 else y ⟨t.1 + 1, by omega⟩
          apply hkMin (k - 1) (by omega)
          refine ⟨fun t => y' ⟨t.1, by omega⟩, ?_, ?_, ?_⟩
          · simpa [y'] using hy0
          · have hL : y' ⟨k - 1, by omega⟩ = y (Fin.last k) := by
              dsimp only [y']; rw [ite_eq_right (by omega : k - 1 ≠ 0)]
              congr 1; exact Fin.ext (by dsimp only [Fin.last]; omega)
            dsimp only [Fin.last]; rw [hL]; exact hyLast
          · intro t
            dsimp only [y']
            simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases ht0 : t.1 = 0
            · rw [ite_eq_left ht0, ite_eq_right (by omega : t.1 + 1 ≠ 0)]
              have hEq0 : (0 : Fin (k + 1)) = ⟨0, by omega⟩ := rfl
              have hEq2 : (⟨t.1 + 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hEq0, hEq2]; exact hBi02
            · rw [ite_eq_right ht0, ite_eq_right (by omega : t.1 + 1 ≠ 0)]
              exact hstep ⟨t.1 + 1, by omega⟩
        -- Count `{r, s} ∪ image y` (`⊆ univ`, card `2 + (k + 1) ≤ 5`), forcing `k = 2`!
        have hYsubJ : Finset.univ.image y ⊆ J := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
          by_cases hi : i.1 < k
          · exact (hstep ⟨i.1, hi⟩).1
          · have hlast : i = Fin.last k := Fin.ext (by dsimp only [Fin.last]; omega)
            rw [hlast]
            exact (hstep ⟨k - 1, by omega⟩).2.1 |> fun h => by
              have hEq : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
              rwa [hEq] at h
        have hDisjRSY : Disjoint ({r, s} : Finset V) (Finset.univ.image y) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hvN : v ∈ N := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl <;> assumption
          exact Finset.disjoint_left.mp Finset.sdiff_disjoint hvN (hYsubJ hv2)
        have hCardU : ({r, s} ∪ Finset.univ.image y).card = k + 3 := by
          rw [Finset.card_union_of_disjoint hDisjRSY, Finset.card_pair hrs,
              Finset.card_image_of_injective _ hyInj, Finset.card_univ, Fintype.card_fin]
          omega
        have hLeCard : k + 3 ≤ 5 := by
          calc k + 3 = ({r, s} ∪ Finset.univ.image y).card := hCardU.symm
            _ ≤ Fintype.card V := Finset.card_le_univ _
            _ ≤ 5 := hCard
        have hk2 : k = 2 := by omega
        subst hk2
        set c := y 0
        set d := y 1
        set b := y 2
        have hImgY : Finset.univ.image y = {c, d, b} := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        have hUniv : ({r, s} ∪ ({c, d, b} : Finset V)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [← hImgY, hCardU]
          have hge : 2 + 3 ≤ Fintype.card V := by
            rw [← hCardU]; exact Finset.card_le_univ _
          omega
        -- Pairwise distinctness of `(r, c, d, s, b)`.
        have hcd : c ≠ d := fun h => absurd (hyInj h) (by decide)
        have hcb : c ≠ b := fun h => absurd (hyInj h) (by decide)
        have hdb : d ≠ b := fun h => absurd (hyInj h) (by decide)
        have hrc_ne : r ≠ c := fun h => Finset.disjoint_left.mp hDisjRSY (by simp : r ∈ ({r, s} : Finset V)) (by rw [hImgY, h]; simp)
        have hrd_ne : r ≠ d := fun h => Finset.disjoint_left.mp hDisjRSY (by simp : r ∈ ({r, s} : Finset V)) (by rw [hImgY, h]; simp)
        have hrb_ne : r ≠ b := fun h => Finset.disjoint_left.mp hDisjRSY (by simp : r ∈ ({r, s} : Finset V)) (by rw [hImgY, h]; simp)
        have hsc_ne : s ≠ c := fun h => Finset.disjoint_left.mp hDisjRSY (by simp : s ∈ ({r, s} : Finset V)) (by rw [hImgY, h]; simp)
        have hsd_ne : s ≠ d := fun h => Finset.disjoint_left.mp hDisjRSY (by simp : s ∈ ({r, s} : Finset V)) (by rw [hImgY, h]; simp)
        have hsb_ne : s ≠ b := fun h => Finset.disjoint_left.mp hDisjRSY (by simp : s ∈ ({r, s} : Finset V)) (by rw [hImgY, h]; simp)
        -- Exhaustive partition: `N = {r, s}`, `J = {c, d, b}`, `Q = univ`.
        have hJ_sub : ({c, d, b} : Finset V) ⊆ J := by rw [← hImgY]; exact hYsubJ
        have hN_sub : ({r, s} : Finset V) ⊆ N := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have hJ_eq : J = {c, d, b} := by
          apply Finset.Subset.antisymm _ hJ_sub
          intro v hvJ
          have hvU : v ∈ ({r, s} ∪ ({c, d, b} : Finset V)) := by rw [hUniv]; exact Finset.mem_univ v
          rcases Finset.mem_union.mp hvU with hvRS | hvCDB
          · exact absurd hvJ (Finset.disjoint_left.mp Finset.sdiff_disjoint (hN_sub hvRS))
          · exact hvCDB
        have hN_eq : N = {r, s} := by
          apply Finset.Subset.antisymm _ hN_sub
          intro v hvN
          have hvU : v ∈ ({r, s} ∪ ({c, d, b} : Finset V)) := by rw [hUniv]; exact Finset.mem_univ v
          rcases Finset.mem_union.mp hvU with hvRS | hvCDB
          · exact hvRS
          · exact absurd (hJ_sub hvCDB) (Finset.mem_sdiff.mp hvN).2
        have hQ_eq : Q = Finset.univ := by
          apply Finset.Subset.antisymm (Finset.subset_univ _)
          rw [← hUniv]
          intro v hv
          rcases Finset.mem_union.mp hv with hvRS | hvCDB
          · exact G.ancIn_subset Q J (Finset.mem_sdiff.mp (hN_sub hvRS)).1
          · have hvJ : v ∈ J := hJ_sub hvCDB
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hvJ).2,
              Finset.disjoint_left.mp hDisj (Finset.mem_inter.mp hvJ).1⟩
        have hcC : c ∈ C := hy0
        have hbB : b ∈ B := hyLast
        have hdNotC : d ∉ C := fun hdC => hDirect ⟨d, hdC, b, hbB, h12.2.2⟩
        have hdNotB : d ∉ B := fun hdB => hDirect ⟨c, hcC, d, hdB, h01.2.2⟩
        have hcA : c ∈ A := (Finset.mem_inter.mp hcC).2
        have hdNotA : d ∉ A := fun hdA => hdNotC (Finset.mem_inter.mpr ⟨hJ_sub (by simp), hdA⟩)
        have hbNotA : b ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hbB).1).2
        have hC_eq : C = {c} := by
          ext v; simp only [Finset.mem_singleton]
          constructor
          · intro hvC
            have hvJ : v ∈ ({c, d, b} : Finset V) := hJ_eq ▸ (Finset.mem_inter.mp hvC).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvJ
            rcases hvJ with rfl | rfl | rfl
            · rfl
            · exact absurd hvC hdNotC
            · exact absurd (Finset.mem_inter.mp hvC).2 hbNotA
          · rintro rfl; exact hcC
        have hNoRS : ¬ reachVia G N r s := fun hrs_p =>
          hDirect ⟨c, hcC, b, hbB, hcb, Or.inl ⟨r, hrN, hry0, hrs_p.trans hsy2⟩⟩
        have hNoSR : ¬ reachVia G N s r := fun hsr_p =>
          hDirect ⟨c, hcC, b, hbB, hcb, Or.inl ⟨s, hsN, hsr_p.trans hry0, hsy2⟩⟩
        have hDirOfReach : ∀ {u v : V}, u ∈ ({r, s} : Finset V) → v ∈ ({c, d, b} : Finset V) →
            reachVia G N u v → G.dir u v := by
          intro u v hu hv hp
          have huN : u ∈ N := hN_sub hu
          have hvJ : v ∈ J := hJ_sub hv
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨z, huz, hzv⟩
          · exact absurd hvJ (Finset.disjoint_left.mp Finset.sdiff_disjoint huN)
          · rcases Relation.ReflTransGen.cases_head hzv with rfl | ⟨_, hzN, _⟩
            · exact huz.2
            · have hzRS : z ∈ ({r, s} : Finset V) := hN_eq ▸ hzN.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu hzRS
              rcases hu with hu_eq | hu_eq <;> rcases hzRS with hz_eq | hz_eq
              · subst hu_eq; subst hz_eq; exact absurd (Relation.TransGen.single huz.2) (G.acyclic _)
              · rw [hu_eq, hz_eq] at huz
                exact absurd (Relation.ReflTransGen.single (r := fun x y => x ∈ N ∧ G.dir x y) huz) hNoRS
              · rw [hu_eq, hz_eq] at huz
                exact absurd (Relation.ReflTransGen.single (r := fun x y => x ∈ N ∧ G.dir x y) huz) hNoSR
              · subst hu_eq; subst hz_eq; exact absurd (Relation.TransGen.single huz.2) (G.acyclic _)
        have hdir_rc : G.dir r c := hDirOfReach (by simp) (by simp) hry0
        have hdir_rd : G.dir r d := hDirOfReach (by simp) (by simp) hry1
        have hdir_sd : G.dir s d := hDirOfReach (by simp) (by simp) hsy1
        have hdir_sb : G.dir s b := hDirOfReach (by simp) (by simp) hsy2
        have hAT : A ⊆ T := hChar.2.1.trans Finset.inter_subset_left
        have hrQJ : r ∈ Q \ J := Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp hrN).1,
          (Finset.mem_sdiff.mp hrN).2⟩
        have hrH : r ∈ H := by
          by_contra hrNotH
          exact (hChar.2.2.2 r hrQJ hrNotH).2 c (hAT hcA) hdir_rc hcA
        have hrA : r ∈ A := (hChar.2.2.1 r hrQJ hrH c (hAT hcA) hdir_rc).mpr hcA
        have hsNotA : s ∉ A := by
          intro hsA
          rcases (guardCharPass_hid_and_reach hChar).2.1 s hsA with ⟨c', hc'C, hsc'⟩
          change c' ∈ C at hc'C
          rw [hC_eq, Finset.mem_singleton] at hc'C; subst hc'C
          have hSubN : A \ J ⊆ N := fun x hx =>
            Finset.mem_sdiff.mpr ⟨(guardCharPass_hid_and_reach hChar).2.2 (Finset.mem_sdiff.mp hx).1,
              (Finset.mem_sdiff.mp hx).2⟩
          exact hDirect ⟨c, hcC, b, hbB, hcb, Or.inl ⟨s, hsN, PGIDHorizon.reachVia_mono G hSubN hsc', hsy2⟩⟩
        have hA_eq : A = {r, c} := by
          ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hvA
            have hvU : v ∈ ({r, s} ∪ ({c, d, b} : Finset V)) := by rw [hUniv]; exact Finset.mem_univ v
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvU
            rcases hvU with (rfl | rfl) | (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact absurd hvA hsNotA
            · exact Or.inr rfl
            · exact absurd hvA hdNotA
            · exact absurd hvA hbNotA
          · rintro (rfl | rfl); exact hrA; exact hcA
        have hdNotT : d ∉ T := fun hdT => hdNotA ((hChar.2.2.1 r hrQJ hrH d hdT hdir_rd).mp hrA)
        have hdW : d ∈ W := (Finset.mem_inter.mp (hJ_sub (by simp))).2
        have hdir_db : G.dir d b := by
          rcases G.mem_ancIn_iff.mp hdW with ⟨t, ht, _, hdt⟩
          rcases Relation.ReflTransGen.cases_head hdt with rfl | ⟨u, hdu, _⟩
          · exact absurd (Finset.mem_inter.mp ht).1 hdNotT
          · have huU : u ∈ ({r, s} ∪ ({c, d, b} : Finset V)) := by rw [hUniv]; exact Finset.mem_univ u
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at huU
            rcases huU with (rfl | rfl) | (rfl | rfl | rfl)
            · exact absurd (Relation.TransGen.tail (Relation.TransGen.single hdir_rd) hdu.2.2) (G.acyclic u)
            · exact absurd (Relation.TransGen.tail (Relation.TransGen.single hdir_sd) hdu.2.2) (G.acyclic u)
            · exfalso; apply hdNotB
              exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d, c, hcA, hdu.2.2⟩, hdNotA⟩,
                by rw [hQ_eq]; exact Finset.mem_univ d⟩
            · exact absurd (Relation.TransGen.single hdu.2.2) (G.acyclic d)
            · exact hdu.2.2
        have hdir_bc : G.dir b c := by
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hbB).1).1).2 with ⟨v, hvA, hbv⟩
          rw [hA_eq] at hvA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
          rcases hvA with rfl | rfl
          · have hcyc : Relation.TransGen G.dir b b :=
              Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single hbv) hdir_rd) hdir_db
            exact absurd hcyc (G.acyclic b)
          · exact hbv
        have hValid5 : ValidFivePat G X_T Y_T (r, c, d, s, b) :=
          ⟨hrc_ne, hrd_ne, hrs, hrb_ne, hcd, hsc_ne.symm, hcb, hsd_ne.symm, hdb, hsb_ne,
           hdir_rc, hdir_rd, hdir_sd, hdir_sb, hdir_db, hdir_bc, hrH, hAT hcA⟩
        exact ⟨⟨r, c, d, s, b, hValid5⟩, hA_eq, hQ_eq, hJ_eq, hN_eq⟩
      · exact u.elim
    · exact u.elim

end DAGGuardStructural

/-! ### Part 1.3: Unified Path-Channel & 5-Vertex Collider Guard Countermodel -/

section DAGGuardCountermodel

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-! #### Generic `sumOn` & 4-Coordinate Product-Sum Factorization Helpers -/

private noncomputable def sumOn {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (f : (∀ v, α v) → ℝ) (base : ∀ v, α v) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : ∀ v, α v => ∀ v ∉ Z, a v = base v), f a

private lemma sumOn_congr {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {f g : (∀ v, α v) → ℝ} {base : ∀ v, α v}
    (h : ∀ a, (∀ v ∉ Z, a v = base v) → f a = g a) :
    sumOn Z f base = sumOn Z g base := by
  unfold sumOn
  apply Finset.sum_congr rfl
  intro a ha
  exact h a (Finset.mem_filter.mp ha).2

private lemma sumOn_empty {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (f : (∀ v, α v) → ℝ) (base : ∀ v, α v) :
    sumOn ∅ f base = f base := by
  unfold sumOn
  have hsing : Finset.univ.filter (fun a : ∀ v, α v => ∀ v ∉ (∅ : Finset V), a v = base v) = {base} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, not_false_eq_true,
      forall_const, Finset.mem_singleton]
    exact ⟨fun h => funext h, fun h v => congrFun h v⟩
  rw [hsing, Finset.sum_singleton]

private lemma sumOn_insert {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {w : V} (hw : w ∉ Z)
    (f : (∀ v, α v) → ℝ) (base : ∀ v, α v) :
    sumOn (insert w Z) f base = ∑ x : α w, sumOn Z f (Function.update base w x) := by
  unfold sumOn
  let F (x : α w) : Finset (∀ v, α v) :=
    Finset.univ.filter (fun a : ∀ v, α v => ∀ v ∉ Z, a v = Function.update base w x v)
  have hDisj : ∀ x₁ x₂ : α w, x₁ ≠ x₂ → Disjoint (F x₁) (F x₂) := by
    intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have h1 := (Finset.mem_filter.mp ha₁).2 w hw
    have h2 := (Finset.mem_filter.mp ha₂).2 w hw
    rw [Function.update_self] at h1 h2
    exact hne (h1.symm.trans h2)
  have hU : Finset.univ.biUnion F =
      Finset.univ.filter (fun a : ∀ v, α v => ∀ v ∉ insert w Z, a v = base v) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, F, Finset.mem_filter,
      Finset.mem_insert, not_or]
    constructor
    · rintro ⟨x, hx⟩ v ⟨hvw, hvZ⟩
      rw [hx v hvZ, Function.update_of_ne hvw]
    · intro ha
      refine ⟨a w, fun v hvZ => ?_⟩
      by_cases hvw : v = w
      · subst hvw; simp
      · rw [Function.update_of_ne hvw]; exact ha v ⟨hvw, hvZ⟩
  rw [← hU, Finset.sum_biUnion (fun x₁ _ x₂ _ hne => hDisj x₁ x₂ hne)]

private lemma sumOn_union_disjoint {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z₁ Z₂ : Finset V} (hDisj : Disjoint Z₁ Z₂)
    (f : (∀ v, α v) → ℝ) (base : ∀ v, α v) :
    sumOn (Z₁ ∪ Z₂) f base = sumOn Z₁ (sumOn Z₂ f) base := by
  induction Z₁ using Finset.induction_on generalizing base with
  | empty => rw [Finset.empty_union, sumOn_empty]
  | @insert w s hws ih =>
    have hw2 : w ∉ Z₂ := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self w s)
    have hDisj' : Disjoint s Z₂ := Disjoint.mono_left (Finset.subset_insert w s) hDisj
    rw [Finset.insert_union, sumOn_insert (by simp [hws, hw2]), sumOn_insert hws]
    apply Finset.sum_congr rfl; intro x _
    exact ih hDisj' (Function.update base w x)

private lemma sumOn_mul_const_left {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    {Z : Finset V} {f g : (∀ v, α v) → ℝ} {base : ∀ v, α v}
    (hf : ∀ a, (∀ v ∉ Z, a v = base v) → f a = f base) :
    sumOn Z (fun a => f a * g a) base = f base * sumOn Z g base := by
  unfold sumOn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a ha
  dsimp only
  rw [hf a (Finset.mem_filter.mp ha).2]

private lemma sumOn_const {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (c : ℝ) (base : ∀ v, α v) :
    sumOn Z (fun _ => c) base = ((∏ v ∈ Z, Fintype.card (α v) : ℕ) : ℝ) * c := by
  induction Z using Finset.induction_on generalizing base with
  | empty => simp [sumOn_empty]
  | @insert w s hws ih =>
    rw [sumOn_insert hws, Finset.prod_insert hws, Nat.cast_mul]
    simp_rw [ih]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

private lemma sumOn_prod_coord {α : V → Type} [∀ v, Fintype (α v)] [∀ v, DecidableEq (α v)]
    (Z : Finset V) (g : ∀ v : V, α v → ℝ) (base : ∀ v, α v) :
    sumOn Z (fun a => ∏ v : V, g v (a v)) base =
      (∏ v ∈ Zᶜ, g v (base v)) * (∏ v ∈ Z, ∑ x : α v, g v x) := by
  induction Z using Finset.induction_on generalizing base with
  | empty =>
    rw [sumOn_empty, Finset.compl_empty, Finset.prod_empty, mul_one]
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    simp_rw [ih]
    have hSplit : ∀ x : α w, (∏ v ∈ sᶜ, g v (Function.update base w x v)) =
        g w x * ∏ v ∈ (insert w s)ᶜ, g v (base v) := by
      intro x
      have hwS : w ∈ sᶜ := Finset.mem_compl.mpr hws
      rw [← Finset.mul_prod_erase sᶜ _ hwS, Function.update_self]
      congr 1
      have hEr : sᶜ.erase w = (insert w s)ᶜ := by
        ext v; simp [Finset.mem_erase, Finset.mem_compl]
      rw [hEr]
      apply Finset.prod_congr rfl; intro v hv
      have hvw : v ≠ w := fun h => (Finset.mem_compl.mp hv) (h ▸ Finset.mem_insert_self w s)
      rw [Function.update_of_ne hvw]
    simp_rw [hSplit]
    rw [Finset.prod_insert hws]
    have hRearr : (∑ x : α w, (g w x * ∏ v ∈ (insert w s)ᶜ, g v (base v)) *
          ∏ v ∈ s, ∑ y : α v, g v y) =
        (∏ v ∈ (insert w s)ᶜ, g v (base v)) * ((∑ x : α w, g w x) * ∏ v ∈ s, ∑ y : α v, g v y) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _; ring
    exact hRearr

private lemma sumOn_fun_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : Finset V) (g : ι → (V → Bool) → ℝ) (base : V → ι → Bool) :
    sumOn Z (fun b : V → ι → Bool => ∏ i : ι, g i (fun v => b v i)) base =
      ∏ i : ι, sumOn Z (g i) (fun v => base v i) := by
  induction Z using Finset.induction_on generalizing base with
  | empty =>
    rw [sumOn_empty]
    apply Finset.prod_congr rfl; intro i _
    rw [sumOn_empty]
  | @insert w s hws ih =>
    rw [sumOn_insert hws]
    have hstep : ∀ x : ι → Bool,
        sumOn s (fun b : V → ι → Bool => ∏ i : ι, g i (fun v => b v i)) (Function.update base w x) =
        ∏ i : ι, sumOn s (g i) (Function.update (fun v => base v i) w (x i)) := by
      intro x
      rw [ih (Function.update base w x)]
      apply Finset.prod_congr rfl; intro i _
      congr 1; funext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [Function.update_of_ne hvw]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
      sumOn s (g i) (Function.update (fun v => base v i) w b))]
    apply Finset.prod_congr rfl; intro i _
    rw [sumOn_insert hws]

/-- 4-factor product observation domain `(P v × S₁ × S₂ × S₃)` at each vertex `v : V`. -/
private abbrev prod4ObsDom (P : V → Type) [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)]
    [∀ v, Nonempty (P v)]
    (S₁ S₂ S₃ : Type) [Fintype S₁] [DecidableEq S₁] [Nonempty S₁]
    [Fintype S₂] [DecidableEq S₂] [Nonempty S₂]
    [Fintype S₃] [DecidableEq S₃] [Nonempty S₃] : ObsDomain V where
  Dom v := P v × S₁ × S₂ × S₃
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

private lemma sumOverSet_prod4_factor
    {P : V → Type} [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [∀ v, Nonempty (P v)]
    {S₁ S₂ S₃ : Type} [Fintype S₁] [DecidableEq S₁] [Nonempty S₁]
    [Fintype S₂] [DecidableEq S₂] [Nonempty S₂]
    [Fintype S₃] [DecidableEq S₃] [Nonempty S₃]
    (Z : Finset V)
    (f₀ : (∀ v, P v) → ℝ) (f₁ : (V → S₁) → ℝ) (f₂ : (V → S₂) → ℝ) (f₃ : (V → S₃) → ℝ)
    (obs : ObsAssign (prod4ObsDom P S₁ S₂ S₃)) :
    sumOverSet Z (fun o : ObsAssign (prod4ObsDom P S₁ S₂ S₃) =>
      f₀ (fun v => (o v).1) * f₁ (fun v => (o v).2.1) *
      f₂ (fun v => (o v).2.2.1) * f₃ (fun v => (o v).2.2.2)) obs =
    sumOn Z f₀ (fun v => (obs v).1) *
    sumOn Z f₁ (fun v => (obs v).2.1) *
    sumOn Z f₂ (fun v => (obs v).2.2.1) *
    sumOn Z f₃ (fun v => (obs v).2.2.2) := by
  induction Z using Finset.induction_on generalizing obs with
  | empty =>
    rw [sumOverSet_empty, sumOn_empty, sumOn_empty, sumOn_empty, sumOn_empty]
  | @insert w s hws ih =>
    rw [sumOverSet_insert hws]
    have hUpd : ∀ (x : P w × S₁ × S₂ × S₃),
        sumOverSet s (fun o : ObsAssign (prod4ObsDom P S₁ S₂ S₃) =>
          f₀ (fun v => (o v).1) * f₁ (fun v => (o v).2.1) *
          f₂ (fun v => (o v).2.2.1) * f₃ (fun v => (o v).2.2.2)) (Function.update obs w x) =
        sumOn s f₀ (Function.update (fun v => (obs v).1) w x.1) *
        sumOn s f₁ (Function.update (fun v => (obs v).2.1) w x.2.1) *
        sumOn s f₂ (Function.update (fun v => (obs v).2.2.1) w x.2.2.1) *
        sumOn s f₃ (Function.update (fun v => (obs v).2.2.2) w x.2.2.2) := by
      intro x
      rw [ih (Function.update obs w x)]
      have h0 : (fun v => ((Function.update obs w x) v).1) = Function.update (fun v => (obs v).1) w x.1 := by
        funext v; by_cases h : v = w
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h1 : (fun v => ((Function.update obs w x) v).2.1) = Function.update (fun v => (obs v).2.1) w x.2.1 := by
        funext v; by_cases h : v = w
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h2 : (fun v => ((Function.update obs w x) v).2.2.1) = Function.update (fun v => (obs v).2.2.1) w x.2.2.1 := by
        funext v; by_cases h : v = w
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h3 : (fun v => ((Function.update obs w x) v).2.2.2) = Function.update (fun v => (obs v).2.2.2) w x.2.2.2 := by
        funext v; by_cases h : v = w
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      rw [h0, h1, h2, h3]
    change ∑ x : P w × S₁ × S₂ × S₃, _ = _
    simp_rw [hUpd]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sumOn_insert hws, sumOn_insert hws, sumOn_insert hws, sumOn_insert hws]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]

/-! #### Elementary Binary-Channel & 5-Vertex Collider Cancellation Identities -/

private noncomputable def binChan (a b : Bool) : ℝ :=
  ((1 : ℝ) + wchi a * wchi b / 2) / 2

private lemma binChan_ge_quarter (a b : Bool) : (1 : ℝ) / 4 ≤ binChan a b := by
  cases a <;> cases b <;> simp [binChan, wchi] <;> norm_num

private lemma binChan_sum_one (a : Bool) : ∑ b : Bool, binChan a b = 1 := by
  cases a <;> rw [Fintype.sum_bool] <;> simp [binChan, wchi] <;> norm_num

private noncomputable def chainProd : ∀ (k : ℕ), Bool → (Fin k → Bool) → Bool → ℝ
  | 0, s₀, _, sL => binChan s₀ sL
  | k + 1, s₀, mid, sL => binChan s₀ (mid 0) * chainProd k (mid 0) (fun i => mid i.succ) sL

private lemma sum_chainProd (k : ℕ) (s₀ sL : Bool) :
    (∑ mid : Fin k → Bool, chainProd k s₀ mid sL) =
      ((1 : ℝ) + ((1 : ℝ) / 2) ^ (k + 1) * wchi s₀ * wchi sL) / 2 := by
  induction k generalizing s₀ with
  | zero =>
    have hU : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [hU, Finset.sum_singleton]
    dsimp only [chainProd, binChan]
    ring
  | succ k ih =>
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by cases p; rfl }
    dsimp only [chainProd]
    rw [Fintype.sum_equiv e
      (fun mid : Fin (k + 1) → Bool => binChan s₀ (mid 0) * chainProd k (mid 0) (fun i => mid i.succ) sL)
      (fun p : Bool × (Fin k → Bool) => binChan s₀ p.1 * chainProd k p.1 p.2 sL)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih]
    rw [Fintype.sum_bool]
    dsimp only [binChan]
    cases s₀ <;> cases sL <;> simp only [wchi, pow_succ, ↓reduceIte, Bool.false_eq_true] <;> ring

private lemma chain_cancel_zero (k : ℕ) :
    ∑ s₀ : Bool, (1 - (2 : ℝ) ^ (k + 1) * wchi s₀) *
      (∑ mid : Fin k → Bool, chainProd k s₀ mid false) = 0 := by
  simp_rw [sum_chainProd]
  rw [Fintype.sum_bool]
  simp only [wchi, Bool.false_eq_true, ↓reduceIte]
  have hcancel : (2 : ℝ) ^ (k + 1) * ((1 : ℝ) / 2) ^ (k + 1) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination -hcancel

private lemma fivePat_cancel_zero (m : Bool) :
    ∑ x : Bool, ∑ y : Bool,
      (1 - 4 * wchi x) *
      (((1 : ℝ) + wchi x * wchi y * wchi m / 2) / 2) *
      (((1 : ℝ) + wchi m * wchi y * wchi false / 2) / 2) = 0 := by
  cases m <;> rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] <;> simp [wchi] <;> norm_num

/-! #### Guard Countermodel Kernel Definitions -/

private def PayDom (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (Dom : GuardL G X_T Y_T → Type) (u : V) : Type :=
  if h : u ∈ targetHid G X_T Y_T then Dom ⟨u, h⟩ else PUnit

private noncomputable instance instFintypePayDom {G : SemiMarkovianGraph V Empty}
    {X_T Y_T : Finset V} {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] (u : V) :
    Fintype (PayDom G X_T Y_T Dom u) := by
  unfold PayDom; split_ifs <;> infer_instance

private noncomputable instance instDecidableEqPayDom {G : SemiMarkovianGraph V Empty}
    {X_T Y_T : Finset V} {Dom : GuardL G X_T Y_T → Type} [∀ l, DecidableEq (Dom l)] (u : V) :
    DecidableEq (PayDom G X_T Y_T Dom u) := by
  unfold PayDom; split_ifs <;> infer_instance

private instance instNonemptyPayDom {G : SemiMarkovianGraph V Empty}
    {X_T Y_T : Finset V} {Dom : GuardL G X_T Y_T → Type} [∀ l, Nonempty (Dom l)] (u : V) :
    Nonempty (PayDom G X_T Y_T Dom u) := by
  unfold PayDom; split_ifs <;> infer_instance

private lemma payDom_card_eq_dom {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)]
    {u : V} (huH : u ∈ targetHid G X_T Y_T) :
    Fintype.card (PayDom G X_T Y_T Dom u) = Fintype.card (Dom ⟨u, huH⟩) := by
  refine Fintype.card_congr (Equiv.cast ?_)
  dsimp only [PayDom]; rw [dite_eq_left huH]

private lemma payDom_card_eq_one {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)]
    {u : V} (huH : u ∉ targetHid G X_T Y_T) :
    Fintype.card (PayDom G X_T Y_T Dom u) = 1 := by
  rw [← Fintype.card_punit]
  refine Fintype.card_congr (Equiv.cast ?_)
  dsimp only [PayDom]; rw [dite_eq_right huH]

private noncomputable def payCard (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (Dom : GuardL G X_T Y_T → Type) [∀ l, Fintype (Dom l)] (u : V) : ℝ :=
  if h : u ∈ targetHid G X_T Y_T then (Fintype.card (Dom ⟨u, h⟩) : ℝ) else 1

private noncomputable def pathChanOne (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (γ : PathGuard G X_T Y_T) (s : V → Bool) : ℝ :=
  if h : ∃ i : Fin (γ.lenIdx.1 + 1), γ.vx i.succ = u then
    binChan (s (γ.vx (Classical.choose h).castSucc)) (s u)
  else (1 : ℝ) / 2

private lemma pathChanOne_ge_quarter (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (γ : PathGuard G X_T Y_T) (s : V → Bool) :
    (1 : ℝ) / 4 ≤ pathChanOne G X_T Y_T u γ s := by
  unfold pathChanOne
  split_ifs
  · exact binChan_ge_quarter _ _
  · norm_num

private lemma pathChanOne_eq_binChan (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (γ : PathGuard G X_T Y_T) (i : Fin (γ.lenIdx.1 + 1)) (s : V → Bool) :
    pathChanOne G X_T Y_T (γ.vx i.succ) γ s =
      binChan (s (γ.vx i.castSucc)) (s (γ.vx i.succ)) := by
  unfold pathChanOne
  have h : ∃ j : Fin (γ.lenIdx.1 + 1), γ.vx j.succ = γ.vx i.succ := ⟨i, rfl⟩
  rw [dite_eq_left h]
  have hEq : Classical.choose h = i := Fin.succ_injective _ (γ.vx_injective (Classical.choose_spec h))
  rw [hEq]

private lemma pathChanOne_eq_half (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (γ : PathGuard G X_T Y_T) (hno : ∀ i : Fin (γ.lenIdx.1 + 1), γ.vx i.succ ≠ u)
    (s : V → Bool) :
    pathChanOne G X_T Y_T u γ s = (1 : ℝ) / 2 := by
  unfold pathChanOne
  have hnot : ¬ ∃ i : Fin (γ.lenIdx.1 + 1), γ.vx i.succ = u := fun ⟨i, hi⟩ => hno i hi
  rw [dite_eq_right hnot]

private lemma pathChanOne_sum_one (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (γ : PathGuard G X_T Y_T) (s : V → Bool) :
    ∑ x : Bool, pathChanOne G X_T Y_T u γ (Function.update s u x) = 1 := by
  unfold pathChanOne
  by_cases h : ∃ i : Fin (γ.lenIdx.1 + 1), γ.vx i.succ = u
  · simp_rw [dite_eq_left h]
    have hne : γ.vx (Classical.choose h).castSucc ≠ u := fun heq => by
      have h1 := γ.vx_injective (heq.trans (Classical.choose_spec h).symm)
      have h2 : (Classical.choose h).1 = (Classical.choose h).1 + 1 := congrArg Fin.val h1
      omega
    simp_rw [Function.update_of_ne hne, Function.update_self]
    exact binChan_sum_one _
  · simp_rw [dite_eq_right h]; rw [Fintype.sum_bool]; norm_num

private lemma pathChanOne_local (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (γ : PathGuard G X_T Y_T) {s₁ s₂ : V → Bool}
    (hu : s₁ u = s₂ u) (hpa : ∀ w, G.dir w u → s₁ w = s₂ w) :
    pathChanOne G X_T Y_T u γ s₁ = pathChanOne G X_T Y_T u γ s₂ := by
  unfold pathChanOne
  split_ifs with h
  · let i := Classical.choose h
    have hi : γ.vx i.succ = u := Classical.choose_spec h
    have hdir : G.dir (γ.vx i.castSucc) u := hi ▸ γ.valid.2.1 i
    rw [hu, hpa _ hdir]
  · rfl

private noncomputable def patChanOne (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (q : FivePatGuard G X_T Y_T) (s : V → Bool) : ℝ :=
  if u = q.d then ((1 : ℝ) + wchi (s q.r) * wchi (s q.s) * wchi (s q.d) / 2) / 2
  else if u = q.b then ((1 : ℝ) + wchi (s q.d) * wchi (s q.s) * wchi (s q.b) / 2) / 2
  else (1 : ℝ) / 2

private lemma patChanOne_ge_quarter (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (q : FivePatGuard G X_T Y_T) (s : V → Bool) :
    (1 : ℝ) / 4 ≤ patChanOne G X_T Y_T u q s := by
  rcases q with ⟨r, c, d, s₀, b, _⟩
  dsimp only [patChanOne]
  split_ifs
  · cases s r <;> cases s s₀ <;> cases s d <;> simp [wchi] <;> norm_num
  · cases s d <;> cases s s₀ <;> cases s b <;> simp [wchi] <;> norm_num
  · norm_num

private lemma patChanOne_sum_one (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (q : FivePatGuard G X_T Y_T) (s : V → Bool) :
    ∑ x : Bool, patChanOne G X_T Y_T u q (Function.update s u x) = 1 := by
  rcases q with ⟨r, c, d, s₀, b, hq⟩
  rcases hq with ⟨_, hrd, _, _, _, _, _, hds, hdb, hsb, _⟩
  dsimp only [patChanOne]
  by_cases hud : u = d
  · subst hud
    simp_rw [ite_true, Function.update_of_ne hrd, Function.update_of_ne hds.symm, Function.update_self]
    rw [Fintype.sum_bool]; simp [wchi]; ring
  · by_cases hub : u = b
    · subst hub
      simp_rw [ite_eq_right hud, ite_true, Function.update_of_ne hdb, Function.update_of_ne hsb, Function.update_self]
      rw [Fintype.sum_bool]; simp [wchi]; ring
    · simp_rw [ite_eq_right hud, ite_eq_right hub]
      rw [Fintype.sum_bool]; norm_num

private lemma patChanOne_local (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (q : FivePatGuard G X_T Y_T) {s₁ s₂ : V → Bool}
    (hu : s₁ u = s₂ u) (hpa : ∀ w, G.dir w u → s₁ w = s₂ w) :
    patChanOne G X_T Y_T u q s₁ = patChanOne G X_T Y_T u q s₂ := by
  rcases q with ⟨r, c, d, s₀, b, hq⟩
  rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, _, hrd, hsd, hsb, hdb, _⟩
  dsimp only [patChanOne]
  by_cases hud : u = d
  · subst hud; rw [ite_eq_left rfl, ite_eq_left rfl, hu, hpa r hrd, hpa s₀ hsd]
  · by_cases hub : u = b
    · subst hub; rw [ite_eq_right hud, ite_eq_right hud, ite_eq_left rfl, ite_eq_left rfl,
        hu, hpa d hdb, hpa s₀ hsb]
    · rw [ite_eq_right hud, ite_eq_right hud, ite_eq_right hub, ite_eq_right hub]

private noncomputable def pathMultOne (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (γ : PathGuard G X_T Y_T) (s : V → Bool) : ℝ :=
  (if u = γ.src then 1 - (2 : ℝ) ^ γ.len * wchi (s u) else 1) *
  (if u = γ.gate then (if s γ.endB = false then 1 else 0) else 1)

private noncomputable def patMultOne (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (q : FivePatGuard G X_T Y_T) (s : V → Bool) : ℝ :=
  (if u = q.r then 1 - 4 * wchi (s u) else 1) *
  (if u = q.c then (if s q.b = false then 1 else 0) else 1)

private noncomputable def charSign (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (b : V → V → Bool) : ℝ :=
  (if u ∈ targetHid G X_T Y_T then
    ∏ c ∈ (targetAnc G X_T Y_T).filter (G.dir u), wchi (b u c)
   else wchi (b u u)) *
  (∏ p ∈ (targetAllAnc G X_T Y_T).filter (fun p => G.dir p u), wchi (b p u))

private lemma charSign_sum_zero (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    (u : V) (b : V → V → Bool) :
    ∑ s : V → Bool, charSign G X_T Y_T u (Function.update b u s) = 0 := by
  dsimp only [charSign]
  have hPaIndep : ∀ s : V → Bool,
      (∏ p ∈ (targetAllAnc G X_T Y_T).filter (fun p => G.dir p u),
        wchi (Function.update b u s p u)) =
      ∏ p ∈ (targetAllAnc G X_T Y_T).filter (fun p => G.dir p u), wchi (b p u) := by
    intro s; apply Finset.prod_congr rfl; intro p hp
    have hpu : p ≠ u := fun h => G.acyclic u (Relation.TransGen.single (h ▸ (Finset.mem_filter.mp hp).2))
    rw [Function.update_of_ne hpu]
  simp_rw [hPaIndep, Function.update_self, ← Finset.sum_mul]
  suffices h0 : (∑ s : V → Bool,
      if u ∈ targetHid G X_T Y_T then
        ∏ c ∈ (targetAnc G X_T Y_T).filter (G.dir u), wchi (s c)
      else wchi (s u)) = 0 by
    rw [h0, zero_mul]
  by_cases huH : u ∈ targetHid G X_T Y_T
  · simp_rw [ite_eq_left huH]
    rcases exists_child_in_targetAnc huH with ⟨c₀, hc₀T, huc₀⟩
    have hc₀Mem : c₀ ∈ (targetAnc G X_T Y_T).filter (G.dir u) :=
      Finset.mem_filter.mpr ⟨hc₀T, huc₀⟩
    have hProd : ∀ s : V → Bool,
        (∏ c ∈ (targetAnc G X_T Y_T).filter (G.dir u), wchi (s c)) =
        ∏ c : V, if c ∈ (targetAnc G X_T Y_T).filter (G.dir u) then wchi (s c) else 1 := by
      intro s
      rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (c : V) (x : Bool) =>
      if c ∈ (targetAnc G X_T Y_T).filter (G.dir u) then wchi x else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
    simp_rw [ite_eq_left hc₀Mem]; rw [Fintype.sum_bool]; simp [wchi]
  · simp_rw [ite_eq_right huH]
    have hProd : ∀ s : V → Bool, wchi (s u) = ∏ c : V, if c = u then wchi (s c) else 1 := by
      intro s; simp
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (c : V) (x : Bool) => if c = u then wchi x else 1)]
    refine Finset.prod_eq_zero (Finset.mem_univ u) ?_
    simp_rw [ite_true]; rw [Fintype.sum_bool]; simp [wchi]

private noncomputable def projGuardLegs (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type}
    {u : V} (huT : u ∈ targetAnc G X_T Y_T)
    (a : ∀ v : V, PayDom G X_T Y_T Dom v) :
    LegAssign Dom (guardInc G X_T Y_T ⟨u, huT⟩) :=
  fun l => cast (by dsimp only [PayDom]; rw [dite_eq_left l.1.2]) (a l.1.1)

/-- Sign-character product `∏ u ∈ A, ((1/2^|V|) * charSign u b)` vanishes under `sumOn (Q \ J)`
whenever `A.Nonempty` and `¬ GuardCharPass G X_T Y_T p A`. -/
private lemma sumSign_zero_of_not_charPass {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V}
    (hAne : A.Nonempty) (hAQ : A ⊆ targetAnc G X_T Y_T ∩ (targetAllAnc G X_T Y_T \ p.2))
    (hNotPass : ¬ GuardCharPass G X_T Y_T p A)
    (base : V → V → Bool) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    sumOn (Q \ J)
      (fun b : V → V → Bool =>
        (∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        (∏ u ∈ A, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b))
      base = 0 := by
  dsimp only
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  -- Rewrite the `b`-dependent product as `∏ w : V, ∏ c : V, (wchi (b w c)) ^ exp w c`!
  let ownCond (w c : V) : Prop :=
    w ∈ A ∧ ((w ∈ H ∧ c ∈ T ∧ G.dir w c) ∨ (w ∉ H ∧ c = w))
  let parCond (w c : V) : Prop :=
    c ∈ A ∧ w ∈ W ∧ G.dir w c
  let exp (w c : V) : ℕ :=
    (if ownCond w c then 1 else 0) + (if parCond w c then 1 else 0)
  have hFactor : ∀ b : V → V → Bool,
      (∏ u ∈ A, charSign G X_T Y_T u b) = ∏ w : V, ∏ c : V, (wchi (b w c)) ^ exp w c := by
    intro b
    unfold charSign
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ u ∈ A, if u ∈ H then ∏ c ∈ T.filter (G.dir u), wchi (b u c) else wchi (b u u)) =
        ∏ w : V, ∏ c : V, (wchi (b w c)) ^ (if ownCond w c then 1 else 0) := by
      have hSub : ∀ u ∈ A,
          (if u ∈ H then ∏ c ∈ T.filter (G.dir u), wchi (b u c) else wchi (b u u)) =
          ∏ c : V, (wchi (b u c)) ^ (if ownCond u c then 1 else 0) := by
        intro u huA
        by_cases huH : u ∈ H
        · rw [ite_eq_left huH]
          have hE : ∀ c : V, (wchi (b u c)) ^ (if ownCond u c then 1 else 0) =
              if c ∈ T.filter (G.dir u) then wchi (b u c) else 1 := by
            intro c
            by_cases hc : c ∈ T.filter (G.dir u)
            · have hown : ownCond u c := ⟨huA, Or.inl ⟨huH, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩⟩
              rw [ite_eq_left hown, ite_eq_left hc, pow_one]
            · have hnot : ¬ ownCond u c := by
                rintro ⟨_, ⟨_, hcT, huc⟩ | ⟨hnh, _⟩⟩
                · exact hc (Finset.mem_filter.mpr ⟨hcT, huc⟩)
                · exact hnh huH
              rw [ite_eq_right hnot, ite_eq_right hc, pow_zero]
          simp_rw [hE]
          rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
        · rw [ite_eq_right huH]
          have hE : ∀ c : V, (wchi (b u c)) ^ (if ownCond u c then 1 else 0) =
              if c = u then wchi (b u c) else 1 := by
            intro c
            by_cases hcu : c = u
            · subst hcu
              have hown : ownCond c c := ⟨huA, Or.inr ⟨huH, rfl⟩⟩
              rw [ite_eq_left hown, ite_eq_left rfl, pow_one]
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
      apply Finset.prod_eq_one; intro c _
      have hnot : ¬ ownCond w c := fun h => hwNotA h.1
      rw [ite_eq_right hnot, pow_zero]
    have h2 : (∏ u ∈ A, ∏ p ∈ W.filter (fun p => G.dir p u), wchi (b p u)) =
        ∏ w : V, ∏ c : V, (wchi (b w c)) ^ (if parCond w c then 1 else 0) := by
      have hSub : ∀ c : V,
          (if c ∈ A then ∏ w ∈ W.filter (fun p => G.dir p c), wchi (b w c) else 1) =
          ∏ w : V, (wchi (b w c)) ^ (if parCond w c then 1 else 0) := by
        intro c
        by_cases hcA : c ∈ A
        · rw [ite_eq_left hcA]
          have hE : ∀ w : V, (wchi (b w c)) ^ (if parCond w c then 1 else 0) =
              if w ∈ W.filter (fun p => G.dir p c) then wchi (b w c) else 1 := by
            intro w
            by_cases hw : w ∈ W.filter (fun p => G.dir p c)
            · have hpar : parCond w c := ⟨hcA, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
              rw [ite_eq_left hpar, ite_eq_left hw, pow_one]
            · have hnot : ¬ parCond w c := fun ⟨_, hwW, hwc⟩ => hw (Finset.mem_filter.mpr ⟨hwW, hwc⟩)
              rw [ite_eq_right hnot, ite_eq_right hw, pow_zero]
          simp_rw [hE]
          rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
        · rw [ite_eq_right hcA]
          symm; apply Finset.prod_eq_one; intro w _
          have hnot : ¬ parCond w c := fun h => hcA h.1
          rw [ite_eq_right hnot, pow_zero]
      rw [Finset.prod_comm]
      simp_rw [← hSub]
      rw [Finset.prod_ite_mem Finset.univ, Finset.univ_inter]
    rw [h1, h2, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro w _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro c _
    rw [← pow_add]
  have hConstSplit : ∀ b : V → V → Bool,
      (∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        (∏ u ∈ A, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b) =
      ((∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        (∏ _u ∈ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V)) *
        (∏ w : V, ∏ c : V, (wchi (b w c)) ^ exp w c) := by
    intro b; rw [Finset.prod_mul_distrib, hFactor b]; ring
  rw [sumOn_congr (fun b _ => hConstSplit b), sumOn_mul_const_left (fun _ _ => rfl),
      sumOn_prod_coord (Q \ J) (fun w s => ∏ c : V, (wchi (s c)) ^ exp w c) base]
  -- Show there exists `w₀ ∈ Q \ J` and `c₀ : V` with `exp w₀ c₀ = 1`!
  have hExOdd : ∃ w₀ ∈ Q \ J, ∃ c₀ : V, exp w₀ c₀ = 1 := by
    by_contra hAll
    push Not at hAll
    apply hNotPass
    refine ⟨hAne, hAQ, ?_, ?_⟩
    · intro w hwQJ hwH c hcT hwc
      have hne := hAll w hwQJ c
      have hwW : w ∈ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwQJ).1).1
      have h1 : ownCond w c ↔ w ∈ A :=
        ⟨fun h => h.1, fun hwA => ⟨hwA, Or.inl ⟨hwH, hcT, hwc⟩⟩⟩
      have h2 : parCond w c ↔ c ∈ A :=
        ⟨fun h => h.1, fun hcA => ⟨hcA, hwW, hwc⟩⟩
      dsimp only [exp] at hne
      by_cases hwA : w ∈ A <;> by_cases hcA : c ∈ A
      · exact ⟨fun _ => hcA, fun _ => hwA⟩
      · exfalso; apply hne
        rw [ite_eq_left (h1.mpr hwA), ite_eq_right (fun h => hcA (h2.mp h))]
      · exfalso; apply hne
        rw [ite_eq_right (fun h => hwA (h1.mp h)), ite_eq_left (h2.mpr hcA)]
      · exact ⟨fun h => absurd h hwA, fun h => absurd h hcA⟩
    · intro w hwQJ hwNotH
      have hwW : w ∈ W := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwQJ).1).1
      refine ⟨?_, ?_⟩
      · intro hwA
        have hne := hAll w hwQJ w
        have hown : ownCond w w := ⟨hwA, Or.inr ⟨hwNotH, rfl⟩⟩
        have hnotpar : ¬ parCond w w := fun h => G.acyclic w (Relation.TransGen.single h.2.2)
        dsimp only [exp] at hne
        rw [ite_eq_left hown, ite_eq_right hnotpar] at hne
        exact hne rfl
      · intro c hcT hwc hcA
        have hne := hAll w hwQJ c
        have hcw : c ≠ w := fun h => G.acyclic w (Relation.TransGen.single (h ▸ hwc))
        have hnotown : ¬ ownCond w c := by
          rintro ⟨_, ⟨hh, _⟩ | ⟨_, hEq⟩⟩
          · exact hwNotH hh
          · exact hcw hEq
        have hpar : parCond w c := ⟨hcA, hwW, hwc⟩
        dsimp only [exp] at hne
        rw [ite_eq_right hnotown, ite_eq_left hpar] at hne
        exact hne rfl
  rcases hExOdd with ⟨w₀, hw₀, c₀, hexp1⟩
  suffices hZero : (∏ w ∈ Q \ J, ∑ s : V → Bool, ∏ c : V, (wchi (s c)) ^ exp w c) = 0 by
    rw [hZero, mul_zero, mul_zero]
  refine Finset.prod_eq_zero hw₀ ?_
  rw [← Fintype.prod_sum (fun (c : V) (x : Bool) => (wchi x) ^ exp w₀ c)]
  refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
  rw [hexp1, Fintype.sum_bool]; simp [wchi]

/-- Sign-character factor at the full target (`A = T`, `Q = T`, `J = X_T`, `base = false`) is `> 0`. -/
private lemma sumSign_target_pos (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) :
    0 < sumOn (targetHid G X_T Y_T)
      (fun b : V → V → Bool =>
        (∏ _u ∈ targetAnc G X_T Y_T \ targetAnc G X_T Y_T, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        (∏ u ∈ targetAnc G X_T Y_T, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b))
      (fun _ _ => false) := by
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  have hConst : ∀ b : V → V → Bool, (∀ v ∉ H, b v = fun _ => false) →
      (∏ u ∈ T, charSign G X_T Y_T u b) = 1 := by
    intro b hbase
    unfold charSign
    rw [Finset.prod_mul_distrib]
    have h1 : (∏ u ∈ T, if u ∈ H then ∏ c ∈ T.filter (G.dir u), wchi (b u c) else wchi (b u u)) =
        ∏ u ∈ H, ∏ c ∈ T.filter (G.dir u), wchi (b u c) := by
      have hSub : H ⊆ T := Finset.sdiff_subset
      rw [← Finset.prod_subset hSub]
      · apply Finset.prod_congr rfl; intro u hu; rw [ite_eq_left hu]
      · intro u _ huNotH
        rw [ite_eq_right huNotH, hbase u huNotH]; rfl
    have h2 : (∏ u ∈ T, ∏ p ∈ W.filter (fun p => G.dir p u), wchi (b p u)) =
        ∏ u ∈ T, ∏ p ∈ H.filter (fun p => G.dir p u), wchi (b p u) := by
      apply Finset.prod_congr rfl; intro u _
      have hSub : H.filter (fun p => G.dir p u) ⊆ W.filter (fun p => G.dir p u) :=
        Finset.filter_subset_filter _ (Finset.sdiff_subset.trans (targetAnc_subset_allAnc G X_T Y_T))
      symm; refine Finset.prod_subset hSub (fun p hp hpNotH => ?_)
      have hpNotH' : p ∉ H := fun hh => hpNotH (Finset.mem_filter.mpr ⟨hh, (Finset.mem_filter.mp hp).2⟩)
      rw [hbase p hpNotH']; rfl
    rw [h1, h2]
    have hSwap : (∏ u ∈ T, ∏ p ∈ H.filter (fun p => G.dir p u), wchi (b p u)) =
        ∏ p ∈ H, ∏ u ∈ T.filter (G.dir p), wchi (b p u) := by
      have hL : ∀ u ∈ T, (∏ p ∈ H.filter (fun p => G.dir p u), wchi (b p u)) =
          ∏ p ∈ H, if G.dir p u then wchi (b p u) else 1 := fun u _ => by
        rw [Finset.prod_filter]
      have hR : ∀ p ∈ H, (∏ u ∈ T.filter (G.dir p), wchi (b p u)) =
          ∏ u ∈ T, if G.dir p u then wchi (b p u) else 1 := fun p _ => by
        rw [Finset.prod_filter]
      rw [Finset.prod_congr rfl hL, Finset.prod_comm, Finset.prod_congr rfl hR]
    rw [hSwap, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro p _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro u _
    cases b p u <;> simp [wchi]
  have hSimpl : ∀ b : V → V → Bool, (∀ v ∉ H, b v = fun _ => false) →
      (∏ _u ∈ T \ T, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        (∏ u ∈ T, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b) =
      ∏ _u ∈ T, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V := by
    intro b hb
    rw [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.prod_mul_distrib, hConst b hb, mul_one]
  rw [sumOn_congr hSimpl, sumOn_const]
  have hCardPos : (0 : ℝ) < ((∏ _v ∈ H, Fintype.card (V → Bool) : ℕ) : ℝ) := by
    have : 0 < ∏ _v ∈ H, Fintype.card (V → Bool) := Finset.prod_pos (fun _ _ => Fintype.card_pos)
    exact Nat.cast_pos.mpr this
  have hProdPos : (0 : ℝ) < ∏ _u ∈ T, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V :=
    Finset.prod_pos (fun _ _ => by positivity)
  exact mul_pos hCardPos hProdPos

/-- Path-channel factor vanishes under `sumOn (Q \ J)` when a direct-cross witness `γ₀` exists! -/
private lemma sumPath_zero_of_pathGuard {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V}
    (hAQ : A ⊆ targetAllAnc G X_T Y_T \ p.2)
    {γ₀ : PathGuard G X_T Y_T}
    (hSrc : γ₀.src ∈ A \ (p.1 ∩ targetAllAnc G X_T Y_T))
    (hMid : ∀ i : Fin (γ₀.lenIdx.1 + 1), i.succ ≠ Fin.last (γ₀.lenIdx.1 + 1) →
      γ₀.vx i.succ ∈ (G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
        (p.1 ∩ targetAllAnc G X_T Y_T)) \ A)
    (hEndQA : γ₀.endB ∈ (targetAllAnc G X_T Y_T \ p.2) \ A)
    (hEndJ : γ₀.endB ∈ p.1 ∩ targetAllAnc G X_T Y_T)
    (hGate : γ₀.gate ∈ A)
    (base : V → PathGuard G X_T Y_T → Bool) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    sumOn (Q \ J)
      (fun c : V → PathGuard G X_T Y_T → Bool =>
        (∏ u ∈ Q \ A, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
        (∏ u ∈ A, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ)))
      base = 0 := by
  dsimp only
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  have hRewrite : ∀ c : V → PathGuard G X_T Y_T → Bool,
      (∏ u ∈ Q \ A, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
      (∏ u ∈ A, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ)) =
      ∏ γ : PathGuard G X_T Y_T,
        (∏ u ∈ Q \ A, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
        (∏ u ∈ A, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ)) := by
    intro c
    rw [Finset.prod_comm, Finset.prod_comm (s := A), ← Finset.prod_mul_distrib]
  rw [sumOn_congr (fun c _ => hRewrite c),
      sumOn_fun_prod (g := fun γ s =>
        (∏ u ∈ Q \ A, pathChanOne G X_T Y_T u γ s) *
        (∏ u ∈ A, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ s))]
  refine Finset.prod_eq_zero (Finset.mem_univ γ₀) ?_
  let b₀ : V → Bool := fun v => base v γ₀
  set k := γ₀.lenIdx.1
  -- All vertices `γ₀.vx i.succ` (`i : Fin (k + 1)`) lie in `Q \ A`!
  have hSuccMem : ∀ i : Fin (k + 1), γ₀.vx i.succ ∈ Q \ A := by
    intro i
    by_cases hl : i.succ = Fin.last (k + 1)
    · rw [hl]; exact hEndQA
    · have hm := hMid i hl
      exact Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).1,
        (Finset.mem_sdiff.mp hm).2⟩
  -- All vertices `γ₀.vx i.castSucc` (`i : Fin (k + 1)`) lie in `Q \ J`!
  have hCastMem : ∀ i : Fin (k + 1), γ₀.vx i.castSucc ∈ Q \ J := by
    intro i
    by_cases hi0 : i.1 = 0
    · have h0 : i.castSucc = 0 := Fin.ext hi0
      rw [h0]
      exact Finset.mem_sdiff.mpr ⟨hAQ (Finset.mem_sdiff.mp hSrc).1, (Finset.mem_sdiff.mp hSrc).2⟩
    · let j : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
      have hEq : j.succ = i.castSucc := Fin.ext (by simp [j]; omega)
      have hjNe : j.succ ≠ Fin.last (k + 1) := fun h => by
        have hv : i.1 = k + 1 := by rw [hEq] at h; exact congrArg Fin.val h
        omega
      have hm := hMid j hjNe
      rw [← hEq]
      exact Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).1,
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hm).1).2⟩
  -- Check the exact value of the integrand for any `s : V → Bool` matching `b₀` outside `Q \ J`!
  let S_succ : Finset V := Finset.univ.image (fun i : Fin (k + 1) => γ₀.vx i.succ)
  have hS_succ_sub : S_succ ⊆ Q \ A := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hSuccMem i
  have hEval : ∀ s : V → Bool,
      (∏ u ∈ Q \ A, pathChanOne G X_T Y_T u γ₀ s) *
      (∏ u ∈ A, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ₀ s) =
      (((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card * ((1 : ℝ) / 2) ^ A.card) *
      (if s γ₀.endB = false then 1 else 0) *
      ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
        ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ))) := by
    intro s
    have hQA_split : (∏ u ∈ Q \ A, pathChanOne G X_T Y_T u γ₀ s) =
        ((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card *
        ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ)) := by
      have hU : (Q \ A) = ((Q \ A) \ S_succ) ∪ S_succ := (Finset.sdiff_union_of_subset hS_succ_sub).symm
      have hD : Disjoint ((Q \ A) \ S_succ) S_succ := Finset.sdiff_disjoint
      conv_lhs => rw [hU, Finset.prod_union hD]
      congr 1
      · trans (∏ _u ∈ (Q \ A) \ S_succ, ((1 : ℝ) / 2))
        · apply Finset.prod_congr rfl; intro u hu
          apply pathChanOne_eq_half; intro i hi
          exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
        · exact Finset.prod_const _
      · rw [Finset.prod_image (fun a _ b _ h => Fin.succ_injective _ (γ₀.vx_injective h))]
        apply Finset.prod_congr rfl; intro i _
        exact pathChanOne_eq_binChan G X_T Y_T γ₀ i s
    have hA_split : (∏ u ∈ A, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ₀ s) =
        ((1 : ℝ) / 2) ^ A.card *
        (1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
        (if s γ₀.endB = false then 1 else 0) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      unfold pathMultOne
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' A γ₀.src, Finset.prod_ite_eq' A γ₀.gate,
          ite_eq_left (Finset.mem_sdiff.mp hSrc).1, ite_eq_left hGate]
      change ((1 : ℝ) / 2) ^ A.card *
        ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) * (if s γ₀.endB = false then 1 else 0)) = _
      ring
    rw [hQA_split, hA_split]; ring
  rw [sumOn_congr (fun s _ => hEval s)]
  -- Split `s γ₀.endB = b₀ γ₀.endB` (since `γ₀.endB ∈ J`, hence `γ₀.endB ∉ Q \ J`!).
  have hEndNotQJ : γ₀.endB ∉ Q \ J := fun h => (Finset.mem_sdiff.mp h).2 hEndJ
  by_cases hEndF : b₀ γ₀.endB = false
  · -- Gate is `1` for every `s` matching `b₀` outside `Q \ J`!
    let S_cast : Finset V := Finset.univ.image (fun i : Fin (k + 1) => γ₀.vx i.castSucc)
    have hS_cast_sub : S_cast ⊆ Q \ J := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hCastMem i
    have hSplitZ : Q \ J = ((Q \ J) \ S_cast) ∪ S_cast := (Finset.sdiff_union_of_subset hS_cast_sub).symm
    rw [hSplitZ, sumOn_union_disjoint Finset.sdiff_disjoint]
    suffices hInner : ∀ base' : V → Bool, base' γ₀.endB = false →
        sumOn S_cast (fun s =>
          (((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card * ((1 : ℝ) / 2) ^ A.card) *
          (if s γ₀.endB = false then 1 else 0) *
          ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
            ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ)))) base' = 0 by
      have hAll0 : ∀ a : V → Bool, (∀ v ∉ (Q \ J) \ S_cast, a v = b₀ v) →
          sumOn S_cast (fun s =>
            (((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card * ((1 : ℝ) / 2) ^ A.card) *
            (if s γ₀.endB = false then 1 else 0) *
            ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
              ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ)))) a = 0 := by
        intro a ha
        apply hInner a
        rw [ha γ₀.endB (fun h => hEndNotQJ (Finset.mem_sdiff.mp h).1)]
        exact hEndF
      change sumOn ((Q \ J) \ S_cast) _ b₀ = 0
      rw [sumOn_congr hAll0, sumOn_const, mul_zero]
    intro base' hEnd'
    have hEndNotCast : γ₀.endB ∉ S_cast := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
      have h1 := γ₀.vx_injective hi
      have h2 : i.1 = k + 1 := congrArg Fin.val h1
      omega
    have hGate1 : ∀ s : V → Bool, (∀ v ∉ S_cast, s v = base' v) →
        (((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card * ((1 : ℝ) / 2) ^ A.card) *
        (if s γ₀.endB = false then 1 else 0) *
        ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
          ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ))) =
        (((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card * ((1 : ℝ) / 2) ^ A.card) *
        ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
          ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ))) := by
      intro s hs
      rw [hs γ₀.endB hEndNotCast, hEnd', ite_eq_left rfl, mul_one]
    rw [sumOn_congr hGate1, sumOn_mul_const_left (fun _ _ => rfl)]
    suffices hCore : sumOn S_cast (fun s =>
        (1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
          ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ))) base' = 0 by
      rw [hCore, mul_zero]
    -- Reindex `sumOn S_cast` to `∑ s₀ : Bool, ∑ mid : Fin k → Bool, ...` via explicit bijection!
    let eCast : {s : V → Bool // ∀ v ∉ S_cast, s v = base' v} ≃ Bool × (Fin k → Bool) :=
      { toFun := fun s => (s.1 (γ₀.vx 0), fun i : Fin k => s.1 (γ₀.vx i.succ.castSucc))
        invFun := fun p =>
          ⟨fun v =>
            if h : ∃ i : Fin (k + 1), γ₀.vx i.castSucc = v then
              let i := Classical.choose h
              if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
            else base' v,
           fun v hv => by
            dsimp only
            have hnot : ¬ ∃ i : Fin (k + 1), γ₀.vx i.castSucc = v := fun ⟨i, hi⟩ =>
              hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
            rw [dite_eq_right hnot]⟩
        left_inv := fun ⟨s, hs⟩ => Subtype.ext (funext fun v => by
          dsimp only
          by_cases h : ∃ i : Fin (k + 1), γ₀.vx i.castSucc = v
          · rw [dite_eq_left h]
            set i := Classical.choose h
            have hiEq : γ₀.vx i.castSucc = v := Classical.choose_spec h
            by_cases hi0 : i.1 = 0
            · rw [dite_eq_left hi0]
              have h0 : i.castSucc = 0 := Fin.ext hi0
              rw [← hiEq, h0]
            · rw [dite_eq_right hi0]
              have h1 : (⟨i.1 - 1, by omega⟩ : Fin k).succ.castSucc = i.castSucc :=
                Fin.ext (by simp; omega)
              rw [h1, hiEq]
          · rw [dite_eq_right h]
            exact (hs v (fun hm => by
              rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩; exact h ⟨i, hi⟩)).symm)
        right_inv := fun ⟨s₀, mid⟩ => by
          dsimp only
          apply Prod.ext
          · have h0 : ∃ i : Fin (k + 1), γ₀.vx i.castSucc = γ₀.vx 0 := ⟨0, rfl⟩
            rw [dite_eq_left h0]
            have hc0 : (Classical.choose h0).1 = 0 :=
              congrArg Fin.val (γ₀.vx_injective (Classical.choose_spec h0))
            rw [dite_eq_left hc0]
          · funext j
            dsimp only
            have hj : ∃ i : Fin (k + 1), γ₀.vx i.castSucc = γ₀.vx j.succ.castSucc := ⟨j.succ, rfl⟩
            rw [dite_eq_left hj]
            have hcj : (Classical.choose hj).1 = j.1 + 1 :=
              congrArg Fin.val (γ₀.vx_injective (Classical.choose_spec hj))
            rw [dite_eq_right (by omega : (Classical.choose hj).1 ≠ 0)]
            congr 1; exact Fin.ext (by dsimp only; omega) }
    have hChainEq : ∀ s : {s : V → Bool // ∀ v ∉ S_cast, s v = base' v},
        (∏ i : Fin (k + 1), binChan (s.1 (γ₀.vx i.castSucc)) (s.1 (γ₀.vx i.succ))) =
        chainProd k (eCast s).1 (eCast s).2 false := by
      intro s
      have hGen : ∀ (m : ℕ) (f : Fin (m + 2) → Bool),
          f (Fin.last (m + 1)) = false →
          (∏ i : Fin (m + 1), binChan (f i.castSucc) (f i.succ)) =
          chainProd m (f 0) (fun j : Fin m => f j.succ.castSucc) false := by
        intro m
        induction m with
        | zero =>
          intro f hf
          rw [Fin.prod_univ_one]
          change binChan (f 0) (f (Fin.last 1)) = binChan (f 0) false
          rw [hf]
        | succ m ihm =>
          intro f hf
          rw [Fin.prod_univ_succ]
          dsimp only [chainProd]
          congr 1
          exact ihm (fun j => f j.succ) hf
      have hApp := hGen k (fun i => s.1 (γ₀.vx i)) (by
        change s.1 γ₀.endB = false
        rw [s.2 γ₀.endB hEndNotCast, hEnd'])
      exact hApp
    unfold sumOn
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun s : V → Bool => ∀ v ∉ S_cast, s v = base' v))]
    let eFilt : ↥(Finset.univ.filter (fun s : V → Bool => ∀ v ∉ S_cast, s v = base' v)) ≃
        {s : V → Bool // ∀ v ∉ S_cast, s v = base' v} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv (eFilt.trans eCast) _ (fun p : Bool × (Fin k → Bool) =>
      (1 - (2 : ℝ) ^ (k + 1) * wchi p.1) * chainProd k p.1 p.2 false) (fun x => by
        dsimp only [Equiv.trans_apply, eFilt]
        rw [hChainEq ⟨x.1, (Finset.mem_filter.mp x.2).2⟩]; rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    exact chain_cancel_zero k
  · -- Gate is `0` for every `s` matching `b₀` outside `Q \ J`!
    have hAll0 : ∀ s : V → Bool, (∀ v ∉ Q \ J, s v = b₀ v) →
        (((1 : ℝ) / 2) ^ ((Q \ A) \ S_succ).card * ((1 : ℝ) / 2) ^ A.card) *
        (if s γ₀.endB = false then 1 else 0) *
        ((1 - (2 : ℝ) ^ (k + 1) * wchi (s (γ₀.vx 0))) *
          ∏ i : Fin (k + 1), binChan (s (γ₀.vx i.castSucc)) (s (γ₀.vx i.succ))) = 0 := by
      intro s hs
      rw [hs γ₀.endB hEndNotQJ, ite_eq_right hEndF, mul_zero, zero_mul]
    change sumOn (Q \ J) _ b₀ = 0
    rw [sumOn_congr hAll0, sumOn_const, mul_zero]

/-- Path-channel factor at the full target (`A = T`, `Q = T`, `J = X_T`, `base = false`) is `> 0`. -/
private lemma sumPath_target_pos (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) :
    0 < sumOn (targetHid G X_T Y_T)
      (fun c : V → PathGuard G X_T Y_T → Bool =>
        (∏ u ∈ targetAnc G X_T Y_T \ targetAnc G X_T Y_T,
          ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
        (∏ u ∈ targetAnc G X_T Y_T,
          ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ)))
      (fun _ _ => false) := by
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  have hRw : ∀ c : V → PathGuard G X_T Y_T → Bool,
      (∏ u ∈ T \ T, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
      (∏ u ∈ T, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ)) =
      ∏ γ : PathGuard G X_T Y_T,
        ∏ u ∈ T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ) := by
    intro c; rw [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.prod_comm]
  rw [sumOn_congr (fun c _ => hRw c),
      sumOn_fun_prod (g := fun γ s => ∏ u ∈ T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ s)]
  refine Finset.prod_pos (fun γ _ => ?_)
  have hSimpl : ∀ s : V → Bool,
      (∏ u ∈ T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ s) =
      ((1 : ℝ) / 2) ^ T.card *
      (1 - (2 : ℝ) ^ γ.len * wchi (s γ.src)) *
      (if s γ.endB = false then 1 else 0) := by
    intro s
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    unfold pathMultOne
    have hSrcT : γ.src ∈ T := (Finset.mem_sdiff.mp γ.valid.1).1
    have hGateT : γ.gate ∈ T := γ.valid.2.2.1
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' T γ.src, Finset.prod_ite_eq' T γ.gate,
        ite_eq_left hSrcT, ite_eq_left hGateT]
    ring
  rw [sumOn_congr (fun s _ => hSimpl s)]
  have hFactor : ∀ s : V → Bool,
      ((1 : ℝ) / 2) ^ T.card * (1 - (2 : ℝ) ^ γ.len * wchi (s γ.src)) *
        (if s γ.endB = false then 1 else 0) =
      ((1 : ℝ) / 2) ^ T.card *
        ∏ v : V, (if v = γ.src then 1 - (2 : ℝ) ^ γ.len * wchi (s v) else 1) *
                 (if v = γ.endB then (if s v = false then 1 else 0) else 1) := by
    intro s; rw [Finset.prod_mul_distrib]; simp
  rw [sumOn_congr (fun s _ => hFactor s), sumOn_mul_const_left (fun _ _ => rfl),
      sumOn_prod_coord H (g := fun v x =>
        (if v = γ.src then 1 - (2 : ℝ) ^ γ.len * wchi x else 1) *
        (if v = γ.endB then (if x = false then 1 else 0) else 1))]
  refine mul_pos (by positivity) (mul_pos ?_ ?_)
  · refine Finset.prod_pos (fun v hv => ?_)
    have hvNeSrc : v ≠ γ.src := fun h => (Finset.mem_compl.mp hv) (h ▸ γ.valid.1)
    rw [ite_eq_right hvNeSrc, one_mul]
    by_cases hvEnd : v = γ.endB
    · rw [ite_eq_left hvEnd, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hvEnd]; norm_num
  · refine Finset.prod_pos (fun v _ => ?_)
    by_cases hvSrc : v = γ.src
    · subst hvSrc
      have hne : γ.src ≠ γ.endB := γ.src_ne_endB
      simp_rw [ite_true, ite_eq_right hne, mul_one]
      rw [Fintype.sum_bool]; simp only [wchi, Bool.false_eq_true, ↓reduceIte]; norm_num
    · by_cases hvEnd : v = γ.endB
      · subst hvEnd
        simp_rw [ite_eq_right hvSrc, one_mul, ite_true]
        rw [Fintype.sum_bool]; norm_num
      · simp_rw [ite_eq_right hvSrc, ite_eq_right hvEnd, mul_one]
        rw [Fintype.sum_bool]; norm_num

/-- 5-vertex collider guard factor vanishes under `sumOn (Q \ J)` on the exceptional 5-node pattern! -/
private lemma sumPat_zero_of_fivePat {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {p : Finset V × Finset V} {A : Finset V}
    {q₀ : FivePatGuard G X_T Y_T}
    (hA : A = {q₀.r, q₀.c})
    (hQ : targetAllAnc G X_T Y_T \ p.2 = Finset.univ)
    (hN : G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
      (p.1 ∩ targetAllAnc G X_T Y_T) = {q₀.r, q₀.s})
    (base : V → FivePatGuard G X_T Y_T → Bool) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    sumOn (Q \ J)
      (fun d : V → FivePatGuard G X_T Y_T → Bool =>
        (∏ u ∈ Q \ A, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
        (∏ u ∈ A, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q)))
      base = 0 := by
  dsimp only
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  have hRewrite : ∀ d : V → FivePatGuard G X_T Y_T → Bool,
      (∏ u ∈ Q \ A, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
      (∏ u ∈ A, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q)) =
      ∏ q : FivePatGuard G X_T Y_T,
        (∏ u ∈ Q \ A, patChanOne G X_T Y_T u q (fun v => d v q)) *
        (∏ u ∈ A, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q)) := by
    intro d
    rw [Finset.prod_comm, Finset.prod_comm (s := A), ← Finset.prod_mul_distrib]
  rw [sumOn_congr (fun d _ => hRewrite d),
      sumOn_fun_prod (g := fun q s =>
        (∏ u ∈ Q \ A, patChanOne G X_T Y_T u q s) *
        (∏ u ∈ A, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q s))]
  refine Finset.prod_eq_zero (Finset.mem_univ q₀) ?_
  set r := q₀.r
  set c := q₀.c
  set d := q₀.d
  set s := q₀.s
  set b := q₀.b
  have hq₀ := q₀.valid
  rcases hq₀ with ⟨_, hrd, hrs, hrb, hcd, _, hcb, hds, hdb, hsb, _, _, _, _, _, _, _, _⟩
  have hSubQJ : ({r, s} : Finset V) ⊆ Q \ J := by
    rw [← hN]
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨G.ancIn_subset Q J (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  have hdQA : d ∈ Q \ A := by
    rw [hQ, hA]
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
    exact ⟨hrd.symm, hcd.symm⟩
  have hbQA : b ∈ Q \ A := by
    rw [hQ, hA]
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
    exact ⟨hrb.symm, hcb.symm⟩
  have hdbSub : ({d, b} : Finset V) ⊆ Q \ A := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hEval : ∀ f : V → Bool,
      (∏ u ∈ Q \ A, patChanOne G X_T Y_T u q₀ f) *
      (∏ u ∈ A, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q₀ f) =
      (((1 : ℝ) / 2) ^ ((Q \ A) \ {d, b}).card * ((1 : ℝ) / 2) ^ A.card) *
      (if f b = false then 1 else 0) *
      ((1 - 4 * wchi (f r)) *
        (((1 : ℝ) + wchi (f r) * wchi (f s) * wchi (f d) / 2) / 2) *
        (((1 : ℝ) + wchi (f d) * wchi (f s) * wchi (f b) / 2) / 2)) := by
    intro f
    have hQA_split : (∏ u ∈ Q \ A, patChanOne G X_T Y_T u q₀ f) =
        ((1 : ℝ) / 2) ^ ((Q \ A) \ {d, b}).card *
        (((1 : ℝ) + wchi (f r) * wchi (f s) * wchi (f d) / 2) / 2) *
        (((1 : ℝ) + wchi (f d) * wchi (f s) * wchi (f b) / 2) / 2) := by
      have hU : Q \ A = ((Q \ A) \ {d, b}) ∪ {d, b} := (Finset.sdiff_union_of_subset hdbSub).symm
      conv_lhs => rw [hU, Finset.prod_union Finset.sdiff_disjoint]
      have hRest : (∏ u ∈ (Q \ A) \ {d, b}, patChanOne G X_T Y_T u q₀ f) =
          ((1 : ℝ) / 2) ^ ((Q \ A) \ {d, b}).card := by
        trans (∏ _u ∈ (Q \ A) \ {d, b}, ((1 : ℝ) / 2))
        · apply Finset.prod_congr rfl; intro u hu
          have hnot : u ∉ ({d, b} : Finset V) := (Finset.mem_sdiff.mp hu).2
          have hud : u ≠ d := fun h => hnot (by simp [h])
          have hub : u ≠ b := fun h => hnot (by simp [h])
          dsimp only [patChanOne]; rw [ite_eq_right hud, ite_eq_right hub]
        · exact Finset.prod_const _
      have hPair : (∏ u ∈ ({d, b} : Finset V), patChanOne G X_T Y_T u q₀ f) =
          (((1 : ℝ) + wchi (f r) * wchi (f s) * wchi (f d) / 2) / 2) *
          (((1 : ℝ) + wchi (f d) * wchi (f s) * wchi (f b) / 2) / 2) := by
        rw [Finset.prod_pair hdb]
        dsimp only [patChanOne]
        rw [ite_eq_left rfl, ite_eq_right hdb.symm, ite_eq_left rfl]
      rw [hRest, hPair]; ring
    have hA_split : (∏ u ∈ A, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q₀ f) =
        ((1 : ℝ) / 2) ^ A.card * (1 - 4 * wchi (f r)) * (if f b = false then 1 else 0) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      unfold patMultOne
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' A r, Finset.prod_ite_eq' A c,
          ite_eq_left (by rw [hA]; simp : r ∈ A), ite_eq_left (by rw [hA]; simp : c ∈ A)]
      ring
    rw [hQA_split, hA_split]; ring
  rw [sumOn_congr (fun f _ => hEval f)]
  have hSplitZ : Q \ J = ((Q \ J) \ {r, s}) ∪ {r, s} := (Finset.sdiff_union_of_subset hSubQJ).symm
  rw [hSplitZ, sumOn_union_disjoint Finset.sdiff_disjoint]
  suffices hInner : ∀ base' : V → Bool,
      sumOn ({r, s} : Finset V) (fun f =>
        (((1 : ℝ) / 2) ^ ((Q \ A) \ {d, b}).card * ((1 : ℝ) / 2) ^ A.card) *
        (if f b = false then 1 else 0) *
        ((1 - 4 * wchi (f r)) *
          (((1 : ℝ) + wchi (f r) * wchi (f s) * wchi (f d) / 2) / 2) *
          (((1 : ℝ) + wchi (f d) * wchi (f s) * wchi (f b) / 2) / 2))) base' = 0 by
    rw [sumOn_congr (fun a _ => hInner a), sumOn_const, mul_zero]
  intro base'
  have hrs' : r ≠ s := hrs
  have hsb' : b ≠ s := hsb.symm
  have hrb' : b ≠ r := hrb.symm
  have hds' : d ≠ s := hds
  have hrd' : d ≠ r := hrd.symm
  rw [sumOn_insert (Finset.notMem_singleton.mpr hrs')]
  have hS : ∀ x : Bool,
      sumOn ({s} : Finset V) (fun f =>
        (((1 : ℝ) / 2) ^ ((Q \ A) \ {d, b}).card * ((1 : ℝ) / 2) ^ A.card) *
        (if f b = false then 1 else 0) *
        ((1 - 4 * wchi (f r)) *
          (((1 : ℝ) + wchi (f r) * wchi (f s) * wchi (f d) / 2) / 2) *
          (((1 : ℝ) + wchi (f d) * wchi (f s) * wchi (f b) / 2) / 2)))
        (Function.update base' r x) =
      ∑ y : Bool,
        (((1 : ℝ) / 2) ^ ((Q \ A) \ {d, b}).card * ((1 : ℝ) / 2) ^ A.card) *
        (if base' b = false then 1 else 0) *
        ((1 - 4 * wchi x) *
          (((1 : ℝ) + wchi x * wchi y * wchi (base' d) / 2) / 2) *
          (((1 : ℝ) + wchi (base' d) * wchi y * wchi (base' b) / 2) / 2)) := by
    intro x
    rw [show ({s} : Finset V) = insert s ∅ from by ext v; simp,
        sumOn_insert (Finset.notMem_empty s)]
    simp_rw [sumOn_empty, Function.update_of_ne hrs',
      Function.update_of_ne hsb', Function.update_of_ne hrb',
      Function.update_of_ne hds', Function.update_of_ne hrd', Function.update_self]
  simp_rw [hS]
  by_cases hbF : base' b = false
  · simp_rw [hbF, ite_true, mul_one, ← Finset.mul_sum]
    rw [fivePat_cancel_zero (base' d), mul_zero]
  · simp_rw [ite_eq_right hbF, mul_zero, zero_mul, Finset.sum_const_zero]

/-- 5-vertex collider guard factor at the full target (`A = T`, `Q = T`, `J = X_T`, `base = false`) is `> 0`. -/
private lemma sumPat_target_pos (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V) :
    0 < sumOn (targetHid G X_T Y_T)
      (fun d : V → FivePatGuard G X_T Y_T → Bool =>
        (∏ u ∈ targetAnc G X_T Y_T \ targetAnc G X_T Y_T,
          ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
        (∏ u ∈ targetAnc G X_T Y_T,
          ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q)))
      (fun _ _ => false) := by
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  have hRw : ∀ d : V → FivePatGuard G X_T Y_T → Bool,
      (∏ u ∈ T \ T, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
      (∏ u ∈ T, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q)) =
      ∏ q : FivePatGuard G X_T Y_T,
        ∏ u ∈ T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q) := by
    intro d; rw [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.prod_comm]
  rw [sumOn_congr (fun d _ => hRw d),
      sumOn_fun_prod (g := fun q s => ∏ u ∈ T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q s)]
  refine Finset.prod_pos (fun q _ => ?_)
  set r := q.r
  set c := q.c
  set b := q.b
  have hq := q.valid
  rcases hq with ⟨_, _, _, hrb, _, _, _, _, _, _, _, _, _, _, _, _, hrH, hcT⟩
  have hSimpl : ∀ f : V → Bool,
      (∏ u ∈ T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q f) =
      ((1 : ℝ) / 2) ^ T.card * (1 - 4 * wchi (f r)) * (if f b = false then 1 else 0) := by
    intro f
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    unfold patMultOne
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' T r, Finset.prod_ite_eq' T c,
        ite_eq_left (Finset.mem_sdiff.mp hrH).1, ite_eq_left hcT]
    ring
  rw [sumOn_congr (fun f _ => hSimpl f)]
  have hFactor : ∀ f : V → Bool,
      ((1 : ℝ) / 2) ^ T.card * (1 - 4 * wchi (f r)) * (if f b = false then 1 else 0) =
      ((1 : ℝ) / 2) ^ T.card *
        ∏ v : V, (if v = r then 1 - 4 * wchi (f v) else 1) *
                 (if v = b then (if f v = false then 1 else 0) else 1) := by
    intro f; rw [Finset.prod_mul_distrib]; simp
  rw [sumOn_congr (fun f _ => hFactor f), sumOn_mul_const_left (fun _ _ => rfl),
      sumOn_prod_coord H (g := fun v x =>
        (if v = r then 1 - 4 * wchi x else 1) *
        (if v = b then (if x = false then 1 else 0) else 1))]
  refine mul_pos (by positivity) (mul_pos ?_ ?_)
  · refine Finset.prod_pos (fun v hv => ?_)
    have hvNeR : v ≠ r := fun h => (Finset.mem_compl.mp hv) (h ▸ hrH)
    rw [ite_eq_right hvNeR, one_mul]
    by_cases hvB : v = b
    · rw [ite_eq_left hvB, ite_eq_left rfl]; norm_num
    · rw [ite_eq_right hvB]; norm_num
  · refine Finset.prod_pos (fun v _ => ?_)
    by_cases hvr : v = r
    · subst hvr
      have hrb' : r ≠ b := hrb
      simp_rw [ite_true, ite_eq_right hrb', mul_one]
      rw [Fintype.sum_bool]; simp only [wchi, Bool.false_eq_true, ↓reduceIte]; norm_num
    · by_cases hvb : v = b
      · subst hvb
        simp_rw [ite_eq_right hvr, one_mul, ite_true]
        rw [Fintype.sum_bool]; norm_num
      · simp_rw [ite_eq_right hvr, ite_eq_right hvb, mul_one]
        rw [Fintype.sum_bool]; norm_num

/-! #### Payload Contraction Matching, Positive `guardModel`, & Main Countermodel Theorem -/

private lemma sumPay_eq_evalSubTN {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    {p : Finset V × Finset V} {A : Finset V}
    (hChar : GuardCharPass G X_T Y_T p A)
    (base : ∀ v : V, PayDom G X_T Y_T Dom v) :
    let W := targetAllAnc G X_T Y_T
    let J := p.1 ∩ W
    let Q := W \ p.2
    let q := toGuardPrem G X_T Y_T p A
    sumOn (Q \ J)
      (fun a : ∀ v : V, PayDom G X_T Y_T Dom v =>
        (∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (∏ u ∈ A, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
          (if hu : u ∈ targetAnc G X_T Y_T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0)))
      base =
    ((∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
     (∏ u ∈ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
     ((∏ u ∈ (Q \ J) \ A, Fintype.card (PayDom G X_T Y_T Dom u) : ℕ) : ℝ)) *
    evalSubTN (guardInc G X_T Y_T) F q.1 q.2
      (fun l => cast (by dsimp only [PayDom]; rw [dite_eq_left l.1.2]) (base l.1.1)) := by
  dsimp only
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set J := p.1 ∩ W
  set Q := W \ p.2
  set q := toGuardPrem G X_T Y_T p A
  have hAT : A ⊆ T := hChar.2.1.trans Finset.inter_subset_left
  have hAQ : A ⊆ Q := hChar.2.1.trans Finset.inter_subset_right
  have hMemH : ∀ u ∈ A \ J, u ∈ H := (guardCharPass_hid_and_reach hChar).1
  have hConstPull : ∀ a : ∀ v : V, PayDom G X_T Y_T Dom v,
      (∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (∏ u ∈ A, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
          (if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0)) =
      ((∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
       (∏ u ∈ A, (1 : ℝ) / payCard G X_T Y_T Dom u)) *
        (∏ u ∈ A, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0) := by
    intro a; rw [Finset.prod_mul_distrib]; ring
  rw [sumOn_congr (fun a _ => hConstPull a), sumOn_mul_const_left (fun _ _ => rfl)]
  -- Split `Q \ J = ((Q \ J) \ A) ∪ (A \ J)` (disjoint!).
  have hSplit : Q \ J = ((Q \ J) \ A) ∪ (A \ J) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hvQ, hvJ⟩ => by by_cases hvA : v ∈ A; exact Or.inr ⟨hvA, hvJ⟩; exact Or.inl ⟨⟨hvQ, hvJ⟩, hvA⟩,
           fun h => h.elim (fun h1 => h1.1) (fun h2 => ⟨hAQ h2.1, h2.2⟩)⟩
  have hDisjS : Disjoint ((Q \ J) \ A) (A \ J) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  conv_lhs => rw [hSplit, sumOn_union_disjoint hDisjS]
  -- Outer sum over `(Q \ J) \ A` is constant because no `v ∈ (Q \ J) \ A` is a leg of any `u ∈ A`!
  have hOutIndep : ∀ a : ∀ v : V, PayDom G X_T Y_T Dom v,
      (∀ v ∉ (Q \ J) \ A, a v = base v) →
      sumOn (A \ J) (fun a' => ∏ u ∈ A, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a') else 0) a =
      sumOn (A \ J) (fun a' => ∏ u ∈ A, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a') else 0) base := by
    intro a ha
    let eShift : {a' : ∀ v, PayDom G X_T Y_T Dom v // ∀ v ∉ A \ J, a' v = a v} ≃
        {a' : ∀ v, PayDom G X_T Y_T Dom v // ∀ v ∉ A \ J, a' v = base v} :=
      { toFun := fun x => ⟨fun v => if v ∈ A \ J then x.1 v else base v, fun v hv => by simp [hv]⟩
        invFun := fun y => ⟨fun v => if v ∈ A \ J then y.1 v else a v, fun v hv => by simp [hv]⟩
        left_inv := fun x => Subtype.ext (funext fun v => by
          dsimp only; by_cases hv : v ∈ A \ J
          · simp [hv]
          · simp [hv, x.2 v hv])
        right_inv := fun y => Subtype.ext (funext fun v => by
          dsimp only; by_cases hv : v ∈ A \ J
          · simp [hv]
          · simp [hv, y.2 v hv]) }
    unfold sumOn
    conv_lhs => rw [← Finset.sum_coe_sort]
    conv_rhs => rw [← Finset.sum_coe_sort]
    let e1 : ↥(Finset.univ.filter (fun a' : ∀ v, PayDom G X_T Y_T Dom v => ∀ v ∉ A \ J, a' v = a v)) ≃
        {a' : ∀ v, PayDom G X_T Y_T Dom v // ∀ v ∉ A \ J, a' v = a v} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e2 : ↥(Finset.univ.filter (fun a' : ∀ v, PayDom G X_T Y_T Dom v => ∀ v ∉ A \ J, a' v = base v)) ≃
        {a' : ∀ v, PayDom G X_T Y_T Dom v // ∀ v ∉ A \ J, a' v = base v} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply Fintype.sum_equiv ((e1.trans eShift).trans e2.symm)
    intro x
    apply Finset.prod_congr rfl; intro u huA
    have huT : u ∈ T := hAT huA
    rw [dite_eq_left huT, dite_eq_left huT]
    apply congrArg (F ⟨u, huT⟩)
    funext ⟨l, hlInc⟩
    dsimp only [projGuardLegs, Equiv.trans_apply, Equiv.symm, Equiv.coe_fn_mk, e1, e2, eShift]
    by_cases hlAJ : l.1 ∈ A \ J
    · rw [ite_eq_left hlAJ]
    · rw [ite_eq_right hlAJ]
      have hl1 : x.1 l.1 = a l.1 := (Finset.mem_filter.mp x.2).2 l.1 hlAJ
      have hlNotOut : l.1 ∉ (Q \ J) \ A := by
        intro hmem
        rcases Finset.mem_sdiff.mp hmem with ⟨hlQJ, hlNotA⟩
        rcases (Finset.mem_filter.mp hlInc).2 with hEq | hdir
        · exact hlNotA (hEq ▸ huA)
        · exact hlNotA ((hChar.2.2.1 l.1 hlQJ l.2 u huT hdir).mpr huA)
      rw [hl1, ha l.1 hlNotOut]
  rw [sumOn_congr hOutIndep, sumOn_const]
  -- Match `sumOn (A \ J)` with `evalSubTN`!
  have hIntSub : (A \ J).subtype (· ∈ H) ⊆ q.1.biUnion (guardInc G X_T Y_T) := by
    intro w hw
    have hwAJ : w.1 ∈ A \ J := Finset.mem_subtype.mp hw
    refine Finset.mem_biUnion.mpr ⟨⟨w.1, hAT (Finset.mem_sdiff.mp hwAJ).1⟩,
      Finset.mem_subtype.mpr (Finset.mem_sdiff.mp hwAJ).1, by simp [guardInc]⟩
  have hW_eq : (q.1.biUnion (guardInc G X_T Y_T)) \ q.2 = (A \ J).subtype (· ∈ H) :=
    Finset.sdiff_sdiff_eq_self hIntSub
  have hInner :
      sumOn (A \ J) (fun a' => ∏ u ∈ A, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a') else 0) base =
      evalSubTN (guardInc G X_T Y_T) F q.1 q.2
        (fun l => cast (by dsimp only [PayDom]; rw [dite_eq_left l.1.2]) (base l.1.1)) := by
    let eLeg : ↥(Finset.univ.filter (fun a' : ∀ v, PayDom G X_T Y_T Dom v => ∀ v ∉ A \ J, a' v = base v)) ≃
        LegAssign Dom ((q.1.biUnion (guardInc G X_T Y_T)) \ q.2) :=
      { toFun := fun x l =>
          cast (by dsimp only [PayDom]; rw [dite_eq_left l.1.2]) (x.1 l.1.1)
        invFun := fun w =>
          ⟨fun v =>
            if h : v ∈ A \ J then
              cast (by dsimp only [PayDom]; rw [dite_eq_left (hMemH v h)])
                (w ⟨⟨v, hMemH v h⟩, by rw [hW_eq]; exact Finset.mem_subtype.mpr h⟩)
            else base v,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩⟩
        left_inv := fun x => Subtype.ext (funext fun v => by
          dsimp only
          by_cases hv : v ∈ A \ J
          · simp [hv]
          · rw [dite_eq_right hv]; exact ((Finset.mem_filter.mp x.2).2 v hv).symm)
        right_inv := fun w => funext fun l => by
          have hlAJ : l.1.1 ∈ A \ J := Finset.mem_subtype.mp (hW_eq ▸ l.2)
          simp [hlAJ] }
    unfold sumOn evalSubTN
    rw [← Finset.sum_coe_sort]
    refine Fintype.sum_equiv eLeg _ _ (fun x => ?_)
    have hProdEq : (∏ u ∈ A, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu x.1) else 0) =
        ∏ e : q.1, F e.1 (projGuardLegs G X_T Y_T e.1.2 x.1) := by
      rw [← Finset.prod_coe_sort A]
      refine Finset.prod_bij (fun u _ => ⟨⟨u.1, hAT u.2⟩, Finset.mem_subtype.mpr u.2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : q.1 => z.1.1) h))
        (fun e _ => ⟨⟨e.1.1, Finset.mem_subtype.mp e.2⟩, Finset.mem_univ _, Subtype.ext (Subtype.ext rfl)⟩)
        (fun u _ => by rw [dite_eq_left (hAT u.2)])
    rw [hProdEq]
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (F e.1)
    funext l
    dsimp only [projGuardLegs, eLeg]
    by_cases hlO : l.1 ∈ q.2
    · rw [dite_eq_left hlO]
      have hlNotAJ : l.1.1 ∉ A \ J := fun hm => by
        have hInW : l.1 ∈ (q.1.biUnion (guardInc G X_T Y_T)) \ q.2 := by
          rw [hW_eq]; exact Finset.mem_subtype.mpr hm
        exact (Finset.mem_sdiff.mp hInW).2 hlO
      rw [(Finset.mem_filter.mp x.2).2 l.1.1 hlNotAJ]
    · rw [dite_eq_right hlO]; rfl
  rw [hInner]; ring

private lemma sumPay_target_eq_evalFullTN {G : SemiMarkovianGraph V Empty} {X_T Y_T : Finset V}
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (base : ∀ v : V, PayDom G X_T Y_T Dom v) :
    sumOn (targetHid G X_T Y_T)
      (fun a : ∀ v : V, PayDom G X_T Y_T Dom v =>
        (∏ u ∈ targetAnc G X_T Y_T \ targetAnc G X_T Y_T, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (∏ u ∈ targetAnc G X_T Y_T, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
          (if hu : u ∈ targetAnc G X_T Y_T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0)))
      base =
    (∏ u ∈ targetAnc G X_T Y_T, (1 : ℝ) / payCard G X_T Y_T Dom u) *
    evalFullTN (guardInc G X_T Y_T) F ∅ emptyLegAssign := by
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  have hConstPull : ∀ a : ∀ v : V, PayDom G X_T Y_T Dom v,
      (∏ u ∈ T \ T, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (∏ u ∈ T, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
          (if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0)) =
      (∏ u ∈ T, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (∏ u ∈ T, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0) := by
    intro a; rw [Finset.sdiff_self, Finset.prod_empty, one_mul, Finset.prod_mul_distrib]
  rw [sumOn_congr (fun a _ => hConstPull a), sumOn_mul_const_left (fun _ _ => rfl)]
  congr 1
  have hW_full : ((Finset.univ : Finset (GuardE G X_T Y_T)).biUnion (guardInc G X_T Y_T)) \ ∅ = Finset.univ := by
    rw [Finset.sdiff_empty]
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, guardInc, Finset.mem_filter]
    exact ⟨⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩, Or.inl rfl⟩
  let eLeg : ↥(Finset.univ.filter (fun a' : ∀ v, PayDom G X_T Y_T Dom v => ∀ v ∉ H, a' v = base v)) ≃
      LegAssign Dom (((Finset.univ : Finset (GuardE G X_T Y_T)).biUnion (guardInc G X_T Y_T)) \ ∅) :=
    { toFun := fun x l => cast (by dsimp only [PayDom]; rw [dite_eq_left l.1.2]) (x.1 l.1.1)
      invFun := fun w =>
        ⟨fun v =>
          if h : v ∈ H then
            cast (by dsimp only [PayDom]; rw [dite_eq_left h])
              (w ⟨⟨v, h⟩, by rw [hW_full]; exact Finset.mem_univ _⟩)
          else base v,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩⟩
      left_inv := fun x => Subtype.ext (funext fun v => by
        dsimp only
        by_cases hv : v ∈ H
        · simp [hv]
        · rw [dite_eq_right hv]; exact ((Finset.mem_filter.mp x.2).2 v hv).symm)
      right_inv := fun w => funext fun l => by
        have hl : l.1.1 ∈ H := l.1.2
        dsimp only
        split_ifs with h
        · rw [cast_cast, cast_eq]
        · exact absurd hl h }
  unfold sumOn evalFullTN evalSubTN
  rw [← Finset.sum_coe_sort]
  refine Fintype.sum_equiv eLeg _ _ (fun x => ?_)
  have hProdEq : (∏ u ∈ T, if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu x.1) else 0) =
      ∏ e : (Finset.univ : Finset (GuardE G X_T Y_T)), F e.1 (projGuardLegs G X_T Y_T e.1.2 x.1) := by
    rw [← Finset.prod_coe_sort T]
    refine Finset.prod_bij (fun u _ => ⟨u, Finset.mem_univ u⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.1, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun u _ => by rw [dite_eq_left u.2])
  rw [hProdEq]
  apply Finset.prod_congr rfl; intro e _
  apply congrArg (F e.1)
  funext l
  dsimp only [projGuardLegs, eLeg]
  rw [dite_eq_right (Finset.notMem_empty l.1)]
  rfl

/-- Baseline kernel `base_u o` of the unified guard model. -/
private noncomputable def guardBase (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (u : V)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) : ℝ :=
  ((1 : ℝ) / payCard G X_T Y_T Dom u) *
  ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
  (∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => (o v).2.2.1 γ)) *
  (∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => (o v).2.2.2 q))

/-- Perturbation kernel `pert_u F o` of the unified guard model (`0` outside `T`). -/
private noncomputable def guardPert (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (u : V)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) : ℝ :=
  if hu : u ∈ targetAnc G X_T Y_T then
    (((1 : ℝ) / payCard G X_T Y_T Dom u) * F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu (fun v => (o v).1))) *
    (((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u (fun v => (o v).2.1)) *
    (∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => (o v).2.2.1 γ)) *
    (∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => (o v).2.2.2 q))
  else 0

private lemma guardBase_sum_one (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (u : V)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) :
    ∑ x : (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool)).Dom u,
      guardBase G X_T Y_T u (Function.update o u x) = 1 := by
  have hUpd : ∀ x : PayDom G X_T Y_T Dom u × (V → Bool) × (PathGuard G X_T Y_T → Bool) ×
      (FivePatGuard G X_T Y_T → Bool),
      guardBase G X_T Y_T u (Function.update o u x) =
      ((1 : ℝ) / payCard G X_T Y_T Dom u) *
      ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
      (∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (Function.update (fun v => (o v).2.2.1 γ) u (x.2.2.1 γ))) *
      (∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (Function.update (fun v => (o v).2.2.2 q) u (x.2.2.2 q))) := by
    intro x
    unfold guardBase
    congr 1
    · congr 1
      apply Finset.prod_congr rfl; intro γ _
      congr 1; funext v; by_cases h : v = u
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
    · apply Finset.prod_congr rfl; intro q _
      congr 1; funext v; by_cases h : v = u
      · subst h; simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
  change ∑ x : PayDom G X_T Y_T Dom u × (V → Bool) × (PathGuard G X_T Y_T → Bool) ×
      (FivePatGuard G X_T Y_T → Bool), _ = 1
  simp_rw [hUpd]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  have hPat : (∑ x3 : FivePatGuard G X_T Y_T → Bool,
      ∏ q : FivePatGuard G X_T Y_T,
        patChanOne G X_T Y_T u q (Function.update (fun v => (o v).2.2.2 q) u (x3 q))) = 1 := by
    rw [← Fintype.prod_sum (fun (q : FivePatGuard G X_T Y_T) (b : Bool) =>
      patChanOne G X_T Y_T u q (Function.update (fun v => (o v).2.2.2 q) u b))]
    exact Finset.prod_eq_one (fun q _ => patChanOne_sum_one G X_T Y_T u q _)
  have hPath : (∑ x2 : PathGuard G X_T Y_T → Bool,
      ∏ γ : PathGuard G X_T Y_T,
        pathChanOne G X_T Y_T u γ (Function.update (fun v => (o v).2.2.1 γ) u (x2 γ))) = 1 := by
    rw [← Fintype.prod_sum (fun (γ : PathGuard G X_T Y_T) (b : Bool) =>
      pathChanOne G X_T Y_T u γ (Function.update (fun v => (o v).2.2.1 γ) u b))]
    exact Finset.prod_eq_one (fun γ _ => pathChanOne_sum_one G X_T Y_T u γ _)
  have hSign : (∑ _x1 : V → Bool, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
    push_cast; field_simp [ne_of_gt hpos]
  have hPay : (∑ _x0 : PayDom G X_T Y_T Dom u, (1 : ℝ) / payCard G X_T Y_T Dom u) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold payCard
    by_cases huH : u ∈ targetHid G X_T Y_T
    · rw [dite_eq_left huH, payDom_card_eq_dom huH]
      have hpos : (0 : ℝ) < (Fintype.card (Dom ⟨u, huH⟩) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      field_simp [ne_of_gt hpos]
    · rw [dite_eq_right huH, payDom_card_eq_one huH]; norm_num
  simp_rw [hPat, mul_one]
  have h2 : (∑ x2 : PathGuard G X_T Y_T → Bool,
        ((1 : ℝ) / payCard G X_T Y_T Dom u) * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        ∏ γ : PathGuard G X_T Y_T,
          pathChanOne G X_T Y_T u γ (Function.update (fun v => (o v).2.2.1 γ) u (x2 γ))) =
      ((1 : ℝ) / payCard G X_T Y_T Dom u) * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) := by
    rw [← Finset.mul_sum, hPath, mul_one]
  have h1 : (∑ _x1 : V → Bool, ((1 : ℝ) / payCard G X_T Y_T Dom u) * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V)) =
      (1 : ℝ) / payCard G X_T Y_T Dom u := by
    rw [← Finset.mul_sum, hSign, mul_one]
  simp_rw [h2, h1]
  exact hPay

private lemma guardPert_sum_zero (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (u : V)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) :
    ∑ x : (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool)).Dom u,
      guardPert G X_T Y_T F u (Function.update o u x) = 0 := by
  by_cases huT : u ∈ targetAnc G X_T Y_T
  · change ∑ x : PayDom G X_T Y_T Dom u × (V → Bool) × (PathGuard G X_T Y_T → Bool) ×
        (FivePatGuard G X_T Y_T → Bool), _ = 0
    have hUpd : ∀ x : PayDom G X_T Y_T Dom u × (V → Bool) × (PathGuard G X_T Y_T → Bool) ×
        (FivePatGuard G X_T Y_T → Bool),
        guardPert G X_T Y_T F u (Function.update o u x) =
        ((((1 : ℝ) / payCard G X_T Y_T Dom u) *
            F ⟨u, huT⟩ (projGuardLegs G X_T Y_T huT (Function.update (fun v => (o v).1) u x.1))) *
          ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          (∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) *
            pathMultOne G X_T Y_T u γ (Function.update (fun v => (o v).2.2.1 γ) u (x.2.2.1 γ))) *
          (∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) *
            patMultOne G X_T Y_T u q (Function.update (fun v => (o v).2.2.2 q) u (x.2.2.2 q)))) *
        charSign G X_T Y_T u (Function.update (fun v => (o v).2.1) u x.2.1) := by
      intro x
      unfold guardPert; rw [dite_eq_left huT]
      have h1 : (fun v => ((Function.update o u x) v).1) = Function.update (fun v => (o v).1) u x.1 := by
        funext v; by_cases h : v = u
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h2 : (fun v => ((Function.update o u x) v).2.1) = Function.update (fun v => (o v).2.1) u x.2.1 := by
        funext v; by_cases h : v = u
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h3 : ∀ γ, (fun v => ((Function.update o u x) v).2.2.1 γ) =
          Function.update (fun v => (o v).2.2.1 γ) u (x.2.2.1 γ) := fun γ => by
        funext v; by_cases h : v = u
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      have h4 : ∀ q, (fun v => ((Function.update o u x) v).2.2.2 q) =
          Function.update (fun v => (o v).2.2.2 q) u (x.2.2.2 q) := fun q => by
        funext v; by_cases h : v = u
        · subst h; simp
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      simp_rw [h1, h2, h3, h4]; ring
    simp_rw [hUpd]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro x0 _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro x23 _
    dsimp only
    rw [← Finset.mul_sum, charSign_sum_zero G X_T Y_T u, mul_zero]
  · apply Finset.sum_eq_zero; intro x _
    unfold guardPert; rw [dite_eq_right huT]

private lemma guardBase_pos (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (u : V)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) :
    0 < guardBase G X_T Y_T u o := by
  unfold guardBase
  have hPay : 0 < payCard G X_T Y_T Dom u := by
    unfold payCard; split_ifs
    · exact Nat.cast_pos.mpr Fintype.card_pos
    · norm_num
  have hPath : 0 < ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => (o v).2.2.1 γ) :=
    Finset.prod_pos (fun γ _ => lt_of_lt_of_le (by norm_num) (pathChanOne_ge_quarter G X_T Y_T u γ _))
  have hPat : 0 < ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => (o v).2.2.2 q) :=
    Finset.prod_pos (fun q _ => lt_of_lt_of_le (by norm_num) (patChanOne_ge_quarter G X_T Y_T u q _))
  exact mul_pos (mul_pos (mul_pos (one_div_pos.mpr hPay) (by positivity)) hPath) hPat

/-- Build the strictly positive `CausalModel` for parameter `t` and tensor family `F` whenever
`guardBase + t * guardPert > 0` everywhere. -/
private noncomputable def guardModel (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (t : ℝ) (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (hPos : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T F u o) :
    CausalModel G (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool)) where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV u o _ := guardBase G X_T Y_T u o + t * guardPert G X_T Y_T F u o
  pV_nonneg u o _ := le_of_lt (hPos u o)
  pV_local u o₁ o₂ _ _ hu hpa _ := by
    have hBaseEq : guardBase G X_T Y_T u o₁ = guardBase G X_T Y_T u o₂ := by
      unfold guardBase
      congr 1
      · congr 1
        apply Finset.prod_congr rfl; intro γ _
        exact pathChanOne_local G X_T Y_T u γ (congrArg (fun z => z.2.2.1 γ) hu)
          (fun w hw => congrArg (fun z => z.2.2.1 γ) (hpa w hw))
      · apply Finset.prod_congr rfl; intro q _
        exact patChanOne_local G X_T Y_T u q (congrArg (fun z => z.2.2.2 q) hu)
          (fun w hw => congrArg (fun z => z.2.2.2 q) (hpa w hw))
    have hPertEq : guardPert G X_T Y_T F u o₁ = guardPert G X_T Y_T F u o₂ := by
      unfold guardPert
      by_cases huT : u ∈ targetAnc G X_T Y_T
      · rw [dite_eq_left huT, dite_eq_left huT]
        have hF : F ⟨u, huT⟩ (projGuardLegs G X_T Y_T huT (fun v => (o₁ v).1)) =
            F ⟨u, huT⟩ (projGuardLegs G X_T Y_T huT (fun v => (o₂ v).1)) := by
          apply congrArg (F ⟨u, huT⟩); funext l
          dsimp only [projGuardLegs]
          have hEqO : o₁ l.1.1 = o₂ l.1.1 := by
            rcases (Finset.mem_filter.mp l.2).2 with hEq | hdir
            · exact hEq ▸ hu
            · exact hpa l.1.1 hdir
          rw [hEqO]
        have hC : charSign G X_T Y_T u (fun v => (o₁ v).2.1) =
            charSign G X_T Y_T u (fun v => (o₂ v).2.1) := by
          unfold charSign
          dsimp only
          congr 1
          · rw [hu]
          · apply Finset.prod_congr rfl; intro p hp
            rw [hpa p (Finset.mem_filter.mp hp).2]
        have hP1 : (∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => (o₁ v).2.2.1 γ)) =
            ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => (o₂ v).2.2.1 γ) := by
          apply Finset.prod_congr rfl; intro γ _
          congr 1; unfold pathMultOne; dsimp only
          congr 1
          · by_cases h : u = γ.src
            · rw [ite_eq_left h, ite_eq_left h, hu]
            · rw [ite_eq_right h, ite_eq_right h]
          · by_cases h : u = γ.gate
            · rw [ite_eq_left h, ite_eq_left h]
              simp only [hpa γ.endB (h ▸ γ.valid.2.2.2)]
            · rw [ite_eq_right h, ite_eq_right h]
        have hP2 : (∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => (o₁ v).2.2.2 q)) =
            ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => (o₂ v).2.2.2 q) := by
          apply Finset.prod_congr rfl; intro q _
          rcases q with ⟨r, c, d, s₀, b, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbc, _, _⟩⟩
          congr 1; dsimp only [patMultOne]
          congr 1
          · by_cases h : u = r
            · rw [ite_eq_left h, ite_eq_left h, hu]
            · rw [ite_eq_right h, ite_eq_right h]
          · by_cases h : u = c
            · rw [ite_eq_left h, ite_eq_left h]
              simp only [hpa b (h ▸ hbc)]
            · rw [ite_eq_right h, ite_eq_right h]
        rw [hF, hC, hP1, hP2]
      · rw [dite_eq_right huT, dite_eq_right huT]
    rw [hBaseEq, hPertEq]
  pV_sum_one u o _ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, guardBase_sum_one, guardPert_sum_zero]
    ring

/-- Uniform positivity threshold `tMax > 0` for two finite perturbations of a strictly positive baseline. -/
private lemma exists_pos_tMax_of_fintype {α : Type} [Fintype α]
    (b p₁ p₂ : α → ℝ) (hb : ∀ x, 0 < b x) :
    ∃ tMax : ℝ, 0 < tMax ∧
      ∀ t : ℝ, 0 < t → t < tMax →
        (∀ x, 0 < b x + t * p₁ x) ∧ (∀ x, 0 < b x + t * p₂ x) := by
  let M : ℝ := 1 + ∑ x : α, (|p₁ x| + |p₂ x|)
  have hMpos : 0 < M := by
    have hsum : 0 ≤ ∑ x : α, (|p₁ x| + |p₂ x|) :=
      Finset.sum_nonneg (fun x _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    linarith
  have hMge1 : ∀ x : α, |p₁ x| < M := fun x => by
    have hle : |p₁ x| + |p₂ x| ≤ ∑ y : α, (|p₁ y| + |p₂ y|) :=
      Finset.single_le_sum (f := fun y : α => |p₁ y| + |p₂ y|)
        (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ x)
    have h2 := abs_nonneg (p₂ x)
    dsimp only [M]; linarith
  have hMge2 : ∀ x : α, |p₁ x| + |p₂ x| < M := fun x => by
    have hle : |p₁ x| + |p₂ x| ≤ ∑ y : α, (|p₁ y| + |p₂ y|) :=
      Finset.single_le_sum (f := fun y : α => |p₁ y| + |p₂ y|)
        (fun y _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ x)
    dsimp only [M]; linarith
  by_cases hne : Nonempty α
  · rcases hne with ⟨x₀⟩
    have hUne : (Finset.univ : Finset α).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
    let mMin : ℝ := Finset.univ.inf' hUne b
    have hmPos : 0 < mMin := (Finset.lt_inf'_iff hUne).mpr (fun x _ => hb x)
    have hmLe : ∀ x : α, mMin ≤ b x := fun x => Finset.inf'_le b (Finset.mem_univ x)
    refine ⟨mMin / M, div_pos hmPos hMpos, fun t ht0 htlt => ⟨fun x => ?_, fun x => ?_⟩⟩
    · have h1 := hMge1 x
      have htm : t * |p₁ x| < mMin := by
        calc t * |p₁ x| < t * M := mul_lt_mul_of_pos_left h1 ht0
          _ < (mMin / M) * M := mul_lt_mul_of_pos_right htlt hMpos
          _ = mMin := div_mul_cancel₀ mMin (ne_of_gt hMpos)
      have hneg : -(t * |p₁ x|) ≤ t * p₁ x := by
        have := neg_abs_le (p₁ x); nlinarith
      linarith [hmLe x]
    · have h2 : |p₂ x| < M := by
        have h1 := abs_nonneg (p₁ x)
        linarith [hMge2 x]
      have htm : t * |p₂ x| < mMin := by
        calc t * |p₂ x| < t * M := mul_lt_mul_of_pos_left h2 ht0
          _ < (mMin / M) * M := mul_lt_mul_of_pos_right htlt hMpos
          _ = mMin := div_mul_cancel₀ mMin (ne_of_gt hMpos)
      have hneg : -(t * |p₂ x|) ≤ t * p₂ x := by
        have := neg_abs_le (p₂ x); nlinarith
      linarith [hmLe x]
  · exact ⟨1, one_pos, fun _ _ _ => ⟨fun x => False.elim (hne ⟨x⟩), fun x => False.elim (hne ⟨x⟩)⟩⟩

/-- Coefficient of `t ^ A.card` in the expansion of `sumOverSet Z (guardModel.Q Q)`. -/
private noncomputable def guardTermCoeff (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (Q Z : Finset V) (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (A : Finset V)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) : ℝ :=
  sumOn Z (fun a : ∀ v, PayDom G X_T Y_T Dom v => (∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
    (∏ u ∈ A, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
      (if hu : u ∈ targetAnc G X_T Y_T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0))) (fun v => (o v).1) *
  sumOn Z (fun b : V → V → Bool => (∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
    (∏ u ∈ A, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b)) (fun v => (o v).2.1) *
  sumOn Z (fun c : V → PathGuard G X_T Y_T → Bool =>
    (∏ u ∈ Q \ A, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
    (∏ u ∈ A, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ))) (fun v => (o v).2.2.1) *
  sumOn Z (fun d : V → FivePatGuard G X_T Y_T → Bool =>
    (∏ u ∈ Q \ A, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
    (∏ u ∈ A, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q))) (fun v => (o v).2.2.2)

private lemma guardModel_expandQ (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (Q Z : Finset V) (t : ℝ)
    (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (hPos : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T F u o)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) :
    sumOverSet Z ((guardModel G X_T Y_T t F hPos).Q Q) o =
      ∑ A ∈ (targetAnc G X_T Y_T ∩ Q).powerset, t ^ A.card * guardTermCoeff G X_T Y_T Q Z F A o := by
  set T := targetAnc G X_T Y_T
  have hProdExp : ∀ o' : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool)
      (PathGuard G X_T Y_T → Bool) (FivePatGuard G X_T Y_T → Bool)),
      (guardModel G X_T Y_T t F hPos).Q Q o' =
        ∑ A ∈ (T ∩ Q).powerset, t ^ A.card *
          ((∏ u ∈ Q \ A, guardBase G X_T Y_T u o') * (∏ u ∈ A, guardPert G X_T Y_T F u o')) := by
    intro o'
    rw [CausalModel.Q_markovian]
    have hQsp : Q = (Q \ T) ∪ (T ∩ Q) := by ext v; simp; tauto
    have hQd : Disjoint (Q \ T) (T ∩ Q) := by
      rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    conv_lhs => rw [hQsp, Finset.prod_union hQd]
    have hOutT : (∏ u ∈ Q \ T, (guardModel G X_T Y_T t F hPos).pV u o' (fun u => u.elim)) =
        ∏ u ∈ Q \ T, guardBase G X_T Y_T u o' := by
      apply Finset.prod_congr rfl; intro u hu
      dsimp only [guardModel, guardPert]
      rw [dite_eq_right (Finset.mem_sdiff.mp hu).2, mul_zero, add_zero]
    have hInT : (∏ u ∈ T ∩ Q, (guardModel G X_T Y_T t F hPos).pV u o' (fun u => u.elim)) =
        ∑ A ∈ (T ∩ Q).powerset,
          (∏ u ∈ A, t * guardPert G X_T Y_T F u o') * (∏ u ∈ (T ∩ Q) \ A, guardBase G X_T Y_T u o') := by
      dsimp only [guardModel]
      have := Finset.prod_add (fun u => t * guardPert G X_T Y_T F u o')
        (fun u => guardBase G X_T Y_T u o') (T ∩ Q)
      simpa only [add_comm] using this
    rw [hOutT, hInT, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro A hA
    have hATQ : A ⊆ T ∩ Q := Finset.mem_powerset.mp hA
    have hUnion : (Q \ T) ∪ ((T ∩ Q) \ A) = Q \ A := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro (⟨hvQ, hvT⟩ | ⟨⟨_, hvQ⟩, hvA⟩)
        · exact ⟨hvQ, fun hvA => hvT (Finset.mem_inter.mp (hATQ hvA)).1⟩
        · exact ⟨hvQ, hvA⟩
      · rintro ⟨hvQ, hvA⟩
        by_cases hvT : v ∈ T
        · exact Or.inr ⟨⟨hvT, hvQ⟩, hvA⟩
        · exact Or.inl ⟨hvQ, hvT⟩
    have hDisj2 : Disjoint (Q \ T) ((T ∩ Q) \ A) :=
      Disjoint.mono_right Finset.sdiff_subset hQd
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hBaseProd : (∏ u ∈ Q \ T, guardBase G X_T Y_T u o') *
        (∏ u ∈ (T ∩ Q) \ A, guardBase G X_T Y_T u o') = ∏ u ∈ Q \ A, guardBase G X_T Y_T u o' := by
      rw [← Finset.prod_union hDisj2, hUnion]
    calc (∏ u ∈ Q \ T, guardBase G X_T Y_T u o') *
          ((t ^ A.card * ∏ u ∈ A, guardPert G X_T Y_T F u o') *
            ∏ u ∈ (T ∩ Q) \ A, guardBase G X_T Y_T u o')
        = t ^ A.card * (((∏ u ∈ Q \ T, guardBase G X_T Y_T u o') *
            (∏ u ∈ (T ∩ Q) \ A, guardBase G X_T Y_T u o')) *
            ∏ u ∈ A, guardPert G X_T Y_T F u o') := by ring
      _ = t ^ A.card * ((∏ u ∈ Q \ A, guardBase G X_T Y_T u o') *
            ∏ u ∈ A, guardPert G X_T Y_T F u o') := by rw [hBaseProd]
  rw [sumOverSet_congr (fun o' _ => hProdExp o')]
  unfold sumOverSet
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro A hA
  have hAT : A ⊆ T := (Finset.mem_powerset.mp hA).trans Finset.inter_subset_left
  rw [← Finset.mul_sum]
  congr 1
  change sumOverSet Z (fun o' => (∏ u ∈ Q \ A, guardBase G X_T Y_T u o') *
    (∏ u ∈ A, guardPert G X_T Y_T F u o')) o = guardTermCoeff G X_T Y_T Q Z F A o
  have h4Split : ∀ o' : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool)
      (PathGuard G X_T Y_T → Bool) (FivePatGuard G X_T Y_T → Bool)),
      (∏ u ∈ Q \ A, guardBase G X_T Y_T u o') * (∏ u ∈ A, guardPert G X_T Y_T F u o') =
      ((∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
       (∏ u ∈ A, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
         (if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu (fun v => (o' v).1)) else 0))) *
      ((∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
       (∏ u ∈ A, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u (fun v => (o' v).2.1))) *
      ((∏ u ∈ Q \ A, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => (o' v).2.2.1 γ)) *
       (∏ u ∈ A, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => (o' v).2.2.1 γ))) *
      ((∏ u ∈ Q \ A, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => (o' v).2.2.2 q)) *
       (∏ u ∈ A, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => (o' v).2.2.2 q))) := by
    intro o'
    have hA_pert : (∏ u ∈ A, guardPert G X_T Y_T F u o') =
        (∏ u ∈ A, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
          (if hu : u ∈ T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu (fun v => (o' v).1)) else 0)) *
        (∏ u ∈ A, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u (fun v => (o' v).2.1)) *
        (∏ u ∈ A, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => (o' v).2.2.1 γ)) *
        (∏ u ∈ A, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => (o' v).2.2.2 q)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro u huA
      unfold guardPert; rw [dite_eq_left (hAT huA), dite_eq_left (hAT huA)]
    have hQA_base : (∏ u ∈ Q \ A, guardBase G X_T Y_T u o') =
        (∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        (∏ u ∈ Q \ A, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => (o' v).2.2.1 γ)) *
        (∏ u ∈ Q \ A, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => (o' v).2.2.2 q)) := by
      unfold guardBase
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [hQA_base, hA_pert]; ring
  rw [sumOverSet_congr (fun o' _ => h4Split o')]
  unfold guardTermCoeff
  exact sumOverSet_prod4_factor Z
    (fun a : ∀ v, PayDom G X_T Y_T Dom v =>
      (∏ u ∈ Q \ A, (1 : ℝ) / payCard G X_T Y_T Dom u) *
      (∏ u ∈ A, ((1 : ℝ) / payCard G X_T Y_T Dom u) *
        (if hu : u ∈ targetAnc G X_T Y_T then F ⟨u, hu⟩ (projGuardLegs G X_T Y_T hu a) else 0)))
    (fun b : V → V → Bool =>
      (∏ _u ∈ Q \ A, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
      (∏ u ∈ A, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b))
    (fun c : V → PathGuard G X_T Y_T → Bool =>
      (∏ u ∈ Q \ A, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
      (∏ u ∈ A, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ)))
    (fun d : V → FivePatGuard G X_T Y_T → Bool =>
      (∏ u ∈ Q \ A, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
      (∏ u ∈ A, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q)))
    o

private lemma guardModel_pruneW (G : SemiMarkovianGraph V Empty) (X_T Y_T : Finset V)
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (p : Finset V × Finset V) (t : ℝ)
    (F : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (hPos : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T F u o)
    (o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
      (FivePatGuard G X_T Y_T → Bool))) :
    let W := targetAllAnc G X_T Y_T
    (guardModel G X_T Y_T t F hPos).QXY p.1 p.2 o =
      ((∏ u ∈ (Finset.univ \ p.2) \ W,
          ((1 : ℝ) / payCard G X_T Y_T Dom u) * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          ((1 : ℝ) / 2) ^ Fintype.card (PathGuard G X_T Y_T) *
          ((1 : ℝ) / 2) ^ Fintype.card (FivePatGuard G X_T Y_T)) *
       ((∏ v ∈ ((Finset.univ \ p.2) \ W) \ p.1,
          Fintype.card ((prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool)
            (PathGuard G X_T Y_T → Bool) (FivePatGuard G X_T Y_T → Bool)).Dom v) : ℕ) : ℝ)) *
      sumOverSet ((W \ p.2) \ (p.1 ∩ W)) ((guardModel G X_T Y_T t F hPos).Q (W \ p.2)) o := by
  dsimp only
  rcases p with ⟨X, Y⟩
  set T := targetAnc G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  set P := Finset.univ \ Y
  set Q := W \ Y
  set J := X ∩ W
  rw [(guardModel G X_T Y_T t F hPos).QXY_eq_sumOver, ← sumOverSet_eq_sumOver]
  have hPsp : P = (P \ W) ∪ Q := by
    ext v; simp only [P, Q, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hPd : Disjoint (P \ W) Q := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hOutVal : ∀ u ∈ P \ W, ∀ o',
      (guardModel G X_T Y_T t F hPos).pV u o' (fun u => u.elim) =
      ((1 : ℝ) / payCard G X_T Y_T Dom u) * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
      ((1 : ℝ) / 2) ^ Fintype.card (PathGuard G X_T Y_T) *
      ((1 : ℝ) / 2) ^ Fintype.card (FivePatGuard G X_T Y_T) := by
    intro u hu o'
    have huNotW : u ∉ W := (Finset.mem_sdiff.mp hu).2
    have huNotT : u ∉ T := fun h => huNotW (targetAnc_subset_allAnc G X_T Y_T h)
    dsimp only [guardModel, guardPert, guardBase]
    rw [dite_eq_right huNotT, mul_zero, add_zero]
    have hP1 : (∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => (o' v).2.2.1 γ)) =
        ((1 : ℝ) / 2) ^ Fintype.card (PathGuard G X_T Y_T) := by
      trans (∏ _γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2))
      · apply Finset.prod_congr rfl; intro γ _
        exact pathChanOne_eq_half G X_T Y_T u γ (fun i hi => huNotW (hi ▸ γ.vx_mem_allAnc i.succ)) _
      · rw [Finset.prod_const, Finset.card_univ]
    have hP2 : (∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => (o' v).2.2.2 q)) =
        ((1 : ℝ) / 2) ^ Fintype.card (FivePatGuard G X_T Y_T) := by
      trans (∏ _q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2))
      · apply Finset.prod_congr rfl; intro q _
        have hmem := q.mem_allAnc
        have hud : u ≠ q.d := fun h => huNotW (h ▸ hmem.2.2.1)
        have hub : u ≠ q.b := fun h => huNotW (h ▸ hmem.2.2.2.2)
        dsimp only [patChanOne]; rw [ite_eq_right hud, ite_eq_right hub]
      · rw [Finset.prod_const, Finset.card_univ]
    rw [hP1, hP2]
  have hQsplit : ∀ o',
      (guardModel G X_T Y_T t F hPos).Q P o' =
      (∏ u ∈ P \ W, ((1 : ℝ) / payCard G X_T Y_T Dom u) * ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
        ((1 : ℝ) / 2) ^ Fintype.card (PathGuard G X_T Y_T) *
        ((1 : ℝ) / 2) ^ Fintype.card (FivePatGuard G X_T Y_T)) *
      (guardModel G X_T Y_T t F hPos).Q Q o' := by
    intro o'
    rw [CausalModel.Q_markovian, CausalModel.Q_markovian]
    conv_lhs => rw [hPsp, Finset.prod_union hPd]
    congr 1; exact Finset.prod_congr rfl (fun u hu => hOutVal u hu o')
  have hZeq : Finset.univ \ (X ∪ Y) = ((P \ W) \ X) ∪ (Q \ J) := by
    ext v; simp only [P, Q, J, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_univ, true_and, not_or]; tauto
  have hZd : Disjoint ((P \ W) \ X) (Q \ J) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hPd
  rw [hZeq, sumOverSet_congr (fun o' _ => hQsplit o'), sumOverSet_mul_const_left (fun _ _ => rfl),
      sumOverSet_union_disjoint hZd]
  have hIndepOut : ∀ o', AgreeOn (Finset.univ \ ((P \ W) \ X)) o' o →
      sumOverSet (Q \ J) ((guardModel G X_T Y_T t F hPos).Q Q) o' =
      sumOverSet (Q \ J) ((guardModel G X_T Y_T t F hPos).Q Q) o := by
    intro o' ho'
    rw [sumOverSet_eq_sumOver, sumOverSet_eq_sumOver]
    apply TCCompleteness.sumOver_congr_dep (fun a b hab =>
      TCCompleteness.Q_dep (guardModel G X_T Y_T t F hPos) Q a b hab)
    intro v hv
    have hvMem : v ∈ Q ∪ paSet G Q := (Finset.mem_sdiff.mp hv).1
    have hvW : v ∈ W := by
      rcases Finset.mem_union.mp hvMem with hvQ | hvPa
      · exact (Finset.mem_sdiff.mp hvQ).1
      · rcases (Finset.mem_filter.mp hvPa).2 with ⟨z, hzQ, hdz⟩
        exact targetAllAnc_closed (Finset.mem_sdiff.mp hzQ).1 hdz
    exact ho' v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hvW⟩)
  rw [sumOverSet_congr hIndepOut, sumOverSet_const]
  ring

/-- Helper: whenever `T₁` and `T₂` agree on `guardPremAvoidParents` and `hKill` eliminates every
other character-passing subset, the positive guard models `M₁, M₂` agree on every `p ∈ 𝒟`. -/
private lemma guardModel_premAgree {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    {Dom : GuardL G X_T Y_T → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    [∀ l, Nonempty (Dom l)]
    (T₁ T₂ : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e))
    (hPremEq : ∀ q ∈ guardPremAvoidParents G 𝒟 X_T Y_T,
      evalSubTN (guardInc G X_T Y_T) T₁ q.1 q.2 = evalSubTN (guardInc G X_T Y_T) T₂ q.1 q.2)
    (hKill : ∀ p ∈ 𝒟, ∀ A : Finset V, GuardCharPass G X_T Y_T p A →
      GuardAvoidParents G X_T Y_T p A ∨
      (∃ c ∈ (p.1 ∩ targetAllAnc G X_T Y_T) ∩ A,
       ∃ b ∈ (paSet G A \ A) ∩ (targetAllAnc G X_T Y_T \ p.2),
         latProjBi G (G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
           (p.1 ∩ targetAllAnc G X_T Y_T)) c b) ∨
      (∃ q : FivePatGuard G X_T Y_T,
        A = {q.r, q.c} ∧
        targetAllAnc G X_T Y_T \ p.2 = Finset.univ ∧
        G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
          (p.1 ∩ targetAllAnc G X_T Y_T) = {q.r, q.s}))
    (t : ℝ)
    (hPos1 : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T T₁ u o)
    (hPos2 : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T T₂ u o) :
    ∀ p ∈ 𝒟, ∀ o : ObsAssign (prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool)
      (PathGuard G X_T Y_T → Bool) (FivePatGuard G X_T Y_T → Bool)),
      (guardModel G X_T Y_T t T₁ hPos1).QXY p.1 p.2 o =
      (guardModel G X_T Y_T t T₂ hPos2).QXY p.1 p.2 o := by
  set T := targetAnc G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  intro p hp o
  rw [guardModel_pruneW G X_T Y_T p t T₁ hPos1 o, guardModel_pruneW G X_T Y_T p t T₂ hPos2 o]
  apply congrArg (HMul.hMul _)
  rw [guardModel_expandQ G X_T Y_T (W \ p.2) ((W \ p.2) \ (p.1 ∩ W)) t T₁ hPos1 o,
      guardModel_expandQ G X_T Y_T (W \ p.2) ((W \ p.2) \ (p.1 ∩ W)) t T₂ hPos2 o]
  apply Finset.sum_congr rfl; intro A hA
  apply congrArg (t ^ A.card * ·)
  have hATQ : A ⊆ T ∩ (W \ p.2) := Finset.mem_powerset.mp hA
  by_cases hAne : A.Nonempty
  · by_cases hPass : GuardCharPass G X_T Y_T p A
    · rcases hKill p hp A hPass with hAv | hDirect | hFive
      · have hMemPrem : toGuardPrem G X_T Y_T p A ∈ guardPremAvoidParents G 𝒟 X_T Y_T :=
          Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr
            ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hATQ.trans Finset.inter_subset_left), hAv⟩, rfl⟩⟩
        dsimp only [guardTermCoeff]
        rw [sumPay_eq_evalSubTN T₁ hPass, sumPay_eq_evalSubTN T₂ hPass, hPremEq _ hMemPrem]
      · rcases hDirect with ⟨c, hc, b, hb, hBi⟩
        rcases directCross_gives_pathGuard hPass hc hb hBi with ⟨γ₀, hSrc, hMid, _, hEndQA, hEndJ, hGate⟩
        have hZ := sumPath_zero_of_pathGuard (hATQ.trans Finset.inter_subset_right)
          hSrc hMid hEndQA hEndJ hGate (fun v => (o v).2.2.1)
        dsimp only [guardTermCoeff]
        rw [hZ]; ring
      · rcases hFive with ⟨q₀, hAeq, hQeq, hNeq⟩
        have hZ := sumPat_zero_of_fivePat hAeq hQeq hNeq (fun v => (o v).2.2.2)
        dsimp only [guardTermCoeff]
        rw [hZ]; ring
    · have hZ := sumSign_zero_of_not_charPass hAne hATQ hPass (fun v => (o v).2.1)
      dsimp only [guardTermCoeff]
      rw [hZ]; ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
    dsimp only [guardTermCoeff]
    simp only [Finset.prod_empty, mul_one]

/-- **Unified Signed-to-Positive Guard Countermodel Engine (`guardTwin_not_PG`):**
Suppose every character-passing subset `A` of every premise `p ∈ 𝒟` either passes
`GuardAvoidParents` (is in `guardPremAvoidParents`), has a direct projected crossing
`latProjBi G N c b`, or is the 5-vertex collider pattern. Then ANY real tensor twin refuting
`HyperTNEntails (guardInc G X_T Y_T) (guardPremAvoidParents G 𝒟 X_T Y_T)` lifts directly
to a strictly positive `CausalModel` twin (`¬ PGIdentifiable G 𝒟 X_T Y_T`)! -/
theorem guardTwin_not_PG {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjT : Disjoint X_T Y_T)
    (hKill : ∀ p ∈ 𝒟, ∀ A : Finset V, GuardCharPass G X_T Y_T p A →
      GuardAvoidParents G X_T Y_T p A ∨
      (∃ c ∈ (p.1 ∩ targetAllAnc G X_T Y_T) ∩ A,
       ∃ b ∈ (paSet G A \ A) ∩ (targetAllAnc G X_T Y_T \ p.2),
         latProjBi G (G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
           (p.1 ∩ targetAllAnc G X_T Y_T)) c b) ∨
      (∃ q : FivePatGuard G X_T Y_T,
        A = {q.r, q.c} ∧
        targetAllAnc G X_T Y_T \ p.2 = Finset.univ ∧
        G.ancIn (targetAllAnc G X_T Y_T \ p.2) (p.1 ∩ targetAllAnc G X_T Y_T) \
          (p.1 ∩ targetAllAnc G X_T Y_T) = {q.r, q.s}))
    (hNotEnt : ¬ HyperTNEntails (guardInc G X_T Y_T) (guardPremAvoidParents G 𝒟 X_T Y_T)) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  -- Extract a separating real tensor twin `(Dom, T₁, T₂)`.
  unfold HyperTNEntails at hNotEnt
  push Not at hNotEnt
  rcases hNotEnt with ⟨Dom, hFinDom, hDecDom, T₁, T₂, hPremEq, hFullNe⟩
  let := hFinDom; let := hDecDom
  have hDiffVal : evalFullTN (guardInc G X_T Y_T) T₁ ∅ emptyLegAssign ≠
      evalFullTN (guardInc G X_T Y_T) T₂ ∅ emptyLegAssign := by
    intro heq; apply hFullNe; funext x
    have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
    rw [hx, heq]
  -- Every leg domain `Dom l` is nonempty (otherwise both full contractions are `0`).
  have hNonemptyDom : ∀ l : GuardL G X_T Y_T, Nonempty (Dom l) := by
    intro l
    by_contra hEmp
    have hIsEmp : IsEmpty (Dom l) := not_nonempty_iff.mp hEmp
    have hlMem : l ∈ ((Finset.univ : Finset (GuardE G X_T Y_T)).biUnion (guardInc G X_T Y_T)) \ ∅ := by
      rw [Finset.sdiff_empty]
      exact Finset.mem_biUnion.mpr ⟨⟨l.1, (Finset.mem_sdiff.mp l.2).1⟩, Finset.mem_univ _, by simp [guardInc]⟩
    have hLegEmp : IsEmpty (LegAssign Dom (((Finset.univ : Finset (GuardE G X_T Y_T)).biUnion (guardInc G X_T Y_T)) \ ∅)) :=
      ⟨fun w => hIsEmp.false (w ⟨l, hlMem⟩)⟩
    have h0 : ∀ T : ∀ e : GuardE G X_T Y_T, HNTensor Dom (guardInc G X_T Y_T e),
        evalFullTN (guardInc G X_T Y_T) T ∅ emptyLegAssign = 0 := fun T => by
      unfold evalFullTN evalSubTN
      exact Finset.sum_eq_zero (fun w _ => False.elim (hLegEmp.false w))
    exact hDiffVal ((h0 T₁).trans (h0 T₂).symm)
  let : ∀ l, Nonempty (Dom l) := hNonemptyDom
  let D := prod4ObsDom (PayDom G X_T Y_T Dom) (V → Bool) (PathGuard G X_T Y_T → Bool)
    (FivePatGuard G X_T Y_T → Bool)
  set T := targetAnc G X_T Y_T
  set H := targetHid G X_T Y_T
  set W := targetAllAnc G X_T Y_T
  -- Compute a uniform positive upper bound `tMax > 0` ensuring positivity for all `t ∈ (0, tMax)`.
  obtain ⟨tMax, htMaxPos, htMaxSpec⟩ :=
    exists_pos_tMax_of_fintype (α := V × ObsAssign D)
      (fun x => guardBase G X_T Y_T x.1 x.2)
      (fun x => guardPert G X_T Y_T T₁ x.1 x.2)
      (fun x => guardPert G X_T Y_T T₂ x.1 x.2)
      (fun x => guardBase_pos G X_T Y_T x.1 x.2)
  -- Build the target difference polynomial in `t` at `obs₀` (all bits `false`, arbitrary payload)!
  let obs₀ : ObsAssign D := fun v => (Classical.arbitrary (PayDom G X_T Y_T Dom v), fun _ => false, fun _ => false, fun _ => false)
  let poly : Polynomial ℝ :=
    ∑ A ∈ T.powerset,
      Polynomial.C (guardTermCoeff G X_T Y_T T H T₁ A obs₀ - guardTermCoeff G X_T Y_T T H T₂ A obs₀) * Polynomial.X ^ A.card
  have hsum_coeff : ∀ (s : Finset (Finset V)) (g : Finset V → Polynomial ℝ) (n : ℕ),
      (∑ A ∈ s, g A).coeff n = ∑ A ∈ s, (g A).coeff n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hsum_eval : ∀ (s : Finset (Finset V)) (g : Finset V → Polynomial ℝ) (x : ℝ),
      (∑ A ∈ s, g A).eval x = ∑ A ∈ s, (g A).eval x := by
    intro s g x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  have hPolyNe : poly ≠ 0 := by
    intro hzero
    have hc0 : poly.coeff T.card = 0 := by rw [hzero]; simp
    have hcVal : poly.coeff T.card = guardTermCoeff G X_T Y_T T H T₁ T obs₀ - guardTermCoeff G X_T Y_T T H T₂ T obs₀ := by
      dsimp only [poly]
      rw [hsum_coeff, Finset.sum_eq_single T]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_true, mul_one]
      · intro A hA hAne
        have hAT : A ⊆ T := Finset.mem_powerset.mp hA
        have hcne : A.card ≠ T.card := fun h => hAne (Finset.eq_of_subset_of_card_le hAT (le_of_eq h.symm))
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hcne.symm, ite_false, mul_zero]
      · intro hnot; exact absurd (Finset.mem_powerset_self T) hnot
    rw [hcVal] at hc0
    have hDiffTerm : guardTermCoeff G X_T Y_T T H T₁ T obs₀ - guardTermCoeff G X_T Y_T T H T₂ T obs₀ =
        ((∏ u ∈ T, (1 : ℝ) / payCard G X_T Y_T Dom u) *
          (evalFullTN (guardInc G X_T Y_T) T₁ ∅ emptyLegAssign -
           evalFullTN (guardInc G X_T Y_T) T₂ ∅ emptyLegAssign)) *
        sumOn H (fun b : V → V → Bool => (∏ _u ∈ T \ T, (1 : ℝ) / (2 : ℝ) ^ Fintype.card V) *
          (∏ u ∈ T, ((1 : ℝ) / (2 : ℝ) ^ Fintype.card V) * charSign G X_T Y_T u b)) (fun _ _ => false) *
        sumOn H (fun c : V → PathGuard G X_T Y_T → Bool =>
          (∏ u ∈ T \ T, ∏ γ : PathGuard G X_T Y_T, pathChanOne G X_T Y_T u γ (fun v => c v γ)) *
          (∏ u ∈ T, ∏ γ : PathGuard G X_T Y_T, ((1 : ℝ) / 2) * pathMultOne G X_T Y_T u γ (fun v => c v γ))) (fun _ _ => false) *
        sumOn H (fun d : V → FivePatGuard G X_T Y_T → Bool =>
          (∏ u ∈ T \ T, ∏ q : FivePatGuard G X_T Y_T, patChanOne G X_T Y_T u q (fun v => d v q)) *
          (∏ u ∈ T, ∏ q : FivePatGuard G X_T Y_T, ((1 : ℝ) / 2) * patMultOne G X_T Y_T u q (fun v => d v q))) (fun _ _ => false) := by
      dsimp only [guardTermCoeff]
      rw [sumPay_target_eq_evalFullTN T₁, sumPay_target_eq_evalFullTN T₂]
      ring
    rw [hDiffTerm] at hc0
    have hPayProdPos : 0 < ∏ u ∈ T, (1 : ℝ) / payCard G X_T Y_T Dom u :=
      Finset.prod_pos (fun u _ => one_div_pos.mpr (by
        unfold payCard; split_ifs
        · exact Nat.cast_pos.mpr Fintype.card_pos
        · norm_num))
    have hNe1 : (∏ u ∈ T, (1 : ℝ) / payCard G X_T Y_T Dom u) *
        (evalFullTN (guardInc G X_T Y_T) T₁ ∅ emptyLegAssign -
         evalFullTN (guardInc G X_T Y_T) T₂ ∅ emptyLegAssign) ≠ 0 :=
      mul_ne_zero (ne_of_gt hPayProdPos) (sub_ne_zero.mpr hDiffVal)
    have hPos2 := sumSign_target_pos G X_T Y_T
    have hPos3 := sumPath_target_pos G X_T Y_T
    have hPos4 := sumPat_target_pos G X_T Y_T
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hNe1 (ne_of_gt hPos2)) (ne_of_gt hPos3)) (ne_of_gt hPos4) hc0
  -- Choose `t ∈ (0, tMax)` outside the finite root set of `poly`!
  have hinf : (Set.Ioo (0 : ℝ) tMax).Infinite := Set.Ioo_infinite htMaxPos
  have hfin : (poly.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, htIoo, htNotRoot⟩ := (hinf.sdiff hfin).nonempty
  have hEvalNe : poly.eval t ≠ 0 := by
    intro h0; apply htNotRoot
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPolyNe, Polynomial.IsRoot]
    exact h0
  rcases htMaxSpec t htIoo.1 htIoo.2 with ⟨hPos1', hPos2'⟩
  have hPos1 : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T T₁ u o := fun u o => hPos1' (u, o)
  have hPos2 : ∀ u o, 0 < guardBase G X_T Y_T u o + t * guardPert G X_T Y_T T₂ u o := fun u o => hPos2' (u, o)
  let M₁ := guardModel G X_T Y_T t T₁ hPos1
  let M₂ := guardModel G X_T Y_T t T₂ hPos2
  have hMpos1 : M₁.IsPositive := isPositive_of_pos (fun u => u.elim) (fun u o _ => hPos1 u o)
  have hMpos2 : M₂.IsPositive := isPositive_of_pos (fun u => u.elim) (fun u o _ => hPos2 u o)
  -- Verify `M₁` and `M₂` agree on EVERY original premise `p ∈ 𝒟`!
  have hPremAgree : ∀ p ∈ 𝒟, ∀ o : ObsAssign D, M₁.QXY p.1 p.2 o = M₂.QXY p.1 p.2 o :=
    guardModel_premAgree T₁ T₂ hPremEq hKill t hPos1 hPos2
  -- Evaluate the target difference at `obs₀`: equals `poly.eval t ≠ 0`!
  intro hid
  have hTargEq := hid D M₁ M₂ hMpos1 hMpos2 hPremAgree obs₀
  have hTargetDiff : M₁.QXY X_T Y_T obs₀ - M₂.QXY X_T Y_T obs₀ = poly.eval t := by
    rw [M₁.QXY_eq_sumOver_anc hDisjT obs₀, M₂.QXY_eq_sumOver_anc hDisjT obs₀,
        ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
    change sumOverSet H (M₁.Q T) obs₀ - sumOverSet H (M₂.Q T) obs₀ = poly.eval t
    rw [guardModel_expandQ G X_T Y_T T H t T₁ hPos1 obs₀,
        guardModel_expandQ G X_T Y_T T H t T₂ hPos2 obs₀, Finset.inter_self,
        ← Finset.sum_sub_distrib]
    dsimp only [poly]
    rw [hsum_eval]
    apply Finset.sum_congr rfl; intro A _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  exact hEvalNe (by linarith)

end DAGGuardCountermodel

/-! ### Part 1.4: Headline Markovian DAG Gap B Theorems -/

section DAGGapBHeadlines

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Headline Theorem 1 (No-Hidden-Exit Markovian DAG Gap B Closure, `dag_noHiddenExit_gapB`):**
For EVERY finite Markovian DAG `G`, EVERY disjoint premise family `𝒟`, and EVERY disjoint
target `(X_T, Y_T)` satisfying `NoHiddenExitToAncestor G X_T Y_T`, all three identifiability
notions coincide: `GeneralTNGenInvIdentifies ↔ PGIdentifiable ↔ CrossScopeIdentifiable`. -/
theorem dag_noHiddenExit_gapB {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hNoExit : NoHiddenExitToAncestor G X_T Y_T) :
    (GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) := by
  refine ⟨⟨GeneralTNGenInvIdentifies.sound, fun hPG => ?_⟩, dag_PGIdentifiable_iff_crossScope.symm⟩
  apply generalTNGenInv_of_guardHyperTNEntails hDisjD hDisjT
  by_contra hNotEnt
  exact guardTwin_not_PG hDisjT
    (fun p _ A hChar => Or.inl (noHiddenExit_avoidParents hNoExit hChar)) hNotEnt hPG

/-- **HEADLINE THEOREM 1A (`dag_obs_gapB`):**
For EVERY finite Markovian DAG `G : SemiMarkovianGraph V Empty`, EVERY disjoint partial-scope
premise family `𝒟`, and EVERY observational target `(X_T, ∅)` (ZERO `CarrierClean`, arbitrary
hidden forks, arbitrary `|V|`):
`CrossScopeIdentifiable G 𝒟 X_T ∅ ↔ GeneralTNGenInvIdentifies G 𝒟 X_T ∅`. -/
theorem dag_obs_gapB {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    CrossScopeIdentifiable G 𝒟 X_T ∅ ↔ GeneralTNGenInvIdentifies G 𝒟 X_T ∅ := by
  have hMain := dag_noHiddenExit_gapB hDisjD (Finset.disjoint_empty_right X_T)
    (noHiddenExitToAncestor_obs G X_T)
  exact hMain.2.trans hMain.1.symm

/-- **HEADLINE THEOREM 1A' (`dag_obs_allDomain_equiv`):**
Full 3-way all-domain equivalence for every observational target on every finite Markovian DAG:
`(GeneralTNGenInvIdentifies ↔ PGIdentifiable) ∧ (CrossScopeIdentifiable ↔ PGIdentifiable)`. -/
theorem dag_obs_allDomain_equiv {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    (GeneralTNGenInvIdentifies G 𝒟 X_T ∅ ↔ PGIdentifiable G 𝒟 X_T ∅) ∧
    (CrossScopeIdentifiable G 𝒟 X_T ∅ ↔ PGIdentifiable G 𝒟 X_T ∅) :=
  dag_noHiddenExit_gapB hDisjD (Finset.disjoint_empty_right X_T)
    (noHiddenExitToAncestor_obs G X_T)

/-- **HEADLINE THEOREM 1B' (`dag_one_fork_allDomain_equiv`):**
For EVERY finite Markovian DAG `G` with at most ONE branching vertex (`card {v | 2 ≤ |ch(v)|} ≤ 1`),
EVERY disjoint `𝒟`, and EVERY disjoint target `(X_T, Y_T)` (observational OR interventional):
`(GeneralTNGenInvIdentifies ↔ PGIdentifiable) ∧ (CrossScopeIdentifiable ↔ PGIdentifiable)`. -/
theorem dag_one_fork_allDomain_equiv {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hOneFork : (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (G.dir v)).card)).card ≤ 1) :
    (GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) := by
  refine ⟨⟨GeneralTNGenInvIdentifies.sound, fun hPG => ?_⟩, dag_PGIdentifiable_iff_crossScope.symm⟩
  apply generalTNGenInv_of_guardHyperTNEntails hDisjD hDisjT
  by_contra hNotEnt
  refine guardTwin_not_PG hDisjT (fun p _ A hChar => ?_) hNotEnt hPG
  by_cases hAv : GuardAvoidParents G X_T Y_T p A
  · exact Or.inl hAv
  · exact Or.inr (Or.inl (oneFork_directCross hOneFork (fun hDisjDB => hAv ⟨hChar, hDisjDB⟩)))

/-- **HEADLINE THEOREM 1B (`dag_one_fork_gapB`):**
Gap B closure on every finite Markovian DAG with at most ONE branching vertex, for arbitrary
disjoint premises and arbitrary disjoint target `(X_T, Y_T)`. -/
theorem dag_one_fork_gapB {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hOneFork : (Finset.univ.filter (fun v : V => 2 ≤ (Finset.univ.filter (G.dir v)).card)).card ≤ 1) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  have hMain := dag_one_fork_allDomain_equiv hDisjD hDisjT hOneFork
  exact hMain.1.trans hMain.2.symm

/-- **HEADLINE THEOREM 1C' (`dag_card_le_five_allDomain_equiv`):**
For EVERY finite Markovian DAG `G` with `Fintype.card V ≤ 5`, EVERY disjoint `𝒟`, and EVERY
disjoint target `(X_T, Y_T)` (observational OR interventional):
`(GeneralTNGenInvIdentifies ↔ PGIdentifiable) ∧ (CrossScopeIdentifiable ↔ PGIdentifiable)`. -/
theorem dag_card_le_five_allDomain_equiv {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hCard : Fintype.card V ≤ 5) :
    (GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) := by
  refine ⟨⟨GeneralTNGenInvIdentifies.sound, fun hPG => ?_⟩, dag_PGIdentifiable_iff_crossScope.symm⟩
  apply generalTNGenInv_of_guardHyperTNEntails hDisjD hDisjT
  by_contra hNotEnt
  refine guardTwin_not_PG hDisjT (fun p hp A hChar => ?_) hNotEnt hPG
  by_cases hAv : GuardAvoidParents G X_T Y_T p A
  · exact Or.inl hAv
  · rcases card_le_five_directCross_or_fivePat hCard (hDisjD p hp) hChar
        (fun hDisjDB => hAv ⟨hChar, hDisjDB⟩) with hDir | ⟨q, hAeq, hQeq, _, hNeq⟩
    · exact Or.inr (Or.inl hDir)
    · exact Or.inr (Or.inr ⟨q, hAeq, hQeq, hNeq⟩)

/-- **HEADLINE THEOREM 1C (`dag_card_le_five_gapB`):**
Gap B closure on every finite Markovian DAG with `Fintype.card V ≤ 5`, for arbitrary disjoint
premises and arbitrary disjoint target `(X_T, Y_T)`. -/
theorem dag_card_le_five_gapB {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hCard : Fintype.card V ≤ 5) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  have hMain := dag_card_le_five_allDomain_equiv (G := G) hDisjD hDisjT hCard
  exact hMain.1.trans hMain.2.symm

end DAGGapBHeadlines

/-! ==========================================================================
## Part 2 — Pure Syntactic `GenInvTNEq` Derivation of `C₆` & Fully-Open Cover Graph Lifts
========================================================================== -/

section C6GenInv

/-! ### 2.1. Modular Arc Algebra on `C₆` (No `Classical` — pure `decide`-friendly!) -/

private def c6Fin (n : ℕ) : Fin 6 :=
  ⟨n % 6, Nat.mod_lt n (by decide)⟩

private lemma c6Next_c6Fin (n : ℕ) : c6Next (c6Fin n) = c6Fin (n + 1) := by
  have hAux : ∀ x : Fin 6, c6Next x = ⟨(x.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ := by decide
  rw [hAux (c6Fin n)]
  exact Fin.ext (by dsimp only [c6Fin]; omega)

private lemma c6Inc_c6Fin (n : ℕ) : c6Inc (c6Fin n) = {c6Fin n, c6Fin (n + 1)} := by
  simp [c6Inc, c6Next_c6Fin]

private lemma c6Fin_ne_of_lt {a b : ℕ} (h1 : a < b) (h2 : b < a + 6) : c6Fin a ≠ c6Fin b := by
  intro h
  have hv : a % 6 = b % 6 := congrArg Fin.val h
  omega

private lemma c6Arc_step_legs (a k : ℕ) (hk : k ≤ 3) :
    (c6Inc (c6Fin a) ∪ {c6Fin (a + 1), c6Fin (a + 1 + k + 1)}) \ {c6Fin (a + 1)} =
      {c6Fin a, c6Fin (a + (k + 1) + 1)} := by
  rw [c6Inc_c6Fin]
  have h1 : c6Fin a ≠ c6Fin (a + 1) := c6Fin_ne_of_lt (by omega) (by omega)
  have hEq : a + 1 + k + 1 = a + (k + 1) + 1 := by omega
  have h2 : c6Fin (a + 1) ≠ c6Fin (a + (k + 1) + 1) := c6Fin_ne_of_lt (by omega) (by omega)
  rw [hEq]
  ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl rfl), h1⟩
    · exact ⟨Or.inr (Or.inr rfl), h2.symm⟩

private lemma c6Arc_right_legs (a k : ℕ) (hk : k ≤ 3) :
    ({c6Fin a, c6Fin (a + k + 1)} ∪ c6Inc (c6Fin (a + k + 1))) \ {c6Fin (a + k + 1)} =
      {c6Fin a, c6Fin (a + (k + 1) + 1)} := by
  rw [c6Inc_c6Fin]
  have h1 : c6Fin a ≠ c6Fin (a + k + 1) := c6Fin_ne_of_lt (by omega) (by omega)
  have hEq : a + k + 1 + 1 = a + (k + 1) + 1 := by omega
  have h2 : c6Fin (a + k + 1) ≠ c6Fin (a + (k + 1) + 1) := c6Fin_ne_of_lt (by omega) (by omega)
  rw [hEq]
  ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl rfl), h1⟩
    · exact ⟨Or.inr (Or.inr rfl), h2.symm⟩

/-- Recursive `C₆` open-arc expression of length `k + 1 ∈ {1..5}` starting at site position `a`,
colored by `cs : ℕ → Bool`, with open boundary legs `{c6Fin a, c6Fin (a + k + 1)}`. -/
private def c6Arc (cs : ℕ → Bool) : (a k : ℕ) → k ≤ 4 →
    TNExpr c6Inc {c6Fin a, c6Fin (a + k + 1)}
  | a, 0, _ => .cast (c6Inc_c6Fin a) (.factor (c6Fin a) (cs a))
  | a, k + 1, hk =>
      .cast (c6Arc_step_legs a k (by omega))
        (.sumOut {c6Fin (a + 1)} (.mul (.factor (c6Fin a) (cs a)) (c6Arc cs (a + 1) k (by omega))))

private lemma c6Arc_congr {cs₁ cs₂ : ℕ → Bool} {a k : ℕ} (hk : k ≤ 4)
    (h : ∀ i, a ≤ i → i ≤ a + k → cs₁ i = cs₂ i) :
    c6Arc cs₁ a k hk = c6Arc cs₂ a k hk := by
  induction k generalizing a with
  | zero =>
    dsimp only [c6Arc]
    rw [h a le_rfl (by omega)]
  | succ k ih =>
    dsimp only [c6Arc]
    rw [h a le_rfl (by omega), ih (a := a + 1) (by omega) (fun i hi1 hi2 => h i (by omega) (by omega))]

private lemma c6_sumOut_cast_set {S W₁ W₂ T : Finset (Fin 6)} (hW : W₁ = W₂)
    (h₁ : S \ W₁ = T) (h₂ : S \ W₂ = T) (e : TNExpr c6Inc S) :
    GenInvTNEq c6Inc c6Prem (.cast h₁ (.sumOut W₁ e)) (.cast h₂ (.sumOut W₂ e)) := by
  subst hW; exact GenInvTNEq.refl _

private lemma c6_sumOut_comm {S : Finset (Fin 6)} (W₁ W₂ : Finset (Fin 6)) (e : TNExpr c6Inc S) :
    GenInvTNEq c6Inc c6Prem (.sumOut W₂ (.sumOut W₁ e))
      (.cast (by ext v; simp only [Finset.mem_sdiff]; tauto) (.sumOut W₁ (.sumOut W₂ e))) := by
  have h1 := GenInvTNEq.sumOut_sumOut (inc := c6Inc) (Prem := c6Prem) W₁ W₂ e
  have h2 := c6_sumOut_cast_set (Finset.union_comm W₁ W₂)
    (by ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto : S \ (W₁ ∪ W₂) = (S \ W₁) \ W₂)
    (by ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto : S \ (W₂ ∪ W₁) = (S \ W₁) \ W₂) e
  have h3 := GenInvTNEq.sumOut_split (inc := c6Inc) (Prem := c6Prem) W₂ W₁ e
  exact h1.trans (h2.trans ((GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _)))

private lemma c6_genInvContr_cast_S1
    {S₁ S₁' S₂ R C T : Finset (Fin 6)} (hS : S₁ = S₁')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hS₁'C : Disjoint S₁' C) (h12' : Disjoint S₁' S₂)
    (hT : S₁ ∪ S₂ = T) (hT' : S₁' ∪ S₂ = T)
    (e₁ : TNExpr c6Inc (S₁ ∪ C)) (body : TNExpr c6Inc (R ∪ C)) (e₂ : TNExpr c6Inc (R ∪ S₂)) :
    GenInvTNEq c6Inc c6Prem
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁'C hRS₂ h12' (.cast (by rw [hS]) e₁) body e₂)) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.cast_rfl e₁).symm
      (GenInvTNEq.refl _) (GenInvTNEq.refl _))

private lemma c6_genInvContr_cast_S2
    {S₁ S₂ S₂' R C T : Finset (Fin 6)} (hS : S₂ = S₂')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁ S₂')
    (hT : S₁ ∪ S₂ = T) (hT' : S₁ ∪ S₂' = T)
    (e₁ : TNExpr c6Inc (S₁ ∪ C)) (body : TNExpr c6Inc (R ∪ C)) (e₂ : TNExpr c6Inc (R ∪ S₂)) :
    GenInvTNEq c6Inc c6Prem
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁C hRS₂' h12' e₁ body (.cast (by rw [hS]) e₂))) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12 (GenInvTNEq.refl _)
      (GenInvTNEq.refl _) (GenInvTNEq.cast_rfl e₂).symm)

/-- Splitting the rightmost site off any `c6Arc` of length `k + 2 ∈ {2..5}`. -/
private lemma c6Arc_split_right (cs : ℕ → Bool) (a k : ℕ) (hk : k ≤ 3) :
    GenInvTNEq c6Inc c6Prem (c6Arc cs a (k + 1) (by omega))
      (.cast (c6Arc_right_legs a k hk)
        (.sumOut {c6Fin (a + k + 1)}
          (.mul (c6Arc cs a k (by omega)) (.factor (c6Fin (a + k + 1)) (cs (a + k + 1)))))) := by
  induction k generalizing a with
  | zero =>
    dsimp only [c6Arc]
    have hL : GenInvTNEq c6Inc c6Prem
        (.mul (.factor (c6Fin a) (cs a)) (.cast (c6Inc_c6Fin (a + 1)) (.factor (c6Fin (a + 1)) (cs (a + 1)))))
        (.cast (by rw [c6Inc_c6Fin (a + 1)]) (.mul (.factor (c6Fin a) (cs a)) (.factor (c6Fin (a + 1)) (cs (a + 1))))) :=
      GenInvTNEq.mul_cast_right (c6Inc_c6Fin (a + 1)) _ _
    have hR : GenInvTNEq c6Inc c6Prem
        (.mul (.cast (c6Inc_c6Fin a) (.factor (c6Fin a) (cs a))) (.factor (c6Fin (a + 1)) (cs (a + 1))))
        (.cast (by rw [c6Inc_c6Fin a]) (.mul (.factor (c6Fin a) (cs a)) (.factor (c6Fin (a + 1)) (cs (a + 1))))) :=
      GenInvTNEq.mul_cast_left (c6Inc_c6Fin a) _ _
    have h1 := (GenInvTNEq.cast_congr (c6Arc_step_legs a 0 (by omega))
      ((GenInvTNEq.sumOut_congr _ hL).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
      (GenInvTNEq.cast_cast _ _ _)
    have h2 := (GenInvTNEq.cast_congr (c6Arc_right_legs a 0 hk)
      ((GenInvTNEq.sumOut_congr _ hR).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
      (GenInvTNEq.cast_cast _ _ _)
    exact h1.trans h2.symm
  | succ k ih =>
    have hStepEq : a + (k + 1) + 1 = a + 1 + k + 1 := by omega
    have hDisjL : Disjoint (c6Inc (c6Fin a)) {c6Fin (a + 1 + k + 1)} := by
      rw [c6Inc_c6Fin, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(c6Fin_ne_of_lt (by omega) (by omega)).symm, (c6Fin_ne_of_lt (by omega) (by omega)).symm⟩
    have hDisjR : Disjoint (c6Inc (c6Fin (a + 1 + k + 1))) {c6Fin (a + 1)} := by
      rw [c6Inc_c6Fin, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨c6Fin_ne_of_lt (by omega) (by omega), c6Fin_ne_of_lt (by omega) (by omega)⟩
    have hIH := ih (a + 1) (by omega)
    let fA := TNExpr.factor (inc := c6Inc) (c6Fin a) (cs a)
    let eMid := c6Arc cs (a + 1) k (by omega)
    let fLast := TNExpr.factor (inc := c6Inc) (c6Fin (a + 1 + k + 1)) (cs (a + 1 + k + 1))
    -- Step 1: apply IH to right factor inside `c6Arc cs a (k + 2)`.
    have s1 : GenInvTNEq c6Inc c6Prem
        (.mul fA (c6Arc cs (a + 1) (k + 1) (by omega)))
        (.cast (by rw [c6Arc_right_legs (a + 1) k (by omega)])
          (.mul fA (.sumOut {c6Fin (a + 1 + k + 1)} (.mul eMid fLast)))) :=
      (GenInvTNEq.mul_congr (GenInvTNEq.refl fA) hIH).trans (GenInvTNEq.mul_cast_right _ _ _)
    -- Step 2: pull `sumOut {a+k+2}` outside `fA * (...)` via `sumOut_mul_pull_left.symm`.
    have hCast2 : (c6Inc (c6Fin a) ∪ ({c6Fin (a + 1), c6Fin (a + 1 + k + 1)} ∪ c6Inc (c6Fin (a + 1 + k + 1)))) \
          {c6Fin (a + 1 + k + 1)} =
        c6Inc (c6Fin a) ∪ ({c6Fin (a + 1), c6Fin (a + 1 + k + 1)} ∪ c6Inc (c6Fin (a + 1 + k + 1))) \
          {c6Fin (a + 1 + k + 1)} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h2, hW⟩
      · rintro (h1 | ⟨h2, hW⟩)
        · exact ⟨Or.inl h1, Finset.disjoint_left.mp hDisjL h1⟩
        · exact ⟨Or.inr h2, hW⟩
    have s2 : GenInvTNEq c6Inc c6Prem
        (.mul fA (.sumOut {c6Fin (a + 1 + k + 1)} (.mul eMid fLast)))
        (.cast hCast2
          (.sumOut {c6Fin (a + 1 + k + 1)} (.mul fA (.mul eMid fLast)))) :=
      GenInvTNEq.cast_move_right _ (GenInvTNEq.sumOut_mul_pull_left {c6Fin (a + 1 + k + 1)} hDisjL fA (.mul eMid fLast)).symm
    -- Step 3: reassociate `fA * (eMid * fLast)` → `(fA * eMid) * fLast`.
    have s3 : GenInvTNEq c6Inc c6Prem
        (.sumOut {c6Fin (a + 1 + k + 1)} (.mul fA (.mul eMid fLast)))
        (.cast (by rw [Finset.union_assoc])
          (.sumOut {c6Fin (a + 1 + k + 1)} (.mul (.mul fA eMid) fLast))) :=
      (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_assoc_symm fA eMid fLast)).trans (GenInvTNEq.sumOut_cast _ _ _)
    -- Combine s1, s2, s3 under outer `sumOut {a+1}`.
    have hCast13 : ((c6Inc (c6Fin a) ∪ {c6Fin (a + 1), c6Fin (a + 1 + k + 1)}) ∪ c6Inc (c6Fin (a + 1 + k + 1))) \
          {c6Fin (a + 1 + k + 1)} =
        c6Inc (c6Fin a) ∪ {c6Fin (a + 1), c6Fin (a + 1 + (k + 1) + 1)} := by
      have h1 := c6Arc_right_legs (a + 1) k (by omega)
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      have h2 : v ∈ ({c6Fin (a + 1), c6Fin (a + 1 + k + 1)} ∪ c6Inc (c6Fin (a + 1 + k + 1))) \ {c6Fin (a + 1 + k + 1)} ↔
          v ∈ ({c6Fin (a + 1), c6Fin (a + 1 + (k + 1) + 1)} : Finset (Fin 6)) := by rw [h1]
      simp only [Finset.mem_sdiff, Finset.mem_union] at h2
      constructor
      · rintro ⟨(hA | hM) | hL, hW⟩
        · exact Or.inl hA
        · exact Or.inr (h2.mp ⟨Or.inl hM, hW⟩)
        · exact Or.inr (h2.mp ⟨Or.inr hL, hW⟩)
      · rintro (hA | hB)
        · exact ⟨Or.inl (Or.inl hA), Finset.disjoint_left.mp hDisjL hA⟩
        · have hb := h2.mpr hB
          exact ⟨hb.1.elim (fun x => Or.inl (Or.inr x)) Or.inr, hb.2⟩
    have s13 : GenInvTNEq c6Inc c6Prem
        (.mul fA (c6Arc cs (a + 1) (k + 1) (by omega)))
        (.cast hCast13
          (.sumOut {c6Fin (a + 1 + k + 1)} (.mul (.mul fA eMid) fLast))) :=
      s1.trans ((GenInvTNEq.cast_congr _ (s2.trans ((GenInvTNEq.cast_congr _ s3).trans (GenInvTNEq.cast_cast _ _ _)))).trans
        (GenInvTNEq.cast_cast _ _ _))
    -- Step 4: apply outer `sumOut {a+1}`, commute the two `sumOut`s, and push `sumOut {a+1}` inside past `fLast`!
    have s4 := (GenInvTNEq.sumOut_congr {c6Fin (a + 1)} s13).trans (GenInvTNEq.sumOut_cast _ _ _)
    have s5 := c6_sumOut_comm {c6Fin (a + 1 + k + 1)} {c6Fin (a + 1)} (.mul (.mul fA eMid) fLast)
    have s6 := GenInvTNEq.sumOut_mul_pull_right (inc := c6Inc) (Prem := c6Prem)
      {c6Fin (a + 1)} hDisjR (.mul fA eMid) fLast
    have s7 := (GenInvTNEq.sumOut_congr {c6Fin (a + 1 + k + 1)} s6).trans (GenInvTNEq.sumOut_cast _ _ _)
    have hChain : GenInvTNEq c6Inc c6Prem (c6Arc cs a (k + 2) (by omega))
        (.cast (by
          have hL := c6Arc_step_legs a k (by omega)
          have hR := c6Arc_right_legs a (k + 1) hk
          rw [hL, ← hStepEq]
          exact hR)
          (.sumOut {c6Fin (a + 1 + k + 1)} (.mul (.sumOut {c6Fin (a + 1)} (.mul fA eMid)) fLast))) := by
      dsimp only [c6Arc]
      exact (GenInvTNEq.cast_congr _ (s4.trans ((GenInvTNEq.cast_congr _
        (s5.trans ((GenInvTNEq.cast_congr _ s7).trans (GenInvTNEq.cast_cast _ _ _)))).trans
        (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _)
    -- Step 5: match `.mul (c6Arc cs a (k + 1)) (.factor (a+k+2))` by stripping the inner `cast`!
    have hFold : GenInvTNEq c6Inc c6Prem
        (.cast (c6Arc_right_legs a (k + 1) hk)
          (.sumOut {c6Fin (a + (k + 1) + 1)}
            (.mul (c6Arc cs a (k + 1) (by omega)) (.factor (c6Fin (a + (k + 1) + 1)) (cs (a + (k + 1) + 1))))))
        (.cast (by
          have hL := c6Arc_step_legs a k (by omega)
          have hR := c6Arc_right_legs a (k + 1) hk
          rw [hL, ← hStepEq]
          exact hR)
          (.sumOut {c6Fin (a + 1 + k + 1)} (.mul (.sumOut {c6Fin (a + 1)} (.mul fA eMid)) fLast))) := by
      dsimp only [c6Arc, fA, eMid, fLast]
      have hMul : GenInvTNEq c6Inc c6Prem
          (.mul (.cast (c6Arc_step_legs a k (by omega)) (.sumOut {c6Fin (a + 1)} (.mul (.factor (c6Fin a) (cs a)) (c6Arc cs (a + 1) k (by omega)))))
            (.factor (c6Fin (a + (k + 1) + 1)) (cs (a + (k + 1) + 1))))
          (.cast (by rw [c6Arc_step_legs a k (by omega)])
            (.mul (.sumOut {c6Fin (a + 1)} (.mul (.factor (c6Fin a) (cs a)) (c6Arc cs (a + 1) k (by omega))))
              (.factor (c6Fin (a + (k + 1) + 1)) (cs (a + (k + 1) + 1))))) :=
        GenInvTNEq.mul_cast_left (c6Arc_step_legs a k (by omega)) _ _
      have hSum := (GenInvTNEq.cast_congr (c6Arc_right_legs a (k + 1) hk)
        ((GenInvTNEq.sumOut_congr _ hMul).trans (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)
      have hSubst : ∀ (b₁ b₂ : ℕ) (hb : b₁ = b₂)
          {S T : Finset (Fin 6)} (e : TNExpr c6Inc S)
          (h1 : (S ∪ c6Inc (c6Fin b₁)) \ {c6Fin b₁} = T)
          (h2 : (S ∪ c6Inc (c6Fin b₂)) \ {c6Fin b₂} = T),
          GenInvTNEq c6Inc c6Prem
            (.cast h1 (.sumOut {c6Fin b₁} (.mul e (.factor (c6Fin b₁) (cs b₁)))))
            (.cast h2 (.sumOut {c6Fin b₂} (.mul e (.factor (c6Fin b₂) (cs b₂))))) := by
        intro b₁ b₂ hb; subst hb; intro _ _ _ _ _; exact GenInvTNEq.refl _
      exact hSum.trans (hSubst (a + (k + 1) + 1) (a + 1 + k + 1) hStepEq _ _ _)
    exact hChain.trans hFold.symm

/-! ### 2.2. Converting Monochrome `c6Arc` to `listProdExpr` & Premise Swaps -/

private def c6ArcList (a : ℕ) : ℕ → List (Fin 6)
  | 0 => [c6Fin a]
  | k + 1 => c6Fin a :: c6ArcList (a + 1) k

private def c6ArcInt (a : ℕ) : ℕ → Finset (Fin 6)
  | 0 => ∅
  | k + 1 => insert (c6Fin (a + 1)) (c6ArcInt (a + 1) k)

private lemma mem_c6ArcInt_iff (a k : ℕ) (v : Fin 6) :
    v ∈ c6ArcInt a k ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ v = c6Fin (a + j) := by
  induction k generalizing a with
  | zero => simp [c6ArcInt]
  | succ k ih =>
    simp only [c6ArcInt, Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨j, hj1, hjk, rfl⟩)
      · exact ⟨1, le_rfl, by omega, rfl⟩
      · exact ⟨j + 1, by omega, by omega, by congr 1; omega⟩
    · rintro ⟨j, hj1, hjk, rfl⟩
      by_cases h1 : j = 1
      · subst h1; exact Or.inl rfl
      · right; exact ⟨j - 1, by omega, by omega, by congr 1; omega⟩

private lemma c6ArcList_biUnion_sdiff_int (a k : ℕ) (hk : k ≤ 4) :
    (c6ArcList a k).toFinset.biUnion c6Inc \ c6ArcInt a k = {c6Fin a, c6Fin (a + k + 1)} := by
  induction k generalizing a with
  | zero =>
    simp [c6ArcList, c6ArcInt, c6Inc_c6Fin]
  | succ k ih =>
    have hIH := ih (a + 1) (by omega)
    have hDisj : Disjoint (c6Inc (c6Fin a)) (c6ArcInt (a + 1) k) := by
      rw [c6Inc_c6Fin, Finset.disjoint_left]
      intro v hv1 hv2
      rcases (mem_c6ArcInt_iff (a + 1) k v).mp hv2 with ⟨j, hj1, hjk, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with h | h
      · exact c6Fin_ne_of_lt (a := a) (b := a + 1 + j) (by omega) (by omega) h.symm
      · exact c6Fin_ne_of_lt (a := a + 1) (b := a + 1 + j) (by omega) (by omega) h.symm
    have h1 : (c6ArcList a (k + 1)).toFinset.biUnion c6Inc =
        c6Inc (c6Fin a) ∪ (c6ArcList (a + 1) k).toFinset.biUnion c6Inc := by
      ext v; simp [c6ArcList, Finset.mem_biUnion]
    have h2 : c6ArcInt a (k + 1) = c6ArcInt (a + 1) k ∪ {c6Fin (a + 1)} := by
      ext v; simp [c6ArcInt, or_comm]
    rw [h1, h2]
    have h3 : (c6Inc (c6Fin a) ∪ (c6ArcList (a + 1) k).toFinset.biUnion c6Inc) \
        (c6ArcInt (a + 1) k ∪ {c6Fin (a + 1)}) =
        (c6Inc (c6Fin a) ∪ ((c6ArcList (a + 1) k).toFinset.biUnion c6Inc \ c6ArcInt (a + 1) k)) \ {c6Fin (a + 1)} := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hA | hB, hni, hne⟩
        · exact ⟨Or.inl hA, hne⟩
        · exact ⟨Or.inr ⟨hB, hni⟩, hne⟩
      · rintro ⟨hA | ⟨hB, hni⟩, hne⟩
        · exact ⟨Or.inl hA, Finset.disjoint_left.mp hDisj hA, hne⟩
        · exact ⟨Or.inr hB, hni, hne⟩
    rw [h3, hIH]
    exact c6Arc_step_legs a k (by omega)

private lemma c6Arc_eq_listProd (m : Bool) (a k : ℕ) (hk : k ≤ 4) :
    GenInvTNEq c6Inc c6Prem (c6Arc (fun _ => m) a k hk)
      (.cast (c6ArcList_biUnion_sdiff_int a k hk)
        (.sumOut (c6ArcInt a k) (listProdExpr c6Inc m (c6ArcList a k)))) := by
  induction k generalizing a with
  | zero =>
    dsimp only [c6Arc, c6ArcList, c6ArcInt, listProdExpr]
    have h0 : (∅ : Finset (Fin 6)) = ([] : List (Fin 6)).toFinset.biUnion c6Inc := by simp
    have h1 : GenInvTNEq c6Inc c6Prem
        (.mul (.factor (c6Fin a) m) (.cast h0 .one))
        (.cast (by rw [← h0, Finset.union_empty]) (.factor (c6Fin a) m)) :=
      (GenInvTNEq.mul_cast_right h0 _ .one).trans
        ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_one _)).trans (GenInvTNEq.cast_cast _ _ _))
    have h1a : c6Inc (c6Fin a) ∪ ([] : List (Fin 6)).toFinset.biUnion c6Inc =
        ([c6Fin a] : List (Fin 6)).toFinset.biUnion c6Inc := by ext v; simp
    have h1b : c6Inc (c6Fin a) = ([c6Fin a] : List (Fin 6)).toFinset.biUnion c6Inc := by ext v; simp
    have h2 : GenInvTNEq c6Inc c6Prem
        (.cast h1a (.mul (.factor (c6Fin a) m) (.cast h0 .one)))
        (.cast h1b (.factor (c6Fin a) m)) :=
      (GenInvTNEq.cast_congr h1a h1).trans (GenInvTNEq.cast_cast _ _ _)
    have h3 := (GenInvTNEq.sumOut_congr ∅ h2).trans (GenInvTNEq.sumOut_cast h1b ∅ _)
    have h4 := GenInvTNEq.sumOut_empty (inc := c6Inc) (Prem := c6Prem) (.factor (c6Fin a) m)
    exact ((GenInvTNEq.cast_congr (c6ArcList_biUnion_sdiff_int a 0 hk)
      (h3.trans ((GenInvTNEq.cast_congr _ h4).trans (GenInvTNEq.cast_cast _ _ _)))).trans
      (GenInvTNEq.cast_cast _ _ _)).symm
  | succ k ih =>
    dsimp only [c6Arc]
    have hIH := ih (a + 1) (by omega)
    have hDisj : Disjoint (c6Inc (c6Fin a)) (c6ArcInt (a + 1) k) := by
      rw [c6Inc_c6Fin, Finset.disjoint_left]
      intro v hv1 hv2
      rcases (mem_c6ArcInt_iff (a + 1) k v).mp hv2 with ⟨j, hj1, hjk, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with h | h
      · exact c6Fin_ne_of_lt (a := a) (b := a + 1 + j) (by omega) (by omega) h.symm
      · exact c6Fin_ne_of_lt (a := a + 1) (b := a + 1 + j) (by omega) (by omega) h.symm
    have s1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor (c6Fin a) m)) hIH).trans
      (GenInvTNEq.mul_cast_right _ _ _)
    have s2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) (c6ArcInt (a + 1) k) hDisj
        (.factor (c6Fin a) m) (listProdExpr c6Inc m (c6ArcList (a + 1) k))).symm
    have s12 := s1.trans ((GenInvTNEq.cast_congr _ s2).trans (GenInvTNEq.cast_cast _ _ _))
    have s3 := (GenInvTNEq.sumOut_congr {c6Fin (a + 1)} s12).trans (GenInvTNEq.sumOut_cast _ _ _)
    have s4 := GenInvTNEq.sumOut_sumOut (inc := c6Inc) (Prem := c6Prem) (c6ArcInt (a + 1) k) {c6Fin (a + 1)}
      (.mul (.factor (c6Fin a) m) (listProdExpr c6Inc m (c6ArcList (a + 1) k)))
    have hW : c6ArcInt (a + 1) k ∪ {c6Fin (a + 1)} = c6ArcInt a (k + 1) := by
      ext v; simp [c6ArcInt, or_comm]
    have hU : c6Inc (c6Fin a) ∪ (c6ArcList (a + 1) k).toFinset.biUnion c6Inc =
        (c6ArcList a (k + 1)).toFinset.biUnion c6Inc := by
      ext v; simp [c6ArcList, Finset.mem_biUnion]
    have hS1 : (c6Inc (c6Fin a) ∪ (c6ArcList (a + 1) k).toFinset.biUnion c6Inc) \
        (c6ArcInt (a + 1) k ∪ {c6Fin (a + 1)}) = {c6Fin a, c6Fin (a + (k + 1) + 1)} := by
      rw [hU, hW]; exact c6ArcList_biUnion_sdiff_int a (k + 1) hk
    have hS2 : (c6Inc (c6Fin a) ∪ (c6ArcList (a + 1) k).toFinset.biUnion c6Inc) \
        c6ArcInt a (k + 1) = {c6Fin a, c6Fin (a + (k + 1) + 1)} := by
      rw [hU]; exact c6ArcList_biUnion_sdiff_int a (k + 1) hk
    have s5 := c6_sumOut_cast_set hW hS1 hS2
      (.mul (.factor (c6Fin a) m) (listProdExpr c6Inc m (c6ArcList (a + 1) k)))
    have sLeft := ((GenInvTNEq.cast_congr (c6Arc_step_legs a k (by omega))
      (s3.trans ((GenInvTNEq.cast_congr _ s4).trans (GenInvTNEq.cast_cast _ _ _)))).trans
      (GenInvTNEq.cast_cast _ _ _)).trans s5
    have hCastLP : GenInvTNEq c6Inc c6Prem
        (.cast (c6ArcList_biUnion_sdiff_int a (k + 1) hk)
          (.sumOut (c6ArcInt a (k + 1)) (listProdExpr c6Inc m (c6ArcList a (k + 1)))))
        (.cast hS2
          (.sumOut (c6ArcInt a (k + 1)) (.mul (.factor (c6Fin a) m) (listProdExpr c6Inc m (c6ArcList (a + 1) k))))) := by
      dsimp only [c6ArcList, listProdExpr]
      exact (GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _)
    exact sLeft.trans hCastLP.symm

private lemma c6Arc_swap (a k : ℕ) (hk : k ≤ 4)
    (hNodup : (c6ArcList a k).Nodup)
    (hP : ((c6ArcList a k).toFinset, {c6Fin a, c6Fin (a + k + 1)}) ∈ c6Prem)
    (hO : {c6Fin a, c6Fin (a + k + 1)} ⊆ (c6ArcList a k).toFinset.biUnion c6Inc)
    (hInt : ((c6ArcList a k).toFinset.biUnion c6Inc) \ {c6Fin a, c6Fin (a + k + 1)} = c6ArcInt a k)
    (m : Bool) :
    GenInvTNEq c6Inc c6Prem (c6Arc (fun _ => m) a k hk) (c6Arc (fun _ => !m) a k hk) := by
  have hbase := GenInvTNEq.premiseSwap_list (inc := c6Inc) (Prem := c6Prem)
    (c6ArcList a k) {c6Fin a, c6Fin (a + k + 1)} hNodup hP hO
  have hcore : GenInvTNEq c6Inc c6Prem (c6Arc (fun _ => false) a k hk) (c6Arc (fun _ => true) a k hk) := by
    have hL := c6Arc_eq_listProd false a k hk
    have hR := c6Arc_eq_listProd true a k hk
    have hW1 := c6_sumOut_cast_set hInt.symm (c6ArcList_biUnion_sdiff_int a k hk)
      (Finset.sdiff_sdiff_eq_self hO) (listProdExpr c6Inc false (c6ArcList a k))
    have hW2 := c6_sumOut_cast_set hInt.symm (c6ArcList_biUnion_sdiff_int a k hk)
      (Finset.sdiff_sdiff_eq_self hO) (listProdExpr c6Inc true (c6ArcList a k))
    exact (hL.trans hW1).trans ((GenInvTNEq.cast_congr _ hbase).trans (hR.trans hW2).symm)
  cases m
  · exact hcore
  · exact hcore.symm

/-- Splitting `[0, 5]` (`a = 0, k = 4`) at interior leg `3` into `[0, 3] * [3, 5]` (for Step 2). -/
private lemma c6Arc_0_4_split_3 (cs : ℕ → Bool) :
    GenInvTNEq c6Inc c6Prem (c6Arc cs 0 4 (by decide))
      (.cast (by decide)
        (.sumOut {3} (.mul (c6Arc cs 0 2 (by decide)) (c6Arc cs 3 1 (by decide))))) := by
  let f0 := TNExpr.factor (inc := c6Inc) (0 : Fin 6) (cs 0)
  let f1 := TNExpr.factor (inc := c6Inc) (1 : Fin 6) (cs 1)
  let f2 := TNExpr.factor (inc := c6Inc) (2 : Fin 6) (cs 2)
  let e35 := c6Arc cs 3 1 (by decide)
  -- Pull `sumOut {3}` out past `f1` and `f0`, then group `((f0 * (f1 * f2)) * e35)` and push `sumOut {2}, sumOut {1}` inside!
  have step2 : GenInvTNEq c6Inc c6Prem (c6Arc cs 1 3 (by decide))
      (.cast (by decide)
        (.sumOut {3} (.mul (c6Arc cs 1 1 (by decide)) e35))) := by
    have hPull := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) ({3} : Finset (Fin 6)) (by decide) f1 (.mul f2 e35)).symm
    have hAssoc := (GenInvTNEq.sumOut_congr ({3} : Finset (Fin 6))
      (GenInvTNEq.mul_assoc_symm (Prem := c6Prem) f1 f2 e35)).trans
      (GenInvTNEq.sumOut_cast _ _ _)
    have hIn : GenInvTNEq c6Inc c6Prem (.mul f1 (c6Arc cs 2 2 (by decide)))
        (.cast (by decide) (.sumOut {3} (.mul (.mul f1 f2) e35))) := by
      dsimp only [c6Arc]
      exact (GenInvTNEq.mul_cast_right _ _ _).trans
        ((GenInvTNEq.cast_congr _ (hPull.trans ((GenInvTNEq.cast_congr _ hAssoc).trans
          (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
    have hOut := (GenInvTNEq.sumOut_congr ({2} : Finset (Fin 6)) hIn).trans (GenInvTNEq.sumOut_cast _ _ _)
    have hComm := c6_sumOut_comm ({3} : Finset (Fin 6)) ({2} : Finset (Fin 6)) (.mul (.mul f1 f2) e35)
    have hPush := (GenInvTNEq.sumOut_congr ({3} : Finset (Fin 6))
      (GenInvTNEq.sumOut_mul_pull_right (inc := c6Inc) (Prem := c6Prem) ({2} : Finset (Fin 6)) (by decide) (.mul f1 f2) e35)).trans
      (GenInvTNEq.sumOut_cast _ _ _)
    have hLHS : GenInvTNEq c6Inc c6Prem (c6Arc cs 1 3 (by decide))
        (.cast (by decide) (.sumOut {3} (.mul (.sumOut {2} (.mul f1 f2)) e35))) := by
      dsimp only [c6Arc]
      exact (GenInvTNEq.cast_congr _ (hOut.trans ((GenInvTNEq.cast_congr _
        (hComm.trans ((GenInvTNEq.cast_congr _ hPush).trans (GenInvTNEq.cast_cast _ _ _)))).trans
        (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _)
    have hRHS : GenInvTNEq c6Inc c6Prem
        (.cast (by decide : ({c6Fin 1, c6Fin (1 + 1 + 1)} ∪ {c6Fin 3, c6Fin (3 + 1 + 1)}) \ ({3} : Finset (Fin 6)) =
          {c6Fin 1, c6Fin (1 + 3 + 1)})
          (.sumOut {3} (.mul (c6Arc cs 1 1 (by decide)) e35)))
        (.cast (by decide : ((c6Inc 1 ∪ c6Inc 2) \ ({2} : Finset (Fin 6)) ∪ {c6Fin 3, c6Fin (3 + 1 + 1)}) \ ({3} : Finset (Fin 6)) =
          {c6Fin 1, c6Fin (1 + 3 + 1)})
          (.sumOut {3} (.mul (.sumOut {2} (.mul f1 f2)) e35))) := by
      dsimp only [c6Arc]
      have hm1 := GenInvTNEq.mul_cast_right (inc := c6Inc) (Prem := c6Prem) (c6Inc_c6Fin 2) f1 f2
      have hs1 := (GenInvTNEq.cast_congr (c6Arc_step_legs 1 0 (by decide))
        ((GenInvTNEq.sumOut_congr _ hm1).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
        (GenInvTNEq.cast_cast _ _ _)
      have hm2 := (GenInvTNEq.mul_congr hs1 (GenInvTNEq.refl e35)).trans (GenInvTNEq.mul_cast_left _ _ _)
      exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hm2).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
        (GenInvTNEq.cast_cast _ _ _)
    exact hLHS.trans hRHS.symm
  -- Now do the same at `f0`!
  have hIn0 : GenInvTNEq c6Inc c6Prem (.mul f0 (c6Arc cs 1 3 (by decide)))
      (.cast (by decide) (.sumOut {3} (.mul (.mul f0 (c6Arc cs 1 1 (by decide))) e35))) := by
    have s1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl f0) step2).trans (GenInvTNEq.mul_cast_right _ _ _)
    have s2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) ({3} : Finset (Fin 6)) (by decide)
        f0 (.mul (c6Arc cs 1 1 (by decide)) e35)).symm
    have s3 := (GenInvTNEq.sumOut_congr ({3} : Finset (Fin 6))
      (GenInvTNEq.mul_assoc_symm (Prem := c6Prem) f0 (c6Arc cs 1 1 (by decide)) e35)).trans (GenInvTNEq.sumOut_cast _ _ _)
    exact s1.trans ((GenInvTNEq.cast_congr _ (s2.trans ((GenInvTNEq.cast_congr _ s3).trans
      (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  have hOut0 := (GenInvTNEq.sumOut_congr ({1} : Finset (Fin 6)) hIn0).trans (GenInvTNEq.sumOut_cast _ _ _)
  have hComm0 := c6_sumOut_comm ({3} : Finset (Fin 6)) ({1} : Finset (Fin 6)) (.mul (.mul f0 (c6Arc cs 1 1 (by decide))) e35)
  have hPush0 := (GenInvTNEq.sumOut_congr ({3} : Finset (Fin 6))
    (GenInvTNEq.sumOut_mul_pull_right (inc := c6Inc) (Prem := c6Prem) ({1} : Finset (Fin 6)) (by decide)
      (.mul f0 (c6Arc cs 1 1 (by decide))) e35)).trans (GenInvTNEq.sumOut_cast _ _ _)
  have hLHS0 : GenInvTNEq c6Inc c6Prem (c6Arc cs 0 4 (by decide))
      (.cast (by decide) (.sumOut {3} (.mul (.sumOut {1} (.mul f0 (c6Arc cs 1 1 (by decide)))) e35))) := by
    dsimp only [c6Arc]
    exact (GenInvTNEq.cast_congr _ (hOut0.trans ((GenInvTNEq.cast_congr _
      (hComm0.trans ((GenInvTNEq.cast_congr _ hPush0).trans (GenInvTNEq.cast_cast _ _ _)))).trans
      (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _)
  have hRHS0 : GenInvTNEq c6Inc c6Prem
      (.cast (by decide : ({c6Fin 0, c6Fin (0 + 2 + 1)} ∪ {c6Fin 3, c6Fin (3 + 1 + 1)}) \ ({3} : Finset (Fin 6)) =
        {c6Fin 0, c6Fin (0 + 4 + 1)})
        (.sumOut {3} (.mul (c6Arc cs 0 2 (by decide)) e35)))
      (.cast (by decide : ((c6Inc 0 ∪ {c6Fin 1, c6Fin (1 + 1 + 1)}) \ ({1} : Finset (Fin 6)) ∪ {c6Fin 3, c6Fin (3 + 1 + 1)}) \ ({3} : Finset (Fin 6)) =
        {c6Fin 0, c6Fin (0 + 4 + 1)})
        (.sumOut {3} (.mul (.sumOut {1} (.mul f0 (c6Arc cs 1 1 (by decide)))) e35))) := by
    dsimp only [c6Arc]
    have hm := GenInvTNEq.mul_cast_left (inc := c6Inc) (Prem := c6Prem) (c6Arc_step_legs 0 1 (by decide))
      (.sumOut {1} (.mul f0 (c6Arc cs 1 1 (by decide)))) e35
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hm).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
      (GenInvTNEq.cast_cast _ _ _)
  exact hLHS0.trans hRHS0.symm

/-! ### 2.3. Single-Inverse Cut State & General Slide Rules -/

/-- Rectangular inverse body `Q = M₀ M₁ M₂ M₃` (color `false`), open legs `{0} ∪ {4}`. -/
private def c6Q : TNExpr c6Inc (({0} : Finset (Fin 6)) ∪ {4}) :=
  .cast (by decide) (c6Arc (fun _ => false) 0 3 (by decide))

private lemma c6Cut_out_legs {q p : ℕ} (hqp : q < p) :
    {c6Fin q, c6Fin (q + (p - q - 1) + 1)} = ({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q} := by
  have h : q + (p - q - 1) + 1 = p := by omega
  rw [h]; ext v; simp [or_comm]

private lemma c6Cut_left_legs {p : ℕ} (hp : p ≤ 9) :
    {c6Fin p, c6Fin (p + (10 - p - 1) + 1)} = ({c6Fin p} : Finset (Fin 6)) ∪ {4} := by
  have h : p + (10 - p - 1) + 1 = 10 := by omega
  rw [h]; ext v; simp [c6Fin]

private lemma c6Cut_right_legs {q : ℕ} (hq : 1 ≤ q) :
    {c6Fin 0, c6Fin (0 + (q - 1) + 1)} = ({0} : Finset (Fin 6)) ∪ {c6Fin q} := by
  have h : 0 + (q - 1) + 1 = q := by omega
  rw [h]; ext v; simp [c6Fin]

private lemma c6Cut_total_legs {q p : ℕ} (hqp : q < p) :
    (({c6Fin q, c6Fin (q + (p - q - 1) + 1)} ∪ (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q})) \
      (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q})) = ∅ := by
  rw [c6Cut_out_legs hqp, Finset.union_idempotent, Finset.sdiff_self]

private lemma c6Arc_shift6 (m : Bool) (a k : ℕ) (hk : k ≤ 4) :
    GenInvTNEq c6Inc c6Prem (c6Arc (fun _ => m) (a + 6) k hk)
      (.cast (by
        have h1 : c6Fin (a + 6) = c6Fin a := Fin.ext (by simp [c6Fin])
        have h2 : c6Fin (a + 6 + k + 1) = c6Fin (a + k + 1) :=
          Fin.ext (by dsimp only [c6Fin]; omega)
        rw [h1, h2]) (c6Arc (fun _ => m) a k hk)) := by
  have h1 : c6ArcList (a + 6) k = c6ArcList a k := by
    clear hk
    induction k generalizing a with
    | zero => simp [c6ArcList, c6Fin]
    | succ k ih =>
      simp only [c6ArcList]
      have hf : c6Fin (a + 6) = c6Fin a := Fin.ext (by simp [c6Fin])
      have hEq : a + 6 + 1 = (a + 1) + 6 := by omega
      rw [hf, hEq, ih (a + 1)]
  have h2 : c6ArcInt (a + 6) k = c6ArcInt a k := by
    clear hk h1
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      simp only [c6ArcInt]
      have hf : c6Fin (a + 6 + 1) = c6Fin (a + 1) := Fin.ext (by dsimp only [c6Fin]; omega)
      have hEq : a + 6 + 1 = (a + 1) + 6 := by omega
      rw [hf, hEq, ih (a + 1)]
  have hL := c6Arc_eq_listProd m (a + 6) k hk
  have hR := c6Arc_eq_listProd m a k hk
  have hBridge : GenInvTNEq c6Inc c6Prem
      (.cast (c6ArcList_biUnion_sdiff_int (a + 6) k hk)
        (.sumOut (c6ArcInt (a + 6) k) (listProdExpr c6Inc m (c6ArcList (a + 6) k))))
      (.cast (by
        have ha : c6Fin (a + 6) = c6Fin a := Fin.ext (by simp [c6Fin])
        have hb : c6Fin (a + 6 + k + 1) = c6Fin (a + k + 1) :=
          Fin.ext (by dsimp only [c6Fin]; omega)
        rw [ha, hb])
        (.cast (c6ArcList_biUnion_sdiff_int a k hk)
          (.sumOut (c6ArcInt a k) (listProdExpr c6Inc m (c6ArcList a k))))) := by
    have hAux : ∀ (l₁ l₂ : List (Fin 6)) (hl : l₁ = l₂) (W₁ W₂ : Finset (Fin 6)) (hW : W₁ = W₂)
        {S₁ S₂ : Finset (Fin 6)} (hS : S₁ = S₂)
        (h1' : l₁.toFinset.biUnion c6Inc \ W₁ = S₂)
        (h2' : l₂.toFinset.biUnion c6Inc \ W₂ = S₁),
        GenInvTNEq c6Inc c6Prem (.cast h1' (.sumOut W₁ (listProdExpr c6Inc m l₁)))
          (.cast hS (.cast h2' (.sumOut W₂ (listProdExpr c6Inc m l₂)))) := by
      intro l₁ l₂ hl W₁ W₂ hW S₁ S₂ hS h1' h2'
      subst hl; subst hW; subst hS
      exact (GenInvTNEq.cast_cast h2' rfl _).symm
    exact hAux (c6ArcList (a + 6) k) (c6ArcList a k) h1 (c6ArcInt (a + 6) k) (c6ArcInt a k) h2 _ _ _
  exact hL.trans (hBridge.trans (GenInvTNEq.cast_congr _ hR.symm))

/-- Single-inverse cut state at cut `(q, p)` with 10-site coloring `cs : ℕ → Bool`:
closes the outside arc `[q, p]` against `genInvContr (left = [p, 10]) (body = Q) (right = [0, q])`. -/
private def c6CutState (cs : ℕ → Bool) (q p : ℕ)
    (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hp5 : 5 ≤ p) (hp9 : p ≤ 9)
    (hqp : q < p) (hqp5 : p - q ≤ 5)
    (hP4 : c6Fin p ≠ 4) (hQ0 : c6Fin q ≠ 0) (hPQ : c6Fin p ≠ c6Fin q) :
    TNExpr c6Inc ∅ :=
  let eOut := c6Arc cs q (p - q - 1) (by omega)
  let eL : TNExpr c6Inc (({c6Fin p} : Finset (Fin 6)) ∪ {4}) :=
    .cast (c6Cut_left_legs hp9) (c6Arc cs p (10 - p - 1) (by omega))
  let eR : TNExpr c6Inc (({0} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    .cast (c6Cut_right_legs hq1) (c6Arc cs 0 (q - 1) (by omega))
  let sand : TNExpr c6Inc (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    .genInvContr (R := {0}) (C := {4}) (S₁ := {c6Fin p}) (S₂ := {c6Fin q})
      (by decide)
      (Finset.disjoint_singleton.mpr hP4)
      (Finset.disjoint_singleton.mpr hQ0.symm)
      (Finset.disjoint_singleton.mpr hPQ)
      eL c6Q eR
  .cast (c6Cut_total_legs hqp) (.sumOut (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q}) (.mul eOut sand))

private lemma c6CutState_congr_out {cs₁ cs₂ : ℕ → Bool} {q p : ℕ}
    (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hp5 : 5 ≤ p) (hp9 : p ≤ 9)
    (hqp : q < p) (hqp5 : p - q ≤ 5)
    (hP4 : c6Fin p ≠ 4) (hQ0 : c6Fin q ≠ 0) (hPQ : c6Fin p ≠ c6Fin q)
    (hL : ∀ i, p ≤ i → i ≤ 9 → cs₁ i = cs₂ i)
    (hR : ∀ i, i ≤ q - 1 → cs₁ i = cs₂ i)
    (hOut : GenInvTNEq c6Inc c6Prem (c6Arc cs₁ q (p - q - 1) (by omega)) (c6Arc cs₂ q (p - q - 1) (by omega))) :
    GenInvTNEq c6Inc c6Prem
      (c6CutState cs₁ q p hq1 hq5 hp5 hp9 hqp hqp5 hP4 hQ0 hPQ)
      (c6CutState cs₂ q p hq1 hq5 hp5 hp9 hqp hqp5 hP4 hQ0 hPQ) := by
  unfold c6CutState
  have hEqL : c6Arc cs₁ p (10 - p - 1) (by omega) = c6Arc cs₂ p (10 - p - 1) (by omega) :=
    c6Arc_congr (by omega) (fun i hi1 hi2 => hL i hi1 (by omega))
  have hEqR : c6Arc cs₁ 0 (q - 1) (by omega) = c6Arc cs₂ 0 (q - 1) (by omega) :=
    c6Arc_congr (by omega) (fun i _ hi2 => hR i (by omega))
  rw [hEqL, hEqR]
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.mul_congr hOut (GenInvTNEq.refl _)))

private lemma c6CutState_congr_left {cs₁ cs₂ : ℕ → Bool} {q p : ℕ}
    (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hp5 : 5 ≤ p) (hp9 : p ≤ 9)
    (hqp : q < p) (hqp5 : p - q ≤ 5)
    (hP4 : c6Fin p ≠ 4) (hQ0 : c6Fin q ≠ 0) (hPQ : c6Fin p ≠ c6Fin q)
    (hOut : ∀ i, q ≤ i → i ≤ p - 1 → cs₁ i = cs₂ i)
    (hR : ∀ i, i ≤ q - 1 → cs₁ i = cs₂ i)
    (hL : GenInvTNEq c6Inc c6Prem (c6Arc cs₁ p (10 - p - 1) (by omega)) (c6Arc cs₂ p (10 - p - 1) (by omega))) :
    GenInvTNEq c6Inc c6Prem
      (c6CutState cs₁ q p hq1 hq5 hp5 hp9 hqp hqp5 hP4 hQ0 hPQ)
      (c6CutState cs₂ q p hq1 hq5 hp5 hp9 hqp hqp5 hP4 hQ0 hPQ) := by
  unfold c6CutState
  have hEqOut : c6Arc cs₁ q (p - q - 1) (by omega) = c6Arc cs₂ q (p - q - 1) (by omega) :=
    c6Arc_congr (by omega) (fun i hi1 hi2 => hOut i hi1 (by omega))
  have hEqR : c6Arc cs₁ 0 (q - 1) (by omega) = c6Arc cs₂ 0 (q - 1) (by omega) :=
    c6Arc_congr (by omega) (fun i _ hi2 => hR i (by omega))
  rw [hEqOut, hEqR]
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _)
      (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.cast_congr _ hL) (GenInvTNEq.refl _) (GenInvTNEq.refl _))))

private lemma c6CutState_congr_right {cs₁ cs₂ : ℕ → Bool} {q p : ℕ}
    (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hp5 : 5 ≤ p) (hp9 : p ≤ 9)
    (hqp : q < p) (hqp5 : p - q ≤ 5)
    (hP4 : c6Fin p ≠ 4) (hQ0 : c6Fin q ≠ 0) (hPQ : c6Fin p ≠ c6Fin q)
    (hOut : ∀ i, q ≤ i → i ≤ p - 1 → cs₁ i = cs₂ i)
    (hL : ∀ i, p ≤ i → i ≤ 9 → cs₁ i = cs₂ i)
    (hR : GenInvTNEq c6Inc c6Prem (c6Arc cs₁ 0 (q - 1) (by omega)) (c6Arc cs₂ 0 (q - 1) (by omega))) :
    GenInvTNEq c6Inc c6Prem
      (c6CutState cs₁ q p hq1 hq5 hp5 hp9 hqp hqp5 hP4 hQ0 hPQ)
      (c6CutState cs₂ q p hq1 hq5 hp5 hp9 hqp hqp5 hP4 hQ0 hPQ) := by
  unfold c6CutState
  have hEqOut : c6Arc cs₁ q (p - q - 1) (by omega) = c6Arc cs₂ q (p - q - 1) (by omega) :=
    c6Arc_congr (by omega) (fun i hi1 hi2 => hOut i hi1 (by omega))
  have hEqL : c6Arc cs₁ p (10 - p - 1) (by omega) = c6Arc cs₂ p (10 - p - 1) (by omega) :=
    c6Arc_congr (by omega) (fun i hi1 hi2 => hL i hi1 (by omega))
  rw [hEqOut, hEqL]
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _)
      (GenInvTNEq.genInv_congr _ _ _ _ (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_congr _ hR))))

/-- **General Right-Cut Slide (`c6Cut_slideRight`):**
Slides the right cut endpoint `q ↦ q + 1` by pulling `factor (c6Fin q)` off the outside arc
and through `genInv_mul_right` + `genInv_sumOut_right` into the right flank `[0, q + 1]`. -/
private lemma c6Cut_slideRight (cs : ℕ → Bool) (q p : ℕ)
    (hq1 : 1 ≤ q) (hq4 : q ≤ 4) (hp5 : 5 ≤ p) (hp9 : p ≤ 9)
    (hqp : q + 1 < p) (hqp5 : p - q ≤ 5)
    (hP4 : c6Fin p ≠ 4) (hQ0 : c6Fin q ≠ 0) (hPQ : c6Fin p ≠ c6Fin q)
    (hQ10 : c6Fin (q + 1) ≠ 0) (hPQ1 : c6Fin p ≠ c6Fin (q + 1)) :
    GenInvTNEq c6Inc c6Prem
      (c6CutState cs q p hq1 (by omega) hp5 hp9 (by omega) hqp5 hP4 hQ0 hPQ)
      (c6CutState cs (q + 1) p (by omega) (by omega) hp5 hp9 hqp (by omega) hP4 hQ10 hPQ1) := by
  have hQneQ1 : c6Fin q ≠ c6Fin (q + 1) := c6Fin_ne_of_lt (by omega) (by omega)
  let fq := TNExpr.factor (inc := c6Inc) (c6Fin q) (cs q)
  let eOut' := c6Arc cs (q + 1) (p - (q + 1) - 1) (by omega)
  let eL : TNExpr c6Inc (({c6Fin p} : Finset (Fin 6)) ∪ {4}) :=
    .cast (c6Cut_left_legs hp9) (c6Arc cs p (10 - p - 1) (by omega))
  let eR : TNExpr c6Inc (({0} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    .cast (c6Cut_right_legs hq1) (c6Arc cs 0 (q - 1) (by omega))
  let sand : TNExpr c6Inc (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    .genInvContr (R := {0}) (C := {4}) (S₁ := {c6Fin p}) (S₂ := {c6Fin q})
      (by decide) (Finset.disjoint_singleton.mpr hP4)
      (Finset.disjoint_singleton.mpr hQ0.symm) (Finset.disjoint_singleton.mpr hPQ)
      eL c6Q eR
  -- Step 1: Rewrite `eOut = c6Arc cs q (p - q - 1)` as `sumOut {q+1} (fq * eOut')`.
  have hIdxEq : p - q - 1 = (p - (q + 1) - 1) + 1 := by omega
  have hOutSplit : GenInvTNEq c6Inc c6Prem
      (c6Arc cs q (p - q - 1) (by omega))
      (.cast (by
        have h := c6Arc_step_legs q (p - (q + 1) - 1) (by omega)
        have hE : q + (p - (q + 1) - 1 + 1) + 1 = q + (p - q - 1) + 1 := by omega
        rwa [hE] at h)
        (.sumOut {c6Fin (q + 1)} (.mul fq eOut'))) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ ≤ 4) (h2 : k₂ ≤ 4),
        GenInvTNEq c6Inc c6Prem (c6Arc cs q k₁ h1)
          (.cast (by rw [hk]) (c6Arc cs q k₂ h2)) := by
      intro k₁ k₂ hk h1 h2; subst hk; exact (GenInvTNEq.cast_rfl _).symm
    have h1 := hAux (p - q - 1) ((p - (q + 1) - 1) + 1) hIdxEq (by omega) (by omega)
    dsimp only [c6Arc] at h1
    exact h1.trans (GenInvTNEq.cast_cast _ _ _)
  -- Step 2: Pull `sumOut {q+1}` out of `eOut * sand`, combine with `sumOut {p, q}` into `sumOut {p, q, q+1}`.
  have hDisjSandQ1 : Disjoint (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q}) {c6Fin (q + 1)} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hPQ1.symm, hQneQ1.symm⟩
  have hMulOut : GenInvTNEq c6Inc c6Prem
      (.mul (c6Arc cs q (p - q - 1) (by omega)) sand)
      (.cast (by
        have h1 := c6Cut_out_legs (q := q) (p := p) (by omega)
        have h2 := c6Arc_step_legs q (p - (q + 1) - 1) (by omega)
        have hE : q + (p - (q + 1) - 1 + 1) + 1 = q + (p - q - 1) + 1 := by omega
        rw [hE] at h2
        rw [← h2]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hA | hB, hne⟩
          · exact Or.inl ⟨hA, hne⟩
          · exact Or.inr hB
        · rintro (⟨hA, hne⟩ | hB)
          · exact ⟨Or.inl hA, hne⟩
          · exact ⟨Or.inr hB, by rcases hB with rfl | rfl; exact hPQ1; exact hQneQ1⟩)
        (.sumOut {c6Fin (q + 1)} (.mul (.mul fq eOut') sand))) := by
    have p1 := (GenInvTNEq.mul_congr hOutSplit (GenInvTNEq.refl sand)).trans (GenInvTNEq.mul_cast_left _ _ _)
    have p2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_right (inc := c6Inc) (Prem := c6Prem) {c6Fin (q + 1)} hDisjSandQ1 (.mul fq eOut') sand).symm
    exact p1.trans ((GenInvTNEq.cast_congr _ p2).trans (GenInvTNEq.cast_cast _ _ _))
  -- Step 3: Rearrange `(fq * eOut') * sand ≈ eOut' * (sand * fq)`.
  have hRearr : GenInvTNEq c6Inc c6Prem
      (.mul (.mul fq eOut') sand)
      (.cast (by ext v; simp only [Finset.mem_union]; tauto)
        (.mul eOut' (.mul sand fq))) := by
    have a1 := GenInvTNEq.mul_congr (GenInvTNEq.mul_comm (inc := c6Inc) (Prem := c6Prem) fq eOut') (GenInvTNEq.refl sand)
    have a2 := a1.trans (GenInvTNEq.mul_cast_left _ _ _)
    have a3 := GenInvTNEq.mul_assoc (inc := c6Inc) (Prem := c6Prem) eOut' fq sand
    have a4 := GenInvTNEq.mul_congr (GenInvTNEq.refl eOut') (GenInvTNEq.mul_comm (inc := c6Inc) (Prem := c6Prem) fq sand)
    have a5 := a4.trans (GenInvTNEq.mul_cast_right _ _ _)
    exact a2.trans ((GenInvTNEq.cast_congr _ (a3.trans ((GenInvTNEq.cast_congr _ a5).trans
      (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  -- Step 4: Pull `sumOut {q}` into `sand * fq` and apply `genInv_mul_right` + `genInv_sumOut_right`!
  have hRV : Disjoint ({0} : Finset (Fin 6)) (c6Inc (c6Fin q)) := by
    rw [c6Inc_c6Fin, Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hQ0.symm, hQ10.symm⟩
  have hS1V : Disjoint ({c6Fin p} : Finset (Fin 6)) (c6Inc (c6Fin q)) := by
    rw [c6Inc_c6Fin, Finset.disjoint_singleton_left]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hPQ, hPQ1⟩
  have hS2New : (({c6Fin q} : Finset (Fin 6)) ∪ c6Inc (c6Fin q)) \ {c6Fin q} = {c6Fin (q + 1)} := by
    rw [c6Inc_c6Fin]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact absurd rfl hne
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), hQneQ1.symm⟩
  have hPullCast : ({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin (q + 1)} =
      ((({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q}) ∪ c6Inc (c6Fin q)) \ {c6Fin q} := by
    rw [c6Inc_c6Fin]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl rfl), hPQ⟩
      · exact ⟨Or.inr (Or.inr rfl), hQneQ1.symm⟩
    · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact Or.inr rfl
  have hPullSand : GenInvTNEq c6Inc c6Prem
      (.sumOut {c6Fin q} (.mul sand fq))
      (.cast hPullCast
        (.genInvContr (R := {0}) (C := {4}) (S₁ := {c6Fin p}) (S₂ := {c6Fin (q + 1)})
          (by decide) (Finset.disjoint_singleton.mpr hP4)
          (Finset.disjoint_singleton.mpr hQ10.symm) (Finset.disjoint_singleton.mpr hPQ1)
          eL c6Q (.cast (c6Cut_right_legs (by omega : 1 ≤ q + 1)) (c6Arc cs 0 q (by omega))))) := by
    have g1 := GenInvTNEq.genInv_mul_right (inc := c6Inc) (Prem := c6Prem)
      (by decide : Disjoint ({0} : Finset (Fin 6)) {4})
      (Finset.disjoint_singleton.mpr hP4) (Finset.disjoint_singleton.mpr hQ0.symm)
      (Finset.disjoint_singleton.mpr hPQ) hRV hS1V eL c6Q eR fq
    have g2 := (GenInvTNEq.sumOut_congr {c6Fin q} g1).trans (GenInvTNEq.sumOut_cast _ _ _)
    have g3 := GenInvTNEq.genInv_sumOut_right (inc := c6Inc) (Prem := c6Prem)
      (by decide : Disjoint ({0} : Finset (Fin 6)) {4})
      (Finset.disjoint_singleton.mpr hP4)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hQ0.symm, hRV⟩)
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton.mpr hPQ, hS1V⟩)
      {c6Fin q} (Finset.disjoint_singleton.mpr hQ0) (Finset.disjoint_singleton.mpr hPQ.symm)
      eL c6Q (.cast (Finset.union_assoc {0} {c6Fin q} (c6Inc (c6Fin q))) (.mul eR fq))
    have g4 := c6_genInvContr_cast_S2 hS2New
      (by decide : Disjoint ({0} : Finset (Fin 6)) {4}) (Finset.disjoint_singleton.mpr hP4)
      (by rw [hS2New]; exact Finset.disjoint_singleton.mpr hQ10.symm)
      (by rw [hS2New]; exact Finset.disjoint_singleton.mpr hPQ1)
      (Finset.disjoint_singleton.mpr hQ10.symm) (Finset.disjoint_singleton.mpr hPQ1)
      (by rw [hS2New]; exact hPullCast) hPullCast eL c6Q
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hW⟩
        · rintro (h1 | ⟨h2, hW⟩)
          · exact ⟨Or.inl h1, Finset.disjoint_right.mp (Finset.disjoint_singleton.mpr hQ0) h1⟩
          · exact ⟨Or.inr h2, hW⟩)
        (.sumOut {c6Fin q} (.cast (Finset.union_assoc {0} {c6Fin q} (c6Inc (c6Fin q))) (.mul eR fq))))
    -- Match the right flank inside `genInvContr` with `c6Arc cs 0 q` via `c6Arc_split_right`!
    have hFlank : GenInvTNEq c6Inc c6Prem
        (.cast (by rw [hS2New] : ({0} : Finset (Fin 6)) ∪ (({c6Fin q} ∪ c6Inc (c6Fin q)) \ {c6Fin q}) =
          ({0} : Finset (Fin 6)) ∪ {c6Fin (q + 1)})
          (.cast (by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hW⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h2, hW⟩
            · rintro (h1 | ⟨h2, hW⟩)
              · exact ⟨Or.inl h1, Finset.disjoint_right.mp (Finset.disjoint_singleton.mpr hQ0) h1⟩
              · exact ⟨Or.inr h2, hW⟩)
            (.sumOut {c6Fin q} (.cast (Finset.union_assoc {0} {c6Fin q} (c6Inc (c6Fin q))) (.mul eR fq)))))
        (.cast (c6Cut_right_legs (by omega : 1 ≤ q + 1)) (c6Arc cs 0 q (by omega))) := by
      refine ((GenInvTNEq.cast_cast _ _ _).trans
        ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))).trans ?_
      have f2 : GenInvTNEq c6Inc c6Prem (.mul eR fq)
          (.cast (by rw [c6Cut_right_legs hq1]) (.mul (c6Arc cs 0 (q - 1) (by omega)) fq)) :=
        GenInvTNEq.mul_cast_left (c6Cut_right_legs hq1) _ _
      refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ f2).trans
        (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)).trans ?_
      have hSplit := (c6Arc_split_right cs 0 (q - 1) (by omega)).symm
      have hSub : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) {T : Finset (Fin 6)}
          (hC1 : ({c6Fin 0, c6Fin (0 + (q - 1) + 1)} ∪ c6Inc (c6Fin a₁)) \ {c6Fin a₁} = T)
          (hC2 : ({c6Fin 0, c6Fin (0 + (q - 1) + 1)} ∪ c6Inc (c6Fin a₂)) \ {c6Fin a₂} = T),
          GenInvTNEq c6Inc c6Prem
            (.cast hC1 (.sumOut {c6Fin a₁} (.mul (c6Arc cs 0 (q - 1) (by omega)) (.factor (c6Fin a₁) (cs a₁)))))
            (.cast hC2 (.sumOut {c6Fin a₂} (.mul (c6Arc cs 0 (q - 1) (by omega)) (.factor (c6Fin a₂) (cs a₂))))) := by
        intro a₁ a₂ ha _ _ _; subst ha; exact GenInvTNEq.refl _
      have hqEq : q = 0 + (q - 1) + 1 := by omega
      have hq1Eq : (q - 1) + 1 = q := by omega
      have hF5a : ({c6Fin 0, c6Fin (0 + (q - 1) + 1)} ∪ c6Inc (c6Fin (0 + (q - 1) + 1))) \ {c6Fin (0 + (q - 1) + 1)} =
          ({0} : Finset (Fin 6)) ∪ {c6Fin (q + 1)} := by
        rw [c6Arc_right_legs 0 (q - 1) (by omega), hq1Eq]; exact c6Cut_right_legs (by omega : 1 ≤ q + 1)
      have hF5b : {c6Fin 0, c6Fin (0 + ((q - 1) + 1) + 1)} = ({0} : Finset (Fin 6)) ∪ {c6Fin (q + 1)} := by
        rw [hq1Eq]; exact c6Cut_right_legs (by omega : 1 ≤ q + 1)
      refine (hSub q (0 + (q - 1) + 1) hqEq _ hF5a).trans ?_
      have f5 : GenInvTNEq c6Inc c6Prem
          (.cast hF5a
            (.sumOut {c6Fin (0 + (q - 1) + 1)} (.mul (c6Arc cs 0 (q - 1) (by omega)) (.factor (c6Fin (0 + (q - 1) + 1)) (cs (0 + (q - 1) + 1))))))
          (.cast hF5b (c6Arc cs 0 ((q - 1) + 1) (by omega))) :=
        (GenInvTNEq.cast_cast (c6Arc_right_legs 0 (q - 1) (by omega)) hF5b _).symm.trans
          (GenInvTNEq.cast_congr hF5b hSplit)
      have f6 : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ ≤ 4) (h2 : k₂ ≤ 4)
          (hc1 : {c6Fin 0, c6Fin (0 + k₁ + 1)} = ({0} : Finset (Fin 6)) ∪ {c6Fin (q + 1)})
          (hc2 : {c6Fin 0, c6Fin (0 + k₂ + 1)} = ({0} : Finset (Fin 6)) ∪ {c6Fin (q + 1)}),
          GenInvTNEq c6Inc c6Prem (.cast hc1 (c6Arc cs 0 k₁ h1)) (.cast hc2 (c6Arc cs 0 k₂ h2)) := by
        intro k₁ k₂ hk _ _ _ _; subst hk; exact GenInvTNEq.refl _
      exact f5.trans (f6 ((q - 1) + 1) q hq1Eq (by omega) (by omega) _ _)
    exact (g2.trans ((GenInvTNEq.cast_congr _ g3).trans (GenInvTNEq.cast_cast _ _ _))).trans
      (g4.trans (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.refl _) (GenInvTNEq.refl _) hFlank)))
  -- Step 5: Assemble the full outer `sumOut` chain!
  have hDisjOut'Q : Disjoint ({c6Fin (q + 1), c6Fin (q + 1 + (p - (q + 1) - 1) + 1)} : Finset (Fin 6)) ({c6Fin q} : Finset (Fin 6)) := by
    rw [c6Cut_out_legs hqp, Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hPQ.symm, hQneQ1⟩
  have hW_eq : ({c6Fin (q + 1)} : Finset (Fin 6)) ∪ (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q}) =
      {c6Fin q} ∪ (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin (q + 1)}) := by
    rw [Finset.union_comm ({c6Fin p} : Finset (Fin 6)) {c6Fin q}, Finset.union_left_comm,
        Finset.union_comm ({c6Fin (q + 1)} : Finset (Fin 6)) {c6Fin p}]
  unfold c6CutState
  have c1 := (GenInvTNEq.cast_congr (c6Cut_total_legs (by omega : q < p))
    ((GenInvTNEq.sumOut_congr _ hMulOut).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
    (GenInvTNEq.cast_cast _ _ _)
  have c2 := c1.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_sumOut {c6Fin (q + 1)} _ _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  have hSdiff2 : (((c6Inc (c6Fin q) ∪ {c6Fin (q + 1), c6Fin (q + 1 + (p - (q + 1) - 1) + 1)}) ∪
      (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin q})) \
      ({c6Fin q} ∪ (({c6Fin p} : Finset (Fin 6)) ∪ {c6Fin (q + 1)}))) = ∅ := by
    rw [c6Inc_c6Fin, c6Cut_out_legs hqp, Finset.sdiff_eq_empty_iff_subset]
    intro v hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with ((h | h) | (h | h)) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  have c3 := c2.trans (c6_sumOut_cast_set hW_eq _ hSdiff2 _)
  have c4 := c3.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_split {c6Fin q} _ _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  have c5 := (GenInvTNEq.sumOut_congr {c6Fin q} hRearr).trans (GenInvTNEq.sumOut_cast _ _ _)
  have c6 := GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) {c6Fin q} hDisjOut'Q eOut' (.mul sand fq)
  have c7 := (GenInvTNEq.mul_congr (GenInvTNEq.refl eOut') hPullSand).trans (GenInvTNEq.mul_cast_right _ _ _)
  have cInner := c5.trans ((GenInvTNEq.cast_congr _ (c6.trans ((GenInvTNEq.cast_congr _ c7).trans
    (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  exact c4.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ cInner).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _))

/-- **General Left-Cut Slide (`c6Cut_slideLeft`):**
Slides the left cut endpoint `p' + 1 ↦ p'` by peeling `factor (c6Fin p')` off the outside arc
and pulling it through `genInv_mul_left` + `genInv_sumOut_left` into the left flank `[p', 10]`. -/
private lemma c6Cut_slideLeft (cs : ℕ → Bool) (q p' : ℕ)
    (hq1 : 1 ≤ q) (hq5 : q ≤ 5) (hp5 : 5 ≤ p') (hp8 : p' ≤ 8)
    (hqp : q < p') (hqp5 : p' + 1 - q ≤ 5)
    (hP4 : c6Fin (p' + 1) ≠ 4) (hQ0 : c6Fin q ≠ 0) (hPQ : c6Fin (p' + 1) ≠ c6Fin q)
    (hP'4 : c6Fin p' ≠ 4) (hP'Q : c6Fin p' ≠ c6Fin q) :
    GenInvTNEq c6Inc c6Prem
      (c6CutState cs q (p' + 1) hq1 hq5 (by omega) (by omega) (by omega) hqp5 hP4 hQ0 hPQ)
      (c6CutState cs q p' hq1 hq5 hp5 (by omega) hqp (by omega) hP'4 hQ0 hP'Q) := by
  have hPneP1 : c6Fin p' ≠ c6Fin (p' + 1) := c6Fin_ne_of_lt (by omega) (by omega)
  let fp := TNExpr.factor (inc := c6Inc) (c6Fin p') (cs p')
  let eOut' := c6Arc cs q (p' - q - 1) (by omega)
  let eL : TNExpr c6Inc (({c6Fin (p' + 1)} : Finset (Fin 6)) ∪ {4}) :=
    .cast (c6Cut_left_legs (by omega : p' + 1 ≤ 9)) (c6Arc cs (p' + 1) (10 - (p' + 1) - 1) (by omega))
  let eR : TNExpr c6Inc (({0} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    .cast (c6Cut_right_legs hq1) (c6Arc cs 0 (q - 1) (by omega))
  let sand : TNExpr c6Inc (({c6Fin (p' + 1)} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    .genInvContr (R := {0}) (C := {4}) (S₁ := {c6Fin (p' + 1)}) (S₂ := {c6Fin q})
      (by decide) (Finset.disjoint_singleton.mpr hP4)
      (Finset.disjoint_singleton.mpr hQ0.symm) (Finset.disjoint_singleton.mpr hPQ)
      eL c6Q eR
  -- Step 1: Split `eOut = c6Arc cs q (p' + 1 - q - 1)` on the right via `c6Arc_split_right`!
  have hIdxEq : p' + 1 - q - 1 = (p' - q - 1) + 1 := by omega
  have hpEq : q + (p' - q - 1) + 1 = p' := by omega
  have hOutSplit : GenInvTNEq c6Inc c6Prem
      (c6Arc cs q (p' + 1 - q - 1) (by omega))
      (.cast (by
        have h := c6Arc_right_legs q (p' - q - 1) (by omega)
        have hE : q + (p' - q - 1 + 1) + 1 = q + (p' + 1 - q - 1) + 1 := by omega
        rw [hpEq, hE] at h; rwa [hpEq])
        (.sumOut {c6Fin p'} (.mul eOut' fp))) := by
    have hAux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ ≤ 4) (h2 : k₂ ≤ 4),
        GenInvTNEq c6Inc c6Prem (c6Arc cs q k₁ h1)
          (.cast (by rw [hk]) (c6Arc cs q k₂ h2)) := by
      intro k₁ k₂ hk h1 h2; subst hk; exact (GenInvTNEq.cast_rfl _).symm
    have h1 := (hAux (p' + 1 - q - 1) ((p' - q - 1) + 1) hIdxEq (by omega) (by omega)).trans
      ((GenInvTNEq.cast_congr _ (c6Arc_split_right cs q (p' - q - 1) (by omega))).trans
        (GenInvTNEq.cast_cast _ _ _))
    have hSubst : ∀ (a₁ a₂ : ℕ) (ha : a₁ = a₂) {T : Finset (Fin 6)}
        (hc1 : ({c6Fin q, c6Fin (q + (p' - q - 1) + 1)} ∪ c6Inc (c6Fin a₁)) \ {c6Fin a₁} = T)
        (hc2 : ({c6Fin q, c6Fin (q + (p' - q - 1) + 1)} ∪ c6Inc (c6Fin a₂)) \ {c6Fin a₂} = T),
        GenInvTNEq c6Inc c6Prem
          (.cast hc1 (.sumOut {c6Fin a₁} (.mul eOut' (.factor (c6Fin a₁) (cs a₁)))))
          (.cast hc2 (.sumOut {c6Fin a₂} (.mul eOut' (.factor (c6Fin a₂) (cs a₂))))) := by
      intro a₁ a₂ ha _ _ _; subst ha; exact GenInvTNEq.refl _
    exact h1.trans (hSubst (q + (p' - q - 1) + 1) p' hpEq _ _)
  -- Step 2: Pull `sumOut {p'}` out past `sand`!
  have hDisjSandP' : Disjoint (({c6Fin (p' + 1)} : Finset (Fin 6)) ∪ {c6Fin q}) {c6Fin p'} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hPneP1, hP'Q⟩
  have hMulOut : GenInvTNEq c6Inc c6Prem
      (.mul (c6Arc cs q (p' + 1 - q - 1) (by omega)) sand)
      (.cast (by
        have h := c6Arc_right_legs q (p' - q - 1) (by omega)
        have hE : q + (p' - q - 1 + 1) + 1 = q + (p' + 1 - q - 1) + 1 := by omega
        rw [hpEq, hE] at h
        rw [← h, hpEq]
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hA | hB, hne⟩
          · exact Or.inl ⟨hA, hne⟩
          · exact Or.inr hB
        · rintro (⟨hA, hne⟩ | hB)
          · exact ⟨Or.inl hA, hne⟩
          · exact ⟨Or.inr hB, by rcases hB with rfl | rfl; exact hPneP1.symm; exact hP'Q.symm⟩)
        (.sumOut {c6Fin p'} (.mul (.mul eOut' fp) sand))) := by
    have p1 := (GenInvTNEq.mul_congr hOutSplit (GenInvTNEq.refl sand)).trans (GenInvTNEq.mul_cast_left _ _ _)
    have p2 := GenInvTNEq.cast_move_right _
      (GenInvTNEq.sumOut_mul_pull_right (inc := c6Inc) (Prem := c6Prem) {c6Fin p'} hDisjSandP' (.mul eOut' fp) sand).symm
    exact p1.trans ((GenInvTNEq.cast_congr _ p2).trans (GenInvTNEq.cast_cast _ _ _))
  -- Step 3: Pull `fp` and `sumOut {p' + 1}` into the LEFT flank of `sand`!
  have hUC : Disjoint (c6Inc (c6Fin p')) ({4} : Finset (Fin 6)) := by
    rw [c6Inc_c6Fin, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hP'4.symm, hP4.symm⟩
  have hUS2 : Disjoint (c6Inc (c6Fin p')) ({c6Fin q} : Finset (Fin 6)) := by
    rw [c6Inc_c6Fin, Finset.disjoint_singleton_right]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hP'Q.symm, hPQ.symm⟩
  have hS1New : (c6Inc (c6Fin p') ∪ ({c6Fin (p' + 1)} : Finset (Fin 6))) \ {c6Fin (p' + 1)} = {c6Fin p'} := by
    rw [c6Inc_c6Fin]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl) | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨Or.inl (Or.inl rfl), hPneP1⟩
  have hPullCast : ({c6Fin p'} : Finset (Fin 6)) ∪ {c6Fin q} =
      (c6Inc (c6Fin p') ∪ (({c6Fin (p' + 1)} : Finset (Fin 6)) ∪ {c6Fin q})) \ {c6Fin (p' + 1)} := by
    rw [c6Inc_c6Fin]
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inl rfl), hPneP1⟩
      · exact ⟨Or.inr (Or.inr rfl), hPQ.symm⟩
    · rintro ⟨(rfl | rfl) | (rfl | rfl), hne⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact Or.inr rfl
  have hPullSand : GenInvTNEq c6Inc c6Prem
      (.sumOut {c6Fin (p' + 1)} (.mul fp sand))
      (.cast hPullCast
        (.genInvContr (R := {0}) (C := {4}) (S₁ := {c6Fin p'}) (S₂ := {c6Fin q})
          (by decide) (Finset.disjoint_singleton.mpr hP'4)
          (Finset.disjoint_singleton.mpr hQ0.symm) (Finset.disjoint_singleton.mpr hP'Q)
          (.cast (c6Cut_left_legs (by omega : p' ≤ 9)) (c6Arc cs p' (10 - p' - 1) (by omega))) c6Q eR)) := by
    have g1 := GenInvTNEq.genInv_mul_left (inc := c6Inc) (Prem := c6Prem)
      (by decide : Disjoint ({0} : Finset (Fin 6)) {4})
      (Finset.disjoint_singleton.mpr hP4) (Finset.disjoint_singleton.mpr hQ0.symm)
      (Finset.disjoint_singleton.mpr hPQ) hUC hUS2 fp eL c6Q eR
    have g2 := (GenInvTNEq.sumOut_congr {c6Fin (p' + 1)} g1).trans (GenInvTNEq.sumOut_cast _ _ _)
    have g3 := GenInvTNEq.genInv_sumOut_left (inc := c6Inc) (Prem := c6Prem)
      (by decide : Disjoint ({0} : Finset (Fin 6)) {4})
      (Finset.disjoint_union_left.mpr ⟨hUC, Finset.disjoint_singleton.mpr hP4⟩)
      (Finset.disjoint_singleton.mpr hQ0.symm)
      (Finset.disjoint_union_left.mpr ⟨hUS2, Finset.disjoint_singleton.mpr hPQ⟩)
      {c6Fin (p' + 1)} (Finset.disjoint_singleton.mpr hP4) (Finset.disjoint_singleton.mpr hPQ)
      (.cast (Finset.union_assoc (c6Inc (c6Fin p')) {c6Fin (p' + 1)} {4}).symm (.mul fp eL)) c6Q eR
    have g4 := c6_genInvContr_cast_S1 hS1New
      (by decide : Disjoint ({0} : Finset (Fin 6)) {4})
      (by rw [hS1New]; exact Finset.disjoint_singleton.mpr hP'4)
      (Finset.disjoint_singleton.mpr hQ0.symm)
      (by rw [hS1New]; exact Finset.disjoint_singleton.mpr hP'Q)
      (Finset.disjoint_singleton.mpr hP'4) (Finset.disjoint_singleton.mpr hP'Q)
      (by rw [hS1New]; exact hPullCast) hPullCast
      (.cast (by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl ⟨h1, hW⟩
          · exact Or.inr h2
        · rintro (⟨h1, hW⟩ | h2)
          · exact ⟨Or.inl h1, hW⟩
          · exact ⟨Or.inr h2, Finset.disjoint_right.mp (Finset.disjoint_singleton.mpr hP4) h2⟩)
        (.sumOut {c6Fin (p' + 1)}
          (.cast (Finset.union_assoc (c6Inc (c6Fin p')) {c6Fin (p' + 1)} {4}).symm (.mul fp eL))))
      c6Q eR
    -- Match the left flank with `c6Arc cs p' (10 - p' - 1)` (definition of `c6Arc`!)!
    have hFlank : GenInvTNEq c6Inc c6Prem
        (.cast (by rw [hS1New] : ((c6Inc (c6Fin p') ∪ {c6Fin (p' + 1)}) \ {c6Fin (p' + 1)}) ∪ ({4} : Finset (Fin 6)) =
          ({c6Fin p'} : Finset (Fin 6)) ∪ {4})
          (.cast (by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hW⟩
              · exact Or.inl ⟨h1, hW⟩
              · exact Or.inr h2
            · rintro (⟨h1, hW⟩ | h2)
              · exact ⟨Or.inl h1, hW⟩
              · exact ⟨Or.inr h2, Finset.disjoint_right.mp (Finset.disjoint_singleton.mpr hP4) h2⟩)
            (.sumOut {c6Fin (p' + 1)}
              (.cast (Finset.union_assoc (c6Inc (c6Fin p')) {c6Fin (p' + 1)} {4}).symm (.mul fp eL)))))
        (.cast (c6Cut_left_legs (by omega : p' ≤ 9)) (c6Arc cs p' (10 - p' - 1) (by omega))) := by
      refine ((GenInvTNEq.cast_cast _ _ _).trans
        ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))).trans ?_
      have f2 : GenInvTNEq c6Inc c6Prem (.mul fp eL)
          (.cast (by rw [c6Cut_left_legs (by omega : p' + 1 ≤ 9)])
            (.mul fp (c6Arc cs (p' + 1) (10 - (p' + 1) - 1) (by omega)))) :=
        GenInvTNEq.mul_cast_right (c6Cut_left_legs (by omega : p' + 1 ≤ 9)) _ _
      refine ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ f2).trans
        (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)).trans ?_
      have hLenEq : (10 - (p' + 1) - 1) + 1 = 10 - p' - 1 := by omega
      have f4 : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ ≤ 4) (h2 : k₂ ≤ 4)
          (hc1 : {c6Fin p', c6Fin (p' + k₁ + 1)} = ({c6Fin p'} : Finset (Fin 6)) ∪ {4})
          (hc2 : {c6Fin p', c6Fin (p' + k₂ + 1)} = ({c6Fin p'} : Finset (Fin 6)) ∪ {4}),
          GenInvTNEq c6Inc c6Prem (.cast hc1 (c6Arc cs p' k₁ h1)) (.cast hc2 (c6Arc cs p' k₂ h2)) := by
        intro k₁ k₂ hk _ _ _ _; subst hk; exact GenInvTNEq.refl _
      have hFsa : (c6Inc (c6Fin p') ∪ {c6Fin (p' + 1), c6Fin (p' + 1 + (10 - (p' + 1) - 1) + 1)}) \ {c6Fin (p' + 1)} =
          ({c6Fin p'} : Finset (Fin 6)) ∪ {4} := by
        rw [c6Arc_step_legs p' (10 - (p' + 1) - 1) (by omega), hLenEq]; exact c6Cut_left_legs (by omega : p' ≤ 9)
      have hFsb : {c6Fin p', c6Fin (p' + ((10 - (p' + 1) - 1) + 1) + 1)} = ({c6Fin p'} : Finset (Fin 6)) ∪ {4} := by
        rw [hLenEq]; exact c6Cut_left_legs (by omega : p' ≤ 9)
      have fStep : GenInvTNEq c6Inc c6Prem
          (.cast hFsa
            (.sumOut {c6Fin (p' + 1)} (.mul fp (c6Arc cs (p' + 1) (10 - (p' + 1) - 1) (by omega)))))
          (.cast hFsb
            (c6Arc cs p' ((10 - (p' + 1) - 1) + 1) (by omega))) := by
        dsimp only [c6Arc]
        exact (GenInvTNEq.cast_cast (c6Arc_step_legs p' (10 - (p' + 1) - 1) (by omega)) hFsb _).symm
      exact fStep.trans (f4 ((10 - (p' + 1) - 1) + 1) (10 - p' - 1) hLenEq (by omega) (by omega) _ _)
    exact (g2.trans ((GenInvTNEq.cast_congr _ g3).trans (GenInvTNEq.cast_cast _ _ _))).trans
      (g4.trans (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        hFlank (GenInvTNEq.refl _) (GenInvTNEq.refl _))))
  -- Step 4: Assemble the outer `sumOut` chain!
  have hDisjOut'P1 : Disjoint ({c6Fin q, c6Fin (q + (p' - q - 1) + 1)} : Finset (Fin 6)) ({c6Fin (p' + 1)} : Finset (Fin 6)) := by
    rw [c6Cut_out_legs hqp, Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    exact ⟨hPneP1.symm, hPQ⟩
  have hW_eq : ({c6Fin p'} : Finset (Fin 6)) ∪ (({c6Fin (p' + 1)} : Finset (Fin 6)) ∪ {c6Fin q}) =
      {c6Fin (p' + 1)} ∪ (({c6Fin p'} : Finset (Fin 6)) ∪ {c6Fin q}) :=
    Finset.union_left_comm _ _ _
  unfold c6CutState
  have c1 := (GenInvTNEq.cast_congr (c6Cut_total_legs (by omega : q < p' + 1))
    ((GenInvTNEq.sumOut_congr _ hMulOut).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
    (GenInvTNEq.cast_cast _ _ _)
  have c2 := c1.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_sumOut {c6Fin p'} _ _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  have hSdiff2 : ((({c6Fin q, c6Fin (q + (p' - q - 1) + 1)} ∪ c6Inc (c6Fin p')) ∪
      (({c6Fin (p' + 1)} : Finset (Fin 6)) ∪ {c6Fin q})) \
      ({c6Fin (p' + 1)} ∪ (({c6Fin p'} : Finset (Fin 6)) ∪ {c6Fin q}))) = ∅ := by
    rw [c6Inc_c6Fin, c6Cut_out_legs hqp, Finset.sdiff_eq_empty_iff_subset]
    intro v hv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with ((h | h) | (h | h)) | (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have c3 := c2.trans (c6_sumOut_cast_set hW_eq _ hSdiff2 _)
  have c4 := c3.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_split {c6Fin (p' + 1)} _ _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  have c5 := (GenInvTNEq.sumOut_congr {c6Fin (p' + 1)}
    (GenInvTNEq.mul_assoc (Prem := c6Prem) eOut' fp sand)).trans
    (GenInvTNEq.sumOut_cast _ _ _)
  have c6 := GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) {c6Fin (p' + 1)} hDisjOut'P1 eOut' (.mul fp sand)
  have c7 := (GenInvTNEq.mul_congr (GenInvTNEq.refl eOut') hPullSand).trans (GenInvTNEq.mul_cast_right _ _ _)
  have cInner := c5.trans ((GenInvTNEq.cast_congr _ (c6.trans ((GenInvTNEq.cast_congr _ c7).trans
    (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  exact c4.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ cInner).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _))

/-! ### 2.4. Loop Closure, `fullExpr` Bridge, & Complete 7-Swap Derivation of `C₆` -/

/-- At cut `(4, 6)` with `cs` equal to `false` on `{0,1,2,3,5,6,7,8,9}` and `c4` at site `4`,
`genInv_self` collapses `c6CutState` to `sumOut {4, 5} (factor 4 c4 * c6Arc (fun _ => false) 5 4)`. -/
private lemma c6_cut46_to_loop (c4 : Bool) :
    GenInvTNEq c6Inc c6Prem
      (c6CutState (fun i => if i = 4 then c4 else false) 4 6
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (.cast (by decide)
        (.sumOut {4, 5} (.mul (.factor 4 c4) (c6Arc (fun _ => false) 5 4 (by decide))))) := by
  let cs : ℕ → Bool := fun i => if i = 4 then c4 else false
  -- First eliminate `genInvContr` via `genInv_self`!
  have hL : GenInvTNEq c6Inc c6Prem
      (.cast (c6Cut_left_legs (p := 6) (by decide)) (c6Arc cs 6 3 (by decide))) c6Q := by
    have hEq : c6Arc cs 6 3 (by decide) = c6Arc (fun _ => false) 6 3 (by decide) :=
      c6Arc_congr (by decide) (fun i hi1 _ => by dsimp only [cs]; rw [ite_eq_right (by omega)])
    rw [hEq]
    have hSh := c6Arc_shift6 false 0 3 (by decide)
    unfold c6Q
    exact (GenInvTNEq.cast_congr _ hSh).trans (GenInvTNEq.cast_cast _ _ _)
  have hR : GenInvTNEq c6Inc c6Prem
      (.cast (c6Cut_right_legs (q := 4) (by decide)) (c6Arc cs 0 3 (by decide))) c6Q := by
    have hEq : c6Arc cs 0 3 (by decide) = c6Arc (fun _ => false) 0 3 (by decide) :=
      c6Arc_congr (by decide) (fun i _ hi2 => by dsimp only [cs]; rw [ite_eq_right (by omega)])
    rw [hEq]; exact GenInvTNEq.refl _
  have hSelf : GenInvTNEq c6Inc c6Prem
      (c6CutState cs 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (.cast (by decide)
        (.sumOut ({0} ∪ {4}) (.mul (c6Arc cs 4 1 (by decide)) (c6Arc (fun _ => false) 0 3 (by decide))))) := by
    unfold c6CutState
    have hSand := (GenInvTNEq.genInv_congr (inc := c6Inc) (Prem := c6Prem)
      (R := {0}) (C := {4}) (S₁ := {0}) (S₂ := {4}) (by decide) (by decide) (by decide) (by decide)
      hL (GenInvTNEq.refl c6Q) hR).trans (GenInvTNEq.genInv_self (by decide) c6Q)
    unfold c6Q at hSand
    have hM := (GenInvTNEq.mul_congr (GenInvTNEq.refl (c6Arc cs 4 1 (by decide))) hSand).trans
      (GenInvTNEq.mul_cast_right _ _ _)
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hM).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
      (GenInvTNEq.cast_cast _ _ _)
  -- Now pull `factor 5 false` from `c6Arc cs 4 1` onto `c6Arc (fun _ => false) 0 3` to form `c6Arc (fun _ => false) 5 4`!
  have hArc41 : GenInvTNEq c6Inc c6Prem (c6Arc cs 4 1 (by decide))
      (.cast (by decide) (.sumOut {5} (.mul (.factor 4 c4) (.factor 5 false)))) := by
    dsimp only [c6Arc, cs]
    have h4 : (if (4 : ℕ) = 4 then c4 else false) = c4 := rfl
    have h5 : (if (5 : ℕ) = 4 then c4 else false) = false := rfl
    rw [h4, h5]
    have hm := GenInvTNEq.mul_cast_right (inc := c6Inc) (Prem := c6Prem) (c6Inc_c6Fin 5)
      (.factor (4 : Fin 6) c4) (.factor (5 : Fin 6) false)
    exact (GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hm).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
      (GenInvTNEq.cast_cast _ _ _)
  let e03 := c6Arc (fun _ => false) 0 3 (by decide)
  have h1 := (GenInvTNEq.mul_congr hArc41 (GenInvTNEq.refl e03)).trans (GenInvTNEq.mul_cast_left _ _ _)
  have h2 := GenInvTNEq.cast_move_right _
    (GenInvTNEq.sumOut_mul_pull_right (inc := c6Inc) (Prem := c6Prem) ({5} : Finset (Fin 6)) (by decide)
      (.mul (.factor (4 : Fin 6) c4) (.factor (5 : Fin 6) false)) e03).symm
  have h3 := (GenInvTNEq.cast_congr (by decide : (({c6Fin 4, c6Fin 6} ∪ {c6Fin 0, c6Fin 4}) \ ({0} ∪ {4})) = ∅)
    ((GenInvTNEq.sumOut_congr _ (h1.trans ((GenInvTNEq.cast_congr _ h2).trans
    (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)
  have h4 := h3.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_sumOut ({5} : Finset (Fin 6)) ({0} ∪ {4}) _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  have h5 := h4.trans (c6_sumOut_cast_set (by decide : ({5} : Finset (Fin 6)) ∪ ({0} ∪ {4}) = {0} ∪ {4, 5})
    _ (by decide) _)
  have h6 := h5.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_split ({0} : Finset (Fin 6)) {4, 5} _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  have h7 := (GenInvTNEq.sumOut_congr ({0} : Finset (Fin 6))
    (GenInvTNEq.mul_assoc (Prem := c6Prem) (.factor (4 : Fin 6) c4) (.factor (5 : Fin 6) false) e03)).trans
    (GenInvTNEq.sumOut_cast _ _ _)
  have h8 := GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) ({0} : Finset (Fin 6)) (by decide)
    (.factor (4 : Fin 6) c4) (.mul (.factor (5 : Fin 6) false) e03)
  have hArc54 : GenInvTNEq c6Inc c6Prem
      (.sumOut ({0} : Finset (Fin 6)) (.mul (.factor (5 : Fin 6) false) e03))
      (.cast (by decide) (c6Arc (fun _ => false) 5 4 (by decide))) := by
    have hSh := GenInvTNEq.cast_move_right _ (c6Arc_shift6 false 0 3 (by decide)).symm
    have hm := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor (5 : Fin 6) false)) hSh).trans
      (GenInvTNEq.mul_cast_right _ _ _)
    have hs := (GenInvTNEq.sumOut_congr ({0} : Finset (Fin 6)) hm).trans (GenInvTNEq.sumOut_cast _ _ _)
    dsimp only [c6Arc]
    exact hs.trans (GenInvTNEq.cast_cast (c6Arc_step_legs 5 3 (by decide)) _ _).symm
  have h9 := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor (4 : Fin 6) c4)) hArc54).trans
    (GenInvTNEq.mul_cast_right _ _ _)
  have hInner := h7.trans ((GenInvTNEq.cast_congr _ (h8.trans ((GenInvTNEq.cast_congr _ h9).trans
    (GenInvTNEq.cast_cast _ _ _)))).trans (GenInvTNEq.cast_cast _ _ _))
  exact hSelf.trans (h6.trans ((GenInvTNEq.cast_congr _ ((GenInvTNEq.sumOut_congr _ hInner).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)))

/-- Bridge between `fullExpr c6Inc m` and `sumOut {4, 5} (factor 4 m * c6Arc (fun _ => m) 5 4)`. -/
private lemma c6_fullExpr_eq_loop (m : Bool) :
    GenInvTNEq c6Inc c6Prem (fullExpr c6Inc m)
      (.cast (by decide)
        (.sumOut {4, 5} (.mul (.factor 4 m) (c6Arc (fun _ => m) 5 4 (by decide))))) := by
  have h54 := c6Arc_eq_listProd m 5 4 (by decide)
  have hm := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor (4 : Fin 6) m)) h54).trans
    (GenInvTNEq.mul_cast_right _ _ _)
  have hPull := GenInvTNEq.cast_move_right _
    (GenInvTNEq.sumOut_mul_pull_left (inc := c6Inc) (Prem := c6Prem) (c6ArcInt 5 4) (by decide)
      (.factor (4 : Fin 6) m) (listProdExpr c6Inc m (c6ArcList 5 4))).symm
  have hS1 := (GenInvTNEq.cast_congr (by decide : (c6Inc 4 ∪ {c6Fin 5, c6Fin 10}) \ {4, 5} = ∅)
    ((GenInvTNEq.sumOut_congr ({4, 5} : Finset (Fin 6))
    (hm.trans ((GenInvTNEq.cast_congr _ hPull).trans (GenInvTNEq.cast_cast _ _ _)))).trans
    (GenInvTNEq.sumOut_cast _ _ _))).trans (GenInvTNEq.cast_cast _ _ _)
  have hS2 := hS1.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_sumOut (c6ArcInt 5 4) {4, 5} _)).trans
    (GenInvTNEq.cast_cast _ _ _))
  -- Compare with `fullExpr c6Inc m` via `finsetProdExpr_eq_listProd` on `[4, 5, 0, 1, 2, 3]`!
  have hFP := GenInvTNEq.finsetProdExpr_eq_listProd (inc := c6Inc) (Prem := c6Prem)
    Finset.univ m (4 :: c6ArcList 5 4) (by decide) (by decide)
  unfold fullExpr subExpr
  have hF1 := (GenInvTNEq.cast_congr (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _))
    ((GenInvTNEq.sumOut_congr _ hFP).trans (GenInvTNEq.sumOut_cast _ _ _))).trans
    (GenInvTNEq.cast_cast _ _ _)
  have hF2 : GenInvTNEq c6Inc c6Prem
      (.cast (by decide : ((4 :: c6ArcList 5 4).toFinset.biUnion c6Inc) \
          (((Finset.univ : Finset (Fin 6)).biUnion c6Inc) \ ∅) = ∅)
        (.sumOut (((Finset.univ : Finset (Fin 6)).biUnion c6Inc) \ ∅)
          (listProdExpr c6Inc m (4 :: c6ArcList 5 4))))
      (.cast (by decide : (c6Inc 4 ∪ (c6ArcList 5 4).toFinset.biUnion c6Inc) \
          (c6ArcInt 5 4 ∪ {4, 5}) = ∅)
        (.sumOut (c6ArcInt 5 4 ∪ {4, 5})
          (.mul (.factor 4 m) (listProdExpr c6Inc m (c6ArcList 5 4))))) := by
    dsimp only [listProdExpr]
    exact ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ _ _)).trans
      (GenInvTNEq.cast_cast _ _ _)).trans (c6_sumOut_cast_set (by decide) _ (by decide) _)
  exact (hF1.trans hF2).trans hS2.symm

/-- **HEADLINE THEOREM 2A — Pure Syntactic `GenInvTNEq` Derivation of `C₆` (`c6_genInvTNEq`):**
Derives `fullExpr c6Inc false ≈ fullExpr c6Inc true` inside the pure 3-axiom equational calculus
`GenInvTNEq` using ONE rectangular generalized inverse (`Q = M₀ M₁ M₂ M₃`) and 7 premise swaps
(ZERO `ofSignedAlg`, ZERO `HyperTNEntails`, ZERO `Analysis`!). -/
theorem c6_genInvTNEq :
    GenInvTNEq c6Inc c6Prem (fullExpr c6Inc false) (fullExpr c6Inc true) := by
  -- 10-site coloring masks along the 6-swap cut walk (bit `i` = color of site `i`):
  let m0 : ℕ → Bool := fun _ => false                                               -- 0000000000 (0)
  let m1 : ℕ → Bool := fun i => decide (i < 5)                                      -- 1111100000 (31)
  let m2 : ℕ → Bool := fun i => decide (i = 3 ∨ i = 4)                              -- 0001100000 (24)
  let m3 : ℕ → Bool := fun i => decide (3 ≤ i)                                      -- 0001111111 (1016)
  let m4 : ℕ → Bool := fun i => decide (7 ≤ i)                                      -- 0000000111 (896)
  let m5 : ℕ → Bool := fun i => decide (4 ≤ i)                                      -- 0000111111 (1008)
  let m6 : ℕ → Bool := fun i => decide (i = 4)                                      -- 0000100000 (16)
  -- Start: `fullExpr false` → `cut(4, 6, m0)`.
  have hStart : GenInvTNEq c6Inc c6Prem (fullExpr c6Inc false)
      (c6CutState m0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    have hEq0 : (fun i : ℕ => if i = 4 then false else false) = m0 := funext (fun i => by simp [m0])
    have hL := c6_cut46_to_loop false
    rw [hEq0] at hL
    exact (c6_fullExpr_eq_loop false).trans hL.symm
  -- Slide `(4, 6) → (5, 6)` on `m0`.
  have s01 := c6Cut_slideRight m0 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Swap 1 at `(5, 6)`: flip right flank `[0, 5]` (`01234`) `m0 → m1`!
  have w1 : GenInvTNEq c6Inc c6Prem
      (c6CutState m0 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (c6CutState m1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    apply c6CutState_congr_right (hOut := fun i hi1 _ => by
      dsimp only [m0, m1]; have : ¬ i < 5 := by omega
      simp [this]) (hL := fun i hi1 _ => by
      dsimp only [m0, m1]; have : ¬ i < 5 := by omega
      simp [this])
    rw [c6Arc_congr (cs₁ := m0) (cs₂ := fun _ => false) (by decide) (fun _ _ _ => rfl),
        c6Arc_congr (cs₁ := m1) (cs₂ := fun _ => true) (by decide) (fun i _ hi2 => by dsimp only [m1]; simp [show i < 5 by omega])]
    exact c6Arc_swap 0 4 (by decide) (by decide) (by decide) (by decide) (by decide) false
  -- Swap 2 at `(5, 6)`: split right flank `[0, 5] = [0, 3] * [3, 5]`, flip `[0, 3]` (`012`) `m1 → m2`!
  have w2 : GenInvTNEq c6Inc c6Prem
      (c6CutState m1 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (c6CutState m2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    apply c6CutState_congr_right (hOut := fun i hi1 _ => by
      dsimp only [m1, m2]
      have h1 : ¬ i < 5 := by omega
      have h2 : ¬ (i = 3 ∨ i = 4) := by omega
      simp [h1, h2]) (hL := fun i hi1 _ => by
      dsimp only [m1, m2]
      have h1 : ¬ i < 5 := by omega
      have h2 : ¬ (i = 3 ∨ i = 4) := by omega
      simp [h1, h2])
    have hSw : GenInvTNEq c6Inc c6Prem (c6Arc m1 0 2 (by decide)) (c6Arc m2 0 2 (by decide)) := by
      rw [c6Arc_congr (cs₁ := m1) (cs₂ := fun _ => true) (by decide) (fun i _ hi2 => by dsimp only [m1]; simp [show i < 5 by omega]),
          c6Arc_congr (cs₁ := m2) (cs₂ := fun _ => false) (by decide) (fun i _ hi2 => by dsimp only [m2]; simp [show ¬ (i = 3 ∨ i = 4) by omega])]
      exact c6Arc_swap 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) true
    have hTail : c6Arc m1 3 1 (by decide) = c6Arc m2 3 1 (by decide) :=
      c6Arc_congr (by decide) (fun i hi1 hi2 => by dsimp only [m1, m2]; interval_cases i <;> rfl)
    exact (c6Arc_0_4_split_3 m1).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
        (GenInvTNEq.mul_congr hSw (by rw [hTail]; exact GenInvTNEq.refl _)))).trans
        (c6Arc_0_4_split_3 m2).symm)
  -- Slide `(5, 6) → (4, 6) → (4, 5)` on `m2`.
  have s2a := (c6Cut_slideRight m2 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have s2b := c6Cut_slideLeft m2 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Swap 3 at `(4, 5)`: flip left flank `[5, 10]` (`50123`) `m2 → m3`!
  have w3 : GenInvTNEq c6Inc c6Prem
      (c6CutState m2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (c6CutState m3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    apply c6CutState_congr_left (hOut := fun i hi1 hi2 => by
      dsimp only [m2, m3]; interval_cases i; rfl) (hR := fun i hi2 => by
      dsimp only [m2, m3]; interval_cases i <;> rfl)
    rw [c6Arc_congr (cs₁ := m2) (cs₂ := fun _ => false) (by decide) (fun i hi1 _ => by dsimp only [m2]; simp [show ¬ (i = 3 ∨ i = 4) by omega]),
        c6Arc_congr (cs₁ := m3) (cs₂ := fun _ => true) (by decide) (fun i hi1 _ => by dsimp only [m3]; simp [show 3 ≤ i by omega])]
    exact c6Arc_swap 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) false
  -- Slide `(4, 5) → (3, 5) → (3, 6) → (3, 7)` on `m3`.
  have s3a := (c6Cut_slideRight m3 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have s3b := (c6Cut_slideLeft m3 3 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have s3c := (c6Cut_slideLeft m3 3 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  -- Swap 4 at `(3, 7)`: flip outside arc `[3, 7]` (`3450`) `m3 → m4`!
  have w4 : GenInvTNEq c6Inc c6Prem
      (c6CutState m3 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (c6CutState m4 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    apply c6CutState_congr_out (hL := fun i hi1 _ => by
      dsimp only [m3, m4]; simp [show 3 ≤ i by omega, show 7 ≤ i by omega]) (hR := fun i hi2 => by
      dsimp only [m3, m4]; simp [show ¬ 3 ≤ i by omega, show ¬ 7 ≤ i by omega])
    rw [c6Arc_congr (cs₁ := m3) (cs₂ := fun _ => true) (by decide) (fun i hi1 _ => by dsimp only [m3]; simp [show 3 ≤ i by omega]),
        c6Arc_congr (cs₁ := m4) (cs₂ := fun _ => false) (by decide) (fun i _ hi2 => by dsimp only [m4]; simp [show ¬ 7 ≤ i by omega])]
    exact c6Arc_swap 3 3 (by decide) (by decide) (by decide) (by decide) (by decide) true
  -- Slide `(3, 7) → (4, 7)` on `m4`.
  have s4a := c6Cut_slideRight m4 3 7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Swap 5 at `(4, 7)`: flip outside arc `[4, 7]` (`450`) `m4 → m5`!
  have w5 : GenInvTNEq c6Inc c6Prem
      (c6CutState m4 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (c6CutState m5 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    apply c6CutState_congr_out (hL := fun i hi1 _ => by
      dsimp only [m4, m5]; simp [show 7 ≤ i by omega, show 4 ≤ i by omega]) (hR := fun i hi2 => by
      dsimp only [m4, m5]; simp [show ¬ 7 ≤ i by omega, show ¬ 4 ≤ i by omega])
    rw [c6Arc_congr (cs₁ := m4) (cs₂ := fun _ => false) (by decide) (fun i _ hi2 => by dsimp only [m4]; simp [show ¬ 7 ≤ i by omega]),
        c6Arc_congr (cs₁ := m5) (cs₂ := fun _ => true) (by decide) (fun i hi1 _ => by dsimp only [m5]; simp [show 4 ≤ i by omega])]
    exact c6Arc_swap 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) false
  -- Slide `(4, 7) → (4, 6) → (4, 5)` on `m5`.
  have s5a := c6Cut_slideLeft m5 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have s5b := c6Cut_slideLeft m5 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Swap 6 at `(4, 5)`: flip left flank `[5, 10]` (`50123`) `m5 → m6`!
  have w6 : GenInvTNEq c6Inc c6Prem
      (c6CutState m5 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (c6CutState m6 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) := by
    apply c6CutState_congr_left (hOut := fun i hi1 hi2 => by
      dsimp only [m5, m6]; interval_cases i; rfl) (hR := fun i hi2 => by
      dsimp only [m5, m6]; interval_cases i <;> rfl)
    rw [c6Arc_congr (cs₁ := m5) (cs₂ := fun _ => true) (by decide) (fun i hi1 _ => by dsimp only [m5]; simp [show 4 ≤ i by omega]),
        c6Arc_congr (cs₁ := m6) (cs₂ := fun _ => false) (by decide) (fun i hi1 _ => by dsimp only [m6]; simp [show i ≠ 4 by omega])]
    exact c6Arc_swap 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) true
  -- Slide `(4, 5) → (4, 6)` on `m6`, collapse `genInv_self`, and apply final Swap 7 on `[5, 10]` (`50123`)!
  have s6a := (c6Cut_slideLeft m6 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).symm
  have hEnd : GenInvTNEq c6Inc c6Prem
      (c6CutState m6 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
      (fullExpr c6Inc true) := by
    have hEq6 : (fun i : ℕ => if i = 4 then true else false) = m6 := funext (fun i => by
      dsimp only [m6]; by_cases h : i = 4 <;> simp [h])
    have hL := c6_cut46_to_loop true
    rw [hEq6] at hL
    have w7 : GenInvTNEq c6Inc c6Prem
        (c6Arc (fun _ => false) 5 4 (by decide)) (c6Arc (fun _ => true) 5 4 (by decide)) :=
      c6Arc_swap 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) false
    exact hL.trans ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
      (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor (4 : Fin 6) true)) w7))).trans
      (c6_fullExpr_eq_loop true).symm)
  exact hStart.trans (s01.trans (w1.trans (w2.trans (s2a.trans (s2b.trans (w3.trans
    (s3a.trans (s3b.trans (s3c.trans (w4.trans (s4a.trans (w5.trans (s5a.trans (s5b.trans
      (w6.trans (s6a.trans hEnd))))))))))))))))

/-- **HEADLINE THEOREM 2B — No Affine-Relation Twin for `C₆` (`c6_no_affRel_twin`):**
Over ANY family of additive abelian groups `G : Fin 6 → Type`, any two Mal'cev-closed
relation families agreeing on `c6Prem` have identical full scalar contractions! -/
theorem c6_no_affRel_twin {G : Fin 6 → Type} [∀ l, AddCommGroup (G l)]
    (R₁ R₂ : ∀ e : Fin 6, AffRelTensor G (c6Inc e))
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ p ∈ c6Prem, evalSubAffRel c6Inc R₁ p.1 p.2 = evalSubAffRel c6Inc R₂ p.1 p.2) :
    evalSubAffRel c6Inc R₁ Finset.univ ∅ = evalSubAffRel c6Inc R₂ Finset.univ ∅ := by
  have hEq := GenInvTNEq.sound_affRel hM₁ hM₂ hPrem c6_genInvTNEq
  unfold fullExpr at hEq
  rw [evalAffRel_subExpr c6Inc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) false,
      evalAffRel_subExpr c6Inc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) true] at hEq
  simpa using hEq

/-- **Field-Generic `C₆` Entailment (`c6_hyperTNEntailsK_allFields`):**
`HyperTNEntailsK K c6Inc c6Prem` holds over EVERY field `K` (arbitrary characteristic)! -/
theorem c6_hyperTNEntailsK_allFields (K : Type) [Field K] :
    HyperTNEntailsK K c6Inc c6Prem :=
  genInvTNEq_to_hyperTNEntailsK c6_genInvTNEq K

end C6GenInv

/-! ### 2.5. Fully-Reported Block-Cover Graph Lifts (`tc_of_fullyReportedCover`, `ofEq_of_fullyReportedCover`) -/

section FullyReportedCoverLift

open scoped Classical

variable {V U E : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- When all variables in `A.biUnion F` are reported (`W = ∅`), the latent-projected
c-component union seeded by `F e` (`e ∈ A`) is exactly `F e`! -/
private lemma fullyReportedCover_latProjCComp_eq {G : SemiMarkovianGraph V U}
    {F : E → Finset V} (hpart : BlockPartition G F) {A : Finset E} {e : E} (he : e ∈ A) :
    PGIDHorizon.latProjCCompOfSet G ∅ (A.biUnion F) (F e) = F e := by
  apply Finset.Subset.antisymm
  · intro y hy
    rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy with ⟨x, hx, hxy⟩
    clear hy
    have hxF : x ∈ F e := (Finset.mem_inter.mp hx).1
    induction hxy with
    | refl => exact hxF
    | @tail a b _ hab haF =>
      rcases Finset.mem_biUnion.mp hab.2.1 with ⟨e', _, hbFe'⟩
      rcases hab.2.2 with ⟨_, ⟨w, hw, _⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
      · exact absurd hw (Finset.notMem_empty w)
      · rw [PGIDHorizon.reachVia_empty_iff] at h1 h2
        by_cases hee' : e = e'
        · rwa [hee']
        · exfalso; exact hpart.noLat e e' hee' u ⟨⟨a, haF, Or.inl h1⟩, ⟨b, hbFe', Or.inr h2⟩⟩
      · rw [PGIDHorizon.reachVia_empty_iff] at h1 h2
        by_cases hee' : e = e'
        · rwa [hee']
        · exfalso; exact hpart.noLat e e' hee' u ⟨⟨a, haF, Or.inr h1⟩, ⟨b, hbFe', Or.inl h2⟩⟩
  · exact PGIDHorizon.subset_latProjCCompOfSet G (Finset.subset_biUnion_of_mem F he)

/-- All-singleton hybrid flip walk on any finite index type `E`. -/
private lemma allSingletonScopes_flipAll :
    Relation.ReflTransGen
      (FlipStep (· ∈ (Finset.univ.image (fun e : E => ({e} : Finset E)))))
      (fun _ => false) (fun _ => true) := by
  let 𝒥 : Finset (Finset E) := Finset.univ.image (fun e : E => ({e} : Finset E))
  have hReach : ∀ S : Finset E,
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun e => decide (e ∈ S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp; exact Relation.ReflTransGen.refl
    | @insert a s ha ih =>
      refine Relation.ReflTransGen.tail ih
        ⟨{a}, false, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ?_, ?_⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; simp [ha]
      · funext e
        by_cases hea : e = a
        · subst hea; simp [flipOn, ha]
        · simp [flipOn, hea]
  have hAll := hReach Finset.univ
  have hEq : (fun e : E => decide (e ∈ (Finset.univ : Finset E))) = (fun _ => true) := by
    funext e; simp
  rwa [hEq] at hAll

/-- **HEADLINE THEOREM 2C (`ofEq_of_fullyReportedCover`):**
On ANY finite semi-Markovian ADMG `G`, if the blocks `F : E → Finset V` form a
`BlockPartition G F` with union `P`, and every block `e : E` is contained in some fully
reported derivable union `(A.biUnion F, A.biUnion F)` in `EqGeneralTNGenInvDerivable`,
then `(X, P)` is directly derivable via `r2`, `r1`, and `hg` (ZERO semantic tensor steps!). -/
theorem ofEq_of_fullyReportedCover {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (F : E → Finset V) (hpart : BlockPartition G F)
    (hP : Finset.univ.biUnion F = P)
    (hcov : ∀ e : E, ∃ A : Finset E, e ∈ A ∧
      EqGeneralTNGenInvDerivable G 𝒟 (A.biUnion F) (A.biUnion F)) :
    EqGeneralTNGenInvDerivable G 𝒟 X P := by
  rw [← hP]
  refine EqGeneralTNGenInvDerivable.hg X (Finset.univ.image (fun e : E => ({e} : Finset E)))
    hpart ?_ allSingletonScopes_flipAll
  intro J hJ
  rcases Finset.mem_image.mp hJ with ⟨e, _, rfl⟩
  rw [Finset.singleton_biUnion]
  rcases hcov e with ⟨A, heA, hDerA⟩
  have hAnc : G.ancIn (A.biUnion F) (A.biUnion F) = A.biUnion F :=
    Finset.Subset.antisymm (G.ancIn_subset _ _) (G.subset_ancIn Finset.Subset.rfl)
  have hR2 := EqGeneralTNGenInvDerivable.r2 (F e) Finset.Subset.rfl hAnc hDerA
  rw [Finset.sdiff_self, fullyReportedCover_latProjCComp_eq hpart heA,
      PGIDHorizon.latProjBlock_empty_W] at hR2
  exact EqGeneralTNGenInvDerivable.r1 Finset.Subset.rfl Finset.inter_subset_left hR2

/-- Pure-`TC` version of `ofEq_of_fullyReportedCover` (`tc_of_fullyReportedCover`):
the exact same `r2 → r1 → hg` compilation works directly in `TCDerivable`! -/
theorem tc_of_fullyReportedCover {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (F : E → Finset V) (hpart : BlockPartition G F)
    (hP : Finset.univ.biUnion F = P)
    (hcov : ∀ e : E, ∃ A : Finset E, e ∈ A ∧
      TCDerivable G 𝒟 (A.biUnion F) (A.biUnion F)) :
    TCDerivable G 𝒟 X P := by
  rw [← hP]
  refine TCDerivable.hg X (Finset.univ.image (fun e : E => ({e} : Finset E)))
    hpart ?_ allSingletonScopes_flipAll
  intro J hJ
  rcases Finset.mem_image.mp hJ with ⟨e, _, rfl⟩
  rw [Finset.singleton_biUnion]
  rcases hcov e with ⟨A, heA, hDerA⟩
  have hAnc : G.ancIn (A.biUnion F) (A.biUnion F) = A.biUnion F :=
    Finset.Subset.antisymm (G.ancIn_subset _ _) (G.subset_ancIn Finset.Subset.rfl)
  have hR2 := TCDerivable.r2 (F e) Finset.Subset.rfl hAnc hDerA
  rw [Finset.sdiff_self, fullyReportedCover_latProjCComp_eq hpart heA,
      PGIDHorizon.latProjBlock_empty_W] at hR2
  exact TCDerivable.r1 Finset.Subset.rfl Finset.inter_subset_left hR2

/-- Every entailing tensor-network premise family covers every factor block `e : E`
(singleton-domain witness `T₁ ≡ 1` vs `T₂ e = 2` and `1` elsewhere). -/
theorem openPorts_factor_covered {L : Type} [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (hEnt : HyperTNEntails inc Prem) (e₀ : E) :
    ∃ p ∈ Prem, e₀ ∈ p.1 := by
  by_contra hNo
  push Not at hNo
  let Dom : L → Type := fun _ => PUnit
  let T₁ : ∀ e : E, HNTensor Dom (inc e) := fun _ _ => 1
  let T₂ : ∀ e : E, HNTensor Dom (inc e) := fun e _ => if e = e₀ then 2 else 1
  have hPrem : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2 := by
    intro p hp; funext x; unfold evalSubTN
    apply Finset.sum_congr rfl; intro _ _
    apply Finset.prod_congr rfl; intro e _
    have hne : e.1 ≠ e₀ := fun h => hNo p hp (h ▸ e.2)
    dsimp only [T₁, T₂]; rw [ite_eq_right hne]
  have hEq := congrFun (hEnt Dom T₁ T₂ hPrem) emptyLegAssign
  unfold evalFullTN evalSubTN at hEq
  have hUniq : (Finset.univ : Finset (LegAssign Dom (((Finset.univ : Finset E).biUnion inc) \ ∅))) =
      {fun _ => PUnit.unit} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext _; rfl
  rw [hUniq, Finset.sum_singleton, Finset.sum_singleton] at hEq
  have hL : (∏ _e : (Finset.univ : Finset E), (1 : ℝ)) = 1 := Finset.prod_eq_one (fun _ _ => rfl)
  have hR : (∏ e : (Finset.univ : Finset E), (if e.1 = e₀ then (2 : ℝ) else 1)) = 2 := by
    rw [Finset.prod_eq_single (⟨e₀, Finset.mem_univ e₀⟩ : (Finset.univ : Finset E))]
    · simp
    · intro e _ hne
      have hne' : e.1 ≠ e₀ := fun h => hne (Subtype.ext h)
      rw [ite_eq_right hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  dsimp only [T₁, T₂] at hEq
  rw [hL, hR] at hEq
  norm_num at hEq

end FullyReportedCoverLift

end Causality.TCDAGObsAndOneForkGapB
