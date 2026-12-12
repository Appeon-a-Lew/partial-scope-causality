import Causality.TCPartialDepolAndDoubleTriangle
import Causality.TCUniversalWalshLift
import Causality.TCGeneralTNGenInv

/-!
# Goal 2A Closures (Observational & Valid-Carrier Gap A, Single-Input & Connected-Target Gap B) & Fixed-Domain Singleton-Alphabet Separation (`TCGoal2AClosureAndSingletonSep`)

Machine-checked formalization of four structural Goal 2A results across arbitrary finite
semi-Markovian ADMGs:

## Part 1 — Fixed-Domain Singleton-Alphabet Separation (`CrossScopeDistrictModel` vs. Positive `SEM`)
* On the bow-free 4-node ADMG `singletonSepGraph` (`Z ↔ H ↔ A`, `Z → A`, `Z, H, A → B`) with
  `|D_Z| = 1` (`PUnit`) and `|D_H| = |D_A| = |D_B| = 2` (`Bool`), given premises
  `𝒟 = {P(H, A | do(Z)), P(B)}` and target `P(H, A)`:
  * `singletonSep_SEM_PGIdentifiableOn`: **Every** positive SEM identifies `P(H, A)` (because
    `|D_Z| = 1` forces `p_V(Z) ≡ 1`, hence `P(H, A) = P(H, A | do(Z))`).
  * `singletonSep_crossScope_separates`: Two explicit strictly positive, parent-local
    `CrossScopeDistrictModel`s agree on both premises while giving target probabilities
    `1/8 ≠ 3/8` on `(H = false, A = false)`.

## Part 2 — Multi-Input Completeness for the Connected-Target Class (All-Domain & Fixed-Domain `|D_v| ≥ 2`)
* Let `S := G.ancIn (univ \ Y_T) X_T`. If `S` is bidirected-connected (`G.IsSingleCComp S`) and
  every exterior parent `w ∈ paOut G S` is bidirected-adjacent to `S`, then for ANY premise
  family `𝒟`:
  * `connectedTarget_GeneralTNGenInv_of_covered`: If some `(X, Y) ∈ 𝒟` reports all of `X_T`,
    leaves all of `S` random, and fixes every `w ∈ paOut G S`, then `GeneralTNGenInvIdentifies`
    (and `CrossScopeIdentifiable`) holds using ONLY `input`, `r1`, `canon_down`, `canon_up`.
  * `connectedTarget_not_PGIdentifiableOn_of_not_covered`: Otherwise, on ANY fixed finite domain
    `D` with `∀ v, 2 ≤ |D.Dom v|`, an explicit strictly positive SEM twin `(M₁, M₂)` matches ALL
    premises in `𝒟` while separating `(X_T, Y_T)`.
  * `connectedTarget_allDomain_equiv` & `connectedTarget_PGIdentifiableOn_iff`: Full equivalence
    across `GeneralTNGenInvIdentifies`, `CrossScopeIdentifiable`, `PGIdentifiable`,
    `PGIdentifiableOn`, and `ConnectedTargetCovered`.

## Part 3 — Complete Characterization for One Arbitrary Partial Input & Arbitrary Target (Gap A + Gap B)
* On **EVERY** finite semi-Markovian ADMG `G`, for **ANY** single disjoint partial input
  `{(X₁, Y₁)}` and **ANY** disjoint target `(X_T, Y_T)`:
  * `singleInput_all_equiv`:
    `GeneralTNGenInvIdentifies G {(X₁, Y₁)} X_T Y_T ↔ CrossScopeIdentifiable G {(X₁, Y₁)} X_T Y_T ↔ PGIdentifiable G {(X₁, Y₁)} X_T Y_T ↔ SingleInputTargetGood G X₁ Y₁ X_T Y_T`.

## Part 4 — All-Domain Gap A Closure for All Observational Targets & Valid-Carrier Interventional Targets
* Replacing every bidirected edge `u : U` by an independent latent root in the expanded Markovian
  DAG `expandedDAG G` on `V ⊕ U`:
  * `crossScope_to_rowNorm_signedDAG`: Any parent-local `CrossScopeDistrictModel G D` (with
    `∀ v, 2 ≤ |D.Dom v|`) is realized simultaneously on **all** scopes `P ⊆ V` by a row-normalized
    `SignedDAGModel (expandedDAG G) I` (via Möbius connected-block decomposition + Walsh parity).
  * `carrierValid_premise_eq`: For any valid carrier `A` of any premise `(X, Y)`, no hidden
    random parent crosses between `A` and its complement, so topological prefix-ratio induction
    proves the exact premise obligation of `signed_dag_twin_to_positive_general` **without
    `CarrierClean`**.
  * `validCarrier_PGIdentifiable_iff_crossScope`: Gap A closes over all finite domains whenever
    the target has a valid full carrier on `expandedDAG G`.
  * `obsTarget_PGIdentifiable_iff_crossScope`: Pruning to `S := G.ancIn univ X_T` and restoring
    `V \ S` as independent uniform variables closes **Gap A over all finite domains for EVERY
    observational target `P(X_T)` with arbitrarily many partial interventional premises on EVERY
    finite ADMG**!
-/

open scoped BigOperators Classical

namespace Causality
namespace TCGoal2AClosureAndSingletonSep

open CausalModel GeneralizedQ PartialScope TCCompleteness
  TCGeneralTNGenInv TCUniversalWalshLift TCCycleDichotomyAndNestedMarkov
  TCGluingAndDepolarizingLift TCPartialDepolAndDoubleTriangle SingleInputLatProj
open TransferCalculus hiding paSet

set_option linter.unusedSectionVars false

/-! ### Section 1: Cross-Scope Identifiability, SEM Embedding, and `sumOverSet` Utilities -/

section Foundations

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Fixed-domain cross-scope district-model identifiability over strictly positive parent-local
`CrossScopeDistrictModel`s. -/
def CrossScopeIdentifiableOn (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (M₁ M₂ : CrossScopeDistrictModel G D), IsParentLocal M₁ → IsParentLocal M₂ →
    (∀ p ∈ 𝒟, ∀ obs, csQuery M₁ p.1 p.2 obs = csQuery M₂ p.1 p.2 obs) →
    ∀ obs, csQuery M₁ X Y obs = csQuery M₂ X Y obs

/-- All-finite-domain cross-scope district-model identifiability. -/
def CrossScopeIdentifiable (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V), CrossScopeIdentifiableOn G D 𝒟 X Y

lemma sumOverSet_eq_sumOver {D : ObsDomain V} (Z : Finset V)
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet Z f obs = CausalModel.sumOver Z f obs := rfl

lemma sumOverSet_congr {D : ObsDomain V} {Z : Finset V} {f g : ObsAssign D → ℝ}
    {obs : ObsAssign D}
    (h : ∀ obs', AgreeOn (Finset.univ \ Z) obs' obs → f obs' = g obs') :
    sumOverSet Z f obs = sumOverSet Z g obs := by
  unfold sumOverSet
  apply Finset.sum_congr rfl
  intro obs' hmem
  exact h obs' (Finset.mem_filter.mp hmem).2

lemma sumOverSet_empty {D : ObsDomain V} (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet ∅ f obs = f obs :=
  CausalModel.sumOver_empty f obs

lemma sumOverSet_insert {D : ObsDomain V} {Z : Finset V} {w : V} (hw : w ∉ Z)
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet (insert w Z) f obs =
      ∑ x : D.Dom w, sumOverSet Z f (Function.update obs w x) :=
  TransferCalculus.sumOver_insert' hw f obs

lemma sumOverSet_union_disjoint {D : ObsDomain V} {Z₁ Z₂ : Finset V} (hDisj : Disjoint Z₁ Z₂)
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet (Z₁ ∪ Z₂) f obs = sumOverSet Z₁ (sumOverSet Z₂ f) obs := by
  induction Z₁ using Finset.induction_on generalizing obs with
  | empty => simp [sumOverSet_empty]
  | @insert w Z₁ hw ih =>
    have hw2 : w ∉ Z₂ := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self w Z₁)
    have hDisj' : Disjoint Z₁ Z₂ :=
      Disjoint.mono_left (Finset.subset_insert w Z₁) hDisj
    rw [Finset.insert_union, sumOverSet_insert (by simp [hw, hw2]), sumOverSet_insert hw]
    apply Finset.sum_congr rfl; intro x _
    exact ih hDisj' (Function.update obs w x)

lemma sumOverSet_pos {D : ObsDomain V} {Z : Finset V} {f : ObsAssign D → ℝ}
    (hf : ∀ o, 0 < f o) (obs : ObsAssign D) :
    0 < sumOverSet Z f obs := by
  unfold sumOverSet
  apply Finset.sum_pos (fun o _ => hf o)
  refine ⟨obs, Finset.mem_filter.mpr ⟨Finset.mem_univ obs, fun _ _ => rfl⟩⟩

lemma sumOverSet_mul_const_left {D : ObsDomain V} {Z : Finset V} {f g : ObsAssign D → ℝ}
    {obs : ObsAssign D}
    (hf : ∀ o', AgreeOn (Finset.univ \ Z) o' obs → f o' = f obs) :
    sumOverSet Z (fun o => f o * g o) obs = f obs * sumOverSet Z g obs := by
  unfold sumOverSet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro o' ho'
  dsimp only; rw [hf o' (Finset.mem_filter.mp ho').2]

lemma sumOverSet_mul_const_right {D : ObsDomain V} {Z : Finset V} {f g : ObsAssign D → ℝ}
    {obs : ObsAssign D}
    (hg : ∀ o', AgreeOn (Finset.univ \ Z) o' obs → g o' = g obs) :
    sumOverSet Z (fun o => f o * g o) obs = sumOverSet Z f obs * g obs := by
  unfold sumOverSet
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro o' ho'
  dsimp only; rw [hg o' (Finset.mem_filter.mp ho').2]

/-- Bidirected adjacency in `G` (an unobserved confounder connecting `x` and `y`). -/
def HasBiEdge (G : SemiMarkovianGraph V U) (x y : V) : Prop :=
  ∃ u : U, (G.uChild₁ u = x ∧ G.uChild₂ u = y) ∨ (G.uChild₁ u = y ∧ G.uChild₂ u = x)

/-- Pointwise strictly positive `pU` and `pV` imply `M.IsPositive` (`∀ obs, 0 < M.Pobs obs`). -/
lemma isPositive_of_pos {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M : CausalModel G D}
    (hpU : ∀ u x, 0 < M.pU u x) (hpV : ∀ v o l, 0 < M.pV v o l) :
    M.IsPositive := by
  intro obs
  let _ := M.finU; let _ := M.nonemptyU
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos
  · intro lat _
    exact mul_pos (Finset.prod_pos (fun v _ => hpV v obs lat))
      (Finset.prod_pos (fun u _ => hpU u (lat u)))
  · exact ⟨fun u => Classical.arbitrary (M.DomU u), Finset.mem_univ _⟩

lemma sumOverSet_const {D : ObsDomain V} (Z : Finset V) (c : ℝ) (obs : ObsAssign D) :
    sumOverSet Z (fun _ => c) obs =
      ((∏ v ∈ Z, Fintype.card (D.Dom v) : ℕ) : ℝ) * c := by
  induction Z using Finset.induction_on generalizing obs with
  | empty => simp [sumOverSet_empty]
  | @insert w Z hw ih =>
    rw [sumOverSet_insert hw, Finset.prod_insert hw, Nat.cast_mul]
    simp_rw [ih]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- Every strictly positive `CausalModel G D` induces a strictly positive, parent-local
`CrossScopeDistrictModel G D` via `q P := M.Q P`. -/
noncomputable def causalModelToCrossScope {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (hpos : M.IsPositive) : CrossScopeDistrictModel G D where
  q P obs := M.Q P obs
  pos P obs := M.Q_pos_of_isPositive hpos P obs
  districtFactor P obs := M.Q_factorize_ccomps P obs
  ancMarginal {P A} hAP hAnc obs := by
    rw [sumOverSet_eq_sumOver]
    have hIsAnc : G.IsAncestralIn A P := by
      refine ⟨hAP, fun u huP v hvA huv => ?_⟩
      rw [← hAnc]
      exact G.ancIn_closed huP (G.subset_ancIn hAP hvA) huv
    exact M.Q_marginal_ancestral hIsAnc obs

lemma causalModelToCrossScope_isParentLocal {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (hpos : M.IsPositive) :
    IsParentLocal (causalModelToCrossScope M hpos) := by
  intro P o₁ o₂ h
  exact Q_dep M P o₁ o₂ (fun v hv => by
    apply h v
    rcases Finset.mem_union.mp hv with hvP | hvPa
    · exact Finset.mem_union_left _ hvP
    · obtain ⟨_, w, hwP, hdir⟩ := Finset.mem_filter.mp hvPa
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hwP, hdir⟩))

lemma csQuery_causalModelToCrossScope {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (hpos : M.IsPositive) (X Y : Finset V) (obs : ObsAssign D) :
    csQuery (causalModelToCrossScope M hpos) X Y obs = M.QXY X Y obs := by
  rw [M.QXY_eq_sumOver, ← sumOverSet_eq_sumOver]
  unfold csQuery causalModelToCrossScope
  have hEq : (Finset.univ \ Y) \ X = Finset.univ \ (X ∪ Y) := by
    ext v; simp; tauto
  rw [hEq]

lemma CrossScopeIdentifiableOn.imp_PGIdentifiableOn {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : CrossScopeIdentifiableOn G D 𝒟 X Y) :
    PGIdentifiableOn G D 𝒟 X Y := by
  intro M₁ M₂ hpos₁ hpos₂ heq obs
  rw [← csQuery_causalModelToCrossScope M₁ hpos₁, ← csQuery_causalModelToCrossScope M₂ hpos₂]
  exact h (causalModelToCrossScope M₁ hpos₁) (causalModelToCrossScope M₂ hpos₂)
    (causalModelToCrossScope_isParentLocal M₁ hpos₁)
    (causalModelToCrossScope_isParentLocal M₂ hpos₂)
    (fun p hp o => by
      rw [csQuery_causalModelToCrossScope M₁ hpos₁, csQuery_causalModelToCrossScope M₂ hpos₂]
      exact heq p hp o) obs

lemma CrossScopeIdentifiable.imp_PGIdentifiable {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : CrossScopeIdentifiable G 𝒟 X Y) :
    PGIdentifiable G 𝒟 X Y :=
  fun D => (h D).imp_PGIdentifiableOn

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a := h0 a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih h0s hfgs) (Finset.prod_nonneg h0s) (le_trans h0a hfga)

private lemma ancIn_self_ancIn {G : SemiMarkovianGraph V U} (P X : Finset V) :
    G.ancIn P (G.ancIn P X) = G.ancIn P X := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨w, hw, hvP, hvw⟩
    rcases G.mem_ancIn_iff.mp (Finset.mem_inter.mp hw).1 with ⟨x, hx, _, hwx⟩
    exact G.mem_ancIn_iff.mpr ⟨x, hx, hvP, hvw.trans hwx⟩
  · exact G.subset_ancIn (G.ancIn_subset P X)

private lemma ancIn_ancIn_self {G : SemiMarkovianGraph V U} (P X : Finset V) :
    G.ancIn (G.ancIn P X) X = G.ancIn P X := by
  apply Finset.Subset.antisymm
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, hvA, hvx⟩
    have hxP : x ∈ X ∩ P := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).1, G.ancIn_subset P X (Finset.mem_inter.mp hx).2⟩
    exact G.mem_ancIn_iff.mpr ⟨x, hxP, G.ancIn_subset P X hvA,
      Relation.ReflTransGen.mono (fun a b h => ⟨G.ancIn_subset P X h.1, G.ancIn_subset P X h.2.1, h.2.2⟩) _ _ hvx⟩
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, hvP, hvx⟩
    have hxA : x ∈ X ∩ G.ancIn P X := Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).1, G.mem_ancIn_iff.mpr ⟨x, hx, (Finset.mem_inter.mp hx).2, Relation.ReflTransGen.refl⟩⟩
    have hpathA : Relation.ReflTransGen (G.dirIn (G.ancIn P X)) v x := by
      refine Relation.ReflTransGen.head_induction_on hvx Relation.ReflTransGen.refl ?_
      intro p q hpq hqx ih
      have hpA : p ∈ G.ancIn P X := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
      have hqA : q ∈ G.ancIn P X := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
      exact Relation.ReflTransGen.head ⟨hpA, hqA, hpq.2.2⟩ ih
    exact G.mem_ancIn_iff.mpr ⟨x, hxA, hv, hpathA⟩

private lemma topo_list_idxOf_lt {G : SemiMarkovianGraph V U} {P : Finset V} {L : List V}
    (hmem : ∀ v, v ∈ L ↔ v ∈ P)
    (hord : ∀ i j (hi : i < L.length) (hj : j < L.length), G.dir L[i] L[j] → i < j)
    {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hdir : G.dir p q) :
    L.idxOf p < L.idxOf q := by
  have hp_lt : L.idxOf p < L.length := List.idxOf_lt_length_iff.mpr ((hmem p).mpr hp)
  have hq_lt : L.idxOf q < L.length := List.idxOf_lt_length_iff.mpr ((hmem q).mpr hq)
  apply hord (L.idxOf p) (L.idxOf q) hp_lt hq_lt
  rw [List.getElem_idxOf hp_lt, List.getElem_idxOf hq_lt]
  exact hdir

private lemma biUnion_ccomps {G : SemiMarkovianGraph V U} (P : Finset V) :
    (G.ccomps P).biUnion id = P := by
  ext v; simp only [Finset.mem_biUnion, id_eq, SemiMarkovianGraph.ccomps, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hv⟩; exact G.ccompOf_subset P w hv
  · intro hv; exact ⟨G.ccompOf P v, ⟨v, hv, rfl⟩, G.mem_ccompOf_self hv⟩

private lemma Q_of_pUnit {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (hU : ∀ u (a b : M.DomU u), a = b)
    (l₀ : ∀ u, M.DomU u) (hpU : ∀ u, M.pU u (l₀ u) = 1) (S : Finset V) (o : ObsAssign D) :
    M.Q S o = ∏ v ∈ S, M.pV v o l₀ := by
  let _ := M.finU
  have : Unique (∀ u : U, M.DomU u) :=
    { default := l₀, uniq := fun l => funext fun u => hU u (l u) (l₀ u) }
  unfold CausalModel.Q
  rw [Fintype.sum_unique]
  have hdef : (@default (∀ u : U, M.DomU u) _) = l₀ := funext fun u => hU u _ _
  rw [hdef, Finset.prod_eq_one (fun u _ => hpU u), mul_one]

/-- Classical `TCDerivable` embeds directly into `GeneralTNGenInvDerivable`. -/
theorem tcDerivable_to_generalTNGenInv {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TCDerivable G 𝒟 X P) :
    GeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact GeneralTNGenInvDerivable.input hp hd
  | empty P => exact GeneralTNGenInvDerivable.empty P
  | canon_down hXP _ ih => exact GeneralTNGenInvDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact GeneralTNGenInvDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact GeneralTNGenInvDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact GeneralTNGenInvDerivable.r2 C hXP hanc ih
  | r4 hd hlat h12 h21 _ _ ih1 ih2 => exact GeneralTNGenInvDerivable.r4 hd hlat h12 h21 ih1 ih2
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
      exact GeneralTNGenInvDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact GeneralTNGenInvDerivable.hg X 𝒥 hP ih hr

/-- Marginalization lemma for `csQuery`: if `X' ⊆ X` and `Disjoint X Y`, summing `csQuery M X Y`
over `X \ X'` yields `csQuery M X' Y`. -/
lemma csQuery_marginalize {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {X X' Y : Finset V}
    (hDisj : Disjoint X Y) (hSub : X' ⊆ X) (obs : ObsAssign D) :
    sumOverSet (X \ X') (csQuery M X Y) obs = csQuery M X' Y obs := by
  unfold csQuery
  rw [← sumOverSet_union_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hvX, hvX'⟩ | ⟨hvY, hvX⟩)
      · exact ⟨Finset.disjoint_left.mp hDisj hvX, hvX'⟩
      · exact ⟨hvY, fun hv => hvX (hSub hv)⟩
    · rintro ⟨hvY, hvX'⟩
      by_cases hvX : v ∈ X
      · exact Or.inl ⟨hvX, hvX'⟩
      · exact Or.inr ⟨hvY, hvX⟩
  · rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1

lemma csQuery_empty {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (Y : Finset V) (obs : ObsAssign D) :
    csQuery M ∅ Y obs = 1 := by
  have hq0 : M.q ∅ obs = 1 := by
    have hdf := M.districtFactor ∅ obs
    have hc0 : G.ccomps ∅ = ∅ := by
      ext K; simp [SemiMarkovianGraph.ccomps]
    rw [hc0, Finset.prod_empty] at hdf
    exact hdf
  have hanc0 : G.ancIn (Finset.univ \ Y) ∅ = ∅ := by
    ext v; simp [SemiMarkovianGraph.mem_ancIn_iff]
  unfold csQuery
  rw [Finset.sdiff_empty]
  have hm := M.ancMarginal (Finset.empty_subset (Finset.univ \ Y)) hanc0 obs
  rw [Finset.sdiff_empty] at hm
  rw [hm, hq0]

lemma csQuery_pos {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    0 < csQuery M X Y obs :=
  sumOverSet_pos (fun o => M.pos (Finset.univ \ Y) o) obs

end Foundations

/-! ### Part 1: Fixed-Domain Singleton-Alphabet Separation (`CrossScope` vs. Positive `SEM`) -/

section SingletonSeparation

/-- Bow-free 4-node ADMG `Z ↔ H ↔ A`, `Z → A`, `Z, H, A → B` on `Fin 4`
(`0 = Z`, `1 = H`, `2 = A`, `3 = B`) with `2` bidirected edges (`0 ↔ 1`, `1 ↔ 2`). -/
def singletonSepGraph : SemiMarkovianGraph (Fin 4) (Fin 2) where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstance
  uChild₁ u := match u with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  uChild₂ u := match u with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen
          (fun x y : Fin 4 =>
            (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 =>
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih =>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- `singletonSepGraph` is bow-free: no pair `(x, y)` has both a directed and a bidirected edge. -/
theorem singletonSep_bowFree :
    ∀ x y : Fin 4, ¬ (singletonSepGraph.dir x y ∧ HasBiEdge singletonSepGraph x y) := by
  intro x y ⟨hdir, hbi⟩
  rcases hbi with ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · fin_cases u <;> simp [singletonSepGraph] at h1 h2 <;> subst h1 <;> subst h2 <;>
      simp [singletonSepGraph] at hdir
  · fin_cases u <;> simp [singletonSepGraph] at h1 h2 <;> subst h1 <;> subst h2 <;>
      simp [singletonSepGraph] at hdir

/-- Fixed domain with singleton `Z` (`PUnit`) and binary `H, A, B` (`Bool`). -/
def singletonSepDom : ObsDomain (Fin 4) where
  Dom v := match v with
    | ⟨0, _⟩ => PUnit
    | ⟨1, _⟩ => Bool
    | ⟨2, _⟩ => Bool
    | ⟨3, _⟩ => Bool
  fin v := match v with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
    | ⟨3, _⟩ => inferInstance
  dec v := match v with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
    | ⟨3, _⟩ => inferInstance
  nonempty v := match v with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
    | ⟨3, _⟩ => inferInstance

/-- Premises `𝒟 = {({1, 2}, {0}), ({3}, ∅)}`, i.e., `P(H, A | do(Z))` and `P(B)`. -/
def singletonSepPrem : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({1, 2}, {0}), ({3}, ∅)}

/-- **Theorem 1a (Positive SEM Identification under Singleton `Z`):**
On `singletonSepGraph` with `|D_Z| = 1`, EVERY positive SEM identifies `P(H, A)` from
`{P(H, A | do(Z)), P(B)}` because `|D_Z| = 1` forces `p_V(Z) ≡ 1`, hence `P(H, A) = P(H, A | do(Z))`. -/
theorem singletonSep_SEM_PGIdentifiableOn :
    PGIdentifiableOn singletonSepGraph singletonSepDom singletonSepPrem {1, 2} ∅ := by
  intro M₁ M₂ _ _ heq obs
  have hpV0 : ∀ (M : CausalModel singletonSepGraph singletonSepDom)
      (o : ObsAssign singletonSepDom) (lat : ∀ u : Fin 2, M.DomU u),
      M.pV 0 o lat = 1 := by
    intro M o lat
    have hsum := M.pV_sum_one 0 o lat
    have huniv : (Finset.univ : Finset (singletonSepDom.Dom 0)) = {o 0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      cases x; cases o 0; rfl
    rw [huniv, Finset.sum_singleton, Function.update_eq_self] at hsum
    exact hsum
  have hQeq : ∀ (M : CausalModel singletonSepGraph singletonSepDom)
      (o : ObsAssign singletonSepDom),
      M.QXY {1, 2} ∅ o = M.QXY {1, 2} {0} o := by
    intro M o
    have hanc1 : singletonSepGraph.ancIn (Finset.univ \ ∅) {1, 2} = {0, 1, 2} := by decide
    have hanc2 : singletonSepGraph.ancIn (Finset.univ \ {0}) {1, 2} = {1, 2} := by decide
    rw [M.QXY_eq_sumOver_anc (by decide : Disjoint ({1, 2} : Finset (Fin 4)) ∅) o, hanc1,
        M.QXY_eq_sumOver_anc (by decide : Disjoint ({1, 2} : Finset (Fin 4)) {0}) o, hanc2]
    have hs1 : ({0, 1, 2} : Finset (Fin 4)) \ {1, 2} = insert 0 ∅ := by decide
    have hs2 : ({1, 2} : Finset (Fin 4)) \ {1, 2} = ∅ := by decide
    rw [hs1, hs2, CausalModel.sumOver_empty, ← sumOverSet_eq_sumOver, sumOverSet_insert (by simp)]
    have huniv : (Finset.univ : Finset (singletonSepDom.Dom 0)) = {o 0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      cases x; cases o 0; rfl
    rw [huniv, Finset.sum_singleton, Function.update_eq_self, sumOverSet_empty]
    unfold CausalModel.Q
    apply Finset.sum_congr rfl; intro lat _
    congr 1
    have h0mem : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
    have hins : ({0, 1, 2} : Finset (Fin 4)) = insert 0 {1, 2} := by decide
    rw [hins, Finset.prod_insert h0mem, hpV0 M o lat, one_mul]
  rw [hQeq M₁ obs, hQeq M₂ obs]
  exact heq ({1, 2}, {0}) (by simp [singletonSepPrem]) obs

private noncomputable def ssQ3 (b : Bool) (S : Finset (Fin 4)) (obs : ObsAssign singletonSepDom) : ℝ :=
  if S = {0, 1, 2} then
    if obs 1 = obs 2 then (if b then 3 / 8 else 1 / 8)
    else (if b then 1 / 8 else 3 / 8)
  else
    ((1 : ℝ) / 2) ^ (S.erase 0).card

private noncomputable def ssQ (b : Bool) (P : Finset (Fin 4)) (obs : ObsAssign singletonSepDom) : ℝ :=
  if (3 : Fin 4) ∈ P then ((1 : ℝ) / 2) * ssQ3 b (P.erase 3) obs
  else ssQ3 b P obs

private lemma ssQ3_pos (b : Bool) (S : Finset (Fin 4)) (obs : ObsAssign singletonSepDom) :
    0 < ssQ3 b S obs := by
  unfold ssQ3
  split_ifs <;> positivity

private lemma ssQ_pos (b : Bool) (P : Finset (Fin 4)) (obs : ObsAssign singletonSepDom) :
    0 < ssQ b P obs := by
  unfold ssQ
  split_ifs
  · exact mul_pos (by positivity) (ssQ3_pos b _ obs)
  · exact ssQ3_pos b _ obs

private lemma ssQ_local (b : Bool) (P : Finset (Fin 4)) (o₁ o₂ : ObsAssign singletonSepDom)
    (h : AgreeOn (P ∪ paSet singletonSepGraph P) o₁ o₂) :
    ssQ b P o₁ = ssQ b P o₂ := by
  have h12 : ∀ S : Finset (Fin 4), S ⊆ P → ssQ3 b S o₁ = ssQ3 b S o₂ := by
    intro S hSP
    unfold ssQ3
    by_cases hS : S = {0, 1, 2}
    · rw [ite_eq_left hS, ite_eq_left hS]
      have h1 : o₁ 1 = o₂ 1 := h 1 (Finset.mem_union_left _ (hSP (hS ▸ by decide)))
      have h2 : o₁ 2 = o₂ 2 := h 2 (Finset.mem_union_left _ (hSP (hS ▸ by decide)))
      rw [h1, h2]
    · rw [ite_eq_right hS, ite_eq_right hS]
  unfold ssQ
  split_ifs
  · rw [h12 _ (Finset.erase_subset 3 P)]
  · rw [h12 _ Finset.Subset.rfl]

private lemma ssQ_sum_3 (b : Bool) (S : Finset (Fin 4)) (h3 : (3 : Fin 4) ∉ S)
    (obs : ObsAssign singletonSepDom) :
    ∑ x : singletonSepDom.Dom 3, ssQ b (insert 3 S) (Function.update obs 3 x) =
      ssQ b S obs := by
  have hupd : ∀ x : singletonSepDom.Dom 3,
      ssQ b (insert 3 S) (Function.update obs 3 x) = ((1 : ℝ) / 2) * ssQ3 b S obs := by
    intro x
    unfold ssQ
    rw [ite_eq_left (Finset.mem_insert_self 3 S), Finset.erase_insert h3]
    apply congrArg (((1 : ℝ) / 2) * ·)
    unfold ssQ3
    by_cases hS : S = {0, 1, 2}
    · rw [ite_eq_left hS, ite_eq_left hS]
      have h1 : Function.update obs 3 x 1 = obs 1 :=
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) x obs
      have h2 : Function.update obs 3 x 2 = obs 2 :=
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) x obs
      rw [h1, h2]
    · rw [ite_eq_right hS, ite_eq_right hS]
  simp_rw [hupd]
  change ∑ _x : Bool, ((1 : ℝ) / 2) * ssQ3 b S obs = ssQ b S obs
  simp only [Fintype.sum_bool, ssQ, ite_eq_right h3]
  ring

private lemma ssQ_sum_0 (b : Bool) (S : Finset (Fin 4)) (obs : ObsAssign singletonSepDom) :
    ∑ x : singletonSepDom.Dom 0, ssQ b S (Function.update obs 0 x) = ssQ b S obs := by
  have huniv : (Finset.univ : Finset (singletonSepDom.Dom 0)) = {obs 0} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    cases x; cases obs 0; rfl
  rw [huniv, Finset.sum_singleton, Function.update_eq_self]

private lemma ssQ3_sum_1_012 (b : Bool) (obs : ObsAssign singletonSepDom) :
    ∑ x : singletonSepDom.Dom 1, ssQ3 b {0, 1, 2} (Function.update obs 1 x) = (1 : ℝ) / 2 := by
  change ∑ x : Bool, ssQ3 b {0, 1, 2} (Function.update obs 1 x) = (1 : ℝ) / 2
  rw [Fintype.sum_bool]
  have hf1 : Function.update obs 1 false 1 = (false : Bool) := Function.update_self 1 false obs
  have ht1 : Function.update obs 1 true 1 = (true : Bool) := Function.update_self 1 true obs
  have hf2 : Function.update obs 1 false 2 = obs 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1) false obs
  have ht2 : Function.update obs 1 true 2 = obs 2 :=
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1) true obs
  unfold ssQ3
  rw [ite_eq_left rfl, hf1, ht1, hf2, ht2]
  rcases Bool.eq_false_or_eq_true (obs 2) with h2 | h2 <;> cases b <;> simp [h2] <;> split_ifs <;> first | contradiction | norm_num

private lemma ssQ3_sum_2_012 (b : Bool) (obs : ObsAssign singletonSepDom) :
    ∑ x : singletonSepDom.Dom 2, ssQ3 b {0, 1, 2} (Function.update obs 2 x) = (1 : ℝ) / 2 := by
  change ∑ x : Bool, ssQ3 b {0, 1, 2} (Function.update obs 2 x) = (1 : ℝ) / 2
  rw [Fintype.sum_bool]
  have hf1 : Function.update obs 2 false 1 = obs 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) false obs
  have ht1 : Function.update obs 2 true 1 = obs 1 :=
    Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2) true obs
  have hf2 : Function.update obs 2 false 2 = (false : Bool) := Function.update_self 2 false obs
  have ht2 : Function.update obs 2 true 2 = (true : Bool) := Function.update_self 2 true obs
  unfold ssQ3
  rw [ite_eq_left rfl, hf1, ht1, hf2, ht2]
  rcases Bool.eq_false_or_eq_true (obs 1) with h1 | h1 <;> cases b <;> simp [h1] <;> split_ifs <;> first | contradiction | norm_num

private lemma ssQ_anc_sub012 (b : Bool) {P A : Finset (Fin 4)} (h3P : (3 : Fin 4) ∉ P)
    (hAP : A ⊆ P) (hAnc : singletonSepGraph.ancIn P A = A) (obs : ObsAssign singletonSepDom) :
    sumOverSet (P \ A) (ssQ b P) obs = ssQ b A obs := by
  have h3A : (3 : Fin 4) ∉ A := fun h => h3P (hAP h)
  by_cases hP0 : P = {0, 1, 2}
  · subst hP0
    have hA_cases : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} ∨ A = {0, 2} ∨ A = {0, 1, 2} := by
      -- Since `0 → 2`, if `2 ∈ A` then `0 ∈ A`!
      have h0_of_2 : (2 : Fin 4) ∈ A → (0 : Fin 4) ∈ A := fun h2 => by
        rw [← hAnc]
        exact singletonSepGraph.ancIn_closed (by decide) (singletonSepGraph.subset_ancIn hAP h2)
          (Or.inl ⟨rfl, rfl⟩)
      by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;> by_cases h2 : (2 : Fin 4) ∈ A
      · right; right; right; right; right; ext v; fin_cases v <;> simp [h0, h1, h2, h3A]
      · right; right; right; left; ext v; fin_cases v <;> simp [h0, h1, h2, h3A]
      · right; right; right; right; left; ext v; fin_cases v <;> simp [h0, h1, h2, h3A]
      · right; left; ext v; fin_cases v <;> simp [h0, h1, h2, h3A]
      · exact absurd (h0_of_2 h2) h0
      · right; right; left; ext v; fin_cases v <;> simp [h0, h1, h2, h3A]
      · exact absurd (h0_of_2 h2) h0
      · left; ext v; fin_cases v <;> simp [h0, h1, h2, h3A]
    have hsum2 : ∀ o, sumOverSet (insert 2 ∅) (ssQ b {0, 1, 2}) o = (1 : ℝ) / 2 := fun o => by
      rw [sumOverSet_insert (by simp)]
      simp_rw [sumOverSet_empty, ssQ, ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)))]
      exact ssQ3_sum_2_012 b o
    have hsum1 : ∀ o, sumOverSet (insert 1 ∅) (ssQ b {0, 1, 2}) o = (1 : ℝ) / 2 := fun o => by
      rw [sumOverSet_insert (by simp)]
      simp_rw [sumOverSet_empty, ssQ, ite_eq_right (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)))]
      exact ssQ3_sum_1_012 b o
    have hsum0 : ∀ (Z : Finset (Fin 4)) (h0 : (0 : Fin 4) ∉ Z) (o : ObsAssign singletonSepDom),
        sumOverSet (insert 0 Z) (ssQ b {0, 1, 2}) o = sumOverSet Z (ssQ b {0, 1, 2}) o := by
      intro Z h0 o
      rw [sumOverSet_insert h0]
      have huniv : (Finset.univ : Finset (singletonSepDom.Dom 0)) = {o 0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases x; cases o 0; rfl
      rw [huniv, Finset.sum_singleton, Function.update_eq_self]
    rcases hA_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : ({0, 1, 2} : Finset (Fin 4)) \ ∅ = insert 0 (insert 1 (insert 2 ∅)) := by decide
      rw [hs, hsum0 _ (by decide), sumOverSet_insert (by decide)]
      simp_rw [hsum2]
      have hq : ssQ b ∅ obs = 1 := by
        unfold ssQ ssQ3
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp
      rw [hq]; change ∑ _x : Bool, (1 : ℝ) / 2 = 1; simp
    · have hs : ({0, 1, 2} : Finset (Fin 4)) \ {0} = insert 1 (insert 2 ∅) := by decide
      rw [hs, sumOverSet_insert (by decide)]
      simp_rw [hsum2]
      have hq : ssQ b {0} obs = 1 := by
        unfold ssQ ssQ3
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp
      rw [hq]; change ∑ _x : Bool, (1 : ℝ) / 2 = 1; simp
    · have hs : ({0, 1, 2} : Finset (Fin 4)) \ {1} = insert 0 (insert 2 ∅) := by decide
      rw [hs, hsum0 _ (by decide), hsum2]
      unfold ssQ ssQ3
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hc : (({1} : Finset (Fin 4)).erase 0).card = 1 := by decide
      rw [hc, pow_one]
    · have hs : ({0, 1, 2} : Finset (Fin 4)) \ {0, 1} = insert 2 ∅ := by decide
      rw [hs, hsum2]
      unfold ssQ ssQ3
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hc : (({0, 1} : Finset (Fin 4)).erase 0).card = 1 := by decide
      rw [hc, pow_one]
    · have hs : ({0, 1, 2} : Finset (Fin 4)) \ {0, 2} = insert 1 ∅ := by decide
      rw [hs, hsum1]
      unfold ssQ ssQ3
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      have hc : (({0, 2} : Finset (Fin 4)).erase 0).card = 1 := by decide
      rw [hc, pow_one]
    · rw [Finset.sdiff_self, sumOverSet_empty]
  · have hA_ne : A ≠ {0, 1, 2} := by
      intro hAeq
      have hP_sub : P ⊆ {0, 1, 2} := fun v hv => by
        fin_cases v <;> simp_all
      exact hP0 (Finset.Subset.antisymm hP_sub (hAeq ▸ hAP))
    have hconst : ∀ o, ssQ b P o = ((1 : ℝ) / 2) ^ (P.erase 0).card := fun o => by
      simp [ssQ, ssQ3, h3P, hP0]
    rw [sumOverSet_congr (fun o _ => hconst o), sumOverSet_const]
    simp only [ssQ, ssQ3, ite_eq_right h3A, ite_eq_right hA_ne]
    have hprod_card : ((∏ v ∈ P \ A, Fintype.card (singletonSepDom.Dom v) : ℕ) : ℝ) =
        (2 : ℝ) ^ ((P \ A).erase 0).card := by
      have hc0 : Fintype.card (singletonSepDom.Dom 0) = 1 := rfl
      have h1 : ∏ v ∈ P \ A, Fintype.card (singletonSepDom.Dom v) =
          2 ^ ((P \ A).erase 0).card := by
        by_cases h0 : (0 : Fin 4) ∈ P \ A
        · conv_lhs => rw [← Finset.insert_erase h0]
          rw [Finset.prod_insert (Finset.notMem_erase 0 _), hc0, one_mul]
          have hall2 : ∀ v ∈ (P \ A).erase 0, Fintype.card (singletonSepDom.Dom v) = 2 := by
            intro v hv; have hv0 := (Finset.mem_erase.mp hv).1
            fin_cases v
            · exact absurd rfl hv0
            · rfl
            · rfl
            · rfl
          rw [Finset.prod_congr rfl hall2, Finset.prod_const]
        · rw [Finset.erase_eq_of_notMem h0]
          have hall2 : ∀ v ∈ P \ A, Fintype.card (singletonSepDom.Dom v) = 2 := by
            intro v hv; have hv0 : v ≠ 0 := fun e => h0 (e ▸ hv)
            fin_cases v
            · exact absurd rfl hv0
            · rfl
            · rfl
            · rfl
          rw [Finset.prod_congr rfl hall2, Finset.prod_const]
      rw [h1]; push_cast; rfl
    rw [hprod_card]
    have hcard_eq : (P.erase 0).card = (A.erase 0).card + ((P \ A).erase 0).card := by
      have hU : P.erase 0 = A.erase 0 ∪ (P \ A).erase 0 := by
        ext v; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hv0, hvP⟩
          by_cases hvA : v ∈ A
          · exact Or.inl ⟨hv0, hvA⟩
          · exact Or.inr ⟨hv0, hvP, hvA⟩
        · rintro (⟨hv0, hvA⟩ | ⟨hv0, hvP, _⟩)
          · exact ⟨hv0, hAP hvA⟩
          · exact ⟨hv0, hvP⟩
      have hD : Disjoint (A.erase 0) ((P \ A).erase 0) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp h2).2).2 (Finset.mem_erase.mp h1).2
      rw [hU, Finset.card_union_of_disjoint hD]
    rw [hcard_eq, pow_add]
    have h2inv : (2 : ℝ) ^ ((P \ A).erase 0).card * ((1 : ℝ) / 2) ^ ((P \ A).erase 0).card = 1 := by
      rw [← mul_pow]; norm_num
    have hrearr : (2 : ℝ) ^ ((P \ A).erase 0).card *
        (((1 : ℝ) / 2) ^ (A.erase 0).card * ((1 : ℝ) / 2) ^ ((P \ A).erase 0).card) =
        ((1 : ℝ) / 2) ^ (A.erase 0).card *
        ((2 : ℝ) ^ ((P \ A).erase 0).card * ((1 : ℝ) / 2) ^ ((P \ A).erase 0).card) := by ring
    rw [hrearr, h2inv, mul_one]

/-- Explicit strictly positive, parent-local `CrossScopeDistrictModel`s `singletonSepModel false`
and `singletonSepModel true` on `singletonSepGraph`. -/
noncomputable def singletonSepModel (b : Bool) : CrossScopeDistrictModel singletonSepGraph singletonSepDom where
  q := ssQ b
  pos := ssQ_pos b
  districtFactor P obs := by
    -- Peel `3 ∈ P` first (since `3` has no bidirected edges, `{3}` is always an isolated c-component!),
    -- then check the 8 subsets of `{0, 1, 2}` directly!
    have hcc_sub012 : ∀ S : Finset (Fin 4), (3 : Fin 4) ∉ S →
        ssQ b S obs = ∏ K ∈ singletonSepGraph.ccomps S, ssQ b K obs := by
      intro S h3S
      by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
      · have hS : S = {0, 1, 2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {0, 1, 2} = {{0, 1, 2}} := by decide
        rw [hS, hcc, Finset.prod_singleton]
      · have hS : S = {0, 1} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {0, 1} = {{0, 1}} := by decide
        rw [hS, hcc, Finset.prod_singleton]
      · have hS : S = {0, 2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {0, 2} = {{0}, {2}} := by decide
        rw [hS, hcc, Finset.prod_pair (by decide)]
        have h1' : ssQ b {0, 2} obs = (1 : ℝ) / 2 := by
          unfold ssQ ssQ3; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
          have hc : (({0, 2} : Finset (Fin 4)).erase 0).card = 1 := by decide
          rw [hc, pow_one]
        have h2' : ssQ b {0} obs = 1 := by
          unfold ssQ ssQ3; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp
        have h3' : ssQ b {2} obs = (1 : ℝ) / 2 := by
          unfold ssQ ssQ3; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
          have hc : (({2} : Finset (Fin 4)).erase 0).card = 1 := by decide
          rw [hc, pow_one]
        rw [h1', h2', h3', one_mul]
      · have hS : S = {0} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {0} = {{0}} := by decide
        rw [hS, hcc, Finset.prod_singleton]
      · have hS : S = {1, 2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {1, 2} = {{1, 2}} := by decide
        rw [hS, hcc, Finset.prod_singleton]
      · have hS : S = {1} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {1} = {{1}} := by decide
        rw [hS, hcc, Finset.prod_singleton]
      · have hS : S = {2} := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps {2} = {{2}} := by decide
        rw [hS, hcc, Finset.prod_singleton]
      · have hS : S = ∅ := by ext v; fin_cases v <;> simp [h0, h1, h2, h3S]
        have hcc : singletonSepGraph.ccomps ∅ = ∅ := by decide
        rw [hS, hcc, Finset.prod_empty]
        unfold ssQ ssQ3; rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp
    by_cases h3P : (3 : Fin 4) ∈ P
    · have hcc3 : singletonSepGraph.ccomps P = insert {3} (singletonSepGraph.ccomps (P.erase 3)) := by
        have hnoBi3 : ∀ x : Fin 4, ¬ HasBiEdge singletonSepGraph 3 x := by
          intro x ⟨u, hu⟩
          rcases hu with h | h <;> (fin_cases u <;> simp [singletonSepGraph] at h)
        have hc3 : singletonSepGraph.ccompOf P 3 = {3} := by
          ext v; rw [singletonSepGraph.mem_ccompOf_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨z, h3z, _⟩
            · rfl
            · exact absurd h3z.2.2 (hnoBi3 z)
          · rintro rfl; exact ⟨h3P, Relation.ReflTransGen.refl⟩
        have hcc_er := ccomps_erase_eq singletonSepGraph h3P
        rw [hc3] at hcc_er
        have hc_emp : singletonSepGraph.ccomps (({3} : Finset (Fin 4)).erase 3) = ∅ := by decide
        rw [hc_emp, Finset.union_empty] at hcc_er
        have hmem3 : ({3} : Finset (Fin 4)) ∈ singletonSepGraph.ccomps P :=
          Finset.mem_image.mpr ⟨3, h3P, hc3⟩
        rw [← Finset.insert_erase hmem3, hcc_er]
      have h3not : ({3} : Finset (Fin 4)) ∉ singletonSepGraph.ccomps (P.erase 3) := fun h => by
        have := singletonSepGraph.ccomps_subset h (Finset.mem_singleton_self 3)
        exact (Finset.notMem_erase 3 P) this
      rw [hcc3, Finset.prod_insert h3not, ← hcc_sub012 (P.erase 3) (Finset.notMem_erase 3 P)]
      have hq3 : ssQ b {3} obs = (1 : ℝ) / 2 := by
        unfold ssQ ssQ3
        have h3m : (3 : Fin 4) ∈ ({3} : Finset (Fin 4)) := by decide
        have he : ({3} : Finset (Fin 4)).erase 3 = ∅ := by decide
        rw [ite_eq_left h3m, he, ite_eq_right (by decide)]; simp
      rw [hq3]
      unfold ssQ; rw [ite_eq_left h3P, ite_eq_right (Finset.notMem_erase 3 P)]
    · exact hcc_sub012 P h3P
  ancMarginal {P A} hAP hAnc obs := by
    by_cases h3P : (3 : Fin 4) ∈ P
    · by_cases h3A : (3 : Fin 4) ∈ A
      · have hP' : P \ A = P.erase 3 \ A.erase 3 := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_erase]
          by_cases hv : v = 3 <;> simp [hv, h3A]
        rw [hP']
        have hfac : ∀ o', AgreeOn (Finset.univ \ (P.erase 3 \ A.erase 3)) o' obs →
            ssQ b P o' = ((1 : ℝ) / 2) * ssQ b (P.erase 3) o' := fun o' _ => by
          simp [ssQ, h3P]
        rw [sumOverSet_congr hfac, sumOverSet_mul_const_left (fun _ _ => rfl)]
        have hA' : ssQ b A obs = ((1 : ℝ) / 2) * ssQ b (A.erase 3) obs := by
          simp [ssQ, h3A]
        rw [hA']; congr 1
        have hEq3 : P.erase 3 = A.erase 3 := by
          apply Finset.Subset.antisymm _ (Finset.erase_subset_erase 3 hAP)
          intro v hv
          have hvne : v ≠ 3 := (Finset.mem_erase.mp hv).1
          have hvP : v ∈ P := (Finset.mem_erase.mp hv).2
          have hdir : singletonSepGraph.dir v 3 := by
            fin_cases v <;> simp [singletonSepGraph] at hvne ⊢
          have hvA : v ∈ A := by
            rw [← hAnc]
            exact singletonSepGraph.ancIn_closed hvP (singletonSepGraph.subset_ancIn hAP h3A) hdir
          exact Finset.mem_erase.mpr ⟨hvne, hvA⟩
        rw [hEq3, Finset.sdiff_self, sumOverSet_empty]
      · have hSplit : P \ A = (P.erase 3 \ A) ∪ insert 3 ∅ := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
            Finset.notMem_empty, or_false, Finset.mem_erase]
          by_cases hv : v = 3 <;> simp [hv, h3P, h3A]
        have hDisj3 : Disjoint (P.erase 3 \ A) (insert 3 ∅) := by simp
        rw [hSplit, sumOverSet_union_disjoint hDisj3]
        have hSum3 : ∀ o, sumOverSet (insert 3 ∅) (ssQ b P) o = ssQ b (P.erase 3) o := fun o => by
          rw [sumOverSet_insert (by simp)]
          simp_rw [sumOverSet_empty]
          have hPeq := ssQ_sum_3 b (P.erase 3) (Finset.notMem_erase 3 P) o
          rwa [Finset.insert_erase h3P] at hPeq
        rw [sumOverSet_congr (fun o _ => hSum3 o)]
        have hAP' : A ⊆ P.erase 3 := fun v hv => Finset.mem_erase.mpr ⟨fun e => h3A (e ▸ hv), hAP hv⟩
        have hAnc' : singletonSepGraph.ancIn (P.erase 3) A = A := by
          apply Finset.Subset.antisymm _ (singletonSepGraph.subset_ancIn hAP')
          intro v hv
          rw [← hAnc]
          rcases singletonSepGraph.mem_ancIn_iff.mp hv with ⟨w, hw, hvP', hpath⟩
          refine singletonSepGraph.mem_ancIn_iff.mpr ⟨w, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hw).1, Finset.erase_subset 3 P (Finset.mem_inter.mp hw).2⟩,
            Finset.erase_subset 3 P hvP',
            Relation.ReflTransGen.mono (fun x y hxy =>
              ⟨Finset.erase_subset 3 P hxy.1, Finset.erase_subset 3 P hxy.2.1, hxy.2.2⟩) _ _ hpath⟩
        exact ssQ_anc_sub012 b (Finset.notMem_erase 3 P) hAP' hAnc' obs
    · exact ssQ_anc_sub012 b h3P hAP hAnc obs

lemma singletonSepModel_isParentLocal (b : Bool) : IsParentLocal (singletonSepModel b) :=
  fun P o₁ o₂ h => ssQ_local b P o₁ o₂ h

/-- **Theorem 1b (Fixed-Domain Singleton-Alphabet `CrossScope` Separation, `1/8 ≠ 3/8`):**
Two strictly positive parent-local `CrossScopeDistrictModel`s on `singletonSepGraph` match both
premises `{P(H, A | do(Z)), P(B)}` while giving target probabilities `1/8` and `3/8` on `(H=0, A=0)`. -/
theorem singletonSep_crossScope_separates :
    ¬ CrossScopeIdentifiableOn singletonSepGraph singletonSepDom singletonSepPrem {1, 2} ∅ := by
  intro hid
  let M₁ := singletonSepModel false
  let M₂ := singletonSepModel true
  have hagree : ∀ p ∈ singletonSepPrem, ∀ obs, csQuery M₁ p.1 p.2 obs = csQuery M₂ p.1 p.2 obs := by
    intro p hp obs
    simp only [singletonSepPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [csQuery_eq_anc M₁ (by decide : Disjoint ({1, 2} : Finset (Fin 4)) {0}),
          csQuery_eq_anc M₂ (by decide : Disjoint ({1, 2} : Finset (Fin 4)) {0})]
      have hanc : singletonSepGraph.ancIn (Finset.univ \ {0}) {1, 2} = {1, 2} := by decide
      simp only [hanc, Finset.sdiff_self, sumOverSet_empty, M₁, M₂, singletonSepModel, ssQ, ssQ3]
      have h3 : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by decide
      have hne : ({1, 2} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
      rw [ite_eq_right h3, ite_eq_right hne, ite_eq_right h3, ite_eq_right hne]
    · unfold csQuery
      have hs : (Finset.univ \ (∅ : Finset (Fin 4))) \ {3} = {0, 1, 2} := by decide
      have hu : Finset.univ \ (∅ : Finset (Fin 4)) = Finset.univ := by decide
      rw [hs, hu]
      have hval : ∀ b : Bool,
          sumOverSet {0, 1, 2} (ssQ b Finset.univ) obs = (1 : ℝ) / 2 := by
        intro b
        have hfac : ∀ o', AgreeOn (Finset.univ \ {0, 1, 2}) o' obs →
            ssQ b Finset.univ o' = ((1 : ℝ) / 2) * ssQ b {0, 1, 2} o' := fun o' _ => by
          have he : (Finset.univ : Finset (Fin 4)).erase 3 = {0, 1, 2} := by decide
          have h3 : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
          simp [ssQ, he, h3]
        rw [sumOverSet_congr hfac, sumOverSet_mul_const_left (fun _ _ => rfl)]
        have hsum1 := (singletonSepModel b).ancMarginal
          (P := {0, 1, 2}) (A := ∅) (Finset.empty_subset _) (by decide) obs
        rw [Finset.sdiff_empty] at hsum1
        have hq0 : (singletonSepModel b).q ∅ obs = 1 := by
          dsimp only [singletonSepModel]; unfold ssQ ssQ3
          rw [ite_eq_right (by decide), ite_eq_right (by decide)]; simp
        change ((1 : ℝ) / 2) * sumOverSet {0, 1, 2} ((singletonSepModel b).q {0, 1, 2}) obs = _
        rw [hsum1, hq0, mul_one]
      exact (hval false).trans (hval true).symm
  let obs₀ : ObsAssign singletonSepDom := fun v =>
    match v with
    | ⟨0, _⟩ => PUnit.unit
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
  have hEq := hid M₁ M₂ (singletonSepModel_isParentLocal false)
    (singletonSepModel_isParentLocal true) hagree obs₀
  have hTval : ∀ b : Bool,
      csQuery (singletonSepModel b) {1, 2} ∅ obs₀ = if b then 3 / 8 else 1 / 8 := by
    intro b
    rw [csQuery_eq_anc (singletonSepModel b) (by decide : Disjoint ({1, 2} : Finset (Fin 4)) ∅)]
    have hanc : singletonSepGraph.ancIn (Finset.univ \ ∅) {1, 2} = {0, 1, 2} := by decide
    have hs : ({0, 1, 2} : Finset (Fin 4)) \ {1, 2} = insert 0 ∅ := by decide
    simp only [hanc, hs]
    rw [sumOverSet_insert (by simp)]
    simp_rw [sumOverSet_empty]
    change ∑ x : singletonSepDom.Dom 0, ssQ b {0, 1, 2} (Function.update obs₀ 0 x) = _
    rw [ssQ_sum_0]
    unfold ssQ ssQ3
    rw [ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left (rfl : obs₀ 1 = obs₀ 2)]
  rw [hTval false, hTval true] at hEq
  norm_num at hEq

end SingletonSeparation

/-! ### Part 2: Multi-Input Coverage Dichotomy for the Connected-Target Class -/

section ConnectedTargetDichotomy

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Exact single-premise coverage condition for a connected target `(X_T, Y_T)`:
some premise `(X, Y) ∈ 𝒟` reports all target outcomes `X_T`, leaves all of
`S := G.ancIn (univ \ Y_T) X_T` random, and fixes every exterior parent `w ∈ paOut G S`. -/
def ConnectedTargetCovered (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V) : Prop :=
  let S := G.ancIn (Finset.univ \ Y_T) X_T
  ∃ p ∈ 𝒟, X_T ⊆ p.1 ∧ S ⊆ Finset.univ \ p.2 ∧ paOut G S ⊆ p.2

/-- Key ancestry equality under coverage: if `S := G.ancIn (univ \ Y_T) X_T` satisfies
`S ⊆ univ \ Y` and `paOut G S ⊆ Y`, then `G.ancIn (univ \ Y) X_T = S`. -/
lemma ancIn_eq_of_covered {G : SemiMarkovianGraph V U} {X_T Y_T Y : Finset V}
    (hXY_T : Disjoint X_T Y_T)
    (hS_sub : G.ancIn (Finset.univ \ Y_T) X_T ⊆ Finset.univ \ Y)
    (hpa_sub : paOut G (G.ancIn (Finset.univ \ Y_T) X_T) ⊆ Y) :
    G.ancIn (Finset.univ \ Y) X_T = G.ancIn (Finset.univ \ Y_T) X_T := by
  set S := G.ancIn (Finset.univ \ Y_T) X_T
  have hXS : X_T ⊆ S := G.subset_ancIn (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY_T hx⟩)
  apply Finset.Subset.antisymm
  · intro v hv
    by_contra hvS
    rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, _, hpath⟩
    have hxS : x ∈ S := hXS (Finset.mem_inter.mp hx).1
    have hex : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a x → a ∉ S →
        ∃ w ∈ Finset.univ \ Y, w ∉ S ∧ ∃ s ∈ S, G.dir w s := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hxS h) ?_
      intro p q hpq _ ih hpS
      by_cases hqS : q ∈ S
      · exact ⟨p, hpq.1, hpS, q, hqS, hpq.2.2⟩
      · exact ih hqS
    rcases hex v hpath hvS with ⟨w, hwP, hwS, s, hsS, hdir⟩
    have hw_pa : w ∈ paOut G S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS, s, hsS, hdir⟩
    exact (Finset.mem_sdiff.mp hwP).2 (hpa_sub hw_pa)
  · intro v hv
    rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, _, hpath⟩
    have hstay : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y_T)) a x →
        (∀ z, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y_T)) z x → z ∈ S) →
        Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a x := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (fun _ => Relation.ReflTransGen.refl) ?_
      intro p q hpq hqx ih hmem
      have hpS : p ∈ S := hmem p (Relation.ReflTransGen.head hpq hqx)
      have hqS : q ∈ S := hmem q hqx
      exact Relation.ReflTransGen.head ⟨hS_sub hpS, hS_sub hqS, hpq.2.2⟩ (ih hmem)
    refine G.mem_ancIn_iff.mpr ⟨x, Finset.mem_inter.mpr
      ⟨(Finset.mem_inter.mp hx).1, hS_sub (hXS (Finset.mem_inter.mp hx).1)⟩, hS_sub hv,
      hstay v hpath (fun z hz => G.mem_ancIn_iff.mpr ⟨x, hx, ?_, hz⟩)⟩
    rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨_, h1, _⟩
    · exact (Finset.mem_inter.mp hx).2
    · exact h1.1

/-- **Sufficiency (`GeneralTNGenInv`):** Coverage derives `(X_T, Y_T)` using ONLY
`input`, `r1`, `canon_down`, and `canon_up`. -/
theorem connectedTarget_GeneralTNGenInv_of_covered {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY_T : Disjoint X_T Y_T)
    (hCov : ConnectedTargetCovered G 𝒟 X_T Y_T) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T := by
  rcases hCov with ⟨⟨X, Y⟩, hp, hXT_X, hS_sub, hpa_sub⟩
  have hXY : Disjoint X Y := hDisjD (X, Y) hp
  have hXP : X ⊆ Finset.univ \ Y := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩
  have hXT_PT : X_T ⊆ Finset.univ \ Y_T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY_T hx⟩
  have h1 : GeneralTNGenInvDerivable G 𝒟 X (Finset.univ \ Y) :=
    GeneralTNGenInvDerivable.input hp hXY
  have h2 : GeneralTNGenInvDerivable G 𝒟 X_T (Finset.univ \ Y) :=
    GeneralTNGenInvDerivable.r1 hXP hXT_X h1
  have h3 : GeneralTNGenInvDerivable G 𝒟 X_T (G.ancIn (Finset.univ \ Y) X_T) :=
    GeneralTNGenInvDerivable.canon_down (hXT_X.trans hXP) h2
  rw [ancIn_eq_of_covered hXY_T hS_sub hpa_sub] at h3
  exact GeneralTNGenInvDerivable.canon_up hXT_PT h3

/-- **Sufficiency (`CrossScopeIdentifiable`):** Coverage implies `CrossScopeIdentifiable` on EVERY
finite domain `D` (even with singleton alphabets). -/
theorem connectedTarget_CrossScope_of_covered {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY_T : Disjoint X_T Y_T)
    (hCov : ConnectedTargetCovered G 𝒟 X_T Y_T) :
    CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  rcases hCov with ⟨⟨X, Y⟩, hp, hXT_X, hS_sub, hpa_sub⟩
  have hXY : Disjoint X Y := hDisjD (X, Y) hp
  have hAncEq := ancIn_eq_of_covered hXY_T hS_sub hpa_sub
  intro D M₁ M₂ _ _ heq obs
  have hRel : ∀ (M : CrossScopeDistrictModel G D),
      csQuery M X_T Y_T obs = sumOverSet (X \ X_T) (csQuery M X Y) obs := by
    intro M
    rw [csQuery_marginalize M hXY hXT_X obs,
        csQuery_eq_anc M hXY_T obs,
        csQuery_eq_anc M (Disjoint.mono_left hXT_X hXY) obs,
        hAncEq]
  rw [hRel M₁, hRel M₂]
  exact sumOverSet_congr (fun o _ => heq (X, Y) hp o)

/-! #### Necessity Construction (Fixed-Domain `|D_v| ≥ 2` Multi-Branch Walsh-Parity Twin) -/

private def chi2 (b : Bool) : ℝ := if b then -1 else 1

private lemma chi2_sq (b : Bool) : chi2 b * chi2 b = 1 := by cases b <;> simp [chi2]

private lemma sum_chi2 : ∑ b : Bool, chi2 b = 0 := by simp [chi2]

private lemma abs_chi2 (b : Bool) : |chi2 b| = 1 := by cases b <;> simp [chi2]

/-- Directed distance bound helper: in an acyclic graph, every vertex `v ∈ G.ancIn P X \ X`
has a directed child `c ∈ G.ancIn P X` whose set of reachable ancestors strictly shrinks,
giving a well-defined `nextNode : V → V` with `∀ v ∈ S \ X_T, nextNode v ∈ S ∧ G.dir v (nextNode v)`. -/
private lemma exists_child_in_ancIn {G : SemiMarkovianGraph V U} {P X : Finset V}
    {v : V} (hv : v ∈ G.ancIn P X) (hvX : v ∉ X) :
    ∃ c ∈ G.ancIn P X, G.dir v c := by
  rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, _, hpath⟩
  rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, hvc, hcx⟩
  · exact absurd (Finset.mem_inter.mp hx).1 hvX
  · exact ⟨c, G.mem_ancIn_iff.mpr ⟨x, hx, hvc.2.1, hcx⟩, hvc.2.2⟩

/-- Multi-branch Walsh expectation over `E = G.uIn S` (which connects `S`):
given branch labels `β : Type` (finite) and independent uniform bits `z : E → β → Bool`,
for any subset `A ⊆ S` and choice map `m : V → β`, the product over `v ∈ A` of
`∏ e ∈ E touching v, chi2 (z e (m v))` averages to `1` if `A = ∅` OR (`A = S` and `m` is
constant on `S`), and `0` otherwise! -/
private lemma multiBranch_walsh_expectation {G : SemiMarkovianGraph V U} {S : Finset V}
    {β : Type} [Fintype β] [DecidableEq β]
    (hS : G.IsSingleCComp S) {A : Finset V} (hAS : A ⊆ S) (m : V → β) :
    (∑ z : {u : U // u ∈ G.uIn S} → β → Bool,
      (∏ v ∈ A, ∏ e : {u : U // u ∈ G.uIn S},
        if G.uHasChild e.1 v then chi2 (z e (m v)) else 1) *
      (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (β → Bool)))) =
    if A = ∅ ∨ (A = S ∧ ∀ x ∈ S, ∀ y ∈ S, m x = m y) then 1 else 0 := by
  set E := {u : U // u ∈ G.uIn S}
  have hE_sub : ∀ e : E, G.uChild₁ e.1 ∈ S ∧ G.uChild₂ e.1 ∈ S := fun e => by
    have hm := Finset.mem_filter.mp e.2
    exact hm.2
  have hE_conn : ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (G.edgeAdj (G.uIn S) S) x y :=
    (G.isConnectedBy_uIn_of_isSingleCComp hS)
  -- Swap product over `v ∈ A` and `e : E`, then split by `b : β`!
  have hswap : ∀ z : E → β → Bool,
      (∏ v ∈ A, ∏ e : E, if G.uHasChild e.1 v then chi2 (z e (m v)) else 1) =
      ∏ e : E, ∏ b : β,
        if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
           ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
        then chi2 (z e b) else 1 := by
    intro z
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl; intro e _
    have hne : G.uChild₁ e.1 ≠ G.uChild₂ e.1 := G.uChild_ne e.1
    have hpair : (∏ v ∈ A, if G.uHasChild e.1 v then chi2 (z e (m v)) else 1) =
        (if G.uChild₁ e.1 ∈ A then chi2 (z e (m (G.uChild₁ e.1))) else 1) *
        (if G.uChild₂ e.1 ∈ A then chi2 (z e (m (G.uChild₂ e.1))) else 1) := by
      have hsub : A.filter (fun v => G.uHasChild e.1 v) =
          ({G.uChild₁ e.1, G.uChild₂ e.1} : Finset V).filter (fun v => v ∈ A) := by
        ext v; simp only [Finset.mem_filter, SemiMarkovianGraph.uHasChild, Finset.mem_insert,
          Finset.mem_singleton, eq_comm]; tauto
      rw [← Finset.prod_filter, hsub, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : G.uChild₁ e.1 ∈ A <;> by_cases h2 : G.uChild₂ e.1 ∈ A <;> simp [h1, h2, hne]
    rw [hpair]
    by_cases h1 : G.uChild₁ e.1 ∈ A <;> by_cases h2 : G.uChild₂ e.1 ∈ A
    · simp only [h1, h2, true_and, ↓reduceIte]
      by_cases hm : m (G.uChild₁ e.1) = m (G.uChild₂ e.1)
      · rw [hm, chi2_sq]
        symm
        apply Finset.prod_eq_one; intro b _
        rw [ite_eq_right (by tauto)]
      · have hprod : (∏ b : β,
            if (m (G.uChild₁ e.1) = b) ↔ ¬ (m (G.uChild₂ e.1) = b) then chi2 (z e b) else 1) =
            ∏ b ∈ ({m (G.uChild₁ e.1), m (G.uChild₂ e.1)} : Finset β), chi2 (z e b) := by
          rw [← Finset.prod_filter]
          congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro h; by_cases hb1 : m (G.uChild₁ e.1) = b
            · exact Or.inl hb1.symm
            · exact Or.inr (by tauto)
          · rintro (rfl | rfl)
            · simp [Ne.symm hm]
            · simp [hm]
        rw [hprod, Finset.prod_pair hm]
    · simp only [h1, h2, true_and, false_and, not_false_eq_true, iff_true, ↓reduceIte, mul_one]
      rw [Finset.prod_eq_single (m (G.uChild₁ e.1))]
      · simp
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h1, h2, false_and, true_and, false_iff, not_not, ↓reduceIte, one_mul]
      rw [Finset.prod_eq_single (m (G.uChild₂ e.1))]
      · simp
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [h1, h2, false_and, not_false_eq_true, false_iff, not_true_eq_false, ↓reduceIte, mul_one]
      exact Finset.prod_const_one.symm
  have hrew : ∀ z : E → β → Bool,
      (∏ v ∈ A, ∏ e : E, if G.uHasChild e.1 v then chi2 (z e (m v)) else 1) *
        (∏ e : E, ((1 : ℝ) / Fintype.card (β → Bool))) =
      ∏ e : E, ∏ b : β,
        (if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
             ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
         then chi2 (z e b) else 1) * ((1 : ℝ) / 2) := by
    intro z
    rw [hswap z]
    have hcard_fn : ((1 : ℝ) / Fintype.card (β → Bool)) =
        ∏ _b : β, ((1 : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Nat.cast_pow, Nat.cast_ofNat, one_div, one_div, inv_pow]
    rw [hcard_fn]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro e _
    rw [← Finset.prod_mul_distrib]
  have hsum_eq : (∑ z : E → β → Bool,
      (∏ v ∈ A, ∏ e : E, if G.uHasChild e.1 v then chi2 (z e (m v)) else 1) *
        (∏ e : E, ((1 : ℝ) / Fintype.card (β → Bool)))) =
      ∑ z : E → β → Bool, ∏ e : E, ∏ b : β,
        (if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
             ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
         then chi2 (z e b) else 1) * ((1 : ℝ) / 2) :=
    Finset.sum_congr rfl (fun z _ => hrew z)
  rw [hsum_eq]
  rw [← Fintype.prod_sum (fun (e : E) (f : β → Bool) =>
    ∏ b : β, (if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
                 ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
              then chi2 (f b) else 1) * ((1 : ℝ) / 2))]
  have hfac : ∀ e : E,
      (∑ f : β → Bool, ∏ b : β,
        (if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
            ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
         then chi2 (f b) else 1) * ((1 : ℝ) / 2)) =
      if (G.uChild₁ e.1 ∈ A ↔ G.uChild₂ e.1 ∈ A) ∧
         (G.uChild₁ e.1 ∈ A → m (G.uChild₁ e.1) = m (G.uChild₂ e.1))
      then 1 else 0 := by
    intro e
    rw [← Fintype.prod_sum (fun (b : β) (val : Bool) =>
      (if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
          ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
       then chi2 val else 1) * ((1 : ℝ) / 2))]
    have hinner : ∀ b : β,
        (∑ val : Bool,
          (if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
              ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
           then chi2 val else 1) * ((1 : ℝ) / 2)) =
        if (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
           (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
        then 1 else 0 := by
      intro b
      by_cases h : (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
                   (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)
      · have hnot : ¬ ((G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
                       ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)) := by tauto
        rw [ite_eq_left h]
        simp only [hnot, ↓reduceIte, one_mul, Fintype.sum_bool]; norm_num
      · have hpos : (G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
                    ¬ (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b) := by tauto
        rw [ite_eq_right h]
        simp only [hpos, ↓reduceIte, Fintype.sum_bool, chi2, Bool.false_eq_true]; ring
    simp_rw [hinner]
    by_cases hgood : (G.uChild₁ e.1 ∈ A ↔ G.uChild₂ e.1 ∈ A) ∧
        (G.uChild₁ e.1 ∈ A → m (G.uChild₁ e.1) = m (G.uChild₂ e.1))
    · rw [ite_eq_left hgood]
      apply Finset.prod_eq_one; intro b _
      rw [ite_eq_left]; constructor
      · rintro ⟨h1, rfl⟩; exact ⟨hgood.1.mp h1, (hgood.2 h1).symm⟩
      · rintro ⟨h2, rfl⟩; exact ⟨hgood.1.mpr h2, hgood.2 (hgood.1.mpr h2)⟩
    · rw [ite_eq_right hgood]
      have hex : ∃ b : β, ¬ ((G.uChild₁ e.1 ∈ A ∧ m (G.uChild₁ e.1) = b) ↔
                             (G.uChild₂ e.1 ∈ A ∧ m (G.uChild₂ e.1) = b)) := by
        by_contra hall; push Not at hall
        apply hgood
        constructor
        · constructor
          · intro h1; exact ((hall (m (G.uChild₁ e.1))).mp ⟨h1, rfl⟩).1
          · intro h2; exact ((hall (m (G.uChild₂ e.1))).mpr ⟨h2, rfl⟩).1
        · intro h1; exact ((hall (m (G.uChild₁ e.1))).mp ⟨h1, rfl⟩).2.symm
      rcases hex with ⟨b₀, hb₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
  simp_rw [hfac]
  by_cases hcond : A = ∅ ∨ (A = S ∧ ∀ x ∈ S, ∀ y ∈ S, m x = m y)
  · rw [ite_eq_left hcond]
    apply Finset.prod_eq_one; intro e _
    rw [ite_eq_left]
    rcases hcond with rfl | ⟨rfl, hconst⟩
    · simp
    · exact ⟨⟨fun _ => (hE_sub e).2, fun _ => (hE_sub e).1⟩,
        fun h1 => hconst _ h1 _ (hE_sub e).2⟩
  · rw [ite_eq_right hcond]
    -- Because `G.uIn S` connects `S`, some edge `e : E` must witness failure of the condition!
    have hex_e : ∃ e : E, ¬ ((G.uChild₁ e.1 ∈ A ↔ G.uChild₂ e.1 ∈ A) ∧
        (G.uChild₁ e.1 ∈ A → m (G.uChild₁ e.1) = m (G.uChild₂ e.1))) := by
      by_contra hall; push Not at hall
      have hstep : ∀ x y, G.edgeAdj (G.uIn S) S x y →
          (x ∈ A ↔ y ∈ A) ∧ (x ∈ A → m x = m y) := by
        intro x y hxy
        rcases hxy with ⟨_, _, u, huE, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hall ⟨u, huE⟩
        · have h := hall ⟨u, huE⟩
          exact ⟨h.1.symm, fun hy => (h.2 (h.1.mpr hy)).symm⟩
      have hpath : ∀ x y, Relation.ReflTransGen (G.edgeAdj (G.uIn S) S) x y →
          (x ∈ A ↔ y ∈ A) ∧ (x ∈ A → m x = m y) := by
        intro x y hp
        induction hp with
        | refl => exact ⟨Iff.rfl, fun _ => rfl⟩
        | @tail a b _ hab ih =>
          have h := hstep a b hab
          exact ⟨ih.1.trans h.1, fun hx => (ih.2 hx).trans (h.2 (ih.1.mp hx))⟩
      by_cases hAne : A.Nonempty
      · rcases hAne with ⟨a₀, ha₀⟩
        have hAS_eq : A = S := Finset.Subset.antisymm hAS (fun y hy =>
          (hpath a₀ y (hE_conn a₀ (hAS ha₀) y hy)).1.mp ha₀)
        have hconst : ∀ x ∈ S, ∀ y ∈ S, m x = m y := fun x hx y hy =>
          (hpath x y (hE_conn x hx y hy)).2 (hAS_eq ▸ hx)
        exact hcond (Or.inr ⟨hAS_eq, hconst⟩)
      · exact hcond (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hAne))
    rcases hex_e with ⟨e₀, he₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ e₀) (ite_eq_right he₀)

set_option maxHeartbeats 800000 in
/-- **Fixed-Domain Necessity (`|D_v| ≥ 2`) for the Connected-Target Class:**
If `S := G.ancIn (univ \ Y_T) X_T` is bidirected-connected, every `w ∈ paOut G S` is
bidirected-adjacent to `S`, and `¬ ConnectedTargetCovered G 𝒟 X_T Y_T`, then on ANY finite
domain `D` with `∀ v, 2 ≤ Fintype.card (D.Dom v)` there exist strictly positive SEMs
`M₁, M₂ : CausalModel G D` matching EVERY premise in `𝒟` and separating `(X_T, Y_T)`. -/
theorem connectedTarget_not_PGIdentifiableOn_of_not_covered
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hXY_T : Disjoint X_T Y_T) (_hX_ne : X_T.Nonempty)
    (hS_conn : G.IsSingleCComp (G.ancIn (Finset.univ \ Y_T) X_T))
    (hPa_bi : ∀ w ∈ paOut G (G.ancIn (Finset.univ \ Y_T) X_T),
      ∃ s ∈ G.ancIn (Finset.univ \ Y_T) X_T, HasBiEdge G w s)
    (hCard : ∀ v : V, 2 ≤ Fintype.card (D.Dom v))
    (hNoCov : ¬ ConnectedTargetCovered G 𝒟 X_T Y_T) :
    ¬ PGIdentifiableOn G D 𝒟 X_T Y_T := by
  classical
  set S : Finset V := G.ancIn (Finset.univ \ Y_T) X_T
  set E : Finset V := paOut G S
  have hXS : X_T ⊆ S := G.subset_ancIn (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY_T hx⟩)
  have hE_disj_S : Disjoint E S := by
    rw [Finset.disjoint_left]; intro w hw
    exact (Finset.mem_filter.mp hw).2.1
  have hE_sub_YT : E ⊆ Y_T := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwS, s, hsS, hws⟩
    by_contra hwYT
    have hwP : w ∈ Finset.univ \ Y_T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwYT⟩
    exact hwS (G.ancIn_closed hwP hsS hws)
  -- Pick two distinct states `a₀ v ≠ a₁ v` in `D.Dom v`, giving centered contrast `c v` with
  -- `∑ c v = 0`, `|c v| ≤ 1`, `c v (a₀ v) = 1`, `∑ (c v)^2 = 2`.
  have hexPair : ∀ v : V, ∃ p : D.Dom v × D.Dom v, p.1 ≠ p.2 := fun v => by
    have h1 : 1 < Fintype.card (D.Dom v) := lt_of_lt_of_le (by norm_num) (hCard v)
    rcases Fintype.exists_pair_of_one_lt_card h1 with ⟨x, y, hxy⟩
    exact ⟨(x, y), hxy⟩
  let a₀ : ∀ v : V, D.Dom v := fun v => (Classical.choose (hexPair v)).1
  let a₁ : ∀ v : V, D.Dom v := fun v => (Classical.choose (hexPair v)).2
  have ha_ne : ∀ v : V, a₀ v ≠ a₁ v := fun v => Classical.choose_spec (hexPair v)
  let c : ∀ v : V, D.Dom v → ℝ := fun v x =>
    if x = a₀ v then 1 else if x = a₁ v then -1 else 0
  have hc_sum : ∀ v : V, ∑ x : D.Dom v, c v x = 0 := fun v => by
    have hsub : ∀ x : D.Dom v, x ∉ ({a₀ v, a₁ v} : Finset (D.Dom v)) → c v x = 0 := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [c, hx.1, hx.2]
    rw [← Finset.sum_subset (Finset.subset_univ {a₀ v, a₁ v}) (fun x _ hx => hsub x hx),
        Finset.sum_pair (ha_ne v)]
    simp [c, (ha_ne v).symm]
  have hc_abs : ∀ v x, |c v x| ≤ 1 := fun v x => by
    dsimp only [c]; split_ifs <;> norm_num
  have hc_sq_sum : ∀ v : V, ∑ x : D.Dom v, c v x * c v x = 2 := fun v => by
    have hsub : ∀ x : D.Dom v, x ∉ ({a₀ v, a₁ v} : Finset (D.Dom v)) →
        c v x * c v x = 0 := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [c, hx.1, hx.2]
    rw [← Finset.sum_subset (Finset.subset_univ {a₀ v, a₁ v}) (fun x _ hx => hsub x hx),
        Finset.sum_pair (ha_ne v)]
    simp [c, (ha_ne v).symm]; norm_num
  have hc_a0 : ∀ v : V, c v (a₀ v) = 1 := fun v => by simp [c]
  -- Pick `nextNode v ∈ S` with `G.dir v (nextNode v)` for each `v ∈ S \ X_T`.
  let nextNode : ∀ v : {v : V // v ∈ S \ X_T}, V := fun v =>
    Classical.choose (exists_child_in_ancIn (Finset.mem_sdiff.mp v.2).1 (Finset.mem_sdiff.mp v.2).2)
  have hnext_mem : ∀ v : {v : V // v ∈ S \ X_T}, nextNode v ∈ S := fun v =>
    (Classical.choose_spec
      (exists_child_in_ancIn (Finset.mem_sdiff.mp v.2).1 (Finset.mem_sdiff.mp v.2).2)).1
  have hnext_dir : ∀ v : {v : V // v ∈ S \ X_T}, G.dir v.1 (nextNode v) := fun v =>
    (Classical.choose_spec
      (exists_child_in_ancIn (Finset.mem_sdiff.mp v.2).1 (Finset.mem_sdiff.mp v.2).2)).2
  -- For each `w ∈ E`, pick directed target `tE w ∈ S` (`G.dir w (tE w)`) and
  -- bidirected partner `sE w ∈ S` + edge `uE w : U` connecting `w` and `sE w`.
  have hex_tE : ∀ w : {w : V // w ∈ E}, ∃ s ∈ S, G.dir w.1 s := fun w =>
    (Finset.mem_filter.mp w.2).2.2
  let tE : {w : V // w ∈ E} → V := fun w => Classical.choose (hex_tE w)
  have htE_mem : ∀ w, tE w ∈ S := fun w => (Classical.choose_spec (hex_tE w)).1
  have htE_dir : ∀ w, G.dir w.1 (tE w) := fun w => (Classical.choose_spec (hex_tE w)).2
  have hex_uE : ∀ w : {w : V // w ∈ E}, ∃ p : V × U, p.1 ∈ S ∧
      ((G.uChild₁ p.2 = w.1 ∧ G.uChild₂ p.2 = p.1) ∨
       (G.uChild₁ p.2 = p.1 ∧ G.uChild₂ p.2 = w.1)) := fun w => by
    rcases hPa_bi w.1 w.2 with ⟨s, hsS, u, hu⟩
    exact ⟨(s, u), hsS, hu⟩
  let sE : {w : V // w ∈ E} → V := fun w => (Classical.choose (hex_uE w)).1
  let uE : {w : V // w ∈ E} → U := fun w => (Classical.choose (hex_uE w)).2
  have hsE_mem : ∀ w, sE w ∈ S := fun w => (Classical.choose_spec (hex_uE w)).1
  have huE_ends : ∀ w, (G.uChild₁ (uE w) = w.1 ∧ G.uChild₂ (uE w) = sE w) ∨
      (G.uChild₁ (uE w) = sE w ∧ G.uChild₂ (uE w) = w.1) := fun w =>
    (Classical.choose_spec (hex_uE w)).2
  have huE_has_w : ∀ w, G.uHasChild (uE w) w.1 := fun w => by
    rcases huE_ends w with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have huE_has_s : ∀ w, G.uHasChild (uE w) (sE w) := fun w => by
    rcases huE_ends w with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Or.inr h2
    · exact Or.inl h1
  -- Crucial disjointness: `uE w ∉ G.uIn S`, and `uE` is injective on `E`!
  have huE_not_uIn : ∀ w, uE w ∉ G.uIn S := fun w hm => by
    have hboth := (Finset.mem_filter.mp hm).2
    have hwS : w.1 ∉ S := (Finset.mem_filter.mp w.2).2.1
    rcases huE_ends w with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hwS (h1 ▸ hboth.1)
    · exact hwS (h2 ▸ hboth.2)
  have huE_inj : Function.Injective uE := by
    intro w₁ w₂ heq
    have hw1S : w₁.1 ∉ S := (Finset.mem_filter.mp w₁.2).2.1
    have hw2S : w₂.1 ∉ S := (Finset.mem_filter.mp w₂.2).2.1
    have h1 := huE_ends w₁
    have h2 := huE_ends w₂
    rw [heq] at h1
    rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
    · exact Subtype.ext (a1.symm.trans a2)
    · exact absurd (a1.symm.trans a2 ▸ hsE_mem w₂) hw1S
    · exact absurd (b1.symm.trans b2 ▸ hsE_mem w₂) hw1S
    · exact Subtype.ext (b1.symm.trans b2)
  -- Latent domains:
  -- * for `u ∈ G.uIn S`: `({w // w ∈ E} → Bool) → Bool` (one bit per branch `m : E → Bool`),
  -- * for `u = uE w`: `Bool` (single bit `b_{u_w}`),
  -- * for all other `u`: `PUnit`.
  let Branch := {w : V // w ∈ E} → Bool
  let DomU₂ : U → Type := fun u =>
    if u ∈ G.uIn S then (Branch → Bool)
    else if ∃ w, uE w = u then Bool
    else PUnit
  have hDomU₂_fin : ∀ u, Fintype (DomU₂ u) := fun u => by
    dsimp only [DomU₂]; split_ifs <;> exact inferInstance
  have hDomU₂_dec : ∀ u, DecidableEq (DomU₂ u) := fun u => by
    dsimp only [DomU₂]; split_ifs <;> exact inferInstance
  have hDomU₂_ne : ∀ u, Nonempty (DomU₂ u) := fun u => by
    dsimp only [DomU₂]; split_ifs <;> exact inferInstance
  -- Extract typed bit from `lat : ∀ u, DomU₂ u`
  let bitS (lat : ∀ u, DomU₂ u) (e : {u : U // u ∈ G.uIn S}) (m : Branch) : Bool :=
    (cast (by simp [DomU₂, e.2] : DomU₂ e.1 = (Branch → Bool)) (lat e.1)) m
  let bitE (lat : ∀ u, DomU₂ u) (w : {w : V // w ∈ E}) : Bool :=
    cast (by
      dsimp only [DomU₂]
      rw [ite_eq_right (huE_not_uIn w), ite_eq_left ⟨w, rfl⟩] : DomU₂ (uE w) = Bool)
      (lat (uE w))
  -- Branch factor `g m v o lat` for `v ∈ S`:
  let g (m : Branch) (v : V) (o : ObsAssign D) (lat : ∀ u, DomU₂ u) : ℝ :=
    c v (o v) *
    (∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o u.1) else 1) *
    (∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o w.1) else 1) *
    (∏ w : {w : V // w ∈ E}, if m w = true ∧ sE w = v then (-2) * chi2 (bitE lat w) else 1)
  have hg_abs : ∀ m v o lat, |g m v o lat| ≤ (2 : ℝ) ^ E.card := by
    intro m v o lat
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod, Finset.abs_prod]
    have h1 : |c v (o v)| ≤ 1 := hc_abs v (o v)
    have h2 : (∏ u : {u : V // u ∈ S \ X_T}, |if nextNode u = v then c u.1 (o u.1) else 1|) ≤ 1 := by
      calc _ ≤ ∏ _u : {u : V // u ∈ S \ X_T}, (1 : ℝ) :=
            prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) (fun u _ => by
              split_ifs
              · exact hc_abs u.1 (o u.1)
              · norm_num)
        _ = 1 := Finset.prod_const_one
    have h3 : (∏ w : {w : V // w ∈ E}, |if m w = false ∧ tE w = v then c w.1 (o w.1) else 1|) ≤ 1 := by
      calc _ ≤ ∏ _w : {w : V // w ∈ E}, (1 : ℝ) :=
            prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) (fun w _ => by
              split_ifs
              · exact hc_abs w.1 (o w.1)
              · norm_num)
        _ = 1 := Finset.prod_const_one
    have h4 : (∏ w : {w : V // w ∈ E},
        |if m w = true ∧ sE w = v then (-2 : ℝ) * chi2 (bitE lat w) else 1|) ≤ (2 : ℝ) ^ E.card := by
      calc (∏ w : {w : V // w ∈ E},
            |if m w = true ∧ sE w = v then (-2 : ℝ) * chi2 (bitE lat w) else 1|)
          ≤ ∏ _w : {w : V // w ∈ E}, (2 : ℝ) :=
            prod_le_prod_nonneg _ _ _ (fun _ _ => abs_nonneg _) (fun w _ => by
              split_ifs
              · rw [abs_mul, abs_chi2]; norm_num
              · norm_num)
        _ = (2 : ℝ) ^ E.card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    have h123 : |c v (o v)| *
        (∏ u : {u : V // u ∈ S \ X_T}, |if nextNode u = v then c u.1 (o u.1) else 1|) *
        (∏ w : {w : V // w ∈ E}, |if m w = false ∧ tE w = v then c w.1 (o w.1) else 1|) ≤ 1 := by
      have h12 : |c v (o v)| *
          (∏ u : {u : V // u ∈ S \ X_T}, |if nextNode u = v then c u.1 (o u.1) else 1|) ≤ 1 :=
        (mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one).trans (by norm_num)
      exact (mul_le_mul h12 h3 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one).trans (by norm_num)
    calc _ ≤ 1 * (2 : ℝ) ^ E.card :=
          mul_le_mul h123 h4 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one
      _ = (2 : ℝ) ^ E.card := one_mul _
  -- Perturbation term `Δ v o lat` at `v ∈ S`:
  let Δ (v : V) (o : ObsAssign D) (lat : ∀ u, DomU₂ u) : ℝ :=
    ∑ m : Branch,
      (∏ e : {u : U // u ∈ G.uIn S}, if G.uHasChild e.1 v then chi2 (bitS lat e m) else 1) *
      g m v o lat
  have hΔ_abs : ∀ v o lat, |Δ v o lat| ≤ (4 : ℝ) ^ E.card := by
    intro v o lat
    dsimp only [Δ]
    calc |∑ m : Branch, _|
        ≤ ∑ m : Branch, |(∏ e : {u : U // u ∈ G.uIn S},
            if G.uHasChild e.1 v then chi2 (bitS lat e m) else 1) * g m v o lat| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Branch, (2 : ℝ) ^ E.card := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul, Finset.abs_prod]
          have hp1 : (∏ e : {u : U // u ∈ G.uIn S},
              |if G.uHasChild e.1 v then chi2 (bitS lat e m) else 1|) = 1 :=
            Finset.prod_eq_one (fun e _ => by split_ifs <;> simp [abs_chi2])
          rw [hp1, one_mul]; exact hg_abs m v o lat
      _ = (2 : ℝ) ^ E.card * (2 : ℝ) ^ E.card := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcB : (Fintype.card Branch : ℝ) = (2 : ℝ) ^ E.card := by
            simp [Branch, Fintype.card_bool]
          rw [hcB]
      _ = (4 : ℝ) ^ E.card := by rw [← mul_pow]; norm_num
  -- Uniform scaling `ε > 0` keeping `1/|D_v| + ε * Δ v > 0` everywhere!
  let maxCard : ℝ := (∑ v : V, (Fintype.card (D.Dom v) : ℝ)) + 1
  have hmax_pos : 0 < maxCard := by
    have : 0 ≤ ∑ v : V, (Fintype.card (D.Dom v) : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp only [maxCard]; linarith
  have hcard_le_max : ∀ v : V, (Fintype.card (D.Dom v) : ℝ) < maxCard := fun v => by
    have hle : (Fintype.card (D.Dom v) : ℝ) ≤ ∑ x : V, (Fintype.card (D.Dom x) : ℝ) :=
      Finset.single_le_sum (f := fun x : V => (Fintype.card (D.Dom x) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ v)
    dsimp only [maxCard]; linarith
  let ε : ℝ := 1 / (2 * maxCard * ((4 : ℝ) ^ E.card + 1))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_bound : ∀ v o lat, |ε * Δ v o lat| < 1 / (Fintype.card (D.Dom v) : ℝ) := by
    intro v o lat
    have hcpos : (0 : ℝ) < Fintype.card (D.Dom v) := Nat.cast_pos.mpr Fintype.card_pos
    rw [abs_mul, abs_of_pos hε_pos]
    have h1 : |Δ v o lat| < (4 : ℝ) ^ E.card + 1 := by linarith [hΔ_abs v o lat]
    calc ε * |Δ v o lat| < ε * ((4 : ℝ) ^ E.card + 1) := mul_lt_mul_of_pos_left h1 hε_pos
      _ = 1 / (2 * maxCard) := by dsimp only [ε]; field_simp
      _ < 1 / (Fintype.card (D.Dom v) : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hcpos, one_mul, one_mul]
        linarith [hcard_le_max v]
  -- Define `M₁` (pure independent uniform) and `M₂` (perturbed on `S` and `E`)!
  let M₁ : CausalModel G D :=
    { DomU := fun _ => PUnit
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => inferInstance
      pU := fun _ _ => 1
      pU_nonneg := fun _ _ => zero_le_one
      pU_sum_one := fun _ => by simp
      pV := fun v _ _ => 1 / (Fintype.card (D.Dom v) : ℝ)
      pV_nonneg := fun v _ _ => by positivity
      pV_local := fun _ _ _ _ _ _ _ _ => rfl
      pV_sum_one := fun v _ _ => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (D.Dom v) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne] }
  have hpos₁ : M₁.IsPositive := isPositive_of_pos (fun _ _ => zero_lt_one) (fun v _ _ => by
    have : (0 : ℝ) < Fintype.card (D.Dom v) := Nat.cast_pos.mpr Fintype.card_pos
    dsimp only [M₁]; positivity)
  have hM₁_Q : ∀ P o, M₁.Q P o = ∏ v ∈ P, (1 / (Fintype.card (D.Dom v) : ℝ)) := by
    intro P o
    exact Q_of_pUnit M₁ (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl) P o
  -- Build `M₂`!
  let pV₂ (v : V) (o : ObsAssign D) (lat : ∀ u, DomU₂ u) : ℝ :=
    if v ∈ S then 1 / (Fintype.card (D.Dom v) : ℝ) + ε * Δ v o lat
    else if hv : v ∈ E then
      1 / (Fintype.card (D.Dom v) : ℝ) +
        (1 / (2 * (Fintype.card (D.Dom v) : ℝ))) * chi2 (bitE lat ⟨v, hv⟩) * c v (o v)
    else 1 / (Fintype.card (D.Dom v) : ℝ)
  have hpV₂_pos : ∀ v o lat, 0 < pV₂ v o lat := by
    intro v o lat
    have hcpos : (0 : ℝ) < Fintype.card (D.Dom v) := Nat.cast_pos.mpr Fintype.card_pos
    dsimp only [pV₂]
    split_ifs with hvS hvE
    · linarith [(abs_lt.mp (hε_bound v o lat)).1]
    · have habs : |(1 / (2 * (Fintype.card (D.Dom v) : ℝ))) * chi2 (bitE lat ⟨v, hvE⟩) *
          c v (o v)| ≤ 1 / (2 * (Fintype.card (D.Dom v) : ℝ)) := by
        rw [abs_mul, abs_mul, abs_chi2, mul_one, abs_of_pos (by positivity)]
        calc (1 / (2 * (Fintype.card (D.Dom v) : ℝ))) * |c v (o v)|
            ≤ (1 / (2 * (Fintype.card (D.Dom v) : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left (hc_abs v (o v)) (by positivity)
          _ = 1 / (2 * (Fintype.card (D.Dom v) : ℝ)) := mul_one _
      have hlt : 1 / (2 * (Fintype.card (D.Dom v) : ℝ)) < 1 / (Fintype.card (D.Dom v) : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hcpos]; linarith
      linarith [(abs_le.mp habs).1]
    · positivity
  have hg_local : ∀ m v o₁ o₂ l₁ l₂, o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) →
      (∀ u, G.uHasChild u v → l₁ u = l₂ u) → g m v o₁ l₁ = g m v o₂ l₂ := by
    intro m v o₁ o₂ l₁ l₂ hv hdir hlat
    dsimp only [g]
    have hp1 : (∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o₁ u.1) else 1) =
        ∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o₂ u.1) else 1 := by
      apply Finset.prod_congr rfl; intro u _
      split_ifs with heq
      · rw [hdir u.1 (heq ▸ hnext_dir u)]
      · rfl
    have hp2 : (∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o₁ w.1) else 1) =
        ∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o₂ w.1) else 1 := by
      apply Finset.prod_congr rfl; intro w _
      split_ifs with hcond
      · rw [hdir w.1 (hcond.2 ▸ htE_dir w)]
      · rfl
    have hp3 : (∏ w : {w : V // w ∈ E}, if m w = true ∧ sE w = v then (-2 : ℝ) * chi2 (bitE l₁ w) else 1) =
        ∏ w : {w : V // w ∈ E}, if m w = true ∧ sE w = v then (-2 : ℝ) * chi2 (bitE l₂ w) else 1 := by
      apply Finset.prod_congr rfl; intro w _
      split_ifs with hcond
      · have hl := hlat (uE w) (hcond.2 ▸ huE_has_s w)
        dsimp only [bitE]; rw [hl]
      · rfl
    rw [hv, hp1, hp2, hp3]
  have hpV₂_local : ∀ v o₁ o₂ l₁ l₂, o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) →
      (∀ u, G.uHasChild u v → l₁ u = l₂ u) → pV₂ v o₁ l₁ = pV₂ v o₂ l₂ := by
    intro v o₁ o₂ l₁ l₂ hv hdir hlat
    dsimp only [pV₂]
    by_cases hvS : v ∈ S
    · rw [ite_eq_left hvS, ite_eq_left hvS]
      have hΔeq : Δ v o₁ l₁ = Δ v o₂ l₂ := by
        dsimp only [Δ]
        apply Finset.sum_congr rfl; intro m _
        rw [hg_local m v o₁ o₂ l₁ l₂ hv hdir hlat]
        apply congrArg (· * g m v o₂ l₂)
        apply Finset.prod_congr rfl; intro e _
        split_ifs with hch
        · dsimp only [bitS]; rw [hlat e.1 hch]
        · rfl
      rw [hΔeq]
    · rw [ite_eq_right hvS, ite_eq_right hvS]
      by_cases hvE : v ∈ E
      · rw [dite_eq_left hvE, dite_eq_left hvE, hv]
        have hl := hlat (uE ⟨v, hvE⟩) (huE_has_w ⟨v, hvE⟩)
        dsimp only [bitE]; rw [hl]
      · rw [dite_eq_right hvE, dite_eq_right hvE]
  have hpV₂_sum_one : ∀ v o lat, ∑ x : D.Dom v, pV₂ v (Function.update o v x) lat = 1 := by
    intro v o lat
    have hunif : ∑ _x : D.Dom v, (1 / (Fintype.card (D.Dom v) : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : (Fintype.card (D.Dom v) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hne]
    dsimp only [pV₂]
    split_ifs with hvS hvE
    · rw [Finset.sum_add_distrib, hunif]
      have hzero : ∑ x : D.Dom v, ε * Δ v (Function.update o v x) lat = 0 := by
        rw [← Finset.mul_sum]
        convert mul_zero ε
        dsimp only [Δ]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro m _
        rw [← Finset.mul_sum]
        convert mul_zero _
        -- Factor out everything independent of `o v`!
        have hind : ∀ x : D.Dom v, g m v (Function.update o v x) lat =
            c v x * ((∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o u.1) else 1) *
            (∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o w.1) else 1) *
            (∏ w : {w : V // w ∈ E}, if m w = true ∧ sE w = v then (-2) * chi2 (bitE lat w) else 1)) := by
          intro x
          dsimp only [g]
          rw [Function.update_self]
          have hp1 : (∏ u : {u : V // u ∈ S \ X_T},
              if nextNode u = v then c u.1 (Function.update o v x u.1) else 1) =
              ∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o u.1) else 1 := by
            apply Finset.prod_congr rfl; intro u _
            split_ifs with heq
            · have hne : u.1 ≠ v := fun h => by
                have hdir_u : G.dir u.1 v := heq ▸ hnext_dir u
                rw [h] at hdir_u
                exact G.acyclic v (Relation.TransGen.single hdir_u)
              rw [Function.update_of_ne hne]
            · rfl
          have hp2 : (∏ w : {w : V // w ∈ E},
              if m w = false ∧ tE w = v then c w.1 (Function.update o v x w.1) else 1) =
              ∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o w.1) else 1 := by
            apply Finset.prod_congr rfl; intro w _
            split_ifs with hcond
            · have hne : w.1 ≠ v := fun h => by
                have hdir_w : G.dir w.1 v := hcond.2 ▸ htE_dir w
                rw [h] at hdir_w
                exact G.acyclic v (Relation.TransGen.single hdir_w)
              rw [Function.update_of_ne hne]
            · rfl
          rw [hp1, hp2]; ring
        simp_rw [hind, ← Finset.sum_mul, hc_sum v, zero_mul]
      rw [hzero, add_zero]
    · rw [Finset.sum_add_distrib, hunif]
      have hzero : ∑ x : D.Dom v,
          (1 / (2 * (Fintype.card (D.Dom v) : ℝ))) * chi2 (bitE lat ⟨v, hvE⟩) *
            c v (Function.update o v x v) = 0 := by
        simp_rw [Function.update_self, ← Finset.mul_sum, hc_sum v, mul_zero]
      rw [hzero, add_zero]
    · exact hunif
  let M₂ : CausalModel G D :=
    { DomU := DomU₂
      finU := hDomU₂_fin
      decU := hDomU₂_dec
      nonemptyU := hDomU₂_ne
      pU := fun u _ => 1 / (Fintype.card (DomU₂ u) : ℝ)
      pU_nonneg := fun u _ => by positivity
      pU_sum_one := fun u => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (DomU₂ u) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne]
      pV := pV₂
      pV_nonneg := fun v o lat => le_of_lt (hpV₂_pos v o lat)
      pV_local := hpV₂_local
      pV_sum_one := hpV₂_sum_one }
  have hpos₂ : M₂.IsPositive :=
    isPositive_of_pos (fun u _ => by
      dsimp only [M₂]
      let _ := hDomU₂_fin u; let _ := hDomU₂_ne u
      have : (0 : ℝ) < Fintype.card (DomU₂ u) := Nat.cast_pos.mpr Fintype.card_pos
      positivity) hpV₂_pos
  -- **Exact closed-form evaluation of `M₂.Q P o` for EVERY scope `P : Finset V`!**
  -- Claim:
  -- * If `¬ (S ⊆ P)` OR `∃ w ∈ E, w ∈ P`, then `M₂.Q P o = M₁.Q P o`!
  -- * If `S ⊆ P` AND `Disjoint E P`, then
  --   `M₂.Q P o = M₁.Q P o + (∏ v ∈ P \ S, 1/|D_v|) * ε^|S| * (∏ v ∈ X_T, c v (o v)) *
  --     (∏ v ∈ S \ X_T, (c v (o v))^2) * (∏ w ∈ E, c w (o w))`!
  have hM₂_Q : ∀ (P : Finset V) (o : ObsAssign D),
      M₂.Q P o = M₁.Q P o +
        if S ⊆ P ∧ Disjoint E P then
          (∏ v ∈ P \ S, (1 / (Fintype.card (D.Dom v) : ℝ))) *
          ε ^ S.card *
          (∏ v ∈ X_T, c v (o v)) *
          (∏ v ∈ S \ X_T, c v (o v) * c v (o v)) *
          (∏ w ∈ E, c w (o w))
        else 0 := by
    intro P o
    -- Split `U` into `U_S := G.uIn S`, `U_E := image uE`, and the rest (`PUnit`)!
    -- Even cleaner: factor `∀ u, DomU₂ u` into `(zS : {u // u ∈ G.uIn S} → Branch → Bool)`,
    -- `(zE : {w // w ∈ E} → Bool)`, and `(zRest)` via an explicit `Equiv`!
    let U_E : Finset U := Finset.univ.image uE
    have hDisj_SE : Disjoint (G.uIn S) U_E := by
      rw [Finset.disjoint_left]; intro u huS huE
      rcases Finset.mem_image.mp huE with ⟨w, _, rfl⟩
      exact huE_not_uIn w huS
    let U_R : Finset U := (Finset.univ \ G.uIn S) \ U_E
    have hRest_unit : ∀ u ∈ U_R, DomU₂ u = PUnit := by
      intro u hu
      have h1 : u ∉ G.uIn S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hu).1).2
      have h2 : ¬ ∃ w, uE w = u := fun ⟨w, hw⟩ =>
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩)
      dsimp only [DomU₂]; rw [ite_eq_right h1, ite_eq_right h2]
    let mkLat (zS : {u : U // u ∈ G.uIn S} → Branch → Bool) (zE : {w : V // w ∈ E} → Bool) :
        ∀ u : U, DomU₂ u := fun u =>
      if hS' : u ∈ G.uIn S then
        cast (by dsimp only [DomU₂]; rw [ite_eq_left hS'] : (Branch → Bool) = DomU₂ u) (zS ⟨u, hS'⟩)
      else if hE' : ∃ w, uE w = u then
        cast (by dsimp only [DomU₂]; rw [ite_eq_right hS', ite_eq_left hE'] : Bool = DomU₂ u) (zE (Classical.choose hE'))
      else
        cast (by dsimp only [DomU₂]; rw [ite_eq_right hS', ite_eq_right hE'] : PUnit = DomU₂ u) PUnit.unit
    have hbitS_mk : ∀ zS zE e m, bitS (mkLat zS zE) e m = zS e m := by
      intro zS zE e m
      dsimp only [bitS, mkLat]
      rw [dite_eq_left e.2, cast_cast, cast_eq]
    have hbitE_mk : ∀ zS zE w, bitE (mkLat zS zE) w = zE w := by
      intro zS zE w
      dsimp only [bitE, mkLat]
      have hnot := huE_not_uIn w
      have hex : ∃ w', uE w' = uE w := ⟨w, rfl⟩
      rw [dite_eq_right hnot, dite_eq_left hex, cast_cast, cast_eq]
      congr 1; exact huE_inj (Classical.choose_spec hex)
    let eLat : (({u : U // u ∈ G.uIn S} → Branch → Bool) × ({w : V // w ∈ E} → Bool)) ≃
        (∀ u : U, DomU₂ u) :=
      { toFun := fun p => mkLat p.1 p.2
        invFun := fun l => (bitS l, bitE l)
        left_inv := fun ⟨zS, zE⟩ => Prod.ext
          (funext fun e => funext fun m => hbitS_mk zS zE e m)
          (funext fun w => hbitE_mk zS zE w)
        right_inv := fun l => by
          funext u
          dsimp only [mkLat]
          split_ifs with hS' hE'
          · dsimp only [bitS]; rw [cast_cast, cast_eq]
          · have hcast : ∀ w (hw : uE w = u) (hEq : Bool = DomU₂ u), cast hEq (bitE l w) = l u := by
              intro w hw; subst hw; intro hEq
              dsimp only [bitE]; rw [cast_cast, cast_eq]
            exact hcast (Classical.choose hE') (Classical.choose_spec hE') _
          · have hUnit : DomU₂ u = PUnit := by dsimp only [DomU₂]; rw [ite_eq_right hS', ite_eq_right hE']
            have : Subsingleton (DomU₂ u) := hUnit ▸ inferInstance
            exact Subsingleton.elim _ _ }
    -- Rewrite `M₂.Q P o` via `eLat`!
    have hpU_mk : ∀ zS zE,
        (∏ u : U, M₂.pU u (mkLat zS zE u)) =
        (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool))) *
        (∏ _w : {w : V // w ∈ E}, ((1 : ℝ) / 2)) := by
      intro zS zE
      have hU_part : (Finset.univ : Finset U) = G.uIn S ∪ (U_E ∪ U_R) := by
        ext u; simp only [Finset.mem_univ, Finset.mem_union, U_R, Finset.mem_sdiff, true_iff]
        tauto
      have hD1 : Disjoint (G.uIn S) (U_E ∪ U_R) := by
        rw [Finset.disjoint_union_right]
        exact ⟨hDisj_SE, by rw [Finset.disjoint_left]; intro u h1 h2; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 h1⟩
      have hD2 : Disjoint U_E U_R := by
        rw [Finset.disjoint_left]; intro u h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
      rw [hU_part, Finset.prod_union hD1, Finset.prod_union hD2]
      have hR1 : ∏ u ∈ U_R, M₂.pU u (mkLat zS zE u) = 1 := by
        apply Finset.prod_eq_one; intro u hu
        dsimp only [M₂]
        have hc : Fintype.card (DomU₂ u) = 1 := by
          rw [Fintype.card_congr (Equiv.cast (hRest_unit u hu))]; exact Fintype.card_punit
        simp [hc]
      have hS_prod : ∏ u ∈ G.uIn S, M₂.pU u (mkLat zS zE u) =
          ∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool)) := by
        rw [← Finset.prod_coe_sort (G.uIn S)]
        apply Finset.prod_congr rfl; intro e _
        dsimp only [M₂]
        have hEqD : DomU₂ e.1 = (Branch → Bool) := by dsimp only [DomU₂]; rw [ite_eq_left e.2]
        congr 2; exact Fintype.card_congr (Equiv.cast hEqD)
      have hE_prod : ∏ u ∈ U_E, M₂.pU u (mkLat zS zE u) =
          ∏ _w : {w : V // w ∈ E}, ((1 : ℝ) / 2) := by
        dsimp only [U_E]
        rw [Finset.prod_image (fun w₁ _ w₂ _ h => huE_inj h)]
        apply Finset.prod_congr rfl; intro w _
        dsimp only [M₂]
        have hEqD : DomU₂ (uE w) = Bool := by
          dsimp only [DomU₂]; rw [ite_eq_right (huE_not_uIn w), ite_eq_left ⟨w, rfl⟩]
        have hc : Fintype.card (DomU₂ (uE w)) = 2 := by
          rw [Fintype.card_congr (Equiv.cast hEqD)]; decide
        simp [hc]
      rw [hR1, mul_one, hS_prod, hE_prod]
    -- Split `P` into `P ∩ S`, `P ∩ E`, and `P \ (S ∪ E)`!
    have hP_split : P = (P ∩ S) ∪ ((P ∩ E) ∪ (P \ (S ∪ E))) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hPD1 : Disjoint (P ∩ S) ((P ∩ E) ∪ (P \ (S ∪ E))) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_inter.mp h1 with ⟨_, hvS⟩
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · exact Finset.disjoint_left.mp hE_disj_S (Finset.mem_inter.mp h2a).2 hvS
      · exact (Finset.mem_sdiff.mp h2b).2 (Finset.mem_union_left _ hvS)
    have hPD2 : Disjoint (P ∩ E) (P \ (S ∪ E)) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2)
    -- Step A: Sum over `zS` FIRST (at fixed `zE`)!
    have hSum_zS : ∀ zE : {w : V // w ∈ E} → Bool,
        (∑ zS : {u : U // u ∈ G.uIn S} → Branch → Bool,
          (∏ v ∈ P ∩ S, M₂.pV v o (mkLat zS zE)) *
          (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool)))) =
        (∏ v ∈ P ∩ S, (1 / (Fintype.card (D.Dom v) : ℝ))) +
        if S ⊆ P then
          ε ^ S.card *
          (∏ v ∈ X_T, c v (o v)) *
          (∏ v ∈ S \ X_T, c v (o v) * c v (o v)) *
          (∏ w : {w : V // w ∈ E}, (c w.1 (o w.1) + (-2) * chi2 (zE w)))
        else 0 := by
      intro zE
      -- Expand `∏ v ∈ P ∩ S, (1/|D_v| + ε * Δ v)` over `A ⊆ P ∩ S`!
      have hexp : ∀ zS,
          (∏ v ∈ P ∩ S, M₂.pV v o (mkLat zS zE)) =
          ∑ A ∈ (P ∩ S).powerset,
            (∏ v ∈ (P ∩ S) \ A, (1 / (Fintype.card (D.Dom v) : ℝ))) *
            ε ^ A.card *
            (∑ m : A → Branch,
              (∏ v : A, ∏ e : {u : U // u ∈ G.uIn S},
                if G.uHasChild e.1 v.1 then chi2 (zS e (m v)) else 1) *
              (∏ v : A, g (m v) v.1 o (mkLat zS zE))) := by
        intro zS
        have hpv : ∀ v ∈ P ∩ S, M₂.pV v o (mkLat zS zE) =
            ε * Δ v o (mkLat zS zE) + (1 / (Fintype.card (D.Dom v) : ℝ)) := by
          intro v hv
          dsimp only [M₂, pV₂]
          rw [ite_eq_left (Finset.mem_inter.mp hv).2]; ring
        rw [Finset.prod_congr rfl hpv, Finset.prod_add]
        apply Finset.sum_congr rfl; intro A hA
        have hA_sub : A ⊆ P ∩ S := Finset.mem_powerset.mp hA
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        -- Expand `∏ v ∈ A, Δ v` as `∑ m : A → Branch, ∏ v : A, ...`!
        have hΔ_prod : (∏ v ∈ A, Δ v o (mkLat zS zE)) =
            ∑ m : A → Branch,
              (∏ v : A, ∏ e : {u : U // u ∈ G.uIn S},
                if G.uHasChild e.1 v.1 then chi2 (zS e (m v)) else 1) *
              (∏ v : A, g (m v) v.1 o (mkLat zS zE)) := by
          rw [← Finset.prod_coe_sort A]
          dsimp only [Δ]
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.prod_mul_distrib]
          congr 1
          apply Finset.prod_congr rfl; intro v _
          apply Finset.prod_congr rfl; intro e _
          split_ifs
          · rw [hbitS_mk]
          · rfl
        rw [hΔ_prod]; ring
      -- Note `g m v o (mkLat zS zE)` does NOT depend on `zS`!
      let gE (m : Branch) (v : V) : ℝ :=
        c v (o v) *
        (∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o u.1) else 1) *
        (∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o w.1) else 1) *
        (∏ w : {w : V // w ∈ E}, if m w = true ∧ sE w = v then (-2) * chi2 (zE w) else 1)
      have hg_eq : ∀ zS m v, g m v o (mkLat zS zE) = gE m v := by
        intro zS m v; dsimp only [g, gE]; simp_rw [hbitE_mk]
      simp_rw [hexp, hg_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      -- Evaluate each `A ∈ (P ∩ S).powerset` using `multiBranch_walsh_expectation`!
      have htermA : ∀ A ∈ (P ∩ S).powerset,
          (∑ zS : {u : U // u ∈ G.uIn S} → Branch → Bool,
            (∏ v ∈ (P ∩ S) \ A, (1 / (Fintype.card (D.Dom v) : ℝ))) * ε ^ A.card *
            (∑ m : A → Branch,
              (∏ v : A, ∏ e : {u : U // u ∈ G.uIn S},
                if G.uHasChild e.1 v.1 then chi2 (zS e (m v)) else 1) *
              (∏ v : A, gE (m v) v.1)) *
            (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool)))) =
          if A = ∅ then (∏ v ∈ P ∩ S, (1 / (Fintype.card (D.Dom v) : ℝ)))
          else if A = S then ε ^ S.card * ∑ m : Branch, ∏ v ∈ S, gE m v
          else 0 := by
        intro A hA
        have hAP : A ⊆ P ∩ S := Finset.mem_powerset.mp hA
        have hAS : A ⊆ S := hAP.trans Finset.inter_subset_right
        have hpull : (∑ zS : {u : U // u ∈ G.uIn S} → Branch → Bool,
            (∏ v ∈ (P ∩ S) \ A, (1 / (Fintype.card (D.Dom v) : ℝ))) * ε ^ A.card *
            (∑ m : A → Branch,
              (∏ v : A, ∏ e : {u : U // u ∈ G.uIn S},
                if G.uHasChild e.1 v.1 then chi2 (zS e (m v)) else 1) *
              (∏ v : A, gE (m v) v.1)) *
            (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool)))) =
          (∏ v ∈ (P ∩ S) \ A, (1 / (Fintype.card (D.Dom v) : ℝ))) * ε ^ A.card *
          ∑ m : A → Branch, (∏ v : A, gE (m v) v.1) *
            (∑ zS : {u : U // u ∈ G.uIn S} → Branch → Bool,
              (∏ v ∈ A, ∏ e : {u : U // u ∈ G.uIn S},
                if G.uHasChild e.1 v then chi2 (zS e (if hv : v ∈ A then m ⟨v, hv⟩ else fun _ => false)) else 1) *
              (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool)))) := by
          rw [Finset.mul_sum]
          have h1 : ∀ zS : {u : U // u ∈ G.uIn S} → Branch → Bool,
              (∏ v ∈ (P ∩ S) \ A, (1 / (Fintype.card (D.Dom v) : ℝ))) * ε ^ A.card *
              (∑ m : A → Branch,
                (∏ v : A, ∏ e : {u : U // u ∈ G.uIn S},
                  if G.uHasChild e.1 v.1 then chi2 (zS e (m v)) else 1) *
                (∏ v : A, gE (m v) v.1)) *
              (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool))) =
              ∑ m : A → Branch,
                ((∏ v ∈ (P ∩ S) \ A, (1 / (Fintype.card (D.Dom v) : ℝ))) * ε ^ A.card) *
                ((∏ v : A, gE (m v) v.1) *
                 ((∏ v ∈ A, ∏ e : {u : U // u ∈ G.uIn S},
                    if G.uHasChild e.1 v then chi2 (zS e (if hv : v ∈ A then m ⟨v, hv⟩ else fun _ => false)) else 1) *
                  (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool))))) := by
            intro zS
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro m _
            have hpeq : (∏ v : A, ∏ e : {u : U // u ∈ G.uIn S},
                if G.uHasChild e.1 v.1 then chi2 (zS e (m v)) else 1) =
                ∏ v ∈ A, ∏ e : {u : U // u ∈ G.uIn S},
                  if G.uHasChild e.1 v then chi2 (zS e (if hv : v ∈ A then m ⟨v, hv⟩ else fun _ => false)) else 1 := by
              rw [← Finset.prod_coe_sort A]
              apply Finset.prod_congr rfl; intro v _
              apply Finset.prod_congr rfl; intro e _
              simp [v.2]
            rw [hpeq]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [hpull]
        simp_rw [multiBranch_walsh_expectation hS_conn hAS]
        by_cases hA0 : A = ∅
        · subst hA0
          simp only [↓reduceIte, Finset.sdiff_empty, Finset.card_empty, pow_zero, mul_one,
            true_or]
          have huniv : (Finset.univ : Finset ((∅ : Finset V) → Branch)) = {fun x => (Finset.notMem_empty x.1 x.2).elim} := by
            ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            funext x; exact (Finset.notMem_empty x.1 x.2).elim
          rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        · rw [ite_eq_right hA0]
          by_cases hAS_eq : A = S
          · subst hAS_eq
            rw [ite_eq_left rfl]
            have hPS_eq : P ∩ S = S := Finset.Subset.antisymm Finset.inter_subset_right hAP
            rw [hPS_eq, Finset.sdiff_self, Finset.prod_empty, one_mul]
            congr 1
            -- Only constant functions `m : S → Branch` survive!
            have hconst_sum : (∑ m : S → Branch, (∏ v : S, gE (m v) v.1) *
                if S = ∅ ∨ (S = S ∧ ∀ x ∈ S, ∀ y ∈ S,
                  (if hx : x ∈ S then m ⟨x, hx⟩ else fun _ => false) =
                  (if hy : y ∈ S then m ⟨y, hy⟩ else fun _ => false))
                then 1 else 0) =
                ∑ b : Branch, ∏ v ∈ S, gE b v := by
              simp_rw [mul_ite, mul_one, mul_zero]
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun m hm => m ⟨Classical.choose hS_conn.1, Classical.choose_spec hS_conn.1⟩)
                (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
              · intro m₁ hm₁ m₂ hm₂ heq
                have hc₁ := (Finset.mem_filter.mp hm₁).2
                have hc₂ := (Finset.mem_filter.mp hm₂).2
                rcases hc₁ with h0 | ⟨_, hc₁⟩; · exact absurd h0 hA0
                rcases hc₂ with h0 | ⟨_, hc₂⟩; · exact absurd h0 hA0
                funext v
                have h1 := hc₁ v.1 v.2 (Classical.choose hS_conn.1) (Classical.choose_spec hS_conn.1)
                have h2 := hc₂ v.1 v.2 (Classical.choose hS_conn.1) (Classical.choose_spec hS_conn.1)
                simp only [dite_eq_left v.2, dite_eq_left (Classical.choose_spec hS_conn.1)] at h1 h2
                exact h1.trans (heq.trans h2.symm)
              · intro b _
                refine ⟨fun _ => b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by simp, fun x hx y hy => by simp [hx, hy]⟩⟩, rfl⟩
              · intro m hm
                have hc := (Finset.mem_filter.mp hm).2
                rcases hc with h0 | ⟨_, hc⟩; · exact absurd h0 hA0
                rw [← Finset.prod_coe_sort S]
                apply Finset.prod_congr rfl; intro v _
                have hv := hc v.1 v.2 (Classical.choose hS_conn.1) (Classical.choose_spec hS_conn.1)
                simp only [dite_eq_left v.2, dite_eq_left (Classical.choose_spec hS_conn.1)] at hv
                rw [hv]
            exact hconst_sum
          · rw [ite_eq_right hAS_eq]
            simp only [hA0, hAS_eq, false_and, or_self, ↓reduceIte, mul_zero,
              Finset.sum_const_zero, mul_zero]
      rw [Finset.sum_congr rfl htermA]
      -- Simplify `∑ A ∈ (P ∩ S).powerset, if A = ∅ then ... else if A = S then ... else 0`!
      have hSne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS_conn.1
      have h0mem : (∅ : Finset V) ∈ (P ∩ S).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0mem, ite_eq_left rfl]
      congr 1
      have hrest : ∀ A ∈ (P ∩ S).powerset.erase ∅,
          (if A = ∅ then (∏ v ∈ P ∩ S, (1 / (Fintype.card (D.Dom v) : ℝ)))
           else if A = S then ε ^ S.card * ∑ m : Branch, ∏ v ∈ S, gE m v else 0) =
          if A = S then ε ^ S.card * ∑ m : Branch, ∏ v ∈ S, gE m v else 0 := by
        intro A hA; rw [ite_eq_right (Finset.mem_erase.mp hA).1]
      rw [Finset.sum_congr rfl hrest]
      by_cases hSP : S ⊆ P
      · rw [ite_eq_left hSP]
        have hSmem : S ∈ (P ∩ S).powerset.erase ∅ :=
          Finset.mem_erase.mpr ⟨hSne, Finset.mem_powerset.mpr (Finset.subset_inter hSP Finset.Subset.rfl)⟩
        rw [Finset.sum_ite_eq' _ S, ite_eq_left hSmem]
        -- Now evaluate `∑ m : Branch, ∏ v ∈ S, gE m v`!
        have hProd_gE : ∀ m : Branch,
            (∏ v ∈ S, gE m v) =
            (∏ v ∈ X_T, c v (o v)) *
            (∏ v ∈ S \ X_T, c v (o v) * c v (o v)) *
            (∏ w : {w : V // w ∈ E}, if m w = false then c w.1 (o w.1) else (-2) * chi2 (zE w)) := by
          intro m
          dsimp only [gE]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          -- Factor 1: `∏ v ∈ S, c v (o v) = (∏ v ∈ X_T, c v) * (∏ v ∈ S \ X_T, c v)`
          have h1 : (∏ v ∈ S, c v (o v)) = (∏ v ∈ X_T, c v (o v)) * (∏ v ∈ S \ X_T, c v (o v)) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXS]
          -- Factor 2: `∏ v ∈ S, ∏ u, if nextNode u = v then c u else 1 = ∏ u ∈ S \ X_T, c u`
          have h2 : (∏ v ∈ S, ∏ u : {u : V // u ∈ S \ X_T}, if nextNode u = v then c u.1 (o u.1) else 1) =
              ∏ u ∈ S \ X_T, c u (o u) := by
            rw [Finset.prod_comm, ← Finset.prod_coe_sort (S \ X_T)]
            apply Finset.prod_congr rfl; intro u _
            rw [Finset.prod_ite_eq S (nextNode u), ite_eq_left (hnext_mem u)]
          -- Factor 3 & 4: combine `m w = false` (at `tE w ∈ S`) and `m w = true` (at `sE w ∈ S`)!
          have h3 : (∏ v ∈ S, ∏ w : {w : V // w ∈ E}, if m w = false ∧ tE w = v then c w.1 (o w.1) else 1) =
              ∏ w : {w : V // w ∈ E}, if m w = false then c w.1 (o w.1) else 1 := by
            rw [Finset.prod_comm]
            apply Finset.prod_congr rfl; intro w _
            by_cases hmw : m w = false
            · simp only [hmw, true_and, ↓reduceIte]
              rw [Finset.prod_ite_eq S (tE w), ite_eq_left (htE_mem w)]
            · simp [hmw]
          have h4 : (∏ v ∈ S, ∏ w : {w : V // w ∈ E}, if m w = true ∧ sE w = v then (-2) * chi2 (zE w) else 1) =
              ∏ w : {w : V // w ∈ E}, if m w = true then (-2) * chi2 (zE w) else 1 := by
            rw [Finset.prod_comm]
            apply Finset.prod_congr rfl; intro w _
            by_cases hmw : m w = true
            · simp only [hmw, true_and, ↓reduceIte]
              rw [Finset.prod_ite_eq S (sE w), ite_eq_left (hsE_mem w)]
            · simp [hmw]
          rw [h1, h2, h3, h4]
          have h34 : (∏ w : {w : V // w ∈ E}, if m w = false then c w.1 (o w.1) else 1) *
              (∏ w : {w : V // w ∈ E}, if m w = true then (-2) * chi2 (zE w) else 1) =
              ∏ w : {w : V // w ∈ E}, if m w = false then c w.1 (o w.1) else (-2) * chi2 (zE w) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro w _
            cases m w <;> simp
          have hsq : (∏ v ∈ S \ X_T, c v (o v)) * (∏ v ∈ S \ X_T, c v (o v)) =
              ∏ v ∈ S \ X_T, c v (o v) * c v (o v) := (Finset.prod_mul_distrib).symm
          calc ((∏ v ∈ X_T, c v (o v)) * (∏ v ∈ S \ X_T, c v (o v))) *
                (∏ u ∈ S \ X_T, c u (o u)) *
                (∏ w : {w : V // w ∈ E}, if m w = false then c w.1 (o w.1) else 1) *
                (∏ w : {w : V // w ∈ E}, if m w = true then (-2) * chi2 (zE w) else 1)
              = (∏ v ∈ X_T, c v (o v)) *
                ((∏ v ∈ S \ X_T, c v (o v)) * (∏ v ∈ S \ X_T, c v (o v))) *
                ((∏ w : {w : V // w ∈ E}, if m w = false then c w.1 (o w.1) else 1) *
                 (∏ w : {w : V // w ∈ E}, if m w = true then (-2) * chi2 (zE w) else 1)) := by ring
            _ = _ := by rw [hsq, h34]
        simp_rw [hProd_gE, ← Finset.mul_sum]
        have hSum_m : (∑ m : Branch, ∏ w : {w : V // w ∈ E},
            if m w = false then c w.1 (o w.1) else (-2) * chi2 (zE w)) =
            ∏ w : {w : V // w ∈ E}, (c w.1 (o w.1) + (-2) * chi2 (zE w)) := by
          rw [← Fintype.prod_sum (fun (w : {w : V // w ∈ E}) (b : Bool) =>
            if b = false then c w.1 (o w.1) else (-2) * chi2 (zE w))]
          apply Finset.prod_congr rfl; intro w _
          simp [add_comm]
        rw [hSum_m]; ring
      · rw [ite_eq_right hSP]
        have hSnot : S ∉ (P ∩ S).powerset.erase ∅ := fun hm =>
          hSP ((Finset.mem_powerset.mp (Finset.mem_erase.mp hm).2).trans Finset.inter_subset_left)
        rw [Finset.sum_ite_eq' _ S, ite_eq_right hSnot]
    -- Step B: Now sum over `zE : {w // w ∈ E} → Bool`!
    unfold CausalModel.Q
    rw [Fintype.sum_equiv eLat.symm _ (fun p =>
      (∏ v ∈ P, M₂.pV v o (mkLat p.1 p.2)) * (∏ u : U, M₂.pU u (mkLat p.1 p.2 u)))
      (fun l => by
        have hmk : mkLat (eLat.symm l).1 (eLat.symm l).2 = l := eLat.apply_symm_apply l
        rw [hmk])]
    rw [Fintype.sum_prod_type_right]
    have hsplitP : ∀ zE zS,
        (∏ v ∈ P, M₂.pV v o (mkLat zS zE)) * (∏ u : U, M₂.pU u (mkLat zS zE u)) =
        (∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ))) *
        (∏ v ∈ P ∩ E, M₂.pV v o (mkLat zS zE)) *
        (∏ _w : {w : V // w ∈ E}, ((1 : ℝ) / 2)) *
        ((∏ v ∈ P ∩ S, M₂.pV v o (mkLat zS zE)) *
         (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool)))) := by
      intro zE zS
      conv_lhs => rw [hP_split, Finset.prod_union hPD1, Finset.prod_union hPD2]
      rw [hpU_mk]
      have hRest_pv : (∏ v ∈ P \ (S ∪ E), M₂.pV v o (mkLat zS zE)) =
          ∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ)) := by
        apply Finset.prod_congr rfl; intro v hv
        have hnot := (Finset.mem_sdiff.mp hv).2
        simp only [Finset.mem_union, not_or] at hnot
        dsimp only [M₂, pV₂]; rw [ite_eq_right hnot.1, dite_eq_right hnot.2]
      rw [hRest_pv]; ring
    have hPE_indep : ∀ zE zS, (∏ v ∈ P ∩ E, M₂.pV v o (mkLat zS zE)) =
        ∏ w : {w : V // w ∈ E},
          if w.1 ∈ P then
            1 / (Fintype.card (D.Dom w.1) : ℝ) +
              (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 (zE w) * c w.1 (o w.1)
          else 1 := by
      intro zE zS
      rw [← Finset.prod_filter]
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_inter.mp hv).2⟩)
        (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w hw => ⟨w.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, w.2⟩, rfl⟩)
        (fun v hv => by
          have hvE := (Finset.mem_inter.mp hv).2
          have hvS : v ∉ S := fun h => Finset.disjoint_left.mp hE_disj_S hvE h
          dsimp only [M₂, pV₂]
          rw [ite_eq_right hvS, dite_eq_left hvE, hbitE_mk])
    simp_rw [hsplitP, hPE_indep]
    have hStepB : ∀ zE,
        (∑ zS : {u : U // u ∈ G.uIn S} → Branch → Bool,
          (∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ))) *
          (∏ w : {w : V // w ∈ E},
            if w.1 ∈ P then
              1 / (Fintype.card (D.Dom w.1) : ℝ) +
                (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 (zE w) * c w.1 (o w.1)
            else 1) *
          (∏ _w : {w : V // w ∈ E}, ((1 : ℝ) / 2)) *
          ((∏ v ∈ P ∩ S, M₂.pV v o (mkLat zS zE)) *
           (∏ _e : {u : U // u ∈ G.uIn S}, ((1 : ℝ) / Fintype.card (Branch → Bool))))) =
        (∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ))) *
        (∏ v ∈ P ∩ S, (1 / (Fintype.card (D.Dom v) : ℝ))) *
        (∏ w : {w : V // w ∈ E},
          ((if w.1 ∈ P then
              1 / (Fintype.card (D.Dom w.1) : ℝ) +
                (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 (zE w) * c w.1 (o w.1)
            else 1) * ((1 : ℝ) / 2))) +
        if S ⊆ P then
          (∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ))) *
          ε ^ S.card * (∏ v ∈ X_T, c v (o v)) * (∏ v ∈ S \ X_T, c v (o v) * c v (o v)) *
          (∏ w : {w : V // w ∈ E},
            ((if w.1 ∈ P then
                1 / (Fintype.card (D.Dom w.1) : ℝ) +
                  (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 (zE w) * c w.1 (o w.1)
              else 1) * (c w.1 (o w.1) + (-2) * chi2 (zE w)) * ((1 : ℝ) / 2)))
        else 0 := by
      intro zE
      rw [← Finset.mul_sum, hSum_zS zE]
      split_ifs with hSP
      · rw [mul_add]
        congr 1
        · rw [Finset.prod_mul_distrib]; ring
        · simp_rw [Finset.prod_mul_distrib]; ring
      · rw [add_zero, Finset.prod_mul_distrib]; ring
    simp_rw [hStepB]
    rw [Finset.sum_add_distrib]
    -- First sum over `zE`: pure base term = `M₁.Q P o`!
    have hBase : (∑ zE : {w : V // w ∈ E} → Bool,
        (∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ))) *
        (∏ v ∈ P ∩ S, (1 / (Fintype.card (D.Dom v) : ℝ))) *
        (∏ w : {w : V // w ∈ E},
          ((if w.1 ∈ P then
              1 / (Fintype.card (D.Dom w.1) : ℝ) +
                (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 (zE w) * c w.1 (o w.1)
            else 1) * ((1 : ℝ) / 2)))) = M₁.Q P o := by
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (w : {w : V // w ∈ E}) (b : Bool) =>
        (if w.1 ∈ P then
            1 / (Fintype.card (D.Dom w.1) : ℝ) +
              (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 b * c w.1 (o w.1)
          else 1) * ((1 : ℝ) / 2))]
      have hw_sum : ∀ w : {w : V // w ∈ E},
          (∑ b : Bool, (if w.1 ∈ P then
              1 / (Fintype.card (D.Dom w.1) : ℝ) +
                (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 b * c w.1 (o w.1)
            else 1) * ((1 : ℝ) / 2)) =
          if w.1 ∈ P then 1 / (Fintype.card (D.Dom w.1) : ℝ) else 1 := by
        intro w
        by_cases hwP : w.1 ∈ P
        · simp [hwP, chi2]; ring
        · simp [hwP]
      simp_rw [hw_sum]
      have hPE_prod : (∏ w : {w : V // w ∈ E},
          if w.1 ∈ P then (1 / (Fintype.card (D.Dom w.1) : ℝ)) else 1) =
          ∏ v ∈ P ∩ E, (1 / (Fintype.card (D.Dom v) : ℝ)) := by
        rw [← Finset.prod_filter]
        symm
        refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_inter.mp hv).2⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun w hw => ⟨w.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hw).2, w.2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hPE_prod, hM₁_Q]
      have hPsplit' : (∏ v ∈ P, (1 / (Fintype.card (D.Dom v) : ℝ))) =
          (∏ v ∈ P ∩ S, (1 / (Fintype.card (D.Dom v) : ℝ))) *
          ((∏ v ∈ P ∩ E, (1 / (Fintype.card (D.Dom v) : ℝ))) *
           (∏ v ∈ P \ (S ∪ E), (1 / (Fintype.card (D.Dom v) : ℝ)))) := by
        conv_lhs => rw [hP_split]
        rw [Finset.prod_union hPD1, Finset.prod_union hPD2]
      rw [hPsplit']; ring
    rw [hBase]
    congr 1
    -- Second sum over `zE`: the exact cancellation `(1/d_w + (1/(2 d_w)) χ c_w)(c_w - 2 χ) → 0` when `w ∈ P`!
    by_cases hSP : S ⊆ P
    · simp only [ite_eq_left hSP]
      rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (w : {w : V // w ∈ E}) (b : Bool) =>
        (if w.1 ∈ P then
            1 / (Fintype.card (D.Dom w.1) : ℝ) +
              (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 b * c w.1 (o w.1)
          else 1) * (c w.1 (o w.1) + (-2) * chi2 b) * ((1 : ℝ) / 2))]
      have hw_cancel : ∀ w : {w : V // w ∈ E},
          (∑ b : Bool,
            (if w.1 ∈ P then
                1 / (Fintype.card (D.Dom w.1) : ℝ) +
                  (1 / (2 * (Fintype.card (D.Dom w.1) : ℝ))) * chi2 b * c w.1 (o w.1)
              else 1) * (c w.1 (o w.1) + (-2) * chi2 b) * ((1 : ℝ) / 2)) =
          if w.1 ∈ P then 0 else c w.1 (o w.1) := by
        intro w
        by_cases hwP : w.1 ∈ P
        · simp [hwP, chi2]
          have hne : (Fintype.card (D.Dom w.1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hne]; ring
        · simp [hwP, chi2]; ring
      simp_rw [hw_cancel]
      by_cases hDisjEP : Disjoint E P
      · rw [ite_eq_left ⟨hSP, hDisjEP⟩]
        have hE_notP : ∀ w : {w : V // w ∈ E}, w.1 ∉ P := fun w =>
          Finset.disjoint_left.mp hDisjEP w.2
        have hP_eq : P \ (S ∪ E) = P \ S := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hvP, h⟩; exact ⟨hvP, fun hvS => h (Or.inl hvS)⟩
          · rintro ⟨hvP, hvS⟩; exact ⟨hvP, fun h => h.elim hvS (fun hvE => Finset.disjoint_left.mp hDisjEP hvE hvP)⟩
        rw [hP_eq]
        have hprodE : (∏ w : {w : V // w ∈ E}, if w.1 ∈ P then (0 : ℝ) else c w.1 (o w.1)) =
            ∏ w ∈ E, c w (o w) := by
          rw [← Finset.prod_coe_sort E]
          apply Finset.prod_congr rfl; intro w _
          rw [ite_eq_right (hE_notP w)]
        rw [hprodE]
      · rw [ite_eq_right (fun h => hDisjEP h.2)]
        have hex : ∃ w : {w : V // w ∈ E}, w.1 ∈ P := by
          rw [Finset.not_disjoint_iff] at hDisjEP
          rcases hDisjEP with ⟨w, hwE, hwP⟩
          exact ⟨⟨w, hwE⟩, hwP⟩
        rcases hex with ⟨w₀, hw₀⟩
        rw [Finset.prod_eq_zero (i := w₀) (Finset.mem_univ w₀) (by simp [hw₀]), mul_zero]
    · simp [hSP]
  -- **Now verify agreement on EVERY premise `p = (X, Y) ∈ 𝒟` and disagreement on `(X_T, Y_T)`!**
  intro hid
  have hAgree : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro ⟨X, Y⟩ hp obs
    set P := Finset.univ \ Y
    rw [M₁.QXY_eq_sumOver, M₂.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
    have hfail : ¬ (X_T ⊆ X ∧ S ⊆ P ∧ E ⊆ Y) := fun h => hNoCov ⟨(X, Y), hp, h⟩
    by_cases hSP_EP : S ⊆ P ∧ Disjoint E P
    · -- Then `E ⊆ Y` holds, so `¬ (X_T ⊆ X)` MUST hold!
      have hEY : E ⊆ Y := by
        intro w hw
        by_contra hwY
        exact Finset.disjoint_left.mp hSP_EP.2 hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwY⟩)
      have hnotXT : ¬ (X_T ⊆ X) := fun hX => hfail ⟨hX, hSP_EP.1, hEY⟩
      rcases Finset.not_subset.mp hnotXT with ⟨x₀, hx₀T, hx₀X⟩
      have hx₀Y : x₀ ∉ Y := (Finset.mem_sdiff.mp (hSP_EP.1 (hXS hx₀T))).2
      have hx₀_sum : x₀ ∈ Finset.univ \ (X ∪ Y) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₀, by simp [hx₀X, hx₀Y]⟩
      -- Sum `M₂.Q P - M₁.Q P` over `Finset.univ \ (X ∪ Y)`: the `x₀` sum kills `c x₀` to 0!
      have hdiff0 : sumOverSet (Finset.univ \ (X ∪ Y)) (fun o => M₂.Q P o - M₁.Q P o) obs = 0 := by
        rw [← Finset.insert_erase hx₀_sum, sumOverSet_insert (Finset.notMem_erase x₀ _)]
        have hComm : ∑ x : D.Dom x₀,
            sumOverSet ((Finset.univ \ (X ∪ Y)).erase x₀) (fun o => M₂.Q P o - M₁.Q P o)
              (Function.update obs x₀ x) =
            sumOverSet ((Finset.univ \ (X ∪ Y)).erase x₀) (fun o =>
              ∑ x : D.Dom x₀, (M₂.Q P (Function.update o x₀ x) - M₁.Q P (Function.update o x₀ x))) obs := by
          rw [← sumOverSet_insert (Finset.notMem_erase x₀ _), Finset.insert_eq,
              Finset.union_comm, sumOverSet_union_disjoint (by simp)]
          apply sumOverSet_congr; intro o _
          rw [show ({x₀} : Finset V) = insert x₀ ∅ from rfl, sumOverSet_insert (by simp)]
          simp_rw [sumOverSet_empty]
        rw [hComm]
        have hinner0 : ∀ o, ∑ x : D.Dom x₀, (M₂.Q P (Function.update o x₀ x) - M₁.Q P (Function.update o x₀ x)) = 0 := by
          intro o
          have hsub : ∀ x : D.Dom x₀,
              M₂.Q P (Function.update o x₀ x) - M₁.Q P (Function.update o x₀ x) =
              c x₀ x * ((∏ v ∈ P \ S, (1 / (Fintype.card (D.Dom v) : ℝ))) *
                ε ^ S.card * (∏ v ∈ X_T.erase x₀, c v (o v)) *
                (∏ v ∈ S \ X_T, c v (o v) * c v (o v)) * (∏ w ∈ E, c w (o w))) := by
            intro x
            rw [hM₂_Q P (Function.update o x₀ x), ite_eq_left hSP_EP, add_sub_cancel_left]
            have hpXT : (∏ v ∈ X_T, c v (Function.update o x₀ x v)) =
                c x₀ x * ∏ v ∈ X_T.erase x₀, c v (o v) := by
              conv_lhs => rw [← Finset.insert_erase hx₀T]
              rw [Finset.prod_insert (Finset.notMem_erase x₀ X_T), Function.update_self]
              congr 1
              apply Finset.prod_congr rfl; intro v hv
              rw [Function.update_of_ne (Finset.mem_erase.mp hv).1]
            have hpSX : (∏ v ∈ S \ X_T, c v (Function.update o x₀ x v) * c v (Function.update o x₀ x v)) =
                ∏ v ∈ S \ X_T, c v (o v) * c v (o v) := by
              apply Finset.prod_congr rfl; intro v hv
              have hne : v ≠ x₀ := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hx₀T)
              rw [Function.update_of_ne hne]
            have hpE : (∏ w ∈ E, c w (Function.update o x₀ x w)) = ∏ w ∈ E, c w (o w) := by
              apply Finset.prod_congr rfl; intro w hw
              have hne : w ≠ x₀ := fun h =>
                Finset.disjoint_left.mp hE_disj_S hw (h ▸ hXS hx₀T)
              rw [Function.update_of_ne hne]
            rw [hpXT, hpSX, hpE]; ring
          simp_rw [hsub, ← Finset.sum_mul, hc_sum x₀, zero_mul]
        simp_rw [hinner0]
        unfold sumOverSet; simp
      have hsub_eq : sumOverSet (Finset.univ \ (X ∪ Y)) (M₂.Q P) obs -
          sumOverSet (Finset.univ \ (X ∪ Y)) (M₁.Q P) obs = 0 := by
        rw [← hdiff0]; unfold sumOverSet; rw [Finset.sum_sub_distrib]
      linarith
    · -- Either `¬ S ⊆ P` or `¬ Disjoint E P`: `M₂.Q P o = M₁.Q P o` identically!
      apply sumOverSet_congr; intro o _
      rw [hM₂_Q P o, ite_eq_right hSP_EP, add_zero]
  -- **Evaluate target separation at `obs₀ := a₀`!**
  have hTargEq := hid M₁ M₂ hpos₁ hpos₂ hAgree a₀
  rw [M₁.QXY_eq_sumOver_anc hXY_T a₀, M₂.QXY_eq_sumOver_anc hXY_T a₀,
      ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver] at hTargEq
  have hDiff : sumOverSet (S \ X_T) (M₂.Q S) a₀ - sumOverSet (S \ X_T) (M₁.Q S) a₀ =
      ε ^ S.card * (2 : ℝ) ^ (S \ X_T).card := by
    have h1 : sumOverSet (S \ X_T) (M₂.Q S) a₀ - sumOverSet (S \ X_T) (M₁.Q S) a₀ =
        sumOverSet (S \ X_T) (fun o => M₂.Q S o - M₁.Q S o) a₀ := by
      unfold sumOverSet; rw [Finset.sum_sub_distrib]
    rw [h1]
    have h2 : ∀ o', AgreeOn (Finset.univ \ (S \ X_T)) o' a₀ →
        M₂.Q S o' - M₁.Q S o' = ε ^ S.card * ∏ v ∈ S \ X_T, c v (o' v) * c v (o' v) := by
      intro o' ho'
      rw [hM₂_Q S o', ite_eq_left ⟨Finset.Subset.rfl, hE_disj_S⟩, add_sub_cancel_left,
          Finset.sdiff_self, Finset.prod_empty, one_mul]
      have hXT1 : ∏ v ∈ X_T, c v (o' v) = 1 :=
        Finset.prod_eq_one (fun v hv => by
          have hvA : v ∈ Finset.univ \ (S \ X_T) := by simp [hv]
          rw [ho' v hvA, hc_a0])
      have hE1 : ∏ w ∈ E, c w (o' w) = 1 :=
        Finset.prod_eq_one (fun w hw => by
          have hwA : w ∈ Finset.univ \ (S \ X_T) := by
            simp [Finset.disjoint_left.mp hE_disj_S hw]
          rw [ho' w hwA, hc_a0])
      rw [hXT1, hE1, mul_one, mul_one]
    rw [sumOverSet_congr h2, sumOverSet_mul_const_left (fun _ _ => rfl)]
    congr 1
    -- `sumOverSet Z (fun o => ∏ v ∈ Z, c v (o v) * c v (o v)) obs = 2 ^ Z.card`!
    have hprod_sum : ∀ (Z : Finset V) (obs : ObsAssign D),
        sumOverSet Z (fun o => ∏ v ∈ Z, c v (o v) * c v (o v)) obs = (2 : ℝ) ^ Z.card := by
      intro Z
      induction Z using Finset.induction_on with
      | empty => intro obs; simp [sumOverSet_empty]
      | @insert w Z hw ih =>
        intro obs
        rw [sumOverSet_insert hw, Finset.card_insert_of_notMem hw, pow_succ']
        have hstep : ∀ x : D.Dom w,
            sumOverSet Z (fun o => ∏ v ∈ insert w Z, c v (o v) * c v (o v))
              (Function.update obs w x) =
            (c w x * c w x) * (2 : ℝ) ^ Z.card := by
          intro x
          have hpull : ∀ o', AgreeOn (Finset.univ \ Z) o' (Function.update obs w x) →
              (∏ v ∈ insert w Z, c v (o' v) * c v (o' v)) =
              (c w x * c w x) * (∏ v ∈ Z, c v (o' v) * c v (o' v)) := by
            intro o' ho'
            rw [Finset.prod_insert hw]
            have hw_eq : o' w = x := by
              have hmem : w ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
              rw [ho' w hmem, Function.update_self]
            rw [hw_eq]
          rw [sumOverSet_congr hpull, sumOverSet_mul_const_left (fun _ _ => rfl), ih]
        simp_rw [hstep, ← Finset.sum_mul, hc_sq_sum w]
    exact hprod_sum (S \ X_T) a₀
  have hpos_gap : 0 < ε ^ S.card * (2 : ℝ) ^ (S \ X_T).card := by positivity
  linarith

/-- **Headline Theorem 2a (Fixed-Domain `|D_v| ≥ 2` Connected-Target Equivalence):** -/
theorem connectedTarget_PGIdentifiableOn_iff
    {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hXY_T : Disjoint X_T Y_T) (hX_ne : X_T.Nonempty)
    (hS_conn : G.IsSingleCComp (G.ancIn (Finset.univ \ Y_T) X_T))
    (hPa_bi : ∀ w ∈ paOut G (G.ancIn (Finset.univ \ Y_T) X_T),
      ∃ s ∈ G.ancIn (Finset.univ \ Y_T) X_T, HasBiEdge G w s)
    (hCard : ∀ v : V, 2 ≤ Fintype.card (D.Dom v)) :
    PGIdentifiableOn G D 𝒟 X_T Y_T ↔ ConnectedTargetCovered G 𝒟 X_T Y_T :=
  ⟨fun h => by
    by_contra hno
    exact connectedTarget_not_PGIdentifiableOn_of_not_covered hXY_T hX_ne hS_conn hPa_bi hCard hno h,
   fun h => (connectedTarget_CrossScope_of_covered hDisjD hXY_T h D).imp_PGIdentifiableOn⟩

/-- **Headline Theorem 2b (All-Domain 4-Way Equivalence for the Connected-Target Class):**
`GeneralTNGenInvIdentifies ↔ CrossScopeIdentifiable ↔ PGIdentifiable ↔ ConnectedTargetCovered`! -/
theorem connectedTarget_allDomain_equiv
    {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hXY_T : Disjoint X_T Y_T) (hX_ne : X_T.Nonempty)
    (hS_conn : G.IsSingleCComp (G.ancIn (Finset.univ \ Y_T) X_T))
    (hPa_bi : ∀ w ∈ paOut G (G.ancIn (Finset.univ \ Y_T) X_T),
      ∃ s ∈ G.ancIn (Finset.univ \ Y_T) X_T, HasBiEdge G w s) :
    (GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T) ∧
    (PGIdentifiable G 𝒟 X_T Y_T ↔ ConnectedTargetCovered G 𝒟 X_T Y_T) := by
  have hPG_cov : PGIdentifiable G 𝒟 X_T Y_T ↔ ConnectedTargetCovered G 𝒟 X_T Y_T :=
    ⟨fun h => by
      by_contra hno
      exact connectedTarget_not_PGIdentifiableOn_of_not_covered hXY_T hX_ne hS_conn hPa_bi
        (fun _ => by simp [binObsDom]) hno (h (binObsDom V)),
     fun h => (connectedTarget_CrossScope_of_covered hDisjD hXY_T h).imp_PGIdentifiable⟩
  refine ⟨⟨GeneralTNGenInvIdentifies.sound,
      fun h => connectedTarget_GeneralTNGenInv_of_covered hDisjD hXY_T (hPG_cov.mp h)⟩,
    ⟨CrossScopeIdentifiable.imp_PGIdentifiable,
      fun h => connectedTarget_CrossScope_of_covered hDisjD hXY_T (hPG_cov.mp h)⟩,
    hPG_cov⟩

end ConnectedTargetDichotomy

/-! ### Part 3: Complete Characterization for One Arbitrary Partial Input & Arbitrary Target -/

section SingleInputArbitraryTarget

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Exact characterization predicate for a single disjoint partial input `(X₁, Y₁)` and an
arbitrary disjoint target `(X_T, Y_T)` on ANY finite semi-Markovian ADMG `G`:
with `S_T := G.ancIn (univ \ Y_T) X_T`, `A_T := S_T ∩ X₁`, and `G_lp := latProjGraph G X₁ Y₁`:
1. `X_T ⊆ X₁`
2. `S_T ⊆ Finset.univ \ Y₁`
3. `paOut G S_T ⊆ X₁ ∪ Y₁`
4. Every c-component `C` of `A_T` in `G_lp` satisfies `ID_Single G_lp C = true`. -/
def SingleInputTargetGood (G : SemiMarkovianGraph V U) (X₁ Y₁ X_T Y_T : Finset V) : Prop :=
  let S_T := G.ancIn (Finset.univ \ Y_T) X_T
  let A_T := S_T ∩ X₁
  let G_lp := latProjGraph G X₁ Y₁
  X_T ⊆ X₁ ∧ S_T ⊆ Finset.univ \ Y₁ ∧ paOut G S_T ⊆ X₁ ∪ Y₁ ∧
  ∀ C ∈ G_lp.ccomps (A_T.subtype (· ∈ X₁)), ID_Single G_lp C = true

/-- Helper: under `X_T ⊆ X₁`, `S_T ⊆ univ \ Y₁`, and `paOut G S_T ⊆ X₁ ∪ Y₁`,
`S_T` equals `latProjBlock G W₁ A_T` where `W₁ := G.ancIn (univ \ Y₁) X₁ \ X₁` and `A_T := S_T ∩ X₁`. -/
lemma singleInput_ST_eq_latProjBlock {G : SemiMarkovianGraph V U} {X₁ Y₁ X_T Y_T : Finset V}
    (hXT_X1 : X_T ⊆ X₁)
    (hST_notY1 : G.ancIn (Finset.univ \ Y₁) X₁ ⊇ G.ancIn (Finset.univ \ Y_T) X_T)
    (hpa : paOut G (G.ancIn (Finset.univ \ Y_T) X_T) ⊆ X₁ ∪ Y₁) :
    let S_T := G.ancIn (Finset.univ \ Y_T) X_T
    let D₁ := G.ancIn (Finset.univ \ Y₁) X₁
    let W₁ := D₁ \ X₁
    S_T = latProjBlock G W₁ (S_T ∩ X₁) := by
  intro S_T D₁ W₁
  apply Finset.Subset.antisymm
  · intro v hvS
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
    by_cases hvX : v ∈ X₁
    · exact Or.inl (Finset.mem_inter.mpr ⟨hvS, hvX⟩)
    · right
      refine ⟨Finset.mem_sdiff.mpr ⟨hST_notY1 hvS, hvX⟩, ?_⟩
      rcases G.mem_ancIn_iff.mp hvS with ⟨x, hx, _, hpath⟩
      have hxX1 : x ∈ X₁ := hXT_X1 (Finset.mem_inter.mp hx).1
      -- Walk along `hpath` until the FIRST vertex in `X₁`!
      have hex : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y_T)) a x → a ∈ S_T →
          ∃ c ∈ S_T ∩ X₁, reachVia G W₁ a c := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
        · intro hxS; exact ⟨x, Finset.mem_inter.mpr ⟨hxS, hxX1⟩, Relation.ReflTransGen.refl⟩
        · intro p q hpq hqx ih hpS
          by_cases hpX : p ∈ X₁
          · exact ⟨p, Finset.mem_inter.mpr ⟨hpS, hpX⟩, Relation.ReflTransGen.refl⟩
          · have hqS : q ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
            rcases ih hqS with ⟨c, hc, hqc⟩
            have hpW : p ∈ W₁ := Finset.mem_sdiff.mpr ⟨hST_notY1 hpS, hpX⟩
            exact ⟨c, hc, Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqc⟩
      exact hex v hpath hvS
  · intro v hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvA | ⟨hvW, c, hcA, hvc⟩
    · exact (Finset.mem_inter.mp hvA).1
    · have hback : ∀ a, reachVia G W₁ a c → a ∈ S_T := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp (Finset.mem_inter.mp hcA).1 ?_
        intro p q ⟨hpW, hpq⟩ _ ih
        by_contra hpS
        have hp_pa : p ∈ paOut G S_T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpS, q, ih, hpq⟩
        have hpXY : p ∈ X₁ ∪ Y₁ := hpa hp_pa
        have hpD1 : p ∈ D₁ := (Finset.mem_sdiff.mp hpW).1
        have hpnotX : p ∉ X₁ := (Finset.mem_sdiff.mp hpW).2
        have hpnotY : p ∉ Y₁ := (Finset.mem_sdiff.mp (G.ancIn_subset _ _ hpD1)).2
        rcases Finset.mem_union.mp hpXY with hX | hY
        · exact hpnotX hX
        · exact hpnotY hY
      exact hback v hvc

/-- Helper: `S_T ⊆ univ \ Y₁` and `X_T ⊆ X₁` implies `S_T ⊆ G.ancIn (univ \ Y₁) X₁`. -/
lemma singleInput_ST_sub_D1 {G : SemiMarkovianGraph V U} {X₁ Y₁ X_T Y_T : Finset V}
    (hXT_X1 : X_T ⊆ X₁) (hST_notY1 : G.ancIn (Finset.univ \ Y_T) X_T ⊆ Finset.univ \ Y₁) :
    G.ancIn (Finset.univ \ Y_T) X_T ⊆ G.ancIn (Finset.univ \ Y₁) X₁ := by
  set S_T := G.ancIn (Finset.univ \ Y_T) X_T
  intro v hv
  rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, _, hpath⟩
  have hxS : x ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, (Finset.mem_inter.mp hx).2, Relation.ReflTransGen.refl⟩
  have hstay : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y_T)) a x →
      Relation.ReflTransGen (G.dirIn (Finset.univ \ Y₁)) a x := by
    intro a hp
    refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
    intro p q hpq hqx ih
    have hpS : p ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
    have hqS : q ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
    exact Relation.ReflTransGen.head ⟨hST_notY1 hpS, hST_notY1 hqS, hpq.2.2⟩ ih
  exact G.mem_ancIn_iff.mpr ⟨x, Finset.mem_inter.mpr
    ⟨hXT_X1 (Finset.mem_inter.mp hx).1, hST_notY1 hxS⟩, hST_notY1 hv, hstay v hpath⟩

/-- Helper: `latProjBlock G W₁` distributes over `A₁ ∪ A₂`, and disjointness/no-cross-latent
of blocks when there is no `latProjBi G W₁` edge between `A₁` and `A₂`. -/
lemma latProjBlock_disjoint_and_noCrossLatent {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {A₁ A₂ : Finset V} (hA1 : A₁ ⊆ X₁) (hA2 : A₂ ⊆ X₁) (hDisjA : Disjoint A₁ A₂)
    (hNoBi : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ latProjBi G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) a b) :
    let W₁ := G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
    Disjoint (latProjBlock G W₁ A₁) (latProjBlock G W₁ A₂) ∧
    NoCrossLatent G (latProjBlock G W₁ A₁) (latProjBlock G W₁ A₂) ∧
    (∀ v ∈ latProjBlock G W₁ A₁ \ A₁, ∀ w ∈ latProjBlock G W₁ A₂, ¬ G.dir v w) ∧
    (∀ v ∈ latProjBlock G W₁ A₂ \ A₂, ∀ w ∈ latProjBlock G W₁ A₁, ¬ G.dir v w) := by
  intro W₁
  have hReach : ∀ v ∈ latProjBlock G W₁ A₁, ∃ a ∈ A₁, reachVia G W₁ v a := by
    intro v hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvA | ⟨_, a, ha, hva⟩
    · exact ⟨v, hvA, Relation.ReflTransGen.refl⟩
    · exact ⟨a, ha, hva⟩
  have hReach2 : ∀ v ∈ latProjBlock G W₁ A₂, ∃ b ∈ A₂, reachVia G W₁ v b := by
    intro v hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvA | ⟨_, b, hb, hvb⟩
    · exact ⟨v, hvA, Relation.ReflTransGen.refl⟩
    · exact ⟨b, hb, hvb⟩
  have hW_disj_X : Disjoint W₁ X₁ := Finset.sdiff_disjoint
  have hDisjP : Disjoint (latProjBlock G W₁ A₁) (latProjBlock G W₁ A₂) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv1 hv2
    rcases hv1 with hvA1 | ⟨hvW, a, ha, hva⟩
    · rcases hv2 with hvA2 | ⟨hvW, _⟩
      · exact Finset.disjoint_left.mp hDisjA hvA1 hvA2
      · exact Finset.disjoint_left.mp hW_disj_X hvW (hA1 hvA1)
    · rcases hv2 with hvA2 | ⟨_, b, hb, hvb⟩
      · exact Finset.disjoint_left.mp hW_disj_X hvW (hA2 hvA2)
      · have hab : a ≠ b := fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb)
        exact hNoBi a ha b hb ⟨hab, Or.inl ⟨v, hvW, hva, hvb⟩⟩
  have hNoLat : NoCrossLatent G (latProjBlock G W₁ A₁) (latProjBlock G W₁ A₂) := by
    intro u ⟨⟨v₁, hv₁, hu₁⟩, ⟨v₂, hv₂, hu₂⟩⟩
    rcases hReach v₁ hv₁ with ⟨a, ha, hva⟩
    rcases hReach2 v₂ hv₂ with ⟨b, hb, hvb⟩
    have hab : a ≠ b := fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb)
    have hne12 : v₁ ≠ v₂ := fun e => Finset.disjoint_left.mp hDisjP hv₁ (e ▸ hv₂)
    rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
    · exact absurd (h1.symm.trans h2) hne12
    · exact hNoBi a ha b hb ⟨hab, Or.inr ⟨u, Or.inl ⟨h1 ▸ hva, h2 ▸ hvb⟩⟩⟩
    · exact hNoBi a ha b hb ⟨hab, Or.inr ⟨u, Or.inr ⟨h1 ▸ hva, h2 ▸ hvb⟩⟩⟩
    · exact absurd (h1.symm.trans h2) hne12
  have hDir12 : ∀ v ∈ latProjBlock G W₁ A₁ \ A₁, ∀ w ∈ latProjBlock G W₁ A₂, ¬ G.dir v w := by
    intro v hv w hw hdir
    obtain ⟨hvP, hvA⟩ := Finset.mem_sdiff.mp hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP
    rcases hvP with hvA' | ⟨hvW, a, ha, hva⟩
    · exact hvA hvA'
    · rcases hReach2 w hw with ⟨b, hb, hwb⟩
      have hab : a ≠ b := fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb)
      exact hNoBi a ha b hb ⟨hab, Or.inl ⟨v, hvW, hva, Relation.ReflTransGen.head ⟨hvW, hdir⟩ hwb⟩⟩
  have hDir21 : ∀ v ∈ latProjBlock G W₁ A₂ \ A₂, ∀ w ∈ latProjBlock G W₁ A₁, ¬ G.dir v w := by
    intro v hv w hw hdir
    obtain ⟨hvP, hvA⟩ := Finset.mem_sdiff.mp hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP
    rcases hvP with hvA' | ⟨hvW, b, hb, hvb⟩
    · exact hvA hvA'
    · rcases hReach w hw with ⟨a, ha, hwa⟩
      have hab : a ≠ b := fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb)
      exact hNoBi a ha b hb ⟨hab, Or.inl ⟨v, hvW, Relation.ReflTransGen.head ⟨hvW, hdir⟩ hwa, hvb⟩⟩
  exact ⟨hDisjP, hNoLat, hDir12, hDir21⟩

/-- Helper: if `f` depends only on `T`, then `sumOverSet Z f` depends only on `T \ Z`. -/
lemma sumOverSet_local {D : ObsDomain V} {Z T : Finset V} {f : ObsAssign D → ℝ}
    (hf : ∀ o₁ o₂, AgreeOn T o₁ o₂ → f o₁ = f o₂)
    {o₁ o₂ : ObsAssign D} (h : AgreeOn (T \ Z) o₁ o₂) :
    sumOverSet Z f o₁ = sumOverSet Z f o₂ := by
  induction Z using Finset.induction_on generalizing o₁ o₂ with
  | empty =>
    rw [sumOverSet_empty, sumOverSet_empty]
    exact hf o₁ o₂ (fun v hv => h v (by simpa using hv))
  | @insert w Z hw ih =>
    rw [sumOverSet_insert hw, sumOverSet_insert hw]
    apply Finset.sum_congr rfl; intro x _
    apply ih
    intro v hv
    obtain ⟨hvT, hvZ⟩ := Finset.mem_sdiff.mp hv
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw, Function.update_of_ne hvw]
      exact h v (Finset.mem_sdiff.mpr ⟨hvT, by simp [hvw, hvZ]⟩)

/-- Product factorization of `csQuery` on a parent-local `CrossScopeDistrictModel` across two
disjoint latent-closed scopes with no hidden cross parents. -/
lemma csQuery_block_mul' {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    {A₁ A₂ P₁ P₂ : Finset V} (hA1 : A₁ ⊆ P₁) (hA2 : A₂ ⊆ P₂)
    (hDisjP : Disjoint P₁ P₂) (hNoLat : NoCrossLatent G P₁ P₂)
    (h12 : ∀ v ∈ P₁ \ A₁, ∀ w ∈ P₂, ¬ G.dir v w)
    (h21 : ∀ v ∈ P₂ \ A₂, ∀ w ∈ P₁, ¬ G.dir v w) (obs : ObsAssign D) :
    sumOverSet ((P₁ ∪ P₂) \ (A₁ ∪ A₂)) (M.q (P₁ ∪ P₂)) obs =
      sumOverSet (P₁ \ A₁) (M.q P₁) obs * sumOverSet (P₂ \ A₂) (M.q P₂) obs := by
  have hcc_union : G.ccomps (P₁ ∪ P₂) = G.ccomps P₁ ∪ G.ccomps P₂ := by
    ext K
    simp only [Finset.mem_union, SemiMarkovianGraph.ccomps, Finset.mem_image]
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
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases hv with hv1 | hv2
      · left; exact ⟨v, hv1, (hstay hDisjP hNoLat v hv1).symm⟩
      · right
        have hEq := hstay hDisjP.symm hNoLat.symm v hv2
        rw [Finset.union_comm] at hEq
        exact ⟨v, hv2, hEq.symm⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, hstay hDisjP hNoLat v hv⟩
      · have hEq := hstay hDisjP.symm hNoLat.symm v hv
        rw [Finset.union_comm] at hEq
        exact ⟨v, Or.inr hv, hEq⟩
  have hcc_disj : Disjoint (G.ccomps P₁) (G.ccomps P₂) := by
    rw [Finset.disjoint_left]; intro K hK1 hK2
    rcases Finset.mem_image.mp hK1 with ⟨v, hv1, rfl⟩
    rcases Finset.mem_image.mp hK2 with ⟨w, hw2, heq⟩
    have hv2 : v ∈ P₂ := G.ccompOf_subset P₂ w (heq.symm ▸ G.mem_ccompOf_self hv1)
    exact Finset.disjoint_left.mp hDisjP hv1 hv2
  have hq_mul : ∀ o, M.q (P₁ ∪ P₂) o = M.q P₁ o * M.q P₂ o := fun o => by
    rw [M.districtFactor (P₁ ∪ P₂) o, hcc_union, Finset.prod_union hcc_disj,
        ← M.districtFactor P₁ o, ← M.districtFactor P₂ o]
  have hSplit : (P₁ ∪ P₂) \ (A₁ ∪ A₂) = (P₁ \ A₁) ∪ (P₂ \ A₂) := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hv1 | hv2, hnot⟩
      · exact Or.inl ⟨hv1, fun h => hnot (Or.inl h)⟩
      · exact Or.inr ⟨hv2, fun h => hnot (Or.inr h)⟩
    · rintro (⟨hv1, hnot1⟩ | ⟨hv2, hnot2⟩)
      · refine ⟨Or.inl hv1, fun h => h.elim hnot1 (fun h2 => Finset.disjoint_left.mp hDisjP hv1 (hA2 h2))⟩
      · refine ⟨Or.inr hv2, fun h => h.elim (fun h1 => Finset.disjoint_left.mp hDisjP (hA1 h1) hv2) hnot2⟩
  have hDisjS : Disjoint (P₁ \ A₁) (P₂ \ A₂) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hDisjP
  rw [hSplit, sumOverSet_union_disjoint hDisjS]
  have hInner : ∀ o, sumOverSet (P₂ \ A₂) (M.q (P₁ ∪ P₂)) o =
      M.q P₁ o * sumOverSet (P₂ \ A₂) (M.q P₂) o := by
    intro o
    rw [sumOverSet_congr (fun o' _ => hq_mul o')]
    apply sumOverSet_mul_const_left
    intro o' ho'
    apply hLoc P₁ o' o
    intro v hv
    apply ho' v
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv2 => ?_⟩
    rcases Finset.mem_union.mp hv with hv1 | hpa
    · exact Finset.disjoint_left.mp hDisjP hv1 (Finset.mem_sdiff.mp hv2).1
    · obtain ⟨_, w, hw1, hdir⟩ := Finset.mem_filter.mp hpa
      exact h21 v hv2 w hw1 hdir
  rw [sumOverSet_congr (fun o _ => hInner o)]
  apply sumOverSet_mul_const_right
  intro o' ho'
  apply sumOverSet_local (T := P₂ ∪ paSet G P₂) (fun a b hab => hLoc P₂ a b hab)
  intro v hv
  obtain ⟨hvT, hv2⟩ := Finset.mem_sdiff.mp hv
  apply ho' v
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hv1 => ?_⟩
  rcases Finset.mem_union.mp hvT with hvP2 | hpa
  · exact Finset.disjoint_left.mp hDisjP (Finset.mem_sdiff.mp hv1).1 hvP2
  · obtain ⟨_, w, hw2, hdir⟩ := Finset.mem_filter.mp hpa
    exact h12 v hv1 w hw2 hdir

/-- Soundness of `r2` (latent-projected c-component extraction) on parent-local
`CrossScopeDistrictModel`s via topological prefix-ratio induction! -/
theorem crossScope_r2_eq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {B P_B C : Finset V} (hBP : B ⊆ P_B) (_hAnc : G.ancIn P_B B = P_B)
    (hC_closed : PGIDHorizon.latProjCCompOfSet G (P_B \ B) B C = C)
    (heq : ∀ obs, sumOverSet (P_B \ B) (M₁.q P_B) obs = sumOverSet (P_B \ B) (M₂.q P_B) obs) :
    ∀ obs,
      sumOverSet (latProjBlock G (P_B \ B) C \ C) (M₁.q (latProjBlock G (P_B \ B) C)) obs =
      sumOverSet (latProjBlock G (P_B \ B) C \ C) (M₂.q (latProjBlock G (P_B \ B) C)) obs := by
  classical
  set W := P_B \ B
  set P_C := latProjBlock G W C
  have hCB : C ⊆ B := by
    intro v hv; rw [← hC_closed] at hv
    exact PGIDHorizon.latProjCCompOfSet_subset G W B C hv
  have hNoBi : ∀ a ∈ C, ∀ b ∈ B \ C, ¬ latProjBi G W a b := by
    intro a ha b hb hbi
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hb).1
    have hbC : b ∈ C := by
      rw [← hC_closed]
      have ha' : a ∈ PGIDHorizon.latProjCCompOfSet G W B C := hC_closed.symm ▸ ha
      rcases (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp ha' with ⟨x, hx, hp⟩
      exact (PGIDHorizon.mem_latProjCCompOfSet_iff G).mpr
        ⟨x, hx, Relation.ReflTransGen.tail hp ⟨hCB ha, hbB, hbi⟩⟩
    exact (Finset.mem_sdiff.mp hb).2 hbC
  -- Build a topological list `L` of `P_B` and restrict to `L_B := L.filter (· ∈ B)`!
  rcases G.exists_topo_list P_B with ⟨L_all, hnd_all, hmem_all, hord_all⟩
  let L := L_all.filter (· ∈ B)
  have hnd : L.Nodup := hnd_all.filter _
  have hmem : ∀ v, v ∈ L ↔ v ∈ B := fun v => by
    simp only [L, List.mem_filter, decide_eq_true_eq, hmem_all]
    exact ⟨fun h => h.2, fun h => ⟨hBP h, h⟩⟩
  -- Key property of `L`: every `m ≤ L.length` prefix `Pref m := listPrefix L m` is ancestral
  -- for `latProjDir G W` inside `B`, so `G.ancIn P_B (Pref m) ∩ B = Pref m`!
  have hPref_anc : ∀ m : ℕ, G.ancIn P_B (CausalModel.listPrefix L m) ∩ B =
      CausalModel.listPrefix L m := by
    intro m
    have hPref_subB : CausalModel.listPrefix L m ⊆ B := fun v hv =>
      (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    apply Finset.Subset.antisymm _ (Finset.subset_inter
      (G.subset_ancIn (hPref_subB.trans hBP)) hPref_subB)
    intro v hv
    obtain ⟨hvAnc, hvB⟩ := Finset.mem_inter.mp hv
    rcases G.mem_ancIn_iff.mp hvAnc with ⟨x, hx, _, hpath⟩
    have hxPref : x ∈ CausalModel.listPrefix L m := (Finset.mem_inter.mp hx).1
    -- Index of `v` in `L_all` is ≤ index of `x` in `L_all`!
    have hidx_le : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a x →
        L_all.idxOf a ≤ L_all.idxOf x := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (le_refl _) ?_
      intro p q hpq _ ih
      have hlt : L_all.idxOf p < L_all.idxOf q := topo_list_idxOf_lt hmem_all hord_all hpq.1 hpq.2.1 hpq.2.2
      omega
    have hle_all := hidx_le v hpath
    -- Monotonicity of `idxOf` under `List.filter` on a nodup list!
    have hle_L : L.idxOf v ≤ L.idxOf x := by
      have hfilt_mono : ∀ (l : List V) (p : V → Bool), l.Nodup →
          ∀ a b, a ∈ l.filter p → b ∈ l.filter p → l.idxOf a ≤ l.idxOf b →
          (l.filter p).idxOf a ≤ (l.filter p).idxOf b := by
        intro l p
        induction l with
        | nil => intro _ _ _ h; simp at h
        | cons hd tl ih =>
          intro hnd' a b ha hb hle
          rcases List.nodup_cons.mp hnd' with ⟨hnot, hnd_tl⟩
          by_cases hp : p hd = true
          · rw [List.filter_cons_of_pos hp] at ha hb ⊢
            by_cases ha_hd : a = hd
            · subst ha_hd; simp
            · have hb_hd : b ≠ hd := by
                intro e; subst b
                have h0 : (hd :: tl).idxOf hd = 0 := List.idxOf_cons_self
                have hgt : 0 < (hd :: tl).idxOf a := by
                  rw [List.idxOf_cons_ne _ (Ne.symm ha_hd)]; omega
                omega
              rw [List.idxOf_cons_ne _ (Ne.symm ha_hd), List.idxOf_cons_ne _ (Ne.symm hb_hd)] at hle ⊢
              have ha_tl : a ∈ tl.filter p := (List.mem_cons.mp ha).resolve_left ha_hd
              have hb_tl : b ∈ tl.filter p := (List.mem_cons.mp hb).resolve_left hb_hd
              exact Nat.succ_le_succ (ih hnd_tl a b ha_tl hb_tl (Nat.le_of_succ_le_succ hle))
          · rw [List.filter_cons_of_neg hp] at ha hb ⊢
            have ha_hd : a ≠ hd := fun e => hnot (e ▸ (List.mem_filter.mp ha).1)
            have hb_hd : b ≠ hd := fun e => hnot (e ▸ (List.mem_filter.mp hb).1)
            rw [List.idxOf_cons_ne _ (Ne.symm ha_hd), List.idxOf_cons_ne _ (Ne.symm hb_hd)] at hle
            exact ih hnd_tl a b ha hb (Nat.le_of_succ_le_succ hle)
      exact hfilt_mono L_all (· ∈ B) hnd_all v x ((hmem v).mpr hvB) ((hmem x).mpr (hPref_subB hxPref)) hle_all
    have hx_lt : L.idxOf x < m := by
      have hx_mem : x ∈ L.take m := List.mem_toFinset.mp hxPref
      rcases List.mem_iff_getElem.mp hx_mem with ⟨i, hi, heq_i⟩
      have hi_lt : i < L.length := lt_of_lt_of_le hi (List.length_take_le' m L)
      have hget : L[i]'hi_lt = x := by rw [← List.getElem_take (i := i)]; exact heq_i
      have hidx_eq : L.idxOf x = i := by rw [← hget]; exact List.Nodup.idxOf_getElem hnd i hi_lt
      have hi_m : i < m := lt_of_lt_of_le hi (List.length_take_le m L)
      omega
    have hv_lt : L.idxOf v < (L.take m).length := by
      rw [List.length_take]; exact lt_min (lt_of_le_of_lt hle_L hx_lt) (List.idxOf_lt_length_iff.mpr ((hmem v).mpr hvB))
    refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨L.idxOf v, hv_lt, ?_⟩)
    rw [List.getElem_take]
    exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem v).mpr hvB))
  -- Now prove by induction on `m` that `M₁` and `M₂` agree on `Q_m ∩ P_C`!
  -- Wait: for EVERY `m`, `Q_m := G.ancIn P_B (Pref m)` splits cleanly into `Q_m ∩ P_C` and `Q_m \ P_C`!
  have hSplitQ : ∀ m : ℕ,
      let Pref := CausalModel.listPrefix L m
      let Q := G.ancIn P_B Pref
      Q = latProjBlock G W (Pref ∩ C) ∪ latProjBlock G W (Pref \ C) ∧
      Disjoint (latProjBlock G W (Pref ∩ C)) (latProjBlock G W (Pref \ C)) ∧
      NoCrossLatent G (latProjBlock G W (Pref ∩ C)) (latProjBlock G W (Pref \ C)) ∧
      (∀ v ∈ latProjBlock G W (Pref ∩ C) \ (Pref ∩ C),
        ∀ w ∈ latProjBlock G W (Pref \ C), ¬ G.dir v w) ∧
      (∀ v ∈ latProjBlock G W (Pref \ C) \ (Pref \ C),
        ∀ w ∈ latProjBlock G W (Pref ∩ C), ¬ G.dir v w) := by
    intro m Pref Q
    have hPref_subB : Pref ⊆ B := fun v hv =>
      (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    -- First show `Q = latProjBlock G W Pref`!
    have hQ_eq_blk : Q = latProjBlock G W Pref := by
      apply Finset.Subset.antisymm
      · intro v hvQ
        simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
        by_cases hvB : v ∈ B
        · left; change v ∈ CausalModel.listPrefix L m; rw [← hPref_anc m]; exact Finset.mem_inter.mpr ⟨hvQ, hvB⟩
        · right
          have hvPB : v ∈ P_B := G.ancIn_subset P_B Pref hvQ
          refine ⟨Finset.mem_sdiff.mpr ⟨hvPB, hvB⟩, ?_⟩
          rcases G.mem_ancIn_iff.mp hvQ with ⟨x, hx, _, hpath⟩
          have hxPref : x ∈ Pref := (Finset.mem_inter.mp hx).1
          have hex : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a x → a ∈ Q →
              ∃ c ∈ Pref, reachVia G W a c := by
            intro a hp
            refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
            · intro _; exact ⟨x, hxPref, Relation.ReflTransGen.refl⟩
            · intro p q hpq hqx ih hpQ
              by_cases hpB : p ∈ B
              · refine ⟨p, ?_, Relation.ReflTransGen.refl⟩
                change p ∈ CausalModel.listPrefix L m; rw [← hPref_anc m]; exact Finset.mem_inter.mpr ⟨hpQ, hpB⟩
              · have hqQ : q ∈ Q := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                rcases ih hqQ with ⟨c, hc, hqc⟩
                exact ⟨c, hc, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpq.1, hpB⟩, hpq.2.2⟩ hqc⟩
          exact hex v hpath hvQ
      · intro v hv
        simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
        rcases hv with hvP | ⟨_, c, hcP, hvc⟩
        · exact G.subset_ancIn (hPref_subB.trans hBP) hvP
        · refine Relation.ReflTransGen.head_induction_on hvc
            (G.subset_ancIn (hPref_subB.trans hBP) hcP) ?_
          intro p q ⟨hpW, hpq⟩ _ ih
          exact G.ancIn_closed (Finset.mem_sdiff.mp hpW).1 ih hpq
    have hBlk_union : latProjBlock G W Pref =
        latProjBlock G W (Pref ∩ C) ∪ latProjBlock G W (Pref \ C) := by
      ext v; simp only [latProjBlock, Finset.mem_union, Finset.mem_filter, Finset.mem_inter,
        Finset.mem_sdiff]
      constructor
      · rintro (hv | ⟨hvW, c, hcP, hvc⟩)
        · by_cases hvC : v ∈ C
          · exact Or.inl (Or.inl ⟨hv, hvC⟩)
          · exact Or.inr (Or.inl ⟨hv, hvC⟩)
        · by_cases hcC : c ∈ C
          · exact Or.inl (Or.inr ⟨hvW, c, ⟨hcP, hcC⟩, hvc⟩)
          · exact Or.inr (Or.inr ⟨hvW, c, ⟨hcP, hcC⟩, hvc⟩)
      · rintro ((⟨hv, _⟩ | ⟨hvW, c, ⟨hcP, _⟩, hvc⟩) | (⟨hv, _⟩ | ⟨hvW, c, ⟨hcP, _⟩, hvc⟩))
        · exact Or.inl hv
        · exact Or.inr ⟨hvW, c, hcP, hvc⟩
        · exact Or.inl hv
        · exact Or.inr ⟨hvW, c, hcP, hvc⟩
    have hNoBi_m : ∀ a ∈ Pref ∩ C, ∀ b ∈ Pref \ C, ¬ latProjBi G W a b := fun a ha b hb =>
      hNoBi a (Finset.mem_inter.mp ha).2 b
        (Finset.mem_sdiff.mpr ⟨hPref_subB (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩)
    -- Repeat the 4 block properties for `W` directly:
    have hReach1 : ∀ v ∈ latProjBlock G W (Pref ∩ C), ∃ a ∈ Pref ∩ C, reachVia G W v a := by
      intro v hv; simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvA | ⟨_, a, ha, hva⟩
      · exact ⟨v, hvA, Relation.ReflTransGen.refl⟩
      · exact ⟨a, ha, hva⟩
    have hReach2 : ∀ v ∈ latProjBlock G W (Pref \ C), ∃ b ∈ Pref \ C, reachVia G W v b := by
      intro v hv; simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvA | ⟨_, b, hb, hvb⟩
      · exact ⟨v, hvA, Relation.ReflTransGen.refl⟩
      · exact ⟨b, hb, hvb⟩
    have hDisjA : Disjoint (Pref ∩ C) (Pref \ C) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hDisjP : Disjoint (latProjBlock G W (Pref ∩ C)) (latProjBlock G W (Pref \ C)) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv1 hv2
      rcases hv1 with hvA1 | ⟨hvW, a, ha, hva⟩
      · rcases hv2 with hvA2 | ⟨hvW, _⟩
        · exact Finset.disjoint_left.mp hDisjA hvA1 hvA2
        · exact (Finset.mem_sdiff.mp hvW).2 (hPref_subB (Finset.mem_inter.mp hvA1).1)
      · rcases hv2 with hvA2 | ⟨_, b, hb, hvb⟩
        · exact (Finset.mem_sdiff.mp hvW).2 (hPref_subB (Finset.mem_sdiff.mp hvA2).1)
        · have hab : a ≠ b := fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb)
          exact hNoBi_m a ha b hb ⟨hab, Or.inl ⟨v, hvW, hva, hvb⟩⟩
    have hNoLat : NoCrossLatent G (latProjBlock G W (Pref ∩ C)) (latProjBlock G W (Pref \ C)) := by
      intro u ⟨⟨v₁, hv₁, hu₁⟩, ⟨v₂, hv₂, hu₂⟩⟩
      rcases hReach1 v₁ hv₁ with ⟨a, ha, hva⟩
      rcases hReach2 v₂ hv₂ with ⟨b, hb, hvb⟩
      have hab : a ≠ b := fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb)
      have hne12 : v₁ ≠ v₂ := fun e => Finset.disjoint_left.mp hDisjP hv₁ (e ▸ hv₂)
      rcases hu₁ with h1 | h1 <;> rcases hu₂ with h2 | h2
      · exact absurd (h1.symm.trans h2) hne12
      · exact hNoBi_m a ha b hb ⟨hab, Or.inr ⟨u, Or.inl ⟨h1 ▸ hva, h2 ▸ hvb⟩⟩⟩
      · exact hNoBi_m a ha b hb ⟨hab, Or.inr ⟨u, Or.inr ⟨h1 ▸ hva, h2 ▸ hvb⟩⟩⟩
      · exact absurd (h1.symm.trans h2) hne12
    have hDir12 : ∀ v ∈ latProjBlock G W (Pref ∩ C) \ (Pref ∩ C),
        ∀ w ∈ latProjBlock G W (Pref \ C), ¬ G.dir v w := by
      intro v hv w hw hdir
      obtain ⟨hvP, hvA⟩ := Finset.mem_sdiff.mp hv
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP
      rcases hvP with hvA' | ⟨hvW, a, ha, hva⟩
      · exact hvA hvA'
      · rcases hReach2 w hw with ⟨b, hb, hwb⟩
        exact hNoBi_m a ha b hb ⟨fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb),
          Or.inl ⟨v, hvW, hva, Relation.ReflTransGen.head ⟨hvW, hdir⟩ hwb⟩⟩
    have hDir21 : ∀ v ∈ latProjBlock G W (Pref \ C) \ (Pref \ C),
        ∀ w ∈ latProjBlock G W (Pref ∩ C), ¬ G.dir v w := by
      intro v hv w hw hdir
      obtain ⟨hvP, hvA⟩ := Finset.mem_sdiff.mp hv
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP
      rcases hvP with hvA' | ⟨hvW, b, hb, hvb⟩
      · exact hvA hvA'
      · rcases hReach1 w hw with ⟨a, ha, hwa⟩
        exact hNoBi_m a ha b hb ⟨fun e => Finset.disjoint_left.mp hDisjA ha (e ▸ hb),
          Or.inl ⟨v, hvW, Relation.ReflTransGen.head ⟨hvW, hdir⟩ hwa, hvb⟩⟩
    exact ⟨hQ_eq_blk.trans hBlk_union, hDisjP, hNoLat, hDir12, hDir21⟩
  -- For every `m`, `M₁` and `M₂` agree on `sumOverSet (Q_m \ Pref_m) (M_i.q Q_m)` by summing `heq` over `B \ Pref_m`!
  have hPref_eq : ∀ m : ℕ, ∀ obs,
      let Pref := CausalModel.listPrefix L m
      let Q := G.ancIn P_B Pref
      sumOverSet (Q \ Pref) (M₁.q Q) obs = sumOverSet (Q \ Pref) (M₂.q Q) obs := by
    intro m obs Pref Q
    have hPref_subB : Pref ⊆ B := fun v hv =>
      (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
    have hQ_sub : Q ⊆ P_B := G.ancIn_subset P_B Pref
    have hQ_anc : G.ancIn P_B Q = Q := ancIn_self_ancIn P_B Pref
    have hRel : ∀ (M : CrossScopeDistrictModel G D),
        sumOverSet (Q \ Pref) (M.q Q) obs =
        sumOverSet (B \ Pref) (sumOverSet (P_B \ B) (M.q P_B)) obs := by
      intro M
      have h1 : (B \ Pref) ∪ (P_B \ B) = (Q \ Pref) ∪ (P_B \ Q) := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hvB, hvP⟩ | ⟨hvPB, hvB⟩)
          · by_cases hvQ : v ∈ Q
            · exact Or.inl ⟨hvQ, hvP⟩
            · exact Or.inr ⟨hBP hvB, hvQ⟩
          · by_cases hvQ : v ∈ Q
            · exact Or.inl ⟨hvQ, fun h => hvB (hPref_subB h)⟩
            · exact Or.inr ⟨hvPB, hvQ⟩
        · rintro (⟨hvQ, hvP⟩ | ⟨hvPB, hvQ⟩)
          · by_cases hvB : v ∈ B
            · exact Or.inl ⟨hvB, hvP⟩
            · exact Or.inr ⟨hQ_sub hvQ, hvB⟩
          · by_cases hvB : v ∈ B
            · exact Or.inl ⟨hvB, fun h => hvQ (G.subset_ancIn (hPref_subB.trans hBP) h)⟩
            · exact Or.inr ⟨hvPB, hvB⟩
      have hd1 : Disjoint (B \ Pref) (P_B \ B) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      have hd2 : Disjoint (Q \ Pref) (P_B \ Q) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [← sumOverSet_union_disjoint hd1, h1, sumOverSet_union_disjoint hd2]
      apply sumOverSet_congr; intro o _
      exact (M.ancMarginal hQ_sub hQ_anc o).symm
    rw [hRel M₁, hRel M₂]
    exact sumOverSet_congr (fun o _ => heq o)
  -- Induction on `m ≤ L.length`!
  have hind : ∀ m : ℕ, m ≤ L.length → ∀ obs,
      let Pref := CausalModel.listPrefix L m
      sumOverSet (latProjBlock G W (Pref ∩ C) \ (Pref ∩ C))
        (M₁.q (latProjBlock G W (Pref ∩ C))) obs =
      sumOverSet (latProjBlock G W (Pref ∩ C) \ (Pref ∩ C))
        (M₂.q (latProjBlock G W (Pref ∩ C))) obs := by
    intro m
    induction m with
    | zero =>
      intro _ obs
      have h0 : CausalModel.listPrefix L 0 = ∅ := CausalModel.listPrefix_zero L
      have hb0 : latProjBlock G W ∅ = ∅ := by simp [latProjBlock]
      simp only [h0, Finset.empty_inter, hb0, Finset.sdiff_self, sumOverSet_empty]
      have hq0 : ∀ (M : CrossScopeDistrictModel G D), M.q ∅ obs = 1 := fun M => by
        have := M.districtFactor ∅ obs
        have hc0 : G.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
        rw [hc0, Finset.prod_empty] at this; exact this
      rw [hq0 M₁, hq0 M₂]
    | succ k ih =>
      intro hk obs
      have hk_lt : k < L.length := Nat.lt_of_succ_le hk
      have hPref_succ : CausalModel.listPrefix L (k + 1) =
          insert L[k] (CausalModel.listPrefix L k) := CausalModel.listPrefix_succ hk_lt
      set Pref_k := CausalModel.listPrefix L k
      set Pref_s := CausalModel.listPrefix L (k + 1)
      by_cases hvC : L[k] ∈ C
      · -- `L[k] ∈ C`: `Pref_s \ C = Pref_k \ C` (unchanged!), so ratio cancels the `\ C` factor!
        have hsdiff_eq : Pref_s \ C = Pref_k \ C := by
          ext v; simp only [Pref_s, hPref_succ, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hv, hvnotC⟩
            · exact absurd hvC hvnotC
            · exact ⟨hv, hvnotC⟩
          · rintro ⟨hv, hvnotC⟩; exact ⟨Or.inr hv, hvnotC⟩
        have hfac_k := hSplitQ k
        have hfac_s := hSplitQ (k + 1)
        have hEq_k := hPref_eq k obs
        have hEq_s := hPref_eq (k + 1) obs
        dsimp only at hfac_k hfac_s hEq_k hEq_s
        have hU_k : CausalModel.listPrefix L k = (CausalModel.listPrefix L k ∩ C) ∪ (CausalModel.listPrefix L k \ C) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hU_s : CausalModel.listPrefix L (k + 1) = (CausalModel.listPrefix L (k + 1) ∩ C) ∪ (CausalModel.listPrefix L (k + 1) \ C) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        have hm1_k := csQuery_block_mul' M₁ hLoc₁
          (PGIDHorizon.subset_latProjBlock G W _) (PGIDHorizon.subset_latProjBlock G W _)
          hfac_k.2.1 hfac_k.2.2.1 hfac_k.2.2.2.1 hfac_k.2.2.2.2 obs
        have hm2_k := csQuery_block_mul' M₂ hLoc₂
          (PGIDHorizon.subset_latProjBlock G W _) (PGIDHorizon.subset_latProjBlock G W _)
          hfac_k.2.1 hfac_k.2.2.1 hfac_k.2.2.2.1 hfac_k.2.2.2.2 obs
        have hm1_s := csQuery_block_mul' M₁ hLoc₁
          (PGIDHorizon.subset_latProjBlock G W _) (PGIDHorizon.subset_latProjBlock G W _)
          hfac_s.2.1 hfac_s.2.2.1 hfac_s.2.2.2.1 hfac_s.2.2.2.2 obs
        have hm2_s := csQuery_block_mul' M₂ hLoc₂
          (PGIDHorizon.subset_latProjBlock G W _) (PGIDHorizon.subset_latProjBlock G W _)
          hfac_s.2.1 hfac_s.2.2.1 hfac_s.2.2.2.1 hfac_s.2.2.2.2 obs
        simp only [Pref_k, Pref_s] at hm1_k hm2_k hm1_s hm2_s hsdiff_eq
        rw [← hU_k] at hm1_k hm2_k
        rw [← hU_s] at hm1_s hm2_s
        rw [hfac_k.1, hm1_k, hm2_k] at hEq_k
        rw [hfac_s.1, hm1_s, hm2_s, hsdiff_eq] at hEq_s
        have hIH := ih (Nat.le_of_lt hk_lt) obs
        have hpos_C1 : 0 < sumOverSet (latProjBlock G W (Pref_k ∩ C) \ (Pref_k ∩ C))
            (M₁.q (latProjBlock G W (Pref_k ∩ C))) obs :=
          sumOverSet_pos (fun o => M₁.pos _ o) obs
        have hpos_R1 : 0 < sumOverSet (latProjBlock G W (Pref_k \ C) \ (Pref_k \ C))
            (M₁.q (latProjBlock G W (Pref_k \ C))) obs :=
          sumOverSet_pos (fun o => M₁.pos _ o) obs
        rw [← hIH] at hEq_k
        have hR_eq := mul_left_cancel₀ (ne_of_gt hpos_C1) hEq_k
        rw [← hR_eq] at hEq_s
        exact mul_right_cancel₀ (ne_of_gt hpos_R1) hEq_s
      · -- `L[k] ∉ C`: `Pref_s ∩ C = Pref_k ∩ C` (unchanged!)
        have hinter_eq : Pref_s ∩ C = Pref_k ∩ C := by
          ext v; simp only [Pref_s, hPref_succ, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hv, hvC'⟩
            · exact absurd hvC' hvC
            · exact ⟨hv, hvC'⟩
          · rintro ⟨hv, hvC'⟩; exact ⟨Or.inr hv, hvC'⟩
        dsimp only
        rw [hinter_eq]
        exact ih (Nat.le_of_lt hk_lt) obs
  -- Evaluate `hind` at `m = L.length`, where `Pref = B` and `B ∩ C = C`!
  intro obs
  have hfull : CausalModel.listPrefix L L.length = B := by
    rw [CausalModel.listPrefix_length]
    ext v; simp [hmem]
  have h := hind L.length (le_refl _) obs
  dsimp only at h
  rw [hfull, Finset.inter_eq_right.mpr hCB] at h
  exact h

/-- Helper: single c-component `C_lp` in `G_lp` with `ID_Single G_lp C_lp = true` yields BOTH
`TCDerivable G {(X₁, Y₁)} C (latProjBlock G W₁ C)` AND `CrossScope` agreement on `(C, latProjBlock G W₁ C)`! -/
private lemma singleInput_ccomp_derivable_and_cs {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (hDisj : Disjoint X₁ Y₁)
    {C_lp : Finset (Vlp X₁)} (_hC_single : (latProjGraph G X₁ Y₁).IsSingleCComp C_lp)
    (hid : ID_Single (latProjGraph G X₁ Y₁) C_lp = true) :
    let D₁ := G.ancIn (Finset.univ \ Y₁) X₁
    let W₁ := D₁ \ X₁
    let C := C_lp.image Subtype.val
    TCDerivable G {(X₁, Y₁)} C (latProjBlock G W₁ C) ∧
    (∀ (D : ObsDomain V) (M₁ M₂ : CrossScopeDistrictModel G D),
      IsParentLocal M₁ → IsParentLocal M₂ →
      (∀ obs, csQuery M₁ X₁ Y₁ obs = csQuery M₂ X₁ Y₁ obs) →
      ∀ obs,
        sumOverSet (latProjBlock G W₁ C \ C) (M₁.q (latProjBlock G W₁ C)) obs =
        sumOverSet (latProjBlock G W₁ C \ C) (M₂.q (latProjBlock G W₁ C)) obs) := by
  classical
  set Glp := latProjGraph G X₁ Y₁
  set D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  set W₁ := D₁ \ X₁
  have hX1_P1 : X₁ ⊆ Finset.univ \ Y₁ := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩
  have hX1_D1 : X₁ ⊆ D₁ := G.subset_ancIn hX1_P1
  -- Auxiliary: for any `A_lp : Finset (Vlp X₁)` with `A := A_lp.image val`,
  -- `latProjBlock G W₁ A = G.ancIn D₁ A` when `A` is closed under `latProjDir`? Not needed:
  -- simply maintain `P_A = latProjBlock G W₁ A` at EVERY step `n`!
  have hD1_eq_blk : D₁ = latProjBlock G W₁ X₁ := by
    apply Finset.Subset.antisymm
    · intro v hvD
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
      by_cases hvX : v ∈ X₁
      · exact Or.inl hvX
      · right
        refine ⟨Finset.mem_sdiff.mpr ⟨hvD, hvX⟩, ?_⟩
        rcases G.mem_ancIn_iff.mp hvD with ⟨x, hx, _, hpath⟩
        have hex : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y₁)) a x → a ∈ D₁ →
            ∃ c ∈ X₁, reachVia G W₁ a c := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
          · intro _; exact ⟨x, (Finset.mem_inter.mp hx).1, Relation.ReflTransGen.refl⟩
          · intro p q hpq hqx ih hpD
            by_cases hpX : p ∈ X₁
            · exact ⟨p, hpX, Relation.ReflTransGen.refl⟩
            · have hqD : q ∈ D₁ := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
              rcases ih hqD with ⟨c, hc, hqc⟩
              exact ⟨c, hc, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpD, hpX⟩, hpq.2.2⟩ hqc⟩
        exact hex v hpath hvD
    · intro v hv
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvX | ⟨hvW, _⟩
      · exact hX1_D1 hvX
      · exact (Finset.mem_sdiff.mp hvW).1
  have hinv : ∀ n : ℕ,
      let A_lp := (idStep Glp C_lp)^[n] Finset.univ
      let A := A_lp.image Subtype.val
      let P_A := latProjBlock G W₁ A
      C_lp ⊆ A_lp ∧
      TCDerivable G {(X₁, Y₁)} A P_A ∧
      (∀ (D : ObsDomain V) (M₁ M₂ : CrossScopeDistrictModel G D),
        IsParentLocal M₁ → IsParentLocal M₂ →
        (∀ obs, csQuery M₁ X₁ Y₁ obs = csQuery M₂ X₁ Y₁ obs) →
        ∀ obs, sumOverSet (P_A \ A) (M₁.q P_A) obs = sumOverSet (P_A \ A) (M₂.q P_A) obs) := by
    intro n
    induction n with
    | zero =>
      have himg : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
      simp only [Function.iterate_zero, id_eq, himg, ← hD1_eq_blk]
      refine ⟨Finset.subset_univ C_lp, ?_, ?_⟩
      · exact TCDerivable.canon_down hX1_P1
          (TCDerivable.input (Finset.mem_singleton_self (X₁, Y₁)) hDisj)
      · intro D M₁ M₂ _ _ heq obs
        rw [← csQuery_eq_anc M₁ hDisj obs, ← csQuery_eq_anc M₂ hDisj obs]
        exact heq obs
    | succ n ih =>
      rcases ih with ⟨hCA_lp, hderA, hcsA⟩
      rw [Function.iterate_succ_apply']
      set A_lp := (idStep Glp C_lp)^[n] Finset.univ
      set B_lp := Glp.ancIn A_lp C_lp
      set C'_lp := idStep Glp C_lp A_lp
      set A := A_lp.image Subtype.val
      set B := B_lp.image Subtype.val
      set C' := C'_lp.image Subtype.val
      set P_A := latProjBlock G W₁ A
      set P_B := latProjBlock G W₁ B
      set P_C' := latProjBlock G W₁ C'
      have hC_B : C_lp ⊆ B_lp := Glp.subset_ancIn hCA_lp
      have hC_C' : C_lp ⊆ C'_lp := Glp.subset_ccompOfSet hC_B
      have hBA_lp : B_lp ⊆ A_lp := Glp.ancIn_subset A_lp C_lp
      have hCB_lp : C'_lp ⊆ B_lp := Glp.ccompOfSet_subset B_lp C_lp
      have hBA : B ⊆ A := Finset.image_subset_image hBA_lp
      have hCB : C' ⊆ B := Finset.image_subset_image hCB_lp
      have hA_PA : A ⊆ P_A := PGIDHorizon.subset_latProjBlock G W₁ A
      have hB_PB : B ⊆ P_B := PGIDHorizon.subset_latProjBlock G W₁ B
      have hA_X1 : A ⊆ X₁ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2
      have hB_X1 : B ⊆ X₁ := hBA.trans hA_X1
      -- Show `G.ancIn P_A B = P_B`!
      have hAnc_PA_B : G.ancIn P_A B = P_B := by
        apply Finset.Subset.antisymm
        · intro v hv
          rcases G.mem_ancIn_iff.mp hv with ⟨b, hb, _, hpath⟩
          have hbB : b ∈ B := (Finset.mem_inter.mp hb).1
          -- Walk along `hpath` in `P_A`: every vertex `a ∈ A` on `hpath` reaches `b ∈ B` via `latProjDir`!
          have hwalk : ∀ u, Relation.ReflTransGen (G.dirIn P_A) u b → u ∈ P_B := by
            intro u hp
            refine Relation.ReflTransGen.head_induction_on hp (hB_PB hbB) ?_
            intro p q hpq hqb ihq
            -- Either `p ∈ A` or `p ∈ W₁`!
            have hpPA : p ∈ P_A := hpq.1
            simp only [P_A, latProjBlock, Finset.mem_union, Finset.mem_filter] at hpPA
            rcases hpPA with hpA | ⟨hpW, _⟩
            · -- `p ∈ A`, `q ∈ P_B`, `G.dir p q`! Since `q ∈ P_B`, `q` reaches some `b' ∈ B` via `W₁`,
              -- so `latProjDir G W₁ p b'`, hence `p ∈ B` (since `B_lp = Glp.ancIn A_lp C_lp`)!
              have hqReach : ∃ b' ∈ B, reachVia G W₁ q b' := by
                simp only [P_B, latProjBlock, Finset.mem_union, Finset.mem_filter] at ihq
                rcases ihq with hqB | ⟨_, b', hb', hqb'⟩
                · exact ⟨q, hqB, Relation.ReflTransGen.refl⟩
                · exact ⟨b', hb', hqb'⟩
              rcases hqReach with ⟨b', hb', hqb'⟩
              rcases Finset.mem_image.mp hpA with ⟨p_lp, hp_lp, rfl⟩
              rcases Finset.mem_image.mp hb' with ⟨b'_lp, hb'_lp, rfl⟩
              have hdir_lp : Glp.dir p_lp b'_lp := by
                change SingleInputLatProj.latProjDir G W₁ p_lp.1 b'_lp.1
                have hne : p_lp.1 ≠ b'_lp.1 := fun e =>
                  G.acyclic p_lp.1 (Relation.TransGen.head' hpq.2.2
                    (e ▸ reachVia_reflTransGen_dir hqb'))
                exact ⟨hne, q, hpq.2.2, hqb'⟩
              have hp_in_B : p_lp ∈ B_lp := Glp.ancIn_closed hp_lp hb'_lp hdir_lp
              exact hB_PB (Finset.mem_image.mpr ⟨p_lp, hp_in_B, rfl⟩)
            · -- `p ∈ W₁`, `G.dir p q`, `q ∈ P_B` → `p ∈ P_B`!
              simp only [P_B, latProjBlock, Finset.mem_union, Finset.mem_filter] at ihq ⊢
              rcases ihq with hqB | ⟨_, b', hb', hqb'⟩
              · exact Or.inr ⟨hpW, q, hqB, Relation.ReflTransGen.single ⟨hpW, hpq.2.2⟩⟩
              · exact Or.inr ⟨hpW, b', hb', Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqb'⟩
          exact hwalk v hpath
        · intro v hv
          simp only [P_B, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
          rcases hv with hvB | ⟨hvW, b, hbB, hvb⟩
          · exact G.subset_ancIn (hBA.trans hA_PA) hvB
          · refine Relation.ReflTransGen.head_induction_on hvb
              (G.subset_ancIn (hBA.trans hA_PA) hbB) ?_
            intro p q ⟨hpW, hpq⟩ hqb ihq
            have hpPA : p ∈ P_A := by
              simp only [P_A, latProjBlock, Finset.mem_union, Finset.mem_filter]
              exact Or.inr ⟨hpW, b, hBA hbB, Relation.ReflTransGen.head ⟨hpW, hpq⟩ hqb⟩
            exact G.ancIn_closed hpPA ihq hpq
      have hPB_PA : P_B ⊆ P_A := hAnc_PA_B ▸ G.ancIn_subset P_A B
      have hPB_anc : G.ancIn P_B B = P_B := by rw [← hAnc_PA_B]; exact ancIn_ancIn_self P_A B
      -- Notice `P_B \ B ⊆ W₁`, AND `latProjBlock G (P_B \ B) C' = P_C'`!
      have hWB_sub : P_B \ B ⊆ W₁ := by
        intro w hw
        obtain ⟨hwPB, hwB⟩ := Finset.mem_sdiff.mp hw
        simp only [P_B, latProjBlock, Finset.mem_union, Finset.mem_filter] at hwPB
        exact hwPB.resolve_left hwB |>.1
      have hBlk_C' : latProjBlock G (P_B \ B) C' = P_C' := by
        apply Finset.Subset.antisymm
        · intro v hv
          simp only [P_C', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv ⊢
          rcases hv with hvC | ⟨hvWB, c, hcC, hvc⟩
          · exact Or.inl hvC
          · exact Or.inr ⟨hWB_sub hvWB, c, hcC, reachVia_mono hWB_sub hvc⟩
        · intro v hv
          simp only [P_C', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv ⊢
          rcases hv with hvC | ⟨hvW, c, hcC, hvc⟩
          · exact Or.inl hvC
          · have hstay : ∀ u, reachVia G W₁ u c → u ∈ W₁ →
                u ∈ P_B \ B ∧ reachVia G (P_B \ B) u c := by
              intro u hp
              refine Relation.ReflTransGen.head_induction_on hp
                (fun huW => absurd (hB_X1 (hCB hcC)) (Finset.mem_sdiff.mp huW).2) ?_
              intro p q ⟨hpW, hpq⟩ hqc ih _
              have hpPB : p ∈ P_B := by
                simp only [P_B, latProjBlock, Finset.mem_union, Finset.mem_filter]
                exact Or.inr ⟨hpW, c, hCB hcC, Relation.ReflTransGen.head ⟨hpW, hpq⟩ hqc⟩
              have hpWB : p ∈ P_B \ B := Finset.mem_sdiff.mpr
                ⟨hpPB, fun hpB => (Finset.mem_sdiff.mp hpW).2 (hB_X1 hpB)⟩
              by_cases hqW : q ∈ W₁
              · exact ⟨hpWB, Relation.ReflTransGen.head ⟨hpWB, hpq⟩ (ih hqW).2⟩
              · rcases Relation.ReflTransGen.cases_head hqc with rfl | ⟨_, hstep, _⟩
                · exact ⟨hpWB, Relation.ReflTransGen.single ⟨hpWB, hpq⟩⟩
                · exact absurd hstep.1 hqW
            have hs := hstay v hvc hvW
            exact Or.inr ⟨hs.1, c, hcC, hs.2⟩
      -- Closedness `latProjCCompOfSet G (P_B \ B) B C' = C'`!
      have hcc : PGIDHorizon.latProjCCompOfSet G (P_B \ B) B C' = C' := by
        apply Finset.Subset.antisymm
        · intro y hy
          obtain ⟨x, hx, hpath⟩ := (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy
          clear hy
          induction hpath with
          | refl => exact (Finset.mem_inter.mp hx).1
          | @tail b c _ hbc ihb =>
            obtain ⟨hbB, hcB, hbi⟩ := hbc
            rcases Finset.mem_image.mp ihb with ⟨b_lp, hbC'_lp, rfl⟩
            rcases Finset.mem_image.mp hcB with ⟨c_lp, hcB_lp, rfl⟩
            have hbi1 : latProjBi G W₁ b_lp.1 c_lp.1 := PGIDHorizon.latProjBi_mono G hWB_sub hbi
            have hadj : Glp.biAdjIn B_lp b_lp c_lp :=
              ⟨hCB_lp hbC'_lp, hcB_lp, ⟨(b_lp, c_lp), hbi1⟩, Or.inl ⟨rfl, rfl⟩⟩
            obtain ⟨x0, hx0, hp0⟩ := Glp.mem_ccompOfSet_iff.mp hbC'_lp
            exact Finset.mem_image.mpr ⟨c_lp,
              Glp.mem_ccompOfSet_iff.mpr ⟨x0, hx0, Relation.ReflTransGen.tail hp0 hadj⟩, rfl⟩
        · intro y hy
          exact PGIDHorizon.inter_subset_latProjCCompOfSet G (P_B \ B) B C'
            (Finset.mem_inter.mpr ⟨hy, hCB hy⟩)
      -- Step (a): `r1` + `canon_down` from `(A, P_A)` to `(B, P_B)`!
      have hderB : TCDerivable G {(X₁, Y₁)} B P_B := by
        rw [← hAnc_PA_B]
        exact TCDerivable.canon_down (hBA.trans hA_PA) (TCDerivable.r1 hA_PA hBA hderA)
      -- Step (b): `r2` from `(B, P_B)` to `(C', P_C')`!
      have hderC' : TCDerivable G {(X₁, Y₁)} C' P_C' := by
        have hr2 := TCDerivable.r2 (𝒟 := {(X₁, Y₁)}) C' hB_PB hPB_anc hderB
        rw [hcc, hBlk_C'] at hr2
        exact hr2
      -- Step (c): `CrossScope` agreement on `(C', P_C')` via `crossScope_r2_eq`!
      have hcsC' : ∀ (D : ObsDomain V) (M₁ M₂ : CrossScopeDistrictModel G D),
          IsParentLocal M₁ → IsParentLocal M₂ →
          (∀ obs, csQuery M₁ X₁ Y₁ obs = csQuery M₂ X₁ Y₁ obs) →
          ∀ obs, sumOverSet (P_C' \ C') (M₁.q P_C') obs =
            sumOverSet (P_C' \ C') (M₂.q P_C') obs := by
        intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
        have hcsB : ∀ o, sumOverSet (P_B \ B) (M₁.q P_B) o = sumOverSet (P_B \ B) (M₂.q P_B) o := by
          intro o
          have hPB_anc_PA : G.ancIn P_A P_B = P_B := by
            rw [← hAnc_PA_B]; exact ancIn_self_ancIn P_A B
          have hRel : ∀ (M : CrossScopeDistrictModel G D),
              sumOverSet (P_B \ B) (M.q P_B) o =
              sumOverSet (A \ B) (sumOverSet (P_A \ A) (M.q P_A)) o := by
            intro M
            have hU : (A \ B) ∪ (P_A \ A) = (P_B \ B) ∪ (P_A \ P_B) := by
              ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
              constructor
              · rintro (⟨hvA, hvB⟩ | ⟨hvPA, hvA⟩)
                · by_cases hvPB : v ∈ P_B
                  · exact Or.inl ⟨hvPB, hvB⟩
                  · exact Or.inr ⟨hA_PA hvA, hvPB⟩
                · by_cases hvPB : v ∈ P_B
                  · exact Or.inl ⟨hvPB, fun h => hvA (hBA h)⟩
                  · exact Or.inr ⟨hvPA, hvPB⟩
              · rintro (⟨hvPB, hvB⟩ | ⟨hvPA, hvPB⟩)
                · by_cases hvA : v ∈ A
                  · exact Or.inl ⟨hvA, hvB⟩
                  · exact Or.inr ⟨hPB_PA hvPB, hvA⟩
                · by_cases hvA : v ∈ A
                  · exact Or.inl ⟨hvA, fun h => hvPB (hB_PB h)⟩
                  · exact Or.inr ⟨hvPA, hvA⟩
            have hd1 : Disjoint (A \ B) (P_A \ A) := by
              rw [Finset.disjoint_left]; intro v h1 h2
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
            have hd2 : Disjoint (P_B \ B) (P_A \ P_B) := by
              rw [Finset.disjoint_left]; intro v h1 h2
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
            rw [← sumOverSet_union_disjoint hd1, hU, sumOverSet_union_disjoint hd2]
            apply sumOverSet_congr; intro o' _
            exact (M.ancMarginal hPB_PA hPB_anc_PA o').symm
          rw [hRel M₁, hRel M₂]
          exact sumOverSet_congr (fun o' _ => hcsA D M₁ M₂ hLoc₁ hLoc₂ heq o')
        have hr2_cs := crossScope_r2_eq hLoc₁ hLoc₂ hB_PB hPB_anc hcc hcsB obs
        rwa [hBlk_C'] at hr2_cs
      exact ⟨hC_C', hderC', hcsC'⟩
  -- Evaluate at `n = Fintype.card (Vlp X₁)` where `(idStep Glp C_lp)^[n] univ = C_lp`!
  unfold ID_Single ID_Single_In at hid
  simp only [decide_eq_true_eq] at hid
  rcases hid with ⟨_, hfinal⟩
  rcases hinv (Fintype.card (Vlp X₁)) with ⟨_, hder, hcs⟩
  rw [hfinal] at hder hcs
  exact ⟨hder, hcs⟩

/-- **Single-Input Sufficiency (`SingleInputTargetGood → GeneralTNGenInvIdentifies ∧ CrossScopeIdentifiable`):**
Simulates `ID_Single` via `r1, canon_down, r2` on each c-component of `A_T` in `G_lp`,
combines the resulting blocks via `r3` (with `Mid = ∅`), and applies `r1` + `canon_up`! -/
theorem singleInput_sufficient_of_good {G : SemiMarkovianGraph V U}
    {X₁ Y₁ X_T Y_T : Finset V} (hDisj1 : Disjoint X₁ Y₁) (hDisjT : Disjoint X_T Y_T)
    (hGood : SingleInputTargetGood G X₁ Y₁ X_T Y_T) :
    GeneralTNGenInvIdentifies G {(X₁, Y₁)} X_T Y_T ∧
    CrossScopeIdentifiable G {(X₁, Y₁)} X_T Y_T := by
  rcases hGood with ⟨hXT_X1, hST_notY1, hpa, hID_all⟩
  set S_T := G.ancIn (Finset.univ \ Y_T) X_T
  set A_T := S_T ∩ X₁
  set D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  set W₁ := D₁ \ X₁
  set G_lp := latProjGraph G X₁ Y₁
  have hST_D1 : S_T ⊆ D₁ := singleInput_ST_sub_D1 hXT_X1 hST_notY1
  have hST_blk : S_T = latProjBlock G W₁ A_T := singleInput_ST_eq_latProjBlock hXT_X1 hST_D1 hpa
  have hXT_PT : X_T ⊆ Finset.univ \ Y_T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisjT hx⟩
  have hXT_AT : X_T ⊆ A_T := Finset.subset_inter (G.subset_ancIn hXT_PT) hXT_X1
  -- Combine all `C_lp ∈ G_lp.ccomps (A_T.subtype (· ∈ X₁))` via induction on subsets `ℱ`!
  have hComb : ∀ (ℱ : Finset (Finset (Vlp X₁))), ℱ ⊆ G_lp.ccomps (A_T.subtype (· ∈ X₁)) →
      let A_F := (ℱ.biUnion id).image Subtype.val
      let P_F := latProjBlock G W₁ A_F
      TCDerivable G {(X₁, Y₁)} A_F P_F ∧
      (∀ (D : ObsDomain V) (M₁ M₂ : CrossScopeDistrictModel G D),
        IsParentLocal M₁ → IsParentLocal M₂ →
        (∀ obs, csQuery M₁ X₁ Y₁ obs = csQuery M₂ X₁ Y₁ obs) →
        ∀ obs, sumOverSet (P_F \ A_F) (M₁.q P_F) obs = sumOverSet (P_F \ A_F) (M₂.q P_F) obs) := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.biUnion_empty, Finset.image_empty, show latProjBlock G W₁ ∅ = ∅ by simp [latProjBlock]]
      refine ⟨TCDerivable.empty ∅, fun D M₁ M₂ _ _ _ obs => by
        rw [Finset.sdiff_self, sumOverSet_empty, sumOverSet_empty]
        have hq0 : ∀ M : CrossScopeDistrictModel G D, M.q ∅ obs = 1 := fun M => by
          have := M.districtFactor ∅ obs
          have hc0 : G.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
          rw [hc0, Finset.prod_empty] at this; exact this
        rw [hq0 M₁, hq0 M₂]⟩
    | @insert C_lp ℱ' hnot ih =>
      intro hsub
      have hC_mem : C_lp ∈ G_lp.ccomps (A_T.subtype (· ∈ X₁)) := hsub (Finset.mem_insert_self _ _)
      have hF'_sub : ℱ' ⊆ G_lp.ccomps (A_T.subtype (· ∈ X₁)) :=
        (Finset.subset_insert _ _).trans hsub
      rcases singleInput_ccomp_derivable_and_cs hDisj1 (G_lp.ccomps_isSingleCComp hC_mem)
        (hID_all C_lp hC_mem) with ⟨hder1, hcs1⟩
      rcases ih hF'_sub with ⟨hder2, hcs2⟩
      set A₁ := C_lp.image Subtype.val
      set A₂ := (ℱ'.biUnion id).image Subtype.val
      set P₁ := latProjBlock G W₁ A₁
      set P₂ := latProjBlock G W₁ A₂
      have hA1_X1 : A₁ ⊆ X₁ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2
      have hA2_X1 : A₂ ⊆ X₁ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2
      have hDisjA : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨w1, hw1, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨w2, hw2, heq⟩
        have hw_eq : w1 = w2 := Subtype.ext heq.symm
        subst hw_eq
        rcases Finset.mem_biUnion.mp hw2 with ⟨C', hC'F, hw1C'⟩
        have hC'mem := hF'_sub hC'F
        have hne : C_lp ≠ C' := fun e => hnot (e ▸ hC'F)
        exact Finset.disjoint_left.mp (G_lp.ccomps_pairwiseDisjoint (A_T.subtype (· ∈ X₁)) hC_mem hC'mem hne) hw1 hw1C'
      have hNoBi : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬ latProjBi G W₁ a b := by
        intro a ha b hb hbi
        rcases Finset.mem_image.mp ha with ⟨a_lp, ha_lp, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨b_lp, hb_lp, rfl⟩
        rcases Finset.mem_biUnion.mp hb_lp with ⟨C', hC'F, hbC'⟩
        have hC'mem := hF'_sub hC'F
        have hA_lp := A_T.subtype (· ∈ X₁)
        have ha_in : a_lp ∈ A_T.subtype (· ∈ X₁) := G_lp.ccomps_subset hC_mem ha_lp
        have hb_in : b_lp ∈ A_T.subtype (· ∈ X₁) := G_lp.ccomps_subset hC'mem hbC'
        have hadj : G_lp.biAdjIn (A_T.subtype (· ∈ X₁)) a_lp b_lp :=
          ⟨ha_in, hb_in, ⟨(a_lp, b_lp), hbi⟩, Or.inl ⟨rfl, rfl⟩⟩
        have hEq_cc : G_lp.ccompOf (A_T.subtype (· ∈ X₁)) b_lp =
            G_lp.ccompOf (A_T.subtype (· ∈ X₁)) a_lp :=
          G_lp.ccompOf_eq_of_mem (G_lp.mem_ccompOf_iff.mpr ⟨ha_in, Relation.ReflTransGen.single hadj⟩)
        rcases Finset.mem_image.mp hC_mem with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hC'mem with ⟨x2, hx2, rfl⟩
        have h1 := G_lp.ccompOf_eq_of_mem ha_lp
        have h2 := G_lp.ccompOf_eq_of_mem hbC'
        exact hnot ((h1.symm.trans (hEq_cc.symm.trans h2)) ▸ hC'F)
      rcases latProjBlock_disjoint_and_noCrossLatent hA1_X1 hA2_X1 hDisjA hNoBi with
        ⟨hDisjP, hNoLat, hDir12, hDir21⟩
      have hA_eq : ((insert C_lp ℱ').biUnion id).image Subtype.val = A₁ ∪ A₂ := by
        rw [Finset.biUnion_insert, id_eq, Finset.image_union]
      have hP_eq : latProjBlock G W₁ (A₁ ∪ A₂) = P₁ ∪ P₂ := by
        ext v; simp only [P₁, P₂, latProjBlock, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((hv1 | hv2) | ⟨hvW, c, hc1 | hc2, hvc⟩)
          · exact Or.inl (Or.inl hv1)
          · exact Or.inr (Or.inl hv2)
          · exact Or.inl (Or.inr ⟨hvW, c, hc1, hvc⟩)
          · exact Or.inr (Or.inr ⟨hvW, c, hc2, hvc⟩)
        · rintro ((hv1 | ⟨hvW, c, hc1, hvc⟩) | (hv2 | ⟨hvW, c, hc2, hvc⟩))
          · exact Or.inl (Or.inl hv1)
          · exact Or.inr ⟨hvW, c, Or.inl hc1, hvc⟩
          · exact Or.inl (Or.inr hv2)
          · exact Or.inr ⟨hvW, c, Or.inr hc2, hvc⟩
      dsimp only
      rw [hA_eq, hP_eq]
      constructor
      · -- Derive `(A₁ ∪ A₂, P₁ ∪ P₂)` via `TCDerivable.r3` with `Mid = ∅`!
        have hop1 : openIdx G (A₁ ∪ A₂) (P₁ ∪ ∅ ∪ P₂) (P₁ ∪ ∅) = A₁ := by
          ext v; simp only [Finset.union_empty, openIdx, TransferCalculus.paSet, Finset.mem_inter,
            Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨hvP1, (hvA1 | hvA2) | ⟨w, ⟨hwP1 | hwP2, hwNotP1⟩, hdir⟩⟩
            · exact hvA1
            · exact absurd (PGIDHorizon.subset_latProjBlock G W₁ A₂ hvA2)
                (Finset.disjoint_left.mp hDisjP hvP1)
            · exact absurd hwP1 hwNotP1
            · by_contra hvNotA1
              exact hDir12 v (Finset.mem_sdiff.mpr ⟨hvP1, hvNotA1⟩) w hwP2 hdir
          · intro hvA1
            exact ⟨PGIDHorizon.subset_latProjBlock G W₁ A₁ hvA1, Or.inl (Or.inl hvA1)⟩
        have hop2 : openIdx G (A₁ ∪ A₂) (P₁ ∪ ∅ ∪ P₂) (∅ ∪ P₂) = A₂ := by
          ext v; simp only [Finset.empty_union, Finset.union_empty, openIdx, TransferCalculus.paSet, Finset.mem_inter,
            Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro ⟨hvP2, (hvA1 | hvA2) | ⟨w, ⟨hwP1 | hwP2, hwNotP2⟩, hdir⟩⟩
            · exact absurd (PGIDHorizon.subset_latProjBlock G W₁ A₁ hvA1)
                (Finset.disjoint_right.mp hDisjP hvP2)
            · exact hvA2
            · by_contra hvNotA2
              exact hDir21 v (Finset.mem_sdiff.mpr ⟨hvP2, hvNotA2⟩) w hwP1 hdir
            · exact absurd hwP2 hwNotP2
          · intro hvA2
            exact ⟨PGIDHorizon.subset_latProjBlock G W₁ A₂ hvA2, Or.inl (Or.inr hvA2)⟩
        have hop0 : openIdx G (A₁ ∪ A₂) (P₁ ∪ ∅ ∪ P₂) ∅ = ∅ := by simp [openIdx]
        have hr3 := TCDerivable.r3 (𝒟 := {(X₁, Y₁)}) (A := P₁) (Mid := ∅) (L := P₂) (X := A₁ ∪ A₂)
          (Finset.disjoint_empty_right P₁) hDisjP (Finset.disjoint_empty_left P₂)
          (fun _ h => by rcases h with ⟨_, ⟨b, hb, _⟩⟩; exact Finset.notMem_empty b hb) hNoLat
          (fun _ h => by rcases h with ⟨⟨a, ha, _⟩, _⟩; exact Finset.notMem_empty a ha)
          (by rw [hop1, Finset.union_empty]; exact hder1)
          (by rw [hop2, Finset.empty_union]; exact hder2)
          (by rw [hop0]; exact TCDerivable.empty ∅)
        rwa [Finset.union_empty] at hr3
      · intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
        rw [csQuery_block_mul' M₁ hLoc₁ (PGIDHorizon.subset_latProjBlock G W₁ A₁)
              (PGIDHorizon.subset_latProjBlock G W₁ A₂) hDisjP hNoLat hDir12 hDir21 obs,
            csQuery_block_mul' M₂ hLoc₂ (PGIDHorizon.subset_latProjBlock G W₁ A₁)
              (PGIDHorizon.subset_latProjBlock G W₁ A₂) hDisjP hNoLat hDir12 hDir21 obs,
            hcs1 D M₁ M₂ hLoc₁ hLoc₂ heq obs, hcs2 D M₁ M₂ hLoc₁ hLoc₂ heq obs]
  -- Evaluate `hComb` on `G_lp.ccomps (A_T.subtype (· ∈ X₁))`!
  rcases hComb (G_lp.ccomps (A_T.subtype (· ∈ X₁))) Finset.Subset.rfl with ⟨hderAT, hcsAT⟩
  have hAT_eq : ((G_lp.ccomps (A_T.subtype (· ∈ X₁))).biUnion id).image Subtype.val = A_T := by
    rw [biUnion_ccomps]
    ext v; simp only [Finset.mem_image, Finset.mem_subtype]
    exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨⟨v, (Finset.mem_inter.mp hv).2⟩, hv, rfl⟩⟩
  rw [hAT_eq, ← hST_blk] at hderAT hcsAT
  constructor
  · have hAT_ST : A_T ⊆ S_T := Finset.inter_subset_left
    have h1 := TCDerivable.r1 hAT_ST hXT_AT hderAT
    have h2 := TCDerivable.canon_up hXT_PT h1
    exact tcDerivable_to_generalTNGenInv h2
  · intro D M₁ M₂ hLoc₁ hLoc₂ heq obs
    rw [csQuery_eq_anc M₁ hDisjT obs, csQuery_eq_anc M₂ hDisjT obs]
    have hRel : ∀ (M : CrossScopeDistrictModel G D),
        sumOverSet (S_T \ X_T) (M.q S_T) obs =
        sumOverSet (A_T \ X_T) (sumOverSet (S_T \ A_T) (M.q S_T)) obs := by
      intro M
      rw [← sumOverSet_union_disjoint]
      · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvS, hvXT⟩
          by_cases hvA : v ∈ A_T
          · exact Or.inl ⟨hvA, hvXT⟩
          · exact Or.inr ⟨hvS, hvA⟩
        · rintro (⟨hvA, hvXT⟩ | ⟨hvS, hvA⟩)
          · exact ⟨(Finset.mem_inter.mp hvA).1, hvXT⟩
          · exact ⟨hvS, fun h => hvA (hXT_AT h)⟩
      · rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [hRel M₁, hRel M₂]
    exact sumOverSet_congr (fun o _ =>
      hcsAT D M₁ M₂ hLoc₁ hLoc₂ (fun o' => heq (X₁, Y₁) (Finset.mem_singleton_self _) o') o)

/-! #### Single-Input Necessity (3 Visibility Lemmas + General-Target Noisy-Channel Lift) -/

/-- Simple path helper: if `Relation.ReflTransGen (G.dirIn S) a b`, there is a nodup path `p`
in `S` from `a` to `b` (`p.head? = some a`, `p.getLast? = some b`, consecutive `G.dir`). -/
private lemma exists_nodup_dirPath {G : SemiMarkovianGraph V U} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hp : Relation.ReflTransGen (G.dirIn S) a b) :
    ∃ L : List V, L.Nodup ∧ (∀ v ∈ L, v ∈ S) ∧
      (∃ hne : L ≠ [], L.head hne = a ∧ L.getLast hne = b) ∧
      (∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1]) := by
  induction hp with
  | refl =>
    exact ⟨[a], List.nodup_singleton a, fun v hv => by simp only [List.mem_singleton] at hv; exact hv ▸ ha,
      ⟨List.cons_ne_nil _ _, rfl, rfl⟩, fun i hi => by simp at hi⟩
  | @tail c d hpc hcd ih =>
    rcases ih with ⟨L, hnd, hmem, ⟨hne, hhd, hlst⟩, hstep⟩
    have hd_not : d ∉ L := by
      intro hdL
      -- Would create a directed cycle in `G`!
      rcases List.mem_iff_getElem.mp hdL with ⟨j, hj, rfl⟩
      have hreach : ∀ k (hk : k < L.length), j ≤ k →
          Relation.ReflTransGen G.dir L[j] L[k] := by
        intro k hk hjk
        induction k with
        | zero =>
          have hj0 : j = 0 := by omega
          subst hj0; exact Relation.ReflTransGen.refl
        | succ m ihm =>
          by_cases hjm : j ≤ m
          · exact Relation.ReflTransGen.tail (ihm (by omega) hjm) (hstep m hk)
          · have hjeq : j = m + 1 := by omega
            subst hjeq; exact Relation.ReflTransGen.refl
      have hlast_idx : L.length - 1 < L.length := Nat.sub_lt (List.length_pos_iff.mpr hne) (by omega)
      have h1 : Relation.ReflTransGen G.dir L[j] c := by
        have := hreach (L.length - 1) hlast_idx (by omega)
        rwa [← List.getLast_eq_getElem hne, hlst] at this
      exact G.acyclic L[j] (Relation.TransGen.tail' h1 hcd.2.2)
    refine ⟨L ++ [d], ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton d, fun x hx y hy => by
        simp only [List.mem_singleton] at hy; subst hy; exact fun e => hd_not (e ▸ hx)⟩
    · intro v hv; rcases List.mem_append.mp hv with h1 | h2
      · exact hmem v h1
      · simp only [List.mem_singleton] at h2; exact h2 ▸ hcd.2.1
    · refine ⟨List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _), ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hne]; exact hhd
      · simp
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hstep i hlt
      · have hi_eq : i = L.length - 1 := by omega
        subst hi_eq
        rw [List.getElem_append_left (by omega), ← List.getLast_eq_getElem hne, hlst]
        have hlen : L.length - 1 + 1 = L.length := Nat.sub_add_cancel (List.length_pos_iff.mpr hne)
        have : (L ++ [d])[L.length - 1 + 1]'(by rw [List.length_append, List.length_singleton]; omega) = d := by
          simp [hlen]
        rw [this]; exact hcd.2.2

/-- Path-transmission binary SEM: along a nodup directed path `L` (`p_0 → p_1 → ... → p_k`),
`p_0` has bias `b0` (`|b0| ≤ 1/4`), each `p_{i+1}` has `1/2 + (1/4) χ(p_i) χ(p_{i+1})`, and all
other vertices are pure uniform `1/2`. -/
private noncomputable def pathBiasModel (G : SemiMarkovianGraph V U)
    (L : List V) (_hnd : L.Nodup) (hstep : ∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1])
    (_hhead : L ≠ []) (b0 : ℝ) (hb0 : |b0| ≤ 1 / 4) : CausalModel G (binObsDom V) where
  DomU _ := PUnit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := 1
  pU_nonneg _ _ := zero_le_one
  pU_sum_one _ := by simp
  pV v o _ :=
    if hv : v ∈ L then
      let idx := L.idxOf v
      if h0 : idx = 0 then (1 : ℝ) / 2 + b0 * chi2 (o v)
      else
        let prev := L[idx - 1]'(by have := List.idxOf_lt_length_iff.mpr hv; omega)
        (1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (o prev) * chi2 (o v)
    else (1 : ℝ) / 2
  pV_nonneg v o _ := by
    by_cases hv : v ∈ L
    · rw [dite_eq_left hv]
      by_cases h0 : L.idxOf v = 0
      · rw [dite_eq_left h0]
        have : |b0 * chi2 (o v)| ≤ 1 / 4 := by rw [abs_mul, abs_chi2, mul_one]; exact hb0
        linarith [(abs_le.mp this).1]
      · rw [dite_eq_right h0]
        dsimp only
        have : |((1 : ℝ) / 4) * chi2 (o (L[L.idxOf v - 1]'(by have := List.idxOf_lt_length_iff.mpr hv; omega))) * chi2 (o v)| = 1 / 4 := by
          rw [abs_mul, abs_mul, abs_chi2, abs_chi2]; norm_num
        linarith [(abs_le.mp (le_of_eq this)).1]
    · rw [dite_eq_right hv]; norm_num
  pV_local v o₁ o₂ _ _ hv_eq hdir _ := by
    by_cases hv : v ∈ L
    · rw [dite_eq_left hv, dite_eq_left hv]
      by_cases h0 : L.idxOf v = 0
      · rw [dite_eq_left h0, dite_eq_left h0, hv_eq]
      · rw [dite_eq_right h0, dite_eq_right h0]
        dsimp only
        have hlt : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hv
        have hdir_prev : G.dir (L[L.idxOf v - 1]'(by omega)) v := by
          have h1 := hstep (L.idxOf v - 1) (by omega)
          have h2 : L.idxOf v - 1 + 1 = L.idxOf v := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
          simp only [h2, List.getElem_idxOf hlt] at h1
          exact h1
        rw [hv_eq, hdir _ hdir_prev]
    · rw [dite_eq_right hv, dite_eq_right hv]
  pV_sum_one v o _ := by
    by_cases hv : v ∈ L
    · by_cases h0 : L.idxOf v = 0
      · have hfn : ∀ x : Bool,
            (if hv' : v ∈ L then
              let idx := L.idxOf v
              if h0' : idx = 0 then (1 : ℝ) / 2 + b0 * chi2 (Function.update o v x v)
              else (1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (Function.update o v x (L[idx - 1]'(by have := List.idxOf_lt_length_iff.mpr hv'; omega))) * chi2 (Function.update o v x v)
            else (1 : ℝ) / 2) = (1 : ℝ) / 2 + b0 * chi2 x := fun x => by
          rw [dite_eq_left hv]; dsimp only; rw [dite_eq_left h0, Function.update_self]
        change ∑ x : Bool, _ = 1
        simp_rw [hfn]; simp [chi2]; ring
      · have hlt : L.idxOf v < L.length := List.idxOf_lt_length_iff.mpr hv
        have hdir_prev : G.dir (L[L.idxOf v - 1]'(by omega)) v := by
          have h1 := hstep (L.idxOf v - 1) (by omega)
          have h2 : L.idxOf v - 1 + 1 = L.idxOf v := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
          simp only [h2, List.getElem_idxOf hlt] at h1
          exact h1
        have hne : L[L.idxOf v - 1]'(by omega) ≠ v := fun e =>
          G.acyclic v (Relation.TransGen.single (by rwa [e] at hdir_prev))
        have hfn : ∀ x : Bool,
            (if hv' : v ∈ L then
              let idx := L.idxOf v
              if h0' : idx = 0 then (1 : ℝ) / 2 + b0 * chi2 (Function.update o v x v)
              else (1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (Function.update o v x (L[idx - 1]'(by have := List.idxOf_lt_length_iff.mpr hv'; omega))) * chi2 (Function.update o v x v)
            else (1 : ℝ) / 2) = (1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (o (L[L.idxOf v - 1]'(by omega))) * chi2 x := fun x => by
          rw [dite_eq_left hv]; dsimp only; rw [dite_eq_right h0, Function.update_self, Function.update_of_ne hne]
        change ∑ x : Bool, _ = 1
        simp_rw [hfn]; simp [chi2]; ring
    · have hfn : ∀ x : Bool,
          (if hv' : v ∈ L then
            let idx := L.idxOf v
            if h0' : idx = 0 then (1 : ℝ) / 2 + b0 * chi2 (Function.update o v x v)
            else (1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (Function.update o v x (L[idx - 1]'(by have := List.idxOf_lt_length_iff.mpr hv'; omega))) * chi2 (Function.update o v x v)
          else (1 : ℝ) / 2) = (1 : ℝ) / 2 := fun _ => dite_eq_right hv
      change ∑ x : Bool, _ = 1
      simp_rw [hfn]; simp

private lemma pathBiasModel_isPositive (G : SemiMarkovianGraph V U)
    (L : List V) (hnd : L.Nodup) (hstep : ∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1])
    (hhead : L ≠ []) (b0 : ℝ) (hb0 : |b0| ≤ 1 / 4) :
    (pathBiasModel G L hnd hstep hhead b0 hb0).IsPositive := by
  refine isPositive_of_pos (fun _ _ => zero_lt_one) (fun v o _ => ?_)
  dsimp only [pathBiasModel]
  by_cases hv : v ∈ L
  · rw [dite_eq_left hv]
    by_cases h0 : L.idxOf v = 0
    · rw [dite_eq_left h0]
      have : |b0 * chi2 (o v)| ≤ 1 / 4 := by rw [abs_mul, abs_chi2, mul_one]; exact hb0
      linarith [(abs_le.mp this).1]
    · rw [dite_eq_right h0]
      have : |((1 : ℝ) / 4) * chi2 (o (L[L.idxOf v - 1]'(by have := List.idxOf_lt_length_iff.mpr hv; omega))) * chi2 (o v)| = 1 / 4 := by
        rw [abs_mul, abs_mul, abs_chi2, abs_chi2]; norm_num
      linarith [(abs_le.mp (le_of_eq this)).1]
  · rw [dite_eq_right hv]; norm_num

/-- Marginal evaluation along a path in `pathBiasModel`: summing `∏ v ∈ L.toFinset, pV v` over
any subset `Z ⊆ L.toFinset` that misses `L.getLast hhead`, evaluated at `fun _ => false`, is
strictly increasing in `b0`! -/
private lemma pathBiasModel_eval_strictMono (G : SemiMarkovianGraph V U)
    (L : List V) (hnd : L.Nodup) (hstep : ∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1])
    (hhead : L ≠ []) (Z : Finset V) (hZ_sub : Z ⊆ L.toFinset) (hlast_notZ : L.getLast hhead ∉ Z) :
    let M0 := pathBiasModel G L hnd hstep hhead 0 (by norm_num)
    let M1 := pathBiasModel G L hnd hstep hhead (1 / 4) (by norm_num)
    sumOverSet Z (M0.Q L.toFinset) (fun _ => false) <
      sumOverSet Z (M1.Q L.toFinset) (fun _ => false) := by
  intro M0 M1
  -- Evaluate `M.Q L.toFinset o = ∏ i : Fin L.length, pV L[i] o` for both `M0` and `M1`!
  have hQ_eq : ∀ (b0 : ℝ) (hb0 : |b0| ≤ 1 / 4) (o : ObsAssign (binObsDom V)),
      (pathBiasModel G L hnd hstep hhead b0 hb0).Q L.toFinset o =
      ((1 : ℝ) / 2 + b0 * chi2 (o (L.head hhead))) *
      ∏ i : Fin (L.length - 1),
        ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
          chi2 (o (L[i.1]'(by omega))) * chi2 (o (L[i.1 + 1]'(by omega)))) := by
    intro b0 hb0 o
    rw [Q_of_pUnit (pathBiasModel G L hnd hstep hhead b0 hb0) (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl)]
    have hprod_fin : ∏ v ∈ L.toFinset, (pathBiasModel G L hnd hstep hhead b0 hb0).pV v o (fun _ => PUnit.unit) =
        ∏ i : Fin L.length, (pathBiasModel G L hnd hstep hhead b0 hb0).pV L[i.1] o (fun _ => PUnit.unit) := by
      symm
      refine Finset.prod_bij (fun i _ => L[i.1]) (fun i _ => List.mem_toFinset.mpr (List.getElem_mem i.2))
        (fun i _ j _ h => Fin.ext (by
          have hi := List.Nodup.idxOf_getElem hnd i.1 i.2
          have hj := List.Nodup.idxOf_getElem hnd j.1 j.2
          rw [← hi, ← hj, h]))
        (fun v hv => by
          rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hv) with ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod_fin]
    have hlen : 0 < L.length := List.length_pos_iff.mpr hhead
    have hsplit : (∏ i : Fin L.length, (pathBiasModel G L hnd hstep hhead b0 hb0).pV L[i.1] o (fun _ => PUnit.unit)) =
        (pathBiasModel G L hnd hstep hhead b0 hb0).pV (L[0]'hlen) o (fun _ => PUnit.unit) *
        ∏ i : Fin (L.length - 1),
          (pathBiasModel G L hnd hstep hhead b0 hb0).pV (L[i.1 + 1]'(by omega)) o (fun _ => PUnit.unit) := by
      have hsucc : L.length = (L.length - 1) + 1 := (Nat.sub_add_cancel hlen).symm
      let e : Fin ((L.length - 1) + 1) ≃ Fin L.length := finCongr hsucc.symm
      rw [← Fintype.prod_equiv e _ _ (fun _ => rfl), Fin.prod_univ_succ]
      rfl
    rw [hsplit]
    congr 1
    · change (if hv : L[0]'hlen ∈ L then _ else _) = _
      rw [dite_eq_left (List.getElem_mem hlen)]
      have hidx0 : L.idxOf (L[0]'hlen) = 0 := List.Nodup.idxOf_getElem hnd 0 hlen
      change (if h0 : L.idxOf (L[0]'hlen) = 0 then _ else _) = _
      rw [dite_eq_left hidx0, List.head_eq_getElem_zero hhead]
    · apply Finset.prod_congr rfl; intro i _
      have hmem_i : L[i.1 + 1]'(by omega) ∈ L := List.getElem_mem (by omega)
      have hidx : L.idxOf (L[i.1 + 1]'(by omega)) = i.1 + 1 :=
        List.Nodup.idxOf_getElem hnd (i.1 + 1) (by omega)
      have hpred : L[L.idxOf (L[i.1 + 1]'(by omega)) - 1]'(by omega) = L[i.1]'(by omega) := by
        congr 1; omega
      change (if hv : L[i.1 + 1]'(by omega) ∈ L then _ else _) = _
      rw [dite_eq_left hmem_i]
      change (if h0 : L.idxOf (L[i.1 + 1]'(by omega)) = 0 then _ else _) = _
      rw [dite_eq_right (by omega)]
      dsimp only
      rw [hpred]
  -- Subtract `M1.Q - M0.Q = (1/4) * chi2 (o L[0]) * ∏_{i} (1/2 + (1/4) χ(L[i]) χ(L[i+1]))`!
  -- Sum over `Z`: induct along `L` to show the difference is strictly positive!
  have hdiff : sumOverSet Z (M1.Q L.toFinset) ((fun _ => false) : ObsAssign (binObsDom V)) -
      sumOverSet Z (M0.Q L.toFinset) ((fun _ => false) : ObsAssign (binObsDom V)) =
      sumOverSet Z (fun o : ObsAssign (binObsDom V) => ((1 : ℝ) / 4) * chi2 (o (L.head hhead)) *
        ∏ i : Fin (L.length - 1),
          ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
            chi2 (o (L[i.1]'(by omega))) * chi2 (o (L[i.1 + 1]'(by omega))))) ((fun _ => false) : ObsAssign (binObsDom V)) := by
    unfold sumOverSet
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro o _
    rw [hQ_eq (1 / 4) _ o, hQ_eq 0 _ o]; ring
  -- Evaluate the sum over `Z` iteratively from index `0` to `L.length - 1`:
  -- at step `k`, after summing out `{L[0], ..., L[k-1]} ∩ Z`, the expression equals
  -- `a_k + c_k * chi2 (o L[k])` with `0 ≤ a_k` and `0 < c_k`!
  have hstep_pos : ∀ k (hk : k < L.length),
      ∃ a c : ℝ, 0 ≤ a ∧ 0 < c ∧ ∀ o : ObsAssign (binObsDom V),
        AgreeOn (Finset.univ \ Z) o ((fun _ => false) : ObsAssign (binObsDom V)) →
        sumOverSet (Z ∩ (L.take k).toFinset)
          (fun o' => ((1 : ℝ) / 4) * chi2 (o' (L.head hhead)) *
            ∏ i : Fin k,
              ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
                chi2 (o' (L[i.1]'(by omega))) * chi2 (o' (L[i.1 + 1]'(by omega))))) o =
        a + c * chi2 (o (L[k]'hk)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨0, 1 / 4, le_refl _, by norm_num, fun o _ => ?_⟩
      rw [List.take_zero, List.toFinset_nil, Finset.inter_empty, sumOverSet_empty,
        List.head_eq_getElem_zero hhead, Fin.prod_univ_zero]
      ring
    | succ m ihm =>
      intro hmk
      rcases ihm (by omega) with ⟨am, cm, ham, hcm, heqm⟩
      have hm_lt : m < L.length := by omega
      have htake_succ : (L.take (m + 1)).toFinset = insert (L[m]'hm_lt) (L.take m).toFinset := by
        rw [List.take_succ_eq_append_getElem hm_lt, List.toFinset_append,
            show ([L[m]'hm_lt] : List V).toFinset = {L[m]'hm_lt} by ext x; simp,
            Finset.union_comm, Finset.insert_eq]
      have hm_not : L[m]'hm_lt ∉ (L.take m).toFinset := by
        intro hmem_t
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem_t) with ⟨j, hj, heq_j⟩
        rw [List.getElem_take] at heq_j
        have hlen_t : (L.take m).length = m := List.length_take_of_le (by omega)
        have h1 := List.Nodup.idxOf_getElem hnd j (by omega)
        have h2 := List.Nodup.idxOf_getElem hnd m hm_lt
        rw [heq_j] at h1; omega
      have hmk_not : L[m + 1]'hmk ∉ Z ∩ (L.take m).toFinset := by
        intro hmem_t
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hmem_t).2) with ⟨j, hj, heq_j⟩
        rw [List.getElem_take] at heq_j
        have hlen_t : (L.take m).length = m := List.length_take_of_le (by omega)
        have h1 := List.Nodup.idxOf_getElem hnd j (by omega)
        have h2 := List.Nodup.idxOf_getElem hnd (m + 1) hmk
        rw [heq_j] at h1; omega
      have hm_not' : L[m]'hm_lt ∉ Z ∩ (L.take m).toFinset := fun h => hm_not (Finset.mem_inter.mp h).2
      by_cases hmZ : L[m]'hm_lt ∈ Z
      · refine ⟨am, cm / 2, ham, by positivity, fun o ho => ?_⟩
        have hinter : Z ∩ (L.take (m + 1)).toFinset = insert (L[m]'hm_lt) (Z ∩ (L.take m).toFinset) := by
          rw [htake_succ, Finset.inter_insert_of_mem hmZ]
        rw [hinter, sumOverSet_insert hm_not']
        have hne_mk : L[m + 1]'hmk ≠ L[m]'hm_lt := fun e => by
          have h1 := List.Nodup.idxOf_getElem hnd (m + 1) hmk
          have h2 := List.Nodup.idxOf_getElem hnd m hm_lt
          rw [e] at h1; omega
        have hstep_x : ∀ x : Bool,
            sumOverSet (Z ∩ (L.take m).toFinset)
              (fun o' => ((1 : ℝ) / 4) * chi2 (o' (L.head hhead)) *
                ∏ i : Fin (m + 1),
                  ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
                    chi2 (o' (L[i.1]'(by omega))) * chi2 (o' (L[i.1 + 1]'(by omega)))))
              (Function.update o (L[m]'hm_lt) x) =
            (am + cm * chi2 x) * ((1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 x * chi2 (o (L[m + 1]'hmk))) := by
          intro x
          have hsplit_p : ∀ o' : ObsAssign (binObsDom V),
              AgreeOn (Finset.univ \ (Z ∩ (L.take m).toFinset)) o' (Function.update o (L[m]'hm_lt) x) →
              ((1 : ℝ) / 4) * chi2 (o' (L.head hhead)) *
                (∏ i : Fin (m + 1),
                  ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
                    chi2 (o' (L[i.1]'(by omega))) * chi2 (o' (L[i.1 + 1]'(by omega))))) =
              (((1 : ℝ) / 4) * chi2 (o' (L.head hhead)) *
                (∏ i : Fin m,
                  ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
                    chi2 (o' (L[i.1]'(by omega))) * chi2 (o' (L[i.1 + 1]'(by omega)))))) *
              ((1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 x * chi2 (o (L[m + 1]'hmk))) := by
            intro o' ho'
            rw [Fin.prod_univ_castSucc, ← mul_assoc]
            congr 1
            have hm_ag : o' (L[m]'hm_lt) = x := by
              rw [ho' (L[m]'hm_lt) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm_not'⟩), Function.update_self]
            have hmk_ag : o' (L[m + 1]'hmk) = o (L[m + 1]'hmk) := by
              rw [ho' (L[m + 1]'hmk) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmk_not⟩),
                  Function.update_of_ne hne_mk]
            simp [hm_ag, hmk_ag]
          rw [sumOverSet_congr hsplit_p, sumOverSet_mul_const_right (fun _ _ => rfl)]
          have ho_upd : AgreeOn (Finset.univ \ Z) (Function.update o (L[m]'hm_lt) x) (fun _ => false) := by
            intro v hv
            have hv_ne : v ≠ L[m]'hm_lt := fun e => (Finset.mem_sdiff.mp hv).2 (e ▸ hmZ)
            rw [Function.update_of_ne hv_ne]; exact ho v hv
          rw [heqm (Function.update o (L[m]'hm_lt) x) ho_upd, Function.update_self]
        change ∑ x : Bool, _ = _
        simp_rw [hstep_x]
        have hcT : chi2 true = -1 := rfl
        have hcF : chi2 false = 1 := rfl
        rw [Fintype.sum_bool, hcT, hcF]; ring
      · refine ⟨(am + cm) / 2, (am + cm) / 4, by linarith, by linarith, fun o ho => ?_⟩
        have hinter : Z ∩ (L.take (m + 1)).toFinset = Z ∩ (L.take m).toFinset := by
          rw [htake_succ, Finset.inter_insert_of_notMem hmZ]
        rw [hinter]
        have hom : o (L[m]'hm_lt) = false :=
          ho (L[m]'hm_lt) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmZ⟩)
        have hsplit_p : ∀ o' : ObsAssign (binObsDom V),
            AgreeOn (Finset.univ \ (Z ∩ (L.take m).toFinset)) o' o →
            ((1 : ℝ) / 4) * chi2 (o' (L.head hhead)) *
              (∏ i : Fin (m + 1),
                ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
                  chi2 (o' (L[i.1]'(by omega))) * chi2 (o' (L[i.1 + 1]'(by omega))))) =
            (((1 : ℝ) / 4) * chi2 (o' (L.head hhead)) *
              (∏ i : Fin m,
                ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
                  chi2 (o' (L[i.1]'(by omega))) * chi2 (o' (L[i.1 + 1]'(by omega)))))) *
            ((1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (o (L[m + 1]'hmk))) := by
          intro o' ho'
          rw [Fin.prod_univ_castSucc, ← mul_assoc]
          congr 1
          have hm_ag : o' (L[m]'hm_lt) = false := by
            rw [ho' (L[m]'hm_lt) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hm_not'⟩), hom]
          have hmk_ag : o' (L[m + 1]'hmk) = o (L[m + 1]'hmk) :=
            ho' (L[m + 1]'hmk) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmk_not⟩)
          simp [hm_ag, hmk_ag, chi2]
        rw [sumOverSet_congr hsplit_p, sumOverSet_mul_const_right (fun _ _ => rfl),
            heqm o ho, hom]
        simp only [chi2, Bool.false_eq_true, ↓reduceIte]; ring
  have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hhead
  rcases hstep_pos (L.length - 1) (by omega) with ⟨af, cf, haf, hcf, heqf⟩
  have hZ_eq : Z ∩ (L.take (L.length - 1)).toFinset = Z := by
    apply Finset.Subset.antisymm Finset.inter_subset_left
    intro v hvZ
    refine Finset.mem_inter.mpr ⟨hvZ, ?_⟩
    have hvL : v ∈ L := List.mem_toFinset.mp (hZ_sub hvZ)
    rcases List.mem_iff_getElem.mp hvL with ⟨i, hi, rfl⟩
    have hine : i ≠ L.length - 1 := by
      intro e; subst e
      rw [← List.getLast_eq_getElem hhead] at hvZ
      exact hlast_notZ hvZ
    refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨i, ?_, ?_⟩)
    · rw [List.length_take]; omega
    · rw [List.getElem_take]
  have hval := heqf ((fun _ => false) : ObsAssign (binObsDom V)) (fun _ _ => rfl)
  rw [hZ_eq] at hval
  have hcF : chi2 false = 1 := rfl
  rw [hcF, mul_one] at hval
  rw [hval] at hdiff
  linarith

/-- Helper: in `pathBiasModel`, any scope `S` containing `L.toFinset` splits `M.Q S` into
`(1/2)^|S \ L.toFinset| * M.Q L.toFinset`. -/
private lemma pathBiasModel_Q_superset (G : SemiMarkovianGraph V U)
    (L : List V) (hnd : L.Nodup) (hstep : ∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1])
    (hhead : L ≠ []) (b0 : ℝ) (hb0 : |b0| ≤ 1 / 4)
    {S : Finset V} (hLS : L.toFinset ⊆ S) (o : ObsAssign (binObsDom V)) :
    (pathBiasModel G L hnd hstep hhead b0 hb0).Q S o =
      ((1 : ℝ) / 2) ^ (S \ L.toFinset).card *
      (pathBiasModel G L hnd hstep hhead b0 hb0).Q L.toFinset o := by
  rw [Q_of_pUnit (pathBiasModel G L hnd hstep hhead b0 hb0) (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl),
      Q_of_pUnit (pathBiasModel G L hnd hstep hhead b0 hb0) (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl)]
  conv_lhs => rw [← Finset.union_sdiff_of_subset hLS, Finset.prod_union Finset.disjoint_sdiff, mul_comm]
  congr 1
  have hrest : ∀ v ∈ S \ L.toFinset,
      (pathBiasModel G L hnd hstep hhead b0 hb0).pV v o (fun _ => PUnit.unit) = (1 : ℝ) / 2 := by
    intro v hv
    have hvL : v ∉ L := fun h => (Finset.mem_sdiff.mp hv).2 (List.mem_toFinset.mpr h)
    simp [pathBiasModel, hvL]
  rw [Finset.prod_congr rfl hrest, Finset.prod_const]

/-- **Necessity of the 3 structural visibility conditions for single-input arbitrary targets:**
`PGIdentifiable G {(X₁, Y₁)} X_T Y_T` implies `X_T ⊆ X₁ ∧ S_T ⊆ univ \ Y₁ ∧ paOut G S_T ⊆ X₁ ∪ Y₁`. -/
lemma singleInput_necessity_vis {G : SemiMarkovianGraph V U} {X₁ Y₁ X_T Y_T : Finset V}
    (_hDisj1 : Disjoint X₁ Y₁) (hDisjT : Disjoint X_T Y_T)
    (hid : PGIdentifiable G {(X₁, Y₁)} X_T Y_T) :
    let S_T := G.ancIn (Finset.univ \ Y_T) X_T
    X_T ⊆ X₁ ∧ S_T ⊆ Finset.univ \ Y₁ ∧ paOut G S_T ⊆ X₁ ∪ Y₁ := by
  set S_T := G.ancIn (Finset.univ \ Y_T) X_T
  have hXT_PT : X_T ⊆ Finset.univ \ Y_T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisjT hx⟩
  have hXT_ST : X_T ⊆ S_T := G.subset_ancIn hXT_PT
  -- Helper: given a nodup path `L` in `S_T` ending in `X_T`, `M0` vs `M1` disagree on `(X_T, Y_T)`!
  have hSepTarget : ∀ (L : List V) (hnd : L.Nodup)
      (hstep : ∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1])
      (hne : L ≠ []) (hmem : ∀ v ∈ L, v ∈ S_T) (hlast : L.getLast hne ∈ X_T),
      let M0 := pathBiasModel G L hnd hstep hne 0 (by norm_num)
      let M1 := pathBiasModel G L hnd hstep hne (1 / 4) (by norm_num)
      M0.QXY X_T Y_T (fun _ => false) ≠ M1.QXY X_T Y_T (fun _ => false) := by
    intro L hnd hstep hne hmem hlast M0 M1
    have hLS : L.toFinset ⊆ S_T := fun v hv => hmem v (List.mem_toFinset.mp hv)
    rw [M0.QXY_eq_sumOver_anc hDisjT, M1.QXY_eq_sumOver_anc hDisjT,
        ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
    have heval : ∀ (b0 : ℝ) (hb0 : |b0| ≤ 1 / 4),
        sumOverSet (S_T \ X_T) ((pathBiasModel G L hnd hstep hne b0 hb0).Q S_T) (fun _ => false) =
        ((1 : ℝ) / 2) ^ (S_T \ L.toFinset).card *
        ((2 : ℝ) ^ ((S_T \ X_T) \ L.toFinset).card *
          sumOverSet ((S_T \ X_T) ∩ L.toFinset)
            ((pathBiasModel G L hnd hstep hne b0 hb0).Q L.toFinset) (fun _ => false)) := by
      intro b0 hb0
      rw [sumOverSet_congr (fun o _ => pathBiasModel_Q_superset G L hnd hstep hne b0 hb0 hLS o),
          sumOverSet_mul_const_left (fun _ _ => rfl)]
      congr 1
      have hSplit : S_T \ X_T = ((S_T \ X_T) \ L.toFinset) ∪ ((S_T \ X_T) ∩ L.toFinset) := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hDisjZ : Disjoint ((S_T \ X_T) \ L.toFinset) ((S_T \ X_T) ∩ L.toFinset) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      conv_lhs => rw [hSplit, sumOverSet_union_disjoint hDisjZ]
      have hIndep : ∀ o', AgreeOn (Finset.univ \ ((S_T \ X_T) \ L.toFinset)) o' (fun _ => false) →
          sumOverSet ((S_T \ X_T) ∩ L.toFinset)
            ((pathBiasModel G L hnd hstep hne b0 hb0).Q L.toFinset) o' =
          sumOverSet ((S_T \ X_T) ∩ L.toFinset)
            ((pathBiasModel G L hnd hstep hne b0 hb0).Q L.toFinset) (fun _ => false) := by
        intro o' ho'
        apply sumOverSet_local (T := L.toFinset)
        · intro a b hab
          unfold CausalModel.Q
          apply Finset.sum_congr rfl; intro lat _
          congr 1; apply Finset.prod_congr rfl; intro v hv
          dsimp only [pathBiasModel]
          rw [dite_eq_left (List.mem_toFinset.mp hv), dite_eq_left (List.mem_toFinset.mp hv)]
          split_ifs with h0
          · rw [hab v hv]
          · have hlt := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp hv)
            have hprev_mem : L[L.idxOf v - 1]'(by omega) ∈ L.toFinset :=
              List.mem_toFinset.mpr (List.getElem_mem (by omega))
            rw [hab v hv, hab _ hprev_mem]
        · intro v hv
          apply ho' v
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hm => ?_⟩
          exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp hv).1
      rw [sumOverSet_congr hIndep, sumOverSet_const]
      congr 1
      have hc : ∏ v ∈ (S_T \ X_T) \ L.toFinset, Fintype.card ((binObsDom V).Dom v) =
          2 ^ ((S_T \ X_T) \ L.toFinset).card := by
        simp [binObsDom]
      rw [hc]; push_cast; rfl
    rw [heval 0 (by norm_num), heval (1 / 4) (by norm_num)]
    have hlt := pathBiasModel_eval_strictMono G L hnd hstep hne ((S_T \ X_T) ∩ L.toFinset)
      Finset.inter_subset_right (fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2 hlast)
    have hpos1 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (S_T \ L.toFinset).card := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((S_T \ X_T) \ L.toFinset).card := by positivity
    exact ne_of_lt (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hpos2) hpos1)
  -- **1. `X_T ⊆ X₁`:**
  have h1 : X_T ⊆ X₁ := by
    intro x₀ hx₀
    by_contra hx₀_notX1
    let L : List V := [x₀]
    have hnd : L.Nodup := List.nodup_singleton x₀
    have hstep : ∀ i (hi : i + 1 < L.length), G.dir L[i] L[i + 1] := fun i hi => by simp [L] at hi
    have hne : L ≠ [] := List.cons_ne_nil _ _
    let M0 := pathBiasModel G L hnd hstep hne 0 (by norm_num)
    let M1 := pathBiasModel G L hnd hstep hne (1 / 4) (by norm_num)
    have hAgree : ∀ p ∈ ({(X₁, Y₁)} : Finset (Finset V × Finset V)),
        ∀ obs, M0.QXY p.1 p.2 obs = M1.QXY p.1 p.2 obs := by
      intro p hp obs
      rw [Finset.mem_singleton.mp hp]
      by_cases hx₀Y : x₀ ∈ Y₁
      · unfold CausalModel.QXY CausalModel.Q
        apply Finset.sum_congr rfl; intro o' _
        apply Finset.sum_congr rfl; intro lat _
        congr 1; apply Finset.prod_congr rfl; intro v hv
        have hne_v : v ≠ x₀ := fun e => (Finset.mem_sdiff.mp hv).2 (e ▸ hx₀Y)
        simp [M0, M1, pathBiasModel, L, hne_v]
      · -- `x₀ ∉ X₁ ∪ Y₁`, so `x₀` is summed out and `∑_{x₀} pV(x₀) = 1` in both!
        rw [M0.QXY_eq_sumOver, M1.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
        have hx₀_sum : x₀ ∈ Finset.univ \ (X₁ ∪ Y₁) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₀, by simp [hx₀_notX1, hx₀Y]⟩
        rw [← Finset.insert_erase hx₀_sum, sumOverSet_insert (Finset.notMem_erase x₀ _),
            sumOverSet_insert (Finset.notMem_erase x₀ _)]
        have hEval : ∀ (b0 : ℝ) (hb0 : |b0| ≤ 1 / 4),
            ∑ x : Bool, sumOverSet ((Finset.univ \ (X₁ ∪ Y₁)).erase x₀)
              ((pathBiasModel G L hnd hstep hne b0 hb0).Q (Finset.univ \ Y₁))
              (Function.update obs x₀ x) =
            ((1 : ℝ) / 2) ^ ((Finset.univ \ Y₁).erase x₀).card *
              ((2 : ℝ) ^ ((Finset.univ \ (X₁ ∪ Y₁)).erase x₀).card) := by
          intro b0 hb0
          have hx₀P : x₀ ∈ Finset.univ \ Y₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₀, hx₀Y⟩
          have hQval : ∀ (x : Bool) (o : ObsAssign (binObsDom V)),
              AgreeOn (Finset.univ \ ((Finset.univ \ (X₁ ∪ Y₁)).erase x₀)) o (Function.update obs x₀ x) →
              (pathBiasModel G L hnd hstep hne b0 hb0).Q (Finset.univ \ Y₁) o =
              ((1 : ℝ) / 2 + b0 * chi2 x) * ((1 : ℝ) / 2) ^ ((Finset.univ \ Y₁).erase x₀).card := by
            intro x o ho
            rw [Q_of_pUnit (pathBiasModel G L hnd hstep hne b0 hb0) (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl)]
            conv_lhs => rw [← Finset.insert_erase hx₀P, Finset.prod_insert (Finset.notMem_erase x₀ _)]
            have hox : o x₀ = x := by
              rw [ho x₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₀, Finset.notMem_erase x₀ _⟩),
                  Function.update_self]
            have h0 : (pathBiasModel G L hnd hstep hne b0 hb0).pV x₀ o (fun _ => PUnit.unit) =
                (1 : ℝ) / 2 + b0 * chi2 x := by simp [pathBiasModel, L, hox]
            have hrest : ∀ v ∈ (Finset.univ \ Y₁).erase x₀,
                (pathBiasModel G L hnd hstep hne b0 hb0).pV v o (fun _ => PUnit.unit) = (1 : ℝ) / 2 := by
              intro v hv; simp [pathBiasModel, L, (Finset.mem_erase.mp hv).1]
            rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const]
          have hinner : ∀ x : Bool,
              sumOverSet ((Finset.univ \ (X₁ ∪ Y₁)).erase x₀)
                ((pathBiasModel G L hnd hstep hne b0 hb0).Q (Finset.univ \ Y₁))
                (Function.update obs x₀ x) =
              ((1 : ℝ) / 2 + b0 * chi2 x) *
                (((1 : ℝ) / 2) ^ ((Finset.univ \ Y₁).erase x₀).card *
                 (2 : ℝ) ^ ((Finset.univ \ (X₁ ∪ Y₁)).erase x₀).card) := by
            intro x
            rw [sumOverSet_congr (hQval x), sumOverSet_const]
            have hc : ∏ v ∈ (Finset.univ \ (X₁ ∪ Y₁)).erase x₀, Fintype.card ((binObsDom V).Dom v) =
                2 ^ ((Finset.univ \ (X₁ ∪ Y₁)).erase x₀).card := by simp [binObsDom]
            rw [hc]; push_cast; ring
          simp_rw [hinner, ← Finset.sum_mul]
          have hs1 : ∑ x : Bool, ((1 : ℝ) / 2 + b0 * chi2 x) = 1 := by
            simp [chi2]; ring
          rw [hs1, one_mul]
        exact (hEval 0 (by norm_num)).trans (hEval (1 / 4) (by norm_num)).symm
    exact hSepTarget L hnd hstep hne (fun v hv => by simp [L] at hv; exact hv ▸ hXT_ST hx₀)
      (by simp [L, hx₀])
      (hid (binObsDom V) M0 M1 (pathBiasModel_isPositive G L hnd hstep hne 0 (by norm_num))
        (pathBiasModel_isPositive G L hnd hstep hne (1 / 4) (by norm_num)) hAgree (fun _ => false))
  -- **2. `S_T ⊆ Finset.univ \ Y₁`:**
  have h2 : S_T ⊆ Finset.univ \ Y₁ := by
    intro v₀ hv₀
    by_contra hv₀_not
    have hv₀Y : v₀ ∈ Y₁ := by simpa using hv₀_not
    rcases G.mem_ancIn_iff.mp hv₀ with ⟨x, hx, _, hpath⟩
    have hpathS : Relation.ReflTransGen (G.dirIn S_T) v₀ x := by
      refine Relation.ReflTransGen.head_induction_on hpath Relation.ReflTransGen.refl ?_
      intro p q hpq hqx ih
      have hpS : p ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
      have hqS : q ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
      exact Relation.ReflTransGen.head ⟨hpS, hqS, hpq.2.2⟩ ih
    rcases exists_nodup_dirPath hv₀ hpathS with ⟨L, hnd, hmem, ⟨hne, hhd, hlst⟩, hstep⟩
    let M0 := pathBiasModel G L hnd hstep hne 0 (by norm_num)
    let M1 := pathBiasModel G L hnd hstep hne (1 / 4) (by norm_num)
    have hAgree : ∀ p ∈ ({(X₁, Y₁)} : Finset (Finset V × Finset V)),
        ∀ obs, M0.QXY p.1 p.2 obs = M1.QXY p.1 p.2 obs := by
      intro p hp obs
      rw [Finset.mem_singleton.mp hp]
      unfold CausalModel.QXY CausalModel.Q
      apply Finset.sum_congr rfl; intro o' _
      apply Finset.sum_congr rfl; intro lat _
      congr 1; apply Finset.prod_congr rfl; intro v hv
      have hne_v : v ≠ L.head hne := fun e => (Finset.mem_sdiff.mp hv).2 (e ▸ hhd.symm ▸ hv₀Y)
      dsimp only [M0, M1, pathBiasModel]
      split_ifs with hvL h0
      · have hhead_eq : v = L.head hne := by
          rw [List.head_eq_getElem_zero hne]
          have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvL)
          simpa [h0] using this.symm
        exact absurd hhead_eq hne_v
      · rfl
      · rfl
    exact hSepTarget L hnd hstep hne hmem (hlst ▸ (Finset.mem_inter.mp hx).1)
      (hid (binObsDom V) M0 M1 (pathBiasModel_isPositive G L hnd hstep hne 0 (by norm_num))
        (pathBiasModel_isPositive G L hnd hstep hne (1 / 4) (by norm_num)) hAgree (fun _ => false))
  -- **3. `paOut G S_T ⊆ X₁ ∪ Y₁`:**
  have h3 : paOut G S_T ⊆ X₁ ∪ Y₁ := by
    intro w₀ hw₀
    by_contra hw₀_not
    simp only [Finset.mem_union, not_or] at hw₀_not
    rcases (Finset.mem_filter.mp hw₀).2 with ⟨hw₀S, s₀, hs₀S, hws⟩
    rcases G.mem_ancIn_iff.mp hs₀S with ⟨x, hx, _, hpath⟩
    have hpathS : Relation.ReflTransGen (G.dirIn S_T) s₀ x := by
      refine Relation.ReflTransGen.head_induction_on hpath Relation.ReflTransGen.refl ?_
      intro p q hpq hqx ih
      have hpS : p ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.1, Relation.ReflTransGen.head hpq hqx⟩
      have hqS : q ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
      exact Relation.ReflTransGen.head ⟨hpS, hqS, hpq.2.2⟩ ih
    rcases exists_nodup_dirPath hs₀S hpathS with ⟨L, hnd, hmem, ⟨hne, hhd, hlst⟩, hstep⟩
    have hw₀_notL : w₀ ∉ L := fun h => hw₀S (hmem w₀ h)
    -- Build `M0` (`pathBiasModel L 0`) and `M_w` (identical to `pathBiasModel L`, EXCEPT `L.head = s₀`
    -- has `1/2 + (1/4) * chi2 (o w₀) * chi2 (o s₀)`)!
    let M0 := pathBiasModel G L hnd hstep hne 0 (by norm_num)
    let Mw : CausalModel G (binObsDom V) :=
      { DomU := fun _ => PUnit
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => inferInstance
        pU := fun _ _ => 1
        pU_nonneg := fun _ _ => zero_le_one
        pU_sum_one := fun _ => by simp
        pV := fun v o _ =>
          if v = s₀ then (1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 (o w₀) * chi2 (o s₀)
          else M0.pV v o (fun _ => PUnit.unit)
        pV_nonneg := fun v o _ => by
          split_ifs
          · have : |((1 : ℝ) / 4) * chi2 (o w₀) * chi2 (o s₀)| = 1 / 4 := by
              rw [abs_mul, abs_mul, abs_chi2, abs_chi2]; norm_num
            linarith [(abs_le.mp (le_of_eq this)).1]
          · exact M0.pV_nonneg v o (fun _ => PUnit.unit)
        pV_local := fun v o₁ o₂ _ _ hv hdir _ => by
          split_ifs with hvs
          · subst hvs; rw [hv, hdir w₀ hws]
          · exact M0.pV_local v o₁ o₂ _ _ hv hdir (fun _ _ => rfl)
        pV_sum_one := fun v o _ => by
          split_ifs with hvs
          · subst hvs
            have hne_ws : w₀ ≠ v := fun e => hw₀S (e ▸ hs₀S)
            change ∑ x : Bool, ((1 : ℝ) / 2 + ((1 : ℝ) / 4) *
              chi2 (Function.update o v x w₀) * chi2 (Function.update o v x v)) = 1
            simp_rw [Function.update_self, Function.update_of_ne hne_ws]
            simp [chi2]; ring
          · exact M0.pV_sum_one v o (fun _ => PUnit.unit) }
    have hpos_w : Mw.IsPositive := isPositive_of_pos (fun _ _ => zero_lt_one) (fun v o _ => by
      dsimp only [Mw]; split_ifs
      · have : |((1 : ℝ) / 4) * chi2 (o w₀) * chi2 (o s₀)| = 1 / 4 := by
          rw [abs_mul, abs_mul, abs_chi2, abs_chi2]; norm_num
        linarith [(abs_le.mp (le_of_eq this)).1]
      · dsimp only [M0, pathBiasModel]; split_ifs with hvL h0
        · norm_num
        · have : |((1 : ℝ) / 4) * chi2 (o (L[L.idxOf v - 1]'(by have := List.idxOf_lt_length_iff.mpr hvL; omega))) * chi2 (o v)| = 1 / 4 := by
            rw [abs_mul, abs_mul, abs_chi2, abs_chi2]; norm_num
          linarith [(abs_le.mp (le_of_eq this)).1]
        · norm_num)
    -- On `(X₁, Y₁)`: `w₀ ∉ X₁ ∪ Y₁` is summed out, and `Mw.pV v` depends on `w₀` ONLY at `v = s₀`,
    -- where summing `1/2 * (1/2 + (1/4) χ(w₀) χ(s₀))` over `o w₀` gives `1/2 = ∑ 1/2 * (1/2)`!
    have hAgree : ∀ p ∈ ({(X₁, Y₁)} : Finset (Finset V × Finset V)),
        ∀ obs, M0.QXY p.1 p.2 obs = Mw.QXY p.1 p.2 obs := by
      intro p hp obs
      rw [Finset.mem_singleton.mp hp]
      rw [M0.QXY_eq_sumOver, Mw.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
      have hw₀_sum : w₀ ∈ Finset.univ \ (X₁ ∪ Y₁) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, by simp [hw₀_not.1, hw₀_not.2]⟩
      rw [← Finset.insert_erase hw₀_sum, sumOverSet_insert (Finset.notMem_erase w₀ _),
          sumOverSet_insert (Finset.notMem_erase w₀ _)]
      -- Swap `∑ x : Bool` inside `sumOverSet ((univ \ (X₁ ∪ Y₁)).erase w₀)`!
      have hSwap : ∀ (M : CausalModel G (binObsDom V)),
          ∑ x : Bool, sumOverSet ((Finset.univ \ (X₁ ∪ Y₁)).erase w₀) (M.Q (Finset.univ \ Y₁))
            (Function.update obs w₀ x) =
          sumOverSet ((Finset.univ \ (X₁ ∪ Y₁)).erase w₀) (fun o =>
            ∑ x : Bool, M.Q (Finset.univ \ Y₁) (Function.update o w₀ x)) obs := by
        intro M
        change ∑ x : (binObsDom V).Dom w₀, sumOverSet ((Finset.univ \ (X₁ ∪ Y₁)).erase w₀)
          (M.Q (Finset.univ \ Y₁)) (Function.update obs w₀ x) = _
        rw [← sumOverSet_insert (Finset.notMem_erase w₀ _), Finset.insert_eq,
            Finset.union_comm, sumOverSet_union_disjoint (by simp)]
        apply sumOverSet_congr; intro o _
        rw [show ({w₀} : Finset V) = insert w₀ ∅ from rfl, sumOverSet_insert (by simp)]
        simp_rw [sumOverSet_empty]
      rw [hSwap M0, hSwap Mw]
      apply sumOverSet_congr; intro o _
      -- Compare `∑ x : Bool, M0.Q P (update o w₀ x)` vs `∑ x : Bool, Mw.Q P (update o w₀ x)`!
      have hs₀P : s₀ ∈ Finset.univ \ Y₁ := h2 hs₀S
      have hw₀P : w₀ ∈ Finset.univ \ Y₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, hw₀_not.2⟩
      have hne_ws : w₀ ≠ s₀ := fun e => hw₀S (e ▸ hs₀S)
      have hQ_m0 : ∀ o' : ObsAssign (binObsDom V),
          M0.Q (Finset.univ \ Y₁) o' =
          M0.pV s₀ o' (fun _ => PUnit.unit) *
          ∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o' (fun _ => PUnit.unit) := by
        intro o'
        rw [Q_of_pUnit M0 (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl)]
        conv_lhs => rw [← Finset.insert_erase hs₀P, Finset.prod_insert (Finset.notMem_erase s₀ _)]
      have hQ_mw : ∀ o' : ObsAssign (binObsDom V),
          Mw.Q (Finset.univ \ Y₁) o' =
          Mw.pV s₀ o' (fun _ => PUnit.unit) *
          ∏ v ∈ (Finset.univ \ Y₁).erase s₀, Mw.pV v o' (fun _ => PUnit.unit) := by
        intro o'
        rw [Q_of_pUnit Mw (fun _ (a b : PUnit) => by cases a; cases b; rfl) (fun _ => PUnit.unit) (fun _ => rfl)]
        conv_lhs => rw [← Finset.insert_erase hs₀P, Finset.prod_insert (Finset.notMem_erase s₀ _)]
      -- All `v ≠ s₀` have `Mw.pV v = M0.pV v`, and are INDEPENDENT of `o w₀` (since `w₀ ∉ L`)!
      have hRest_eq : ∀ (x : Bool),
          (∏ v ∈ (Finset.univ \ Y₁).erase s₀, Mw.pV v (Function.update o w₀ x) (fun _ => PUnit.unit)) =
          ∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o (fun _ => PUnit.unit) := by
        intro x
        apply Finset.prod_congr rfl; intro v hv
        have hvs : v ≠ s₀ := (Finset.mem_erase.mp hv).1
        dsimp only [Mw]; rw [ite_eq_right hvs]
        dsimp only [M0, pathBiasModel]
        split_ifs with hvL h0
        · have hvw : v ≠ w₀ := fun e => hw₀_notL (e ▸ hvL)
          rw [Function.update_of_ne hvw]
        · have hvw : v ≠ w₀ := fun e => hw₀_notL (e ▸ hvL)
          have hlt := List.idxOf_lt_length_iff.mpr hvL
          have hp_ne : L[L.idxOf v - 1]'(by omega) ≠ w₀ := fun e =>
            hw₀_notL (e ▸ List.getElem_mem (by omega))
          rw [Function.update_of_ne hvw, Function.update_of_ne hp_ne]
        · rfl
      have hRest_eq0 : ∀ (x : Bool),
          (∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v (Function.update o w₀ x) (fun _ => PUnit.unit)) =
          ∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o (fun _ => PUnit.unit) := by
        intro x
        apply Finset.prod_congr rfl; intro v hv
        dsimp only [M0, pathBiasModel]
        split_ifs with hvL h0
        · have hvw : v ≠ w₀ := fun e => hw₀_notL (e ▸ hvL)
          rw [Function.update_of_ne hvw]
        · have hvw : v ≠ w₀ := fun e => hw₀_notL (e ▸ hvL)
          have hlt := List.idxOf_lt_length_iff.mpr hvL
          have hp_ne : L[L.idxOf v - 1]'(by omega) ≠ w₀ := fun e =>
            hw₀_notL (e ▸ List.getElem_mem (by omega))
          rw [Function.update_of_ne hvw, Function.update_of_ne hp_ne]
        · rfl
      have hM0_sum : (∑ x : Bool, M0.Q (Finset.univ \ Y₁) (Function.update o w₀ x)) =
          (∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o (fun _ => PUnit.unit)) := by
        have hstep_m0 : ∀ x : Bool, M0.Q (Finset.univ \ Y₁) (Function.update o w₀ x) =
            ((1 : ℝ) / 2) * (∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o (fun _ => PUnit.unit)) := by
          intro x
          rw [hQ_m0, hRest_eq0 x]
          congr 1
          have hs₀L : s₀ ∈ L := hhd ▸ List.head_mem hne
          have hidx0 : L.idxOf s₀ = 0 := by
            rw [← hhd, List.head_eq_getElem_zero hne]
            exact List.Nodup.idxOf_getElem hnd 0 (List.length_pos_iff.mpr hne)
          simp [M0, pathBiasModel, hs₀L, hidx0]
        simp_rw [hstep_m0, ← Finset.sum_mul]
        simp
      have hMw_sum : (∑ x : Bool, Mw.Q (Finset.univ \ Y₁) (Function.update o w₀ x)) =
          (∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o (fun _ => PUnit.unit)) := by
        have hstep_mw : ∀ x : Bool, Mw.Q (Finset.univ \ Y₁) (Function.update o w₀ x) =
            ((1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 x * chi2 (o s₀)) *
              (∏ v ∈ (Finset.univ \ Y₁).erase s₀, M0.pV v o (fun _ => PUnit.unit)) := by
          intro x
          rw [hQ_mw, hRest_eq x]
          congr 1
          dsimp only [Mw]
          rw [ite_eq_left rfl, Function.update_self, Function.update_of_ne hne_ws.symm]
        simp_rw [hstep_mw, ← Finset.sum_mul]
        have hs1 : ∑ x : Bool, ((1 : ℝ) / 2 + ((1 : ℝ) / 4) * chi2 x * chi2 (o s₀)) = 1 := by
          have hcT : chi2 true = -1 := rfl
          have hcF : chi2 false = 1 := rfl
          rw [Fintype.sum_bool, hcT, hcF]; ring
        rw [hs1, one_mul]
      rw [hM0_sum, hMw_sum]
    -- On `(X_T, Y_T)` at `obs = fun _ => false`: `w₀ ∈ Y_T` is FIXED to `false`, so `Mw` agrees
    -- IDENTICALLY with `pathBiasModel G L hnd hstep hne (1/4)` on `S_T`!
    let M1 := pathBiasModel G L hnd hstep hne (1 / 4) (by norm_num)
    have hMw_eq_M1 : Mw.QXY X_T Y_T (fun _ => false) = M1.QXY X_T Y_T (fun _ => false) := by
      rw [Mw.QXY_eq_sumOver_anc hDisjT, M1.QXY_eq_sumOver_anc hDisjT,
          ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
      apply sumOverSet_congr; intro o' ho'
      have how : o' w₀ = false :=
        ho' w₀ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w₀, fun h => hw₀S (Finset.mem_sdiff.mp h).1⟩)
      unfold CausalModel.Q
      apply Finset.sum_congr rfl; intro lat _
      congr 1; apply Finset.prod_congr rfl; intro v _
      dsimp only [Mw, M1, M0, pathBiasModel]
      by_cases hvs : v = s₀
      · subst hvs
        rw [ite_eq_left rfl]
        have hvL : v ∈ L := hhd ▸ List.head_mem hne
        have hidx0 : L.idxOf v = 0 := by
          rw [← hhd, List.head_eq_getElem_zero hne]
          exact List.Nodup.idxOf_getElem hnd 0 (List.length_pos_iff.mpr hne)
        rw [dite_eq_left hvL, dite_eq_left hidx0]
        simp [how, chi2]
      · rw [ite_eq_right hvs]
        by_cases hvL : v ∈ L
        · rw [dite_eq_left hvL, dite_eq_left hvL]
          by_cases h0 : L.idxOf v = 0
          · have hhead_eq : v = s₀ := by
              rw [← hhd, List.head_eq_getElem_zero hne]
              have := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hvL)
              simpa [h0] using this.symm
            exact absurd hhead_eq hvs
          · rw [dite_eq_right h0, dite_eq_right h0]
        · rw [dite_eq_right hvL, dite_eq_right hvL]
    have hEq := hid (binObsDom V) M0 Mw (pathBiasModel_isPositive G L hnd hstep hne 0 (by norm_num))
      hpos_w hAgree (fun _ => false)
    rw [hMw_eq_M1] at hEq
    exact hSepTarget L hnd hstep hne hmem (hlst ▸ (Finset.mem_inter.mp hx).1) hEq
  exact ⟨h1, h2, h3⟩

/-- Construct canonical `RouteData G X₁ Y₁` (non-private wrapper mirroring `SingleInputLatProj`). -/
private lemma exists_reachVia_list' {G : SemiMarkovianGraph V U} {W : Finset V}
    {x y : V} (_hy : y ∉ W) (h : reachVia G W x y) :
    ∃ ws : List V, ws.Nodup ∧ (∀ w ∈ ws, w ∈ W) ∧
      (ws = [] → x = y) ∧
      (∀ hne : ws ≠ [], ws.head hne = x ∧ G.dir (ws.getLast hne) y) ∧
      (∀ i (hi : i + 1 < ws.length), G.dir ws[i] ws[i + 1]) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_nil, by simp, fun _ => rfl, fun h => absurd rfl h, by simp⟩
  | @head a b hab hby ih =>
    rcases ih with ⟨ws, hnd, hm, hnil, hne, hst⟩
    have ha_not : a ∉ ws := by
      intro hmem
      rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, rfl⟩
      have hreach : ∀ k (hk : k < ws.length), k ≤ j →
          Relation.ReflTransGen G.dir (ws.head (List.ne_nil_of_mem hmem)) ws[k] := by
        intro k hk _
        induction k with
        | zero =>
          have h0 : ws.head (List.ne_nil_of_mem hmem) = ws[0]'hk := List.head_eq_getElem_zero _
          rw [h0]
        | succ m ihm => exact Relation.ReflTransGen.tail (ihm (by omega) (by omega)) (hst m hk)
      have h1 := hreach j hj (le_refl j)
      rw [(hne (List.ne_nil_of_mem hmem)).1] at h1
      exact G.acyclic ws[j] (Relation.TransGen.head' hab.2 h1)
    refine ⟨a :: ws, List.nodup_cons.mpr ⟨ha_not, hnd⟩, ?_, (fun h => by cases h), ?_, ?_⟩
    · intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
      · exact hab.1
      · exact hm w hw'
    · intro _
      refine ⟨rfl, ?_⟩
      cases ws with
      | nil => simpa [hnil rfl] using hab.2
      | cons c cs => exact (hne (List.cons_ne_nil c cs)).2
    · intro i hi
      cases i with
      | zero =>
        cases ws with
        | nil => simp at hi
        | cons c cs =>
          have hc : c = b := (hne (List.cons_ne_nil c cs)).1
          simpa [hc] using hab.2
      | succ k => exact hst k (Nat.lt_of_succ_lt_succ hi)

private noncomputable def mkRouteData' (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    RouteData G X₁ Y₁ := by
  classical
  let W₁ := G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
  have hX_notW : ∀ x : Vlp X₁, x.val ∉ W₁ := fun x hx => (Finset.mem_sdiff.mp hx).2 x.2
  have hdir_ex : ∀ e : DirEdgeLp G X₁ Y₁,
      ∃ ws : List V, ws.Nodup ∧ (∀ w ∈ ws, w ∈ W₁) ∧
        (ws = [] → G.dir e.1.1.val e.1.2.val) ∧
        (∀ hne : ws ≠ [], G.dir e.1.1.val (ws.head hne) ∧ G.dir (ws.getLast hne) e.1.2.val) ∧
        (∀ i (hi : i + 1 < ws.length), G.dir ws[i] ws[i + 1]) := by
    intro e
    rcases e.2 with ⟨_, c, hac, hcb⟩
    rcases exists_reachVia_list' (hX_notW e.1.2) hcb with ⟨ws, hnd, hm, hnil, hne, hst⟩
    exact ⟨ws, hnd, hm, fun h => hnil h ▸ hac, fun h => ⟨(hne h).1 ▸ hac, (hne h).2⟩, hst⟩
  have hbi_ex : ∀ p : Ulp G X₁ Y₁,
      ∃ (rt : V ⊕ U) (ws1 ws2 : List V),
        (∀ w₀, rt = Sum.inl w₀ → w₀ ∈ W₁) ∧
        ws1.Nodup ∧ (∀ w ∈ ws1, w ∈ W₁) ∧
        (∀ i (hi : i + 1 < ws1.length), G.dir ws1[i] ws1[i + 1]) ∧
        (∀ hne : ws1 ≠ [], G.dir (ws1.getLast hne) p.1.1.val) ∧
        ws2.Nodup ∧ (∀ w ∈ ws2, w ∈ W₁) ∧
        (∀ i (hi : i + 1 < ws2.length), G.dir ws2[i] ws2[i + 1]) ∧
        (∀ hne : ws2 ≠ [], G.dir (ws2.getLast hne) p.1.2.val) ∧
        (∀ w₀, rt = Sum.inl w₀ →
          (ws1 = [] → G.dir w₀ p.1.1.val) ∧ (∀ hne, G.dir w₀ (ws1.head hne)) ∧
          (ws2 = [] → G.dir w₀ p.1.2.val) ∧ (∀ hne, G.dir w₀ (ws2.head hne))) ∧
        (∀ u, rt = Sum.inr u →
          (ws1 = [] → G.uHasChild u p.1.1.val) ∧ (∀ hne, G.uHasChild u (ws1.head hne)) ∧
          (ws2 = [] → G.uHasChild u p.1.2.val) ∧ (∀ hne, G.uHasChild u (ws2.head hne))) := by
    intro p
    rcases p.2.2 with ⟨w₀, hw₀W, hwa, hwb⟩ | ⟨u, h12⟩
    · have hwa_step : ∃ c1, G.dir w₀ c1 ∧ reachVia G W₁ c1 p.1.1.val := by
        rcases Relation.ReflTransGen.cases_head hwa with heq | ⟨c1, ⟨_, hdir⟩, hrest⟩
        · exact absurd (heq ▸ hw₀W) (hX_notW p.1.1)
        · exact ⟨c1, hdir, hrest⟩
      have hwb_step : ∃ c2, G.dir w₀ c2 ∧ reachVia G W₁ c2 p.1.2.val := by
        rcases Relation.ReflTransGen.cases_head hwb with heq | ⟨c2, ⟨_, hdir⟩, hrest⟩
        · exact absurd (heq ▸ hw₀W) (hX_notW p.1.2)
        · exact ⟨c2, hdir, hrest⟩
      rcases hwa_step with ⟨c1, h1d, h1r⟩
      rcases hwb_step with ⟨c2, h2d, h2r⟩
      rcases exists_reachVia_list' (hX_notW p.1.1) h1r with ⟨ws1, hnd1, hm1, hnil1, hne1, hst1⟩
      rcases exists_reachVia_list' (hX_notW p.1.2) h2r with ⟨ws2, hnd2, hm2, hnil2, hne2, hst2⟩
      refine ⟨Sum.inl w₀, ws1, ws2, (fun w' hw' => by cases hw'; exact hw₀W),
        hnd1, hm1, hst1, (fun h => (hne1 h).2), hnd2, hm2, hst2, (fun h => (hne2 h).2),
        (fun w' hw' => by cases hw'; exact ⟨fun h => hnil1 h ▸ h1d, fun h => (hne1 h).1 ▸ h1d,
          fun h => hnil2 h ▸ h2d, fun h => (hne2 h).1 ▸ h2d⟩),
        (fun u hu => by cases hu)⟩
    · have hlegs : ∃ c1 c2, G.uHasChild u c1 ∧ G.uHasChild u c2 ∧
          reachVia G W₁ c1 p.1.1.val ∧ reachVia G W₁ c2 p.1.2.val := by
        rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨G.uChild₁ u, G.uChild₂ u, Or.inl rfl, Or.inr rfl, h1, h2⟩
        · exact ⟨G.uChild₂ u, G.uChild₁ u, Or.inr rfl, Or.inl rfl, h1, h2⟩
      rcases hlegs with ⟨c1, c2, hc1, hc2, h1r, h2r⟩
      rcases exists_reachVia_list' (hX_notW p.1.1) h1r with ⟨ws1, hnd1, hm1, hnil1, hne1, hst1⟩
      rcases exists_reachVia_list' (hX_notW p.1.2) h2r with ⟨ws2, hnd2, hm2, hnil2, hne2, hst2⟩
      refine ⟨Sum.inr u, ws1, ws2, (fun w' hw' => by cases hw'),
        hnd1, hm1, hst1, (fun h => (hne1 h).2), hnd2, hm2, hst2, (fun h => (hne2 h).2),
        (fun w' hw' => by cases hw'),
        (fun u' hu' => by cases hu'; exact ⟨fun h => hnil1 h ▸ hc1, fun h => (hne1 h).1 ▸ hc1,
          fun h => hnil2 h ▸ hc2, fun h => (hne2 h).1 ▸ hc2⟩)⟩
  exact
    { biRoot := fun p => Classical.choose (hbi_ex p)
      biRoot_fork_mem := fun p w₀ h => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).1 w₀ h
      nodes := fun ω => match ω with
        | Sum.inl e => Classical.choose (hdir_ex e)
        | Sum.inr (p, false) => Classical.choose (Classical.choose_spec (hbi_ex p))
        | Sum.inr (p, true) => Classical.choose (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))
      nodes_nodup := fun ω => by
        cases ω with
        | inl e => exact (Classical.choose_spec (hdir_ex e)).1
        | inr ps => rcases ps with ⟨p, side⟩; cases side
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.1
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.1
      nodes_mem := fun ω => by
        cases ω with
        | inl e => exact (Classical.choose_spec (hdir_ex e)).2.1
        | inr ps => rcases ps with ⟨p, side⟩; cases side
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.1
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.1
      nodes_step := fun ω => by
        cases ω with
        | inl e => exact (Classical.choose_spec (hdir_ex e)).2.2.2.2
        | inr ps => rcases ps with ⟨p, side⟩; cases side
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.1
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.1
      nodes_last := fun ω => by
        cases ω with
        | inl e => exact fun h => ((Classical.choose_spec (hdir_ex e)).2.2.2.1 h).2
        | inr ps => rcases ps with ⟨p, side⟩; cases side
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.1
                    · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.1
      dir_nil := fun e => (Classical.choose_spec (hdir_ex e)).2.2.1
      dir_head := fun e h => ((Classical.choose_spec (hdir_ex e)).2.2.2.1 h).1
      fork_nil := fun p side w₀ h => by
        cases side
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.1 w₀ h).1
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.1 w₀ h).2.2.1
      fork_head := fun p side w₀ h => by
        cases side
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.1 w₀ h).2.1
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.1 w₀ h).2.2.2
      conf_nil := fun p side u h => by
        cases side
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.2 u h).1
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.2 u h).2.2.1
      conf_head := fun p side u h => by
        cases side
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.2 u h).2.1
        · exact ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbi_ex p)))).2.2.2.2.2.2.2.2.2.2 u h).2.2.2 }

/-- Marginalization of a `depolK` chain of ANY length `k`: summing over all `k` relay outputs
equals `1` regardless of the initial input `x₀`! -/
private lemma depolK_chain_sum_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ε : ℝ) (k : ℕ) (x₀ : α) :
    (∑ ys : Fin k → α, ∏ i : Fin k,
      depolK α ε (ys i) (if _hi : i.1 = 0 then x₀ else ys ⟨i.1 - 1, by omega⟩)) = 1 := by
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    let e : ((Fin m → α) × α) ≃ (Fin (m + 1) → α) :=
      { toFun := fun p i => if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else p.2
        invFun := fun f => (fun j => f j.castSucc, f (Fin.last m))
        left_inv := fun ⟨g, x⟩ => Prod.ext (funext fun j => by simp [j.2]) (by simp)
        right_inv := fun f => funext fun i => by
          have hi2 : i.1 < m + 1 := i.2
          by_cases hi : i.1 < m
          · simp [hi]
          · have heq : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
            subst heq; simp }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ g : Fin m → α,
        (∑ x : α, ∏ i : Fin (m + 1),
          depolK α ε (e (g, x) i) (if hi : i.1 = 0 then x₀ else e (g, x) ⟨i.1 - 1, by omega⟩)) =
        ∏ i : Fin m, depolK α ε (g i) (if hi : i.1 = 0 then x₀ else g ⟨i.1 - 1, by omega⟩) := by
      intro g
      have hsplit : ∀ x : α,
          (∏ i : Fin (m + 1),
            depolK α ε (e (g, x) i) (if hi : i.1 = 0 then x₀ else e (g, x) ⟨i.1 - 1, by omega⟩)) =
          (∏ i : Fin m, depolK α ε (g i) (if hi : i.1 = 0 then x₀ else g ⟨i.1 - 1, by omega⟩)) *
          depolK α ε x (if hm : m = 0 then x₀ else g ⟨m - 1, by omega⟩) := by
        intro x
        rw [Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl; intro i _
          have hi2 := i.2
          have h1 : e (g, x) i.castSucc = g i := by simp [e, hi2]
          rw [h1]
          congr 1
          by_cases hi0 : i.1 = 0
          · simp [hi0]
          · simp only [Fin.val_castSucc, dite_eq_right hi0, e, Equiv.coe_fn_mk, dite_eq_left (by omega : i.1 - 1 < m)]
        · have h1 : e (g, x) (Fin.last m) = x := by simp [e]
          rw [h1]; congr 1
          by_cases hm : m = 0
          · simp [hm]
          · simp only [Fin.val_last, dite_eq_right hm, e, Equiv.coe_fn_mk, dite_eq_left (by omega : m - 1 < m)]
      simp_rw [hsplit, ← Finset.mul_sum, depolK_sum_one, mul_one]
    simp_rw [hinner]
    exact ih

private noncomputable def obsW {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (obs : ObsAssign (liftedDom R Dom_lp DomU_lp)) {v : V} (hv : v ∉ X₁) :
    RootSlot R DomU_lp v × RelaySlot R Dom_lp DomU_lp v :=
  cast (by simp [liftedDom, hv]) (obs v)

private lemma cast_eq_of_eq {α β : Type} (h : α = β) {x y : α} (hxy : x = y) :
    cast h x = cast h y := congrArg (cast h) hxy

private lemma obsW_eq_of_eq {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    {o₁ o₂ : ObsAssign (liftedDom R Dom_lp DomU_lp)} {v : V} (hv : v ∉ X₁) (h : o₁ v = o₂ v) :
    obsW o₁ hv = obsW o₂ hv := cast_eq_of_eq _ h

set_option maxHeartbeats 800000 in
/-- **General-Target Noisy-Channel Inverse Lift (`lift_strictPos_latProj_generalTarget`):**
Lifts ANY strictly positive model `M_lp` on `latProjGraph G X₁ Y₁` (with `M_lp.DomU = DomU_lp`)
to a strictly positive model `M` on `G` over `liftedDom R Dom_lp DomU_lp` such that for **EVERY**
subset `A_lp : Finset (Vlp X₁)` whose block `P_A := latProjBlock G W₁ (A_lp.image val)` satisfies
`paOut G P_A ⊆ X₁ ∪ Y₁` (including BOTH `A_lp = univ` and `A_lp = (S_T ∩ X₁).subtype _`),
`sumOverSet (P_A \ (A_lp.image val)) (M.Q P_A) obs = M_lp.Q A_lp (projObs obs)`! -/
theorem lift_strictPos_latProj_generalTarget
    {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (_hDisj : Disjoint X₁ Y₁)
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (M_lp : CausalModel (latProjGraph G X₁ Y₁) Dom_lp)
    (hDomU : M_lp.DomU = DomU_lp)
    (hpU_pos : ∀ u x, 0 < M_lp.pU u x)
    (hpV_pos : ∀ v obs lat, 0 < M_lp.pV v obs lat) :
    ∃ M : CausalModel G (liftedDom R Dom_lp DomU_lp),
      M.IsPositive ∧
      ∀ (A_lp : Finset (Vlp X₁)),
        let W₁ := G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
        let A := A_lp.image Subtype.val
        let P_A := latProjBlock G W₁ A
        paOut G P_A ⊆ X₁ ∪ Y₁ →
        ∀ obs, sumOverSet (P_A \ A) (M.Q P_A) obs = M_lp.Q A_lp (projObs obs) := by
  classical
  subst hDomU
  let G_lp := latProjGraph G X₁ Y₁
  let D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  let W₁ := D₁ \ X₁
  let D := liftedDom R Dom_lp M_lp.DomU
  let InWires (b : Vlp X₁) := {ω : WireIdx G X₁ Y₁ // wireDst ω = b}
  have hW_notX : ∀ {w : V}, w ∈ W₁ → w ∉ X₁ := fun hw => (Finset.mem_sdiff.mp hw).2
  let srcVal (ω : WireIdx G X₁ Y₁) (obs : ObsAssign D) (lat : ∀ u : U, ConfSlot R M_lp.DomU u) :
      wireVal Dom_lp M_lp.DomU ω :=
    match ω with
    | Sum.inl e => projObs obs e.1.1
    | Sum.inr (p, _) =>
      match h : R.biRoot p with
      | Sum.inl w₀ => (obsW obs (hW_notX (R.biRoot_fork_mem p w₀ h))).1 ⟨p, h⟩
      | Sum.inr u => lat u ⟨p, h⟩
  let relayPred (ω : WireIdx G X₁ Y₁) (i : Fin (R.nodes ω).length)
      (obs : ObsAssign D) (lat : ∀ u : U, ConfSlot R M_lp.DomU u) :
      wireVal Dom_lp M_lp.DomU ω :=
    if h0 : i.val = 0 then srcVal ω obs lat
    else
      let prev := (R.nodes ω)[i.val - 1]'(by omega)
      have hmem : prev ∈ R.nodes ω := List.getElem_mem (by omega)
      (obsW obs (hW_notX (R.nodes_mem ω prev hmem))).2 ⟨ω, hmem⟩
  let recvVal (ω : WireIdx G X₁ Y₁) (obs : ObsAssign D) (lat : ∀ u : U, ConfSlot R M_lp.DomU u) :
      wireVal Dom_lp M_lp.DomU ω :=
    if h0 : (R.nodes ω).length = 0 then srcVal ω obs lat
    else
      let last := (R.nodes ω)[(R.nodes ω).length - 1]'(by omega)
      have hmem : last ∈ R.nodes ω := List.getElem_mem (by omega)
      (obsW obs (hW_notX (R.nodes_mem ω last hmem))).2 ⟨ω, hmem⟩
  let recObs (b : Vlp X₁) (val_b : Dom_lp.Dom b)
      (vals : ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ObsAssign Dom_lp :=
    fun a =>
      if hEq : a = b then hEq ▸ val_b
      else if hDir : G_lp.dir a b then vals ⟨Sum.inl ⟨(a, b), hDir⟩, rfl⟩
      else Classical.arbitrary (Dom_lp.Dom a)
  let recLat (b : Vlp X₁)
      (vals : ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ∀ p : Ulp G X₁ Y₁, M_lp.DomU p :=
    fun p =>
      if h1 : p.1.1 = b then vals ⟨Sum.inr (p, false), h1⟩
      else if h2 : p.1.2 = b then vals ⟨Sum.inr (p, true), h2⟩
      else Classical.arbitrary (M_lp.DomU p)
  -- Choose `ε ∈ (0, 1)` small enough for strict positivity of every `b : Vlp X₁`!
  let m_min : ℝ :=
    if hne : (Finset.univ : Finset (Vlp X₁)).Nonempty then
      Finset.univ.inf' hne (fun b : Vlp X₁ =>
        Finset.univ.inf' Finset.univ_nonempty (fun obs : ObsAssign Dom_lp =>
          Finset.univ.inf' Finset.univ_nonempty (fun lat : ∀ p : Ulp G X₁ Y₁, M_lp.DomU p =>
            M_lp.pV b obs lat)))
    else 1
  have hm_pos : 0 < m_min := by
    dsimp only [m_min]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro b _
      rw [Finset.lt_inf'_iff]; intro obs _; rw [Finset.lt_inf'_iff]; intro lat _
      exact hpV_pos b obs lat
    · exact zero_lt_one
  have hm_le : ∀ b obs lat, m_min ≤ M_lp.pV b obs lat := fun b obs lat => by
    have hne : (Finset.univ : Finset (Vlp X₁)).Nonempty := ⟨b, Finset.mem_univ b⟩
    dsimp only [m_min]; rw [dite_eq_left hne]
    exact le_trans (Finset.inf'_le _ (Finset.mem_univ b))
      (le_trans (Finset.inf'_le _ (Finset.mem_univ obs)) (Finset.inf'_le _ (Finset.mem_univ lat)))
  let Lmax : ℕ := Finset.univ.sup (fun ω : WireIdx G X₁ Y₁ => (R.nodes ω).length)
  let Wmax : ℕ := Finset.univ.sup (fun b : Vlp X₁ => Fintype.card (InWires b))
  let Cmax : ℕ := Finset.univ.sup (fun b : Vlp X₁ =>
    Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1))
  let denom : ℝ :=
    ((Cmax : ℝ) + 1) * ((Wmax : ℝ) + 1) * ((2 : ℝ) ^ Wmax) * (2 * ((Lmax : ℝ) + 1)) + 1
  let ε : ℝ := min (1 / (2 * ((Lmax : ℝ) + 1))) (m_min / (2 * denom))
  have hε0 : 0 < ε := lt_min (by positivity) (by
    have hdp : 0 < denom := by dsimp only [denom]; positivity
    positivity)
  have hε_small : ((Lmax : ℝ) + 1) * ε ≤ 1 / 2 := by
    calc ((Lmax : ℝ) + 1) * ε ≤ ((Lmax : ℝ) + 1) * (1 / (2 * ((Lmax : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = 1 / 2 := by field_simp
  have hε1 : ε < 1 := by
    have hL1 : (1 : ℝ) ≤ (Lmax : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Lmax]
    nlinarith
  have hε_pos_sum : ∀ (b : Vlp X₁) (val_b : Dom_lp.Dom b)
      (recvs : ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
      0 < ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
        M_lp.pV b (recObs b val_b vals) (recLat b vals) *
        ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
          (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvs ω) := by
    intro b val_b recvs
    have hbound := tensor_depolKinv_sub_abs_le (ι := InWires b)
      (fun ω => wireVal Dom_lp M_lp.DomU ω.1)
      (fun ω => (R.nodes ω.1).length) Lmax
      (fun ω => Finset.le_sup (f := fun ω : WireIdx G X₁ Y₁ => (R.nodes ω).length) (Finset.mem_univ ω.1))
      (le_of_lt hε0) hε_small
      (fun vals => M_lp.pV b (recObs b val_b vals) (recLat b vals))
      (fun vals => M_lp.pV_nonneg b _ _)
      (fun vals => by
        have hsum := M_lp.pV_sum_one b (recObs b val_b vals) (recLat b vals)
        have hle := Finset.single_le_sum
          (f := fun x => M_lp.pV b (Function.update (recObs b val_b vals) b x) (recLat b vals))
          (fun _ _ => M_lp.pV_nonneg _ _ _) (Finset.mem_univ (recObs b val_b vals b))
        simp only [Function.update_eq_self] at hle; linarith)
      recvs
    have hle_half : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) *
        (Fintype.card (InWires b) : ℝ) * (2 : ℝ) ^ Fintype.card (InWires b) *
        (2 * ((Lmax : ℝ) + 1) * ε) ≤ m_min / 2 := by
      have hC_le : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) ≤ (Cmax : ℝ) + 1 := by
        have h1 : Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) ≤ Cmax :=
          Finset.le_sup (f := fun b : Vlp X₁ => Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1)) (Finset.mem_univ b)
        have h2 : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) ≤ (Cmax : ℝ) := Nat.cast_le.mpr h1
        linarith
      have hW_le' : Fintype.card (InWires b) ≤ Wmax :=
        Finset.le_sup (f := fun b : Vlp X₁ => Fintype.card (InWires b)) (Finset.mem_univ b)
      have hW_le : (Fintype.card (InWires b) : ℝ) ≤ (Wmax : ℝ) + 1 := by
        have h2 : (Fintype.card (InWires b) : ℝ) ≤ (Wmax : ℝ) := Nat.cast_le.mpr hW_le'
        linarith
      have hpow_le : (2 : ℝ) ^ Fintype.card (InWires b) ≤ (2 : ℝ) ^ Wmax :=
        pow_le_pow_right₀ (by norm_num) hW_le'
      have hprod1 : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) *
          (Fintype.card (InWires b) : ℝ) ≤ ((Cmax : ℝ) + 1) * ((Wmax : ℝ) + 1) :=
        mul_le_mul hC_le hW_le (Nat.cast_nonneg _) (by positivity)
      have hprod2 : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) *
          (Fintype.card (InWires b) : ℝ) * (2 : ℝ) ^ Fintype.card (InWires b) ≤
          ((Cmax : ℝ) + 1) * ((Wmax : ℝ) + 1) * (2 : ℝ) ^ Wmax :=
        mul_le_mul hprod1 hpow_le (by positivity) (by positivity)
      have hprod3 : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) *
          (Fintype.card (InWires b) : ℝ) * (2 : ℝ) ^ Fintype.card (InWires b) *
          (2 * ((Lmax : ℝ) + 1) * ε) ≤ denom * ε := by
        have h4 : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) *
            (Fintype.card (InWires b) : ℝ) * (2 : ℝ) ^ Fintype.card (InWires b) *
            (2 * ((Lmax : ℝ) + 1) * ε) ≤
            ((Cmax : ℝ) + 1) * ((Wmax : ℝ) + 1) * (2 : ℝ) ^ Wmax * (2 * ((Lmax : ℝ) + 1) * ε) :=
          mul_le_mul_of_nonneg_right hprod2 (by positivity)
        have h5 : ((Cmax : ℝ) + 1) * ((Wmax : ℝ) + 1) * (2 : ℝ) ^ Wmax * (2 * ((Lmax : ℝ) + 1) * ε) ≤ denom * ε := by
          dsimp only [denom]; nlinarith [hε0]
        exact le_trans h4 h5
      have hdp : 0 < denom := by dsimp only [denom]; positivity
      have h6 : denom * ε ≤ denom * (m_min / (2 * denom)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hdp)
      have h7 : denom * (m_min / (2 * denom)) = m_min / 2 := by field_simp
      linarith
    have hge := hm_le b (recObs b val_b recvs) (recLat b recvs)
    linarith [(abs_le.mp (le_trans hbound hle_half)).1]
  -- Locality helpers (exact mirror of `SingleInputLatProj.lean`):
  have hsrc_local_dir : ∀ (e : DirEdgeLp G X₁ Y₁) (o₁ o₂ : ObsAssign D) (l₁ l₂),
      o₁ e.1.1.val = o₂ e.1.1.val → srcVal (Sum.inl e) o₁ l₁ = srcVal (Sum.inl e) o₂ l₂ := by
    intro e o₁ o₂ l₁ l₂ heq
    simp only [srcVal, projObs]; exact cast_eq_of_eq _ heq
  have hsrc_local_bi : ∀ (p : Ulp G X₁ Y₁) (side : Bool) (o₁ o₂ : ObsAssign D) (l₁ l₂),
      (∀ w₀, R.biRoot p = Sum.inl w₀ → o₁ w₀ = o₂ w₀) →
      (∀ u, R.biRoot p = Sum.inr u → l₁ u = l₂ u) →
      srcVal (Sum.inr (p, side)) o₁ l₁ = srcVal (Sum.inr (p, side)) o₂ l₂ := by
    intro p side o₁ o₂ l₁ l₂ ho hl
    dsimp only [srcVal]
    split
    · next w₀ h => rw [obsW_eq_of_eq _ (ho w₀ h)]
    · next u h => rw [hl u h]
  have hrecv_local : ∀ (b : Vlp X₁) (ω : InWires b) (o₁ o₂ : ObsAssign D) (l₁ l₂),
      (∀ w, G.dir w b.val → o₁ w = o₂ w) →
      (∀ u, G.uHasChild u b.val → l₁ u = l₂ u) →
      recvVal ω.1 o₁ l₁ = recvVal ω.1 o₂ l₂ := by
    intro b ⟨ω, hdst⟩ o₁ o₂ l₁ l₂ hdir hlat
    dsimp only [recvVal]
    split_ifs with h0
    · have hnil : R.nodes ω = [] := List.eq_nil_of_length_eq_zero h0
      cases ω with
      | inl e => exact hsrc_local_dir e o₁ o₂ l₁ l₂ (hdir _ (hdst ▸ R.dir_nil e hnil))
      | inr ps =>
        rcases ps with ⟨p, side⟩
        exact hsrc_local_bi p side o₁ o₂ l₁ l₂
          (fun w₀ hrt => hdir w₀ (hdst ▸ R.fork_nil p side w₀ hrt hnil))
          (fun u hrt => hlat u (hdst ▸ R.conf_nil p side u hrt hnil))
    · have hne : R.nodes ω ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h0)
      have hd : G.dir ((R.nodes ω)[(R.nodes ω).length - 1]'(by omega)) b.val := by
        rw [← List.getLast_eq_getElem hne]; exact hdst ▸ R.nodes_last ω hne
      rw [obsW_eq_of_eq _ (hdir _ hd)]
  let M : CausalModel G D :=
    { DomU := fun u => ConfSlot R M_lp.DomU u
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => inferInstance
      pU := fun u val => ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}, M_lp.pU p.1 (val p)
      pU_nonneg := fun u val => Finset.prod_nonneg (fun p _ => M_lp.pU_nonneg p.1 (val p))
      pU_sum_one := fun u => by
        rw [← Fintype.prod_sum (fun (p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}) x => M_lp.pU p.1 x)]
        exact Finset.prod_eq_one (fun p _ => by convert M_lp.pU_sum_one p.1)
      pV := fun v obs lat =>
        if hv : v ∈ X₁ then
          let b : Vlp X₁ := ⟨v, hv⟩
          ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b (recObs b (projObs obs b) vals) (recLat b vals) *
            ∏ ω : InWires b,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω) (recvVal ω.1 obs lat)
        else
          let rw_val := obsW obs hv
          (∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rw_val.1 p)) *
          (∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rw_val.2 ω)
              (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat))
      pV_nonneg := fun v obs lat => by
        split_ifs with hv
        · exact le_of_lt (hε_pos_sum ⟨v, hv⟩ (projObs obs ⟨v, hv⟩) (fun ω => recvVal ω.1 obs lat))
        · exact mul_nonneg (Finset.prod_nonneg (fun p _ => M_lp.pU_nonneg p.1 _))
            (Finset.prod_nonneg (fun ω _ => le_of_lt (depolK_pos hε0 hε1 _ _)))
      pV_local := fun v o₁ o₂ l₁ l₂ hv_eq hdir hlat => by
        split_ifs with hv
        · apply Finset.sum_congr rfl; intro vals _
          have hpb : projObs o₁ ⟨v, hv⟩ = projObs o₂ ⟨v, hv⟩ := by
            simp only [projObs]; exact cast_eq_of_eq _ hv_eq
          have hpr : (∏ ω : InWires ⟨v, hv⟩,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω) (recvVal ω.1 o₁ l₁)) =
              ∏ ω : InWires ⟨v, hv⟩,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω) (recvVal ω.1 o₂ l₂) := by
            apply Finset.prod_congr rfl; intro ω _
            rw [hrecv_local ⟨v, hv⟩ ω o₁ o₂ l₁ l₂ hdir hlat]
          rw [hpb, hpr]
        · have hob := obsW_eq_of_eq hv hv_eq
          have hpr : (∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε ((obsW o₂ hv).2 ω)
                (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ o₁ l₁)) =
              ∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε ((obsW o₂ hv).2 ω)
                (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ o₂ l₂) := by
            apply Finset.prod_congr rfl; intro ⟨ω, hw⟩ _
            apply congrArg (depolK (wireVal Dom_lp M_lp.DomU ω) ε ((obsW o₂ hv).2 ⟨ω, hw⟩))
            dsimp only [relayPred]
            split_ifs with hi0
            · have hne : R.nodes ω ≠ [] := List.ne_nil_of_mem hw
              have hhead : (R.nodes ω).head hne = v := by
                rw [List.head_eq_getElem_zero hne]
                simpa [hi0] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
              cases ω with
              | inl e => exact hsrc_local_dir e o₁ o₂ l₁ l₂ (hdir _ (hhead ▸ R.dir_head e hne))
              | inr ps =>
                rcases ps with ⟨p, side⟩
                exact hsrc_local_bi p side o₁ o₂ l₁ l₂
                  (fun w₀ hrt => hdir w₀ (hhead ▸ R.fork_head p side w₀ hrt hne))
                  (fun u hrt => hlat u (hhead ▸ R.conf_head p side u hrt hne))
            · have hidx_lt : (R.nodes ω).idxOf v < (R.nodes ω).length := List.idxOf_lt_length_iff.mpr hw
              have hstep : G.dir ((R.nodes ω)[(R.nodes ω).idxOf v - 1]'(by omega))
                  ((R.nodes ω)[(R.nodes ω).idxOf v]'hidx_lt) := by
                have h1 := R.nodes_step ω ((R.nodes ω).idxOf v - 1) (by omega)
                simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using h1
              rw [List.getElem_idxOf hidx_lt] at hstep
              rw [obsW_eq_of_eq _ (hdir _ hstep)]
          dsimp only; rw [hob, hpr]
      pV_sum_one := fun v obs lat => by
        by_cases hv : v ∈ X₁
        · let b : Vlp X₁ := ⟨v, hv⟩
          have hdom_eq : D.Dom v = Dom_lp.Dom b := by simp [D, liftedDom, hv, b]
          let eV : D.Dom v ≃ Dom_lp.Dom b := Equiv.cast hdom_eq
          rw [Fintype.sum_equiv eV _ (fun val_b =>
            ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b (recObs b val_b vals) (recLat b vals) *
              ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvVal ω.1 obs lat))
            (fun val => by
              simp only [dite_eq_left hv, eV, Equiv.cast_apply]
              apply Finset.sum_congr rfl; intro vals _
              have hpb : projObs (Function.update obs v val) b = cast hdom_eq val := by
                simp [projObs, b, Function.update_self]
              rw [hpb]; congr 1
              apply Finset.prod_congr rfl; intro ω _; congr 1
              apply hrecv_local b ω (Function.update obs v val) obs lat lat
              · intro w hd; exact Function.update_of_ne (fun h => by rw [h] at hd; exact G.acyclic v (Relation.TransGen.single hd)) val obs
              · intro _ _; rfl)]
          rw [Finset.sum_comm]
          have hinner : ∀ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
              (∑ val_b : Dom_lp.Dom b,
                M_lp.pV b (recObs b val_b vals) (recLat b vals) *
                ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                  (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvVal ω.1 obs lat)) =
              ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvVal ω.1 obs lat) := by
            intro vals; rw [← Finset.sum_mul]
            have h1 : ∑ val_b : Dom_lp.Dom b, M_lp.pV b (recObs b val_b vals) (recLat b vals) = 1 := by
              have hsum := M_lp.pV_sum_one b (recObs b (Classical.arbitrary _) vals) (recLat b vals)
              rw [← hsum]
              apply Finset.sum_congr rfl; intro val_b _
              apply M_lp.pV_local b _ _ _ _ (by simp [recObs])
              · intro a hd
                have hne : a ≠ b := fun h => by rw [h] at hd; exact G_lp.acyclic b (Relation.TransGen.single hd)
                simp [recObs, hne]
              · intro _ _; rfl
            rw [h1, one_mul]
          simp_rw [hinner]
          rw [← Fintype.prod_sum (fun (ω : InWires b) x =>
            depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
              (1 - (1 - ε) ^ (R.nodes ω.1).length) x (recvVal ω.1 obs lat))]
          exact Finset.prod_eq_one (fun ω _ => depolKinv_sum_one
            (by have : (0 : ℝ) < (1 - ε) ^ (R.nodes ω.1).length := pow_pos (by linarith) _; linarith) _)
        · have hdom_eq : D.Dom v = (RootSlot R M_lp.DomU v × RelaySlot R Dom_lp M_lp.DomU v) := by
            simp [D, liftedDom, hv]
          let eW : D.Dom v ≃ (RootSlot R M_lp.DomU v × RelaySlot R Dom_lp M_lp.DomU v) := Equiv.cast hdom_eq
          rw [Fintype.sum_equiv eW _ (fun rw_val =>
            (∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rw_val.1 p)) *
            (∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rw_val.2 ω)
                (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat)))
            (fun val => by
              simp only [dite_eq_right hv, eW, Equiv.cast_apply]
              have hob : obsW (Function.update obs v val) hv = cast hdom_eq val := by
                simp [obsW, Function.update_self]
              rw [hob]; congr 1
              apply Finset.prod_congr rfl; intro ⟨ω, hw⟩ _; congr 1
              dsimp only [relayPred]
              split_ifs with hi0
              · have hne : R.nodes ω ≠ [] := List.ne_nil_of_mem hw
                have hhead : (R.nodes ω).head hne = v := by
                  rw [List.head_eq_getElem_zero hne]
                  simpa [hi0] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
                cases ω with
                | inl e =>
                  have hd : G.dir e.1.1.val v := hhead ▸ R.dir_head e hne
                  exact hsrc_local_dir e (Function.update obs v val) obs lat lat (Function.update_of_ne (fun h => by rw [h] at hd; exact G.acyclic v (Relation.TransGen.single hd)) val obs)
                | inr ps =>
                  rcases ps with ⟨p, side⟩
                  exact hsrc_local_bi p side _ _ _ _
                    (fun w₀ hrt => Function.update_of_ne (fun h => by have hd := hhead ▸ R.fork_head p side w₀ hrt hne; rw [h] at hd; exact G.acyclic v (Relation.TransGen.single hd)) val obs)
                    (fun _ _ => rfl)
              · have hidx_lt : (R.nodes ω).idxOf v < (R.nodes ω).length := List.idxOf_lt_length_iff.mpr hw
                have hstep : G.dir ((R.nodes ω)[(R.nodes ω).idxOf v - 1]'(by omega)) v := by
                  have h1 := R.nodes_step ω ((R.nodes ω).idxOf v - 1) (by omega)
                  have h2 : (R.nodes ω)[(R.nodes ω).idxOf v]'hidx_lt = v := List.getElem_idxOf hidx_lt
                  simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0), h2] using h1
                rw [obsW_eq_of_eq _ (Function.update_of_ne (fun h => by rw [h] at hstep; exact G.acyclic v (Relation.TransGen.single hstep)) val obs)])]
          rw [Fintype.sum_prod_type]
          have h1 : ∀ rt : RootSlot R M_lp.DomU v,
              (∑ rl : RelaySlot R Dom_lp M_lp.DomU v,
                (∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rt p)) *
                (∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
                  depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rl ω)
                    (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat))) =
              ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rt p) := by
            intro rt
            rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω}) x =>
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε x
                (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat))]
            rw [Finset.prod_eq_one (fun ω _ => depolK_sum_one _ _), mul_one]
          simp_rw [h1]
          rw [← Fintype.prod_sum (fun (p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}) x => M_lp.pU p.1 x)]
          exact Finset.prod_eq_one (fun p _ => by convert M_lp.pU_sum_one p.1) }
  have hposM : M.IsPositive :=
    isPositive_of_pos (fun u val => Finset.prod_pos (fun p _ => hpU_pos p.1 (val p))) (fun v obs lat => by
      dsimp only [M]; split_ifs with hv
      · exact hε_pos_sum ⟨v, hv⟩ _ _
      · exact mul_pos (Finset.prod_pos (fun p _ => hpU_pos p.1 _))
          (Finset.prod_pos (fun ω _ => depolK_pos hε0 hε1 _ _)))
  refine ⟨M, hposM, ?_⟩
  -- **Unified block evaluation: for ANY `A_lp` with `P_A := latProjBlock G W₁ A` and
  -- `paOut G P_A ⊆ X₁ ∪ Y₁`, `sumOverSet (P_A \ A) (M.Q P_A) obs = M_lp.Q A_lp (projObs obs)`!**
  intro A_lp W₁' A P_A hpa obs
  set W_A := P_A \ A
  have hWA_sub : W_A ⊆ W₁ := by
    intro w hw
    obtain ⟨hwP, hwA⟩ := Finset.mem_sdiff.mp hw
    simp only [P_A, latProjBlock, Finset.mem_union, Finset.mem_filter] at hwP
    exact hwP.resolve_left hwA |>.1
  have hPA_split : P_A = A ∪ W_A := (Finset.union_sdiff_of_subset (PGIDHorizon.subset_latProjBlock G W₁ A)).symm
  have hAW_disj : Disjoint A W_A := Finset.disjoint_sdiff
  have hA_X1 : A ⊆ X₁ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩; exact w.2
  -- Key structural facts about `W_A` under `paOut G P_A ⊆ X₁ ∪ Y₁`:
  -- 1. If `wireDst ω ∈ A_lp`, EVERY node in `R.nodes ω` lies in `W_A` (and fork root lies in `W_A`)!
  have hBack_PA : ∀ w ∈ W₁, ∀ v ∈ P_A, G.dir w v → w ∈ W_A := by
    intro w hwW v hvP hdir
    by_contra hwNotWA
    have hwNotP : w ∉ P_A := fun hwP => hwNotWA (Finset.mem_sdiff.mpr ⟨hwP, fun hwA => (Finset.mem_sdiff.mp hwW).2 (hA_X1 hwA)⟩)
    have hw_pa : w ∈ paOut G P_A := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwNotP, v, hvP, hdir⟩
    have hwXY := hpa hw_pa
    have hwD1 := (Finset.mem_sdiff.mp hwW).1
    have hwNotY : w ∉ Y₁ := (Finset.mem_sdiff.mp (G.ancIn_subset _ _ hwD1)).2
    exact (Finset.mem_sdiff.mp hwW).2 ((Finset.mem_union.mp hwXY).resolve_right hwNotY)
  have hNodes_in_WA : ∀ ω : WireIdx G X₁ Y₁, wireDst ω ∈ A_lp →
      ∀ w ∈ R.nodes ω, w ∈ W_A := by
    intro ω hdst w hw
    rcases List.mem_iff_getElem.mp hw with ⟨i, hi, rfl⟩
    -- Backward induction from `R.nodes ω` end (which has edge to `wireDst ω ∈ A ⊆ P_A`)!
    have hback : ∀ d, ∀ j (hj : j < (R.nodes ω).length), (R.nodes ω).length - 1 - j = d →
        (R.nodes ω)[j]'hj ∈ W_A := by
      intro d
      induction d with
      | zero =>
        intro j hj hd
        have hne : R.nodes ω ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hj_eq : j = (R.nodes ω).length - 1 := by omega
        subst hj_eq
        have hdir : G.dir ((R.nodes ω)[(R.nodes ω).length - 1]'hj) (wireDst ω).1 := by
          rw [← List.getLast_eq_getElem hne]; exact R.nodes_last ω hne
        exact hBack_PA _ (R.nodes_mem ω _ (List.getElem_mem hj)) _
          (PGIDHorizon.subset_latProjBlock G W₁ A (Finset.mem_image.mpr ⟨wireDst ω, hdst, rfl⟩)) hdir
      | succ d ih =>
        intro j hj hd
        have hnext : (R.nodes ω)[j + 1]'(by omega) ∈ W_A := ih (j + 1) (by omega) (by omega)
        exact hBack_PA _ (R.nodes_mem ω _ (List.getElem_mem hj)) _
          (Finset.mem_sdiff.mp hnext).1 (R.nodes_step ω j (by omega))
    exact hback ((R.nodes ω).length - 1 - i) i hi rfl
  have hFork_in_WA : ∀ (p : Ulp G X₁ Y₁) (w₀ : V), R.biRoot p = Sum.inl w₀ →
      (p.1.1 ∈ A_lp ∨ p.1.2 ∈ A_lp) → w₀ ∈ W_A := by
    intro p w₀ hrt hside
    rcases hside with h1 | h2
    · by_cases hnil : R.nodes (Sum.inr (p, false)) = []
      · exact hBack_PA w₀ (R.biRoot_fork_mem p w₀ hrt) p.1.1.1
          (PGIDHorizon.subset_latProjBlock G W₁ A (Finset.mem_image.mpr ⟨p.1.1, h1, rfl⟩))
          (R.fork_nil p false w₀ hrt hnil)
      · exact hBack_PA w₀ (R.biRoot_fork_mem p w₀ hrt) _
          (Finset.mem_sdiff.mp (hNodes_in_WA (Sum.inr (p, false)) h1 _ (List.head_mem hnil))).1
          (R.fork_head p false w₀ hrt hnil)
    · by_cases hnil : R.nodes (Sum.inr (p, true)) = []
      · exact hBack_PA w₀ (R.biRoot_fork_mem p w₀ hrt) p.1.2.1
          (PGIDHorizon.subset_latProjBlock G W₁ A (Finset.mem_image.mpr ⟨p.1.2, h2, rfl⟩))
          (R.fork_nil p true w₀ hrt hnil)
      · exact hBack_PA w₀ (R.biRoot_fork_mem p w₀ hrt) _
          (Finset.mem_sdiff.mp (hNodes_in_WA (Sum.inr (p, true)) h2 _ (List.head_mem hnil))).1
          (R.fork_head p true w₀ hrt hnil)
  -- 2. For ANY wire `ω`, the indices `i` with `(R.nodes ω)[i] ∈ W_A` form a **prefix** `{i | i < k_ω}`!
  have hPrefix_WA : ∀ (ω : WireIdx G X₁ Y₁) (i j : ℕ) (hj : j < (R.nodes ω).length) (hij : i ≤ j),
      (R.nodes ω)[j]'hj ∈ W_A → (R.nodes ω)[i]'(lt_of_le_of_lt hij hj) ∈ W_A := by
    intro ω i j hj hij hmem
    have hback : ∀ d, ∀ i' (hi' : i' < (R.nodes ω).length), i' + d = j → (R.nodes ω)[i']'hi' ∈ W_A := by
      intro d
      induction d with
      | zero =>
        intro i' hi' heq
        have : i' = j := by omega
        subst this; exact hmem
      | succ d ih =>
        intro i' hi' heq
        have hnext : (R.nodes ω)[i' + 1]'(by omega) ∈ W_A := ih (i' + 1) (by omega) (by omega)
        exact hBack_PA _ (R.nodes_mem ω _ (List.getElem_mem hi')) _
          (Finset.mem_sdiff.mp hnext).1 (R.nodes_step ω i' (by omega))
    exact hback (j - i) i (lt_of_le_of_lt hij hj) (by omega)
  let prefLen (ω : WireIdx G X₁ Y₁) : ℕ := ((R.nodes ω).filter (fun w => w ∈ W_A)).length
  have hPref_iff : ∀ (ω : WireIdx G X₁ Y₁) (i : Fin (R.nodes ω).length),
      (R.nodes ω)[i.1] ∈ W_A ↔ i.1 < prefLen ω := by
    intro ω i
    -- Because `(R.nodes ω)[j] ∈ W_A` is downward-closed in `j`, `filter (· ∈ W_A)` is a prefix!
    have hfilt_eq : (R.nodes ω).filter (fun w => w ∈ W_A) = (R.nodes ω).take (prefLen ω) := by
      -- General lemma: if `p` is downward-closed on indices of `l`, `l.filter p = l.take (l.filter p).length`!
      have hgen : ∀ (l : List V) (p : V → Bool),
          (∀ a b (hb : b < l.length) (hab : a ≤ b), p (l[b]'hb) = true → p (l[a]'(lt_of_le_of_lt hab hb)) = true) →
          l.filter p = l.take (l.filter p).length := by
        intro l p
        induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hdown
          by_cases hhd : p hd = true
          · rw [List.filter_cons_of_pos hhd, List.length_cons, List.take_succ_cons]
            congr 1
            exact ih (fun a b hb hab hpb => hdown (a + 1) (b + 1) (Nat.succ_lt_succ hb) (Nat.succ_le_succ hab) hpb)
          · rw [List.filter_cons_of_neg hhd]
            have hnil : tl.filter p = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx hpx
              rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
              exact hhd (hdown 0 (j + 1) (Nat.succ_lt_succ hj) (Nat.zero_le _) hpx)
            simp [hnil]
      exact hgen (R.nodes ω) (fun w => decide (w ∈ W_A)) (fun a b hb hab hpb =>
        decide_eq_true (hPrefix_WA ω a b hb hab (of_decide_eq_true hpb)))
    constructor
    · intro hmem
      have h1 : (R.nodes ω)[i.1] ∈ (R.nodes ω).take (prefLen ω) := by
        rw [← hfilt_eq]; exact List.mem_filter.mpr ⟨List.getElem_mem i.2, decide_eq_true hmem⟩
      rcases List.mem_iff_getElem.mp h1 with ⟨j, hj, heq⟩
      rw [List.getElem_take] at heq
      have hlen_le : ((R.nodes ω).take (prefLen ω)).length ≤ prefLen ω := List.length_take_le _ _
      have hj_lt : j < (R.nodes ω).length := lt_of_lt_of_le hj (List.length_take_le' _ _)
      have h1' := List.Nodup.idxOf_getElem (R.nodes_nodup ω) j hj_lt
      have h2' := List.Nodup.idxOf_getElem (R.nodes_nodup ω) i.1 i.2
      rw [heq] at h1'; omega
    · intro hlt
      have h1 : (R.nodes ω)[i.1] ∈ (R.nodes ω).take (prefLen ω) := by
        have htake_len : i.1 < ((R.nodes ω).take (prefLen ω)).length := by
          rw [List.length_take]; exact lt_min hlt i.2
        refine List.mem_iff_getElem.mpr ⟨i.1, htake_len, ?_⟩
        rw [List.getElem_take]
      rw [← hfilt_eq] at h1
      exact of_decide_eq_true (List.mem_filter.mp h1).2
  have hPref_full : ∀ ω : WireIdx G X₁ Y₁, wireDst ω ∈ A_lp → prefLen ω = (R.nodes ω).length := by
    intro ω hdst
    dsimp only [prefLen]
    rw [List.filter_eq_self.mpr (fun w hw => decide_eq_true (hNodes_in_WA ω hdst w hw))]
  -- Now reindex the sum over `AgreeOn (univ \ W_A) obs' obs` into `(roots, rel)` on `W_A`!
  let buildObs (roots : ∀ w : ↥W_A, RootSlot R M_lp.DomU w.1)
      (rel : ∀ w : ↥W_A, RelaySlot R Dom_lp M_lp.DomU w.1) : ObsAssign D := fun v =>
    if hv : v ∈ W_A then
      cast (by simp [D, liftedDom, hW_notX (hWA_sub hv)] :
        (RootSlot R M_lp.DomU v × RelaySlot R Dom_lp M_lp.DomU v) = D.Dom v)
        (roots ⟨v, hv⟩, rel ⟨v, hv⟩)
    else obs v
  have hbuild_agree : ∀ roots rel, AgreeOn (Finset.univ \ W_A) (buildObs roots rel) obs := by
    intro roots rel v hv; simp [buildObs, (Finset.mem_sdiff.mp hv).2]
  have hbuild_proj : ∀ roots rel, projObs (buildObs roots rel) = projObs obs := by
    intro roots rel; funext b
    have hb_not : b.1 ∉ W_A := fun h => hW_notX (hWA_sub h) b.2
    simp [projObs, buildObs, hb_not]
  have hbuild_obsW : ∀ roots rel (w : ↥W_A),
      obsW (buildObs roots rel) (hW_notX (hWA_sub w.2)) = (roots w, rel w) := by
    intro roots rel w
    simp [obsW, buildObs, w.2]
  let eObs : ((∀ w : ↥W_A, RootSlot R M_lp.DomU w.1) × (∀ w : ↥W_A, RelaySlot R Dom_lp M_lp.DomU w.1)) ≃
      { obs' : ObsAssign D // AgreeOn (Finset.univ \ W_A) obs' obs } :=
    { toFun := fun p => ⟨buildObs p.1 p.2, hbuild_agree p.1 p.2⟩
      invFun := fun o =>
        (fun w => (obsW o.1 (hW_notX (hWA_sub w.2))).1,
         fun w => (obsW o.1 (hW_notX (hWA_sub w.2))).2)
      left_inv := fun ⟨roots, rel⟩ => Prod.ext
        (funext fun w => by simp [hbuild_obsW])
        (funext fun w => by simp [hbuild_obsW])
      right_inv := fun ⟨o, ho⟩ => Subtype.ext (funext fun v => by
        dsimp only [buildObs]
        split_ifs with hv
        · simp [obsW]
        · exact (ho v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)).symm) }
  -- Reindex `rel : ∀ w : W_A, RelaySlot ...` into `∀ ω : WireIdx, Fin (prefLen ω) → wireVal ω`!
  let eRelay : (∀ w : ↥W_A, RelaySlot R Dom_lp M_lp.DomU w.1) ≃
      (∀ ω : WireIdx G X₁ Y₁, Fin (prefLen ω) → wireVal Dom_lp M_lp.DomU ω) :=
    { toFun := fun rel ω i =>
        have hi_lt : i.1 < (R.nodes ω).length := lt_of_lt_of_le i.2 (List.length_filter_le _ _)
        have hmem_l : (R.nodes ω)[i.1]'hi_lt ∈ R.nodes ω := List.getElem_mem hi_lt
        have hmem_W : (R.nodes ω)[i.1]'hi_lt ∈ W_A := (hPref_iff ω ⟨i.1, hi_lt⟩).mpr i.2
        rel ⟨(R.nodes ω)[i.1]'hi_lt, hmem_W⟩ ⟨ω, hmem_l⟩
      invFun := fun f w ω =>
        have hlt : (R.nodes ω.1).idxOf w.1 < (R.nodes ω.1).length := List.idxOf_lt_length_iff.mpr ω.2
        have hget : (R.nodes ω.1)[(R.nodes ω.1).idxOf w.1]'hlt = w.1 := List.getElem_idxOf hlt
        have hpl : (R.nodes ω.1).idxOf w.1 < prefLen ω.1 :=
          (hPref_iff ω.1 ⟨(R.nodes ω.1).idxOf w.1, hlt⟩).mp (hget.symm ▸ w.2)
        f ω.1 ⟨(R.nodes ω.1).idxOf w.1, hpl⟩
      left_inv := fun rel => funext fun w => funext fun ω => by
        dsimp only
        have hlt : (R.nodes ω.1).idxOf w.1 < (R.nodes ω.1).length := List.idxOf_lt_length_iff.mpr ω.2
        have hget : (R.nodes ω.1)[(R.nodes ω.1).idxOf w.1]'hlt = w.1 := List.getElem_idxOf hlt
        have hEq : (⟨(R.nodes ω.1)[(R.nodes ω.1).idxOf w.1]'hlt,
            (hPref_iff ω.1 ⟨(R.nodes ω.1).idxOf w.1, hlt⟩).mpr
              ((hPref_iff ω.1 ⟨(R.nodes ω.1).idxOf w.1, hlt⟩).mp (hget.symm ▸ w.2))⟩ : ↥W_A) = w :=
          Subtype.ext hget
        have hcong : ∀ (w₁ w₂ : ↥W_A) (h : w₁ = w₂)
            (ha : w₁.1 ∈ R.nodes ω.1) (hb : w₂.1 ∈ R.nodes ω.1),
            rel w₁ ⟨ω.1, ha⟩ = rel w₂ ⟨ω.1, hb⟩ := by rintro w₁ _ rfl _ _; rfl
        exact hcong _ w hEq _ ω.2
      right_inv := fun f => funext fun ω => funext fun i => by
        dsimp only
        have hi_lt : i.1 < (R.nodes ω).length := lt_of_lt_of_le i.2 (List.length_filter_le _ _)
        have hidx : (R.nodes ω).idxOf ((R.nodes ω)[i.1]'hi_lt) = i.1 :=
          List.Nodup.idxOf_getElem (R.nodes_nodup ω) i.1 hi_lt
        congr 1; exact Fin.ext hidx }
  -- Reindex `(lat, roots)` + unused fork roots outside `W_A` into `lat_lp : ∀ p : Ulp, M_lp.DomU p`!
  let OutFork := {p : Ulp G X₁ Y₁ // ∃ w₀, R.biRoot p = Sum.inl w₀ ∧ w₀ ∉ W_A}
  let eLatAux (x : (∀ u : U, M.DomU u) × (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1) ×
      (∀ p : OutFork, M_lp.DomU p.1)) (p : Ulp G X₁ Y₁) :
      ∀ s : V ⊕ U, R.biRoot p = s → M_lp.DomU p
    | Sum.inl w₀, h => if hw : w₀ ∈ W_A then x.2.1 ⟨w₀, hw⟩ ⟨p, h⟩ else x.2.2 ⟨p, w₀, h, hw⟩
    | Sum.inr u, h => x.1 u ⟨p, h⟩
  let eLatTo (x : (∀ u : U, M.DomU u) × (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1) ×
      (∀ p : OutFork, M_lp.DomU p.1)) (p : Ulp G X₁ Y₁) : M_lp.DomU p :=
    eLatAux x p (R.biRoot p) rfl
  have heLatAux_congr : ∀ x p s₁ s₂ (h₁ : R.biRoot p = s₁) (h₂ : R.biRoot p = s₂),
      eLatAux x p s₁ h₁ = eLatAux x p s₂ h₂ := by
    rintro x p s₁ _ h₁ h₂; cases h₁.symm.trans h₂; rfl
  have heLatTo_inl : ∀ x p w₀ (hp : R.biRoot p = Sum.inl w₀),
      eLatTo x p = if hw : w₀ ∈ W_A then x.2.1 ⟨w₀, hw⟩ ⟨p, hp⟩ else x.2.2 ⟨p, w₀, hp, hw⟩ := fun x p w₀ hp =>
    heLatAux_congr x p (R.biRoot p) (Sum.inl w₀) rfl hp
  have heLatTo_inr : ∀ x p u (hp : R.biRoot p = Sum.inr u),
      eLatTo x p = x.1 u ⟨p, hp⟩ := fun x p u hp =>
    heLatAux_congr x p (R.biRoot p) (Sum.inr u) rfl hp
  let eLat : ((∀ u : U, M.DomU u) × (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1) ×
      (∀ p : OutFork, M_lp.DomU p.1)) ≃ (∀ p : Ulp G X₁ Y₁, M_lp.DomU p) :=
    { toFun := eLatTo
      invFun := fun lat_lp =>
        (fun u p => lat_lp p.1,
         fun w p => lat_lp p.1,
         fun p => lat_lp p.1)
      left_inv := fun x => by
        rcases x with ⟨lat, roots, outF⟩
        refine Prod.ext (funext fun u => funext fun ⟨p, hp⟩ => ?_)
          (Prod.ext (funext fun w => funext fun ⟨p, hp⟩ => ?_)
                    (funext fun ⟨p, hp⟩ => ?_))
        · exact heLatTo_inr (lat, roots, outF) p u hp
        · dsimp only; rw [heLatTo_inl (lat, roots, outF) p w.1 hp, dite_eq_left w.2]
        · rcases hp with ⟨w₀, hrt, hnot⟩
          dsimp only; rw [heLatTo_inl (lat, roots, outF) p w₀ hrt, dite_eq_right hnot]
      right_inv := fun lat_lp => funext fun p => by
        cases h : R.biRoot p with
        | inl w₀ =>
          rw [heLatTo_inl _ p w₀ h]
          by_cases hw : w₀ ∈ W_A <;> simp [hw]
        | inr u => exact heLatTo_inr _ p u h }
  -- Helper: `srcVal` evaluated on `buildObs roots rel` and `lat` for any wire `ω`!
  -- Crucial: if `wireDst ω ∈ A_lp`, `srcVal` uses ONLY `(lat, roots)` (never `outF`)!
  -- Even if `wireDst ω ∉ A_lp`, `srcVal ω` does NOT depend on `rel`!
  let srcValFixed (lat : ∀ u : U, M.DomU u) (roots : ∀ w : ↥W_A, RootSlot R M_lp.DomU w.1)
      (ω : WireIdx G X₁ Y₁) : wireVal Dom_lp M_lp.DomU ω :=
    match ω with
    | Sum.inl e => projObs obs e.1.1
    | Sum.inr (p, _) =>
      match h : R.biRoot p with
      | Sum.inl w₀ =>
        if hw : w₀ ∈ W_A then roots ⟨w₀, hw⟩ ⟨p, h⟩
        else (obsW obs (hW_notX (R.biRoot_fork_mem p w₀ h))).1 ⟨p, h⟩
      | Sum.inr u => lat u ⟨p, h⟩
  have hsrc_eq : ∀ lat roots rel ω,
      srcVal ω (buildObs roots rel) lat = srcValFixed lat roots ω := by
    intro lat roots rel ω
    cases ω with
    | inl e => simp only [srcVal, srcValFixed, hbuild_proj]
    | inr ps =>
      rcases ps with ⟨p, side⟩
      dsimp only [srcVal, srcValFixed]
      split
      · next w₀ h =>
        by_cases hw : w₀ ∈ W_A
        · rw [dite_eq_left hw]; exact congr_fun (congr_arg Prod.fst (hbuild_obsW roots rel ⟨w₀, hw⟩)) _
        · rw [dite_eq_right hw]
          have heq : buildObs roots rel w₀ = obs w₀ := by simp [buildObs, hw]
          rw [obsW_eq_of_eq _ heq]
      · next u h => rfl
  have hsrc_inA : ∀ lat roots outF (ω : WireIdx G X₁ Y₁), wireDst ω ∈ A_lp →
      srcValFixed lat roots ω =
      match ω with
      | Sum.inl e => projObs obs e.1.1
      | Sum.inr (p, _) => eLat (lat, roots, outF) p := by
    intro lat roots outF ω hdst
    cases ω with
    | inl e => rfl
    | inr ps =>
      rcases ps with ⟨p, side⟩
      dsimp only [srcValFixed]
      split
      · next w₀ h =>
        have hw : w₀ ∈ W_A := hFork_in_WA p w₀ h (by cases side <;> simp [wireDst] at hdst <;> tauto)
        change (if hw' : w₀ ∈ W_A then roots ⟨w₀, hw'⟩ ⟨p, h⟩ else _) = eLatTo (lat, roots, outF) p
        rw [dite_eq_left hw, heLatTo_inl _ p w₀ h, dite_eq_left hw]
      · next u h =>
        change lat u ⟨p, h⟩ = eLatTo (lat, roots, outF) p
        rw [heLatTo_inr _ p u h]
  -- Now evaluate `sumOverSet W_A (M.Q P_A) obs` by swapping sum over `rel` inside `(lat, roots)`!
  unfold sumOverSet
  rw [show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ W_A) o' obs),
        M.Q P_A o') =
      ∑ o' : { o' : ObsAssign D // AgreeOn (Finset.univ \ W_A) o' obs }, M.Q P_A o'.1 from
    Finset.sum_subtype _ (fun _ => by simp) (fun o' => M.Q P_A o')]
  rw [← Fintype.sum_equiv eObs (fun p => M.Q P_A (buildObs p.1 p.2)) (fun o' => M.Q P_A o'.1) (fun _ => rfl),
      Fintype.sum_prod_type]
  -- Unfold `M.Q P_A` and swap `∑ lat` outside `∑ rel`!
  simp_rw [CausalModel.Q]
  have hswap_sum : (∑ roots : (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1),
      ∑ rel : (∀ w : ↥W_A, RelaySlot R Dom_lp M_lp.DomU w.1),
        ∑ lat : (∀ u : U, M.DomU u),
          (∏ v ∈ P_A, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u))) =
      ∑ lat : (∀ u : U, M.DomU u), ∑ roots : (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1),
        ∑ rel : (∀ w : ↥W_A, RelaySlot R Dom_lp M_lp.DomU w.1),
          (∏ v ∈ P_A, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u)) := by
    calc (∑ roots, ∑ rel, ∑ lat, (∏ v ∈ P_A, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u)))
        = ∑ roots, ∑ lat, ∑ rel, (∏ v ∈ P_A, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u)) := by
            apply Finset.sum_congr rfl; intro _ _; exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap_sum]
  -- Evaluate the inner sum over `rel` at fixed `(lat, roots)`!
  have hinner_rel : ∀ (lat : ∀ u : U, M.DomU u) (roots : ∀ w : ↥W_A, RootSlot R M_lp.DomU w.1),
      (∑ rel : (∀ w : ↥W_A, RelaySlot R Dom_lp M_lp.DomU w.1),
        (∏ v ∈ P_A, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u))) =
      (∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
      (∏ u : U, M.pU u (lat u)) *
      (∏ b ∈ A_lp, M_lp.pV b (projObs obs) (eLat (lat, roots, fun _ => Classical.arbitrary _))) := by
    intro lat roots
    let lat_lp := eLat (lat, roots, fun _ => Classical.arbitrary _)
    -- Reindex `rel` via `eRelay` into `f : ∀ ω, Fin (prefLen ω) → wireVal ω`!
    rw [← Fintype.sum_equiv eRelay.symm
      (fun f => (∏ v ∈ P_A, M.pV v (buildObs roots (eRelay.symm f)) lat) * (∏ u : U, M.pU u (lat u)))
      (fun rel => (∏ v ∈ P_A, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u)))
      (fun _ => rfl)]
    have hterm_f : ∀ f : (∀ ω : WireIdx G X₁ Y₁, Fin (prefLen ω) → wireVal Dom_lp M_lp.DomU ω),
        (∏ v ∈ P_A, M.pV v (buildObs roots (eRelay.symm f)) lat) * (∏ u : U, M.pU u (lat u)) =
        ((∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
         (∏ u : U, M.pU u (lat u))) *
        ((∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else f ω.1 ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     omega⟩)) *
         (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (prefLen ω),
            depolK (wireVal Dom_lp M_lp.DomU ω) ε (f ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω else f ω ⟨i.1 - 1, by omega⟩))) := by
      intro f
      set rel := eRelay.symm f
      rw [hPA_split, Finset.prod_union hAW_disj]
      have hA_prod : (∏ v ∈ A, M.pV v (buildObs roots rel) lat) =
          ∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else f ω.1 ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     omega⟩) := by
        symm
        refine Finset.prod_bij (fun b _ => b.1.1) (fun b _ => Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
          (fun v hv => by rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩; exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩)
          (fun b _ => by
            dsimp only [M]; rw [dite_eq_left b.1.2]
            apply Finset.sum_congr rfl; intro vals _
            rw [hbuild_proj]; congr 1
            apply Finset.prod_congr rfl; intro ω _
            congr 1; dsimp only [recvVal]
            split_ifs with h0
            · exact (hsrc_eq lat roots rel ω.1).symm
            · have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
              have hlast_mem : (R.nodes ω.1)[(R.nodes ω.1).length - 1]'(by omega) ∈ W_A :=
                hNodes_in_WA ω.1 (ω.2.symm ▸ b.2) _ (List.getElem_mem (by omega))
              have hob := congr_fun (congr_arg Prod.snd (hbuild_obsW roots rel
                ⟨(R.nodes ω.1)[(R.nodes ω.1).length - 1]'(by omega), hlast_mem⟩)) ⟨ω.1, List.getElem_mem (by omega)⟩
              rw [hob]
              dsimp only [rel, eRelay]
              have hidx : (R.nodes ω.1).idxOf ((R.nodes ω.1)[(R.nodes ω.1).length - 1]'(by omega)) =
                  (R.nodes ω.1).length - 1 :=
                List.Nodup.idxOf_getElem (R.nodes_nodup ω.1) _ (by omega)
              congr 1; exact Fin.ext hidx.symm)
      have hW_prod : (∏ v ∈ W_A, M.pV v (buildObs roots rel) lat) =
          (∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
          (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (prefLen ω),
            depolK (wireVal Dom_lp M_lp.DomU ω) ε (f ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω else f ω ⟨i.1 - 1, by omega⟩)) := by
        rw [← Finset.prod_coe_sort W_A]
        have hstep_w : ∀ w : ↥W_A, M.pV w.1 (buildObs roots rel) lat =
            (∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
            (∏ ω : {ω : WireIdx G X₁ Y₁ // w.1 ∈ R.nodes ω},
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rel w ω)
                (relayPred ω.1 ⟨(R.nodes ω.1).idxOf w.1, List.idxOf_lt_length_iff.mpr ω.2⟩
                  (buildObs roots rel) lat)) := fun w => by
          dsimp only [M]; rw [dite_eq_right (hW_notX (hWA_sub w.2)), hbuild_obsW roots rel w]
        simp_rw [hstep_w, Finset.prod_mul_distrib]
        congr 1
        rw [← Fintype.prod_sigma (fun x : (Σ w : ↥W_A, {ω : WireIdx G X₁ Y₁ // w.1 ∈ R.nodes ω}) =>
              depolK (wireVal Dom_lp M_lp.DomU x.2.1) ε (rel x.1 x.2)
                (relayPred x.2.1 ⟨(R.nodes x.2.1).idxOf x.1.1, List.idxOf_lt_length_iff.mpr x.2.2⟩
                  (buildObs roots rel) lat)),
            ← Fintype.prod_sigma (fun y : (Σ ω : WireIdx G X₁ Y₁, Fin (prefLen ω)) =>
              depolK (wireVal Dom_lp M_lp.DomU y.1) ε (f y.1 y.2)
                (if hi : y.2.1 = 0 then srcValFixed lat roots y.1 else f y.1 ⟨y.2.1 - 1, by omega⟩))]
        refine Finset.prod_bij
          (fun x _ => ⟨x.2.1, ⟨(R.nodes x.2.1).idxOf x.1.1,
            (hPref_iff x.2.1 ⟨(R.nodes x.2.1).idxOf x.1.1, List.idxOf_lt_length_iff.mpr x.2.2⟩).mp
              (by rw [List.getElem_idxOf]; exact x.1.2)⟩⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ⟨w₁, ⟨ω₁, hw₁⟩⟩ _ ⟨w₂, ⟨ω₂, hw₂⟩⟩ _ heq
          have hω : ω₁ = ω₂ := congr_arg Sigma.fst heq; subst hω
          have hi : (R.nodes ω₁).idxOf w₁.1 = (R.nodes ω₁).idxOf w₂.1 :=
            congr_arg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
          have hw12 : w₁ = w₂ := Subtype.ext (by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw₁)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw₂)
            have hget : (R.nodes ω₁)[(R.nodes ω₁).idxOf w₁.1]'(List.idxOf_lt_length_iff.mpr hw₁) =
                (R.nodes ω₁)[(R.nodes ω₁).idxOf w₂.1]'(List.idxOf_lt_length_iff.mpr hw₂) := by congr 1
            rw [← h1, ← h2]; exact hget)
          subst hw12; rfl
        · intro ⟨ω, i⟩ _
          have hi_lt : i.1 < (R.nodes ω).length := lt_of_lt_of_le i.2 (List.length_filter_le _ _)
          let w : ↥W_A := ⟨(R.nodes ω)[i.1]'hi_lt, (hPref_iff ω ⟨i.1, hi_lt⟩).mpr i.2⟩
          refine ⟨⟨w, ⟨ω, List.getElem_mem hi_lt⟩⟩, Finset.mem_univ _, ?_⟩
          have hidx : (R.nodes ω).idxOf w.1 = i.1 := List.Nodup.idxOf_getElem (R.nodes_nodup ω) i.1 hi_lt
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hidx))
        · intro ⟨w, ⟨ω, hw⟩⟩ _
          dsimp only [rel, eRelay, relayPred]
          congr 1
          split_ifs with hi0
          · exact hsrc_eq lat roots (eRelay.symm f) ω
          · have hlt : (R.nodes ω).idxOf w.1 < (R.nodes ω).length := List.idxOf_lt_length_iff.mpr hw
            have hprev_lt : (R.nodes ω).idxOf w.1 - 1 < (R.nodes ω).length := by omega
            have hprev_WA : (R.nodes ω)[(R.nodes ω).idxOf w.1 - 1]'hprev_lt ∈ W_A :=
              hPrefix_WA ω _ ((R.nodes ω).idxOf w.1) hlt (by omega)
                (by rw [List.getElem_idxOf]; exact w.2)
            have hob := congr_fun (congr_arg Prod.snd (hbuild_obsW roots (eRelay.symm f)
              ⟨(R.nodes ω)[(R.nodes ω).idxOf w.1 - 1]'hprev_lt, hprev_WA⟩)) ⟨ω, List.getElem_mem hprev_lt⟩
            rw [hob]
            dsimp only [eRelay]
            have hidx_p : (R.nodes ω).idxOf ((R.nodes ω)[(R.nodes ω).idxOf w.1 - 1]'hprev_lt) =
                (R.nodes ω).idxOf w.1 - 1 :=
              List.Nodup.idxOf_getElem (R.nodes_nodup ω) _ hprev_lt
            apply congrArg (f ω); exact Fin.ext hidx_p
      rw [hA_prod, hW_prod]; ring
    simp_rw [hterm_f, ← Finset.mul_sum]
    congr 1
    -- Split `WireIdx` into `{ω | wireDst ω ∈ A_lp}` (which cancel `depolKinv`) and
    -- `{ω | wireDst ω ∉ A_lp}` (which sum to `1` via `depolK_chain_sum_one`)!
    let eWire : ((∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp},
        Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1) ×
      (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp},
        Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1)) ≃
      (∀ ω : WireIdx G X₁ Y₁, Fin (prefLen ω) → wireVal Dom_lp M_lp.DomU ω) :=
      { toFun := fun p ω i => if h : wireDst ω ∈ A_lp then p.1 ⟨ω, h⟩ i else p.2 ⟨ω, h⟩ i
        invFun := fun f => (fun ω => f ω.1, fun ω => f ω.1)
        left_inv := fun ⟨f1, f2⟩ => Prod.ext (funext fun ω => by simp [ω.2]) (funext fun ω => by simp [ω.2])
        right_inv := fun f => funext fun ω => funext fun i => by by_cases h : wireDst ω ∈ A_lp <;> simp [h] }
    rw [← Fintype.sum_equiv eWire _ _ (fun _ => rfl), Fintype.sum_prod_type]
    -- Inner sum over `f_out` (wires with `wireDst ω ∉ A_lp`) gives `1`!
    have hOut_one : ∀ f_in : (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp},
        Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1),
        (∑ f_out : (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp},
            Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1),
          ∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp}, ∏ i : Fin (prefLen ω.1),
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (f_out ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else f_out ω ⟨i.1 - 1, by omega⟩)) = 1 := by
      intro _
      rw [← Fintype.prod_sum (fun (ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp})
        (g : Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1) =>
        ∏ i : Fin (prefLen ω.1),
          depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (g i)
            (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else g ⟨i.1 - 1, by omega⟩))]
      exact Finset.prod_eq_one (fun ω _ => depolK_chain_sum_one ε (prefLen ω.1) (srcValFixed lat roots ω.1))
    -- Factor out `f_in` and sum `f_out`!
    have hSplit_w : ∀ f_in f_out,
        (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (prefLen ω),
          depolK (wireVal Dom_lp M_lp.DomU ω) ε (eWire (f_in, f_out) ω i)
            (if hi : i.1 = 0 then srcValFixed lat roots ω else eWire (f_in, f_out) ω ⟨i.1 - 1, by omega⟩)) =
        (∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp}, ∏ i : Fin (prefLen ω.1),
          depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (f_in ω i)
            (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else f_in ω ⟨i.1 - 1, by omega⟩)) *
        (∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp}, ∏ i : Fin (prefLen ω.1),
          depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (f_out ω i)
            (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else f_out ω ⟨i.1 - 1, by omega⟩)) := by
      intro f_in f_out
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ω : WireIdx G X₁ Y₁ => wireDst ω ∈ A_lp)]
      congr 1
      · symm
        refine Finset.prod_bij (fun ω _ => ω.1) (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun ω hω => ⟨⟨ω, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _, rfl⟩)
          (fun ω _ => by apply Finset.prod_congr rfl; intro i _; simp [eWire, ω.2])
      · symm
        refine Finset.prod_bij (fun ω _ => ω.1) (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun ω hω => ⟨⟨ω, (Finset.mem_filter.mp hω).2⟩, Finset.mem_univ _, rfl⟩)
          (fun ω _ => by apply Finset.prod_congr rfl; intro i _; simp [eWire, ω.2])
    have hAfter_out :
        (∑ f_in : (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp},
            Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1),
          ∑ f_out : (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp},
            Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1),
          (∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else eWire (f_in, f_out) ω.1 ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     omega⟩)) *
          (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (prefLen ω),
            depolK (wireVal Dom_lp M_lp.DomU ω) ε (eWire (f_in, f_out) ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω else eWire (f_in, f_out) ω ⟨i.1 - 1, by omega⟩))) =
        ∑ f_in : (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp},
            Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1),
          (∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else f_in ⟨ω.1, ω.2.symm ▸ b.2⟩ ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     dsimp only; omega⟩)) *
          (∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp}, ∏ i : Fin (prefLen ω.1),
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (f_in ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else f_in ω ⟨i.1 - 1, by omega⟩)) := by
      apply Finset.sum_congr rfl; intro f_in _
      have hconst_out : ∀ f_out,
          (∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else eWire (f_in, f_out) ω.1 ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     omega⟩)) *
          (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (prefLen ω),
            depolK (wireVal Dom_lp M_lp.DomU ω) ε (eWire (f_in, f_out) ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω else eWire (f_in, f_out) ω ⟨i.1 - 1, by omega⟩)) =
          ((∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else f_in ⟨ω.1, ω.2.symm ▸ b.2⟩ ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     dsimp only; omega⟩)) *
           (∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp}, ∏ i : Fin (prefLen ω.1),
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (f_in ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else f_in ω ⟨i.1 - 1, by omega⟩))) *
          (∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∉ A_lp}, ∏ i : Fin (prefLen ω.1),
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (f_out ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else f_out ω ⟨i.1 - 1, by omega⟩)) := by
        intro f_out
        rw [hSplit_w f_in f_out]
        have hA_eq_in : (∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else eWire (f_in, f_out) ω.1 ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     omega⟩)) =
            ∏ b : ↥A_lp,
            ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
              ∏ ω : InWires b.1,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                   else f_in ⟨ω.1, ω.2.symm ▸ b.2⟩ ⟨(R.nodes ω.1).length - 1, by
                     have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                     dsimp only; omega⟩) := by
          apply Finset.prod_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro vals _
          congr 1; apply Finset.prod_congr rfl; intro ω _
          congr 1; split_ifs with h0
          · rfl
          · simp [eWire, ω.2.symm ▸ b.2]
        rw [hA_eq_in]; ring
      simp_rw [hconst_out, ← Finset.mul_sum, hOut_one f_in, mul_one]
    rw [hAfter_out]
    -- Partition `{ω | wireDst ω ∈ A_lp}` by `b ∈ A_lp` and cancel `depolK` against `depolKinv`!
    let eByB : (∀ b : ↥A_lp, ∀ ω : InWires b.1, Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1) ≃
        (∀ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp}, Fin (prefLen ω.1) → wireVal Dom_lp M_lp.DomU ω.1) :=
      { toFun := fun g ω i =>
          g ⟨wireDst ω.1, ω.2⟩ ⟨ω.1, rfl⟩ ⟨i.1, (hPref_full ω.1 ω.2) ▸ i.2⟩
        invFun := fun f b ω i =>
          f ⟨ω.1, ω.2.symm ▸ b.2⟩ ⟨i.1, (hPref_full ω.1 (ω.2.symm ▸ b.2)).symm ▸ i.2⟩
        left_inv := fun g => funext fun b => funext fun ⟨ω, hdst⟩ => funext fun i => by
          have hcong : ∀ (b₁ b₂ : ↥A_lp) (hb : b₁ = b₂) (h1 : wireDst ω = b₁.1) (h2 : wireDst ω = b₂.1)
              (j₁ j₂ : Fin (R.nodes ω).length), j₁ = j₂ → g b₁ ⟨ω, h1⟩ j₁ = g b₂ ⟨ω, h2⟩ j₂ := by
            rintro b₁ _ rfl _ _ j₁ _ rfl; rfl
          exact hcong _ b (Subtype.ext hdst) rfl hdst _ i (Fin.ext rfl)
        right_inv := fun f => funext fun ⟨ω, hdst⟩ => funext fun i => rfl }
    rw [← Fintype.sum_equiv eByB _ _ (fun _ => rfl)]
    have hFactB : ∀ g : (∀ b : ↥A_lp, ∀ ω : InWires b.1, Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1),
        (∏ b : ↥A_lp,
          ∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
            ∏ ω : InWires b.1,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else eByB g ⟨ω.1, ω.2.symm ▸ b.2⟩ ⟨(R.nodes ω.1).length - 1, by
                   have hpf := hPref_full ω.1 (ω.2.symm ▸ b.2)
                   dsimp only; omega⟩)) *
        (∏ ω : {ω : WireIdx G X₁ Y₁ // wireDst ω ∈ A_lp}, ∏ i : Fin (prefLen ω.1),
          depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (eByB g ω i)
            (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else eByB g ω ⟨i.1 - 1, by omega⟩)) =
        ∏ b : ↥A_lp,
          (∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
            ∏ ω : InWires b.1,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else g b ω ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
          (∏ ω : InWires b.1, ∏ i : Fin (R.nodes ω.1).length,
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (g b ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else g b ω ⟨i.1 - 1, by omega⟩)) := by
      intro g
      rw [Finset.prod_mul_distrib]
      refine congrArg₂ (· * ·) ?_ ?_
      · apply Finset.prod_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro vals _
        congr 1; apply Finset.prod_congr rfl; intro ⟨ω, hdst⟩ _
        congr 1; split_ifs with h0
        · rfl
        · have hcong : ∀ (b₁ b₂ : ↥A_lp) (hb : b₁ = b₂) (h1 : wireDst ω = b₁.1) (h2 : wireDst ω = b₂.1)
              (j₁ j₂ : Fin (R.nodes ω).length), j₁ = j₂ → g b₁ ⟨ω, h1⟩ j₁ = g b₂ ⟨ω, h2⟩ j₂ := by
            rintro b₁ _ rfl _ _ j₁ _ rfl; rfl
          exact hcong _ b (Subtype.ext hdst) rfl hdst _ _ (Fin.ext rfl)
      · rw [← Fintype.prod_sigma (fun x : (Σ b : ↥A_lp, InWires b.1) =>
          ∏ i : Fin (R.nodes x.2.1).length,
            depolK (wireVal Dom_lp M_lp.DomU x.2.1) ε (g x.1 x.2 i)
              (if hi : i.1 = 0 then srcValFixed lat roots x.2.1 else g x.1 x.2 ⟨i.1 - 1, by omega⟩))]
        refine Finset.prod_bij (fun ω _ => ⟨⟨wireDst ω.1, ω.2⟩, ⟨ω.1, rfl⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun ⟨ω₁, _⟩ _ ⟨ω₂, _⟩ _ h => by
            have hfst : wireDst ω₁ = wireDst ω₂ := congr_arg (fun x => x.1.1) h
            have hsnd := (Sigma.mk.inj_iff.mp h).2
            have h3 : ∀ (b₁ b₂ : Vlp X₁) (hb : b₁ = b₂) (a₁ : InWires b₁) (a₂ : InWires b₂),
                a₁ ≍ a₂ → a₁.1 = a₂.1 := by rintro b₁ _ rfl a₁ a₂ heq; cases eq_of_heq heq; rfl
            exact Subtype.ext (h3 _ _ hfst _ _ hsnd))
          (fun ⟨b, ⟨ω, hdst⟩⟩ _ => ⟨⟨ω, hdst.symm ▸ b.2⟩, Finset.mem_univ _, by
            have hb_eq : (⟨wireDst ω, hdst.symm ▸ b.2⟩ : ↥A_lp) = b := Subtype.ext hdst
            have hcong : ∀ (b₁ b₂ : ↥A_lp) (hb : b₁ = b₂) (h1 : wireDst ω = b₁.1) (h2 : wireDst ω = b₂.1),
                (⟨b₁, ⟨ω, h1⟩⟩ : Σ b : ↥A_lp, InWires b.1) = ⟨b₂, ⟨ω, h2⟩⟩ := by
              rintro b₁ _ rfl _ _; rfl
            exact hcong _ b hb_eq rfl hdst⟩)
          (fun ⟨ω, hdst⟩ _ => by
            have hpf := hPref_full ω hdst
            refine Fintype.prod_equiv (finCongr hpf) _ _ (fun i => ?_)
            change depolK (wireVal Dom_lp M_lp.DomU ω) ε
                (g ⟨wireDst ω, hdst⟩ ⟨ω, rfl⟩ ⟨i.1, hpf ▸ i.2⟩)
                (if hi : i.1 = 0 then srcValFixed lat roots ω
                 else g ⟨wireDst ω, hdst⟩ ⟨ω, rfl⟩ ⟨i.1 - 1, hpf ▸ Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩) =
              depolK (wireVal Dom_lp M_lp.DomU ω) ε
                (g ⟨wireDst ω, hdst⟩ ⟨ω, rfl⟩ ⟨i.1, hpf ▸ i.2⟩)
                (if hi : i.1 = 0 then srcValFixed lat roots ω
                 else g ⟨wireDst ω, hdst⟩ ⟨ω, rfl⟩ ⟨i.1 - 1, hpf ▸ Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩)
            split_ifs <;> rfl)
    simp_rw [hFactB]
    rw [← Fintype.prod_sum (fun (b : ↥A_lp)
      (gb : ∀ ω : InWires b.1, Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1) =>
      (∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
        M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
        ∏ ω : InWires b.1,
          depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
            (vals ω)
            (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
             else gb ω ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
      (∏ ω : InWires b.1, ∏ i : Fin (R.nodes ω.1).length,
        depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (gb ω i)
          (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else gb ω ⟨i.1 - 1, by omega⟩))),
      ← Finset.prod_coe_sort A_lp]
    apply Finset.prod_congr rfl; intro b _
    -- Cancel `depolK` chain against `depolKinv` at `b`!
    have hCancel_b :
        (∑ gb : (∀ ω : InWires b.1, Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1),
          (∑ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
            ∏ ω : InWires b.1,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else gb ω ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
          (∏ ω : InWires b.1, ∏ i : Fin (R.nodes ω.1).length,
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (gb ω i)
              (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else gb ω ⟨i.1 - 1, by omega⟩))) =
        M_lp.pV b.1 (projObs obs) lat_lp := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner_vals : ∀ vals : (∀ ω : InWires b.1, wireVal Dom_lp M_lp.DomU ω.1),
          (∑ gb : (∀ ω : InWires b.1, Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
            (∏ ω : InWires b.1,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else gb ω ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
            (∏ ω : InWires b.1, ∏ i : Fin (R.nodes ω.1).length,
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (gb ω i)
                (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else gb ω ⟨i.1 - 1, by omega⟩))) =
          M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
          if vals = (fun ω : InWires b.1 => srcValFixed lat roots ω.1) then 1 else 0 := by
        intro vals
        have hrw : ∀ gb : (∀ ω : InWires b.1, Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
            (∏ ω : InWires b.1,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else gb ω ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
            (∏ ω : InWires b.1, ∏ i : Fin (R.nodes ω.1).length,
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (gb ω i)
                (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else gb ω ⟨i.1 - 1, by omega⟩)) =
            M_lp.pV b.1 (recObs b.1 (projObs obs b.1) vals) (recLat b.1 vals) *
            ∏ ω : InWires b.1,
              (depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else gb ω ⟨(R.nodes ω.1).length - 1, by omega⟩) *
               ∏ i : Fin (R.nodes ω.1).length,
                depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (gb ω i)
                  (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else gb ω ⟨i.1 - 1, by omega⟩)) := by
          intro gb; rw [mul_assoc, Finset.prod_mul_distrib]
        rw [Finset.sum_congr rfl (fun gb _ => hrw gb), ← Finset.mul_sum,
          ← Fintype.prod_sum (fun (ω : InWires b.1) (y : Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1) =>
            depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
              (vals ω)
              (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
               else y ⟨(R.nodes ω.1).length - 1, by omega⟩) *
            ∏ i : Fin (R.nodes ω.1).length,
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (y i)
                (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else y ⟨i.1 - 1, by omega⟩))]
        congr 1
        have hcancel_each : ∀ ω : InWires b.1,
            (∑ y : Fin (R.nodes ω.1).length → wireVal Dom_lp M_lp.DomU ω.1,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcValFixed lat roots ω.1
                 else y ⟨(R.nodes ω.1).length - 1, by omega⟩) *
              ∏ i : Fin (R.nodes ω.1).length,
                depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (y i)
                  (if hi : i.1 = 0 then srcValFixed lat roots ω.1 else y ⟨i.1 - 1, by omega⟩)) =
            if vals ω = srcValFixed lat roots ω.1 then 1 else 0 := fun ω => by
          simp_rw [mul_comm (depolKinv (wireVal Dom_lp M_lp.DomU ω.1) _ _ _)]
          exact depolK_chain_Kinv_cancel (ne_of_lt hε1)
            (R.nodes ω.1).length (srcValFixed lat roots ω.1) (vals ω)
        simp_rw [hcancel_each]
        by_cases heq : vals = (fun ω : InWires b.1 => srcValFixed lat roots ω.1)
        · rw [ite_eq_left heq]; exact Finset.prod_eq_one (fun ω _ => by rw [heq]; simp)
        · rw [ite_eq_right heq]
          have hex : ∃ ω : InWires b.1, vals ω ≠ srcValFixed lat roots ω.1 := by
            by_contra hall; push Not at hall; exact heq (funext hall)
          rcases hex with ⟨ω₀, hω₀⟩
          exact Finset.prod_eq_zero (Finset.mem_univ ω₀) (ite_eq_right hω₀)
      simp_rw [hinner_vals]
      rw [Finset.sum_eq_single (fun ω : InWires b.1 => srcValFixed lat roots ω.1)]
      · rw [ite_eq_left rfl, mul_one]
        apply M_lp.pV_local b.1 _ _ _ _ (by simp [recObs])
        · intro a hdir
          have hne : a ≠ b.1 := fun h => G_lp.acyclic b.1 (Relation.TransGen.single (h ▸ hdir))
          dsimp only [recObs]; rw [dite_eq_right hne, dite_eq_left hdir]
        · intro p hp
          dsimp only [G_lp, latProjGraph, SemiMarkovianGraph.uHasChild] at hp
          rcases hp with h1 | h2
          · dsimp only [recLat]; rw [dite_eq_left h1]
            exact hsrc_inA lat roots _ (Sum.inr (p, false)) (show p.1.1 ∈ A_lp from h1.symm ▸ b.2)
          · have hne : p.1.1 ≠ b.1 := fun h => G_lp.uChild_ne p (h.trans h2.symm)
            dsimp only [recLat]; rw [dite_eq_right hne, dite_eq_left h2]
            exact hsrc_inA lat roots _ (Sum.inr (p, true)) (show p.1.2 ∈ A_lp from h2.symm ▸ b.2)
      · intro vals _ hne; rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hCancel_b
  simp_rw [hinner_rel]
  -- Multiply by `1 = ∑ outF, ∏ p : OutFork, M_lp.pU p.1 (outF p)` and reindex via `eLat`!
  have hout_one : (∑ outF : (∀ p : OutFork, M_lp.DomU p.1),
      ∏ p : OutFork, M_lp.pU p.1 (outF p)) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun p _ => by convert M_lp.pU_sum_one p.1)
  have hMlp_indep_out : ∀ lat roots (outF : ∀ p : OutFork, M_lp.DomU p.1),
      (∏ b ∈ A_lp, M_lp.pV b (projObs obs) (eLat (lat, roots, fun _ => Classical.arbitrary _))) =
      ∏ b ∈ A_lp, M_lp.pV b (projObs obs) (eLat (lat, roots, outF)) := by
    intro lat roots outF
    apply Finset.prod_congr rfl; intro b hb
    apply M_lp.pV_local b _ _ _ _ rfl (fun _ _ => rfl)
    intro p hp
    dsimp only [latProjGraph, SemiMarkovianGraph.uHasChild] at hp
    change eLatTo (lat, roots, fun _ => Classical.arbitrary _) p = eLatTo (lat, roots, outF) p
    cases hrt : R.biRoot p with
    | inl w₀ =>
      have hw : w₀ ∈ W_A := hFork_in_WA p w₀ hrt (by rcases hp with h1 | h2 <;> [exact Or.inl (h1 ▸ hb); exact Or.inr (h2 ▸ hb)])
      rw [heLatTo_inl _ p w₀ hrt, heLatTo_inl _ p w₀ hrt, dite_eq_left hw, dite_eq_left hw]
    | inr u =>
      rw [heLatTo_inr _ p u hrt, heLatTo_inr _ p u hrt]
  have hpU_eLat : ∀ lat roots outF,
      (∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
      (∏ u : U, M.pU u (lat u)) *
      (∏ p : OutFork, M_lp.pU p.1 (outF p)) =
      ∏ p : Ulp G X₁ Y₁, M_lp.pU p (eLat (lat, roots, outF) p) := by
    intro lat roots outF
    -- Partition `Ulp G X₁ Y₁` into 3 disjoint classes: fork in `W_A`, confounder `u`, fork outside `W_A`!
    let S1 := Finset.univ.filter (fun p : Ulp G X₁ Y₁ => ∃ w₀ ∈ W_A, R.biRoot p = Sum.inl w₀)
    let S2 := Finset.univ.filter (fun p : Ulp G X₁ Y₁ => ∃ u : U, R.biRoot p = Sum.inr u)
    let S3 := Finset.univ.filter (fun p : Ulp G X₁ Y₁ => ∃ w₀, R.biRoot p = Sum.inl w₀ ∧ w₀ ∉ W_A)
    have hU : (Finset.univ : Finset (Ulp G X₁ Y₁)) = S1 ∪ (S2 ∪ S3) := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, S1, S2, S3, Finset.mem_filter, true_and, true_iff]
      cases h : R.biRoot p with
      | inl w₀ => by_cases hw : w₀ ∈ W_A
                  · exact Or.inl ⟨w₀, hw, rfl⟩
                  · exact Or.inr (Or.inr ⟨w₀, rfl, hw⟩)
      | inr u => exact Or.inr (Or.inl ⟨u, rfl⟩)
    have hD1 : Disjoint S1 (S2 ∪ S3) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨w₀, hw₀, hrt⟩
      rcases Finset.mem_union.mp h2 with h2a | h2b
      · rcases (Finset.mem_filter.mp h2a).2 with ⟨u, hu⟩; rw [hrt] at hu; cases hu
      · rcases (Finset.mem_filter.mp h2b).2 with ⟨w₁, hw₁, hnot⟩; rw [hrt] at hw₁; cases hw₁; exact hnot hw₀
    have hD2 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨u, hu⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨w₀, hw₀, _⟩
      rw [hu] at hw₀; cases hw₀
    rw [hU, Finset.prod_union hD1, Finset.prod_union hD2, ← mul_assoc]
    have hP1 : (∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) =
        ∏ p ∈ S1, M_lp.pU p (eLat (lat, roots, outF) p) := by
      rw [← Fintype.prod_sigma (fun x : (Σ w : ↥W_A, {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}) =>
        M_lp.pU x.2.1 (roots x.1 x.2))]
      refine Finset.prod_bij (fun x _ => x.2.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.1, x.1.2, x.2.2⟩)
        (fun ⟨w₁, ⟨p₁, hp₁⟩⟩ _ ⟨w₂, ⟨p₂, hp₂⟩⟩ _ h => by
          dsimp only at h; subst h
          have hw : w₁ = w₂ := Subtype.ext (Sum.inl.inj (hp₁.symm.trans hp₂))
          subst hw; rfl)
        (fun p hp => by
          rcases (Finset.mem_filter.mp hp).2 with ⟨w₀, hw₀, hrt⟩
          exact ⟨⟨⟨w₀, hw₀⟩, ⟨p, hrt⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨w, ⟨p, hp⟩⟩ _ => by
          congr 1; change roots w ⟨p, hp⟩ = eLatTo (lat, roots, outF) p
          rw [heLatTo_inl _ p w.1 hp, dite_eq_left w.2])
    have hP2 : (∏ u : U, M.pU u (lat u)) = ∏ p ∈ S2, M_lp.pU p (eLat (lat, roots, outF) p) := by
      dsimp only [M]
      rw [← Fintype.prod_sigma (fun x : (Σ u : U, {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}) =>
        M_lp.pU x.2.1 (lat x.1 x.2))]
      refine Finset.prod_bij (fun x _ => x.2.1)
        (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1, x.2.2⟩)
        (fun ⟨u₁, ⟨p₁, hp₁⟩⟩ _ ⟨u₂, ⟨p₂, hp₂⟩⟩ _ h => by
          dsimp only at h; subst h
          have hu : u₁ = u₂ := Sum.inr.inj (hp₁.symm.trans hp₂)
          subst hu; rfl)
        (fun p hp => by
          rcases (Finset.mem_filter.mp hp).2 with ⟨u, hu⟩
          exact ⟨⟨u, ⟨p, hu⟩⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨u, ⟨p, hp⟩⟩ _ => by
          congr 1; change lat u ⟨p, hp⟩ = eLatTo (lat, roots, outF) p
          rw [heLatTo_inr _ p u hp])
    have hP3 : (∏ p : OutFork, M_lp.pU p.1 (outF p)) = ∏ p ∈ S3, M_lp.pU p (eLat (lat, roots, outF) p) := by
      refine Finset.prod_bij (fun p _ => p.1)
        (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨p, w₀, hrt, hnot⟩ _ => by
          congr 1; change outF ⟨p, w₀, hrt, hnot⟩ = eLatTo (lat, roots, outF) p
          rw [heLatTo_inl _ p w₀ hrt, dite_eq_right hnot])
    rw [hP1, hP2, hP3]
  have hFinal : (∑ lat : (∀ u : U, M.DomU u), ∑ roots : (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1),
      (∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
      (∏ u : U, M.pU u (lat u)) *
      (∏ b ∈ A_lp, M_lp.pV b (projObs obs) (eLat (lat, roots, fun _ => Classical.arbitrary _)))) =
      ∑ p : (∀ u : U, M.DomU u) × (∀ w : ↥W_A, RootSlot R M_lp.DomU w.1) ×
          (∀ p : OutFork, M_lp.DomU p.1),
        (∏ b ∈ A_lp, M_lp.pV b (projObs obs) (eLat p)) *
        (∏ q : Ulp G X₁ Y₁, M_lp.pU q (eLat p q)) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro lat _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro roots _
    rw [← mul_one ((∏ w : ↥W_A, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) *
      (∏ u : U, M.pU u (lat u)) *
      (∏ b ∈ A_lp, M_lp.pV b (projObs obs) (eLat (lat, roots, fun _ => Classical.arbitrary _)))),
      ← hout_one, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro outF _
    rw [hMlp_indep_out lat roots outF, ← hpU_eLat lat roots outF]; ring
  rw [hFinal, Fintype.sum_equiv eLat _ (fun lat_lp =>
    (∏ b ∈ A_lp, M_lp.pV b (projObs obs) lat_lp) *
    (∏ q : Ulp G X₁ Y₁, M_lp.pU q (lat_lp q))) (fun _ => rfl)]
  convert rfl

/-- **Pointwise-Strictly-Positive General-Target C-Forest Twin (`exists_strictPos_twin_of_cforest_generalTarget`):**
Given a single c-component `C ∈ G.ccomps A` (`G.ancIn A X = A`, `X ⊆ A`) with a c-forest witness
`G.HasCForestWitness C Finset.univ`, produces TWO models `M₁, M₂` on a shared `Dom` with shared
`DomU = fun _ => Bool × Bool` and **pointwise strictly positive** `pU > 0` and `pV > 0` EVERYWHERE
such that `M₁.Pobs = M₂.Pobs` yet `∃ o₀, M₁.Pdo (univ \ A) X o₀ ≠ M₂.Pdo (univ \ A) X o₀`! -/
private theorem exists_strictPos_twin_of_cforest_generalTarget
    {G : SemiMarkovianGraph V U} {A X C : Finset V}
    (hXA : X ⊆ A) (hAnc : G.ancIn A X = A) (hC : C ∈ G.ccomps A)
    (hcf : G.HasCForestWitness C Finset.univ) :
    ∃ (Dom : ObsDomain V) (M₁ M₂ : CausalModel G Dom),
      M₁.DomU = (fun _ => Bool × Bool) ∧
      M₂.DomU = (fun _ => Bool × Bool) ∧
      (∀ u x, 0 < M₁.pU u x) ∧ (∀ u x, 0 < M₂.pU u x) ∧
      (∀ v obs lat, 0 < M₁.pV v obs lat) ∧ (∀ v obs lat, 0 < M₂.pV v obs lat) ∧
      (∀ obs, M₁.Pobs obs = M₂.Pobs obs) ∧
      (∃ o₀, M₁.QXY X (Finset.univ \ A) o₀ ≠ M₂.QXY X (Finset.univ \ A) o₀) := by
  classical
  -- Step 1: Start from `exists_strictPos_counterexample_of_cforest` on `C`:
  -- separates `Q[C]`, hence separates `Q[A]` = `QXY A (univ \ A)`!
  rcases exists_strictPos_counterexample_of_cforest (G.ccomps_isSingleCComp hC) hcf with
    ⟨M₁₀, M₂₀, hDU₁₀, hDU₂₀, hpU₁₀, hpU₂₀, hpV₁₀, hpV₂₀, hPobs₀, ⟨obsC, hQneC⟩⟩
  have hQneA : ∃ o₀, M₁₀.QXY A (Finset.univ \ A) o₀ ≠ M₂₀.QXY A (Finset.univ \ A) o₀ := by
    by_contra hall; push Not at hall
    have hQA : ∀ o, M₁₀.Q A o = M₂₀.Q A o := fun o => by
      have h := hall o; rwa [M₁₀.QXY_eq_Q_of_compl, M₂₀.QXY_eq_Q_of_compl] at h
    exact hQneC (CausalModel.Q_ccomp_eq_of_Q_eq
      (isPositive_of_pos hpU₁₀ hpV₁₀) (isPositive_of_pos hpU₂₀ hpV₂₀) hC hQA obsC)
  -- Step 2: Single-vertex peeling step (exact mirror of `KivvaGID`'s `mkPerturb`, preserving
  -- `DomU = Bool × Bool` and pointwise strict positivity `0 < pU`, `0 < pV`!):
  have hPeelStep : ∀ {Y : Finset V} {y₁ y₂ : V},
      Y ⊆ A → y₁ ∈ Y → y₂ ∈ Y → y₁ ≠ y₂ → G.dir y₁ y₂ → y₁ ∉ Finset.univ \ A → y₂ ∉ Finset.univ \ A →
      ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
        M₁.DomU = (fun _ => Bool × Bool) → M₂.DomU = (fun _ => Bool × Bool) →
        (∀ u x, 0 < M₁.pU u x) → (∀ u x, 0 < M₂.pU u x) →
        (∀ v obs lat, 0 < M₁.pV v obs lat) → (∀ v obs lat, 0 < M₂.pV v obs lat) →
        (∀ obs, M₁.Pobs obs = M₂.Pobs obs) →
        (∃ o₀, M₁.QXY Y (Finset.univ \ A) o₀ ≠ M₂.QXY Y (Finset.univ \ A) o₀) →
        ∃ (D' : ObsDomain V) (M₁' M₂' : CausalModel G D'),
          M₁'.DomU = (fun _ => Bool × Bool) ∧ M₂'.DomU = (fun _ => Bool × Bool) ∧
          (∀ u x, 0 < M₁'.pU u x) ∧ (∀ u x, 0 < M₂'.pU u x) ∧
          (∀ v obs lat, 0 < M₁'.pV v obs lat) ∧ (∀ v obs lat, 0 < M₂'.pV v obs lat) ∧
          (∀ obs, M₁'.Pobs obs = M₂'.Pobs obs) ∧
          (∃ o₀, M₁'.QXY (Y.erase y₁) (Finset.univ \ A) o₀ ≠ M₂'.QXY (Y.erase y₁) (Finset.univ \ A) o₀) := by
    intro Y y₁ y₂ hYA hy₁ hy₂ hy₁₂ hdir hy₁X hy₂X D M₁ M₂ hDU₁ hDU₂ hpU₁ hpU₂ hpV₁ hpV₂ hPobs ⟨obs₀, hne₀⟩
    -- WLOG `M₂.QXY Y ... obs₀ < M₁.QXY Y ... obs₀` (otherwise swap at the end!)
    have hWLOG : ∀ (Ma Mb : CausalModel G D),
        Ma.DomU = (fun _ => Bool × Bool) → Mb.DomU = (fun _ => Bool × Bool) →
        (∀ u x, 0 < Ma.pU u x) → (∀ u x, 0 < Mb.pU u x) →
        (∀ v obs lat, 0 < Ma.pV v obs lat) → (∀ v obs lat, 0 < Mb.pV v obs lat) →
        (∀ obs, Ma.Pobs obs = Mb.Pobs obs) →
        Mb.QXY Y (Finset.univ \ A) obs₀ < Ma.QXY Y (Finset.univ \ A) obs₀ →
        ∃ (D' : ObsDomain V) (Ma' Mb' : CausalModel G D'),
          Ma'.DomU = (fun _ => Bool × Bool) ∧ Mb'.DomU = (fun _ => Bool × Bool) ∧
          (∀ u x, 0 < Ma'.pU u x) ∧ (∀ u x, 0 < Mb'.pU u x) ∧
          (∀ v obs lat, 0 < Ma'.pV v obs lat) ∧ (∀ v obs lat, 0 < Mb'.pV v obs lat) ∧
          (∀ obs, Ma'.Pobs obs = Mb'.Pobs obs) ∧
          (∃ o₀, Ma'.QXY (Y.erase y₁) (Finset.univ \ A) o₀ ≠ Mb'.QXY (Y.erase y₁) (Finset.univ \ A) o₀) := by
      intro Ma Mb hDUa hDUb hpUa hpUb hpVa hpVb hPab hlt
      let d₁ := Ma.QXY Y (Finset.univ \ A) obs₀
      let d₂ := Mb.QXY Y (Finset.univ \ A) obs₀
      let ε : ℝ := min (1 / 4) ((d₁ - d₂) / 4)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let ψ (b : Bool) (v₁ : D.Dom y₁) : ℝ :=
        if b = false then (if v₁ = obs₀ y₁ then (1 : ℝ) / 2 else ε)
        else (if v₁ = obs₀ y₁ then (1 : ℝ) / 2 else 1 - ε)
      have hψ_pos : ∀ b v₁, 0 < ψ b v₁ := fun b v₁ => by
        cases b <;> dsimp only [ψ] <;> split_ifs <;> linarith
      have hψ_sum : ∀ v₁, ψ false v₁ + ψ true v₁ = 1 := fun v₁ => by
        by_cases h : v₁ = obs₀ y₁
        · simp [ψ, h]; norm_num
        · simp [ψ, h]
      let D' : ObsDomain V :=
        { Dom := fun v => if v = y₂ then D.Dom y₂ × Bool else D.Dom v
          fin := fun v => by
            split_ifs
            · exact let _ := D.fin y₂; inferInstance
            · exact D.fin v
          dec := fun v => by
            split_ifs
            · exact let _ := D.dec y₂; inferInstance
            · exact D.dec v
          nonempty := fun v => by
            split_ifs
            · exact let _ := D.nonempty y₂; inferInstance
            · exact D.nonempty v }
      let := D'.fin; let := D'.dec; let := D'.nonempty
      have hDom'_pos : ∀ {v}, v = y₂ → D'.Dom v = (D.Dom y₂ × Bool) := fun h => by simp [D', h]
      have hDom'_neg : ∀ {v}, v ≠ y₂ → D'.Dom v = D.Dom v := fun h => by simp [D', h]
      let proj (o' : ObsAssign D') : ObsAssign D := fun v =>
        if h : v = y₂ then h ▸ (cast (hDom'_pos h) (o' v)).1 else cast (hDom'_neg h) (o' v)
      let tag2 (o' : ObsAssign D') : Bool := (cast (hDom'_pos rfl) (o' y₂)).2
      let mkP (M : CausalModel G D) : CausalModel G D' :=
        { DomU := M.DomU
          finU := M.finU
          decU := M.decU
          nonemptyU := M.nonemptyU
          pU := M.pU
          pU_nonneg := M.pU_nonneg
          pU_sum_one := M.pU_sum_one
          pV := fun v o' l =>
            if v = y₂ then ψ (tag2 o') (proj o' y₁) * M.pV y₂ (proj o') l
            else M.pV v (proj o') l
          pV_nonneg := fun v o' l => by
            split_ifs
            · exact mul_nonneg (le_of_lt (hψ_pos _ _)) (M.pV_nonneg _ _ _)
            · exact M.pV_nonneg _ _ _
          pV_local := fun v o₁' o₂' l₁ l₂ hv hd hl => by
            have hproj_eq : ∀ w, o₁' w = o₂' w → proj o₁' w = proj o₂' w := fun w hw => by
              dsimp only [proj]; split_ifs <;> rw [hw]
            split_ifs with hvy
            · subst hvy
              have htag : tag2 o₁' = tag2 o₂' := by dsimp only [tag2]; rw [hv]
              rw [htag, hproj_eq y₁ (hd y₁ hdir),
                  M.pV_local v (proj o₁') (proj o₂') l₁ l₂ (hproj_eq v hv)
                    (fun w hw => hproj_eq w (hd w hw)) hl]
            · exact M.pV_local v (proj o₁') (proj o₂') l₁ l₂ (hproj_eq v hv)
                (fun w hw => hproj_eq w (hd w hw)) hl
          pV_sum_one := fun v o' l => by
            by_cases hvy : v = y₂
            · subst hvy
              let := D.fin v
              rw [Fintype.sum_equiv (Equiv.cast (hDom'_pos rfl)) _ (fun p : D.Dom v × Bool =>
                ψ p.2 (proj o' y₁) * M.pV v (Function.update (proj o') v p.1) l) (fun val => by
                simp only [↓reduceIte, Equiv.cast_apply]
                have htag_u : tag2 (Function.update o' v val) = (cast (hDom'_pos rfl) val).2 := by
                  simp [tag2, Function.update_self]
                have hproj_u : proj (Function.update o' v val) = Function.update (proj o') v (cast (hDom'_pos rfl) val).1 := by
                  funext w; by_cases hw : w = v
                  · subst hw; dsimp only [proj]; rw [dite_eq_left rfl, Function.update_self, Function.update_self]
                  · rw [Function.update_of_ne hw]; dsimp only [proj]; rw [dite_eq_right hw, dite_eq_right hw, Function.update_of_ne hw]
                rw [htag_u, hproj_u, Function.update_of_ne hy₁₂])]
              rw [Fintype.sum_prod_type]
              have hinner : ∀ a : D.Dom v,
                  (∑ b : Bool, ψ b (proj o' y₁) * M.pV v (Function.update (proj o') v a) l) =
                  M.pV v (Function.update (proj o') v a) l := fun a => by
                rw [Fintype.sum_bool, ← add_mul, add_comm (ψ true _), hψ_sum, one_mul]
              simp_rw [hinner]; exact M.pV_sum_one v (proj o') l
            · let _ := D.fin v
              rw [Fintype.sum_equiv (Equiv.cast (hDom'_neg hvy)) _ (fun a : D.Dom v =>
                M.pV v (Function.update (proj o') v a) l) (fun val => by
                simp only [ite_eq_right hvy]
                congr 1; funext w; by_cases hw : w = v
                · subst hw; simp [proj, hvy, Function.update_self]
                · by_cases hw2 : w = y₂
                  · subst hw2; simp [proj, Function.update_of_ne hw]
                  · simp [proj, hw2, Function.update_of_ne hw])]
              exact M.pV_sum_one v (proj o') l }
      have hQ_mkP : ∀ (M : CausalModel G D) (S : Finset V) (o' : ObsAssign D'),
          (mkP M).Q S o' = (if y₂ ∈ S then ψ (tag2 o') (proj o' y₁) else 1) * M.Q S (proj o') := by
        intro M S o'
        let _ := M.finU
        unfold CausalModel.Q
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _
        by_cases h2S : y₂ ∈ S
        · rw [ite_eq_left h2S, ← Finset.mul_prod_erase S _ h2S, ← Finset.mul_prod_erase S _ h2S]
          have hrest : ∀ v ∈ S.erase y₂, (mkP M).pV v o' l = M.pV v (proj o') l := fun v hv => by
            simp [mkP, (Finset.mem_erase.mp hv).1]
          rw [Finset.prod_congr rfl hrest]; dsimp only [mkP]; rw [ite_eq_left rfl]; ring
        · rw [ite_eq_right h2S, one_mul]
          congr 1; apply Finset.prod_congr rfl; intro v hv
          simp [mkP, show v ≠ y₂ from fun e => h2S (e ▸ hv)]
      have hQXY_Y : ∀ (M : CausalModel G D) (o' : ObsAssign D'),
          (mkP M).QXY Y (Finset.univ \ A) o' = ψ (tag2 o') (proj o' y₁) * M.QXY Y (Finset.univ \ A) (proj o') := by
        intro M o'
        unfold CausalModel.QXY
        have hcc : Finset.univ \ (Finset.univ \ A) = A := by ext v; simp
        have hy2A : y₂ ∈ A := by simpa using hy₂X
        rw [hcc, Finset.mul_sum]
        let eF : { o'' : ObsAssign D' // AgreeOn (Y ∪ (Finset.univ \ A)) o'' o' } ≃
            { o : ObsAssign D // AgreeOn (Y ∪ (Finset.univ \ A)) o (proj o') } :=
          { toFun := fun ⟨o'', ho⟩ => ⟨proj o'', fun v hv => by
              have h := ho v hv; dsimp only [proj]; split_ifs <;> rw [h]⟩
            invFun := fun ⟨o, ho⟩ => ⟨fun v => if h : v = y₂ then cast (hDom'_pos h).symm (o y₂, tag2 o')
                else cast (hDom'_neg h).symm (o v), fun v hv => by
              have h := ho v hv
              by_cases hvy : v = y₂
              · subst hvy; simp only [↓reduceDIte]
                have h1 : (o v, tag2 o') = cast (hDom'_pos rfl) (o' v) :=
                  Prod.ext (by simpa [proj] using h) rfl
                rw [h1, cast_cast, cast_eq]
              · simp only [dite_eq_right hvy]
                have h1 : o v = cast (hDom'_neg hvy) (o' v) := by simpa [proj, hvy] using h
                rw [h1, cast_cast, cast_eq]⟩
            left_inv := fun ⟨o'', ho⟩ => Subtype.ext (funext fun v => by
              by_cases hvy : v = y₂
              · subst hvy
                have h2 : o'' v = o' v := ho v (Finset.mem_union_left _ hy₂)
                simp only [↓reduceDIte, proj, tag2, h2]; rw [Prod.mk.eta, cast_cast, cast_eq]
              · simp [proj, hvy])
            right_inv := fun ⟨o, _⟩ => Subtype.ext (funext fun v => by
              by_cases hvy : v = y₂
              · subst hvy; simp [proj]
              · simp [proj, hvy]) }
        rw [show (∑ o'' ∈ Finset.univ.filter (fun o'' : ObsAssign D' => AgreeOn (Y ∪ (Finset.univ \ A)) o'' o'),
              (mkP M).Q A o'') =
            ∑ o'' : { o'' : ObsAssign D' // AgreeOn (Y ∪ (Finset.univ \ A)) o'' o' }, (mkP M).Q A o''.1 from
              Finset.sum_subtype _ (fun _ => by simp) _,
            show (∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Y ∪ (Finset.univ \ A)) o (proj o')),
              ψ (tag2 o') (proj o' y₁) * M.Q A o) =
            ∑ o : { o : ObsAssign D // AgreeOn (Y ∪ (Finset.univ \ A)) o (proj o') },
              ψ (tag2 o') (proj o' y₁) * M.Q A o.1 from Finset.sum_subtype _ (fun _ => by simp) _]
        refine Fintype.sum_equiv eF _ _ (fun ⟨o'', ho⟩ => ?_)
        rw [hQ_mkP M A o'', ite_eq_left hy2A]
        have h1 : o'' y₁ = o' y₁ := ho y₁ (Finset.mem_union_left _ hy₁)
        have h2 : o'' y₂ = o' y₂ := ho y₂ (Finset.mem_union_left _ hy₂)
        have ht : tag2 o'' = tag2 o' := by dsimp only [tag2]; rw [h2]
        have hp1 : proj o'' y₁ = proj o' y₁ := by dsimp only [proj]; split_ifs <;> rw [h1]
        rw [ht, hp1]; rfl
      let obs₀' : ObsAssign D' := fun v =>
        if h : v = y₂ then cast (hDom'_pos h).symm (obs₀ y₂, false) else cast (hDom'_neg h).symm (obs₀ v)
      have hexpand : ∀ (M : CausalModel G D),
          (mkP M).QXY (Y.erase y₁) (Finset.univ \ A) obs₀' =
          ∑ val₁ : D.Dom y₁, ψ false val₁ * M.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁) := by
        intro M
        have hsum1 : (mkP M).QXY (Y.erase y₁) (Finset.univ \ A) obs₀' =
            ∑ val' : D'.Dom y₁, (mkP M).QXY Y (Finset.univ \ A) (Function.update obs₀' y₁ val') :=
          ((mkP M).sum_QXY_single hy₁ hy₁X obs₀').symm
        rw [hsum1]
        let _ := D.fin y₁
        refine Fintype.sum_equiv (Equiv.cast (hDom'_neg hy₁₂)) _ _ (fun val' => ?_)
        rw [hQXY_Y M (Function.update obs₀' y₁ val')]
        have htag : tag2 (Function.update obs₀' y₁ val') = false := by
          simp [tag2, Function.update_of_ne hy₁₂.symm, obs₀']
        have hproj : proj (Function.update obs₀' y₁ val') =
            Function.update obs₀ y₁ (cast (hDom'_neg hy₁₂) val') := by
          funext v
          by_cases hv1 : v = y₁
          · subst hv1; simp [proj, hy₁₂, Function.update_self]
          · by_cases hv2 : v = y₂
            · subst hv2; simp [proj, Function.update_of_ne hv1, obs₀']
            · simp [proj, hv2, Function.update_of_ne hv1, obs₀']
        rw [htag, hproj, Function.update_self]; rfl
      refine ⟨D', mkP Ma, mkP Mb, hDUa, hDUb, hpUa, hpUb,
        fun v o' l => by
          dsimp only [mkP]; split_ifs
          · exact mul_pos (hψ_pos _ _) (hpVa _ _ _)
          · exact hpVa _ _ _,
        fun v o' l => by
          dsimp only [mkP]; split_ifs
          · exact mul_pos (hψ_pos _ _) (hpVb _ _ _)
          · exact hpVb _ _ _,
        fun o' => by
          dsimp only [CausalModel.Pobs] at hPab ⊢
          rw [hQ_mkP Ma, hQ_mkP Mb, hPab (proj o')],
        ⟨obs₀', ?_⟩⟩
      have hge : (1 / 2 : ℝ) * d₁ ≤ (mkP Ma).QXY (Y.erase y₁) (Finset.univ \ A) obs₀' := by
        rw [hexpand Ma]
        let _ := D.fin y₁
        have hle := Finset.single_le_sum (f := fun val₁ : D.Dom y₁ => ψ false val₁ * Ma.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁))
          (fun val₁ _ => mul_nonneg (le_of_lt (hψ_pos false val₁)) (Ma.QXY_nonneg _ _ _)) (Finset.mem_univ (obs₀ y₁))
        simp only [ψ, ite_eq_left rfl, Function.update_eq_self] at hle; exact hle
      have hlt' : (mkP Mb).QXY (Y.erase y₁) (Finset.univ \ A) obs₀' < (1 / 2 : ℝ) * d₁ := by
        rw [hexpand Mb]
        let _ := D.fin y₁
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (obs₀ y₁))]
        simp only [ψ, ite_eq_left rfl, ↓reduceIte, Function.update_eq_self]
        have hrest_le : ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁),
            (if val₁ = obs₀ y₁ then (1 : ℝ) / 2 else ε) * Mb.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁) ≤ ε := by
          have h1 : ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁),
              (if val₁ = obs₀ y₁ then (1 : ℝ) / 2 else ε) * Mb.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁) =
              ε * ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁), Mb.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro val₁ hval₁
            rw [ite_eq_right (Finset.mem_erase.mp hval₁).1]
          rw [h1]
          have hsum_le : ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁), Mb.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁) ≤ 1 := by
            calc _ ≤ ∑ val₁ : D.Dom y₁, Mb.QXY Y (Finset.univ \ A) (Function.update obs₀ y₁ val₁) :=
                  Finset.sum_le_univ_sum_of_nonneg (fun _ => Mb.QXY_nonneg _ _ _)
              _ = Mb.QXY (Y.erase y₁) (Finset.univ \ A) obs₀ := Mb.sum_QXY_single hy₁ hy₁X obs₀
              _ ≤ 1 := Mb.QXY_le_one (by
                    rw [Finset.disjoint_left]; intro v hv hv2
                    exact (Finset.mem_sdiff.mp hv).2 (hYA (Finset.erase_subset y₁ Y hv2))) obs₀
          nlinarith
        dsimp only [ε] at hrest_le ⊢; linarith [min_le_right (1 / 4 : ℝ) ((d₁ - d₂) / 4)]
      linarith
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · rcases hWLOG M₂ M₁ hDU₂ hDU₁ hpU₂ hpU₁ hpV₂ hpV₁ (fun o => (hPobs o).symm) hlt with
        ⟨D', M₂', M₁', h1, h2, h3, h4, h5, h6, h7, ⟨o₀, hne⟩⟩
      exact ⟨D', M₁', M₂', h2, h1, h4, h3, h6, h5, fun o => (h7 o).symm, ⟨o₀, hne.symm⟩⟩
    · exact hWLOG M₁ M₂ hDU₁ hDU₂ hpU₁ hpU₂ hpV₁ hpV₂ hPobs hgt
  -- Step 3: Peel `A` down to `X` along topological order of `A`!
  rcases G.exists_topo_list A with ⟨L, _, hmemL, hordL⟩
  have hpeel : ∀ (n : ℕ) (Y : Finset V), (Y \ X).card = n → X ⊆ Y → Y ⊆ A →
      (∀ w ∈ Y \ X, ∃ x ∈ X, Relation.ReflTransGen (G.dirIn Y) w x) →
      (∃ (Dom : ObsDomain V) (M₁ M₂ : CausalModel G Dom),
        M₁.DomU = (fun _ => Bool × Bool) ∧ M₂.DomU = (fun _ => Bool × Bool) ∧
        (∀ u x, 0 < M₁.pU u x) ∧ (∀ u x, 0 < M₂.pU u x) ∧
        (∀ v obs lat, 0 < M₁.pV v obs lat) ∧ (∀ v obs lat, 0 < M₂.pV v obs lat) ∧
        (∀ obs, M₁.Pobs obs = M₂.Pobs obs) ∧
        (∃ o₀, M₁.QXY Y (Finset.univ \ A) o₀ ≠ M₂.QXY Y (Finset.univ \ A) o₀)) →
      ∃ (Dom : ObsDomain V) (M₁ M₂ : CausalModel G Dom),
        M₁.DomU = (fun _ => Bool × Bool) ∧ M₂.DomU = (fun _ => Bool × Bool) ∧
        (∀ u x, 0 < M₁.pU u x) ∧ (∀ u x, 0 < M₂.pU u x) ∧
        (∀ v obs lat, 0 < M₁.pV v obs lat) ∧ (∀ v obs lat, 0 < M₂.pV v obs lat) ∧
        (∀ obs, M₁.Pobs obs = M₂.Pobs obs) ∧
        (∃ o₀, M₁.QXY X (Finset.univ \ A) o₀ ≠ M₂.QXY X (Finset.univ \ A) o₀) := by
    intro n
    induction n with
    | zero =>
      intro Y hcard hXY _ _ hex
      have hEq : Y = X := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) hXY
      rwa [← hEq]
    | succ k ih =>
      intro Y hcard hXY hYA hreach ⟨D, M₁, M₂, hDU₁, hDU₂, hpU₁, hpU₂, hpV₁, hpV₂, hPobs, hne⟩
      have hne_diff : (Y \ X).Nonempty := Finset.card_pos.mp (by omega)
      rcases Finset.exists_min_image (Y \ X) (fun v => L.idxOf v) hne_diff with ⟨y₁, hy₁_diff, hy₁_min⟩
      have hy₁Y : y₁ ∈ Y := (Finset.mem_sdiff.mp hy₁_diff).1
      have hy₁NotX : y₁ ∉ X := (Finset.mem_sdiff.mp hy₁_diff).2
      rcases hreach y₁ hy₁_diff with ⟨x_end, hx_end, hpath₁⟩
      have hex_child : ∃ y₂ ∈ Y, G.dir y₁ y₂ := by
        rcases Relation.ReflTransGen.cases_head hpath₁ with rfl | ⟨z, h1z, _⟩
        · exact absurd hx_end hy₁NotX
        · exact ⟨z, h1z.2.1, h1z.2.2⟩
      rcases hex_child with ⟨y₂, hy₂Y, hdir⟩
      have hy₁₂ : y₁ ≠ y₂ := fun e => G.acyclic y₁ (Relation.TransGen.single (e ▸ hdir))
      have hpeeled := hPeelStep hYA hy₁Y hy₂Y hy₁₂ hdir (by simp [hYA hy₁Y]) (by simp [hYA hy₂Y])
        D M₁ M₂ hDU₁ hDU₂ hpU₁ hpU₂ hpV₁ hpV₂ hPobs hne
      apply ih (Y.erase y₁)
      · have hsd : Y.erase y₁ \ X = (Y \ X).erase y₁ := by ext v; simp; tauto
        rw [hsd, Finset.card_erase_of_mem hy₁_diff]; omega
      · intro x hx; exact Finset.mem_erase.mpr ⟨fun e => hy₁NotX (e ▸ hx), hXY hx⟩
      · exact (Finset.erase_subset y₁ Y).trans hYA
      · intro w hw
        have hwY : w ∈ Y := (Finset.erase_subset y₁ Y) (Finset.mem_sdiff.mp hw).1
        have hwNotX : w ∉ X := (Finset.mem_sdiff.mp hw).2
        have hwy₁ : w ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
        rcases hreach w (Finset.mem_sdiff.mpr ⟨hwY, hwNotX⟩) with ⟨x, hxX, hpw⟩
        refine ⟨x, hxX, ?_⟩
        -- Because `y₁` has minimal `L.idxOf` in `Y \ X`, no vertex `w ∈ Y \ X` (`w ≠ y₁`) can reach `y₁` in `Y`!
        have hno_y1 : ∀ z, Relation.ReflTransGen (G.dirIn Y) w z → z ∈ Y \ X → z ≠ y₁ := by
          intro z hpz hzdiff hzy1
          subst hzy1
          have hidx_lt : L.idxOf w < L.idxOf z := by
            rcases Relation.ReflTransGen.cases_head hpz with rfl | ⟨u, hwu, huz⟩
            · exact absurd rfl hwy₁
            · have hle : ∀ a, Relation.ReflTransGen (G.dirIn Y) a z → L.idxOf a ≤ L.idxOf z := by
                intro a ha; refine Relation.ReflTransGen.head_induction_on ha (le_refl _) ?_
                intro p q hpq _ ih'; have := topo_list_idxOf_lt hmemL hordL (hYA hpq.1) (hYA hpq.2.1) hpq.2.2; omega
              have hlt1 := topo_list_idxOf_lt hmemL hordL (hYA hwu.1) (hYA hwu.2.1) hwu.2.2
              have hle2 := hle u huz
              omega
          have hge := hy₁_min w (Finset.mem_sdiff.mpr ⟨hwY, hwNotX⟩)
          omega
        have havoid : ∀ z, Relation.ReflTransGen (G.dirIn Y) w z →
            Relation.ReflTransGen (G.dirIn (Y.erase y₁)) w z := by
          intro z hpz
          induction hpz with
          | refl => exact Relation.ReflTransGen.refl
          | @tail a b hwa hab ihz =>
            have ha_ne : a ≠ y₁ := fun e => by
              subst e; exact hno_y1 a hwa (Finset.mem_sdiff.mpr ⟨hab.1, hy₁NotX⟩) rfl
            have hb_ne : b ≠ y₁ := fun e => by
              subst e; exact hno_y1 b (Relation.ReflTransGen.tail hwa hab) (Finset.mem_sdiff.mpr ⟨hab.2.1, hy₁NotX⟩) rfl
            exact Relation.ReflTransGen.tail ihz
              ⟨Finset.mem_erase.mpr ⟨ha_ne, hab.1⟩, Finset.mem_erase.mpr ⟨hb_ne, hab.2.1⟩, hab.2.2⟩
        exact havoid x hpw
      · exact hpeeled
  apply hpeel (A \ X).card A rfl hXA Finset.Subset.rfl
  · intro w hw
    have hwA : w ∈ A := (Finset.mem_sdiff.mp hw).1
    have hwAnc : w ∈ G.ancIn A X := hAnc.symm ▸ hwA
    rcases G.mem_ancIn_iff.mp hwAnc with ⟨x, hx, _, hp⟩
    exact ⟨x, (Finset.mem_inter.mp hx).1, hp⟩
  · exact ⟨binObsDom V, M₁₀, M₂₀, hDU₁₀, hDU₂₀, hpU₁₀, hpU₂₀, hpV₁₀, hpV₂₀, hPobs₀, hQneA⟩

/-- **Single-Input Necessity (`PGIdentifiable → SingleInputTargetGood`):** -/
theorem singleInput_necessary_of_PGIdentifiable {G : SemiMarkovianGraph V U}
    {X₁ Y₁ X_T Y_T : Finset V} (hDisj1 : Disjoint X₁ Y₁) (hDisjT : Disjoint X_T Y_T)
    (hid : PGIdentifiable G {(X₁, Y₁)} X_T Y_T) :
    SingleInputTargetGood G X₁ Y₁ X_T Y_T := by
  classical
  rcases singleInput_necessity_vis hDisj1 hDisjT hid with ⟨hXT_X1, hST_notY1, hpa⟩
  refine ⟨hXT_X1, hST_notY1, hpa, ?_⟩
  set S_T := G.ancIn (Finset.univ \ Y_T) X_T
  set A_T := S_T ∩ X₁
  set D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  set W₁ := D₁ \ X₁
  set G_lp := latProjGraph G X₁ Y₁
  set A_T_lp := A_T.subtype (· ∈ X₁)
  set X_T_lp := X_T.subtype (· ∈ X₁)
  have hST_D1 : S_T ⊆ D₁ := singleInput_ST_sub_D1 hXT_X1 hST_notY1
  have hST_blk : S_T = latProjBlock G W₁ A_T := singleInput_ST_eq_latProjBlock hXT_X1 hST_D1 hpa
  have hXT_PT : X_T ⊆ Finset.univ \ Y_T := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisjT hx⟩
  have hXT_AT : X_T ⊆ A_T := Finset.subset_inter (G.subset_ancIn hXT_PT) hXT_X1
  have hAnc_lp : G_lp.ancIn A_T_lp X_T_lp = A_T_lp := by
    apply Finset.Subset.antisymm (G_lp.ancIn_subset _ _)
    intro a ha
    have haS : a.1 ∈ S_T := (Finset.mem_inter.mp (Finset.mem_subtype.mp ha)).1
    rcases G.mem_ancIn_iff.mp haS with ⟨x, hx, _, hpath⟩
    have hxXT : x ∈ X_T := (Finset.mem_inter.mp hx).1
    have hwalk : ∀ u, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y_T)) u x → u ∈ S_T →
        (∀ huX : u ∈ X₁, ⟨u, huX⟩ ∈ G_lp.ancIn A_T_lp X_T_lp) ∧
        (u ∉ X₁ → ∃ c ∈ G_lp.ancIn A_T_lp X_T_lp, reachVia G W₁ u c.1) := by
      intro u hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro hxS
        refine ⟨fun hxX => G_lp.subset_ancIn (fun v hv => Finset.mem_subtype.mpr (hXT_AT (Finset.mem_subtype.mp hv)))
          (Finset.mem_subtype.mpr hxXT), fun hnot => absurd (hXT_X1 hxXT) hnot⟩
      · intro p q hpq hqx ih hpS
        have hqS : q ∈ S_T := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
        rcases ih hqS with ⟨ihX, ihW⟩
        constructor
        · intro hpX
          by_cases hqX : q ∈ X₁
          · have hne : p ≠ q := fun e => G.acyclic p (Relation.TransGen.single (e ▸ hpq.2.2))
            exact G_lp.ancIn_closed (Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨hpS, hpX⟩))
              (ihX hqX) ⟨hne, q, hpq.2.2, Relation.ReflTransGen.refl⟩
          · rcases ihW hqX with ⟨c, hcAnc, hqc⟩
            have hne : p ≠ c.1 := fun e =>
              G.acyclic p (Relation.TransGen.head' hpq.2.2 (e ▸ reachVia_reflTransGen_dir hqc))
            exact G_lp.ancIn_closed (Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨hpS, hpX⟩))
              hcAnc ⟨hne, q, hpq.2.2, hqc⟩
        · intro hpNotX
          have hpW : p ∈ W₁ := Finset.mem_sdiff.mpr ⟨hST_D1 hpS, hpNotX⟩
          by_cases hqX : q ∈ X₁
          · exact ⟨⟨q, hqX⟩, ihX hqX, Relation.ReflTransGen.single ⟨hpW, hpq.2.2⟩⟩
          · rcases ihW hqX with ⟨c, hcAnc, hqc⟩
            exact ⟨c, hcAnc, Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqc⟩
    exact (hwalk a.1 hpath haS).1 a.2
  -- Contrapositive: if some `C ∈ G_lp.ccomps A_T_lp` has `ID_Single G_lp C = false`, then
  -- `exists_strictPos_twin_of_cforest_generalTarget` + `lift_strictPos_latProj_generalTarget` refutes `hid`!
  intro C hC
  by_contra hneID
  have hcf : G_lp.HasCForestWitness C Finset.univ :=
    exists_cforest_of_ID_Single_In_false (Finset.subset_univ C)
      (G_lp.ccomps_isSingleCComp hC) (Bool.eq_false_iff.mpr hneID)
  have hXT_sub_AT : X_T_lp ⊆ A_T_lp := fun v hv => Finset.mem_subtype.mpr (hXT_AT (Finset.mem_subtype.mp hv))
  rcases exists_strictPos_twin_of_cforest_generalTarget hXT_sub_AT hAnc_lp hC hcf with
    ⟨Dom_lp, M₁_lp, M₂_lp, hDU₁, hDU₂, hpU₁, hpU₂, hpV₁, hpV₂, hPobs_eq, ⟨o₀_lp, hQXY_ne⟩⟩
  let DomU_shared : Ulp G X₁ Y₁ → Type := fun _ => Bool × Bool
  let R := mkRouteData' G X₁ Y₁
  rcases lift_strictPos_latProj_generalTarget hDisj1 R Dom_lp DomU_shared M₁_lp hDU₁ hpU₁ hpV₁ with
    ⟨M₁, hposM₁, hlift₁⟩
  rcases lift_strictPos_latProj_generalTarget hDisj1 R Dom_lp DomU_shared M₂_lp hDU₂ hpU₂ hpV₂ with
    ⟨M₂, hposM₂, hlift₂⟩
  have himg_univ : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hD1_blk : D₁ = latProjBlock G W₁ X₁ := by
    apply Finset.Subset.antisymm
    · intro v hvD
      simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
      by_cases hvX : v ∈ X₁
      · exact Or.inl hvX
      · right; refine ⟨Finset.mem_sdiff.mpr ⟨hvD, hvX⟩, ?_⟩
        rcases G.mem_ancIn_iff.mp hvD with ⟨x, hx, _, hpath⟩
        have hex : ∀ u, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y₁)) u x → u ∈ D₁ →
            ∃ c ∈ X₁, reachVia G W₁ u c := by
          intro u hp
          refine Relation.ReflTransGen.head_induction_on hp
            (fun _ => ⟨x, (Finset.mem_inter.mp hx).1, Relation.ReflTransGen.refl⟩) ?_
          intro p q hpq hqx ih hpD
          by_cases hpX : p ∈ X₁
          · exact ⟨p, hpX, Relation.ReflTransGen.refl⟩
          · rcases ih (G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩) with ⟨c, hc, hqc⟩
            exact ⟨c, hc, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpD, hpX⟩, hpq.2.2⟩ hqc⟩
        exact hex v hpath hvD
    · intro v hv; simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
      rcases hv with hvX | ⟨hvW, _⟩
      · exact G.subset_ancIn (fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj1 hx⟩) hvX
      · exact (Finset.mem_sdiff.mp hvW).1
  have hpa_D1 : paOut G (latProjBlock G W₁ ((Finset.univ : Finset (Vlp X₁)).image Subtype.val)) ⊆ X₁ ∪ Y₁ := by
    rw [himg_univ, ← hD1_blk]
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with ⟨hwD, d, hdD, hwd⟩
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    exact hwD (G.ancIn_closed (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot.2⟩) hdD hwd)
  have hAgree : ∀ p ∈ ({(X₁, Y₁)} : Finset (Finset V × Finset V)),
      ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    rw [Finset.mem_singleton.mp hp, M₁.QXY_eq_sumOver_anc hDisj1 obs, M₂.QXY_eq_sumOver_anc hDisj1 obs,
        ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
    have h1 := hlift₁ Finset.univ hpa_D1 obs
    have h2 := hlift₂ Finset.univ hpa_D1 obs
    rw [himg_univ, ← hD1_blk] at h1 h2
    rw [h1, h2]
    exact hPobs_eq (projObs obs)
  have himg_AT : A_T_lp.image Subtype.val = A_T := by
    ext v; simp only [A_T_lp, Finset.mem_image, Finset.mem_subtype]
    exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨⟨v, (Finset.mem_inter.mp hv).2⟩, hv, rfl⟩⟩
  have hpa_ST : paOut G (latProjBlock G W₁ (A_T_lp.image Subtype.val)) ⊆ X₁ ∪ Y₁ := by
    rw [himg_AT, ← hST_blk]; exact hpa
  have hRel_T : ∀ (M : CausalModel G (liftedDom R Dom_lp DomU_shared)) (M_lp' : CausalModel G_lp Dom_lp),
      (∀ obs, sumOverSet (S_T \ A_T) (M.Q S_T) obs = M_lp'.Q A_T_lp (projObs obs)) →
      ∀ obs, M.QXY X_T Y_T obs = M_lp'.QXY X_T_lp (Finset.univ \ A_T_lp) (projObs obs) := by
    intro M M_lp' hblk obs
    rw [M.QXY_eq_sumOver_anc hDisjT obs, ← sumOverSet_eq_sumOver]
    have hSplit : S_T \ X_T = (A_T \ X_T) ∪ (S_T \ A_T) := by
      ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvS, hvXT⟩
        by_cases hvA : v ∈ A_T
        · exact Or.inl ⟨hvA, hvXT⟩
        · exact Or.inr ⟨hvS, hvA⟩
      · rintro (⟨hvA, hvXT⟩ | ⟨hvS, hvA⟩)
        · exact ⟨(Finset.mem_inter.mp hvA).1, hvXT⟩
        · exact ⟨hvS, fun h => hvA (hXT_AT h)⟩
    have hd : Disjoint (A_T \ X_T) (S_T \ A_T) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    rw [hSplit, sumOverSet_union_disjoint hd, sumOverSet_congr (fun o _ => hblk o)]
    have hDisj_lp : Disjoint X_T_lp (Finset.univ \ A_T_lp) := by
      rw [Finset.disjoint_right]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (hXT_sub_AT h2)
    have hPdo_eq : M_lp'.QXY X_T_lp (Finset.univ \ A_T_lp) (projObs obs) =
        sumOverSet (A_T_lp \ X_T_lp) (M_lp'.Q A_T_lp) (projObs obs) := by
      have h1 := M_lp'.QXY_eq_sumOver_anc hDisj_lp (projObs obs)
      have hcc : Finset.univ \ (Finset.univ \ A_T_lp) = A_T_lp := by ext v; simp
      rw [hcc, hAnc_lp] at h1; exact h1
    rw [hPdo_eq]
    have hsum_proj : ∀ (Z_lp : Finset (Vlp X₁)) (o : ObsAssign (liftedDom R Dom_lp DomU_shared)),
        sumOverSet (Z_lp.image Subtype.val) (fun o' => M_lp'.Q A_T_lp (projObs o')) o =
        sumOverSet Z_lp (M_lp'.Q A_T_lp) (projObs o) := by
      intro Z_lp; induction Z_lp using Finset.induction_on with
      | empty => intro o; simp [sumOverSet_empty]
      | @insert b Z' hb ih =>
        intro o
        have hb_img : b.1 ∉ Z'.image Subtype.val := fun h => by
          rcases Finset.mem_image.mp h with ⟨c, hc, heq⟩; exact hb ((Subtype.ext heq : c = b) ▸ hc)
        rw [Finset.image_insert, sumOverSet_insert hb_img, sumOverSet_insert hb]
        have hdom_eq : (liftedDom R Dom_lp DomU_shared).Dom b.1 = Dom_lp.Dom b := by
          simp [liftedDom, b.2]
        refine Fintype.sum_equiv (Equiv.cast hdom_eq) _ _ (fun val => ?_)
        rw [ih (Function.update o b.1 val)]
        congr 1; funext c
        by_cases hcb : c = b
        · subst hcb; simp [projObs, Function.update_self]
        · have hne : c.1 ≠ b.1 := fun e => hcb (Subtype.ext e)
          simp [projObs, Function.update_of_ne hne, Function.update_of_ne hcb]
    have hZ_img : (A_T_lp \ X_T_lp).image Subtype.val = A_T \ X_T := by
      ext v; simp only [A_T_lp, X_T_lp, Finset.mem_image, Finset.mem_sdiff, Finset.mem_subtype]
      exact ⟨fun ⟨w, ⟨h1, h2⟩, heq⟩ => heq ▸ ⟨h1, h2⟩,
             fun ⟨h1, h2⟩ => ⟨⟨v, (Finset.mem_inter.mp h1).2⟩, ⟨h1, h2⟩, rfl⟩⟩
    rw [← hZ_img, hsum_proj]
  have hEq_obs := hid (liftedDom R Dom_lp DomU_shared) M₁ M₂ hposM₁ hposM₂ hAgree (extendObs o₀_lp)
  rw [hRel_T M₁ M₁_lp (fun o => by
        have h := hlift₁ A_T_lp hpa_ST o; rw [himg_AT, ← hST_blk] at h; exact h),
      hRel_T M₂ M₂_lp (fun o => by
        have h := hlift₂ A_T_lp hpa_ST o; rw [himg_AT, ← hST_blk] at h; exact h),
      projObs_extendObs] at hEq_obs
  exact hQXY_ne hEq_obs

/-- **Headline Theorem 3 (Complete 4-Way Single-Input Arbitrary-Target Equivalence — Gap A + Gap B):**
On **EVERY** finite semi-Markovian ADMG `G`, for **ANY** single disjoint partial input `(X₁, Y₁)`
and **ANY** disjoint target `(X_T, Y_T)`:
`GeneralTNGenInvIdentifies ↔ CrossScopeIdentifiable ↔ PGIdentifiable ↔ SingleInputTargetGood`! -/
theorem singleInput_all_equiv {G : SemiMarkovianGraph V U}
    {X₁ Y₁ X_T Y_T : Finset V} (hDisj1 : Disjoint X₁ Y₁) (hDisjT : Disjoint X_T Y_T) :
    (GeneralTNGenInvIdentifies G {(X₁, Y₁)} X_T Y_T ↔ PGIdentifiable G {(X₁, Y₁)} X_T Y_T) ∧
    (CrossScopeIdentifiable G {(X₁, Y₁)} X_T Y_T ↔ PGIdentifiable G {(X₁, Y₁)} X_T Y_T) ∧
    (PGIdentifiable G {(X₁, Y₁)} X_T Y_T ↔ SingleInputTargetGood G X₁ Y₁ X_T Y_T) := by
  have hPG_good : PGIdentifiable G {(X₁, Y₁)} X_T Y_T ↔ SingleInputTargetGood G X₁ Y₁ X_T Y_T :=
    ⟨singleInput_necessary_of_PGIdentifiable hDisj1 hDisjT,
     fun h => (singleInput_sufficient_of_good hDisj1 hDisjT h).2.imp_PGIdentifiable⟩
  refine ⟨⟨GeneralTNGenInvIdentifies.sound,
      fun h => (singleInput_sufficient_of_good hDisj1 hDisjT (hPG_good.mp h)).1⟩,
    ⟨CrossScopeIdentifiable.imp_PGIdentifiable,
      fun h => (singleInput_sufficient_of_good hDisj1 hDisjT (hPG_good.mp h)).2⟩,
    hPG_good⟩

end SingleInputArbitraryTarget




/-! ### Part 4: All-Domain Gap A Closure for All Observational & Valid-Carrier Targets -/

section GapAObservationalAndValidCarrier

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! #### 4a. Domain Doubling (`|D_v| ≥ 2` WLOG for All-Domain Separation) -/

/-- Double every observed domain `D.Dom v ↦ D.Dom v × Bool` so `∀ v, 2 ≤ |D2.Dom v|`. -/
private def doubleDom (D : ObsDomain V) : ObsDomain V where
  Dom v := D.Dom v × Bool
  fin v := let _ := D.fin v; inferInstance
  dec v := let _ := D.dec v; inferInstance
  nonempty v := let _ := D.nonempty v; inferInstance

private lemma doubleDom_card_ge_two (D : ObsDomain V) (v : V) :
    2 ≤ Fintype.card ((doubleDom D).Dom v) := by
  let _ := D.fin v; let _ := D.nonempty v
  change 2 ≤ Fintype.card (D.Dom v × Bool)
  rw [Fintype.card_prod, Fintype.card_bool]
  have h1 : 1 ≤ Fintype.card (D.Dom v) := Fintype.card_pos
  omega

private def projDouble {D : ObsDomain V} (o : ObsAssign (doubleDom D)) : ObsAssign D :=
  fun v => (o v).1

private noncomputable def doubleCrossScope {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) : CrossScopeDistrictModel G (doubleDom D) where
  q P o := M.q P (projDouble o) * ((1 : ℝ) / 2) ^ P.card
  pos P o := mul_pos (M.pos P (projDouble o)) (by positivity)
  districtFactor P o := by
    rw [M.districtFactor P (projDouble o), Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, ← Finset.card_biUnion]
    · rw [show (G.ccomps P).biUnion (fun i => i) = P from biUnion_ccomps P]
    · intro K₁ hK₁ K₂ hK₂ hne
      exact G.ccomps_pairwiseDisjoint P hK₁ hK₂ hne
  ancMarginal {P A} hAP hAnc o := by
    -- Induct on `Z = P \ A`: summing over `D.Dom v × Bool` sums out the `Bool` factor `1/2`!
    have hsum_dbl : ∀ (Z : Finset V) (f : ObsAssign D → ℝ) (obs : ObsAssign (doubleDom D)),
        sumOverSet Z (fun o' => f (projDouble o')) obs =
          (2 : ℝ) ^ Z.card * sumOverSet Z f (projDouble obs) := by
      intro Z f
      induction Z using Finset.induction_on with
      | empty => intro obs; simp [sumOverSet_empty]
      | @insert w Z hw ih =>
        intro obs
        rw [sumOverSet_insert hw, sumOverSet_insert hw, Finset.card_insert_of_notMem hw, pow_succ']
        change ∑ p : D.Dom w × Bool, sumOverSet Z (fun o' => f (projDouble o')) (Function.update obs w p) = _
        rw [Fintype.sum_prod_type]
        have hstep : ∀ (a : D.Dom w) (b : Bool),
            sumOverSet Z (fun o' => f (projDouble o')) (Function.update obs w (a, b)) =
            (2 : ℝ) ^ Z.card * sumOverSet Z f (Function.update (projDouble obs) w a) := by
          intro a b
          rw [ih (Function.update obs w (a, b))]
          congr 2; funext v
          by_cases hv : v = w
          · subst hv; dsimp only [projDouble, Function.update]; simp
          · dsimp only [projDouble, Function.update]; simp [hv]
        simp_rw [hstep, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]
        ring
    rw [sumOverSet_mul_const_right (fun _ _ => rfl), hsum_dbl (P \ A) (M.q P) o,
        M.ancMarginal hAP hAnc (projDouble o)]
    have hcard : P.card = A.card + (P \ A).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAP]
    rw [hcard, pow_add]
    have hcancel : (2 : ℝ) ^ (P \ A).card * ((1 : ℝ) / 2) ^ (P \ A).card = 1 := by
      rw [← mul_pow]; norm_num
    rw [show (2 : ℝ) ^ (P \ A).card * M.q A (projDouble o) *
        (((1 : ℝ) / 2) ^ A.card * ((1 : ℝ) / 2) ^ (P \ A).card) =
        M.q A (projDouble o) * ((1 : ℝ) / 2) ^ A.card *
        ((2 : ℝ) ^ (P \ A).card * ((1 : ℝ) / 2) ^ (P \ A).card) by ring, hcancel, mul_one]

private lemma doubleCrossScope_isParentLocal {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) :
    IsParentLocal (doubleCrossScope M) := by
  intro P o₁ o₂ h
  dsimp only [doubleCrossScope]
  rw [hLoc P (projDouble o₁) (projDouble o₂) (fun v hv => congrArg Prod.fst (h v hv))]

private lemma csQuery_doubleCrossScope {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) {X Y : Finset V} (hDisj : Disjoint X Y)
    (o : ObsAssign (doubleDom D)) :
    csQuery (doubleCrossScope M) X Y o =
      ((1 : ℝ) / 2) ^ X.card * csQuery M X Y (projDouble o) := by
  have hsum_dbl : ∀ (Z : Finset V) (f : ObsAssign D → ℝ) (obs : ObsAssign (doubleDom D)),
      sumOverSet Z (fun o' => f (projDouble o')) obs =
        (2 : ℝ) ^ Z.card * sumOverSet Z f (projDouble obs) := by
    intro Z f
    induction Z using Finset.induction_on with
    | empty => intro obs; simp [sumOverSet_empty]
    | @insert w Z hw ih =>
      intro obs
      rw [sumOverSet_insert hw, sumOverSet_insert hw, Finset.card_insert_of_notMem hw, pow_succ']
      change ∑ p : D.Dom w × Bool, sumOverSet Z (fun o' => f (projDouble o')) (Function.update obs w p) = _
      rw [Fintype.sum_prod_type]
      have hstep : ∀ (a : D.Dom w) (b : Bool),
          sumOverSet Z (fun o' => f (projDouble o')) (Function.update obs w (a, b)) =
          (2 : ℝ) ^ Z.card * sumOverSet Z f (Function.update (projDouble obs) w a) := by
        intro a b; rw [ih]; congr 2; funext v
        by_cases hv : v = w
        · subst hv; dsimp only [projDouble, Function.update]; simp
        · dsimp only [projDouble, Function.update]; simp [hv]
      simp_rw [hstep, Fintype.sum_bool, ← two_mul, ← Finset.mul_sum]; ring
  unfold csQuery doubleCrossScope
  rw [sumOverSet_mul_const_right (fun _ _ => rfl), hsum_dbl ((Finset.univ \ Y) \ X) (M.q (Finset.univ \ Y)) o]
  have hXP : X ⊆ Finset.univ \ Y := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩
  have hcard : (Finset.univ \ Y).card = X.card + ((Finset.univ \ Y) \ X).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXP]
  rw [hcard, pow_add]
  have hcancel : (2 : ℝ) ^ ((Finset.univ \ Y) \ X).card * ((1 : ℝ) / 2) ^ ((Finset.univ \ Y) \ X).card = 1 := by
    rw [← mul_pow]; norm_num
  rw [show (2 : ℝ) ^ ((Finset.univ \ Y) \ X).card *
      sumOverSet ((Finset.univ \ Y) \ X) (M.q (Finset.univ \ Y)) (projDouble o) *
      (((1 : ℝ) / 2) ^ X.card * ((1 : ℝ) / 2) ^ ((Finset.univ \ Y) \ X).card) =
      ((1 : ℝ) / 2) ^ X.card *
      sumOverSet ((Finset.univ \ Y) \ X) (M.q (Finset.univ \ Y)) (projDouble o) *
      ((2 : ℝ) ^ ((Finset.univ \ Y) \ X).card * ((1 : ℝ) / 2) ^ ((Finset.univ \ Y) \ X).card) by ring,
      hcancel, mul_one]

/-! #### 4b. Expanded Markovian DAG `expandedDAG G` & Rehiding Independent Edge-Roots -/

/-- The expanded Markovian DAG `G^exp` on `V ⊕ U`: each bidirected edge `u : U` becomes an
independent latent root `Sum.inr u` with directed edges to `Sum.inl (G.uChild₁ u)` and
`Sum.inl (G.uChild₂ u)`. -/
def expandedDAG (G : SemiMarkovianGraph V U) : SemiMarkovianGraph (V ⊕ U) Empty where
  dir x y := match x, y with
    | Sum.inl a, Sum.inl b => G.dir a b
    | Sum.inr u, Sum.inl v => G.uHasChild u v
    | _, _ => False
  decDir x y := match x, y with
    | Sum.inl a, Sum.inl b => G.decDir a b
    | Sum.inr u, Sum.inl v => inferInstance
    | Sum.inl _, Sum.inr _ => isFalse id
    | Sum.inr _, Sum.inr _ => isFalse id
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic x h := by
    -- Every directed edge ends at `Sum.inl _`, and on `Sum.inl` it matches `G.dir`!
    have hnot_inr : ∀ a b, Relation.TransGen (fun p q : V ⊕ U => match p, q with
        | Sum.inl a, Sum.inl b => G.dir a b
        | Sum.inr u, Sum.inl v => G.uHasChild u v
        | _, _ => False) a b → ∃ v : V, b = Sum.inl v := by
      intro a b hab
      induction hab with
      | @single c h1 =>
        cases a <;> cases c
        · exact ⟨_, rfl⟩
        · exact False.elim h1
        · exact ⟨_, rfl⟩
        · exact False.elim h1
      | @tail b c _ h2 _ =>
        cases c with
        | inl v => exact ⟨v, rfl⟩
        | inr u => cases b <;> exact False.elim h2
    have hV_path : ∀ a b : V, Relation.TransGen (fun p q : V ⊕ U => match p, q with
        | Sum.inl a, Sum.inl b => G.dir a b
        | Sum.inr u, Sum.inl v => G.uHasChild u v
        | _, _ => False) (Sum.inl a) (Sum.inl b) → Relation.TransGen G.dir a b := by
      intro a b hab
      generalize ha : (Sum.inl a : V ⊕ U) = p at hab
      generalize hb : (Sum.inl b : V ⊕ U) = q at hab
      induction hab generalizing a b with
      | single h1 =>
        subst ha; subst hb; exact Relation.TransGen.single h1
      | @tail c d hpc hcd ih =>
        subst hb
        rcases hnot_inr p c hpc with ⟨v, rfl⟩
        exact Relation.TransGen.tail (ih a v ha rfl) hcd
    cases x with
    | inl v => exact G.acyclic v (hV_path v v h)
    | inr u => rcases hnot_inr _ _ h with ⟨v, hv⟩; cases hv

/-- Rehide the independent latent roots `Sum.inr u` of a strictly positive Markovian
`CausalModel (expandedDAG G) D_exp` back into a strictly positive `CausalModel G` on `V`! -/
private noncomputable def rehideDom {D_exp : ObsDomain (V ⊕ U)} : ObsDomain V where
  Dom v := D_exp.Dom (Sum.inl v)
  fin v := D_exp.fin (Sum.inl v)
  dec v := D_exp.dec (Sum.inl v)
  nonempty v := D_exp.nonempty (Sum.inl v)

private def combineExpObs {D_exp : ObsDomain (V ⊕ U)}
    (oV : ObsAssign (rehideDom (D_exp := D_exp)))
    (lU : ∀ u : U, D_exp.Dom (Sum.inr u)) : ObsAssign D_exp := fun x =>
  match x with
  | Sum.inl v => oV v
  | Sum.inr u => lU u

private noncomputable def rehideExpandedModel {G : SemiMarkovianGraph V U}
    {D_exp : ObsDomain (V ⊕ U)} (N : CausalModel (expandedDAG G) D_exp) :
    CausalModel G (rehideDom (D_exp := D_exp)) where
  DomU u := D_exp.Dom (Sum.inr u)
  finU u := D_exp.fin (Sum.inr u)
  decU u := D_exp.dec (Sum.inr u)
  nonemptyU u := D_exp.nonempty (Sum.inr u)
  pU u val :=
    let o0 : ObsAssign D_exp := fun x =>
      match x with
      | Sum.inl v => Classical.arbitrary (D_exp.Dom (Sum.inl v))
      | Sum.inr u' => if h : u' = u then h ▸ val else Classical.arbitrary (D_exp.Dom (Sum.inr u'))
    N.pV (Sum.inr u) o0 (fun e => e.elim)
  pU_nonneg u val := N.pV_nonneg (Sum.inr u) _ (fun e => e.elim)
  pU_sum_one u := by
    let o_base : ObsAssign D_exp := fun x => Classical.arbitrary (D_exp.Dom x)
    have hsum := N.pV_sum_one (Sum.inr u) o_base (fun e => e.elim)
    convert hsum using 1
    apply Finset.sum_congr rfl; intro val _
    apply N.pV_local (Sum.inr u) _ _ (fun e => e.elim) (fun e => e.elim)
    · simp [Function.update_self]
    · intro w hw; cases w <;> simp [expandedDAG] at hw
    · intro e; exact e.elim
  pV v oV lU := N.pV (Sum.inl v) (combineExpObs oV lU) (fun e => e.elim)
  pV_nonneg v oV lU := N.pV_nonneg (Sum.inl v) _ (fun e => e.elim)
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    apply N.pV_local (Sum.inl v) _ _ (fun e => e.elim) (fun e => e.elim)
    · exact hv
    · intro w hw
      cases w with
      | inl a => exact hdir a hw
      | inr u => exact hlat u hw
    · intro e; exact e.elim
  pV_sum_one v oV lU := by
    have hsum := N.pV_sum_one (Sum.inl v) (combineExpObs oV lU) (fun e => e.elim)
    convert hsum using 1
    apply Finset.sum_congr rfl; intro val _
    apply N.pV_local (Sum.inl v) _ _ (fun e => e.elim) (fun e => e.elim)
    · dsimp only [combineExpObs]
      exact (Function.update_self v val oV).trans
        (Function.update_self (Sum.inl v) val (combineExpObs oV lU)).symm
    · intro w hw
      cases w with
      | inl a =>
        have hne : a ≠ v := fun e => by rw [e] at hw; exact G.acyclic v (Relation.TransGen.single hw)
        dsimp only [combineExpObs]
        exact (Function.update_of_ne hne val oV).trans
          (Function.update_of_ne (show (Sum.inl a : V ⊕ U) ≠ Sum.inl v by simp [hne]) val (combineExpObs oV lU)).symm
      | inr u =>
        dsimp only [combineExpObs]
        exact (Function.update_of_ne (show (Sum.inr u : V ⊕ U) ≠ Sum.inl v by simp) val (combineExpObs oV lU)).symm
    · intro e; exact e.elim

private lemma rehideExpandedModel_QXY {G : SemiMarkovianGraph V U}
    {D_exp : ObsDomain (V ⊕ U)} (N : CausalModel (expandedDAG G) D_exp)
    (X Y : Finset V) (oV : ObsAssign (rehideDom (D_exp := D_exp)))
    (lU0 : ∀ u : U, D_exp.Dom (Sum.inr u)) :
    (rehideExpandedModel N).QXY X Y oV =
      N.QXY (X.map ⟨Sum.inl, Sum.inl_injective⟩) (Y.map ⟨Sum.inl, Sum.inl_injective⟩)
        (combineExpObs oV lU0) := by
  let _ := D_exp.fin
  have hNQ : ∀ S o', N.Q S o' = ∏ x ∈ S, N.pV x o' (fun e => e.elim) := fun S o' =>
    Q_of_pUnit N (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) S o'
  unfold CausalModel.QXY
  simp_rw [hNQ]
  unfold CausalModel.Q
  have hXY_mem : ∀ v, (Sum.inl v : V ⊕ U) ∈ X.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Y.map ⟨Sum.inl, Sum.inl_injective⟩ ↔ v ∈ X ∪ Y := by
    intro v; simp
  let e' : ({ oV' : ObsAssign (rehideDom (D_exp := D_exp)) // AgreeOn (X ∪ Y) oV' oV } ×
      (∀ u : U, D_exp.Dom (Sum.inr u))) ≃
      { o' : ObsAssign D_exp // AgreeOn (X.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        Y.map ⟨Sum.inl, Sum.inl_injective⟩) o' (combineExpObs oV lU0) } :=
    { toFun := fun ⟨⟨oV', ho⟩, lU⟩ => ⟨combineExpObs oV' lU, fun x hx => by
        cases x with
        | inl v => exact ho v ((hXY_mem v).mp hx)
        | inr u => simp at hx⟩
      invFun := fun ⟨o', ho'⟩ =>
        (⟨fun v => o' (Sum.inl v), fun v hv => ho' (Sum.inl v) ((hXY_mem v).mpr hv)⟩,
         fun u => o' (Sum.inr u))
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨o', _⟩ => Subtype.ext (funext fun x => by cases x <;> rfl) }
  rw [show (∑ oV' ∈ Finset.univ.filter (fun o' : ObsAssign (rehideDom (D_exp := D_exp)) => AgreeOn (X ∪ Y) o' oV),
        ∑ lU : (∀ u : U, (rehideExpandedModel N).DomU u),
          (∏ v ∈ Finset.univ \ Y, (rehideExpandedModel N).pV v oV' lU) *
          (∏ u : U, (rehideExpandedModel N).pU u (lU u))) =
      ∑ oV' : { o' : ObsAssign (rehideDom (D_exp := D_exp)) // AgreeOn (X ∪ Y) o' oV },
        ∑ lU : (∀ u : U, D_exp.Dom (Sum.inr u)),
          (∏ v ∈ Finset.univ \ Y, (rehideExpandedModel N).pV v oV'.1 lU) *
          (∏ u : U, (rehideExpandedModel N).pU u (lU u)) from
    Finset.sum_subtype _ (fun _ => by simp) _,
      ← Fintype.sum_prod_type (fun p : { o' : ObsAssign (rehideDom (D_exp := D_exp)) // AgreeOn (X ∪ Y) o' oV } × (∀ u : U, D_exp.Dom (Sum.inr u)) =>
        (∏ v ∈ Finset.univ \ Y, (rehideExpandedModel N).pV v p.1.1 p.2) *
        (∏ u : U, (rehideExpandedModel N).pU u (p.2 u))),
      show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign D_exp =>
          AgreeOn (X.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y.map ⟨Sum.inl, Sum.inl_injective⟩) o'
            (combineExpObs oV lU0)),
        ∏ x ∈ Finset.univ \ Y.map ⟨Sum.inl, Sum.inl_injective⟩, N.pV x o' (fun e => e.elim)) =
      ∑ o' : { o' : ObsAssign D_exp //
          AgreeOn (X.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y.map ⟨Sum.inl, Sum.inl_injective⟩) o'
            (combineExpObs oV lU0) },
        ∏ x ∈ Finset.univ \ Y.map ⟨Sum.inl, Sum.inl_injective⟩, N.pV x o'.1 (fun e => e.elim) from
    Finset.sum_subtype _ (fun _ => by simp) _]
  refine Fintype.sum_equiv e' _ _ (fun ⟨⟨oV', _⟩, lU⟩ => ?_)
  have hSplit : (Finset.univ : Finset (V ⊕ U)) \ Y.map ⟨Sum.inl, Sum.inl_injective⟩ =
      (Finset.univ \ Y).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp
  have hDisjS : Disjoint ((Finset.univ \ Y).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
  dsimp only [e']
  rw [hSplit, Finset.prod_union hDisjS, Finset.prod_map, Finset.prod_map]
  congr 1
  apply Finset.prod_congr rfl; intro u _
  dsimp only [rehideExpandedModel, Function.Embedding.coeFn_mk]
  apply N.pV_local (Sum.inr u) _ _ (fun e => e.elim) (fun e => e.elim)
  · simp [combineExpObs]
  · intro w hw; cases w <;> simp [expandedDAG] at hw
  · intro e; exact e.elim

private lemma rehideExpandedModel_isPositive {G : SemiMarkovianGraph V U}
    {D_exp : ObsDomain (V ⊕ U)} {N : CausalModel (expandedDAG G) D_exp}
    (hpos : N.IsPositive) : (rehideExpandedModel N).IsPositive := by
  intro oV
  let lU0 : ∀ u : U, D_exp.Dom (Sum.inr u) := fun u => Classical.arbitrary _
  have h1 : (rehideExpandedModel N).Pobs oV = (rehideExpandedModel N).QXY Finset.univ ∅ oV := by
    rw [(rehideExpandedModel N).QXY_eq_sumOver, Finset.union_empty, Finset.sdiff_self,
        CausalModel.sumOver_empty, Finset.sdiff_empty]; rfl
  rw [h1, rehideExpandedModel_QXY N Finset.univ ∅ oV lU0]
  unfold CausalModel.QXY
  apply Finset.sum_pos
  · intro o' _; rw [Finset.map_empty, Finset.sdiff_empty]; exact hpos o'
  · refine ⟨combineExpObs oV lU0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩

/-! #### 4c. Möbius Connected-Block Excess & Row-Normalized Signed DAG Realization -/

/-- All partitions of `P : Finset V` into pairwise-disjoint single c-components (`G.IsSingleCComp`). -/
private noncomputable def connParts (G : SemiMarkovianGraph V U) (P : Finset V) :
    Finset (Finset (Finset V)) :=
  P.powerset.powerset.filter (fun Ps =>
    (∀ B ∈ Ps, B ⊆ P ∧ G.IsSingleCComp B) ∧
    Ps.biUnion id = P ∧
    ∀ B₁ ∈ Ps, ∀ B₂ ∈ Ps, B₁ ≠ B₂ → Disjoint B₁ B₂)

private lemma mem_connParts_card_lt {G : SemiMarkovianGraph V U} {K : Finset V}
    {Ps : Finset (Finset V)} (hPs : Ps ∈ (connParts G K).erase {K}) {B : Finset V} (hB : B ∈ Ps) :
    B.card < K.card := by
  have hne : Ps ≠ {K} := (Finset.mem_erase.mp hPs).1
  have hspec := (Finset.mem_filter.mp (Finset.mem_erase.mp hPs).2).2
  have hBK : B ⊆ K := (hspec.1 B hB).1
  have hBneK : B ≠ K := by
    intro hEq; subst hEq
    apply hne
    ext B'
    simp only [Finset.mem_singleton]
    constructor
    · intro hB'
      by_contra hne'
      have hdisj := hspec.2.2 B' hB' B hB hne'
      rcases (hspec.1 B' hB').2.1 with ⟨v, hv⟩
      exact Finset.disjoint_left.mp hdisj hv ((hspec.1 B' hB').1 hv)
    · rintro rfl; exact hB
  exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hBK, hBneK⟩)

/-- Möbius-inverted connected-block excess `mobiusDelta M K o` defined by strong recursion on `K.card`. -/
private noncomputable def mobiusDelta {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (K : Finset V) (o : ObsAssign D) : ℝ :=
  if G.IsSingleCComp K then
    M.q K o -
    ∑ Ps ∈ ((connParts G K).erase {K}).attach,
      ∏ B ∈ Ps.1.attach, mobiusDelta M B.1 o
  else 0
termination_by K.card
decreasing_by exact mem_connParts_card_lt Ps.2 B.2

private lemma mobiusDelta_unfold {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (K : Finset V) (o : ObsAssign D) :
    mobiusDelta M K o =
      if G.IsSingleCComp K then
        M.q K o - ∑ Ps ∈ (connParts G K).erase {K}, ∏ B ∈ Ps, mobiusDelta M B o
      else 0 := by
  rw [mobiusDelta]
  split_ifs
  · congr 1
    rw [← Finset.sum_attach ((connParts G K).erase {K}) (fun Ps => ∏ B ∈ Ps, mobiusDelta M B o)]
    apply Finset.sum_congr rfl; intro Ps _
    rw [← Finset.prod_attach Ps.1 (fun B => mobiusDelta M B o)]
  · rfl

private lemma mobiusDelta_singleton {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (v : V) (o : ObsAssign D) :
    mobiusDelta M {v} o = M.q {v} o := by
  have hS : G.IsSingleCComp ({v} : Finset V) :=
    ⟨⟨v, Finset.mem_singleton_self v⟩, fun x hx y hy => by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact G.mem_ccompOf_self (Finset.mem_singleton_self v)⟩
  rw [mobiusDelta_unfold, ite_eq_left hS]
  have hempty : (connParts G {v}).erase {{v}} = ∅ := by
    ext Ps
    simp only [Finset.mem_erase, connParts, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hne _ h1 h2 _
    apply hne
    ext B; simp only [Finset.mem_singleton]
    constructor
    · intro hB
      have hsub := (h1 B hB).1
      have hneB := (h1 B hB).2.1
      rcases Finset.subset_singleton_iff.mp hsub with rfl | hEq
      · exact absurd hneB (by simp)
      · exact hEq
    · rintro rfl
      have hv : v ∈ Ps.biUnion id := by rw [h2]; exact Finset.mem_singleton_self v
      rcases Finset.mem_biUnion.mp hv with ⟨B, hB, hvB⟩
      have hsub := (h1 B hB).1
      have hEq : B = {v} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hvB)
      exact hEq ▸ hB
  rw [hempty, Finset.sum_empty, sub_zero]

/-- Fundamental Möbius summation identity: for EVERY scope `P ⊆ V`,
`∑ Ps ∈ connParts G P, ∏ B ∈ Ps, mobiusDelta M B o = M.q P o`! -/
private lemma sum_connParts_mobiusDelta {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (P : Finset V) (o : ObsAssign D) :
    ∑ Ps ∈ connParts G P, ∏ B ∈ Ps, mobiusDelta M B o = M.q P o := by
  -- First prove for single c-components `K`: immediate from `mobiusDelta_unfold`!
  have hsingle : ∀ K : Finset V, G.IsSingleCComp K →
      ∑ Ps ∈ connParts G K, ∏ B ∈ Ps, mobiusDelta M B o = M.q K o := by
    intro K hK
    have hmem : ({K} : Finset (Finset V)) ∈ connParts G K := by
      simp only [connParts, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun B hB => by rw [Finset.mem_singleton.mp hB]; exact Finset.mem_powerset.mpr Finset.Subset.rfl,
        fun B hB => by rw [Finset.mem_singleton.mp hB]; exact ⟨Finset.Subset.rfl, hK⟩,
        by simp, fun B₁ h1 B₂ h2 hne => by
          rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact absurd rfl hne⟩
    rw [← Finset.add_sum_erase _ _ hmem, Finset.prod_singleton, mobiusDelta_unfold, ite_eq_left hK]
    ring
  -- For general `P`: every connected `B ⊆ P` lies in a unique `C ∈ G.ccomps P`, so `connParts G P`
  -- factors as the product of `connParts G C` across `C ∈ G.ccomps P`!
  rw [M.districtFactor P o]
  have hfac : ∀ C ∈ G.ccomps P, M.q C o =
      ∑ Ps : {Ps : Finset (Finset V) // Ps ∈ connParts G C}, ∏ B ∈ Ps.1, mobiusDelta M B o := by
    intro C hC
    rw [← hsingle C (G.ccomps_isSingleCComp hC)]
    exact (Finset.sum_attach (connParts G C) (fun Ps => ∏ B ∈ Ps, mobiusDelta M B o)).symm
  rw [Finset.prod_congr rfl hfac, ← Finset.prod_coe_sort (G.ccomps P), Fintype.prod_sum]
  -- Bijection between `∀ C : G.ccomps P, {Ps // Ps ∈ connParts G C.1}` and `connParts G P`!
  have hsub_in_cc : ∀ {B : Finset V}, B ⊆ P → G.IsSingleCComp B →
      ∃ C ∈ G.ccomps P, B ⊆ C := by
    intro B hBP hB
    rcases hB.1 with ⟨v₀, hv₀⟩
    refine ⟨G.ccompOf P v₀, Finset.mem_image.mpr ⟨v₀, hBP hv₀, rfl⟩, fun v hv => ?_⟩
    exact G.mem_ccompOf_iff.mpr ⟨hBP hv₀,
      Relation.ReflTransGen.mono (fun a b hab => ⟨hBP hab.1, hBP hab.2.1, hab.2.2⟩) _ _
        (G.mem_ccompOf_iff.mp (hB.2 v₀ hv₀ v hv)).2⟩
  symm
  refine Finset.sum_bij
    (fun f _ => Finset.univ.biUnion (fun C : ↥(G.ccomps P) => (f C).1)) ?_ ?_ ?_ ?_
  · intro f _
    simp only [connParts, Finset.mem_filter, Finset.mem_powerset]
    have hspecC : ∀ C : ↥(G.ccomps P), (∀ B ∈ (f C).1, B ⊆ C.1 ∧ G.IsSingleCComp B) ∧
        (f C).1.biUnion id = C.1 ∧
        ∀ B₁ ∈ (f C).1, ∀ B₂ ∈ (f C).1, B₁ ≠ B₂ → Disjoint B₁ B₂ :=
      fun C => (Finset.mem_filter.mp (f C).2).2
    refine ⟨fun B hB => ?_, fun B hB => ?_, ?_, ?_⟩
    · rcases Finset.mem_biUnion.mp hB with ⟨C, _, hBC⟩
      exact Finset.mem_powerset.mpr (((hspecC C).1 B hBC).1.trans (G.ccomps_subset C.2))
    · rcases Finset.mem_biUnion.mp hB with ⟨C, _, hBC⟩
      exact ⟨((hspecC C).1 B hBC).1.trans (G.ccomps_subset C.2), ((hspecC C).1 B hBC).2⟩
    · ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨B, ⟨C, hBC⟩, hvB⟩
        exact G.ccomps_subset C.2 (((hspecC C).1 B hBC).1 hvB)
      · intro hvP
        have hCv : G.ccompOf P v ∈ G.ccomps P := Finset.mem_image.mpr ⟨v, hvP, rfl⟩
        have hvC : v ∈ (f ⟨G.ccompOf P v, hCv⟩).1.biUnion id := by
          rw [(hspecC ⟨G.ccompOf P v, hCv⟩).2.1]; exact G.mem_ccompOf_self hvP
        rcases Finset.mem_biUnion.mp hvC with ⟨B, hB, hvB⟩
        exact ⟨B, ⟨⟨G.ccompOf P v, hCv⟩, hB⟩, hvB⟩
    · intro B₁ h1 B₂ h2 hne
      rcases Finset.mem_biUnion.mp h1 with ⟨C₁, _, hB1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨C₂, _, hB2⟩
      by_cases hCeq : C₁ = C₂
      · subst hCeq; exact (hspecC C₁).2.2 B₁ hB1 B₂ hB2 hne
      · exact Disjoint.mono ((hspecC C₁).1 B₁ hB1).1 ((hspecC C₂).1 B₂ hB2).1
          (G.ccomps_pairwiseDisjoint P C₁.2 C₂.2 (fun e => hCeq (Subtype.ext e)))
  · intro f₁ _ f₂ _ heq
    funext C; apply Subtype.ext; ext B
    have hspec1 := (Finset.mem_filter.mp (f₁ C).2).2
    have hspec2 := (Finset.mem_filter.mp (f₂ C).2).2
    constructor
    · intro hB1
      have hmem : B ∈ Finset.univ.biUnion (fun C' : ↥(G.ccomps P) => (f₂ C').1) :=
        heq ▸ Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hB1⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨C', _, hB2⟩
      have hCeq : C = C' := by
        by_contra hne
        rcases (hspec1.1 B hB1).2.1 with ⟨v, hv⟩
        exact Finset.disjoint_left.mp (G.ccomps_pairwiseDisjoint P C.2 C'.2 (fun e => hne (Subtype.ext e)))
          ((hspec1.1 B hB1).1 hv) (((Finset.mem_filter.mp (f₂ C').2).2.1 B hB2).1 hv)
      exact hCeq ▸ hB2
    · intro hB2
      have hmem : B ∈ Finset.univ.biUnion (fun C' : ↥(G.ccomps P) => (f₁ C').1) :=
        heq.symm ▸ Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ C, hB2⟩
      rcases Finset.mem_biUnion.mp hmem with ⟨C', _, hB1⟩
      have hCeq : C = C' := by
        by_contra hne
        rcases (hspec2.1 B hB2).2.1 with ⟨v, hv⟩
        exact Finset.disjoint_left.mp (G.ccomps_pairwiseDisjoint P C.2 C'.2 (fun e => hne (Subtype.ext e)))
          ((hspec2.1 B hB2).1 hv) (((Finset.mem_filter.mp (f₁ C').2).2.1 B hB1).1 hv)
      exact hCeq ▸ hB1
  · intro Ps hPs
    have hspec := (Finset.mem_filter.mp hPs).2
    let f : ∀ C : ↥(G.ccomps P), {Ps' : Finset (Finset V) // Ps' ∈ connParts G C.1} := fun C =>
      ⟨Ps.filter (fun B => B ⊆ C.1), by
        simp only [connParts, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun B hB => Finset.mem_powerset.mpr (Finset.mem_filter.mp hB).2,
          fun B hB => ⟨hB.2, (hspec.1 B hB.1).2⟩,
          ?_, fun B₁ h1 B₂ h2 hne =>
            hspec.2.2 B₁ h1.1 B₂ h2.1 hne⟩
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
        constructor
        · rintro ⟨B, ⟨_, hBC⟩, hvB⟩; exact hBC hvB
        · intro hvC
          have hvP : v ∈ Ps.biUnion id := by rw [hspec.2.1]; exact G.ccomps_subset C.2 hvC
          rcases Finset.mem_biUnion.mp hvP with ⟨B, hB, hvB⟩
          rcases hsub_in_cc (hspec.1 B hB).1 (hspec.1 B hB).2 with ⟨C', hC', hBC'⟩
          have hEq : C' = C.1 := by
            by_contra hne
            exact Finset.disjoint_left.mp (G.ccomps_pairwiseDisjoint P hC' C.2 hne) (hBC' hvB) hvC
          exact ⟨B, ⟨hB, hEq ▸ hBC'⟩, hvB⟩⟩
    refine ⟨f, Finset.mem_univ f, ?_⟩
    ext B; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter]
    constructor
    · rintro ⟨_, hB, _⟩; exact hB
    · intro hB
      rcases hsub_in_cc (hspec.1 B hB).1 (hspec.1 B hB).2 with ⟨C, hC, hBC⟩
      exact ⟨⟨C, hC⟩, hB, hBC⟩
  · intro f _
    rw [Finset.prod_biUnion]
    intro C₁ _ C₂ _ hne
    change Disjoint (f C₁).1 (f C₂).1
    rw [Finset.disjoint_left]; intro B hB1 hB2
    have hspec1 := (Finset.mem_filter.mp (f C₁).2).2
    have hspec2 := (Finset.mem_filter.mp (f C₂).2).2
    rcases (hspec1.1 B hB1).2.1 with ⟨v, hv⟩
    exact Finset.disjoint_left.mp (G.ccomps_pairwiseDisjoint P C₁.2 C₂.2 (fun e => hne (Subtype.ext e)))
      ((hspec1.1 B hB1).1 hv) ((hspec2.1 B hB2).1 hv)

private lemma mobiusDelta_local {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) :
    ∀ n (K : Finset V), K.card ≤ n → ∀ o₁ o₂, AgreeOn (K ∪ paOut G K) o₁ o₂ →
      mobiusDelta M K o₁ = mobiusDelta M K o₂ := by
  intro n
  induction n with
  | zero =>
    intro K hK o₁ o₂ _
    have h0 : K = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hK)
    subst h0
    have hnot : ¬ G.IsSingleCComp (∅ : Finset V) := fun h => by simpa using h.1
    rw [mobiusDelta_unfold, mobiusDelta_unfold, ite_eq_right hnot, ite_eq_right hnot]
  | succ m ih =>
    intro K hK o₁ o₂ hag
    rw [mobiusDelta_unfold, mobiusDelta_unfold]
    by_cases hsingle : G.IsSingleCComp K
    · rw [ite_eq_left hsingle, ite_eq_left hsingle]
      have hq : M.q K o₁ = M.q K o₂ := by
        apply hLoc K o₁ o₂
        intro v hv
        apply hag v
        rcases Finset.mem_union.mp hv with hvK | hpa
        · exact Finset.mem_union_left _ hvK
        · by_cases hvK : v ∈ K
          · exact Finset.mem_union_left _ hvK
          · obtain ⟨_, w, hwK, hdir⟩ := Finset.mem_filter.mp hpa
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvK, w, hwK, hdir⟩)
      rw [hq]; congr 1
      apply Finset.sum_congr rfl; intro Ps hPs
      apply Finset.prod_congr rfl; intro B hB
      have hlt := mem_connParts_card_lt hPs hB
      have hBK : B ⊆ K := ((Finset.mem_filter.mp (Finset.mem_erase.mp hPs).2).2.1 B hB).1
      apply ih B (by omega) o₁ o₂
      intro v hv
      apply hag v
      rcases Finset.mem_union.mp hv with hvB | hvPaB
      · exact Finset.mem_union_left _ (hBK hvB)
      · by_cases hvK : v ∈ K
        · exact Finset.mem_union_left _ hvK
        · obtain ⟨_, _, w, hwB, hdir⟩ := Finset.mem_filter.mp hvPaB
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvK, w, hBK hwB, hdir⟩)
    · rw [ite_eq_right hsingle, ite_eq_right hsingle]

private lemma mobiusDelta_sink_sum_zero {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) :
    ∀ n (K : Finset V), K.card ≤ n → G.IsSingleCComp K → 2 ≤ K.card →
      ∀ s ∈ K, (∀ w ∈ K, ¬ G.dir s w) →
      ∀ o : ObsAssign D, ∑ x : D.Dom s, mobiusDelta M K (Function.update o s x) = 0 := by
  intro n
  induction n with
  | zero => intro K hK _ h2; omega
  | succ m ih =>
    intro K hK hsingle h2 s hsK hsink o
    have hstep : ∀ x : D.Dom s, mobiusDelta M K (Function.update o s x) =
        M.q K (Function.update o s x) -
        ∑ Ps ∈ (connParts G K).erase {K}, ∏ B ∈ Ps, mobiusDelta M B (Function.update o s x) :=
      fun x => by rw [mobiusDelta_unfold, ite_eq_left hsingle]
    simp_rw [hstep, Finset.sum_sub_distrib]
    -- First sum: `∑ x, M.q K (update o s x) = M.q (K.erase s) o` (since `s` is a sink of `K`)!
    have hanc_er : G.ancIn K (K.erase s) = K.erase s := by
      apply Finset.Subset.antisymm _ (G.subset_ancIn (Finset.erase_subset s K))
      intro v hv
      rcases G.mem_ancIn_iff.mp hv with ⟨w, hw, hvK, hp⟩
      have hwEr : w ∈ K.erase s := (Finset.mem_inter.mp hw).1
      by_cases hvs : v = s
      · subst hvs
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨_, h1, _⟩
        · exact absurd rfl (Finset.mem_erase.mp hwEr).1
        · exact absurd h1.2.2 (hsink _ h1.2.1)
      · exact Finset.mem_erase.mpr ⟨hvs, hvK⟩
    have hfirst : (∑ x : D.Dom s, M.q K (Function.update o s x)) = M.q (K.erase s) o := by
      have hm := M.ancMarginal (Finset.erase_subset s K) hanc_er o
      have hsd : K \ K.erase s = {s} := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        by_cases hvs : v = s <;> simp [hvs, hsK]
      rw [hsd, show ({s} : Finset V) = insert s ∅ from rfl, sumOverSet_insert (by simp)] at hm
      simp_rw [sumOverSet_empty] at hm
      exact hm
    rw [hfirst, Finset.sum_comm]
    -- Split `(connParts G K).erase {K}` into those containing `{s}` vs not!
    rw [← Finset.sum_filter_add_sum_filter_not ((connParts G K).erase {K}) (fun Ps => ({s} : Finset V) ∈ Ps)]
    -- Part A: partitions NOT containing `{s}` have a block `B_s ∋ s` with `2 ≤ B_s.card < K.card`, so IH kills them!
    have hPartB : ∑ Ps ∈ ((connParts G K).erase {K}).filter (fun Ps => ({s} : Finset V) ∉ Ps),
        ∑ x : D.Dom s, ∏ B ∈ Ps, mobiusDelta M B (Function.update o s x) = 0 := by
      apply Finset.sum_eq_zero; intro Ps hPs
      have hPs_er := (Finset.mem_filter.mp hPs).1
      have hnot_s := (Finset.mem_filter.mp hPs).2
      have hspec := (Finset.mem_filter.mp (Finset.mem_erase.mp hPs_er).2).2
      have hsU : s ∈ Ps.biUnion id := by rw [hspec.2.1]; exact hsK
      rcases Finset.mem_biUnion.mp hsU with ⟨Bs, hBs, hsBs⟩
      have hBs_ge2 : 2 ≤ Bs.card := by
        have hne1 : Bs ≠ {s} := fun e => hnot_s (e ▸ hBs)
        have hpos : 1 ≤ Bs.card := Finset.card_pos.mpr ⟨s, hsBs⟩
        have hne_card : Bs.card ≠ 1 := fun h1 => by
          rcases Finset.card_eq_one.mp h1 with ⟨y, rfl⟩
          exact hne1 (by simp [Finset.mem_singleton.mp hsBs])
        omega
      have hBs_lt : Bs.card < K.card := mem_connParts_card_lt hPs_er hBs
      have hother_indep : ∀ B ∈ Ps.erase Bs, ∀ x : D.Dom s,
          mobiusDelta M B (Function.update o s x) = mobiusDelta M B o := by
        intro B hB x
        apply mobiusDelta_local M hLoc B.card B (le_refl _) _ _
        intro v hv
        have hvs : v ≠ s := by
          intro h; subst v
          rcases Finset.mem_union.mp hv with hvB | hvPa
          · exact Finset.disjoint_left.mp (hspec.2.2 B (Finset.mem_erase.mp hB).2 Bs hBs (Finset.mem_erase.mp hB).1) hvB hsBs
          · obtain ⟨_, _, w, hwB, hdir⟩ := Finset.mem_filter.mp hvPa
            exact hsink w ((hspec.1 B (Finset.mem_erase.mp hB).2).1 hwB) hdir
        rw [Function.update_of_ne hvs]
      have hfact : ∀ x : D.Dom s, (∏ B ∈ Ps, mobiusDelta M B (Function.update o s x)) =
          mobiusDelta M Bs (Function.update o s x) * ∏ B ∈ Ps.erase Bs, mobiusDelta M B o := by
        intro x
        rw [← Finset.mul_prod_erase Ps _ hBs]
        congr 1
        exact Finset.prod_congr rfl (fun B hB => hother_indep B hB x)
      simp_rw [hfact, ← Finset.sum_mul]
      rw [ih Bs (by omega) (hspec.1 Bs hBs).2 hBs_ge2 s hsBs
        (fun w hw => hsink w ((hspec.1 Bs hBs).1 hw)) o, zero_mul]
    rw [hPartB, add_zero]
    -- Part B: partitions containing `{s}` biject with `connParts G (K.erase s)`!
    have hPartA : (∑ Ps ∈ ((connParts G K).erase {K}).filter (fun Ps => ({s} : Finset V) ∈ Ps),
        ∑ x : D.Dom s, ∏ B ∈ Ps, mobiusDelta M B (Function.update o s x)) =
        ∑ Ps' ∈ connParts G (K.erase s), ∏ B ∈ Ps', mobiusDelta M B o := by
      have hsum_s : (∑ x : D.Dom s, M.q {s} (Function.update o s x)) = 1 := by
        have hanc0 : G.ancIn {s} ∅ = ∅ := by ext v; simp [SemiMarkovianGraph.mem_ancIn_iff]
        have hm := M.ancMarginal (Finset.empty_subset {s}) hanc0 o
        rw [Finset.sdiff_empty] at hm
        have h1 : sumOverSet {s} (M.q {s}) o = ∑ x : D.Dom s, M.q {s} (Function.update o s x) := by
          conv_lhs => arg 1; rw [show ({s} : Finset V) = insert s ∅ from rfl]
          rw [sumOverSet_insert (by simp)]; simp_rw [sumOverSet_empty]
        rw [h1] at hm
        have hq0 : M.q ∅ o = 1 := by
          have := M.districtFactor ∅ o
          have hc0 : G.ccomps ∅ = ∅ := by ext C; simp [SemiMarkovianGraph.ccomps]
          rw [hc0, Finset.prod_empty] at this; exact this
        rw [hm, hq0]
      refine Finset.sum_bij (fun Ps _ => Ps.erase {s}) ?_ ?_ ?_ ?_
      · intro Ps hPs
        have hPs_er := (Finset.mem_filter.mp hPs).1
        have hs_mem := (Finset.mem_filter.mp hPs).2
        have hspec := (Finset.mem_filter.mp (Finset.mem_erase.mp hPs_er).2).2
        simp only [connParts, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun B hB => Finset.mem_powerset.mpr ?_, fun B hB => ⟨?_, (hspec.1 B (Finset.mem_erase.mp hB).2).2⟩, ?_, ?_⟩
        · intro v hv
          have hvK := (hspec.1 B (Finset.mem_erase.mp hB).2).1 hv
          have hvs : v ≠ s := fun e => Finset.disjoint_left.mp
            (hspec.2.2 B (Finset.mem_erase.mp hB).2 {s} hs_mem (Finset.mem_erase.mp hB).1)
            hv (e ▸ Finset.mem_singleton_self s)
          exact Finset.mem_erase.mpr ⟨hvs, hvK⟩
        · intro v hv
          have hvK := (hspec.1 B (Finset.mem_erase.mp hB).2).1 hv
          have hvs : v ≠ s := fun e => Finset.disjoint_left.mp
            (hspec.2.2 B (Finset.mem_erase.mp hB).2 {s} hs_mem (Finset.mem_erase.mp hB).1)
            hv (e ▸ Finset.mem_singleton_self s)
          exact Finset.mem_erase.mpr ⟨hvs, hvK⟩
        · ext v; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq]
          constructor
          · rintro ⟨B, ⟨hBne, hB⟩, hvB⟩
            have hvs : v ≠ s := fun e => Finset.disjoint_left.mp
              (hspec.2.2 B hB {s} hs_mem hBne) hvB (e ▸ Finset.mem_singleton_self s)
            exact ⟨hvs, (hspec.1 B hB).1 hvB⟩
          · rintro ⟨hvs, hvK⟩
            have hvU : v ∈ Ps.biUnion id := by rw [hspec.2.1]; exact hvK
            rcases Finset.mem_biUnion.mp hvU with ⟨B, hB, hvB⟩
            have hBne : B ≠ {s} := fun e => hvs (Finset.mem_singleton.mp (e ▸ hvB))
            exact ⟨B, ⟨hBne, hB⟩, hvB⟩
        · intro B₁ h1 B₂ h2 hne
          exact hspec.2.2 B₁ (Finset.mem_erase.mp h1).2 B₂ (Finset.mem_erase.mp h2).2 hne
      · intro Ps₁ h1 Ps₂ h2 heq
        have hs1 := (Finset.mem_filter.mp h1).2
        have hs2 := (Finset.mem_filter.mp h2).2
        rw [← Finset.insert_erase hs1, ← Finset.insert_erase hs2, heq]
      · intro Ps' hPs'
        have hspec := (Finset.mem_filter.mp hPs').2
        have hs_not : ({s} : Finset V) ∉ Ps' := fun h =>
          (Finset.mem_erase.mp ((hspec.1 {s} h).1 (Finset.mem_singleton_self s))).1 rfl
        have hS1 : G.IsSingleCComp ({s} : Finset V) :=
          ⟨⟨s, Finset.mem_singleton_self s⟩, fun x hx y hy => by
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact G.mem_ccompOf_self (Finset.mem_singleton_self s)⟩
        have hne_K : insert {s} Ps' ≠ {K} := by
          intro hEq
          have hmem : ({s} : Finset V) ∈ ({K} : Finset (Finset V)) := hEq ▸ Finset.mem_insert_self _ _
          have hcard1 : K.card = 1 := by rw [← Finset.mem_singleton.mp hmem]; simp
          omega
        refine ⟨insert {s} Ps', Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne_K, ?_⟩, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert hs_not⟩
        simp only [connParts, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun B hB => Finset.mem_powerset.mpr ?_, fun B hB => ?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact Finset.singleton_subset_iff.mpr hsK
          · exact (hspec.1 B hB').1.trans (Finset.erase_subset s K)
        · rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact ⟨Finset.singleton_subset_iff.mpr hsK, hS1⟩
          · exact ⟨(hspec.1 B hB').1.trans (Finset.erase_subset s K), (hspec.1 B hB').2⟩
        · rw [Finset.biUnion_insert, id_eq, hspec.2.1]; ext v
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hvs : v = s <;> simp [hvs, hsK]
        · intro B₁ h1 B₂ h2 hne
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · rw [Finset.disjoint_singleton_left]; intro hs2
            exact (Finset.mem_erase.mp ((hspec.1 B₂ h2').1 hs2)).1 rfl
          · rw [Finset.disjoint_singleton_right]; intro hs1
            exact (Finset.mem_erase.mp ((hspec.1 B₁ h1').1 hs1)).1 rfl
          · exact hspec.2.2 B₁ h1' B₂ h2' hne
      · intro Ps hPs
        have hPs_er := (Finset.mem_filter.mp hPs).1
        have hs_mem := (Finset.mem_filter.mp hPs).2
        have hspec := (Finset.mem_filter.mp (Finset.mem_erase.mp hPs_er).2).2
        have hother_indep : ∀ B ∈ Ps.erase {s}, ∀ x : D.Dom s,
            mobiusDelta M B (Function.update o s x) = mobiusDelta M B o := by
          intro B hB x
          apply mobiusDelta_local M hLoc B.card B (le_refl _) _ _
          intro v hv
          have hvs : v ≠ s := by
            intro h; subst v
            rcases Finset.mem_union.mp hv with hvB | hvPa
            · exact Finset.disjoint_left.mp (hspec.2.2 B (Finset.mem_erase.mp hB).2 {s} hs_mem (Finset.mem_erase.mp hB).1)
                hvB (Finset.mem_singleton_self s)
            · obtain ⟨_, _, w, hwB, hdir⟩ := Finset.mem_filter.mp hvPa
              exact hsink w ((hspec.1 B (Finset.mem_erase.mp hB).2).1 hwB) hdir
          rw [Function.update_of_ne hvs]
        have hfact : ∀ x : D.Dom s, (∏ B ∈ Ps, mobiusDelta M B (Function.update o s x)) =
            M.q {s} (Function.update o s x) * ∏ B ∈ Ps.erase {s}, mobiusDelta M B o := by
          intro x
          rw [← Finset.mul_prod_erase Ps _ hs_mem, mobiusDelta_singleton]
          congr 1
          exact Finset.prod_congr rfl (fun B hB => hother_indep B hB x)
        simp_rw [hfact, ← Finset.sum_mul, hsum_s, one_mul]
    rw [hPartA, sum_connParts_mobiusDelta M (K.erase s) o, sub_self]

/-- Non-singleton connected blocks of `G` (`G.IsSingleCComp K ∧ 2 ≤ K.card`). -/
private abbrev ConnBlock (G : SemiMarkovianGraph V U) :=
  {K : Finset V // G.IsSingleCComp K ∧ 2 ≤ K.card}

/-- Assignment on `K ∪ paOut G K` for a connected block `K`. -/
private abbrev BlockAssign (G : SemiMarkovianGraph V U) (D : ObsDomain V) (K : ConnBlock G) :=
  ∀ v : {v : V // v ∈ K.1 ∪ paOut G K.1}, D.Dom v.1

/-- Index of a rank-1 term `(K, a)` in the Möbius expansion. -/
private abbrev BlockTerm (G : SemiMarkovianGraph V U) (D : ObsDomain V) :=
  Σ K : ConnBlock G, BlockAssign G D K

/-- Domain for the expanded Markovian DAG `expandedDAG G`:
`Sum.inl v` carries `D.Dom v`; `Sum.inr u` carries one `Bool` bit per `r : BlockTerm G D` with
`u ∈ G.uIn r.1.1`. -/
private noncomputable def expDom (G : SemiMarkovianGraph V U) (D : ObsDomain V) :
    ObsDomain (V ⊕ U) where
  Dom x := match x with
    | Sum.inl v => D.Dom v
    | Sum.inr u => {r : BlockTerm G D // u ∈ G.uIn r.1.1} → Bool
  fin x := match x with
    | Sum.inl v => D.fin v
    | Sum.inr _ => let _ := D.fin; inferInstance
  dec x := match x with
    | Sum.inl v => D.dec v
    | Sum.inr _ => let _ := D.dec; let _ := D.fin; inferInstance
  nonempty x := match x with
    | Sum.inl v => D.nonempty v
    | Sum.inr _ => inferInstance

private def projExpV {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (o : ObsAssign (expDom G D)) : ObsAssign D :=
  fun v => o (Sum.inl v)

/-- Multi-term Walsh expectation over `A_U : Finset U` containing all edges touching `P`:
if each `v ∈ P` selects `choice v : Option (BlockTerm G D)` (with `v ∈ r.1.1` whenever
`choice v = some r`), then averaging the product of incident `chi2 (z e r)` over `z` gives `1`
iff for every `r` selected by some `v ∈ P`, ALL of `r.1.1` lies in `P` and selects `some r`,
and `0` otherwise! -/
private lemma exp_walsh_expectation {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {P : Finset V} {A_U : Finset U}
    (hAU : ∀ u : U, (G.uChild₁ u ∈ P ∨ G.uChild₂ u ∈ P) → u ∈ A_U)
    (choice : V → Option (BlockTerm G D))
    (hch_mem : ∀ v ∈ P, ∀ r, choice v = some r → v ∈ r.1.1) :
    (∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      (∏ v ∈ P, match choice v with
        | none => (1 : ℝ)
        | some r => ∏ u : ↥A_U,
            if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) *
      (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool)))) =
    if ∀ r : BlockTerm G D, (∃ v ∈ P, choice v = some r) → ∀ w ∈ r.1.1, w ∈ P ∧ choice w = some r
    then 1 else 0 := by
  let _ := D.fin; let _ := D.dec
  -- Swap product over `v ∈ P` and `u : A_U`, then split by `r : {r // u.1 ∈ G.uIn r.1.1}`!
  have hswap : ∀ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      (∏ v ∈ P, match choice v with
        | none => (1 : ℝ)
        | some r => ∏ u : ↥A_U,
            if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) =
      ∏ u : ↥A_U, ∏ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
        if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
           ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
        then chi2 (z u r) else 1 := by
    intro z
    have hstep1 : (∏ v ∈ P, match choice v with
        | none => (1 : ℝ)
        | some r => ∏ u : ↥A_U,
            if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) =
        ∏ v ∈ P, ∏ u : ↥A_U,
          match choice v with
          | none => (1 : ℝ)
          | some r => if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1 := by
      apply Finset.prod_congr rfl; intro v _
      cases choice v <;> simp
    rw [hstep1, Finset.prod_comm]
    apply Finset.prod_congr rfl; intro u _
    have hne : G.uChild₁ u.1 ≠ G.uChild₂ u.1 := G.uChild_ne u.1
    have hpair : (∏ v ∈ P, match choice v with
        | none => (1 : ℝ)
        | some r => if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) =
        (if G.uChild₁ u.1 ∈ P then match choice (G.uChild₁ u.1) with
          | none => 1 | some r => if h : u.1 ∈ G.uIn r.1.1 then chi2 (z u ⟨r, h⟩) else 1 else 1) *
        (if G.uChild₂ u.1 ∈ P then match choice (G.uChild₂ u.1) with
          | none => 1 | some r => if h : u.1 ∈ G.uIn r.1.1 then chi2 (z u ⟨r, h⟩) else 1 else 1) := by
      have hsub : P.filter (fun v => G.uHasChild u.1 v) =
          ({G.uChild₁ u.1, G.uChild₂ u.1} : Finset V).filter (fun v => v ∈ P) := by
        ext v; simp only [Finset.mem_filter, SemiMarkovianGraph.uHasChild, Finset.mem_insert,
          Finset.mem_singleton, eq_comm]; tauto
      have hflt : (∏ v ∈ P, match choice v with
          | none => (1 : ℝ)
          | some r => if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) =
          ∏ v ∈ P.filter (fun v => G.uHasChild u.1 v), match choice v with
            | none => (1 : ℝ)
            | some r => if h : u.1 ∈ G.uIn r.1.1 then chi2 (z u ⟨r, h⟩) else 1 := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl; intro v _
        cases choice v with
        | none => simp
        | some r => by_cases hch : G.uHasChild u.1 v <;> simp [hch]
      rw [hflt, hsub, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1 : G.uChild₁ u.1 ∈ P <;> by_cases h2 : G.uChild₂ u.1 ∈ P <;> simp [h1, h2, hne]
    rw [hpair]
    -- Compare the 2-factor product with `∏ r : {r // u.1 ∈ G.uIn r.1.1}, ...`!
    by_cases h1 : G.uChild₁ u.1 ∈ P <;> by_cases h2 : G.uChild₂ u.1 ∈ P
    · simp only [h1, h2, true_and, ↓reduceIte]
      cases hc1 : choice (G.uChild₁ u.1) with
      | none =>
        cases hc2 : choice (G.uChild₂ u.1) with
        | none => simp
        | some r2 =>
          simp only [one_mul]
          by_cases hr2 : u.1 ∈ G.uIn r2.1.1
          · rw [dite_eq_left hr2]; symm
            rw [Finset.prod_eq_single ⟨r2, hr2⟩]
            · simp
            · intro r _ hne_r
              have hne1 : r2 ≠ r.1 := fun e => hne_r (Subtype.ext e.symm)
              rw [ite_eq_right (by simp [hne1])]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dite_eq_right hr2]; symm
            apply Finset.prod_eq_one; intro r _
            have hne_r : r2 ≠ r.1 := fun e => hr2 (e ▸ r.2)
            simp [hne_r]
      | some r1 =>
        cases hc2 : choice (G.uChild₂ u.1) with
        | none =>
          simp only [mul_one]
          by_cases hr1 : u.1 ∈ G.uIn r1.1.1
          · rw [dite_eq_left hr1]; symm
            rw [Finset.prod_eq_single ⟨r1, hr1⟩]
            · simp
            · intro r _ hne_r
              have hne1 : r1 ≠ r.1 := fun e => hne_r (Subtype.ext e.symm)
              rw [ite_eq_right (by simp [hne1])]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dite_eq_right hr1]; symm
            apply Finset.prod_eq_one; intro r _
            have hne_r : r1 ≠ r.1 := fun e => hr1 (e ▸ r.2)
            simp [hne_r]
        | some r2 =>
          dsimp only
          by_cases heq : r1 = r2
          · subst heq
            by_cases hr1 : u.1 ∈ G.uIn r1.1.1
            · rw [dite_eq_left hr1, chi2_sq]; symm
              apply Finset.prod_eq_one; intro r _; rw [ite_eq_right (by tauto)]
            · rw [dite_eq_right hr1, mul_one]; symm
              apply Finset.prod_eq_one; intro r _; rw [ite_eq_right (by tauto)]
          · by_cases hr1 : u.1 ∈ G.uIn r1.1.1 <;> by_cases hr2 : u.1 ∈ G.uIn r2.1.1
            · rw [dite_eq_left hr1, dite_eq_left hr2]; symm
              have hfilt : (∏ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
                  if (some r1 = some r.1) ↔ ¬ (some r2 = some r.1) then chi2 (z u r) else 1) =
                  ∏ r ∈ ({⟨r1, hr1⟩, ⟨r2, hr2⟩} : Finset {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1}), chi2 (z u r) := by
                rw [← Finset.prod_filter]; congr 1; ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Option.some.injEq, Subtype.ext_iff]
                constructor
                · intro h; by_cases h1' : r1 = r.1
                  · exact Or.inl h1'.symm
                  · exact Or.inr (by tauto)
                · rintro (h | h) <;> simp [h, heq, Ne.symm heq]
              rw [hfilt, Finset.prod_pair (fun e => heq (congrArg Subtype.val e))]
            · rw [dite_eq_left hr1, dite_eq_right hr2, mul_one]; symm
              rw [Finset.prod_eq_single ⟨r1, hr1⟩]
              · simp [Ne.symm heq]
              · intro r _ hne_r
                have h2 : r2 ≠ r.1 := fun e => hr2 (e ▸ r.2)
                have h1' : r1 ≠ r.1 := fun e => hne_r (Subtype.ext e.symm)
                simp [h2, h1']
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [dite_eq_right hr1, dite_eq_left hr2, one_mul]; symm
              rw [Finset.prod_eq_single ⟨r2, hr2⟩]
              · simp [heq]
              · intro r _ hne_r
                have h1' : r1 ≠ r.1 := fun e => hr1 (e ▸ r.2)
                have h2' : r2 ≠ r.1 := fun e => hne_r (Subtype.ext e.symm)
                simp [h1', h2']
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [dite_eq_right hr1, dite_eq_right hr2, mul_one]; symm
              apply Finset.prod_eq_one; intro r _
              have h1' : r1 ≠ r.1 := fun e => hr1 (e ▸ r.2)
              have h2' : r2 ≠ r.1 := fun e => hr2 (e ▸ r.2)
              simp [h1', h2']
    · simp only [h1, h2, true_and, false_and, not_false_eq_true, iff_true, ↓reduceIte, mul_one]
      cases hc1 : choice (G.uChild₁ u.1) with
      | none => simp
      | some r1 =>
        dsimp only
        by_cases hr1 : u.1 ∈ G.uIn r1.1.1
        · rw [dite_eq_left hr1]; symm
          rw [Finset.prod_eq_single ⟨r1, hr1⟩]
          · simp
          · intro r _ hne_r
            have h1' : r1 ≠ r.1 := fun e => hne_r (Subtype.ext e.symm)
            rw [ite_eq_right (by simp [h1'])]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hr1]; symm
          apply Finset.prod_eq_one; intro r _
          have hne_r : r1 ≠ r.1 := fun e => hr1 (e ▸ r.2)
          simp [hne_r]
    · simp only [h1, h2, false_and, true_and, false_iff, not_not, ↓reduceIte, one_mul]
      cases hc2 : choice (G.uChild₂ u.1) with
      | none => simp
      | some r2 =>
        dsimp only
        by_cases hr2 : u.1 ∈ G.uIn r2.1.1
        · rw [dite_eq_left hr2]; symm
          rw [Finset.prod_eq_single ⟨r2, hr2⟩]
          · simp
          · intro r _ hne_r
            have h2' : r2 ≠ r.1 := fun e => hne_r (Subtype.ext e.symm)
            rw [ite_eq_right (by simp [h2'])]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dite_eq_right hr2]; symm
          apply Finset.prod_eq_one; intro r _
          have hne_r : r2 ≠ r.1 := fun e => hr2 (e ▸ r.2)
          simp [hne_r]
    · simp only [h1, h2, false_and, not_false_eq_true, false_iff, not_true_eq_false, ↓reduceIte, mul_one]
      exact Finset.prod_const_one.symm
  have hrew_u : ∀ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      (∏ v ∈ P, match choice v with
        | none => (1 : ℝ)
        | some r => ∏ u : ↥A_U,
            if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) *
      (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool))) =
      ∏ u : ↥A_U, ∏ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
        (if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
            ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
         then chi2 (z u r) else 1) * ((1 : ℝ) / 2) := by
    intro z
    rw [hswap z]
    have hcard_u : ∀ u : ↥A_U,
        ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool)) =
        ∏ _r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1}, ((1 : ℝ) / 2) := fun u => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Nat.cast_pow, Nat.cast_ofNat, one_div, one_div, inv_pow]
    simp_rw [hcard_u]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro u _
    rw [← Finset.prod_mul_distrib]
  have hsum_u : (∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      (∏ v ∈ P, match choice v with
        | none => (1 : ℝ)
        | some r => ∏ u : ↥A_U,
            if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) *
      (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool)))) =
      ∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      ∏ u : ↥A_U, ∏ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
        (if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
            ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
         then chi2 (z u r) else 1) * ((1 : ℝ) / 2) :=
    Finset.sum_congr rfl (fun z _ => hrew_u z)
  rw [hsum_u]
  rw [← Fintype.prod_sum (fun (u : ↥A_U) (f : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool) =>
    ∏ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
      (if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
          ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
       then chi2 (f r) else 1) * ((1 : ℝ) / 2))]
  have hfac_u : ∀ u : ↥A_U,
      (∑ f : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool,
        ∏ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
          (if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
              ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
           then chi2 (f r) else 1) * ((1 : ℝ) / 2)) =
      if ∀ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
          (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
          (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
      then 1 else 0 := by
    intro u
    rw [← Fintype.prod_sum (fun (r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1}) (val : Bool) =>
      (if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
          ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
       then chi2 val else 1) * ((1 : ℝ) / 2))]
    have hinner : ∀ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
        (∑ val : Bool,
          (if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
              ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
           then chi2 val else 1) * ((1 : ℝ) / 2)) =
        if (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
           (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
        then 1 else 0 := by
      intro r
      by_cases h : (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
                   (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
      · have hnot : ¬ ((G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
            ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)) := by tauto
        simp only [ite_eq_left h, ite_eq_right hnot, Fintype.sum_bool]; norm_num
      · have hpos : (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
            ¬ (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1) := by tauto
        simp only [ite_eq_right h, ite_eq_left hpos, Fintype.sum_bool, chi2]; norm_num
    simp_rw [hinner]
    by_cases hall : ∀ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
        (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
        (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun r _ => ite_eq_left (hall r))
    · rw [ite_eq_right hall]; rw [Classical.not_forall] at hall; rcases hall with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)
  simp_rw [hfac_u]
  by_cases hcond : ∀ r : BlockTerm G D, (∃ v ∈ P, choice v = some r) → ∀ w ∈ r.1.1, w ∈ P ∧ choice w = some r
  · rw [ite_eq_left hcond]
    apply Finset.prod_eq_one; intro u _
    rw [ite_eq_left]; intro r
    constructor
    · rintro ⟨h1, hc1⟩
      exact hcond r.1 ⟨G.uChild₁ u.1, h1, hc1⟩ (G.uChild₂ u.1) (Finset.mem_filter.mp r.2).2.2
    · rintro ⟨h2, hc2⟩
      exact hcond r.1 ⟨G.uChild₂ u.1, h2, hc2⟩ (G.uChild₁ u.1) (Finset.mem_filter.mp r.2).2.1
  · rw [ite_eq_right hcond]
    have hex_u : ∃ u : ↥A_U, ¬ ∀ r : {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1},
        (G.uChild₁ u.1 ∈ P ∧ choice (G.uChild₁ u.1) = some r.1) ↔
        (G.uChild₂ u.1 ∈ P ∧ choice (G.uChild₂ u.1) = some r.1) := by
      by_contra hall; push Not at hall
      apply hcond
      rintro r ⟨v₀, hv₀P, hv₀c⟩ w hwK
      have hv₀K : v₀ ∈ r.1.1 := hch_mem v₀ hv₀P r hv₀c
      have hconn := G.isConnectedBy_uIn_of_isSingleCComp r.1.2.1 v₀ hv₀K w hwK
      have hprop : ∀ x, Relation.ReflTransGen (G.edgeAdj (G.uIn r.1.1) r.1.1) v₀ x →
          x ∈ P ∧ choice x = some r := by
        intro x hp
        induction hp with
        | refl => exact ⟨hv₀P, hv₀c⟩
        | @tail a b _ hab ih =>
          rcases hab with ⟨_, _, u, huIn, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have huA : u ∈ A_U := hAU u (Or.inl ih.1)
            exact (hall ⟨u, huA⟩ ⟨r, huIn⟩).mp ih
          · have huA : u ∈ A_U := hAU u (Or.inr ih.1)
            exact (hall ⟨u, huA⟩ ⟨r, huIn⟩).mpr ih
      exact hprop w hconn
    rcases hex_u with ⟨u₀, hu₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ u₀) (ite_eq_right hu₀)

set_option maxHeartbeats 800000 in
/-- Construct the exact row-normalized `SignedDAGModel (expandedDAG G) (expDom G D)` realizing
a parent-local `CrossScopeDistrictModel G D` (with `∀ v, 2 ≤ |D.Dom v|`) simultaneously on
**EVERY** scope `P ⊆ V` AND **EVERY** `A_U` containing all edges touching `P`! -/
theorem crossScope_to_rowNorm_signedDAG {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (hCard : ∀ v : V, 2 ≤ Fintype.card (D.Dom v))
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) :
    ∃ T : SignedDAGModel (expandedDAG G) (expDom G D),
      ∀ (P : Finset V) (A_U : Finset U),
        (∀ u : U, (G.uChild₁ u ∈ P ∨ G.uChild₂ u ∈ P) → u ∈ A_U) →
        ∀ o : ObsAssign (expDom G D),
          T.QXY (P.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Finset.univ \ (P.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                            A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o =
          M.q P (projExpV o) := by
  classical
  let _ := D.fin; let _ := D.dec; let _ := D.nonempty
  -- For each `K : ConnBlock G`: pick a designated sink `sK K`, a child `childK K v ∈ K` for each
  -- non-sink `v ∈ K`, and a target `paTgtK K w ∈ K` for each `w ∈ paOut G K`.
  let sK (K : ConnBlock G) : V := Classical.choose (G.exists_sink_of_nonempty K.2.1.1)
  have hsK_mem : ∀ K : ConnBlock G, sK K ∈ K.1 := fun K =>
    (Classical.choose_spec (G.exists_sink_of_nonempty K.2.1.1)).1
  have hsK_sink : ∀ K : ConnBlock G, ∀ w ∈ K.1, ¬ G.dir (sK K) w := fun K =>
    (Classical.choose_spec (G.exists_sink_of_nonempty K.2.1.1)).2
  let isSink (K : ConnBlock G) (v : V) : Prop := ∀ w ∈ K.1, ¬ G.dir v w
  have hex_child : ∀ (K : ConnBlock G) (v : V), ¬ isSink K v → ∃ c ∈ K.1, G.dir v c := by
    intro K v hnot; simp only [isSink, not_forall, not_not] at hnot
    rcases hnot with ⟨c, hc, hdir⟩; exact ⟨c, hc, hdir⟩
  let childK (K : ConnBlock G) (v : {v : V // v ∈ K.1 ∧ ¬ isSink K v}) : V :=
    Classical.choose (hex_child K v.1 v.2.2)
  have hchildK_mem : ∀ K v, childK K v ∈ K.1 := fun K v => (Classical.choose_spec (hex_child K v.1 v.2.2)).1
  have hchildK_dir : ∀ K v, G.dir v.1 (childK K v) := fun K v => (Classical.choose_spec (hex_child K v.1 v.2.2)).2
  have hex_paTgt : ∀ (K : ConnBlock G) (w : {w : V // w ∈ paOut G K.1}), ∃ t ∈ K.1, G.dir w.1 t :=
    fun K w => (Finset.mem_filter.mp w.2).2.2
  let paTgtK (K : ConnBlock G) (w : {w : V // w ∈ paOut G K.1}) : V := Classical.choose (hex_paTgt K w)
  have hpaTgtK_mem : ∀ K w, paTgtK K w ∈ K.1 := fun K w => (Classical.choose_spec (hex_paTgt K w)).1
  have hpaTgtK_dir : ∀ K w, G.dir w.1 (paTgtK K w) := fun K w => (Classical.choose_spec (hex_paTgt K w)).2
  let extendAssign (K : ConnBlock G) (a : BlockAssign G D K) : ObsAssign D := fun v =>
    if hv : v ∈ K.1 ∪ paOut G K.1 then a ⟨v, hv⟩ else Classical.arbitrary (D.Dom v)
  -- Rank-1 factor `hFactor r u o` for `r = ⟨K, a⟩ : BlockTerm G D` and `u ∈ K.1`:
  let hFactor (r : BlockTerm G D) (u : V) (o : ObsAssign D) : ℝ :=
    if hu : u ∈ r.1.1 then
      ((if o u = r.2 ⟨u, Finset.mem_union_left _ hu⟩ then (1 : ℝ) else 0) -
        1 / (Fintype.card (D.Dom u) : ℝ)) *
      (∏ v : {v : V // v ∈ r.1.1 ∧ ¬ isSink r.1 v},
        if childK r.1 v = u then
          if o v.1 = r.2 ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
            (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
          else 0
        else 1) *
      (∏ w : {w : V // w ∈ paOut G r.1.1},
        if paTgtK r.1 w = u then
          if o w.1 = r.2 ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0
        else 1) *
      (if u = sK r.1 then mobiusDelta M r.1.1 (extendAssign r.1 r.2) else 1)
    else 0
  -- **Key identity:** `∑ a : BlockAssign G D K, ∏ u ∈ K.1, hFactor ⟨K, a⟩ u o = mobiusDelta M K.1 o`!
  have hRankOne : ∀ (K : ConnBlock G) (o : ObsAssign D),
      (∑ a : BlockAssign G D K, ∏ u ∈ K.1, hFactor ⟨K, a⟩ u o) = mobiusDelta M K.1 o := by
    intro K o
    -- Simplify `∏ u ∈ K.1, hFactor ⟨K, a⟩ u o` into a clean product over `K ∪ paOut G K`!
    have hprod : ∀ a : BlockAssign G D K,
        (∏ u ∈ K.1, hFactor ⟨K, a⟩ u o) =
        mobiusDelta M K.1 (extendAssign K a) *
        (∏ w : {w : V // w ∈ paOut G K.1},
          if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0) *
        (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
          if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) *
        (∏ v : {v : V // v ∈ K.1 ∧ isSink K v},
          ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
            1 / (Fintype.card (D.Dom v.1) : ℝ))) := by
      intro a
      rw [← Finset.prod_coe_sort K.1]
      have hstep : ∀ u : ↥K.1, hFactor ⟨K, a⟩ u.1 o =
          ((if o u.1 = a ⟨u.1, Finset.mem_union_left _ u.2⟩ then (1 : ℝ) else 0) -
            1 / (Fintype.card (D.Dom u.1) : ℝ)) *
          (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
            if childK K v = u.1 then
              if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
                (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
              else 0
            else 1) *
          (∏ w : {w : V // w ∈ paOut G K.1},
            if paTgtK K w = u.1 then
              if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0
            else 1) *
          (if u.1 = sK K then mobiusDelta M K.1 (extendAssign K a) else 1) := fun u => by
        dsimp only [hFactor]; rw [dite_eq_left u.2]
      simp_rw [hstep, Finset.prod_mul_distrib]
      -- Collapse the 3 `prod_comm` products!
      have hc1 : (∏ u : ↥K.1, ∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
          if childK K v = u.1 then
            if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
              (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
            else 0
          else 1) =
          ∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
            if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
              (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
            else 0 := by
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl; intro v _
        rw [Finset.prod_eq_single ⟨childK K v, hchildK_mem K v⟩]
        · simp
        · intro u _ hne; rw [ite_eq_right (fun e => hne (Subtype.ext e.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc2 : (∏ u : ↥K.1, ∏ w : {w : V // w ∈ paOut G K.1},
          if paTgtK K w = u.1 then
            if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0
          else 1) =
          ∏ w : {w : V // w ∈ paOut G K.1},
            if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0 := by
        rw [Finset.prod_comm]
        apply Finset.prod_congr rfl; intro w _
        rw [Finset.prod_eq_single ⟨paTgtK K w, hpaTgtK_mem K w⟩]
        · simp
        · intro u _ hne; rw [ite_eq_right (fun e => hne (Subtype.ext e.symm))]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc3 : (∏ u : ↥K.1, if u.1 = sK K then mobiusDelta M K.1 (extendAssign K a) else 1) =
          mobiusDelta M K.1 (extendAssign K a) := by
        rw [Finset.prod_eq_single ⟨sK K, hsK_mem K⟩]
        · simp
        · intro u _ hne; rw [ite_eq_right (fun e => hne (Subtype.ext e))]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Split `∏ u : K.1, (δ - 1/d)` into sinks and non-sinks, and combine non-sinks with `hc1`!
      have hsplit_u : (∏ u : ↥K.1,
          ((if o u.1 = a ⟨u.1, Finset.mem_union_left _ u.2⟩ then (1 : ℝ) else 0) -
            1 / (Fintype.card (D.Dom u.1) : ℝ))) =
          (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
            ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
              1 / (Fintype.card (D.Dom v.1) : ℝ))) *
          (∏ v : {v : V // v ∈ K.1 ∧ isSink K v},
            ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
              1 / (Fintype.card (D.Dom v.1) : ℝ))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : ↥K.1 => ¬ isSink K u.1)]
        congr 1
        · refine Finset.prod_bij (fun u hu => ⟨u.1, u.2, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Subtype.ext (show a.1 = b.1 from congrArg (fun x => x.1) h))
            (fun v _ => ⟨⟨v.1, v.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2.2⟩, rfl⟩)
            (fun _ _ => rfl)
        · refine Finset.prod_bij (fun u hu => ⟨u.1, u.2, not_not.mp (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Subtype.ext (show a.1 = b.1 from congrArg (fun x => x.1) h))
            (fun v _ => ⟨⟨v.1, v.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr v.2.2⟩, rfl⟩)
            (fun _ _ => rfl)
      have hcomb_ns : (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
          ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
            1 / (Fintype.card (D.Dom v.1) : ℝ))) *
          (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
            if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
              (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
            else 0) =
          ∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
            if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0 := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro v _
        split_ifs
        · have hge2 : (2 : ℝ) ≤ Fintype.card (D.Dom v.1) := Nat.cast_le.mpr (hCard v.1)
          have hne0 : (Fintype.card (D.Dom v.1) : ℝ) ≠ 0 := by linarith
          have hne1 : (Fintype.card (D.Dom v.1) : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hne0, hne1]
        · simp
      rw [hc1, hc2, hc3, hsplit_u]
      calc ((∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
              ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
                1 / (Fintype.card (D.Dom v.1) : ℝ))) *
            (∏ v : {v : V // v ∈ K.1 ∧ isSink K v},
              ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
                1 / (Fintype.card (D.Dom v.1) : ℝ)))) *
           (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
              if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
                (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
              else 0) *
           (∏ w : {w : V // w ∈ paOut G K.1},
              if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0) *
           mobiusDelta M K.1 (extendAssign K a)
          = mobiusDelta M K.1 (extendAssign K a) *
            (∏ w : {w : V // w ∈ paOut G K.1},
              if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0) *
            ((∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
                ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
                  1 / (Fintype.card (D.Dom v.1) : ℝ))) *
             (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
                if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then
                  (Fintype.card (D.Dom v.1) : ℝ) / ((Fintype.card (D.Dom v.1) : ℝ) - 1)
                else 0)) *
            (∏ v : {v : V // v ∈ K.1 ∧ isSink K v},
              ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
                1 / (Fintype.card (D.Dom v.1) : ℝ))) := by ring
        _ = _ := by rw [hcomb_ns]
    simp_rw [hprod]
    -- Collapse non-sinks & `paOut` to `a v = o v`, leaving only the sum over sinks `S_sink`!
    let S_sink : Finset V := K.1.filter (isSink K)
    -- Rewrite the sum over `a : BlockAssign G D K` as `sumOverSet S_sink` around `o`!
    have hEq_sum : (∑ a : BlockAssign G D K,
        mobiusDelta M K.1 (extendAssign K a) *
        (∏ w : {w : V // w ∈ paOut G K.1},
          if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0) *
        (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
          if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) *
        (∏ v : {v : V // v ∈ K.1 ∧ isSink K v},
          ((if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) -
            1 / (Fintype.card (D.Dom v.1) : ℝ)))) =
        sumOverSet S_sink (fun o' => mobiusDelta M K.1 o' *
          ∏ v ∈ S_sink, ((if o v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ))) o := by
      -- Only `a` agreeing with `o` on `(K ∪ paOut K) \ S_sink` can be nonzero!
      rw [← Finset.sum_filter_of_ne (p := fun a : BlockAssign G D K =>
          ∀ v : {v : V // v ∈ K.1 ∪ paOut G K.1}, v.1 ∉ S_sink → o v.1 = a v)]
      · unfold sumOverSet
        refine Finset.sum_bij (fun a _ => fun v => if hv : v ∈ S_sink then a ⟨v, Finset.mem_union_left _ (Finset.mem_filter.mp hv).1⟩ else o v)
          ?_ ?_ ?_ ?_
        · intro a _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [(Finset.mem_sdiff.mp hv).2]⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          funext v
          by_cases hvs : v.1 ∈ S_sink
          · have h := congrFun heq v.1; simp only [dite_eq_left hvs] at h; exact h
          · exact ((Finset.mem_filter.mp ha₁).2 v hvs).symm.trans ((Finset.mem_filter.mp ha₂).2 v hvs)
        · intro o' ho'
          let a : BlockAssign G D K := fun v => o' v.1
          refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun v hvs =>
            ((Finset.mem_filter.mp ho').2 v.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvs⟩)).symm⟩, ?_⟩
          funext v; dsimp only [a]; split_ifs with hvs
          · rfl
          · exact ((Finset.mem_filter.mp ho').2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvs⟩)).symm
        · intro a ha
          have hag := (Finset.mem_filter.mp ha).2
          have h1 : (∏ w : {w : V // w ∈ paOut G K.1},
              if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one (fun w _ => ite_eq_left (hag ⟨w.1, Finset.mem_union_right _ w.2⟩
              (fun h => (Finset.mem_filter.mp w.2).2.1 (Finset.mem_filter.mp h).1)))
          have h2 : (∏ v : {v : V // v ∈ K.1 ∧ ¬ isSink K v},
              if o v.1 = a ⟨v.1, Finset.mem_union_left _ v.2.1⟩ then (1 : ℝ) else 0) = 1 :=
            Finset.prod_eq_one (fun v _ => ite_eq_left (hag ⟨v.1, Finset.mem_union_left _ v.2.1⟩
              (fun h => v.2.2 (Finset.mem_filter.mp h).2)))
          rw [h1, h2, mul_one, mul_one]
          congr 1
          · apply mobiusDelta_local M hLoc K.1.card K.1 (le_refl _)
            intro v hv
            by_cases hvs : v ∈ S_sink
            · simp only [extendAssign, dite_eq_left hv, dite_eq_left hvs]
            · simp only [extendAssign, dite_eq_left hv, dite_eq_right hvs]
              exact (hag ⟨v, hv⟩ hvs).symm
          · refine Finset.prod_bij (fun v _ => v.1)
              (fun v _ => Finset.mem_filter.mpr v.2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun v hv => ⟨⟨v, Finset.mem_filter.mp hv⟩, Finset.mem_univ _, rfl⟩)
              (fun v _ => by simp [S_sink, v.2.1, v.2.2])
      · intro a _ hne v hvs
        by_contra hneq
        apply hne
        rcases Finset.mem_union.mp v.2 with hvK | hvPa
        · have hns : ¬ isSink K v.1 := fun hs => hvs (Finset.mem_filter.mpr ⟨hvK, hs⟩)
          have hzero : (∏ u : {u : V // u ∈ K.1 ∧ ¬ isSink K u},
              if o u.1 = a ⟨u.1, Finset.mem_union_left _ u.2.1⟩ then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨v.1, hvK, hns⟩) (ite_eq_right hneq)
          rw [hzero, mul_zero, zero_mul]
        · have hzero : (∏ w : {w : V // w ∈ paOut G K.1},
              if o w.1 = a ⟨w.1, Finset.mem_union_right _ w.2⟩ then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨v.1, hvPa⟩) (ite_eq_right hneq)
          rw [hzero, mul_zero, zero_mul, zero_mul]
    rw [hEq_sum]
    -- Induct on ANY subset `Z ⊆ S_sink` to peel `(δ(o_v, o'_v) - 1/|D_v|)` one sink at a time!
    have hpeel : ∀ (Z : Finset V), Z ⊆ S_sink → ∀ obs : ObsAssign D,
        sumOverSet Z (fun o' => mobiusDelta M K.1 o' *
          ∏ v ∈ Z, ((if obs v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ))) obs =
        mobiusDelta M K.1 obs := by
      intro Z
      induction Z using Finset.induction_on with
      | empty => intro _ obs; simp [sumOverSet_empty]
      | @insert s Z hs ih =>
        intro hsub obs
        have hs_sink : s ∈ S_sink := hsub (Finset.mem_insert_self s Z)
        have hZ_sub : Z ⊆ S_sink := (Finset.subset_insert s Z).trans hsub
        rw [sumOverSet_insert hs]
        have hstep_x : ∀ x : D.Dom s,
            sumOverSet Z (fun o' => mobiusDelta M K.1 o' *
              ∏ v ∈ insert s Z, ((if obs v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ)))
              (Function.update obs s x) =
            ((if obs s = x then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom s) : ℝ)) *
              mobiusDelta M K.1 (Function.update obs s x) := by
          intro x
          have hpull : ∀ o', AgreeOn (Finset.univ \ Z) o' (Function.update obs s x) →
              mobiusDelta M K.1 o' *
                (∏ v ∈ insert s Z, ((if obs v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ))) =
              ((if obs s = x then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom s) : ℝ)) *
              (mobiusDelta M K.1 o' *
                ∏ v ∈ Z, ((if Function.update obs s x v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ))) := by
            intro o' ho'
            rw [Finset.prod_insert hs]
            have hos : o' s = x := by
              rw [ho' s (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩), Function.update_self]
            have hpZ : (∏ v ∈ Z, ((if obs v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ))) =
                ∏ v ∈ Z, ((if Function.update obs s x v = o' v then (1 : ℝ) else 0) - 1 / (Fintype.card (D.Dom v) : ℝ)) := by
              apply Finset.prod_congr rfl; intro v hv
              have hne : v ≠ s := fun e => hs (e ▸ hv)
              rw [Function.update_of_ne hne]
            rw [hos, hpZ]; ring
          rw [sumOverSet_congr hpull, sumOverSet_mul_const_left (fun _ _ => rfl), ih hZ_sub]
        simp_rw [hstep_x, sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
            mobiusDelta_sink_sum_zero M hLoc K.1.card K.1 (le_refl _) K.2.1 K.2.2 s
              (Finset.mem_filter.mp hs_sink).1 (Finset.mem_filter.mp hs_sink).2 obs,
            mul_zero, sub_zero]
        rw [Finset.sum_eq_single (obs s)]
        · simp
        · intro x _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
    exact hpeel S_sink Finset.Subset.rfl o
  -- Now construct `T : SignedDAGModel (expandedDAG G) (expDom G D)`!
  let T : SignedDAGModel (expandedDAG G) (expDom G D) :=
    { f := fun x o => match x with
        | Sum.inr u => 1 / (Fintype.card ((expDom G D).Dom (Sum.inr u)) : ℝ)
        | Sum.inl v =>
            M.q {v} (projExpV o) +
            ∑ r : {r : BlockTerm G D // v ∈ r.1.1},
              (∏ u : {u : U // u ∈ G.uIn r.1.1.1},
                if G.uHasChild u.1 v then chi2 (o (Sum.inr u.1) ⟨r.1, u.2⟩) else 1) *
              hFactor r.1 v (projExpV o)
      f_local := fun x o₁ o₂ hx hdir => by
        cases x with
        | inr u => rfl
        | inl v =>
          have hq : M.q {v} (projExpV o₁) = M.q {v} (projExpV o₂) := by
            apply hLoc {v} (projExpV o₁) (projExpV o₂)
            intro w hw
            rcases Finset.mem_union.mp hw with hwv | hwPa
            · rw [Finset.mem_singleton.mp hwv]; exact hx
            · obtain ⟨_, y, hy, hd⟩ := Finset.mem_filter.mp hwPa
              rw [Finset.mem_singleton.mp hy] at hd
              exact hdir (Sum.inl w) hd
          dsimp only
          rw [hq]; congr 1
          apply Finset.sum_congr rfl; intro r _
          congr 1
          · apply Finset.prod_congr rfl; intro u _
            split_ifs with hch
            · exact congrArg (fun f => chi2 (f ⟨r.1, u.2⟩)) (hdir (Sum.inr u.1) hch)
            · rfl
          · dsimp only [hFactor]
            rw [dite_eq_left r.2, dite_eq_left r.2]
            have hv_eq : projExpV o₁ v = projExpV o₂ v := hx
            rw [hv_eq]
            congr 1
            · congr 1
              · congr 1
                apply Finset.prod_congr rfl; intro w _
                by_cases hc : childK r.1.1 w = v
                · rw [ite_eq_left hc, ite_eq_left hc]
                  have hd : G.dir w.1 v := Eq.ndrec (motive := fun x => G.dir w.1 x) (hchildK_dir r.1.1 w) hc
                  have hweq : projExpV o₁ w.1 = projExpV o₂ w.1 := hdir (Sum.inl w.1) hd
                  rw [hweq]
                · rw [ite_eq_right hc, ite_eq_right hc]
              · apply Finset.prod_congr rfl; intro w _
                by_cases hc : paTgtK r.1.1 w = v
                · rw [ite_eq_left hc, ite_eq_left hc]
                  have hd : G.dir w.1 v := Eq.ndrec (motive := fun x => G.dir w.1 x) (hpaTgtK_dir r.1.1 w) hc
                  have hweq : projExpV o₁ w.1 = projExpV o₂ w.1 := hdir (Sum.inl w.1) hd
                  rw [hweq]
                · rw [ite_eq_right hc, ite_eq_right hc] }
  refine ⟨T, ?_⟩
  -- **Verify exact recovery of `M.q P` for EVERY `P ⊆ V` and EVERY `A_U` covering edges of `P`!**
  intro P A_U hAU o
  set P_exp : Finset (V ⊕ U) := P.map ⟨Sum.inl, Sum.inl_injective⟩
  set U_exp : Finset (V ⊕ U) := A_U.map ⟨Sum.inr, Sum.inr_injective⟩
  have hSdiff : Finset.univ \ (Finset.univ \ (P_exp ∪ U_exp)) = P_exp ∪ U_exp := by ext x; simp
  have hUnion : P_exp ∪ (Finset.univ \ (P_exp ∪ U_exp)) = Finset.univ \ U_exp := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (hP | hnot)
      · intro hU
        rcases Finset.mem_map.mp hP with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hU with ⟨_, _, h⟩; cases h
      · intro hU; exact hnot (Or.inr hU)
    · intro hnotU
      by_cases hP : x ∈ P_exp
      · exact Or.inl hP
      · exact Or.inr (fun h => h.elim hP hnotU)
  unfold SignedDAGModel.QXY
  rw [hSdiff, hUnion]
  have hDisjPU : Disjoint P_exp U_exp := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h
  -- Reindex `AgreeOn (univ \ U_exp) o' o` into `z : ∀ u : A_U, {r // u.1 ∈ G.uIn r.1.1} → Bool`!
  let mkExpObs (z : ∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool) :
      ObsAssign (expDom G D) := fun x =>
    match x with
    | Sum.inl v => o (Sum.inl v)
    | Sum.inr u => if hu : u ∈ A_U then z ⟨u, hu⟩ else o (Sum.inr u)
  let eZ : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool) ≃
      { o' : ObsAssign (expDom G D) // AgreeOn (Finset.univ \ U_exp) o' o } :=
    { toFun := fun z => ⟨mkExpObs z, fun x hx => by
        cases x with
        | inl v => rfl
        | inr u =>
          have hu : u ∉ A_U := fun hm => (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨u, hm, rfl⟩)
          simp [mkExpObs, hu]⟩
      invFun := fun o' u => o'.1 (Sum.inr u.1)
      left_inv := fun z => funext fun ⟨u, hu⟩ => by dsimp only [mkExpObs]; exact dite_eq_left hu
      right_inv := fun ⟨o', ho'⟩ => Subtype.ext (funext fun x => by
        cases x with
        | inl v =>
          exact (ho' (Sum.inl v) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
            rcases Finset.mem_map.mp h with ⟨_, _, he⟩; cases he⟩)).symm
        | inr u =>
          dsimp only [mkExpObs]
          split_ifs with hu
          · rfl
          · exact (ho' (Sum.inr u) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
              rcases Finset.mem_map.mp h with ⟨u', hu', he⟩; cases he; exact hu hu'⟩)).symm) }
  rw [show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (expDom G D) => AgreeOn (Finset.univ \ U_exp) o' o),
        ∏ x ∈ P_exp ∪ U_exp, T.f x o') =
      ∑ o' : { o' : ObsAssign (expDom G D) // AgreeOn (Finset.univ \ U_exp) o' o },
        ∏ x ∈ P_exp ∪ U_exp, T.f x o'.1 from Finset.sum_subtype _ (fun _ => by simp) _,
      ← Fintype.sum_equiv eZ _ _ (fun _ => rfl)]
  -- Expand `∏ v ∈ P, T.f (inl v)` over `choice : ∀ v : P, Option {r // v.1 ∈ r.1.1}`!
  have hexpP : ∀ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      (∏ x ∈ P_exp ∪ U_exp, T.f x (mkExpObs z)) =
      (∑ ch : (∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1}),
        (∏ v : ↥P, match ch v with
          | none => M.q {v.1} (projExpV o)
          | some r => hFactor r.1 v.1 (projExpV o)) *
        (∏ v ∈ P, match (if hv : v ∈ P then (ch ⟨v, hv⟩).map Subtype.val else none) with
          | none => (1 : ℝ)
          | some r => ∏ u : ↥A_U,
              if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1)) *
      (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool))) := by
    intro z
    rw [Finset.prod_union hDisjPU, Finset.prod_map, Finset.prod_map, ← Finset.prod_coe_sort P,
        ← Finset.prod_coe_sort A_U]
    congr 1
    have hfv : ∀ v : ↥P, T.f (Sum.inl v.1) (mkExpObs z) =
        ∑ opt : Option {r : BlockTerm G D // v.1 ∈ r.1.1},
          match opt with
          | none => M.q {v.1} (projExpV o)
          | some r =>
              hFactor r.1 v.1 (projExpV o) *
              ∏ u : ↥A_U, if h : u.1 ∈ G.uIn r.1.1.1 ∧ G.uHasChild u.1 v.1 then chi2 (z u ⟨r.1, h.1⟩) else 1 := by
      intro v
      rw [Fintype.sum_option]
      dsimp only [T]
      have hproj : projExpV (mkExpObs z) = projExpV o := rfl
      rw [hproj]; congr 1
      apply Finset.sum_congr rfl; intro r _
      rw [mul_comm]; congr 1
      -- Every `u ∈ G.uIn r.1.1.1` touching `v.1 ∈ P` lies in `A_U`!
      rw [← Finset.prod_filter (p := fun u : {u : U // u ∈ G.uIn r.1.1.1} => G.uHasChild u.1 v.1)]
      have hrhs : (∏ u : ↥A_U, if h : u.1 ∈ G.uIn r.1.1.1 ∧ G.uHasChild u.1 v.1 then chi2 (z u ⟨r.1, h.1⟩) else 1) =
          ∏ u ∈ Finset.univ.filter (fun u : ↥A_U => u.1 ∈ G.uIn r.1.1.1 ∧ G.uHasChild u.1 v.1),
            if hu : u.1 ∈ G.uIn r.1.1.1 then chi2 (z u ⟨r.1, hu⟩) else 1 := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl; intro u _
        by_cases h : u.1 ∈ G.uIn r.1.1.1 ∧ G.uHasChild u.1 v.1
        · rw [dite_eq_left h, ite_eq_left h, dite_eq_left h.1]
        · rw [dite_eq_right h, ite_eq_right h]
      rw [hrhs]
      refine Finset.prod_bij
        (fun u hu => ⟨u.1, hAU u.1 (by rcases (Finset.mem_filter.mp hu).2 with h | h <;> [exact Or.inl (h.symm ▸ v.2); exact Or.inr (h.symm ▸ v.2)])⟩)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (fun x => x.1) h))
        (fun u hu => ⟨⟨u.1, (Finset.mem_filter.mp hu).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.2⟩, rfl⟩)
        (fun u hu => by
          have huA : u.1 ∈ A_U := hAU u.1 (by rcases (Finset.mem_filter.mp hu).2 with h | h <;> [exact Or.inl (h.symm ▸ v.2); exact Or.inr (h.symm ▸ v.2)])
          simp [mkExpObs, huA, u.2])
    dsimp only [Function.Embedding.coeFn_mk]
    rw [Finset.prod_congr rfl (fun v _ => hfv v), Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro ch _
    have hsplit_ch : (∏ v : ↥P, match ch v with
        | none => M.q {v.1} (projExpV o)
        | some r => hFactor r.1 v.1 (projExpV o) *
            ∏ u : ↥A_U, if h : u.1 ∈ G.uIn r.1.1.1 ∧ G.uHasChild u.1 v.1 then chi2 (z u ⟨r.1, h.1⟩) else 1) =
        (∏ v : ↥P, match ch v with
          | none => M.q {v.1} (projExpV o)
          | some r => hFactor r.1 v.1 (projExpV o)) *
        (∏ v : ↥P, match ch v with
          | none => (1 : ℝ)
          | some r => ∏ u : ↥A_U, if h : u.1 ∈ G.uIn r.1.1.1 ∧ G.uHasChild u.1 v.1 then chi2 (z u ⟨r.1, h.1⟩) else 1) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro v _
      cases ch v <;> simp
    rw [hsplit_ch]; congr 1
    rw [← Finset.prod_coe_sort P]
    apply Finset.prod_congr rfl; intro v _
    simp only [dite_eq_left v.2]
    cases ch v <;> rfl
  change (∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
      ∏ x ∈ P_exp ∪ U_exp, T.f x (mkExpObs z)) = M.q P (projExpV o)
  rw [Finset.sum_congr rfl (fun z _ => hexpP z)]; simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  -- Apply `exp_walsh_expectation` to each `ch`!
  have hterm_ch : ∀ ch : (∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1}),
      (∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
        (∏ v : ↥P, match ch v with
          | none => M.q {v.1} (projExpV o)
          | some r => hFactor r.1 v.1 (projExpV o)) *
        (∏ v ∈ P, match (if hv : v ∈ P then (ch ⟨v, hv⟩).map Subtype.val else none) with
          | none => (1 : ℝ)
          | some r => ∏ u : ↥A_U,
              if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) *
        (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool)))) =
      (if ∀ r : BlockTerm G D, (∃ v : ↥P, (ch v).map Subtype.val = some r) →
            ∀ w ∈ r.1.1, ∃ hw : w ∈ P, (ch ⟨w, hw⟩).map Subtype.val = some r
       then ∏ v : ↥P, match ch v with
         | none => M.q {v.1} (projExpV o)
         | some r => hFactor r.1 v.1 (projExpV o)
       else 0) := by
    intro ch
    have hpull : (∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
        (∏ v : ↥P, match ch v with
          | none => M.q {v.1} (projExpV o)
          | some r => hFactor r.1 v.1 (projExpV o)) *
        (∏ v ∈ P, match (if hv : v ∈ P then (ch ⟨v, hv⟩).map Subtype.val else none) with
          | none => (1 : ℝ)
          | some r => ∏ u : ↥A_U,
              if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) *
        (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool)))) =
        (∏ v : ↥P, match ch v with
          | none => M.q {v.1} (projExpV o)
          | some r => hFactor r.1 v.1 (projExpV o)) *
        (∑ z : (∀ u : ↥A_U, {r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool),
          (∏ v ∈ P, match (if hv : v ∈ P then (ch ⟨v, hv⟩).map Subtype.val else none) with
            | none => (1 : ℝ)
            | some r => ∏ u : ↥A_U,
                if h : u.1 ∈ G.uIn r.1.1 ∧ G.uHasChild u.1 v then chi2 (z u ⟨r, h.1⟩) else 1) *
          (∏ u : ↥A_U, ((1 : ℝ) / Fintype.card ({r : BlockTerm G D // u.1 ∈ G.uIn r.1.1} → Bool)))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [hpull, exp_walsh_expectation hAU
      (fun v => if hv : v ∈ P then (ch ⟨v, hv⟩).map Subtype.val else none)
      (fun v hv r h => by
        rw [dite_eq_left hv] at h
        cases hc : ch ⟨v, hv⟩ with
        | none => simp [hc] at h
        | some r' => simp [hc] at h; exact h ▸ r'.2)]
    have hiff : (∀ r : BlockTerm G D,
        (∃ v ∈ P, (if hv : v ∈ P then (ch ⟨v, hv⟩).map Subtype.val else none) = some r) →
        ∀ w ∈ r.1.1, w ∈ P ∧ (if hw : w ∈ P then (ch ⟨w, hw⟩).map Subtype.val else none) = some r) ↔
        (∀ r : BlockTerm G D, (∃ v : ↥P, (ch v).map Subtype.val = some r) →
          ∀ w ∈ r.1.1, ∃ hw : w ∈ P, (ch ⟨w, hw⟩).map Subtype.val = some r) := by
      constructor
      · intro h r ⟨v, hv⟩ w hw
        have := h r ⟨v.1, v.2, by simpa [v.2] using hv⟩ w hw
        exact ⟨this.1, by simpa [this.1] using this.2⟩
      · intro h r ⟨v, hvP, hv⟩ w hw
        rcases h r ⟨⟨v, hvP⟩, by simpa [hvP] using hv⟩ w hw with ⟨hwP, hwc⟩
        exact ⟨hwP, by simpa [hwP] using hwc⟩
    by_cases hc : ∀ r : BlockTerm G D, (∃ v : ↥P, (ch v).map Subtype.val = some r) →
        ∀ w ∈ r.1.1, ∃ hw : w ∈ P, (ch ⟨w, hw⟩).map Subtype.val = some r
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, mul_one]
    · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, mul_zero]
  simp_rw [hterm_ch]
  -- Valid `ch` biject with pairs `(Ps ∈ connParts G P, a_per_block)`!
  rw [← Finset.sum_filter, ← sum_connParts_mobiusDelta M P (projExpV o)]
  -- For each `Ps ∈ connParts G P`, expand `∏ B ∈ Ps, mobiusDelta M B` via `hRankOne`!
  have hpart_exp : ∀ Ps ∈ connParts G P,
      (∏ B ∈ Ps, mobiusDelta M B (projExpV o)) =
      ∑ f : (∀ K : {K : ConnBlock G // K.1 ∈ Ps}, BlockAssign G D K.1),
        (∏ B ∈ Ps.filter (fun B => B.card = 1), M.q B (projExpV o)) *
        (∏ K : {K : ConnBlock G // K.1 ∈ Ps},
          ∏ u ∈ K.1.1, hFactor ⟨K.1, f K⟩ u (projExpV o)) := by
    intro Ps hPs
    have hspec := (Finset.mem_filter.mp hPs).2
    rw [← Finset.prod_filter_mul_prod_filter_not Ps (fun B => B.card = 1)]
    have h1 : (∏ B ∈ Ps.filter (fun B => B.card = 1), mobiusDelta M B (projExpV o)) =
        ∏ B ∈ Ps.filter (fun B => B.card = 1), M.q B (projExpV o) := by
      apply Finset.prod_congr rfl; intro B hB
      rcases Finset.card_eq_one.mp (Finset.mem_filter.mp hB).2 with ⟨v, rfl⟩
      exact mobiusDelta_singleton M v (projExpV o)
    have h2 : (∏ B ∈ Ps.filter (fun B => ¬ B.card = 1), mobiusDelta M B (projExpV o)) =
        ∏ K : {K : ConnBlock G // K.1 ∈ Ps},
          ∑ a : BlockAssign G D K.1,
            ∏ u ∈ K.1.1, hFactor ⟨K.1, a⟩ u (projExpV o) := by
      refine Finset.prod_bij (fun B hB => ⟨⟨B, (hspec.1 B (Finset.mem_filter.mp hB).1).2, by
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr (hspec.1 B (Finset.mem_filter.mp hB).1).2.1
          have hne1 := (Finset.mem_filter.mp hB).2
          omega⟩, (Finset.mem_filter.mp hB).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg (fun x => x.1.1) h)
        (fun K _ => ⟨K.1.1, Finset.mem_filter.mpr ⟨K.2, by have := K.1.2.2; omega⟩, Subtype.ext (Subtype.ext rfl)⟩)
        (fun B hB => (hRankOne ⟨B, (hspec.1 B (Finset.mem_filter.mp hB).1).2, by
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr (hspec.1 B (Finset.mem_filter.mp hB).1).2.1
          have hne1 := (Finset.mem_filter.mp hB).2
          omega⟩ (projExpV o)).symm)
    rw [h1, h2, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hpart_exp,
    Finset.sum_sigma' (connParts G P) (fun Ps => (Finset.univ : Finset (∀ K : {K : ConnBlock G // K.1 ∈ Ps}, BlockAssign G D K.1)))
      (fun Ps f => (∏ B ∈ Ps.filter (fun B => B.card = 1), M.q B (projExpV o)) *
        (∏ K : {K : ConnBlock G // K.1 ∈ Ps}, ∏ u ∈ K.1.1, hFactor ⟨K.1, f K⟩ u (projExpV o)))]
  -- Bijection between valid `ch` and `Σ Ps ∈ connParts G P, ∀ K : {K : ConnBlock G // K.1 ∈ Ps}, BlockAssign K.1`!
  let chPs (ch : ∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1}) : Finset (Finset V) :=
    P.attach.image (fun v => match ch v with | none => {v.1} | some r => r.1.1.1)
  let chToF (ch : ∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1})
      (K : {K : ConnBlock G // K.1 ∈ chPs ch}) : BlockAssign G D K.1 :=
    let hK_ex : ∃ v : ↥P, match ch v with | none => {v.1} = K.1.1 | some r => r.1.1.1 = K.1.1 := by
      rcases Finset.mem_image.mp K.2 with ⟨v, _, hv⟩
      exact ⟨v, by cases hc : ch v <;> (rw [hc] at hv; exact hv)⟩
    let v₀ := Classical.choose hK_ex
    match hc : ch v₀ with
    | none =>
      have h1 : K.1.1.card = 1 := by
        have := Classical.choose_spec hK_ex; rw [hc] at this; rw [← this]; simp
      absurd h1 (by have := K.1.2.2; omega)
    | some r =>
      cast (by
        have heqB : r.1.1.1 = K.1.1 := by have := Classical.choose_spec hK_ex; rwa [hc] at this
        exact congrArg (BlockAssign G D) (Subtype.ext heqB)) r.1.2
  have hchToF_eq : ∀ (ch : ∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1})
      (hval : ∀ r : BlockTerm G D, (∃ v : ↥P, (ch v).map Subtype.val = some r) →
        ∀ w ∈ r.1.1, ∃ hw : w ∈ P, (ch ⟨w, hw⟩).map Subtype.val = some r)
      (v : ↥P) (r : {r : BlockTerm G D // v.1 ∈ r.1.1}) (hc : ch v = some r)
      (K : {K : ConnBlock G // K.1 ∈ chPs ch}) (hK : K.1 = r.1.1),
      HEq (chToF ch K) r.1.2 := by
    intro ch hval v r hc K hK
    dsimp only [chToF]
    split
    · next hnone =>
      exfalso
      have hsp := Classical.choose_spec (show ∃ w : ↥P, match ch w with | none => {w.1} = K.1.1 | some r' => r'.1.1.1 = K.1.1 from by
        rcases Finset.mem_image.mp K.2 with ⟨w, _, hw⟩; exact ⟨w, by cases hcw : ch w <;> (rw [hcw] at hw; exact hw)⟩)
      rw [hnone] at hsp; have hc1 : K.1.1.card = 1 := by rw [← hsp]; simp
      have := K.1.2.2; omega
    · next r' hr' =>
      refine (cast_heq _ _).trans ?_
      have hsp := Classical.choose_spec (show ∃ w : ↥P, match ch w with | none => {w.1} = K.1.1 | some r'' => r''.1.1.1 = K.1.1 from by
        rcases Finset.mem_image.mp K.2 with ⟨w, _, hw⟩; exact ⟨w, by cases hcw : ch w <;> (rw [hcw] at hw; exact hw)⟩)
      rw [hr'] at hsp; dsimp only at hsp
      have hmem : (Classical.choose (show ∃ w : ↥P, match ch w with | none => {w.1} = K.1.1 | some r'' => r''.1.1.1 = K.1.1 from by
        rcases Finset.mem_image.mp K.2 with ⟨w, _, hw⟩; exact ⟨w, by cases hcw : ch w <;> (rw [hcw] at hw; exact hw)⟩)).1 ∈ r.1.1.1 :=
        (Finset.ext_iff.mp (hsp.trans (congrArg Subtype.val hK)) _).mp r'.2
      rcases hval r.1 ⟨v, by simp [hc]⟩ _ hmem with ⟨_, hcw⟩
      rw [hr'] at hcw; simp only [Option.map_some, Option.some.injEq] at hcw
      exact hcw ▸ HEq.rfl
  refine Finset.sum_bij (fun ch _ => ⟨chPs ch, chToF ch⟩) ?_ ?_ ?_ ?_
  · intro ch hch
    refine Finset.mem_sigma.mpr ⟨?_, Finset.mem_univ _⟩
    simp only [connParts, Finset.mem_filter, Finset.mem_powerset]
    have hval := (Finset.mem_filter.mp hch).2
    refine ⟨fun B hB => Finset.mem_powerset.mpr ?_, fun B hB => ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
      cases hc : ch v with
      | none => exact Finset.singleton_subset_iff.mpr v.2
      | some r => exact fun w hw => (hval r.1 ⟨v, by simp [hc]⟩ w hw).1
    · rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
      cases hc : ch v with
      | none =>
        exact ⟨Finset.singleton_subset_iff.mpr v.2,
          ⟨⟨v.1, Finset.mem_singleton_self v.1⟩, fun x hx y hy => by
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
            exact G.mem_ccompOf_self (Finset.mem_singleton_self v.1)⟩⟩
      | some r => exact ⟨fun w hw => (hval r.1 ⟨v, by simp [hc]⟩ w hw).1, r.1.1.2.1⟩
    · ext w; simp only [Finset.mem_biUnion, chPs, Finset.mem_image, Finset.mem_attach, true_and, id_eq]
      constructor
      · rintro ⟨B, ⟨v, rfl⟩, hwB⟩
        cases hc : ch v with
        | none => rw [hc] at hwB; dsimp only at hwB; rw [Finset.mem_singleton.mp hwB]; exact v.2
        | some r => rw [hc] at hwB; dsimp only at hwB; exact (hval r.1 ⟨v, by simp [hc]⟩ w hwB).1
      · intro hwP; refine ⟨_, ⟨⟨w, hwP⟩, rfl⟩, ?_⟩
        cases hc : ch ⟨w, hwP⟩ with
        | none => exact Finset.mem_singleton_self w
        | some r => exact r.2
    · intro B₁ h1 B₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v₂, _, rfl⟩
      rw [Finset.disjoint_left]; intro w hw1 hw2
      cases hc1 : ch v₁ with
      | none =>
        rw [hc1] at hw1 hne; dsimp only at hw1 hne
        have hEq : w = v₁.1 := Finset.mem_singleton.mp hw1; subst hEq
        cases hc2 : ch v₂ with
        | none =>
          rw [hc2] at hw2 hne; dsimp only at hw2 hne
          exact hne (by rw [Finset.mem_singleton.mp hw2])
        | some r2 =>
          rw [hc2] at hw2; dsimp only at hw2
          rcases hval r2.1 ⟨v₂, by simp [hc2]⟩ v₁.1 hw2 with ⟨_, hcw⟩; simp [hc1] at hcw
      | some r1 =>
        rw [hc1] at hw1 hne; dsimp only at hw1 hne
        cases hc2 : ch v₂ with
        | none =>
          rw [hc2] at hw2 hne; dsimp only at hw2 hne
          have hEq : w = v₂.1 := Finset.mem_singleton.mp hw2; subst hEq
          rcases hval r1.1 ⟨v₁, by simp [hc1]⟩ v₂.1 hw1 with ⟨_, hcw⟩; simp [hc2] at hcw
        | some r2 =>
          rw [hc2] at hw2 hne; dsimp only at hw2 hne
          rcases hval r1.1 ⟨v₁, by simp [hc1]⟩ w hw1 with ⟨_, hcw1⟩
          rcases hval r2.1 ⟨v₂, by simp [hc2]⟩ w hw2 with ⟨_, hcw2⟩
          exact hne (congrArg (fun r : BlockTerm G D => r.1.1) (Option.some.inj (hcw1.symm.trans hcw2)))
  · -- Injectivity: from `(chPs ch, chToF ch)` we uniquely recover `ch v` for every `v : P`!
    intro ch₁ h1 ch₂ h2 heq
    have hPeq : chPs ch₁ = chPs ch₂ := congrArg Sigma.fst heq
    have hval1 := (Finset.mem_filter.mp h1).2
    have hval2 := (Finset.mem_filter.mp h2).2
    funext v
    have hv_blk : (match ch₁ v with | none => {v.1} | some r => r.1.1.1) =
        (match ch₂ v with | none => {v.1} | some r => r.1.1.1) := by
      have hm1 : (match ch₁ v with | none => {v.1} | some r => r.1.1.1) ∈ chPs ch₂ :=
        hPeq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, rfl⟩
      rcases Finset.mem_image.mp hm1 with ⟨w, _, hw⟩
      have hv_in : v.1 ∈ match ch₁ v with | none => {v.1} | some r => r.1.1.1 := by
        cases hc : ch₁ v with | none => exact Finset.mem_singleton_self v.1 | some r => exact r.2
      rw [← hw] at hv_in
      cases hc2w : ch₂ w with
      | none =>
        rw [hc2w] at hv_in hw
        have hEq : v = w := Subtype.ext (Finset.mem_singleton.mp hv_in)
        subst hEq; rw [← hw, hc2w]
      | some r2w =>
        rw [hc2w] at hv_in hw; dsimp only at hv_in hw
        rcases hval2 r2w.1 ⟨w, by simp [hc2w]⟩ v.1 hv_in with ⟨_, hcv⟩
        cases hc2v : ch₂ v with
        | none => simp [hc2v] at hcv
        | some r2v =>
          simp [hc2v] at hcv
          dsimp only
          rw [← hw, congrArg (fun r : BlockTerm G D => r.1.1) hcv]
    cases hc1 : ch₁ v with
    | none =>
      cases hc2 : ch₂ v with
      | none => rfl
      | some r2 =>
        rw [hc1, hc2] at hv_blk; dsimp only at hv_blk
        have hcard1 : r2.1.1.1.card = 1 := by rw [← hv_blk]; simp
        exact absurd hcard1 (by have := r2.1.1.2.2; omega)
    | some r1 =>
      cases hc2 : ch₂ v with
      | none =>
        rw [hc1, hc2] at hv_blk; dsimp only at hv_blk
        have hcard1 : r1.1.1.1.card = 1 := by rw [hv_blk]; simp
        exact absurd hcard1 (by have := r1.1.1.2.2; omega)
      | some r2 =>
        rw [hc1, hc2] at hv_blk
        have hK : r1.1.1 = r2.1.1 := Subtype.ext hv_blk
        have hK1 : r1.1.1.1 ∈ chPs ch₁ := Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, by simp [hc1]⟩
        have hK2 : r2.1.1.1 ∈ chPs ch₂ := Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, by simp [hc2]⟩
        have hfeq : HEq (chToF ch₁ ⟨r1.1.1, hK1⟩) (chToF ch₂ ⟨r2.1.1, hK2⟩) := by
          have hsnd := (Sigma.mk.inj_iff.mp heq).2
          have hgen : ∀ (Ps₁ Ps₂ : Finset (Finset V)) (hP : Ps₁ = Ps₂)
              (f₁ : ∀ K : {K : ConnBlock G // K.1 ∈ Ps₁}, BlockAssign G D K.1)
              (f₂ : ∀ K : {K : ConnBlock G // K.1 ∈ Ps₂}, BlockAssign G D K.1),
              HEq f₁ f₂ → ∀ (K₁ : {K : ConnBlock G // K.1 ∈ Ps₁}) (K₂ : {K : ConnBlock G // K.1 ∈ Ps₂}),
              K₁.1 = K₂.1 → HEq (f₁ K₁) (f₂ K₂) := by
            rintro Ps₁ _ rfl f₁ f₂ hf K₁ K₂ hKe
            cases eq_of_heq hf; have : K₁ = K₂ := Subtype.ext hKe; subst this; exact HEq.rfl
          exact hgen _ _ hPeq _ _ hsnd ⟨r1.1.1, hK1⟩ ⟨r2.1.1, hK2⟩ hK
        have ha_heq : HEq r1.1.2 r2.1.2 :=
          (hchToF_eq ch₁ hval1 v r1 hc1 ⟨r1.1.1, hK1⟩ rfl).symm.trans
            (hfeq.trans (hchToF_eq ch₂ hval2 v r2 hc2 ⟨r2.1.1, hK2⟩ rfl))
        exact congrArg some (Subtype.ext (Sigma.ext hK ha_heq))
  · -- Surjectivity: given `(Ps, f)`, define `ch v := if |B_v| = 1 then none else some ⟨B_v, f B_v⟩`!
    rintro ⟨Ps, f⟩ hmem
    have hPs : Ps ∈ connParts G P := (Finset.mem_sigma.mp hmem).1
    have hspec := (Finset.mem_filter.mp hPs).2
    have hblk_ex : ∀ v : ↥P, ∃ B ∈ Ps, v.1 ∈ B := fun v => by
      have : v.1 ∈ Ps.biUnion id := by rw [hspec.2.1]; exact v.2
      rcases Finset.mem_biUnion.mp this with ⟨B, hB, hvB⟩
      exact ⟨B, hB, hvB⟩
    let blkOf (v : ↥P) : Finset V := Classical.choose (hblk_ex v)
    have hblk_mem : ∀ v, blkOf v ∈ Ps := fun v => (Classical.choose_spec (hblk_ex v)).1
    have hblk_in : ∀ v, v.1 ∈ blkOf v := fun v => (Classical.choose_spec (hblk_ex v)).2
    have hblk_uniq : ∀ v B, B ∈ Ps → v.1 ∈ B → B = blkOf v := fun v B hB hvB => by
      by_contra hne
      exact Finset.disjoint_left.mp (hspec.2.2 B hB (blkOf v) (hblk_mem v) hne) hvB (hblk_in v)
    let ch : ∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1} := fun v =>
      if h2 : 2 ≤ (blkOf v).card then
        some ⟨⟨⟨blkOf v, (hspec.1 _ (hblk_mem v)).2, h2⟩, f ⟨⟨blkOf v, (hspec.1 _ (hblk_mem v)).2, h2⟩, hblk_mem v⟩⟩, hblk_in v⟩
      else none
    have hch_valid : ch ∈ Finset.univ.filter (fun ch : (∀ v : ↥P, Option {r : BlockTerm G D // v.1 ∈ r.1.1}) =>
        ∀ r : BlockTerm G D, (∃ v : ↥P, (ch v).map Subtype.val = some r) →
          ∀ w ∈ r.1.1, ∃ hw : w ∈ P, (ch ⟨w, hw⟩).map Subtype.val = some r) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ch, fun r ⟨v, hv⟩ w hw => ?_⟩
      dsimp only [ch] at hv
      split_ifs at hv with h2
      · simp only [Option.map_some, Option.some.injEq] at hv
        subst hv
        have hwP : w ∈ P := (hspec.1 _ (hblk_mem v)).1 hw
        have hEqB : blkOf ⟨w, hwP⟩ = blkOf v := (hblk_uniq ⟨w, hwP⟩ (blkOf v) (hblk_mem v) hw).symm
        refine ⟨hwP, ?_⟩
        dsimp only [ch]
        have h2w : 2 ≤ (blkOf ⟨w, hwP⟩).card := hEqB ▸ h2
        rw [dite_eq_left h2w]; simp only [Option.map_some, Option.some.injEq]
        refine Sigma.ext (Subtype.ext hEqB) ?_
        have hsub : (⟨⟨blkOf ⟨w, hwP⟩, (hspec.1 _ (hblk_mem ⟨w, hwP⟩)).2, h2w⟩, hblk_mem ⟨w, hwP⟩⟩ : {K : ConnBlock G // K.1 ∈ Ps}) =
            ⟨⟨blkOf v, (hspec.1 _ (hblk_mem v)).2, h2⟩, hblk_mem v⟩ := Subtype.ext (Subtype.ext hEqB)
        have hf_congr : ∀ (K₁ K₂ : {K : ConnBlock G // K.1 ∈ Ps}), K₁ = K₂ → HEq (f K₁) (f K₂) := by
          rintro K₁ _ rfl; exact HEq.rfl
        exact hf_congr _ _ hsub
      · simp at hv
    refine ⟨ch, hch_valid, ?_⟩
    have hPeq : chPs ch = Ps := by
      ext B; simp only [chPs, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨v, rfl⟩
        dsimp only [ch]
        split_ifs with h2
        · exact hblk_mem v
        · dsimp only
          have hpos : 1 ≤ (blkOf v).card := Finset.card_pos.mpr ⟨v.1, hblk_in v⟩
          have hc1 : (blkOf v).card = 1 := by omega
          rcases Finset.card_eq_one.mp hc1 with ⟨y, hy⟩
          have hEq : v.1 = y := Finset.mem_singleton.mp (hy ▸ hblk_in v)
          rw [hEq, ← hy]; exact hblk_mem v
      · intro hB
        rcases (hspec.1 B hB).2.1 with ⟨v, hvB⟩
        have hvP : v ∈ P := (hspec.1 B hB).1 hvB
        refine ⟨⟨v, hvP⟩, ?_⟩
        have hEqB : blkOf ⟨v, hvP⟩ = B := (hblk_uniq ⟨v, hvP⟩ B hB hvB).symm
        dsimp only [ch]
        split_ifs with h2
        · exact hEqB
        · dsimp only
          have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨v, hvB⟩
          have hc1 : B.card = 1 := by rw [hEqB] at h2; omega
          rcases Finset.card_eq_one.mp hc1 with ⟨y, hy⟩
          have hvy : v = y := Finset.mem_singleton.mp (hy ▸ hvB)
          rw [hy, hvy]
    have hsig_eq : ∀ (Ps₁ Ps₂ : Finset (Finset V)) (hP : Ps₁ = Ps₂)
        (f₁ : ∀ K : {K : ConnBlock G // K.1 ∈ Ps₁}, BlockAssign G D K.1)
        (f₂ : ∀ K : {K : ConnBlock G // K.1 ∈ Ps₂}, BlockAssign G D K.1),
        (∀ (K₁ : {K : ConnBlock G // K.1 ∈ Ps₁}) (K₂ : {K : ConnBlock G // K.1 ∈ Ps₂}),
          K₁.1 = K₂.1 → HEq (f₁ K₁) (f₂ K₂)) →
        (⟨Ps₁, f₁⟩ : Σ Ps : Finset (Finset V), ∀ K : {K : ConnBlock G // K.1 ∈ Ps}, BlockAssign G D K.1) = ⟨Ps₂, f₂⟩ := by
      rintro Ps₁ _ rfl f₁ f₂ h
      exact Sigma.ext rfl (heq_of_eq (funext fun K => eq_of_heq (h K K rfl)))
    refine hsig_eq (chPs ch) Ps hPeq (chToF ch) f (fun K₁ K₂ hKeq => ?_)
    rcases K₂.1.2.1.1 with ⟨v, hvK⟩
    have hvP : v ∈ P := (hspec.1 K₂.1.1 K₂.2).1 hvK
    have hEqB : blkOf ⟨v, hvP⟩ = K₂.1.1 := (hblk_uniq ⟨v, hvP⟩ K₂.1.1 K₂.2 hvK).symm
    have h2v : 2 ≤ (blkOf ⟨v, hvP⟩).card := hEqB ▸ K₂.1.2.2
    have hcv : ch ⟨v, hvP⟩ = some ⟨⟨⟨blkOf ⟨v, hvP⟩, (hspec.1 _ (hblk_mem ⟨v, hvP⟩)).2, h2v⟩,
        f ⟨⟨blkOf ⟨v, hvP⟩, (hspec.1 _ (hblk_mem ⟨v, hvP⟩)).2, h2v⟩, hblk_mem ⟨v, hvP⟩⟩⟩, hblk_in ⟨v, hvP⟩⟩ := by
      dsimp only [ch]; rw [dite_eq_left h2v]
    have hheq := hchToF_eq ch (Finset.mem_filter.mp hch_valid).2 ⟨v, hvP⟩ _ hcv K₁ (hKeq.trans (Subtype.ext hEqB.symm))
    have hsub : (⟨⟨blkOf ⟨v, hvP⟩, (hspec.1 _ (hblk_mem ⟨v, hvP⟩)).2, h2v⟩, hblk_mem ⟨v, hvP⟩⟩ : {K : ConnBlock G // K.1 ∈ Ps}) = K₂ :=
      Subtype.ext (Subtype.ext hEqB)
    have hf_congr : ∀ (A₁ A₂ : {K : ConnBlock G // K.1 ∈ Ps}), A₁ = A₂ → HEq (f A₁) (f A₂) := by
      rintro A₁ _ rfl; exact HEq.rfl
    exact hheq.trans (hf_congr _ _ hsub)
  · -- Term equality: product over `v : P` splits into singleton blocks (`M.q {v}`) and `|K| ≥ 2` blocks (`∏ u ∈ K, hFactor`)!
    intro ch hch
    have hval := (Finset.mem_filter.mp hch).2
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : ↥P => (ch v).isNone)]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_bij (fun v _ => {v.1})
        (fun v hv => by
          have hn : ch v = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, by simp [hn]⟩, by simp⟩)
        (fun _ _ _ _ h => Subtype.ext (Finset.singleton_injective h))
        (fun B hB => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hB).1 with ⟨v, _, rfl⟩
          cases hc : ch v with
          | none => exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hc]⟩, rfl⟩
          | some r =>
            have hc1 := (Finset.mem_filter.mp hB).2; simp [hc] at hc1
            have := r.1.1.2.2; omega)
        (fun v hv => by
          have hn : ch v = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp hv).2
          simp [hn])
    · have hrhs : (∏ K : {K : ConnBlock G // K.1 ∈ chPs ch}, ∏ u ∈ K.1.1,
          hFactor ⟨K.1, chToF ch K⟩ u (projExpV o)) =
          ∏ x : (Σ K : {K : ConnBlock G // K.1 ∈ chPs ch}, ↥K.1.1),
            hFactor ⟨x.1.1, chToF ch x.1⟩ x.2.1 (projExpV o) := by
        rw [Fintype.prod_sigma]; apply Finset.prod_congr rfl; intro K _; rw [← Finset.prod_coe_sort K.1.1]
      rw [hrhs]
      let getR (v : ↥P) (hv : ¬ (ch v).isNone) : {r : BlockTerm G D // v.1 ∈ r.1.1} :=
        (ch v).get (by cases h : ch v with | none => simp [h] at hv | some _ => rfl)
      have hch_getR : ∀ v (hv : ¬ (ch v).isNone), ch v = some (getR v hv) := fun v hv => by
        cases h : ch v with | none => simp [h] at hv | some r => simp [getR, h]
      refine Finset.prod_bij
        (fun v hv =>
          let r := getR v (Finset.mem_filter.mp hv).2
          ⟨⟨r.1.1, Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, by rw [hch_getR v (Finset.mem_filter.mp hv).2]⟩⟩,
           ⟨v.1, r.2⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro v₁ h1 v₂ h2 heq
        have hK : (getR v₁ (Finset.mem_filter.mp h1).2).1.1 = (getR v₂ (Finset.mem_filter.mp h2).2).1.1 :=
          congrArg (fun x => x.1.1) heq
        have hv : v₁.1 = v₂.1 := by
          have h2' := (Sigma.mk.inj_iff.mp heq).2
          have hgen : ∀ (K₁ K₂ : ConnBlock G) (h : K₁ = K₂) (u₁ : ↥K₁.1) (u₂ : ↥K₂.1),
              HEq u₁ u₂ → u₁.1 = u₂.1 := by rintro K₁ _ rfl u₁ u₂ h; cases eq_of_heq h; rfl
          exact hgen _ _ hK _ _ h2'
        exact Subtype.ext hv
      · rintro ⟨K, u⟩ _
        rcases Finset.mem_image.mp K.2 with ⟨v₀, _, hv₀⟩
        cases hc0 : ch v₀ with
        | none =>
          rw [hc0] at hv₀; dsimp only at hv₀
          have hc1 : K.1.1.card = 1 := by rw [← hv₀]; simp
          have := K.1.2.2; omega
        | some r0 =>
          rw [hc0] at hv₀; dsimp only at hv₀
          have hu_in : u.1 ∈ r0.1.1.1 := by rw [hv₀]; exact u.2
          rcases hval r0.1 ⟨v₀, by simp [hc0]⟩ u.1 hu_in with ⟨huP, hcu⟩
          have hnot_none : ¬ (ch ⟨u.1, huP⟩).isNone := by
            cases hcu' : ch ⟨u.1, huP⟩ with | none => simp [hcu'] at hcu | some _ => simp
          refine ⟨⟨u.1, huP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_none⟩, ?_⟩
          have hget := hch_getR ⟨u.1, huP⟩ hnot_none
          rw [hget] at hcu; simp only [Option.map_some, Option.some.injEq] at hcu
          have hKeq : (getR ⟨u.1, huP⟩ hnot_none).1.1 = K.1 :=
            Subtype.ext ((congrArg (fun r : BlockTerm G D => r.1.1) hcu).trans hv₀)
          have hsig : ∀ (K₁ K₂ : {K : ConnBlock G // K.1 ∈ chPs ch}) (h : K₁ = K₂)
              (u₁ : ↥K₁.1.1) (u₂ : ↥K₂.1.1), u₁.1 = u₂.1 →
              (⟨K₁, u₁⟩ : Σ K : {K : ConnBlock G // K.1 ∈ chPs ch}, ↥K.1.1) = ⟨K₂, u₂⟩ := by
            rintro K₁ _ rfl u₁ u₂ hu; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hu))
          exact hsig _ K (Subtype.ext hKeq) _ u rfl
      · intro v hv
        have hc := hch_getR v (Finset.mem_filter.mp hv).2
        set r := getR v (Finset.mem_filter.mp hv).2
        conv_lhs => rw [hc]
        dsimp only
        have hK_mem : r.1.1.1 ∈ chPs ch := Finset.mem_image.mpr ⟨v, Finset.mem_attach _ v, by simp [hc]⟩
        have hheq := hchToF_eq ch hval v r hc ⟨r.1.1, hK_mem⟩ rfl
        have hr_eq : r.1 = ⟨r.1.1, chToF ch ⟨r.1.1, hK_mem⟩⟩ := Sigma.ext rfl hheq.symm
        conv_lhs => rw [hr_eq]

/-! #### 4d. Premise Obligation Without `CarrierClean` & All-Domain Gap A Closures -/

set_option maxHeartbeats 600000 in
/-- **Premise Obligation Without `CarrierClean` (`carrierValid_premise_eq`):**
For ANY two strictly positive parent-local `CrossScopeDistrictModel`s `M₁, M₂` matching a disjoint
premise `(X, Y)` (with `∀ v, 2 ≤ |D.Dom v|`), their row-normalized signed DAG lifts `T₁, T₂`
agree on **EVERY** nonempty `CarrierValid` sub-contraction `A` of `(X.map inl, Y.map inl)`! -/
theorem carrierValid_premise_eq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M₁ M₂ : CrossScopeDistrictModel G D} (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    {T₁ T₂ : SignedDAGModel (expandedDAG G) (expDom G D)}
    (hT₁ : ∀ (P : Finset V) (A_U : Finset U),
      (∀ u : U, (G.uChild₁ u ∈ P ∨ G.uChild₂ u ∈ P) → u ∈ A_U) →
      ∀ o, T₁.QXY (P.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ \ (P.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o =
        M₁.q P (projExpV o))
    (hT₂ : ∀ (P : Finset V) (A_U : Finset U),
      (∀ u : U, (G.uChild₁ u ∈ P ∨ G.uChild₂ u ∈ P) → u ∈ A_U) →
      ∀ o, T₂.QXY (P.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ \ (P.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o =
        M₂.q P (projExpV o))
    {X Y : Finset V} (hDisj : Disjoint X Y)
    (hPrem : ∀ obs, csQuery M₁ X Y obs = csQuery M₂ X Y obs)
    {A : Finset (V ⊕ U)}
    (hValid : CarrierValid (expandedDAG G) (X.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Finset.univ \ Y.map ⟨Sum.inl, Sum.inl_injective⟩) A) :
    ∀ o, T₁.QXY (X.map ⟨Sum.inl, Sum.inl_injective⟩ ∩ A) (Finset.univ \ A) o =
         T₂.QXY (X.map ⟨Sum.inl, Sum.inl_injective⟩ ∩ A) (Finset.univ \ A) o := by
  classical
  set P : Finset V := Finset.univ \ Y
  set A_V : Finset V := Finset.univ.filter (fun v : V => Sum.inl v ∈ A)
  set A_U : Finset U := Finset.univ.filter (fun u : U => Sum.inr u ∈ A)
  have hA_split : A = A_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [A_V, A_U]
  have hAV_subP : A_V ⊆ P := fun v hv => by
    have h1 := hValid.1 (Finset.mem_filter.mp hv).2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right] at h1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h1⟩
  -- Every latent edge `u` touching `A_V` has `u ∈ A_U` AND BOTH endpoints in `A_V`!
  have hAU_cover : ∀ u : U, (G.uChild₁ u ∈ A_V ∨ G.uChild₂ u ∈ A_V) →
      u ∈ A_U ∧ G.uChild₁ u ∈ A_V ∧ G.uChild₂ u ∈ A_V := by
    intro u hor
    have hu_notX : (Sum.inr u : V ⊕ U) ∈ (Finset.univ \ Y.map ⟨Sum.inl, Sum.inl_injective⟩) \
        X.map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
    have h1 := hValid.2.2 (Sum.inr u) hu_notX (Sum.inl (G.uChild₁ u)) (Or.inl rfl)
    have h2 := hValid.2.2 (Sum.inr u) hu_notX (Sum.inl (G.uChild₂ u)) (Or.inr rfl)
    have huA : Sum.inr u ∈ A := by
      rcases hor with h | h
      · exact h1.mpr (Finset.mem_filter.mp h).2
      · exact h2.mpr (Finset.mem_filter.mp h).2
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huA⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.mp huA⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.mp huA⟩⟩
  have hNoLat : NoCrossLatent G A_V (P \ A_V) := by
    intro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    have hcov := hAU_cover u (by rcases hua with h | h <;> [exact Or.inl (h ▸ ha); exact Or.inr (h ▸ ha)])
    rcases hub with h | h
    · exact (Finset.mem_sdiff.mp hb).2 (h ▸ hcov.2.1)
    · exact (Finset.mem_sdiff.mp hb).2 (h ▸ hcov.2.2)
  -- Hidden random vertices `w ∈ P \ X` never cross between `A_V` and `V \ A_V`!
  have hNoCrossDir : ∀ w ∈ P \ X, ∀ c, G.dir w c → (w ∈ A_V ↔ c ∈ A_V) := by
    intro w hw c hdir
    have hw_notX : (Sum.inl w : V ⊕ U) ∈ (Finset.univ \ Y.map ⟨Sum.inl, Sum.inl_injective⟩) \
        X.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      have hwY : w ∉ Y := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2
      have hwX : w ∉ X := (Finset.mem_sdiff.mp hw).2
      simp [hwY, hwX]
    simpa [A_V] using hValid.2.2 (Sum.inl w) hw_notX (Sum.inl c) hdir
  -- Express `T_i.QXY ((X.map inl) ∩ A) (univ \ A) o` as `sumOverSet (A_V \ X) (M_i.q A_V) (projExpV o)`!
  have hT_eq_sum : ∀ (T : SignedDAGModel (expandedDAG G) (expDom G D)) (M : CrossScopeDistrictModel G D),
      (∀ o', T.QXY (A_V.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ \ (A_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o' =
        M.q A_V (projExpV o')) →
      ∀ o, T.QXY (X.map ⟨Sum.inl, Sum.inl_injective⟩ ∩ A) (Finset.univ \ A) o =
        sumOverSet (A_V \ X) (M.q A_V) (projExpV o) := by
    intro T M hT o
    -- Split the sum over `o'` agreeing with `o` on `(X.map inl ∩ A) ∪ (univ \ A)` into:
    -- outer sum over `oV'` on `A_V \ X`, inner sum over `o''` on `A_U`!
    have hK_eq : ((X.map ⟨Sum.inl, Sum.inl_injective⟩ ∩ A) ∪ (Finset.univ \ A)) =
        Finset.univ \ ((A_V \ X).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext x; cases x with
      | inl v => simp [A_V]; tauto
      | inr u => simp [A_U]
    have hK2 : (A_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ \ (A_V.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩))) =
        Finset.univ \ A_U.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x with
      | inl v => simp; tauto
      | inr u => simp
    unfold SignedDAGModel.QXY
    rw [hK_eq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)]
    -- Rewrite via explicit `Equiv` splitting `A_V \ X` and `A_U`!
    let mkO (oV' : ObsAssign D) (oU' : ∀ u : ↥A_U, (expDom G D).Dom (Sum.inr u.1)) :
        ObsAssign (expDom G D) := fun x =>
      match x with
      | Sum.inl v => oV' v
      | Sum.inr u => if hu : u ∈ A_U then oU' ⟨u, hu⟩ else o (Sum.inr u)
    let eSplit : ({ oV' : ObsAssign D // AgreeOn (Finset.univ \ (A_V \ X)) oV' (projExpV o) } ×
        (∀ u : ↥A_U, (expDom G D).Dom (Sum.inr u.1))) ≃
        { o' : ObsAssign (expDom G D) // AgreeOn (Finset.univ \
          ((A_V \ X).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o' o } :=
      { toFun := fun ⟨⟨oV', hoV⟩, oU'⟩ => ⟨mkO oV' oU', fun x hx => by
          cases x with
          | inl v =>
            have hv : v ∉ A_V \ X := fun hm =>
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hm, rfl⟩))
            exact hoV v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
          | inr u =>
            have hu : u ∉ A_U := fun hm =>
              (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u, hm, rfl⟩))
            simp [mkO, hu]⟩
        invFun := fun ⟨o', ho'⟩ =>
          (⟨projExpV o', fun v hv => ho' (Sum.inl v) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp [(Finset.mem_sdiff.mp hv).2]⟩)⟩,
           fun u => o' (Sum.inr u.1))
        left_inv := fun ⟨⟨oV', _⟩, oU'⟩ => Prod.ext (Subtype.ext rfl) (funext fun u => by simp [mkO, u.2])
        right_inv := fun ⟨o', ho'⟩ => Subtype.ext (funext fun x => by
          cases x with
          | inl v => rfl
          | inr u =>
            dsimp only [mkO]; split_ifs with hu
            · rfl
            · exact (ho' (Sum.inr u) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hu]⟩)).symm) }
    rw [show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (expDom G D) =>
            AgreeOn (Finset.univ \ ((A_V \ X).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o' o),
          ∏ x ∈ A, T.f x o') =
        ∑ o' : { o' : ObsAssign (expDom G D) //
            AgreeOn (Finset.univ \ ((A_V \ X).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
              A_U.map ⟨Sum.inr, Sum.inr_injective⟩)) o' o },
          ∏ x ∈ A, T.f x o'.1 from Finset.sum_subtype _ (fun _ => by simp) _,
        ← Fintype.sum_equiv eSplit _ _ (fun _ => rfl), Fintype.sum_prod_type]
    unfold sumOverSet
    rw [show (∑ oV' ∈ Finset.univ.filter (fun oV' : ObsAssign D => AgreeOn (Finset.univ \ (A_V \ X)) oV' (projExpV o)),
          M.q A_V oV') =
        ∑ oV' : { oV' : ObsAssign D // AgreeOn (Finset.univ \ (A_V \ X)) oV' (projExpV o) },
          M.q A_V oV'.1 from Finset.sum_subtype _ (fun _ => by simp) _]
    apply Finset.sum_congr rfl; intro ⟨oV', _⟩ _
    let oBase : ObsAssign (expDom G D) := fun x => match x with | Sum.inl v => oV' v | Sum.inr u => o (Sum.inr u)
    have hq := hT oBase
    unfold SignedDAGModel.QXY at hq
    rw [hK2, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), ← hA_split] at hq
    change _ = M.q A_V (projExpV oBase)
    rw [← hq]
    let eU : (∀ u : ↥A_U, (expDom G D).Dom (Sum.inr u.1)) ≃
        { o' : ObsAssign (expDom G D) // AgreeOn (Finset.univ \ A_U.map ⟨Sum.inr, Sum.inr_injective⟩) o' oBase } :=
      { toFun := fun oU' => ⟨mkO oV' oU', fun x hx => by
          cases x with
          | inl v => rfl
          | inr u =>
            have hu : u ∉ A_U := fun hm => (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨u, hm, rfl⟩)
            simp [mkO, oBase, hu]⟩
        invFun := fun o' u => o'.1 (Sum.inr u.1)
        left_inv := fun oU' => funext fun u => by simp [mkO, u.2]
        right_inv := fun ⟨o', ho'⟩ => Subtype.ext (funext fun x => by
          cases x with
          | inl v => exact (ho' (Sum.inl v) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp⟩)).symm
          | inr u =>
            dsimp only [mkO]; split_ifs with hu
            · rfl
            · exact (ho' (Sum.inr u) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hu]⟩)).symm) }
    rw [show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (expDom G D) =>
            AgreeOn (Finset.univ \ A_U.map ⟨Sum.inr, Sum.inr_injective⟩) o' oBase),
          ∏ x ∈ A, T.f x o') =
        ∑ o' : { o' : ObsAssign (expDom G D) //
            AgreeOn (Finset.univ \ A_U.map ⟨Sum.inr, Sum.inr_injective⟩) o' oBase },
          ∏ x ∈ A, T.f x o'.1 from Finset.sum_subtype _ (fun _ => by simp) _]
    exact Fintype.sum_equiv eU _ _ (fun _ => rfl)
  -- Now prove `∀ obs, sumOverSet (A_V \ X) (M₁.q A_V) obs = sumOverSet (A_V \ X) (M₂.q A_V) obs`
  -- by topological prefix-ratio induction along `L := L_all.filter (· ∈ X)`!
  have hMain : ∀ obs : ObsAssign D,
      sumOverSet (A_V \ X) (M₁.q A_V) obs = sumOverSet (A_V \ X) (M₂.q A_V) obs := by
    have hXP : X ⊆ P := fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩
    rcases G.exists_topo_list P with ⟨L_all, hnd_all, hmem_all, hord_all⟩
    let L := L_all.filter (· ∈ X)
    have hnd : L.Nodup := hnd_all.filter _
    have hmem : ∀ v, v ∈ L ↔ v ∈ X := fun v => by
      simp only [L, List.mem_filter, decide_eq_true_eq, hmem_all]
      exact ⟨fun h => h.2, fun h => ⟨hXP h, h⟩⟩
    have hPref_anc : ∀ m : ℕ, G.ancIn P (CausalModel.listPrefix L m) ∩ X =
        CausalModel.listPrefix L m := by
      intro m
      have hPref_subX : CausalModel.listPrefix L m ⊆ X := fun v hv =>
        (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
      apply Finset.Subset.antisymm _ (Finset.subset_inter (G.subset_ancIn (hPref_subX.trans hXP)) hPref_subX)
      intro v hv
      obtain ⟨hvAnc, hvX⟩ := Finset.mem_inter.mp hv
      rcases G.mem_ancIn_iff.mp hvAnc with ⟨x, hx, _, hpath⟩
      have hxPref : x ∈ CausalModel.listPrefix L m := (Finset.mem_inter.mp hx).1
      have hidx_le : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → L_all.idxOf a ≤ L_all.idxOf x := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp (le_refl _) ?_
        intro p q hpq _ ih
        have hlt := topo_list_idxOf_lt hmem_all hord_all hpq.1 hpq.2.1 hpq.2.2; omega
      have hle_L : L.idxOf v ≤ L.idxOf x := by
        have hfilt_mono : ∀ (l : List V) (p : V → Bool), l.Nodup →
            ∀ a b, a ∈ l.filter p → b ∈ l.filter p → l.idxOf a ≤ l.idxOf b →
            (l.filter p).idxOf a ≤ (l.filter p).idxOf b := by
          intro l p; induction l with
          | nil => intro _ _ _ h; simp at h
          | cons hd tl ih =>
            intro hnd' a b ha hb hle
            rcases List.nodup_cons.mp hnd' with ⟨hnot, hnd_tl⟩
            by_cases hp : p hd = true
            · rw [List.filter_cons_of_pos hp] at ha hb ⊢
              by_cases ha_hd : a = hd
              · subst ha_hd; simp
              · have hb_hd : b ≠ hd := by
                  intro e; subst b
                  have h0 : (hd :: tl).idxOf hd = 0 := List.idxOf_cons_self
                  have hgt : 0 < (hd :: tl).idxOf a := by rw [List.idxOf_cons_ne _ (Ne.symm ha_hd)]; omega
                  omega
                rw [List.idxOf_cons_ne _ (Ne.symm ha_hd), List.idxOf_cons_ne _ (Ne.symm hb_hd)] at hle ⊢
                exact Nat.succ_le_succ (ih hnd_tl a b ((List.mem_cons.mp ha).resolve_left ha_hd)
                  ((List.mem_cons.mp hb).resolve_left hb_hd) (Nat.le_of_succ_le_succ hle))
            · rw [List.filter_cons_of_neg hp] at ha hb ⊢
              have ha_hd : a ≠ hd := fun e => hnot (e ▸ (List.mem_filter.mp ha).1)
              have hb_hd : b ≠ hd := fun e => hnot (e ▸ (List.mem_filter.mp hb).1)
              rw [List.idxOf_cons_ne _ (Ne.symm ha_hd), List.idxOf_cons_ne _ (Ne.symm hb_hd)] at hle
              exact ih hnd_tl a b ha hb (Nat.le_of_succ_le_succ hle)
        exact hfilt_mono L_all (· ∈ X) hnd_all v x ((hmem v).mpr hvX) ((hmem x).mpr (hPref_subX hxPref)) (hidx_le v hpath)
      have hx_lt : L.idxOf x < m := by
        rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hxPref) with ⟨i, hi, heq_i⟩
        have hi_lt : i < L.length := lt_of_lt_of_le hi (List.length_take_le' m L)
        have hget : L[i]'hi_lt = x := by rw [← List.getElem_take (i := i)]; exact heq_i
        have hidx_eq : L.idxOf x = i := by rw [← hget]; exact List.Nodup.idxOf_getElem hnd i hi_lt
        have := List.length_take_le m L; omega
      have hv_lt : L.idxOf v < (L.take m).length := by
        rw [List.length_take]; exact lt_min (lt_of_le_of_lt hle_L hx_lt) (List.idxOf_lt_length_iff.mpr ((hmem v).mpr hvX))
      refine List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨L.idxOf v, hv_lt, ?_⟩)
      rw [List.getElem_take]; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem v).mpr hvX))
    -- For every `m`, `M₁` and `M₂` agree on `sumOverSet (Q_m \ Pref_m) (M_i.q Q_m)`!
    have hPref_eq : ∀ m : ℕ, ∀ obs,
        let Pref := CausalModel.listPrefix L m
        let Q := G.ancIn P Pref
        sumOverSet (Q \ Pref) (M₁.q Q) obs = sumOverSet (Q \ Pref) (M₂.q Q) obs := by
      intro m obs Pref Q
      have hPref_subX : Pref ⊆ X := fun v hv => (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
      have hRel : ∀ (M : CrossScopeDistrictModel G D),
          sumOverSet (Q \ Pref) (M.q Q) obs = sumOverSet (X \ Pref) (csQuery M X Y) obs := by
        intro M
        rw [csQuery_marginalize M hDisj hPref_subX obs,
            csQuery_eq_anc M (Disjoint.mono_left hPref_subX hDisj) obs]
      rw [hRel M₁, hRel M₂]
      exact sumOverSet_congr (fun o' _ => hPrem o')
    -- Factorization of `Q_m` into `(Q_m ∩ A_V)` and `(Q_m \ A_V)`!
    have hFact_m : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) (m : ℕ) (obs : ObsAssign D),
        let Pref := CausalModel.listPrefix L m
        let Q := G.ancIn P Pref
        sumOverSet (Q \ Pref) (M.q Q) obs =
          sumOverSet ((Q ∩ A_V) \ (Pref ∩ A_V)) (M.q (Q ∩ A_V)) obs *
          sumOverSet ((Q \ A_V) \ (Pref \ A_V)) (M.q (Q \ A_V)) obs := by
      intro M hLoc m obs Pref Q
      have hPref_subX : Pref ⊆ X := fun v hv => (hmem v).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
      have hPref_Q : Pref ⊆ Q := G.subset_ancIn (hPref_subX.trans hXP)
      have hU_Q : Q = (Q ∩ A_V) ∪ (Q \ A_V) := by ext v; simp
      have hU_P : Pref = (Pref ∩ A_V) ∪ (Pref \ A_V) := by ext v; simp
      have hDisjQ : Disjoint (Q ∩ A_V) (Q \ A_V) := by
        rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hNL_m : NoCrossLatent G (Q ∩ A_V) (Q \ A_V) := by
        intro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
        have haAV : a ∈ A_V := (Finset.mem_inter.mp ha).2
        have hcov := hAU_cover u (by rcases hua with h | h <;> [exact Or.inl (h ▸ haAV); exact Or.inr (h ▸ haAV)])
        rcases hub with h | h
        · exact (Finset.mem_sdiff.mp hb).2 (h ▸ hcov.2.1)
        · exact (Finset.mem_sdiff.mp hb).2 (h ▸ hcov.2.2)
      have h12 : ∀ v ∈ (Q ∩ A_V) \ (Pref ∩ A_V), ∀ w ∈ Q \ A_V, ¬ G.dir v w := by
        intro v hv w hw hdir
        have hvQ : v ∈ Q := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        have hvAV : v ∈ A_V := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
        have hvNotX : v ∉ X := fun hvX => (Finset.mem_sdiff.mp hv).2
          (Finset.mem_inter.mpr ⟨by change v ∈ CausalModel.listPrefix L m; rw [← hPref_anc m]; exact Finset.mem_inter.mpr ⟨hvQ, hvX⟩, hvAV⟩)
        exact (Finset.mem_sdiff.mp hw).2 ((hNoCrossDir v (Finset.mem_sdiff.mpr ⟨G.ancIn_subset P Pref hvQ, hvNotX⟩) w hdir).mp hvAV)
      have h21 : ∀ v ∈ (Q \ A_V) \ (Pref \ A_V), ∀ w ∈ Q ∩ A_V, ¬ G.dir v w := by
        intro v hv w hw hdir
        have hvQ : v ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
        have hvNotAV : v ∉ A_V := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
        have hvNotX : v ∉ X := fun hvX => (Finset.mem_sdiff.mp hv).2
          (Finset.mem_sdiff.mpr ⟨by change v ∈ CausalModel.listPrefix L m; rw [← hPref_anc m]; exact Finset.mem_inter.mpr ⟨hvQ, hvX⟩, hvNotAV⟩)
        exact hvNotAV ((hNoCrossDir v (Finset.mem_sdiff.mpr ⟨G.ancIn_subset P Pref hvQ, hvNotX⟩) w hdir).mpr (Finset.mem_inter.mp hw).2)
      conv_lhs => rw [hU_Q, hU_P]
      exact csQuery_block_mul' M hLoc (Finset.inter_subset_inter_right hPref_Q)
        (Finset.sdiff_subset_sdiff hPref_Q Finset.Subset.rfl) hDisjQ hNL_m h12 h21 obs
    -- Key incremental property: `Q_{k+1} \ Q_k` lies ENTIRELY in `A_V` if `L[k] ∈ A_V`, else ENTIRELY outside `A_V`!
    have hInc : ∀ k (hk : k < L.length),
        let Q_k := G.ancIn P (CausalModel.listPrefix L k)
        let Q_s := G.ancIn P (CausalModel.listPrefix L (k + 1))
        ∀ v ∈ Q_s \ Q_k, v ∈ A_V ↔ L[k] ∈ A_V := by
      intro k hk Q_k Q_s v hv
      obtain ⟨hvQs, hvNotQk⟩ := Finset.mem_sdiff.mp hv
      rcases G.mem_ancIn_iff.mp hvQs with ⟨x, hx, _, hpath⟩
      have hxPref : x ∈ CausalModel.listPrefix L (k + 1) := (Finset.mem_inter.mp hx).1
      rw [CausalModel.listPrefix_succ hk] at hxPref
      have hxeq : x = L[k] := by
        rcases Finset.mem_insert.mp hxPref with rfl | hx_k
        · rfl
        · exact absurd (G.mem_ancIn_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx_k, (Finset.mem_inter.mp hx).2⟩,
            G.ancIn_subset P _ hvQs, hpath⟩) hvNotQk
      subst hxeq
      -- Walk along `hpath` from `v` to `L[k]`: every vertex strictly before `L[k]` is in `P \ X`!
      have hwalk : ∀ u, Relation.ReflTransGen (G.dirIn P) u L[k] → u ∉ Q_k → (u ∈ A_V ↔ L[k] ∈ A_V) := by
        intro u hp
        refine Relation.ReflTransGen.head_induction_on hp (fun _ => Iff.rfl) ?_
        intro a b hab hbx ih haNotQk
        have hbNotQk : b ∉ Q_k := fun hbQk => haNotQk (G.ancIn_closed hab.1 hbQk hab.2.2)
        have haNotX : a ∉ X := by
          intro haX
          have haQs : a ∈ Q_s := G.mem_ancIn_iff.mpr ⟨L[k], hx, hab.1, Relation.ReflTransGen.head hab hbx⟩
          have haPref : a ∈ CausalModel.listPrefix L (k + 1) := (hPref_anc (k + 1)) ▸ Finset.mem_inter.mpr ⟨haQs, haX⟩
          rw [CausalModel.listPrefix_succ hk] at haPref
          rcases Finset.mem_insert.mp haPref with rfl | ha_k
          · exact G.acyclic L[k] (Relation.TransGen.head' hab.2.2
              (Relation.ReflTransGen.mono (fun _ _ h => h.2.2) _ _ hbx))
          · exact haNotQk (G.subset_ancIn ((fun z hz => hXP ((hmem z).mp (List.mem_of_mem_take (List.mem_toFinset.mp hz)))) ) ha_k)
        exact (hNoCrossDir a (Finset.mem_sdiff.mpr ⟨hab.1, haNotX⟩) b hab.2.2).trans (ih hbNotQk)
      exact hwalk v hpath hvNotQk
    -- Induction on `m ≤ L.length`!
    have hind : ∀ m : ℕ, m ≤ L.length → ∀ obs,
        let Pref := CausalModel.listPrefix L m
        let Q := G.ancIn P Pref
        sumOverSet ((Q ∩ A_V) \ (Pref ∩ A_V)) (M₁.q (Q ∩ A_V)) obs =
        sumOverSet ((Q ∩ A_V) \ (Pref ∩ A_V)) (M₂.q (Q ∩ A_V)) obs := by
      intro m
      induction m with
      | zero =>
        intro _ obs
        have h0 : CausalModel.listPrefix L 0 = ∅ := CausalModel.listPrefix_zero L
        have hQ0 : G.ancIn P ∅ = ∅ := by ext v; simp [SemiMarkovianGraph.mem_ancIn_iff]
        simp only [h0, hQ0, Finset.empty_inter, Finset.sdiff_self, sumOverSet_empty]
        have hq0 : ∀ M : CrossScopeDistrictModel G D, M.q ∅ obs = 1 := fun M => by
          have := M.districtFactor ∅ obs
          have hc0 : G.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
          rw [hc0, Finset.prod_empty] at this; exact this
        rw [hq0 M₁, hq0 M₂]
      | succ k ih =>
        intro hk obs
        have hk_lt : k < L.length := Nat.lt_of_succ_le hk
        set Pref_k := CausalModel.listPrefix L k
        set Pref_s := CausalModel.listPrefix L (k + 1)
        set Q_k := G.ancIn P Pref_k
        set Q_s := G.ancIn P Pref_s
        have hQk_sub : Q_k ⊆ Q_s := fun v hv => by
          rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, hvP, hp⟩
          exact G.mem_ancIn_iff.mpr ⟨x, Finset.mem_inter.mpr
            ⟨by rw [show Pref_s = insert L[k] Pref_k from CausalModel.listPrefix_succ hk_lt]
                exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩, hvP, hp⟩
        by_cases hvA : L[k] ∈ A_V
        · -- `L[k] ∈ A_V`: `Q_s \ A_V = Q_k \ A_V` and `Pref_s \ A_V = Pref_k \ A_V`!
          have hQs_diff : Q_s \ A_V = Q_k \ A_V := by
            ext v; simp only [Finset.mem_sdiff]
            constructor
            · rintro ⟨hvQs, hvNotA⟩
              by_cases hvQk : v ∈ Q_k
              · exact ⟨hvQk, hvNotA⟩
              · exact absurd ((hInc k hk_lt v (Finset.mem_sdiff.mpr ⟨hvQs, hvQk⟩)).mpr hvA) hvNotA
            · rintro ⟨hvQk, hvNotA⟩; exact ⟨hQk_sub hvQk, hvNotA⟩
          have hPs_diff : Pref_s \ A_V = Pref_k \ A_V := by
            ext v; simp only [Pref_s, CausalModel.listPrefix_succ hk_lt, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hv, hvNotA⟩
              · exact absurd hvA hvNotA
              · exact ⟨hv, hvNotA⟩
            · rintro ⟨hv, hvNotA⟩; exact ⟨Or.inr hv, hvNotA⟩
          have hEq_k := hPref_eq k obs
          have hEq_s := hPref_eq (k + 1) obs
          dsimp only at hEq_k hEq_s
          rw [hFact_m M₁ hLoc₁ k obs, hFact_m M₂ hLoc₂ k obs] at hEq_k
          rw [hFact_m M₁ hLoc₁ (k + 1) obs, hFact_m M₂ hLoc₂ (k + 1) obs, hQs_diff, hPs_diff] at hEq_s
          have hIH := ih (Nat.le_of_lt hk_lt) obs
          dsimp only at hIH
          have hposA : 0 < sumOverSet ((Q_k ∩ A_V) \ (Pref_k ∩ A_V)) (M₁.q (Q_k ∩ A_V)) obs :=
            sumOverSet_pos (fun o' => M₁.pos _ o') obs
          have hposB : 0 < sumOverSet ((Q_k \ A_V) \ (Pref_k \ A_V)) (M₁.q (Q_k \ A_V)) obs :=
            sumOverSet_pos (fun o' => M₁.pos _ o') obs
          rw [← hIH] at hEq_k
          have hB_eq := mul_left_cancel₀ (ne_of_gt hposA) hEq_k
          rw [← hB_eq] at hEq_s
          exact mul_right_cancel₀ (ne_of_gt hposB) hEq_s
        · -- `L[k] ∉ A_V`: `Q_s ∩ A_V = Q_k ∩ A_V` and `Pref_s ∩ A_V = Pref_k ∩ A_V`!
          have hQs_inter : Q_s ∩ A_V = Q_k ∩ A_V := by
            ext v; simp only [Finset.mem_inter]
            constructor
            · rintro ⟨hvQs, hvAV⟩
              by_cases hvQk : v ∈ Q_k
              · exact ⟨hvQk, hvAV⟩
              · exact absurd ((hInc k hk_lt v (Finset.mem_sdiff.mpr ⟨hvQs, hvQk⟩)).mp hvAV) hvA
            · rintro ⟨hvQk, hvAV⟩; exact ⟨hQk_sub hvQk, hvAV⟩
          have hPs_inter : Pref_s ∩ A_V = Pref_k ∩ A_V := by
            ext v; simp only [Pref_s, CausalModel.listPrefix_succ hk_lt, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hv, hvAV⟩
              · exact absurd hvAV hvA
              · exact ⟨hv, hvAV⟩
            · rintro ⟨hv, hvAV⟩; exact ⟨Or.inr hv, hvAV⟩
          dsimp only
          rw [show G.ancIn P (CausalModel.listPrefix L (k + 1)) ∩ A_V = Q_k ∩ A_V from hQs_inter,
              show CausalModel.listPrefix L (k + 1) ∩ A_V = Pref_k ∩ A_V from hPs_inter]
          exact ih (Nat.le_of_lt hk_lt) obs
    -- Evaluate `hind` at `m = L.length`, where `Pref = X` and `A_V ⊆ Q = G.ancIn P X`!
    intro obs
    have hfull : CausalModel.listPrefix L L.length = X := by
      rw [CausalModel.listPrefix_length]; ext v; simp [hmem]
    have hAV_subQ : A_V ⊆ G.ancIn P X := by
      by_contra hnot
      have hne : (A_V \ G.ancIn P X).Nonempty := Finset.sdiff_nonempty.mpr hnot
      rcases G.exists_sink_of_nonempty hne with ⟨v_max, hv_mem, hsink⟩
      obtain ⟨hvAV, hvNotQ⟩ := Finset.mem_sdiff.mp hv_mem
      have hvP : v_max ∈ P := hAV_subP hvAV
      have hvNotX : v_max ∉ X := fun hvX => hvNotQ (G.subset_ancIn hXP hvX)
      -- Show `(expandedDAG G).ch (Sum.inl v_max) = ∅`, contradicting `hValid.2.1`!
      have hch_empty : (expandedDAG G).ch (Sum.inl v_max) = ∅ := by
        ext y; simp only [SemiMarkovianGraph.ch, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        cases y with
        | inr u => exact id
        | inl c =>
          intro hdir
          have hcAV : c ∈ A_V := (hNoCrossDir v_max (Finset.mem_sdiff.mpr ⟨hvP, hvNotX⟩) c hdir).mp hvAV
          by_cases hcQ : c ∈ G.ancIn P X
          · exact hvNotQ (G.ancIn_closed hvP hcQ hdir)
          · exact hsink c (Finset.mem_sdiff.mpr ⟨hcAV, hcQ⟩) hdir
      have hv_in : (Sum.inl v_max : V ⊕ U) ∈ (Finset.univ \ Y.map ⟨Sum.inl, Sum.inl_injective⟩) \
          X.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        have hvY : v_max ∉ Y := (Finset.mem_sdiff.mp hvP).2
        simp [hvY, hvNotX]
      exact hValid.2.1 (Sum.inl v_max) hv_in hch_empty (Finset.mem_filter.mp hvAV).2
    have h := hind L.length (le_refl _) obs
    dsimp only at h
    rw [hfull, Finset.inter_eq_right.mpr hAV_subQ] at h
    have hsd : A_V \ (X ∩ A_V) = A_V \ X := by ext v; simp
    rwa [hsd] at h
  intro o
  rw [hT_eq_sum T₁ M₁ (hT₁ A_V A_U (fun u hu => (hAU_cover u hu).1)) o,
      hT_eq_sum T₂ M₂ (hT₂ A_V A_U (fun u hu => (hAU_cover u hu).1)) o]
  exact hMain (projExpV o)

set_option maxHeartbeats 600000 in
/-- **Headline Theorem 4a (All-Domain Gap A Closure for Valid-Carrier Targets):**
On **ANY** finite semi-Markovian ADMG `G`, for **ANY** disjoint premise family `𝒟` and **ANY**
disjoint target `(X_T, Y_T)` whose full target carrier `P_T := univ \ Y_T.map inl` is valid on
`expandedDAG G`, positive SEM identifiability and cross-scope district-model identifiability
COINCIDE over all finite domains:
`PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T`! -/
theorem validCarrier_PGIdentifiable_iff_crossScope {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hDisjT : Disjoint X_T Y_T)
    (hValidT : CarrierValid (expandedDAG G)
      (X_T.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Finset.univ \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Finset.univ \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩)) :
    PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  constructor
  · intro hid
    by_contra hnotCS
    unfold CrossScopeIdentifiable CrossScopeIdentifiableOn at hnotCS
    push Not at hnotCS
    rcases hnotCS with ⟨D, M₁, M₂, hLoc₁, hLoc₂, hAgree, o₀, hNe⟩
    -- Double `D` so `∀ v, 2 ≤ |D2.Dom v|`!
    let D2 := doubleDom D
    let M₁' := doubleCrossScope M₁
    let M₂' := doubleCrossScope M₂
    have hLoc₁' := doubleCrossScope_isParentLocal M₁ hLoc₁
    have hLoc₂' := doubleCrossScope_isParentLocal M₂ hLoc₂
    have hAgree' : ∀ p ∈ 𝒟, ∀ o, csQuery M₁' p.1 p.2 o = csQuery M₂' p.1 p.2 o := by
      intro p hp o
      rw [csQuery_doubleCrossScope M₁ (hDisjD p hp) o, csQuery_doubleCrossScope M₂ (hDisjD p hp) o,
          hAgree p hp (projDouble o)]
    let o₀' : ObsAssign D2 := fun v => (o₀ v, false)
    have hNe' : csQuery M₁' X_T Y_T o₀' ≠ csQuery M₂' X_T Y_T o₀' := by
      rw [csQuery_doubleCrossScope M₁ hDisjT o₀', csQuery_doubleCrossScope M₂ hDisjT o₀']
      intro heq
      have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ X_T.card := by positivity
      exact hNe (mul_left_cancel₀ (ne_of_gt hpos) heq)
    -- Lift `M₁', M₂'` to row-normalized `SignedDAGModel (expandedDAG G) (expDom G D2)`!
    rcases crossScope_to_rowNorm_signedDAG (doubleDom_card_ge_two D) M₁' hLoc₁' with ⟨T₁, hT₁⟩
    rcases crossScope_to_rowNorm_signedDAG (doubleDom_card_ge_two D) M₂' hLoc₂' with ⟨T₂, hT₂⟩
    -- Map `𝒟` to `expandedDAG G`!
    let 𝒟_exp : Finset (Finset (V ⊕ U) × Finset (V ⊕ U)) :=
      𝒟.image (fun p => (p.1.map ⟨Sum.inl, Sum.inl_injective⟩, p.2.map ⟨Sum.inl, Sum.inl_injective⟩))
    have hPrem_exp : ∀ p ∈ 𝒟_exp, ∀ A, A.Nonempty →
        CarrierValid (expandedDAG G) p.1 (Finset.univ \ p.2) A →
        ∀ o, T₁.QXY (p.1 ∩ A) (Finset.univ \ A) o = T₂.QXY (p.1 ∩ A) (Finset.univ \ A) o := by
      intro p hp A _ hVal o
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact carrierValid_premise_eq hLoc₁' hLoc₂' hT₁ hT₂ (hDisjD q hq) (hAgree' q hq) hVal o
    -- Target separation in `(T₁, T₂)`:
    have hTarg_exp : ∃ o, T₁.QXY (X_T.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) o ≠
        T₂.QXY (X_T.map ⟨Sum.inl, Sum.inl_injective⟩) (Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) o := by
      let o_exp : ObsAssign (expDom G D2) := fun x => match x with
        | Sum.inl v => o₀' v
        | Sum.inr _ => fun _ => false
      refine ⟨o_exp, ?_⟩
      -- Show `T_i.QXY (X_T.map inl) (Y_T.map inl) o_exp = csQuery M_i' X_T Y_T o₀'`!
      have hRel_T : ∀ (T : SignedDAGModel (expandedDAG G) (expDom G D2))
          (M : CrossScopeDistrictModel G D2),
          (∀ o', T.QXY ((Finset.univ \ Y_T).map ⟨Sum.inl, Sum.inl_injective⟩)
            ((Finset.univ : Finset (V ⊕ U)) \ ((Finset.univ \ Y_T).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                            (Finset.univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩)) o' =
            M.q (Finset.univ \ Y_T) (projExpV o')) →
          T.QXY (X_T.map ⟨Sum.inl, Sum.inl_injective⟩) (Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) o_exp =
          csQuery M X_T Y_T o₀' := by
        intro T M hT
        have hA_eq : (Finset.univ : Finset (V ⊕ U)) \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩ =
            (Finset.univ \ Y_T).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ : Finset U).map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext x; cases x <;> simp
        -- Apply the exact same splitting as in `carrierValid_premise_eq` with `A = univ \ Y_T.map inl`!
        have hSD : (Finset.univ : Finset (V ⊕ U)) \ ((Finset.univ : Finset (V ⊕ U)) \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) =
            Y_T.map ⟨Sum.inl, Sum.inl_injective⟩ := Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
        -- Split `AgreeOn (X_T.map inl ∪ Y_T.map inl)` into `oV'` on `(V \ Y_T) \ X_T` and `oU'` on `U`!
        unfold SignedDAGModel.QXY csQuery sumOverSet
        let mkO (oV' : ObsAssign D2) (oU' : ∀ u : U, (expDom G D2).Dom (Sum.inr u)) :
            ObsAssign (expDom G D2) := fun x => match x with | Sum.inl v => oV' v | Sum.inr u => oU' u
        let eS : ({ oV' : ObsAssign D2 // AgreeOn (Finset.univ \ ((Finset.univ \ Y_T) \ X_T)) oV' o₀' } ×
            (∀ u : U, (expDom G D2).Dom (Sum.inr u))) ≃
            { o' : ObsAssign (expDom G D2) //
              AgreeOn (X_T.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) o' o_exp } :=
          { toFun := fun ⟨⟨oV', hoV⟩, oU'⟩ => ⟨mkO oV' oU', fun x hx => by
              cases x with
              | inl v =>
                have hv : v ∈ Finset.univ \ ((Finset.univ \ Y_T) \ X_T) := by
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => ?_⟩
                  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
                  have hnotY : v ∉ Y_T := (Finset.mem_sdiff.mp h1).2
                  rcases Finset.mem_union.mp hx with hX | hY
                  · rcases Finset.mem_map.mp hX with ⟨w, hw, he⟩; cases he; exact h2 hw
                  · rcases Finset.mem_map.mp hY with ⟨w, hw, he⟩; cases he; exact hnotY hw
                exact hoV v hv
              | inr u =>
                rcases Finset.mem_union.mp hx with hX | hY
                · rcases Finset.mem_map.mp hX with ⟨_, _, he⟩; cases he
                · rcases Finset.mem_map.mp hY with ⟨_, _, he⟩; cases he⟩
            invFun := fun ⟨o', ho'⟩ =>
              (⟨projExpV o', fun v hv => ho' (Sum.inl v) (by
                  have hnot := (Finset.mem_sdiff.mp hv).2
                  by_cases hY : v ∈ Y_T
                  · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v, hY, rfl⟩)
                  · by_cases hX : v ∈ X_T
                    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hX, rfl⟩)
                    · exact absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hY⟩, hX⟩) hnot)⟩,
               fun u => o' (Sum.inr u))
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨o', _⟩ => Subtype.ext (funext fun x => by cases x <;> rfl) }
        rw [show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (expDom G D2) =>
                AgreeOn (X_T.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) o' o_exp),
              ∏ x ∈ Finset.univ \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩, T.f x o') =
            ∑ o' : { o' : ObsAssign (expDom G D2) //
                AgreeOn (X_T.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) o' o_exp },
              ∏ x ∈ Finset.univ \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩, T.f x o'.1 from
              Finset.sum_subtype _ (fun _ => by simp) _,
            ← Fintype.sum_equiv eS _ _ (fun _ => rfl), Fintype.sum_prod_type,
            show (∑ oV' ∈ Finset.univ.filter (fun oV' : ObsAssign D2 =>
                AgreeOn (Finset.univ \ ((Finset.univ \ Y_T) \ X_T)) oV' o₀'), M.q (Finset.univ \ Y_T) oV') =
            ∑ oV' : { oV' : ObsAssign D2 // AgreeOn (Finset.univ \ ((Finset.univ \ Y_T) \ X_T)) oV' o₀' },
              M.q (Finset.univ \ Y_T) oV'.1 from Finset.sum_subtype _ (fun _ => by simp) _]
        apply Finset.sum_congr rfl; intro ⟨oV', _⟩ _
        let oBase : ObsAssign (expDom G D2) := fun x => match x with | Sum.inl v => oV' v | Sum.inr _ => fun _ => false
        have hq := hT oBase
        unfold SignedDAGModel.QXY at hq
        rw [← hA_eq, hSD] at hq
        have hK3 : ((Finset.univ \ Y_T).map ⟨(Sum.inl : V → V ⊕ U), Sum.inl_injective⟩ ∪
            Y_T.map ⟨(Sum.inl : V → V ⊕ U), Sum.inl_injective⟩) =
            (Finset.univ : Finset V).map ⟨(Sum.inl : V → V ⊕ U), Sum.inl_injective⟩ := by
          ext x; cases x <;> simp; tauto
        rw [hK3] at hq
        change _ = M.q (Finset.univ \ Y_T) (projExpV oBase)
        rw [← hq]
        let eU : (∀ u : U, (expDom G D2).Dom (Sum.inr u)) ≃
            { o' : ObsAssign (expDom G D2) // AgreeOn (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) o' oBase } :=
          { toFun := fun oU' => ⟨mkO oV' oU', fun x hx => by
              cases x with | inl v => rfl | inr u => simp at hx⟩
            invFun := fun o' u => o'.1 (Sum.inr u)
            left_inv := fun _ => rfl
            right_inv := fun ⟨o', ho'⟩ => Subtype.ext (funext fun x => by
              cases x with
              | inl v => exact (ho' (Sum.inl v) (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)).symm
              | inr u => rfl) }
        rw [show (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (expDom G D2) =>
                AgreeOn (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) o' oBase),
              ∏ x ∈ Finset.univ \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩, T.f x o') =
            ∑ o' : { o' : ObsAssign (expDom G D2) // AgreeOn (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩) o' oBase },
              ∏ x ∈ Finset.univ \ Y_T.map ⟨Sum.inl, Sum.inl_injective⟩, T.f x o'.1 from
              Finset.sum_subtype _ (fun _ => by simp) _]
        exact Fintype.sum_equiv eU _ _ (fun _ => rfl)
      rw [hRel_T T₁ M₁' (hT₁ _ Finset.univ (fun _ _ => Finset.mem_univ _)),
          hRel_T T₂ M₂' (hT₂ _ Finset.univ (fun _ _ => Finset.mem_univ _))]
      exact hNe'
    -- Apply Module #76 (`signed_dag_twin_to_positive_general`)!
    have hnotPG_exp : ¬ PGIdentifiable (expandedDAG G) 𝒟_exp
        (X_T.map ⟨Sum.inl, Sum.inl_injective⟩) (Y_T.map ⟨Sum.inl, Sum.inl_injective⟩) :=
      signed_dag_twin_to_positive_general hValidT T₁ T₂ hPrem_exp hTarg_exp
    -- Rehide `U` to refute `PGIdentifiable G 𝒟 X_T Y_T`!
    apply hnotPG_exp
    intro D_exp N₁ N₂ hpos₁ hpos₂ hAgree_exp o_exp
    let oV : ObsAssign (rehideDom (D_exp := D_exp)) := fun v => o_exp (Sum.inl v)
    let lU0 : ∀ u : U, D_exp.Dom (Sum.inr u) := fun u => o_exp (Sum.inr u)
    have hcomb : combineExpObs oV lU0 = o_exp := funext fun x => by cases x <;> rfl
    rw [← hcomb, ← rehideExpandedModel_QXY N₁, ← rehideExpandedModel_QXY N₂]
    exact hid (rehideDom (D_exp := D_exp)) (rehideExpandedModel N₁) (rehideExpandedModel N₂)
      (rehideExpandedModel_isPositive hpos₁) (rehideExpandedModel_isPositive hpos₂)
      (fun p hp o' => by
        rw [rehideExpandedModel_QXY N₁ p.1 p.2 o' lU0, rehideExpandedModel_QXY N₂ p.1 p.2 o' lU0]
        exact hAgree_exp _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩) (combineExpObs o' lU0)) oV
  · exact CrossScopeIdentifiable.imp_PGIdentifiable

/-! #### 4e. Observational-Target Pruning & Restoration (`obsTarget_PGIdentifiable_iff_crossScope`) -/

/-- Induced sub-ADMG on an ancestral vertex subset `S ⊆ V` (`paOut G S = ∅`) with bidirected
edges `U_S := {u : U // G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S}`. -/
private def inducedADMG (G : SemiMarkovianGraph V U) (S : Finset V) :
    SemiMarkovianGraph ↥S {u : U // G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S} where
  dir a b := G.dir a.1 b.1
  decDir a b := G.decDir a.1 b.1
  uChild₁ u := ⟨G.uChild₁ u.1, u.2.1⟩
  uChild₂ u := ⟨G.uChild₂ u.1, u.2.2⟩
  uChild_ne u h := G.uChild_ne u.1 (congrArg Subtype.val h)
  acyclic v h := by
    have hlift : ∀ a b : ↥S, Relation.TransGen (fun x y : ↥S => G.dir x.1 y.1) a b →
        Relation.TransGen G.dir a.1 b.1 := by
      intro a b hab; induction hab with
      | single h1 => exact Relation.TransGen.single h1
      | tail _ h2 ih => exact Relation.TransGen.tail ih h2
    exact G.acyclic v.1 (hlift v v h)

/-- **HEADLINE THEOREM 4b (All-Domain Gap A Closure for ALL Observational Targets):**
On **EVERY** finite semi-Markovian ADMG `G`, for **ANY** disjoint premise family `𝒟` (with
arbitrary partial interventional premises!) and **ANY** observational target `(X_T, ∅)`:
**`PGIdentifiable G 𝒟 X_T ∅ ↔ CrossScopeIdentifiable G 𝒟 X_T ∅`**! -/
theorem obsTarget_PGIdentifiable_iff_crossScope {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X_T : Finset V}
    (hDisjD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G 𝒟 X_T ∅ ↔ CrossScopeIdentifiable G 𝒟 X_T ∅ := by
  classical
  constructor
  · intro hid
    by_contra hnotCS
    unfold CrossScopeIdentifiable CrossScopeIdentifiableOn at hnotCS
    push Not at hnotCS
    rcases hnotCS with ⟨D, M₁, M₂, hLoc₁, hLoc₂, hAgree, o₀, hNe⟩
    set S : Finset V := G.ancIn Finset.univ X_T
    have hXS : X_T ⊆ S := G.subset_ancIn (Finset.subset_univ X_T)
    -- `S` is ancestral in `G`: `∀ w ∈ V, ∀ s ∈ S, G.dir w s → w ∈ S`!
    have hS_anc : ∀ w, ∀ s ∈ S, G.dir w s → w ∈ S := fun w s hs hws =>
      G.ancIn_closed (Finset.mem_univ w) hs hws
    let G_S := inducedADMG G S
    let D_S : ObsDomain ↥S :=
      { Dom := fun v => D.Dom v.1
        fin := fun v => D.fin v.1
        dec := fun v => D.dec v.1
        nonempty := fun v => D.nonempty v.1 }
    let liftObs (o : ObsAssign D_S) : ObsAssign D := fun v =>
      if hv : v ∈ S then o ⟨v, hv⟩ else o₀ v
    let restrObs (o : ObsAssign D) : ObsAssign D_S := fun v => o v.1
    -- Restrict any parent-local `CrossScopeDistrictModel G D` to `G_S`!
    let restrCS (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M) :
        CrossScopeDistrictModel G_S D_S :=
      { q := fun P_S o => M.q (P_S.image Subtype.val) (liftObs o)
        pos := fun P_S o => M.pos _ _
        districtFactor := fun P_S o => by
          rw [M.districtFactor (P_S.image Subtype.val) (liftObs o)]
          -- Bijection between `G_S.ccomps P_S` and `G.ccomps (P_S.image Subtype.val)`!
          have hcc_eq : (G_S.ccomps P_S).image (fun K => K.image Subtype.val) =
              G.ccomps (P_S.image Subtype.val) := by
            have hccOf : ∀ v ∈ P_S, (G_S.ccompOf P_S v).image Subtype.val =
                G.ccompOf (P_S.image Subtype.val) v.1 := by
              intro v hv
              ext w; simp only [Finset.mem_image]
              rw [G.mem_ccompOf_iff]
              constructor
              · rintro ⟨w', hw', rfl⟩
                rw [G_S.mem_ccompOf_iff] at hw'
                refine ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
                have hlift : ∀ x y, Relation.ReflTransGen (G_S.biAdjIn P_S) x y →
                    Relation.ReflTransGen (G.biAdjIn (P_S.image Subtype.val)) x.1 y.1 := by
                  intro x y hp; induction hp with
                  | refl => exact Relation.ReflTransGen.refl
                  | @tail a b _ hab ih =>
                    rcases hab with ⟨ha, hb, u, h⟩
                    exact Relation.ReflTransGen.tail ih
                      ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, Finset.mem_image.mpr ⟨b, hb, rfl⟩, u.1,
                        by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                           · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                           · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
                exact hlift v w' hw'.2
              · rintro ⟨_, hp⟩
                have hdown : ∀ y, Relation.ReflTransGen (G.biAdjIn (P_S.image Subtype.val)) v.1 y →
                    ∃ y' : ↥S, y'.1 = y ∧ y' ∈ P_S ∧ Relation.ReflTransGen (G_S.biAdjIn P_S) v y' := by
                  intro y hpy; induction hpy with
                  | refl => exact ⟨v, rfl, hv, Relation.ReflTransGen.refl⟩
                  | @tail a b _ hab ih =>
                    rcases ih with ⟨a', rfl, ha', hpa'⟩
                    rcases Finset.mem_image.mp hab.2.1 with ⟨b', hb', rfl⟩
                    rcases hab.2.2 with ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                    · have huS : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := ⟨h1 ▸ a'.2, h2 ▸ b'.2⟩
                      exact ⟨b', rfl, hb', Relation.ReflTransGen.tail hpa'
                        ⟨ha', hb', ⟨u, huS⟩, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩⟩
                    · have huS : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := ⟨h1 ▸ b'.2, h2 ▸ a'.2⟩
                      exact ⟨b', rfl, hb', Relation.ReflTransGen.tail hpa'
                        ⟨ha', hb', ⟨u, huS⟩, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩⟩
                rcases hdown w hp with ⟨w', rfl, _, hpw'⟩
                exact ⟨w', G_S.mem_ccompOf_iff.mpr ⟨hv, hpw'⟩, rfl⟩
            ext K; simp only [Finset.mem_image, SemiMarkovianGraph.ccomps]
            constructor
            · rintro ⟨K', ⟨v, hv, rfl⟩, rfl⟩
              exact ⟨v.1, ⟨v, hv, rfl⟩, (hccOf v hv).symm⟩
            · rintro ⟨x, hx, rfl⟩
              rcases hx with ⟨v, hv, rfl⟩
              exact ⟨G_S.ccompOf P_S v, ⟨v, hv, rfl⟩, hccOf v hv⟩
          rw [← hcc_eq, Finset.prod_image (fun K₁ _ K₂ _ h => by
            ext x; have := congrArg (fun T => x.1 ∈ T) h
            simpa [Finset.mem_image] using this)]
        ancMarginal := fun {P_S A_S} hAP hAnc o => by
          have hAnc_G : G.ancIn (P_S.image Subtype.val) (A_S.image Subtype.val) = A_S.image Subtype.val := by
            apply Finset.Subset.antisymm _ (G.subset_ancIn (Finset.image_subset_image hAP))
            intro x hx
            rcases G.mem_ancIn_iff.mp hx with ⟨y, hy, hxP, hp⟩
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hy).1 with ⟨y', hy', rfl⟩
            rcases Finset.mem_image.mp hxP with ⟨x', hx', rfl⟩
            have hdown : ∀ a, Relation.ReflTransGen (G.dirIn (P_S.image Subtype.val)) a y'.1 →
                ∀ a' : ↥S, a'.1 = a → a' ∈ P_S → Relation.ReflTransGen (G_S.dirIn P_S) a' y' := by
              intro a hpa
              refine Relation.ReflTransGen.head_induction_on hpa (fun a' heq _ => by
                have : a' = y' := Subtype.ext heq; subst this; exact Relation.ReflTransGen.refl) ?_
              intro p q hpq _ ih p' hp'eq hp'P
              rcases Finset.mem_image.mp hpq.2.1 with ⟨q', hq'P, rfl⟩
              have hdir' : G_S.dir p' q' := by show G.dir p'.1 q'.1; rw [hp'eq]; exact hpq.2.2
              exact Relation.ReflTransGen.head ⟨hp'P, hq'P, hdir'⟩ (ih q' rfl hq'P)
            have hx'A : x' ∈ A_S := by
              rw [← hAnc]
              exact G_S.mem_ancIn_iff.mpr ⟨y', Finset.mem_inter.mpr ⟨hy', hAP hy'⟩, hx', hdown _ hp x' rfl hx'⟩
            exact Finset.mem_image.mpr ⟨x', hx'A, rfl⟩
          have hmarg := M.ancMarginal (Finset.image_subset_image hAP) hAnc_G (liftObs o)
          rw [← hmarg]
          have hsd : (P_S.image Subtype.val) \ (A_S.image Subtype.val) = (P_S \ A_S).image Subtype.val := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_image]
            constructor
            · rintro ⟨⟨v, hvP, rfl⟩, hnot⟩; exact ⟨v, ⟨hvP, fun hvA => hnot ⟨v, hvA, rfl⟩⟩, rfl⟩
            · rintro ⟨v, ⟨hvP, hvA⟩, rfl⟩; exact ⟨⟨v, hvP, rfl⟩, fun ⟨w, hwA, heq⟩ => hvA ((Subtype.ext heq) ▸ hwA)⟩
          rw [hsd]
          -- Induct on `Z_S = P_S \ A_S` to equate `sumOverSet Z_S` on `D_S` with `sumOverSet (Z_S.image val)` on `D`!
          have hsum_lift : ∀ (Z_S : Finset ↥S) (o' : ObsAssign D_S),
              sumOverSet Z_S (fun o'' => M.q (P_S.image Subtype.val) (liftObs o'')) o' =
              sumOverSet (Z_S.image Subtype.val) (M.q (P_S.image Subtype.val)) (liftObs o') := by
            intro Z_S
            induction Z_S using Finset.induction_on with
            | empty => intro o'; simp [sumOverSet_empty]
            | @insert w Z' hw ih =>
              intro o'
              have hw_img : w.1 ∉ Z'.image Subtype.val := fun h => by
                rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩; exact hw ((Subtype.ext heq) ▸ hu)
              rw [Finset.image_insert, sumOverSet_insert hw, sumOverSet_insert hw_img]
              apply Finset.sum_congr rfl; intro x _
              rw [ih (Function.update o' w x)]
              congr 1; funext v
              by_cases hvS : v ∈ S
              · by_cases hvw : (⟨v, hvS⟩ : ↥S) = w
                · have hv_eq : v = w.1 := congrArg Subtype.val hvw
                  subst hv_eq; simp [liftObs, Function.update_self]
                · have hv_ne : v ≠ w.1 := fun e => hvw (Subtype.ext e)
                  simp [liftObs, hvS, Function.update_of_ne hvw, Function.update_of_ne hv_ne]
              · have hv_ne : v ≠ w.1 := fun e => hvS (e ▸ w.2)
                simp [liftObs, hvS, Function.update_of_ne hv_ne]
          exact hsum_lift (P_S \ A_S) o }
    have hrestr_loc : ∀ M (hLoc : IsParentLocal M), IsParentLocal (restrCS M hLoc) := by
      intro M hLoc P_S o₁ o₂ hag
      apply hLoc (P_S.image Subtype.val) (liftObs o₁) (liftObs o₂)
      intro v hv
      have hvS : v ∈ S := by
        rcases Finset.mem_union.mp hv with hvP | hvPa
        · rcases Finset.mem_image.mp hvP with ⟨w, _, rfl⟩; exact w.2
        · obtain ⟨_, w, hwP, hdir⟩ := Finset.mem_filter.mp hvPa
          rcases Finset.mem_image.mp hwP with ⟨w', _, rfl⟩
          exact hS_anc v w'.1 w'.2 hdir
      dsimp only [liftObs]; rw [dite_eq_left hvS, dite_eq_left hvS]
      apply hag ⟨v, hvS⟩
      rcases Finset.mem_union.mp hv with hvP | hvPa
      · rcases Finset.mem_image.mp hvP with ⟨w, hwP, heq⟩
        exact Finset.mem_union_left _ (by have : w = ⟨v, hvS⟩ := Subtype.ext heq; exact this ▸ hwP)
      · obtain ⟨_, w, hwP, hdir⟩ := Finset.mem_filter.mp hvPa
        rcases Finset.mem_image.mp hwP with ⟨w', hw'P, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw'P, hdir⟩)
    -- Restricted premises `𝒟_S := {(X ∩ S, Y ∩ S) | (X, Y) ∈ 𝒟}` and target `(X_T_S, ∅)`!
    let 𝒟_S : Finset (Finset ↥S × Finset ↥S) :=
      𝒟.image (fun p => (p.1.subtype (· ∈ S), p.2.subtype (· ∈ S)))
    let X_T_S : Finset ↥S := X_T.subtype (· ∈ S)
    have hDisjD_S : ∀ p ∈ 𝒟_S, Disjoint p.1 p.2 := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [Finset.disjoint_left]; intro v h1 h2
      exact Finset.disjoint_left.mp (hDisjD q hq) (Finset.mem_subtype.mp h1) (Finset.mem_subtype.mp h2)
    -- Verify `restrCS M₁` and `restrCS M₂` agree on every `p ∈ 𝒟_S` (using ancestrality of `S`!)
    have hAgree_S : ∀ p ∈ 𝒟_S, ∀ o : ObsAssign D_S,
        csQuery (restrCS M₁ hLoc₁) p.1 p.2 o = csQuery (restrCS M₂ hLoc₂) p.1 p.2 o := by
      intro p hp o
      rcases Finset.mem_image.mp hp with ⟨⟨X, Y⟩, hXY_mem, rfl⟩
      have hRel : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M),
          csQuery (restrCS M hLoc) (X.subtype (· ∈ S)) (Y.subtype (· ∈ S)) o =
          sumOverSet (X \ S) (csQuery M X Y) (liftObs o) := by
        intro M hLoc
        -- Because `S` is ancestral in `G`, `P ∩ S` is ancestral in `P = univ \ Y`, so summing
        -- `csQuery M X Y` over `X \ S` marginalizes `M.q P` to `M.q (P ∩ S)`, then sums over `(P ∩ S) \ (X ∩ S)`!
        have hDisj := hDisjD (X, Y) hXY_mem
        -- Actually `X \ (X ∩ S) = X \ S`!
        have hXsd : X \ (X ∩ S) = X \ S := by ext v; simp
        have hP_S_img : (Finset.univ \ Y.subtype (· ∈ S)).image Subtype.val = (Finset.univ \ Y) ∩ S := by
          ext v; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_subtype, Finset.mem_inter]
          exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨hw, w.2⟩, fun ⟨hvY, hvS⟩ => ⟨⟨v, hvS⟩, hvY, rfl⟩⟩
        have hAnc_PS : G.ancIn (Finset.univ \ Y) ((Finset.univ \ Y) ∩ S) = (Finset.univ \ Y) ∩ S := by
          apply Finset.Subset.antisymm _ (G.subset_ancIn Finset.inter_subset_left)
          intro v hv
          rcases G.mem_ancIn_iff.mp hv with ⟨w, hw, hvP, hp⟩
          have hwS : w ∈ S := (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).2
          have hwalk : ∀ a, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a w → a ∈ S := by
            intro a hpa; refine Relation.ReflTransGen.head_induction_on hpa hwS ?_
            intro p q hpq _ ih; exact hS_anc p q ih hpq.2.2
          exact Finset.mem_inter.mpr ⟨hvP, hwalk v hp⟩
        -- Rewrite `csQuery M (X ∩ S) Y` via `M.ancMarginal`!
        have hQ_red : csQuery M (X ∩ S) Y (liftObs o) =
            sumOverSet (((Finset.univ \ Y) ∩ S) \ (X ∩ S)) (M.q ((Finset.univ \ Y) ∩ S)) (liftObs o) := by
          unfold csQuery
          have hSplit : (Finset.univ \ Y) \ (X ∩ S) =
              (((Finset.univ \ Y) ∩ S) \ (X ∩ S)) ∪ ((Finset.univ \ Y) \ ((Finset.univ \ Y) ∩ S)) := by
            ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]; tauto
          have hd : Disjoint (((Finset.univ \ Y) ∩ S) \ (X ∩ S)) ((Finset.univ \ Y) \ ((Finset.univ \ Y) ∩ S)) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
          rw [hSplit, sumOverSet_union_disjoint hd]
          apply sumOverSet_congr; intro o' _
          exact M.ancMarginal Finset.inter_subset_left hAnc_PS o'
        rw [← hXsd, csQuery_marginalize M hDisj Finset.inter_subset_left (liftObs o), hQ_red]
        unfold csQuery; dsimp only [restrCS]
        rw [hP_S_img]
        have hsd_img : (((Finset.univ \ Y.subtype (· ∈ S)) \ X.subtype (· ∈ S)).image Subtype.val) =
            ((Finset.univ \ Y) ∩ S) \ (X ∩ S) := by
          ext v; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_subtype, Finset.mem_inter]
          exact ⟨fun ⟨w, ⟨hwY, hwX⟩, heq⟩ => heq ▸ ⟨⟨hwY, w.2⟩, fun h => hwX h.1⟩,
                 fun ⟨⟨hvY, hvS⟩, hnot⟩ => ⟨⟨v, hvS⟩, ⟨hvY, fun hvX => hnot ⟨hvX, hvS⟩⟩, rfl⟩⟩
        rw [← hsd_img]
        have hsum_lift : ∀ (Z_S : Finset ↥S) (o' : ObsAssign D_S),
            sumOverSet Z_S (fun o'' => M.q ((Finset.univ \ Y) ∩ S) (liftObs o'')) o' =
            sumOverSet (Z_S.image Subtype.val) (M.q ((Finset.univ \ Y) ∩ S)) (liftObs o') := by
          intro Z_S; induction Z_S using Finset.induction_on with
          | empty => intro o'; simp [sumOverSet_empty]
          | @insert w Z' hw ih =>
            intro o'
            have hw_img : w.1 ∉ Z'.image Subtype.val := fun h => by
              rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩; exact hw ((Subtype.ext heq) ▸ hu)
            rw [Finset.image_insert, sumOverSet_insert hw, sumOverSet_insert hw_img]
            apply Finset.sum_congr rfl; intro x _
            rw [ih (Function.update o' w x)]
            congr 1; funext v
            by_cases hvS : v ∈ S
            · by_cases hvw : (⟨v, hvS⟩ : ↥S) = w
              · have hv_eq : v = w.1 := congrArg Subtype.val hvw
                subst hv_eq; simp [liftObs, Function.update_self]
              · have hv_ne : v ≠ w.1 := fun e => hvw (Subtype.ext e)
                simp [liftObs, hvS, Function.update_of_ne hvw, Function.update_of_ne hv_ne]
            · have hv_ne : v ≠ w.1 := fun e => hvS (e ▸ w.2)
              simp [liftObs, hvS, Function.update_of_ne hv_ne]
        exact hsum_lift _ o
      rw [hRel M₁ hLoc₁, hRel M₂ hLoc₂]
      exact sumOverSet_congr (fun o' _ => hAgree (X, Y) hXY_mem o')
    -- Verify target separation on `G_S` at `restrObs o₀`!
    have hNe_S : csQuery (restrCS M₁ hLoc₁) X_T_S ∅ (restrObs o₀) ≠
        csQuery (restrCS M₂ hLoc₂) X_T_S ∅ (restrObs o₀) := by
      have hRel_T : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M),
          csQuery (restrCS M hLoc) X_T_S ∅ (restrObs o₀) = csQuery M X_T ∅ o₀ := by
        intro M hLoc
        rw [csQuery_eq_anc M (Finset.disjoint_empty_right X_T) o₀]
        have hS_univ : (Finset.univ : Finset ↥S).image Subtype.val = S := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨w, heq⟩ => heq ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
        unfold csQuery; dsimp only [restrCS]
        rw [Finset.sdiff_empty, Finset.sdiff_empty, hS_univ]
        have hsd_img : (Finset.univ \ X_T_S).image Subtype.val = S \ X_T := by
          ext v; simp only [X_T_S, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_subtype]
          exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨w.2, hw⟩, fun ⟨hvS, hvX⟩ => ⟨⟨v, hvS⟩, hvX, rfl⟩⟩
        rw [← hsd_img]
        have hlift_id : liftObs (restrObs o₀) = o₀ := funext fun v => by
          dsimp only [liftObs, restrObs]; split_ifs <;> rfl
        have hsum_lift : ∀ (Z_S : Finset ↥S) (o' : ObsAssign D_S),
            sumOverSet Z_S (fun o'' => M.q S (liftObs o'')) o' =
            sumOverSet (Z_S.image Subtype.val) (M.q S) (liftObs o') := by
          intro Z_S; induction Z_S using Finset.induction_on with
          | empty => intro o'; simp [sumOverSet_empty]
          | @insert w Z' hw ih =>
            intro o'
            have hw_img : w.1 ∉ Z'.image Subtype.val := fun h => by
              rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩; exact hw ((Subtype.ext heq) ▸ hu)
            rw [Finset.image_insert, sumOverSet_insert hw, sumOverSet_insert hw_img]
            apply Finset.sum_congr rfl; intro x _
            rw [ih (Function.update o' w x)]
            congr 1; funext v
            by_cases hvS : v ∈ S
            · by_cases hvw : (⟨v, hvS⟩ : ↥S) = w
              · have hv_eq : v = w.1 := congrArg Subtype.val hvw
                subst hv_eq; simp [liftObs, Function.update_self]
              · have hv_ne : v ≠ w.1 := fun e => hvw (Subtype.ext e)
                simp [liftObs, hvS, Function.update_of_ne hvw, Function.update_of_ne hv_ne]
            · have hv_ne : v ≠ w.1 := fun e => hvS (e ▸ w.2)
              simp [liftObs, hvS, Function.update_of_ne hv_ne]
        rw [hsum_lift, hlift_id]
      rw [hRel_T M₁ hLoc₁, hRel_T M₂ hLoc₂]; exact hNe
    -- Check `CarrierValid (expandedDAG G_S) (X_T_S.map inl) univ univ` (holds AUTOMATICALLY on `G_S`!)
    have hValid_S : CarrierValid (expandedDAG G_S)
        (X_T_S.map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ \ (∅ : Finset ↥S).map ⟨Sum.inl, Sum.inl_injective⟩)
        (Finset.univ \ (∅ : Finset ↥S).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      simp only [Finset.map_empty, Finset.sdiff_empty]
      refine ⟨Finset.Subset.rfl, fun w hw hch => ?_, fun _ _ _ _ => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩⟩
      cases w with
      | inr u =>
        have hmem : Sum.inl (G_S.uChild₁ u) ∈ (expandedDAG G_S).ch (Sum.inr u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        rw [hch] at hmem; exact (Finset.notMem_empty _ hmem).elim
      | inl v =>
        have hvNotX : v.1 ∉ X_T := fun hx => (Finset.mem_sdiff.mp hw).2
          (Finset.mem_map.mpr ⟨v, Finset.mem_subtype.mpr hx, rfl⟩)
        rcases exists_child_in_ancIn v.2 hvNotX with ⟨c, hcS, hdir⟩
        have hmem : Sum.inl ⟨c, hcS⟩ ∈ (expandedDAG G_S).ch (Sum.inl v) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir⟩
        rw [hch] at hmem; exact (Finset.notMem_empty _ hmem).elim
    -- Apply `validCarrier_PGIdentifiable_iff_crossScope` on `G_S`!
    have hNotCS_S : ¬ CrossScopeIdentifiable G_S 𝒟_S X_T_S ∅ := fun h =>
      hNe_S (h D_S (restrCS M₁ hLoc₁) (restrCS M₂ hLoc₂) (hrestr_loc M₁ hLoc₁) (hrestr_loc M₂ hLoc₂)
        hAgree_S (restrObs o₀))
    have hNotPG_S : ¬ PGIdentifiable G_S 𝒟_S X_T_S ∅ := fun h =>
      hNotCS_S ((validCarrier_PGIdentifiable_iff_crossScope hDisjD_S (Finset.disjoint_empty_right X_T_S) hValid_S).mp h)
    -- Restore `V \ S` as independent uniform `Bool` variables (and `U \ U_S` as `PUnit`)!
    apply hNotPG_S
    intro D_S' N₁ N₂ hpos₁ hpos₂ hAgree_N o_S0
    let D_full : ObsDomain V :=
      { Dom := fun v => if hv : v ∈ S then D_S'.Dom ⟨v, hv⟩ else Bool
        fin := fun v => by
          split_ifs with hv
          · exact D_S'.fin ⟨v, hv⟩
          · exact inferInstance
        dec := fun v => by
          split_ifs with hv
          · exact D_S'.dec ⟨v, hv⟩
          · exact inferInstance
        nonempty := fun v => by
          split_ifs with hv
          · exact D_S'.nonempty ⟨v, hv⟩
          · exact inferInstance }
    let := D_full.fin; let := D_full.dec; let := D_full.nonempty
    let projS (o : ObsAssign D_full) : ObsAssign D_S' := fun v =>
      cast (by simp [D_full, v.2] : D_full.Dom v.1 = D_S'.Dom v) (o v.1)
    let extS (o : ObsAssign D_S') : ObsAssign D_full := fun v =>
      if hv : v ∈ S then cast (by simp [D_full, hv] : D_S'.Dom ⟨v, hv⟩ = D_full.Dom v) (o ⟨v, hv⟩)
      else cast (by simp [D_full, hv] : Bool = D_full.Dom v) false
    have hproj_ext : ∀ o, projS (extS o) = o := fun o => funext fun v => by
      simp [projS, extS, v.2]
    let restoreDomU (N : CausalModel G_S D_S') (u : U) : Type :=
      if hu : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then N.DomU ⟨u, hu⟩ else PUnit
    let restoreFinU (N : CausalModel G_S D_S') (u : U) : Fintype (restoreDomU N u) := by
      dsimp only [restoreDomU]; split_ifs with hu
      · exact N.finU ⟨u, hu⟩
      · exact inferInstance
    let restoreModel (N : CausalModel G_S D_S') : CausalModel G D_full :=
      { DomU := restoreDomU N
        finU := restoreFinU N
        decU := fun u => by
          dsimp only [restoreDomU]; split_ifs with hu
          · exact N.decU ⟨u, hu⟩
          · exact inferInstance
        nonemptyU := fun u => by
          dsimp only [restoreDomU]; split_ifs with hu
          · exact N.nonemptyU ⟨u, hu⟩
          · exact inferInstance
        pU := fun u val =>
          if hu : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then
            N.pU ⟨u, hu⟩ (cast (by simp [restoreDomU, hu]) val)
          else 1
        pU_nonneg := fun u val => by
          split_ifs with hu
          · exact N.pU_nonneg _ _
          · exact zero_le_one
        pU_sum_one := fun u => by
          let : Fintype (restoreDomU N u) := restoreFinU N u
          split_ifs with hu
          · let := N.finU ⟨u, hu⟩
            have hEq : restoreDomU N u = N.DomU ⟨u, hu⟩ := by simp [restoreDomU, hu]
            rw [Fintype.sum_equiv (Equiv.cast hEq)
              (fun x => N.pU ⟨u, hu⟩ (cast (by simp [restoreDomU, hu]) x))
              (fun x => N.pU ⟨u, hu⟩ x) (fun _ => rfl)]
            exact N.pU_sum_one ⟨u, hu⟩
          · have hEq : restoreDomU N u = PUnit := by simp [restoreDomU, hu]
            rw [Fintype.sum_equiv (Equiv.cast hEq) _ (fun _ => (1 : ℝ)) (fun _ => rfl)]
            simp
        pV := fun v o lat =>
          if hv : v ∈ S then
            N.pV ⟨v, hv⟩ (projS o) (fun u => cast (by simp [restoreDomU, u.2]) (lat u.1))
          else (1 : ℝ) / 2
        pV_nonneg := fun v o lat => by
          split_ifs with hv
          · exact N.pV_nonneg _ _ _
          · norm_num
        pV_local := fun v o₁ o₂ l₁ l₂ hveq hdir hlat => by
          split_ifs with hv
          · apply N.pV_local ⟨v, hv⟩ _ _ _ _
            · simp only [projS]; rw [hveq]
            · intro w hdw; simp only [projS]; rw [hdir w.1 hdw]
            · intro u hlu
              have hu_ch : G.uHasChild u.1 v := by
                rcases hlu with h | h
                · exact Or.inl (congrArg Subtype.val h)
                · exact Or.inr (congrArg Subtype.val h)
              rw [hlat u.1 hu_ch]
          · rfl
        pV_sum_one := fun v o lat => by
          split_ifs with hv
          · let := D_S'.fin ⟨v, hv⟩
            have hEq : D_full.Dom v = D_S'.Dom ⟨v, hv⟩ := by simp [D_full, hv]
            rw [Fintype.sum_equiv (Equiv.cast hEq) _ (fun x =>
              N.pV ⟨v, hv⟩ (Function.update (projS o) ⟨v, hv⟩ x) (fun u => cast (by simp [restoreDomU, u.2]) (lat u.1)))
              (fun val => by
                congr 1; funext w
                by_cases hw : w = ⟨v, hv⟩
                · subst hw; simp [projS, Function.update_self]
                · have hne : w.1 ≠ v := fun e => hw (Subtype.ext e)
                  simp [projS, Function.update_of_ne hne, Function.update_of_ne hw])]
            exact N.pV_sum_one ⟨v, hv⟩ _ _
          · have hEq : D_full.Dom v = Bool := by simp [D_full, hv]
            rw [Fintype.sum_equiv (Equiv.cast hEq) _ (fun _ => ((1 : ℝ) / 2)) (fun _ => rfl)]
            simp }
    -- Evaluate `(restoreModel N).QXY X Y o = (1/2)^|X \ S| * N.QXY (X ∩ S) (Y ∩ S) (projS o)`!
    have hrest_QXY : ∀ (N : CausalModel G_S D_S') {X Y : Finset V}, Disjoint X Y →
        ∀ o : ObsAssign D_full,
          (restoreModel N).QXY X Y o =
            ((1 : ℝ) / 2) ^ (X \ S).card * N.QXY (X.subtype (· ∈ S)) (Y.subtype (· ∈ S)) (projS o) := by
      intro N X Y hDisj o
      -- First evaluate `(restoreModel N).Q P o = (1/2)^|P \ S| * N.Q (P.subtype (· ∈ S)) (projS o)`!
      have hrest_Q : ∀ (P : Finset V) (o' : ObsAssign D_full),
          (restoreModel N).Q P o' =
            ((1 : ℝ) / 2) ^ (P \ S).card * N.Q (P.subtype (· ∈ S)) (projS o') := by
        intro P o'
        let := N.finU
        let := (restoreModel N).finU
        unfold CausalModel.Q
        -- Split `P` into `P ∩ S` and `P \ S`, and collapse `U \ U_S` (`PUnit`)!
        let eU : (∀ u : U, (restoreModel N).DomU u) ≃
            (∀ u : {u : U // G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S}, N.DomU u) :=
          { toFun := fun l u => cast (by simp [restoreModel, restoreDomU, u.2]) (l u.1)
            invFun := fun l u =>
              if hu : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then
                cast (by simp [restoreModel, restoreDomU, hu]) (l ⟨u, hu⟩)
              else cast (by simp [restoreModel, restoreDomU, hu]) PUnit.unit
            left_inv := fun l => funext fun u => by
              dsimp only; by_cases hu : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S
              · simp [hu]
              · rw [dite_eq_right hu]
                have hU : (restoreModel N).DomU u = PUnit := by simp [restoreModel, restoreDomU, hu]
                have : Subsingleton ((restoreModel N).DomU u) := hU ▸ (inferInstance : Subsingleton PUnit)
                exact Subsingleton.elim _ _
            right_inv := fun l => funext fun u => by simp [u.2] }
        rw [Fintype.sum_equiv eU _ (fun l_S =>
            ((1 : ℝ) / 2) ^ (P \ S).card *
            ((∏ v ∈ P.subtype (· ∈ S), N.pV v (projS o') l_S) *
             (∏ u : {u : U // G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S}, N.pU u (l_S u))))
          (fun l => by
            have hP_sp : P = (P ∩ S) ∪ (P \ S) := by ext v; simp
            have hd : Disjoint (P ∩ S) (P \ S) := by
              rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
            have hP_prod : (∏ v ∈ P, (restoreModel N).pV v o' l) =
                (∏ v ∈ P ∩ S, (restoreModel N).pV v o' l) * (∏ v ∈ P \ S, (restoreModel N).pV v o' l) := by
              conv_lhs => rw [hP_sp]
              exact Finset.prod_union hd
            have hPS : (∏ v ∈ P \ S, (restoreModel N).pV v o' l) = ((1 : ℝ) / 2) ^ (P \ S).card := by
              trans (∏ _v ∈ P \ S, ((1 : ℝ) / 2))
              · exact Finset.prod_congr rfl (fun v hv => by dsimp only [restoreModel]; exact dite_eq_right (Finset.mem_sdiff.mp hv).2)
              · exact Finset.prod_const _
            have hPin : (∏ v ∈ P ∩ S, (restoreModel N).pV v o' l) =
                ∏ v ∈ P.subtype (· ∈ S), N.pV v (projS o') (eU l) := by
              refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_inter.mp hv).2⟩)
                (fun v hv => Finset.mem_subtype.mpr (Finset.mem_inter.mp hv).1)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun v hv => ⟨v.1, Finset.mem_inter.mpr ⟨Finset.mem_subtype.mp hv, v.2⟩, rfl⟩)
                (fun v hv => by simp [restoreModel, eU, (Finset.mem_inter.mp hv).2])
            have hUprod : (∏ u : U, (restoreModel N).pU u (l u)) =
                ∏ u : {u : U // G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S}, N.pU u (eU l u) := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U => G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)]
              have hnot : (∏ u ∈ Finset.univ.filter (fun u : U => ¬ (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)),
                  (restoreModel N).pU u (l u)) = 1 :=
                Finset.prod_eq_one (fun u hu => by simp [restoreModel, (Finset.mem_filter.mp hu).2])
              rw [hnot, mul_one]
              refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u _ => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
                (fun u hu => by simp [restoreModel, eU, (Finset.mem_filter.mp hu).2])
            rw [hP_prod, hPS, hPin, hUprod]; ring), ← Finset.mul_sum]
      -- Now sum `hrest_Q` over `(V \ Y) \ X`!
      rw [(restoreModel N).QXY_eq_sumOver, N.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
      rw [sumOverSet_congr (fun o' _ => hrest_Q (Finset.univ \ Y) o'),
          sumOverSet_mul_const_left (fun _ _ => rfl)]
      have hSplit : Finset.univ \ (X ∪ Y) =
          ((Finset.univ \ (X ∪ Y)) \ S) ∪ ((Finset.univ \ (X ∪ Y)) ∩ S) := by
        ext v; simp
      have hd : Disjoint ((Finset.univ \ (X ∪ Y)) \ S) ((Finset.univ \ (X ∪ Y)) ∩ S) := by
        rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      rw [hSplit, sumOverSet_union_disjoint hd]
      have hSub_eq : (Finset.univ \ Y).subtype (· ∈ S) = Finset.univ \ Y.subtype (· ∈ S) := by
        ext v; simp
      have hSub_Z : ((Finset.univ \ (X ∪ Y)) ∩ S) =
          (Finset.univ \ (X.subtype (· ∈ S) ∪ Y.subtype (· ∈ S))).image Subtype.val := by
        ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_image, Finset.mem_subtype]
        exact ⟨fun ⟨hnot, hvS⟩ => ⟨⟨v, hvS⟩, hnot, rfl⟩, fun ⟨w, hnot, heq⟩ => heq ▸ ⟨hnot, w.2⟩⟩
      have hSum_proj : ∀ (Z_S : Finset ↥S) (o' : ObsAssign D_full),
          sumOverSet (Z_S.image Subtype.val) (fun o'' => N.Q (Finset.univ \ Y.subtype (· ∈ S)) (projS o'')) o' =
          sumOverSet Z_S (N.Q (Finset.univ \ Y.subtype (· ∈ S))) (projS o') := by
        intro Z_S; induction Z_S using Finset.induction_on with
        | empty => intro o'; simp [sumOverSet_empty]
        | @insert w Z' hw ih =>
          intro o'
          have hw_img : w.1 ∉ Z'.image Subtype.val := fun h => by
            rcases Finset.mem_image.mp h with ⟨u, hu, heq⟩; exact hw ((Subtype.ext heq) ▸ hu)
          rw [Finset.image_insert, sumOverSet_insert hw_img, sumOverSet_insert hw]
          have hEq : D_full.Dom w.1 = D_S'.Dom w := by simp [D_full, w.2]
          refine Fintype.sum_equiv (Equiv.cast hEq) _ _ (fun val => ?_)
          rw [ih (Function.update o' w.1 val)]
          congr 1; funext u
          by_cases huw : u = w
          · subst huw; simp [projS, Function.update_self]
          · have hne : u.1 ≠ w.1 := fun e => huw (Subtype.ext e)
            simp [projS, Function.update_of_ne hne, Function.update_of_ne huw]
      have hIndep_out : ∀ o', AgreeOn (Finset.univ \ ((Finset.univ \ (X ∪ Y)) \ S)) o' o →
          sumOverSet ((Finset.univ \ (X ∪ Y)) ∩ S) (fun o'' => N.Q ((Finset.univ \ Y).subtype (· ∈ S)) (projS o'')) o' =
          sumOverSet (Finset.univ \ (X.subtype (· ∈ S) ∪ Y.subtype (· ∈ S)))
            (N.Q (Finset.univ \ Y.subtype (· ∈ S))) (projS o) := by
        intro o' ho'
        rw [hSub_eq, hSub_Z, hSum_proj]
        congr 1; funext v
        have hv_ag : o' v.1 = o v.1 := ho' v.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 v.2⟩)
        simp [projS, hv_ag]
      rw [sumOverSet_congr hIndep_out, sumOverSet_const]
      have hcard_out : ((∏ v ∈ (Finset.univ \ (X ∪ Y)) \ S, Fintype.card (D_full.Dom v) : ℕ) : ℝ) =
          (2 : ℝ) ^ ((Finset.univ \ (X ∪ Y)) \ S).card := by
        have h1 : ∏ v ∈ (Finset.univ \ (X ∪ Y)) \ S, Fintype.card (D_full.Dom v) =
            2 ^ ((Finset.univ \ (X ∪ Y)) \ S).card := by
          have hall : ∀ v ∈ (Finset.univ \ (X ∪ Y)) \ S, Fintype.card (D_full.Dom v) = 2 := by
            intro v hv
            have hEq : D_full.Dom v = Bool := by simp [D_full, (Finset.mem_sdiff.mp hv).2]
            rw [Fintype.card_congr (Equiv.cast hEq)]; decide
          rw [Finset.prod_congr rfl hall, Finset.prod_const]
        rw [h1]; push_cast; rfl
      rw [hcard_out]
      have hcard_split : ((Finset.univ \ Y) \ S).card =
          (X \ S).card + ((Finset.univ \ (X ∪ Y)) \ S).card := by
        have hU : (Finset.univ \ Y) \ S = (X \ S) ∪ ((Finset.univ \ (X ∪ Y)) \ S) := by
          ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hvY, hvS⟩
            by_cases hvX : v ∈ X
            · exact Or.inl ⟨hvX, hvS⟩
            · exact Or.inr ⟨by simp [hvX, hvY], hvS⟩
          · rintro (⟨hvX, hvS⟩ | ⟨hvXY, hvS⟩)
            · exact ⟨Finset.disjoint_left.mp hDisj hvX, hvS⟩
            · simp only [not_or] at hvXY; exact ⟨hvXY.2, hvS⟩
        have hD : Disjoint (X \ S) ((Finset.univ \ (X ∪ Y)) \ S) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2
            (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
        rw [hU, Finset.card_union_of_disjoint hD]
      rw [hcard_split, pow_add]
      have hcancel : (2 : ℝ) ^ ((Finset.univ \ (X ∪ Y)) \ S).card *
          ((1 : ℝ) / 2) ^ ((Finset.univ \ (X ∪ Y)) \ S).card = 1 := by
        rw [← mul_pow]; norm_num
      rw [show ((1 : ℝ) / 2) ^ (X \ S).card * ((1 : ℝ) / 2) ^ ((Finset.univ \ (X ∪ Y)) \ S).card *
          ((2 : ℝ) ^ ((Finset.univ \ (X ∪ Y)) \ S).card *
            sumOverSet (Finset.univ \ (X.subtype (· ∈ S) ∪ Y.subtype (· ∈ S)))
              (N.Q (Finset.univ \ Y.subtype (· ∈ S))) (projS o)) =
          ((1 : ℝ) / 2) ^ (X \ S).card *
            sumOverSet (Finset.univ \ (X.subtype (· ∈ S) ∪ Y.subtype (· ∈ S)))
              (N.Q (Finset.univ \ Y.subtype (· ∈ S))) (projS o) *
            ((2 : ℝ) ^ ((Finset.univ \ (X ∪ Y)) \ S).card *
             ((1 : ℝ) / 2) ^ ((Finset.univ \ (X ∪ Y)) \ S).card) by ring, hcancel, mul_one]
    have hrest_pos : ∀ (N : CausalModel G_S D_S'), N.IsPositive → (restoreModel N).IsPositive := by
      intro N hpos o
      have h1 : (restoreModel N).Pobs o = (restoreModel N).QXY Finset.univ ∅ o := by
        rw [(restoreModel N).QXY_eq_sumOver, Finset.union_empty, Finset.sdiff_self,
            CausalModel.sumOver_empty, Finset.sdiff_empty]; rfl
      have h2 : N.QXY (Finset.univ.subtype (· ∈ S)) ((∅ : Finset V).subtype (· ∈ S)) (projS o) =
          N.Pobs (projS o) := by
        have hu : (Finset.univ : Finset V).subtype (· ∈ S) = Finset.univ := by ext v; simp
        have he : (∅ : Finset V).subtype (· ∈ S) = ∅ := by ext v; simp
        rw [hu, he, N.QXY_eq_sumOver, Finset.union_empty, Finset.sdiff_self,
            CausalModel.sumOver_empty, Finset.sdiff_empty]; rfl
      rw [h1, hrest_QXY N (Finset.disjoint_empty_right Finset.univ) o, h2]
      exact mul_pos (by positivity) (hpos (projS o))
    -- Apply `hid` to `(restoreModel N₁, restoreModel N₂)` at `extS o_S0`!
    have hEq_full := hid D_full (restoreModel N₁) (restoreModel N₂)
      (hrest_pos N₁ hpos₁) (hrest_pos N₂ hpos₂)
      (fun p hp o' => by
        rw [hrest_QXY N₁ (hDisjD p hp) o', hrest_QXY N₂ (hDisjD p hp) o',
            hAgree_N _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩) (projS o')]) (extS o_S0)
    rw [hrest_QXY N₁ (Finset.disjoint_empty_right X_T) (extS o_S0),
        hrest_QXY N₂ (Finset.disjoint_empty_right X_T) (extS o_S0),
        hproj_ext] at hEq_full
    have hXT_sd : X_T \ S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hXS
    have hE_sub : (∅ : Finset V).subtype (· ∈ S) = ∅ := by ext v; simp
    simpa [hXT_sd, hE_sub] using hEq_full
  · exact CrossScopeIdentifiable.imp_PGIdentifiable

end GapAObservationalAndValidCarrier

end TCGoal2AClosureAndSingletonSep
end Causality

