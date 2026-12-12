import Causality.MinCostInput

/-!
# Quadrant Q7: `Q[S]` for `S` spanning several c-components (all finite domains)

Setting: inputs `P(M_i | do(N_i)) = Q(M_i, N_i)` with `M_i ∩ N_i = ∅`, positive models, all finite
domains. The target is the c-factor `Q[S] = Q(S, V \ S)` where `S` may consist of several
c-components `S_1, …, S_k` of `G[S]` (`G.ccomps S`).

## Main results

1. `PGIdentifiable_cfactor_iff_components`: `Q[S]` is p-g-identifiable from `𝒟` iff every
   `Q[S_j]` (the c-factor of `S_j` in `G`, `= Q(S_j, V \ S_j)`) is. (`⇐`: Tian factorization
   `Q_factorize_ccomps`; `⇒`: Tian's telescoping inverse `Q_ccomp_eq_of_Q_eq`, applied to the two
   positive models with the *same* topological order.) No disjointness needed.
2. `PGIdentifiable_multi_comp_iff`: for disjoint inputs, `Q[S]` is identifiable iff
   `∀ j, ∃ p ∈ 𝒟, GoodInput G S_j p`; decision procedure `multiGoodB` with `multiGoodB_iff`.
3. `GoodInput_joint_canonical`: the **joint canonical input** `(S, paOut S)` is good for every
   component; so with an unrestricted menu one input can always serve all components.
4. Min-cost (nonnegative per-input costs; one input may serve several components and is paid once).
   `exists_assign_of_identifies`, `exists_small_subfamily` / `minCost_multi_eq_small` (an optimal
   family needs at most `k = |ccomps S|` inputs), `minCost_multi_eq_assign` (min family cost = min
   over assignments `f : ccomps S → inputs`, `f C` good for `C`, of the cost of `image f`),
   `exists_minCost_multi`. Verified optimizer `optCostMulti` / `optFamilies` with `optCostMulti_spec`,
   `mem_optFamilies`, `mem_optFamilies_of_optimal`; single-joint-input optimizer `optCostJoint` with `optCostJoint_spec`,
   `optCostMulti_le_joint`; `optCostMulti_le_sep` (sharing never hurts); `optCostMulti_single` (on a
   single c-component it coincides with `optCost`, so the problem contains the NP-hard
   single-component one). Lower bound `family_cost_lower_bound`; polynomial cases
   `canonical_multi_optimal_of_int_le_obs` (`cint ≤ cobs` on `paOut S`: the joint canonical input is
   an optimal family) and `district_multi_optimum` (districts, e.g. Markovian `G`: closed form,
   one input).
5. `decide`-checked examples: `fork_combine_cheaper` (one shared input strictly cheaper than separate
   inputs), `sep_runs` / `sep_two_inputs_needed` (feasibility always needs only one input, but the
   cost optimum can need at least two: optimum `5` vs `≥ 7` for every single joint input),
   `sep_restricted_no_joint` (when only vertex `0` may be intervened on, no single admissible input
   serves both components, yet a two-input admissible menu identifies `Q[S]`).
-/

open scoped BigOperators

namespace Causality
namespace MultiCComp

open GeneralizedQ PartialScope SingleInputLatProj MultiInputSingleCComp MinCostInput

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 1. Reduction to the c-components -/

section Reduction

variable {G : SemiMarkovianGraph V U}

/-- **Q7 reduction.** `Q[S]` is p-g-identifiable from `𝒟` iff `Q[C]` is, for every c-component `C`
of `G[S]`. Here `Q[C] = Q(C, V \ C)` is the c-factor of `C` in `G`. -/
theorem PGIdentifiable_cfactor_iff_components (𝒟 : Finset (Finset V × Finset V)) (S : Finset V) :
    PGIdentifiable G 𝒟 S (Finset.univ \ S) ↔
      ∀ C ∈ G.ccomps S, PGIdentifiable G 𝒟 C (Finset.univ \ C) := by
  constructor
  · intro h C hC D M₁ M₂ h₁ h₂ heq obs
    have hS : ∀ o, M₁.Q S o = M₂.Q S o := by
      intro o
      have := h D M₁ M₂ h₁ h₂ heq o
      rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this
    rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    exact CausalModel.Q_ccomp_eq_of_Q_eq h₁ h₂ hC hS obs
  · intro h D M₁ M₂ h₁ h₂ heq obs
    rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl, M₁.Q_factorize_ccomps, M₂.Q_factorize_ccomps]
    refine Finset.prod_congr rfl (fun C hC => ?_)
    have := h C hC D M₁ M₂ h₁ h₂ heq obs
    rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this

/-- **Q7 characterization.** For disjoint inputs, `Q[S]` is p-g-identifiable iff every c-component
of `G[S]` has a good input in `𝒟`. -/
theorem PGIdentifiable_multi_comp_iff {𝒟 : Finset (Finset V × Finset V)}
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (S : Finset V) :
    PGIdentifiable G 𝒟 S (Finset.univ \ S) ↔ ∀ C ∈ G.ccomps S, ∃ p ∈ 𝒟, GoodInput G C p := by
  rw [PGIdentifiable_cfactor_iff_components]
  exact forall₂_congr fun C hC => PGIdentifiable_multi_iff (G.ccomps_isSingleCComp hC) hDisj

/-- The joint canonical input `P(S | do(paOut S))` identifies `Q[S]` (no c-component assumption). -/
theorem PGIdentifiable_joint_canonical (S : Finset V) :
    PGIdentifiable G {(S, paOut G S)} S (Finset.univ \ S) := by
  have hanc : G.IsAncestralIn S (Finset.univ \ paOut G S) := by
    refine ⟨fun s hs => Finset.mem_sdiff.mpr ⟨Finset.mem_univ s,
      Finset.disjoint_left.mp (disjoint_paOut G S) hs⟩, fun x hx y hy hxy => ?_⟩
    by_contra hxS
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS, y, hy, hxy⟩)
  intro D M₁ M₂ _ _ heq obs
  have h := heq (S, paOut G S) (Finset.mem_singleton_self _) obs
  rw [QXY_eq_Q_of_ancestral M₁ (disjoint_paOut G S) hanc,
    QXY_eq_Q_of_ancestral M₂ (disjoint_paOut G S) hanc] at h
  rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
  exact h

/-- **One input always serves all components.** The joint canonical input `(S, paOut S)` is good
for every c-component of `G[S]`. -/
theorem GoodInput_joint_canonical {S C : Finset V} (hC : C ∈ G.ccomps S) :
    GoodInput G C (S, paOut G S) := by
  have h := (PGIdentifiable_multi_comp_iff (𝒟 := {(S, paOut G S)})
    (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact disjoint_paOut G S) S).mp
    (PGIdentifiable_joint_canonical S) C hC
  obtain ⟨p, hp, hg⟩ := h
  rwa [Finset.mem_singleton.mp hp] at hg

end Reduction

/-! ### 2. Decision procedure -/

section Decide

variable (G : SemiMarkovianGraph V U)

/-- **Computable Q7 criterion**: every c-component of `G[S]` has an input in `𝒟` accepted by `goodB`. -/
def multiGoodB (S : Finset V) (𝒟 : Finset (Finset V × Finset V)) : Bool :=
  decide (∀ C ∈ G.ccomps S, ∃ p ∈ 𝒟, goodB G C p.1 p.2 = true)

variable {G}

/-- **Correctness of the decision procedure.** -/
theorem multiGoodB_iff {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (S : Finset V) :
    multiGoodB G S 𝒟 = true ↔ PGIdentifiable G 𝒟 S (Finset.univ \ S) := by
  rw [PGIdentifiable_multi_comp_iff hDisj, multiGoodB, decide_eq_true_eq]
  exact forall₂_congr fun C _ => exists_congr fun p => and_congr_right fun _ => goodB_iff

end Decide

/-! ### 3. Min-cost: covering by assignments -/

section MinCost

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- An *assignment* picks one input for every c-component of `G[S]`. -/
abbrev Assign (G : SemiMarkovianGraph V U) (S : Finset V) : Type :=
  (↥(G.ccomps S)) → Finset V × Finset V

/-- An assignment is good if every component receives a disjoint good input. -/
def GoodAssign (G : SemiMarkovianGraph V U) (S : Finset V) (f : Assign G S) : Prop :=
  ∀ C : ↥(G.ccomps S), GoodDisj G C.1 (f C)

/-- `Identifies` (disjoint inputs identifying `Q[S]`) is the covering condition. -/
theorem identifies_iff_cover {𝒟 : Finset (Finset V × Finset V)} :
    Identifies G S 𝒟 ↔
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) ∧ ∀ C ∈ G.ccomps S, ∃ p ∈ 𝒟, GoodInput G C p :=
  ⟨fun h => ⟨h.1, (PGIdentifiable_multi_comp_iff h.1 S).mp h.2⟩,
    fun h => ⟨h.1, (PGIdentifiable_multi_comp_iff h.1 S).mpr h.2⟩⟩

/-- The family of inputs used by a good assignment identifies `Q[S]`. -/
theorem identifies_image {f : Assign G S} (hf : GoodAssign G S f) :
    Identifies G S (Finset.univ.image f) := by
  refine identifies_iff_cover.mpr ⟨fun p hp => ?_, fun C hC => ?_⟩
  · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hf C).1
  · exact ⟨f ⟨C, hC⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hf ⟨C, hC⟩).2⟩

/-- Every identifying family contains the image of a good assignment. -/
theorem exists_assign_of_identifies {𝒟 : Finset (Finset V × Finset V)} (h : Identifies G S 𝒟) :
    ∃ f : Assign G S, GoodAssign G S f ∧ Finset.univ.image f ⊆ 𝒟 := by
  obtain ⟨hd, hc⟩ := identifies_iff_cover.mp h
  choose g hg1 hg2 using fun C : ↥(G.ccomps S) => hc C.1 C.2
  refine ⟨g, fun C => ⟨hd _ (hg1 C), hg2 C⟩, fun p hp => ?_⟩
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hp
  exact hg1 C

/-- An assignment uses at most `k = |ccomps S|` distinct inputs. -/
lemma card_image_assign_le (f : Assign G S) : (Finset.univ.image f).card ≤ (G.ccomps S).card :=
  Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe])

omit [Fintype V] [DecidableEq V] in
lemma familyCostWith_mono {κ : Finset V × Finset V → ℝ} (hκ : ∀ p, 0 ≤ κ p)
    {𝒟' 𝒟 : Finset (Finset V × Finset V)} (h : 𝒟' ⊆ 𝒟) :
    familyCostWith κ 𝒟' ≤ familyCostWith κ 𝒟 :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => hκ p)

/-- **At most `k` inputs are needed.** Every identifying family contains an identifying subfamily
with at most `k = |ccomps S|` inputs and no larger cost (for nonnegative per-input costs). -/
theorem exists_small_subfamily {κ : Finset V × Finset V → ℝ} (hκ : ∀ p, 0 ≤ κ p)
    {𝒟 : Finset (Finset V × Finset V)} (h : Identifies G S 𝒟) :
    ∃ 𝒟' ⊆ 𝒟, 𝒟'.card ≤ (G.ccomps S).card ∧ Identifies G S 𝒟' ∧
      familyCostWith κ 𝒟' ≤ familyCostWith κ 𝒟 := by
  obtain ⟨f, hf, hsub⟩ := exists_assign_of_identifies h
  exact ⟨_, hsub, card_image_assign_le f, identifies_image hf, familyCostWith_mono hκ hsub⟩

/-- **Min-cost family = min over assignments.** For nonnegative per-input costs `κ`, the least
cost of an identifying family of disjoint inputs equals the least cost `κ(image f)` over
assignments `f` of a good input to every c-component (shared inputs are paid once). -/
theorem minCost_multi_eq_assign {κ : Finset V × Finset V → ℝ} (hκ : ∀ p, 0 ≤ κ p) (m : ℝ) :
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCostWith κ 𝒟 = r} m ↔
      IsLeast {r | ∃ f : Assign G S, GoodAssign G S f ∧
        familyCostWith κ (Finset.univ.image f) = r} m := by
  constructor
  · rintro ⟨⟨𝒟, h𝒟, rfl⟩, hlow⟩
    obtain ⟨f, hf, hsub⟩ := exists_assign_of_identifies h𝒟
    refine ⟨⟨f, hf, le_antisymm (familyCostWith_mono hκ hsub)
      (hlow ⟨_, identifies_image hf, rfl⟩)⟩, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    exact hlow ⟨_, identifies_image hg, rfl⟩
  · rintro ⟨⟨f, hf, rfl⟩, hlow⟩
    refine ⟨⟨_, identifies_image hf, rfl⟩, ?_⟩
    rintro r ⟨𝒟, h𝒟, rfl⟩
    obtain ⟨g, hg, hsub⟩ := exists_assign_of_identifies h𝒟
    exact (hlow ⟨g, hg, rfl⟩).trans (familyCostWith_mono hκ hsub)

/-- The min-cost problem can be restricted to families of at most `k` inputs. -/
theorem minCost_multi_eq_small {κ : Finset V × Finset V → ℝ} (hκ : ∀ p, 0 ≤ κ p) (m : ℝ) :
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCostWith κ 𝒟 = r} m ↔
      IsLeast {r | ∃ 𝒟, 𝒟.card ≤ (G.ccomps S).card ∧ Identifies G S 𝒟 ∧
        familyCostWith κ 𝒟 = r} m := by
  constructor
  · rintro ⟨⟨𝒟, h𝒟, rfl⟩, hlow⟩
    obtain ⟨𝒟', _, hcard, hid, hle⟩ := exists_small_subfamily hκ h𝒟
    refine ⟨⟨𝒟', hcard, hid, le_antisymm hle (hlow ⟨𝒟', hid, rfl⟩)⟩, ?_⟩
    rintro r ⟨𝒟'', _, hid', rfl⟩
    exact hlow ⟨𝒟'', hid', rfl⟩
  · rintro ⟨⟨𝒟, _, h𝒟, rfl⟩, hlow⟩
    refine ⟨⟨𝒟, h𝒟, rfl⟩, ?_⟩
    rintro r ⟨𝒟'', hid, rfl⟩
    obtain ⟨𝒟', _, hcard, hid', hle⟩ := exists_small_subfamily hκ hid
    exact (hlow ⟨𝒟', hcard, hid', rfl⟩).trans hle

/-- The canonical assignment `C ↦ (C, paOut C)` is good. -/
lemma goodAssign_canonical : GoodAssign G S (fun C => (C.1, paOut G C.1)) :=
  fun C => ⟨disjoint_paOut G C.1, GoodInput_canonical (G.ccomps_isSingleCComp C.2)⟩

/-- The constant joint-canonical assignment `C ↦ (S, paOut S)` is good. -/
lemma goodAssign_joint : GoodAssign G S (fun _ => (S, paOut G S)) :=
  fun C => ⟨disjoint_paOut G S, GoodInput_joint_canonical C.2⟩

/-- **The minimum exists** (finitely many assignments, the canonical one is good). -/
theorem exists_minCost_multi (κ : Finset V × Finset V → ℝ) :
    ∃ m, IsLeast {r | ∃ f : Assign G S, GoodAssign G S f ∧
      familyCostWith κ (Finset.univ.image f) = r} m := by
  classical
  let T := ((Finset.univ : Finset (Assign G S)).filter (fun f => GoodAssign G S f)).image
    (fun f => familyCostWith κ (Finset.univ.image f))
  have hT : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, goodAssign_canonical⟩)⟩
  refine ⟨T.min' hT, ?_, ?_⟩
  · obtain ⟨f, hf, he⟩ := Finset.mem_image.mp (T.min'_mem hT)
    exact ⟨f, (Finset.mem_filter.mp hf).2, he⟩
  · rintro r ⟨f, hf, rfl⟩
    exact T.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩))

end MinCost

/-! ### 4. Lower bound and polynomial special cases -/

section Bounds

variable {G : SemiMarkovianGraph V U} {S : Finset V}

lemma mem_paOut_ccomp {C : Finset V} (hC : C ∈ G.ccomps S) {v s : V} (hv : v ∉ S) (hs : s ∈ C)
    (hvs : G.dir v s) : v ∈ paOut G C :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ v, fun hvC => hv (G.ccomps_subset hC hvC), s, hs, hvs⟩

/-- **Family lower bound.** Every identifying family of disjoint inputs costs at least
`Σ_S cobs + Σ_{paOut S} min(cobs, cint)` (nonnegative costs): every vertex of `S` is observed in some
input and every outside parent of `S` is observed or intervened on in some input. -/
theorem family_cost_lower_bound {cobs cint : V → ℝ} (hobs : ∀ v, 0 ≤ cobs v)
    (hint : ∀ v, 0 ≤ cint v) {𝒟 : Finset (Finset V × Finset V)} (h : Identifies G S 𝒟) :
    ∑ v ∈ S, cobs v + ∑ v ∈ paOut G S, min (cobs v) (cint v) ≤ familyCost cobs cint 𝒟 := by
  obtain ⟨_, hc⟩ := identifies_iff_cover.mp h
  let a : Finset V × Finset V → V → ℝ := fun p v =>
    (if v ∈ p.1 then cobs v else 0) + (if v ∈ p.2 then cint v else 0)
  let t : V → ℝ := fun v => if v ∈ S then cobs v else min (cobs v) (cint v)
  have ha_nonneg : ∀ p v, 0 ≤ a p v := fun p v =>
    add_nonneg (by split_ifs <;> simp [hobs v]) (by split_ifs <;> simp [hint v])
  have hcost : ∀ p, inputCost cobs cint p = ∑ v, a p v := by
    intro p
    simp only [inputCost, a, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have hdisj : Disjoint S (paOut G S) := disjoint_paOut G S
  have hlhs : ∑ v ∈ S, cobs v + ∑ v ∈ paOut G S, min (cobs v) (cint v) =
      ∑ v ∈ S ∪ paOut G S, t v := by
    rw [Finset.sum_union hdisj]
    congr 1
    · exact Finset.sum_congr rfl (fun v hv => by simp [t, hv])
    · refine Finset.sum_congr rfl (fun v hv => ?_)
      have hvS : v ∉ S := Finset.disjoint_right.mp hdisj hv
      simp [t, hvS]
  have hvert : ∀ v ∈ S ∪ paOut G S, ∃ p ∈ 𝒟, t v ≤ a p v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvS | hvP
    · have hv' : v ∈ (G.ccomps S).biUnion id := by rw [G.ccomps_biUnion]; exact hvS
      obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv'
      obtain ⟨p, hp, hg⟩ := hc C hC
      refine ⟨p, hp, ?_⟩
      have h1 : v ∈ p.1 := hg.1 hvC
      have h2 : 0 ≤ (if v ∈ p.2 then cint v else 0) := by split_ifs <;> simp [hint v]
      simp only [t, a, hvS, h1, ite_true]
      linarith
    · obtain ⟨_, hvS, s, hs, hvs⟩ := Finset.mem_filter.mp hvP
      have hs' : s ∈ (G.ccomps S).biUnion id := by rw [G.ccomps_biUnion]; exact hs
      obtain ⟨C, hC, hsC⟩ := Finset.mem_biUnion.mp hs'
      obtain ⟨p, hp, hg⟩ := hc C hC
      refine ⟨p, hp, ?_⟩
      have hvXY := hg.2.1 (mem_paOut_ccomp hC hvS hsC hvs)
      simp only [t, a, hvS, ite_false]
      rcases Finset.mem_union.mp hvXY with h1 | h2
      · have h2' : 0 ≤ (if v ∈ p.2 then cint v else 0) := by split_ifs <;> simp [hint v]
        simp only [h1, ite_true]
        linarith [min_le_left (cobs v) (cint v)]
      · have h1' : 0 ≤ (if v ∈ p.1 then cobs v else 0) := by split_ifs <;> simp [hobs v]
        simp only [h2, ite_true]
        linarith [min_le_right (cobs v) (cint v)]
  rw [hlhs]
  calc ∑ v ∈ S ∪ paOut G S, t v
      ≤ ∑ v ∈ S ∪ paOut G S, ∑ p ∈ 𝒟, a p v := by
        refine Finset.sum_le_sum (fun v hv => ?_)
        obtain ⟨p, hp, hle⟩ := hvert v hv
        exact hle.trans (Finset.single_le_sum (fun q _ => ha_nonneg q v) hp)
    _ = ∑ p ∈ 𝒟, ∑ v ∈ S ∪ paOut G S, a p v := Finset.sum_comm
    _ ≤ ∑ p ∈ 𝒟, ∑ v, a p v := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun v _ _ => ha_nonneg p v)
    _ = familyCost cobs cint 𝒟 := by
        unfold familyCost familyCostWith
        exact Finset.sum_congr rfl (fun p _ => (hcost p).symm)

/-- The joint canonical input as a one-element identifying family. -/
theorem identifies_joint_canonical : Identifies G S {(S, paOut G S)} :=
  ⟨fun p hp => by rw [Finset.mem_singleton.mp hp]; exact disjoint_paOut G S,
    PGIdentifiable_joint_canonical S⟩

/-- **Polynomial case 1 (intervention-dominant costs).** If `cint v ≤ cobs v` on `paOut S`
(e.g. unit costs), the single joint canonical input `P(S | do(paOut S))` is an optimal family. -/
theorem canonical_multi_optimal_of_int_le_obs {cobs cint : V → ℝ} (hobs : ∀ v, 0 ≤ cobs v)
    (hint : ∀ v, 0 ≤ cint v) (hle : ∀ v ∈ paOut G S, cint v ≤ cobs v) :
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCost cobs cint 𝒟 = r}
      (inputCost cobs cint (S, paOut G S)) := by
  refine ⟨⟨_, identifies_joint_canonical, by simp [familyCost, familyCostWith]⟩, ?_⟩
  rintro r ⟨𝒟, h𝒟, rfl⟩
  have hb := family_cost_lower_bound hobs hint h𝒟
  have he : ∑ v ∈ paOut G S, min (cobs v) (cint v) = ∑ v ∈ paOut G S, cint v :=
    Finset.sum_congr rfl (fun v hv => min_eq_right (hle v hv))
  rw [he] at hb
  simpa [inputCost] using hb

/-- Components of a district are districts. -/
lemma isDistrict_ccomp (hdist : IsDistrict G S) {C : Finset V} (hC : C ∈ G.ccomps S) :
    IsDistrict G C := by
  intro u
  constructor
  · intro h1
    by_contra h2
    have h2S : G.uChild₂ u ∈ S := (hdist u).mp (G.ccomps_subset hC h1)
    exact G.ccomp_no_cross_confounder hC h1 (Finset.mem_sdiff.mpr ⟨h2S, h2⟩) (Or.inl ⟨rfl, rfl⟩)
  · intro h2
    by_contra h1
    have h1S : G.uChild₁ u ∈ S := (hdist u).mpr (G.ccomps_subset hC h2)
    exact G.ccomp_no_cross_confounder hC h2 (Finset.mem_sdiff.mpr ⟨h1S, h1⟩) (Or.inr ⟨rfl, rfl⟩)

/-- **Polynomial case 2 (districts, e.g. Markovian `G`).** If `S` is a district, the single input
that observes `S` and every outside parent with `cobs ≤ cint` and intervenes on the other outside
parents is an optimal family; its cost is the closed form `Σ_S cobs + Σ_{paOut S} min(cobs, cint)`. -/
theorem district_multi_optimum (hdist : IsDistrict G S) (hne : S.Nonempty) {cobs cint : V → ℝ}
    (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v) :
    let P := (paOut G S).filter (fun v => cobs v ≤ cint v)
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCost cobs cint 𝒟 = r}
        (inputCost cobs cint (S ∪ P, paOut G S \ P)) ∧
      inputCost cobs cint (S ∪ P, paOut G S \ P) =
        ∑ v ∈ S, cobs v + ∑ v ∈ paOut G S, min (cobs v) (cint v) := by
  intro P
  obtain ⟨⟨hd, _⟩, hcost⟩ := district_optimum hdist hne cobs cint
  refine ⟨⟨⟨{(S ∪ P, paOut G S \ P)}, ⟨fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hd, ?_⟩,
    by simp [familyCost, familyCostWith]⟩, ?_⟩, hcost⟩
  · refine (PGIdentifiable_multi_comp_iff (fun p hp => by
      rw [Finset.mem_singleton.mp hp]; exact hd) S).mpr (fun C hC => ?_)
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    have hCne : C.Nonempty := (G.ccomps_isSingleCComp hC).1
    refine (GoodInput_district_iff (isDistrict_ccomp hdist hC) hCne).mpr
      ⟨(G.ccomps_subset hC).trans Finset.subset_union_left, fun v hv => ?_⟩
    obtain ⟨_, hvC, s, hs, hvs⟩ := Finset.mem_filter.mp hv
    by_cases hvS : v ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvS)
    · have hvP : v ∈ paOut G S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, s, G.ccomps_subset hC hs, hvs⟩
      by_cases hvP' : v ∈ P
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvP')
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvP, hvP'⟩)
  · rintro r ⟨𝒟, h𝒟, rfl⟩
    rw [hcost]
    exact family_cost_lower_bound hobs hint h𝒟

end Bounds

/-! ### 5. Verified brute-force optimizer for several c-components -/

section Optimizer

variable (G : SemiMarkovianGraph V U)

/-- All good assignments (one `goodB`-accepted disjoint input per c-component). -/
def goodAssigns (S : Finset V) : Finset (Assign G S) :=
  Fintype.piFinset (fun C => goodInputs G C.1)

/-- Cost of the family used by an assignment (shared inputs are paid once). -/
def assignCost (S : Finset V) (cobs cint : V → ℕ) (f : Assign G S) : ℕ :=
  ∑ p ∈ Finset.univ.image f, inputCostN cobs cint p

/-- **Brute-force optimal family cost** for `Q[S]`, `S` with several c-components. -/
def optCostMulti (S : Finset V) (cobs cint : V → ℕ) : WithTop ℕ :=
  ((goodAssigns G S).image (assignCost G S cobs cint)).min

/-- All optimal families found by brute force. -/
def optFamilies (S : Finset V) (cobs cint : V → ℕ) : Finset (Finset (Finset V × Finset V)) :=
  ((goodAssigns G S).filter
    (fun f => (assignCost G S cobs cint f : WithTop ℕ) = optCostMulti G S cobs cint)).image
    (fun f => Finset.univ.image f)

/-- Disjoint inputs that are good for every c-component simultaneously. -/
def jointInputs (S : Finset V) : Finset (Finset V × Finset V) :=
  (Finset.univ : Finset (Finset V × Finset V)).filter
    (fun p => Disjoint p.1 p.2 ∧ ∀ C ∈ G.ccomps S, goodB G C p.1 p.2 = true)

/-- Least cost of a *single* input serving all components. -/
def optCostJoint (S : Finset V) (cobs cint : V → ℕ) : WithTop ℕ :=
  ((jointInputs G S).image (inputCostN cobs cint)).min

variable {G} {S : Finset V}

lemma mem_goodAssigns {f : Assign G S} : f ∈ goodAssigns G S ↔ GoodAssign G S f := by
  simp only [goodAssigns, Fintype.mem_piFinset, mem_goodInputs, GoodAssign]

lemma mem_jointInputs {p : Finset V × Finset V} :
    p ∈ jointInputs G S ↔ Disjoint p.1 p.2 ∧ ∀ C ∈ G.ccomps S, GoodInput G C p := by
  simp only [jointInputs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => forall₂_congr fun C _ => goodB_iff

lemma familyCostWith_image (cobs cint : V → ℕ) (f : Assign G S) :
    familyCostWith (fun p => (inputCostN cobs cint p : ℝ)) (Finset.univ.image f) =
      (assignCost G S cobs cint f : ℝ) := by
  simp [familyCostWith, assignCost]

/-- **Correctness of the optimizer.** `optCostMulti` is finite and equals the least cost of any
identifying family of disjoint inputs. -/
theorem optCostMulti_spec (cobs cint : V → ℕ) :
    ∃ m : ℕ, optCostMulti G S cobs cint = m ∧
      IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧
        familyCostWith (fun p => (inputCostN cobs cint p : ℝ)) 𝒟 = r} (m : ℝ) := by
  have hne : ((goodAssigns G S).image (assignCost G S cobs cint)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (mem_goodAssigns.mpr goodAssign_canonical)⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  refine ⟨m, hm, (minCost_multi_eq_assign (fun p => Nat.cast_nonneg _) _).mpr ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf, hfm⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
    exact ⟨f, mem_goodAssigns.mp hf, by rw [familyCostWith_image, hfm]⟩
  · rintro r ⟨f, hf, rfl⟩
    have := Finset.min_le (Finset.mem_image_of_mem (assignCost G S cobs cint)
      (mem_goodAssigns.mpr hf))
    rw [hm] at this
    rw [familyCostWith_image]
    exact_mod_cast this

/-- Every family listed by `optFamilies` identifies `Q[S]`, uses at most `k` inputs, and is optimal. -/
theorem mem_optFamilies {cobs cint : V → ℕ} {F : Finset (Finset V × Finset V)}
    (hF : F ∈ optFamilies G S cobs cint) :
    Identifies G S F ∧ F.card ≤ (G.ccomps S).card ∧
      ∀ 𝒟, Identifies G S 𝒟 → ∑ p ∈ F, inputCostN cobs cint p ≤ ∑ p ∈ 𝒟, inputCostN cobs cint p := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨hf1, hf2⟩ := Finset.mem_filter.mp hf
  refine ⟨identifies_image (mem_goodAssigns.mp hf1), card_image_assign_le f, fun 𝒟 h𝒟 => ?_⟩
  obtain ⟨m, hm, _, hlow⟩ := optCostMulti_spec (G := G) (S := S) cobs cint
  rw [hm] at hf2
  have e : assignCost G S cobs cint f = m := by exact_mod_cast hf2
  have := hlow ⟨𝒟, h𝒟, rfl⟩
  simp only [familyCostWith, ← Nat.cast_sum] at this
  have h' : m ≤ ∑ p ∈ 𝒟, inputCostN cobs cint p := by exact_mod_cast this
  rw [← e] at h'
  exact h'

/-- Completeness of `optFamilies`: the image of every cost-optimal good assignment is listed. -/
theorem mem_optFamilies_of_optimal {cobs cint : V → ℕ} {f : Assign G S} (hf : GoodAssign G S f)
    (hopt : ∀ g, GoodAssign G S g → assignCost G S cobs cint f ≤ assignCost G S cobs cint g) :
    Finset.univ.image f ∈ optFamilies G S cobs cint := by
  refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_goodAssigns.mpr hf, ?_⟩)
  apply le_antisymm
  · refine Finset.le_min (fun b hb => ?_)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
    exact WithTop.coe_le_coe.mpr (hopt g (mem_goodAssigns.mp hg))
  · exact Finset.min_le (Finset.mem_image_of_mem _ (mem_goodAssigns.mpr hf))

/-- **Contains the single-component problem.** On a single c-component the multi-component
optimizer coincides with `optCost`; hence the min-cost Q7 problem is at least as hard as the
single-component one (NP-hard by `MinCostInput.freeObs_costs_eq` + Akbari et al. 2022). -/
theorem optCostMulti_single (hS : G.IsSingleCComp S) (cobs cint : V → ℕ) :
    optCostMulti G S cobs cint = optCost G S cobs cint := by
  obtain ⟨m₁, h₁, l₁⟩ := optCostMulti_spec (G := G) (S := S) cobs cint
  obtain ⟨m₂, h₂, l₂⟩ := optCost_family hS cobs cint
  have := l₁.unique l₂
  rw [h₁, h₂]
  exact_mod_cast this

/-- **Sharing never hurts**: the optimum is at most the cost of any good assignment counted with
multiplicity, i.e. at most the cost of using separate inputs per component. -/
theorem optCostMulti_le_sep (cobs cint : V → ℕ) {f : Assign G S} (hf : GoodAssign G S f) :
    optCostMulti G S cobs cint ≤ ((∑ C, inputCostN cobs cint (f C) : ℕ) : WithTop ℕ) := by
  have h1 := Finset.min_le (Finset.mem_image_of_mem (assignCost G S cobs cint)
    (mem_goodAssigns.mpr hf))
  refine h1.trans (WithTop.coe_le_coe.mpr ?_)
  unfold assignCost
  exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)

/-- Correctness of the single-joint-input optimizer. -/
theorem optCostJoint_spec (cobs cint : V → ℕ) :
    ∃ m : ℕ, optCostJoint G S cobs cint = m ∧
      IsLeast {r | ∃ p, Disjoint p.1 p.2 ∧ (∀ C ∈ G.ccomps S, GoodInput G C p) ∧
        inputCostN cobs cint p = r} m := by
  have hne : ((jointInputs G S).image (inputCostN cobs cint)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (mem_jointInputs.mpr
      ⟨disjoint_paOut G S, fun _ hC => GoodInput_joint_canonical hC⟩)⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  refine ⟨m, hm, ?_, ?_⟩
  · obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
    exact ⟨p, (mem_jointInputs.mp hp).1, (mem_jointInputs.mp hp).2, hpm⟩
  · rintro r ⟨p, hd, hg, rfl⟩
    have := Finset.min_le (Finset.mem_image_of_mem (inputCostN cobs cint)
      (mem_jointInputs.mpr ⟨hd, hg⟩))
    rw [hm] at this
    exact_mod_cast this

/-- The multi-input optimum is at most the best single joint input. -/
theorem optCostMulti_le_joint (cobs cint : V → ℕ) :
    optCostMulti G S cobs cint ≤ optCostJoint G S cobs cint := by
  obtain ⟨m₁, h₁, _, l₁⟩ := optCostMulti_spec (G := G) (S := S) cobs cint
  obtain ⟨m₂, h₂, ⟨p, hd, hg, hpm⟩, _⟩ := optCostJoint_spec (G := G) (S := S) cobs cint
  have hid : Identifies G S {p} := identifies_iff_cover.mpr
    ⟨fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hd,
      fun C hC => ⟨p, Finset.mem_singleton_self _, hg C hC⟩⟩
  have := l₁ ⟨{p}, hid, rfl⟩
  simp only [familyCostWith, Finset.sum_singleton, hpm] at this
  rw [h₁, h₂]
  exact_mod_cast this

end Optimizer

/-! ### 6. `decide`-checked examples -/

section Examples

/-- Fork `0 → 1`, `0 → 2` (Markovian); `S = {1, 2}` has two c-components `{1}`, `{2}`. -/
def forkGraph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3, Relation.TransGen (fun x y : Fin 3 =>
        (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- **Combining is strictly cheaper.** Unit costs on the fork: the optimal family is ONE input
(`P(1, 2 | do 0)` or `P(V)`) of cost `3`, whereas the best separate inputs for `{1}` and `{2}`
cost `2` each (total `4`): the shared parent `0` is paid once. -/
theorem fork_combine_cheaper :
    forkGraph.ccomps ({1, 2} : Finset (Fin 3)) = {{1}, {2}} ∧
      optCostMulti forkGraph ({1, 2} : Finset (Fin 3)) (fun _ => 1) (fun _ => 1) = (3 : ℕ) ∧
      optCostJoint forkGraph ({1, 2} : Finset (Fin 3)) (fun _ => 1) (fun _ => 1) = (3 : ℕ) ∧
      optFamilies forkGraph ({1, 2} : Finset (Fin 3)) (fun _ => 1) (fun _ => 1) =
        {{({0, 1, 2}, ∅)}, {({1, 2}, {0})}} ∧
      optCost forkGraph ({1} : Finset (Fin 3)) (fun _ => 1) (fun _ => 1) = (2 : ℕ) ∧
      optCost forkGraph ({2} : Finset (Fin 3)) (fun _ => 1) (fun _ => 1) = (2 : ℕ) := by
  set_option maxRecDepth 100000 in decide +kernel

/-- `0 → 1, 0 → 2, 1 → 2, 2 → 3`, `0 ↔ 1`, `0 ↔ 2`, `1 ↔ 3`; `S = {0, 3}` has c-components
`{0}`, `{3}` (no bidirected edge inside `S`). -/
def sepGraph : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstanceAs
    (Decidable ((x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)))
  uChild₁ u := if u = 2 then 1 else 0
  uChild₂ u := if u = 0 then 1 else if u = 1 then 2 else 3
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4, Relation.TransGen (fun x y : Fin 4 =>
        (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Observation cost `1`; intervention cost `1` on `0`, `5` elsewhere. -/
def sepCobs : Fin 4 → ℕ := fun _ => 1
/-- See `sepCobs`. -/
def sepCint : Fin 4 → ℕ := fun v => if v = 0 then 1 else 5

/-- Raw optimizer runs on `sepGraph`. -/
theorem sep_runs :
    sepGraph.ccomps ({0, 3} : Finset (Fin 4)) = {{0}, {3}} ∧
      optCostMulti sepGraph ({0, 3} : Finset (Fin 4)) sepCobs sepCint = (5 : ℕ) ∧
      optCostJoint sepGraph ({0, 3} : Finset (Fin 4)) sepCobs sepCint = (7 : ℕ) ∧
      optFamilies sepGraph ({0, 3} : Finset (Fin 4)) sepCobs sepCint =
        {{({0}, ∅), ({1, 2, 3}, {0})}} := by
  set_option maxRecDepth 100000 in decide +kernel

/-- **One input can serve all components, but the optimum needs at least two.** On `sepGraph`, the
least cost of any identifying family is `5`, while every single input good for both components costs
`≥ 7`; so every optimal family has at least two inputs. By `sep_runs` and
`mem_optFamilies_of_optimal`, `{P(0), P(1, 2, 3 | do 0)}` is the only optimal family arising from an
assignment. (Informal mechanism: the cheap input for `{3}` intervenes on `0 ∈ S`, while a joint input
must observe `0`.) -/
theorem sep_two_inputs_needed :
    IsLeast {r | ∃ 𝒟, Identifies sepGraph ({0, 3} : Finset (Fin 4)) 𝒟 ∧
        familyCostWith (fun p => (inputCostN sepCobs sepCint p : ℝ)) 𝒟 = r} (5 : ℝ) ∧
      ∀ p : Finset (Fin 4) × Finset (Fin 4), Disjoint p.1 p.2 →
        (∀ C ∈ sepGraph.ccomps ({0, 3} : Finset (Fin 4)), GoodInput sepGraph C p) →
        7 ≤ inputCostN sepCobs sepCint p := by
  obtain ⟨h1, h2, h3, _⟩ := sep_runs
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm, hl⟩ := optCostMulti_spec (G := sepGraph) (S := ({0, 3} : Finset (Fin 4)))
      sepCobs sepCint
    rw [h2] at hm
    have : m = 5 := by exact_mod_cast hm.symm
    subst this
    exact_mod_cast hl
  · intro p hd hg
    obtain ⟨m, hm, _, hl⟩ := optCostJoint_spec (G := sepGraph) (S := ({0, 3} : Finset (Fin 4)))
      sepCobs sepCint
    rw [h3] at hm
    have : m = 7 := by exact_mod_cast hm.symm
    subst this
    exact hl ⟨p, hd, hg, rfl⟩

/-- Inputs with intervention set inside `{0}` (only `0` may be intervened on). -/
def sepMenu : Finset (Finset (Fin 4) × Finset (Fin 4)) := {({0}, ∅), ({1, 2, 3}, {0})}

/-- **Restricted design: no single input can serve all components.** If only vertex `0` may be
intervened on, no disjoint input with `Y ⊆ {0}` is good for both components of `S = {0, 3}`,
yet the two-input menu `{P(0), P(1, 2, 3 | do 0)}` (which respects the restriction) identifies `Q[S]`. -/
theorem sep_restricted_no_joint :
    (∀ p : Finset (Fin 4) × Finset (Fin 4), Disjoint p.1 p.2 → p.2 ⊆ {0} →
        ¬ ∀ C ∈ sepGraph.ccomps ({0, 3} : Finset (Fin 4)), GoodInput sepGraph C p) ∧
      PGIdentifiable sepGraph sepMenu ({0, 3} : Finset (Fin 4)) (Finset.univ \ {0, 3}) ∧
      ∀ p ∈ sepMenu, p.2 ⊆ {0} := by
  have hdec : ∀ p : Finset (Fin 4) × Finset (Fin 4), Disjoint p.1 p.2 → p.2 ⊆ {0} →
      ¬ ∀ C ∈ sepGraph.ccomps ({0, 3} : Finset (Fin 4)), goodB sepGraph C p.1 p.2 = true := by
    set_option maxRecDepth 100000 in decide +kernel
  have hdisj : ∀ p ∈ sepMenu, Disjoint p.1 p.2 := by
    set_option maxRecDepth 100000 in decide +kernel
  have hY : ∀ p ∈ sepMenu, p.2 ⊆ {0} := by
    set_option maxRecDepth 100000 in decide +kernel
  refine ⟨fun p hd hY hall => hdec p hd hY (fun C hC => goodB_iff.mpr (hall C hC)), ?_, hY⟩
  exact (multiGoodB_iff hdisj _).mp (by set_option maxRecDepth 100000 in decide +kernel)

end Examples

end MultiCComp
end Causality

#print axioms Causality.MultiCComp.PGIdentifiable_cfactor_iff_components
#print axioms Causality.MultiCComp.PGIdentifiable_multi_comp_iff
#print axioms Causality.MultiCComp.GoodInput_joint_canonical
#print axioms Causality.MultiCComp.multiGoodB_iff
#print axioms Causality.MultiCComp.exists_small_subfamily
#print axioms Causality.MultiCComp.minCost_multi_eq_assign
#print axioms Causality.MultiCComp.minCost_multi_eq_small
#print axioms Causality.MultiCComp.exists_minCost_multi
#print axioms Causality.MultiCComp.family_cost_lower_bound
#print axioms Causality.MultiCComp.canonical_multi_optimal_of_int_le_obs
#print axioms Causality.MultiCComp.district_multi_optimum
#print axioms Causality.MultiCComp.optCostMulti_spec
#print axioms Causality.MultiCComp.mem_optFamilies
#print axioms Causality.MultiCComp.optCostMulti_single
#print axioms Causality.MultiCComp.optCostMulti_le_sep
#print axioms Causality.MultiCComp.optCostJoint_spec
#print axioms Causality.MultiCComp.optCostMulti_le_joint
#print axioms Causality.MultiCComp.fork_combine_cheaper
#print axioms Causality.MultiCComp.sep_two_inputs_needed
#print axioms Causality.MultiCComp.sep_restricted_no_joint
#print axioms Causality.MultiCComp.mem_optFamilies_of_optimal
