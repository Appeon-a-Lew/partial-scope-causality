import Causality.MultiInputSingleCComp
import Causality.PGIDHorizon

/-!
# Minimum-Cost Partial-Scope Input Design for a Single C-Factor `Q[S]`

Setting: `S` is a single c-component of `G[S]`; the target is `Q[S] = Q(S, V \ S)`.
An *input* is a pair `(X, Y)` of disjoint vertex sets giving `Q(X, Y) = P(X | do(Y))`.
Each vertex outside `S` plays one of three roles: **M** (marginalized / not measured),
**O** (observed, `∈ X`) or **I** (intervened, `∈ Y`).

## Main results (all sorry-free)

1. **Cost model** `inputCost cobs cint (X, Y) = Σ_X cobs + Σ_Y cint`; `familyCost` = sum over inputs.
   `minCost_family_eq_minCost_single`: for nonnegative per-input costs (in particular `inputCost`,
   `inputCost` + a per-experiment charge), the minimum cost of an identifying family of disjoint
   inputs equals the minimum cost of a single `GoodInput` (consequence of `PGIdentifiable_multi_iff`).
   `free_baseline_useless`: adding the free baseline `P(V) = (V, ∅)` helps only if it is itself good.
2. **Semantic monotonicity** (for arbitrary targets / families):
   * `PGIdentifiable_refine`  : replacing each input by one with the same `Y` and larger `X` preserves p-gID
     (marginalization `QXY_marginal`) — role move **M → O**.
   * `PGIdentifiable_intervene` : for a target that intervenes on `v`, additionally intervening on `v`
     in every input preserves p-gID (surgery model `cutModel`, `pV v := 1/|Dom v|`) —
     role moves **O → I** and **M → I**.
   Consequences for `GoodInput` (`GoodInput_observe`, `GoodInput_intervene`, `GoodInput_intervene_set`):
   the good role vectors form an **up-set** for the order `M < O < I` on `V \ S`.
3. `GoodInput_canonical`: `(S, paOut S)` is always good;
   `GoodInput_full_iff`: `(V \ Y, Y)` is good iff `ID_Single_In G (V \ Y) S` (Akbari et al.'s full scope);
   `GoodInput_to_full`: every good `(X, Y)` yields the good full-scope input `(V \ Y, Y)`.
4. Cost consequences: `cost_lower_bound`, `canonical_optimal_of_int_le_obs` (unit costs ⇒ canonical
   optimal), `freeObs_costs_eq` (with `cobs = 0` the problem is exactly min-cost full-scope intervention
   design, hence NP-hard by Akbari–Etesami–Kiyavash 2022, Thm. 2); `exists_minCost_single` (the
   minimum exists for real costs).
5. `paBi_subset_Y`: confounded parents `pa↔(S)` must be intervened on (partial-scope analogue of
   Akbari et al. Lemma 4); `cost_lower_bound_paBi`, `canonical_optimal_of_paBi_eq`.
6. Polynomial special case: `GoodInput_district_iff` — if no latent confounder leaves `S`
   (`IsDistrict`, e.g. Markovian `G`), goodness is just the covering condition, and
   `district_optimum` attains the lower bound in closed form.
7. Counterexamples (`refute_shrinkX`, `refute_restrictX` on the front-door graph `phaseGraph`;
   `refute_IO` on `ioGraph`): "shrink `X` to `S ∪ (paOut S \ Y)`", "an optimal input has
   `X ⊆ S ∪ paOut S`" and "I → O preserves goodness" are all false.
8. Computable criterion `goodB` with the verified bridge `goodB_iff : goodB G S X Y = true ↔
   GoodInput G S (X, Y)` (mirrors `ID_Single` on `latProjGraph` via `PGIDHorizon`'s `latProjDirB` /
   `latProjBiB`); brute-force optimizer `optCost` / `optInputs` with correctness `optCost_spec`,
   `mem_optInputs`, `optCost_family`; `decide`-checked runs (`phase_optCost_freeObs`,
   `chain3_optInputs`, `chain3_family_minCost`, `confMed_optCost`, `fd4_optInputs`).
-/

open scoped BigOperators

namespace Causality
namespace MinCostInput

open GeneralizedQ PartialScope SingleInputLatProj MultiInputSingleCComp

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 1. Cost model and reduction of families to single inputs -/

/-- Cost of one input `(X, Y)`: observe `X`, intervene on `Y`. -/
def inputCost (cobs cint : V → ℝ) (p : Finset V × Finset V) : ℝ :=
  ∑ v ∈ p.1, cobs v + ∑ v ∈ p.2, cint v

/-- Cost of a family of inputs under an arbitrary per-input cost `κ`. -/
def familyCostWith (κ : Finset V × Finset V → ℝ) (𝒟 : Finset (Finset V × Finset V)) : ℝ :=
  ∑ p ∈ 𝒟, κ p

/-- Cost of a family of inputs (sum of input costs). -/
def familyCost (cobs cint : V → ℝ) (𝒟 : Finset (Finset V × Finset V)) : ℝ :=
  familyCostWith (inputCost cobs cint) 𝒟

/-- Per-input cost with an additional fixed charge `cexp` per experiment. -/
def inputCostExp (cexp : ℝ) (cobs cint : V → ℝ) (p : Finset V × Finset V) : ℝ :=
  cexp + inputCost cobs cint p

/-- A family of disjoint inputs identifying `Q[S]`. -/
def Identifies (G : SemiMarkovianGraph V U) (S : Finset V) (𝒟 : Finset (Finset V × Finset V)) :
    Prop :=
  (∀ p ∈ 𝒟, Disjoint p.1 p.2) ∧ PGIdentifiable G 𝒟 S (Finset.univ \ S)

/-- A single disjoint good input. -/
def GoodDisj (G : SemiMarkovianGraph V U) (S : Finset V) (p : Finset V × Finset V) : Prop :=
  Disjoint p.1 p.2 ∧ GoodInput G S p

omit [Fintype V] [DecidableEq V] in
lemma inputCost_nonneg {cobs cint : V → ℝ} (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v)
    (p : Finset V × Finset V) : 0 ≤ inputCost cobs cint p :=
  add_nonneg (Finset.sum_nonneg fun v _ => hobs v) (Finset.sum_nonneg fun v _ => hint v)

omit [Fintype V] [DecidableEq V] in
lemma inputCostExp_nonneg {cexp : ℝ} {cobs cint : V → ℝ} (hexp : 0 ≤ cexp)
    (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v) (p : Finset V × Finset V) :
    0 ≤ inputCostExp cexp cobs cint p :=
  add_nonneg hexp (inputCost_nonneg hobs hint p)

section Reduction

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- A single good input identifies `Q[S]`. -/
theorem identifies_singleton (hS : G.IsSingleCComp S) {p : Finset V × Finset V}
    (hp : GoodDisj G S p) : Identifies G S {p} := by
  refine ⟨fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp.1, ?_⟩
  exact (PGIdentifiable_multi_iff hS (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp.1)).mpr
    ⟨p, Finset.mem_singleton_self p, hp.2⟩

/-- Every identifying family contains a good input whose cost is at most the family cost
(for any nonnegative per-input cost). -/
theorem exists_good_le_familyCost (hS : G.IsSingleCComp S) {κ : Finset V × Finset V → ℝ}
    (hκ : ∀ p, 0 ≤ κ p) {𝒟 : Finset (Finset V × Finset V)} (h𝒟 : Identifies G S 𝒟) :
    ∃ p ∈ 𝒟, GoodDisj G S p ∧ κ p ≤ familyCostWith κ 𝒟 := by
  obtain ⟨p, hp, hgood⟩ := (PGIdentifiable_multi_iff hS h𝒟.1).mp h𝒟.2
  exact ⟨p, hp, ⟨h𝒟.1 p hp, hgood⟩,
    Finset.single_le_sum (fun q _ => hκ q) hp⟩

/-- **Theorem 1 (families reduce to single inputs).** For any nonnegative per-input cost `κ`,
the least cost of an identifying family of disjoint inputs equals the least cost of a single
disjoint good input. -/
theorem minCost_family_eq_minCost_single (hS : G.IsSingleCComp S) {κ : Finset V × Finset V → ℝ}
    (hκ : ∀ p, 0 ≤ κ p) (m : ℝ) :
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCostWith κ 𝒟 = r} m ↔
      IsLeast {r | ∃ p, GoodDisj G S p ∧ κ p = r} m := by
  constructor
  · rintro ⟨⟨𝒟, h𝒟, rfl⟩, hlow⟩
    obtain ⟨p, _, hp, hle⟩ := exists_good_le_familyCost hS hκ h𝒟
    have hge : familyCostWith κ 𝒟 ≤ κ p :=
      hlow ⟨{p}, identifies_singleton hS hp, by simp [familyCostWith]⟩
    refine ⟨⟨p, hp, le_antisymm hle hge⟩, ?_⟩
    rintro r ⟨q, hq, rfl⟩
    exact hlow ⟨{q}, identifies_singleton hS hq, by simp [familyCostWith]⟩
  · rintro ⟨⟨p, hp, rfl⟩, hlow⟩
    refine ⟨⟨{p}, identifies_singleton hS hp, by simp [familyCostWith]⟩, ?_⟩
    rintro r ⟨𝒟, h𝒟, rfl⟩
    obtain ⟨q, _, hq, hle⟩ := exists_good_le_familyCost hS hκ h𝒟
    exact (hlow ⟨q, hq, rfl⟩).trans hle

/-- Specialization of Theorem 1 to the observation/intervention cost model. -/
theorem minCost_family_eq_minCost_single_obsInt (hS : G.IsSingleCComp S) {cobs cint : V → ℝ}
    (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v) (m : ℝ) :
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCost cobs cint 𝒟 = r} m ↔
      IsLeast {r | ∃ p, GoodDisj G S p ∧ inputCost cobs cint p = r} m :=
  minCost_family_eq_minCost_single hS (inputCost_nonneg hobs hint) m

/-- Specialization of Theorem 1 with a fixed charge per experiment. -/
theorem minCost_family_eq_minCost_single_exp (hS : G.IsSingleCComp S) {cexp : ℝ}
    {cobs cint : V → ℝ} (hexp : 0 ≤ cexp) (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v)
    (m : ℝ) :
    IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧ familyCostWith (inputCostExp cexp cobs cint) 𝒟 = r} m ↔
      IsLeast {r | ∃ p, GoodDisj G S p ∧ inputCostExp cexp cobs cint p = r} m :=
  minCost_family_eq_minCost_single hS (inputCostExp_nonneg hexp hobs hint) m

/-- A free baseline input (e.g. `P(V) = (V, ∅)`) never combines with other inputs:
the enlarged family identifies `Q[S]` iff the baseline alone or one of the other inputs is good. -/
theorem free_baseline_useless (hS : G.IsSingleCComp S) {b : Finset V × Finset V}
    (hb : Disjoint b.1 b.2) {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G (insert b 𝒟) S (Finset.univ \ S) ↔
      GoodInput G S b ∨ PGIdentifiable G 𝒟 S (Finset.univ \ S) := by
  have hDisj' : ∀ p ∈ insert b 𝒟, Disjoint p.1 p.2 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hb
    · exact hDisj p hp
  rw [PGIdentifiable_multi_iff hS hDisj', PGIdentifiable_multi_iff hS hDisj]
  simp [Finset.mem_insert, or_and_right, exists_or]

end Reduction


/-! ### 2. Semantic monotonicity -/

section Surgery

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- Surgery model: the mechanism of `v` is replaced by the uniform distribution on `Dom v`
(no parents, no latent parents). Compatible with the same graph `G`. -/
noncomputable def cutModel (M : CausalModel G D) (v : V) : CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV w obs lat := if w = v then 1 / (Fintype.card (D.Dom v) : ℝ) else M.pV w obs lat
  pV_nonneg w obs lat := by
    split_ifs
    · positivity
    · exact M.pV_nonneg w obs lat
  pV_local w o₁ o₂ l₁ l₂ h₁ h₂ h₃ := by
    split_ifs
    · rfl
    · exact M.pV_local w o₁ o₂ l₁ l₂ h₁ h₂ h₃
  pV_sum_one w obs lat := by
    split_ifs with h
    · subst h
      have hc : (Fintype.card (D.Dom w) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    · exact M.pV_sum_one w obs lat

lemma cut_Q (M : CausalModel G D) (v : V) (A : Finset V) (obs : ObsAssign D) :
    (cutModel M v).Q A obs =
      if v ∈ A then 1 / (Fintype.card (D.Dom v) : ℝ) * M.Q (A.erase v) obs else M.Q A obs := by
  unfold CausalModel.Q
  split_ifs with hv
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun lat _ => ?_)
    rw [← Finset.mul_prod_erase A _ hv]
    have h1 : (cutModel M v).pV v obs lat = 1 / (Fintype.card (D.Dom v) : ℝ) := by
      simp [cutModel]
    have h2 : ∏ x ∈ A.erase v, (cutModel M v).pV x obs lat = ∏ x ∈ A.erase v, M.pV x obs lat := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      simp [cutModel, hwv]
    rw [h1, h2, mul_assoc]
    rfl
  · refine Finset.sum_congr rfl (fun lat _ => ?_)
    have h2 : ∏ x ∈ A, (cutModel M v).pV x obs lat = ∏ x ∈ A, M.pV x obs lat := by
      refine Finset.prod_congr rfl (fun w hw => ?_)
      have hwv : w ≠ v := fun h => hv (h ▸ hw)
      simp [cutModel, hwv]
    rw [h2]
    rfl

lemma cut_isPositive {M : CausalModel G D} (hpos : M.IsPositive) (v : V) :
    (cutModel M v).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [cut_Q]; simp only [Finset.mem_univ, ↓reduceIte]
  have hc : (0 : ℝ) < Fintype.card (D.Dom v) := by exact_mod_cast Fintype.card_pos
  exact mul_pos (by positivity) (M.Q_pos_of_isPositive hpos _ obs)

lemma cut_QXY_of_mem (M : CausalModel G D) {v : V} {X Y : Finset V} (hv : v ∈ Y)
    (obs : ObsAssign D) : (cutModel M v).QXY X Y obs = M.QXY X Y obs := by
  unfold CausalModel.QXY
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [cut_Q]; simp [hv]

lemma cut_QXY_of_not_mem (M : CausalModel G D) {v : V} {X Y : Finset V} (hv : v ∉ Y)
    (obs : ObsAssign D) : (cutModel M v).QXY X Y obs =
      1 / (Fintype.card (D.Dom v) : ℝ) *
        ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (X ∪ Y) o obs),
          M.Q (Finset.univ \ insert v Y) o := by
  unfold CausalModel.QXY
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [cut_Q, Finset.sdiff_insert]; simp [hv]

/-- Splitting a sum over assignments agreeing on `X ∪ Y` according to the value at `v ∉ X ∪ Y`. -/
lemma sum_agree_split (f : ObsAssign D → ℝ) {v : V} {X Y : Finset V} (hvX : v ∉ X) (hvY : v ∉ Y)
    (obs : ObsAssign D) :
    ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (X ∪ Y) o obs), f o =
      ∑ val : D.Dom v, ∑ o ∈ Finset.univ.filter
        (fun o : ObsAssign D => AgreeOn (X ∪ insert v Y) o (Function.update obs v val)), f o := by
  rw [← Finset.sum_fiberwise _ (fun o : ObsAssign D => o v)]
  refine Finset.sum_congr rfl (fun val _ => ?_)
  rw [Finset.filter_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_union,
    Finset.mem_insert]
  constructor
  · rintro ⟨hag, hov⟩ w hw
    by_cases hwv : w = v
    · subst hwv; rw [Function.update_self]; exact hov
    · rw [Function.update_of_ne hwv]
      rcases hw with hw | hw | hw
      · exact hag w (Or.inl hw)
      · exact absurd hw hwv
      · exact hag w (Or.inr hw)
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · have hwv : w ≠ v := by
        rintro rfl; rcases hw with hw | hw
        · exact hvX hw
        · exact hvY hw
      have := h w (by rcases hw with hw | hw <;> simp [hw])
      rwa [Function.update_of_ne hwv] at this
    · have := h v (Or.inr (Or.inl rfl))
      rwa [Function.update_self] at this

/-- Agreement of two models on `Q(X \ {v}, Y ∪ {v})` implies agreement of their surgery models on
`Q(X, Y)`. -/
lemma cut_QXY_agree (M₁ M₂ : CausalModel G D) {v : V} {X Y : Finset V}
    (h : ∀ o, M₁.QXY (X.erase v) (insert v Y) o = M₂.QXY (X.erase v) (insert v Y) o)
    (obs : ObsAssign D) : (cutModel M₁ v).QXY X Y obs = (cutModel M₂ v).QXY X Y obs := by
  by_cases hvY : v ∈ Y
  · rw [cut_QXY_of_mem M₁ hvY, cut_QXY_of_mem M₂ hvY]
    have hins : insert v Y = Y := Finset.insert_eq_of_mem hvY
    have hun : X.erase v ∪ Y = X ∪ Y := by
      ext w; by_cases hwv : w = v
      · subst hwv; simp [hvY]
      · simp [hwv]
    have := h obs
    unfold CausalModel.QXY at this ⊢
    rwa [hins, hun] at this
  · rw [cut_QXY_of_not_mem M₁ hvY, cut_QXY_of_not_mem M₂ hvY]
    by_cases hvX : v ∈ X
    · have hun : X.erase v ∪ insert v Y = X ∪ Y := by
        ext w; by_cases hwv : w = v
        · subst hwv; simp [hvX]
        · simp [hwv]
      have := h obs
      unfold CausalModel.QXY at this
      rw [hun] at this
      rw [this]
    · rw [sum_agree_split _ hvX hvY, sum_agree_split _ hvX hvY]
      congr 1
      refine Finset.sum_congr rfl (fun val _ => ?_)
      have := h (Function.update obs v val)
      unfold CausalModel.QXY at this
      rwa [Finset.erase_eq_of_notMem hvX] at this

end Surgery

section Mono

variable {G : SemiMarkovianGraph V U}

/-- **Role move M → O (semantic).** Replacing every input by one with the same intervention set and a
larger (still disjoint) observation set preserves p-g-identifiability of any target. -/
theorem PGIdentifiable_refine {𝒟 𝒟' : Finset (Finset V × Finset V)} {X Y : Finset V}
    (href : ∀ p ∈ 𝒟, ∃ q ∈ 𝒟', q.2 = p.2 ∧ p.1 ⊆ q.1 ∧ Disjoint q.1 q.2)
    (hid : PGIdentifiable G 𝒟 X Y) : PGIdentifiable G 𝒟' X Y := by
  intro D M₁ M₂ h₁ h₂ heq obs
  refine hid D M₁ M₂ h₁ h₂ (fun p hp o => ?_) obs
  obtain ⟨q, hq, hY, hX, hd⟩ := href p hp
  have e₁ := QXY_marginal M₁ (Z := q.1 \ p.1) Finset.sdiff_subset hd o
  have e₂ := QXY_marginal M₂ (Z := q.1 \ p.1) Finset.sdiff_subset hd o
  have hset : q.1 \ (q.1 \ p.1) = p.1 := Finset.sdiff_sdiff_eq_self hX
  rw [hset, hY] at e₁ e₂
  rw [← e₁, ← e₂]
  exact CausalModel.sumOver_congr (fun o' _ => by rw [← hY]; exact heq q hq o')

/-- **Role moves O → I and M → I (semantic).** If the target intervenes on `v`, then additionally
intervening on `v` in every input (and dropping it from the observed sets) preserves
p-g-identifiability. Proof: surgery models `cutModel M v`. -/
theorem PGIdentifiable_intervene {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} {v : V}
    (hv : v ∈ Y) (hid : PGIdentifiable G 𝒟 X Y) :
    PGIdentifiable G (𝒟.image (fun p => (p.1.erase v, insert v p.2))) X Y := by
  intro D M₁ M₂ h₁ h₂ heq obs
  have := hid D (cutModel M₁ v) (cutModel M₂ v) (cut_isPositive h₁ v) (cut_isPositive h₂ v)
    (fun p hp o => cut_QXY_agree M₁ M₂
      (fun o' => heq _ (Finset.mem_image_of_mem _ hp) o') o) obs
  rwa [cut_QXY_of_mem M₁ hv, cut_QXY_of_mem M₂ hv] at this

variable {S : Finset V}

lemma GoodInput_iff_PGId (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y) :
    GoodInput G S (X, Y) ↔ PGIdentifiable G {(X, Y)} S (Finset.univ \ S) :=
  (PGIdentifiable_single_iff_latProj_ID hS hd).symm

/-- `GoodInput` is preserved by **observing** an extra (non-intervened) vertex: role move M → O. -/
theorem GoodInput_observe (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y) {w : V}
    (hw : w ∉ Y) (hg : GoodInput G S (X, Y)) : GoodInput G S (insert w X, Y) := by
  have hd' : Disjoint (insert w X) Y := Finset.disjoint_insert_left.mpr ⟨hw, hd⟩
  rw [GoodInput_iff_PGId hS hd] at hg
  rw [GoodInput_iff_PGId hS hd']
  refine PGIdentifiable_refine (fun p hp => ?_) hg
  rw [Finset.mem_singleton.mp hp]
  exact ⟨(insert w X, Y), Finset.mem_singleton_self _, rfl, Finset.subset_insert w X, hd'⟩

/-- `GoodInput` is preserved by **intervening** on a vertex `v ∉ S`: role moves O → I and M → I. -/
theorem GoodInput_intervene (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y) {v : V}
    (hvS : v ∉ S) (hg : GoodInput G S (X, Y)) : GoodInput G S (X.erase v, insert v Y) := by
  have hd' : Disjoint (X.erase v) (insert v Y) :=
    Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase v X, hd.mono_left (Finset.erase_subset v X)⟩
  rw [GoodInput_iff_PGId hS hd] at hg
  rw [GoodInput_iff_PGId hS hd']
  have := PGIdentifiable_intervene (v := v) (by simp [hvS]) hg
  simpa using this

/-- Observing a whole set `T` of non-intervened vertices preserves goodness. -/
theorem GoodInput_observe_set (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y)
    (T : Finset V) (hT : Disjoint T Y) (hg : GoodInput G S (X, Y)) : GoodInput G S (X ∪ T, Y) := by
  induction T using Finset.induction_on with
  | empty => simpa using hg
  | @insert a T haT ih =>
    have hT' : Disjoint T Y := hT.mono_left (Finset.subset_insert a T)
    have haY : a ∉ Y := Finset.disjoint_left.mp hT (Finset.mem_insert_self a T)
    have hdT : Disjoint (X ∪ T) Y := Finset.disjoint_union_left.mpr ⟨hd, hT'⟩
    have := GoodInput_observe hS hdT haY (ih hT')
    have he : insert a (X ∪ T) = X ∪ insert a T := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rwa [he] at this

/-- Intervening on a whole set `T` disjoint from `S` preserves goodness. -/
theorem GoodInput_intervene_set (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y)
    (T : Finset V) (hT : Disjoint T S) (hg : GoodInput G S (X, Y)) :
    GoodInput G S (X \ T, Y ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simpa using hg
  | @insert a T haT ih =>
    have hT' : Disjoint T S := hT.mono_left (Finset.subset_insert a T)
    have haS : a ∉ S := Finset.disjoint_left.mp hT (Finset.mem_insert_self a T)
    have hdT : Disjoint (X \ T) (Y ∪ T) := by
      rw [Finset.disjoint_left]
      intro x hx hxYT
      rcases Finset.mem_union.mp hxYT with h | h
      · exact Finset.disjoint_left.mp hd (Finset.mem_sdiff.mp hx).1 h
      · exact (Finset.mem_sdiff.mp hx).2 h
    have := GoodInput_intervene hS hdT haS (ih hT')
    have he1 : (X \ T).erase a = X \ insert a T := by
      rw [Finset.sdiff_insert]
    have he2 : insert a (Y ∪ T) = Y ∪ insert a T := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rwa [he1, he2] at this

/-- Every good input yields the good **full-scope** input `(V \ Y, Y)` (observe everything not
intervened on). -/
theorem GoodInput_to_full (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y)
    (hg : GoodInput G S (X, Y)) : GoodInput G S (Finset.univ \ Y, Y) := by
  have := GoodInput_observe_set hS hd (Finset.univ \ Y) Finset.sdiff_disjoint hg
  have he : X ∪ (Finset.univ \ Y) = Finset.univ \ Y := by
    apply Finset.union_eq_right.mpr
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hd hx⟩
  rwa [he] at this

end Mono

/-! ### 3. Canonical input, full-scope inputs, cost bounds -/

section Canonical

variable {G : SemiMarkovianGraph V U} {S : Finset V}

lemma disjoint_paOut (G : SemiMarkovianGraph V U) (S : Finset V) : Disjoint S (paOut G S) := by
  rw [Finset.disjoint_right]
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1

/-- The **canonical input** `(S, paOut S)`, i.e. `P(S | do(Pa(S) \ S))`, is always good. -/
theorem GoodInput_canonical (hS : G.IsSingleCComp S) : GoodInput G S (S, paOut G S) := by
  rw [GoodInput_iff_PGId hS (disjoint_paOut G S)]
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

/-- **Full-scope inputs.** `(V \ Y, Y)` is good iff `Q[S]` is identifiable from the single
interventional distribution `Q[V \ Y] = P(V \ Y | do(Y))`, i.e. iff `ID_Single_In G (V \ Y) S`
(the setting of Akbari, Etesami & Kiyavash 2022). -/
theorem GoodInput_full_iff (hS : G.IsSingleCComp S) {Y : Finset V} :
    GoodInput G S (Finset.univ \ Y, Y) ↔ ID_Single_In G (Finset.univ \ Y) S = true := by
  rw [GoodInput_iff_PGId hS Finset.sdiff_disjoint]
  have hY : Finset.univ \ (Finset.univ \ Y) = Y := Finset.sdiff_sdiff_eq_self (Finset.subset_univ Y)
  have key : PGIdentifiable G {(Finset.univ \ Y, Y)} S (Finset.univ \ S) ↔
      QGIdentifiable G {Finset.univ \ Y} S := by
    constructor
    · intro h D M₁ M₂ h₁ h₂ heq obs
      have := h D M₁ M₂ h₁ h₂ (fun p hp o => by
        rw [Finset.mem_singleton.mp hp]
        have e₁ := M₁.QXY_eq_Q_of_compl (Finset.univ \ Y) o
        have e₂ := M₂.QXY_eq_Q_of_compl (Finset.univ \ Y) o
        rw [hY] at e₁ e₂
        rw [e₁, e₂]
        exact heq _ (Finset.mem_singleton_self _) o) obs
      rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this
    · intro h D M₁ M₂ h₁ h₂ heq obs
      rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
      refine h D M₁ M₂ h₁ h₂ (fun A hA o => ?_) obs
      rw [Finset.mem_singleton.mp hA]
      have e₁ := M₁.QXY_eq_Q_of_compl (Finset.univ \ Y) o
      have e₂ := M₂.QXY_eq_Q_of_compl (Finset.univ \ Y) o
      rw [hY] at e₁ e₂
      rw [← e₁, ← e₂]
      exact heq _ (Finset.mem_singleton_self _) o
  rw [key, thm_main_kivva hS]
  simp

/-- Every good input gives a full-scope intervention set: `ID_Single_In G (V \ Y) S`. -/
theorem ID_Single_In_of_GoodInput (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y)
    (hg : GoodInput G S (X, Y)) : ID_Single_In G (Finset.univ \ Y) S = true :=
  (GoodInput_full_iff hS).mp (GoodInput_to_full hS hd hg)

/-- **Lower bound.** Every disjoint good input costs at least
`Σ_{S} cobs + Σ_{paOut S} min(cobs, cint)`. -/
theorem cost_lower_bound {cobs cint : V → ℝ} (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v)
    {p : Finset V × Finset V} (hp : GoodDisj G S p) :
    ∑ v ∈ S, cobs v + ∑ v ∈ paOut G S, min (cobs v) (cint v) ≤ inputCost cobs cint p := by
  obtain ⟨hd, hSX, hpa, _⟩ := hp
  set P := paOut G S
  have hsplit := Finset.sum_filter_add_sum_filter_not P (· ∈ p.1) (fun v => min (cobs v) (cint v))
  have hPX : P.filter (· ∈ p.1) ⊆ p.1 := fun v hv => (Finset.mem_filter.mp hv).2
  have hPY : P.filter (· ∉ p.1) ⊆ p.2 := by
    intro v hv
    obtain ⟨hvP, hvX⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp (hpa hvP)).resolve_left hvX
  have hdisjSP : Disjoint S (P.filter (· ∈ p.1)) :=
    (disjoint_paOut G S).mono_right (Finset.filter_subset _ _)
  have h1 : ∑ v ∈ S, cobs v + ∑ v ∈ P.filter (· ∈ p.1), cobs v ≤ ∑ v ∈ p.1, cobs v := by
    rw [← Finset.sum_union hdisjSP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hSX hPX)
      (fun v _ _ => hobs v)
  have h2 : ∑ v ∈ P.filter (· ∉ p.1), cint v ≤ ∑ v ∈ p.2, cint v :=
    Finset.sum_le_sum_of_subset_of_nonneg hPY (fun v _ _ => hint v)
  have h3 : ∑ v ∈ P.filter (· ∈ p.1), min (cobs v) (cint v) ≤ ∑ v ∈ P.filter (· ∈ p.1), cobs v :=
    Finset.sum_le_sum (fun v _ => min_le_left _ _)
  have h4 : ∑ v ∈ P.filter (· ∉ p.1), min (cobs v) (cint v) ≤ ∑ v ∈ P.filter (· ∉ p.1), cint v :=
    Finset.sum_le_sum (fun v _ => min_le_right _ _)
  unfold inputCost
  linarith

/-- **Intervention-dominant costs ⇒ canonical input optimal.** If `cint p ≤ cobs p` for every
`p ∈ paOut S` (e.g. unit costs), the canonical input `(S, paOut S)` has minimum cost among all good
inputs. -/
theorem canonical_optimal_of_int_le_obs {cobs cint : V → ℝ} (hobs : ∀ v, 0 ≤ cobs v)
    (hint : ∀ v, 0 ≤ cint v) (hle : ∀ v ∈ paOut G S, cint v ≤ cobs v)
    {p : Finset V × Finset V} (hp : GoodDisj G S p) :
    inputCost cobs cint (S, paOut G S) ≤ inputCost cobs cint p := by
  have h := cost_lower_bound hobs hint hp
  have he : ∑ v ∈ paOut G S, min (cobs v) (cint v) = ∑ v ∈ paOut G S, cint v :=
    Finset.sum_congr rfl (fun v hv => min_eq_right (hle v hv))
  unfold inputCost
  rw [he] at h
  exact h

/-- Unit costs: the canonical input is optimal. -/
theorem canonical_optimal_unit {p : Finset V × Finset V} (hp : GoodDisj G S p) :
    inputCost (fun _ => (1 : ℝ)) (fun _ => 1) (S, paOut G S) ≤ inputCost (fun _ => 1) (fun _ => 1) p :=
  canonical_optimal_of_int_le_obs (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun _ _ => le_rfl) hp

/-- **Free observation = full-scope min-cost intervention design.** With `cobs = 0`, the achievable
costs of good partial-scope inputs are exactly the achievable costs `C(A)` of intervention sets `A`
(disjoint from `S`) with `Q[S]` identifiable from `Q[V \ A]` (problem (2) of Akbari et al. 2022). -/
theorem freeObs_costs_eq (hS : G.IsSingleCComp S) (cint : V → ℝ) :
    {r | ∃ p, GoodDisj G S p ∧ inputCost (fun _ => 0) cint p = r} =
      {r | ∃ A : Finset V, Disjoint S A ∧ ID_Single_In G (Finset.univ \ A) S = true ∧
        ∑ v ∈ A, cint v = r} := by
  ext r
  constructor
  · rintro ⟨⟨X, Y⟩, ⟨hd, hg⟩, rfl⟩
    refine ⟨Y, hd.mono_left hg.1, ID_Single_In_of_GoodInput hS hd hg, ?_⟩
    simp [inputCost]
  · rintro ⟨A, _, hA, rfl⟩
    exact ⟨(Finset.univ \ A, A), ⟨Finset.sdiff_disjoint, (GoodInput_full_iff hS).mpr hA⟩,
      by simp [inputCost]⟩

/-- The minimum single-input cost exists (finitely many inputs; the canonical input is good). Combined
with `minCost_family_eq_minCost_single`, the minimum family cost exists and equals it. -/
theorem exists_minCost_single (hS : G.IsSingleCComp S) (κ : Finset V × Finset V → ℝ) :
    ∃ m, IsLeast {r | ∃ p, GoodDisj G S p ∧ κ p = r} m := by
  classical
  let T := ((Finset.univ : Finset (Finset V × Finset V)).filter (fun p => GoodDisj G S p)).image κ
  have hT : T.Nonempty := ⟨κ (S, paOut G S), Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, disjoint_paOut G S, GoodInput_canonical hS⟩)⟩
  refine ⟨T.min' hT, ?_⟩
  have hset : {r | ∃ p, GoodDisj G S p ∧ κ p = r} = (T : Set ℝ) := by
    ext r; simp [T]
  rw [hset]
  exact Finset.isLeast_min' T hT

end Canonical

/-! ### 4. Parents confounded with `S` must be intervened on (partial-scope Lemma 4 of Akbari et al.) -/

section PaBi

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- `pa↔(S)`: outside parents of `S` that share a latent confounder with some vertex of `S`. -/
def paBi (G : SemiMarkovianGraph V U) (S : Finset V) : Finset V :=
  (paOut G S).filter (fun p => ∃ s ∈ S, ∃ u : U,
    (G.uChild₁ u = s ∧ G.uChild₂ u = p) ∨ (G.uChild₁ u = p ∧ G.uChild₂ u = s))

lemma paBi_subset_paOut : paBi G S ⊆ paOut G S := Finset.filter_subset _ _

/-- `ID_Single_In G (insert p S) S = false` for a confounded parent `p ∈ pa↔(S)`. -/
lemma ID_Single_In_insert_paBi_false {p : V} (hp : p ∈ paBi G S) :
    ID_Single_In G (insert p S) S = false := by
  obtain ⟨hpP, s', hs', u, hu⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hpS, s, hs, hps⟩ := Finset.mem_filter.mp hpP
  set A := insert p S
  have hSA : S ⊆ A := Finset.subset_insert p S
  have hpA : p ∈ A := Finset.mem_insert_self p S
  have hanc : G.ancIn A S = A := by
    apply Finset.Subset.antisymm (G.ancIn_subset A S)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact G.mem_ancIn_iff.mpr ⟨s, Finset.mem_inter.mpr ⟨hs, hSA hs⟩, hpA,
        Relation.ReflTransGen.single ⟨hpA, hSA hs, hps⟩⟩
    · exact G.subset_ancIn hSA hx
  have hstep : idStep G S A = A := by
    unfold idStep
    rw [hanc]
    apply Finset.Subset.antisymm (G.ccompOfSet_subset A S)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine G.mem_ccompOfSet_iff.mpr ⟨s', Finset.mem_inter.mpr ⟨hs', hSA hs'⟩,
        Relation.ReflTransGen.single ⟨hSA hs', hpA, u, hu⟩⟩
    · exact G.subset_ccompOfSet hSA hx
  unfold ID_Single_In
  rw [Function.iterate_fixed hstep]
  simp only [decide_eq_false_iff_not, not_and]
  intro _ hAS
  exact hpS (hAS ▸ hpA)

/-- **Confounded parents must be intervened on.** In every disjoint good input `(X, Y)`,
`pa↔(S) ⊆ Y` (observing a confounded parent always creates a hedge). -/
theorem paBi_subset_Y (hS : G.IsSingleCComp S) {X Y : Finset V} (hd : Disjoint X Y)
    (hg : GoodInput G S (X, Y)) : paBi G S ⊆ Y := by
  intro p hp
  have hpX : p ∈ X ∪ Y := hg.2.1 (paBi_subset_paOut hp)
  rcases Finset.mem_union.mp hpX with hpX | hpY
  · exfalso
    have hpS : p ∉ S := (Finset.mem_filter.mp (paBi_subset_paOut hp)).2.1
    set A := insert p S
    have hT : Disjoint (Finset.univ \ A) S :=
      Finset.disjoint_left.mpr (fun x hx hxS =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem hxS))
    have h1 := GoodInput_intervene_set hS hd (Finset.univ \ A) hT hg
    have hAX : A ⊆ X := Finset.insert_subset hpX hg.1
    have e1 : X \ (Finset.univ \ A) = Finset.univ \ (Finset.univ \ A) := by
      rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)]
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact ⟨fun h => h.2, fun h => ⟨hAX h, h⟩⟩
    have e2 : Y ∪ (Finset.univ \ A) = Finset.univ \ A := by
      apply Finset.union_eq_right.mpr
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyA => ?_⟩
      exact Finset.disjoint_left.mp hd (hAX hyA) hy
    rw [e1, e2] at h1
    have h2 := (GoodInput_full_iff hS).mp h1
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ A), ID_Single_In_insert_paBi_false hp] at h2
    exact Bool.false_ne_true h2
  · exact hpY

end PaBi

/-! ### 5. Certified examples and counterexamples -/

section Examples

lemma phase_S : phaseGraph.IsSingleCComp ({2} : Finset (Fin 3)) := by
  unfold SemiMarkovianGraph.IsSingleCComp; decide

/-- On the front-door graph `phaseGraph` (`0 → 1 → 2`, `0 ↔ 2`), `P(V)` is a good input for `Q[{2}]`. -/
theorem phase_full_good : GoodInput phaseGraph ({2} : Finset (Fin 3)) (Finset.univ, ∅) := by
  have := (GoodInput_full_iff phase_S (Y := ∅)).mpr (by decide)
  simpa using this

/-- ... but the observational input `P(1, 2)` (mediator and outcome, marginalizing `0`) is not. -/
theorem phase_12_bad : ¬ GoodInput phaseGraph ({2} : Finset (Fin 3)) ({1, 2}, ∅) := by
  intro hg
  apply phase_unrestricted_unidentifiable
  have hdisj : ∀ p ∈ phaseInputs, Disjoint p.1 p.2 := by decide
  have h := (PGIdentifiable_multi_iff phase_S hdisj).mpr ⟨({1, 2}, ∅), by decide, hg⟩
  have he : (Finset.univ \ {2} : Finset (Fin 3)) = {0, 1} := by decide
  rwa [he] at h

lemma phase_paOut : paOut phaseGraph ({2} : Finset (Fin 3)) = {1} := by decide

/-- **Refutation: shrinking `X` to `S ∪ (paOut S \ Y)` does not preserve goodness.** -/
theorem refute_shrinkX :
    GoodInput phaseGraph ({2} : Finset (Fin 3)) (Finset.univ, ∅) ∧
      ¬ GoodInput phaseGraph ({2} : Finset (Fin 3)) ({2} ∪ (paOut phaseGraph {2} \ ∅), ∅) := by
  refine ⟨phase_full_good, ?_⟩
  rw [phase_paOut]
  have he : ({2} ∪ ({1} \ ∅) : Finset (Fin 3)) = {1, 2} := by decide
  rw [he]
  exact phase_12_bad

/-- **Refutation: an optimal input need not satisfy `X ⊆ S ∪ paOut S`.** With free observation and
unit intervention costs on the front-door graph, `P(V)` costs `0`, while every good input with
`X ⊆ S ∪ paOut S = {1, 2}` costs at least `1`. -/
theorem refute_restrictX :
    GoodDisj phaseGraph ({2} : Finset (Fin 3)) (Finset.univ, ∅) ∧
      inputCost (fun _ => (0 : ℝ)) (fun _ => 1) ((Finset.univ : Finset (Fin 3)), ∅) = 0 ∧
      ∀ p : Finset (Fin 3) × Finset (Fin 3), GoodDisj phaseGraph {2} p →
        p.1 ⊆ {2} ∪ paOut phaseGraph {2} → 1 ≤ inputCost (fun _ => (0 : ℝ)) (fun _ => 1) p := by
  refine ⟨⟨by simp, phase_full_good⟩, by simp [inputCost], ?_⟩
  rintro ⟨X, Y⟩ ⟨_, hg⟩ hX
  rw [phase_paOut] at hX
  have hc : inputCost (fun _ => (0 : ℝ)) (fun _ => 1) (X, Y) = (Y.card : ℝ) := by
    simp [inputCost]
  rw [hc]
  rcases Y.eq_empty_or_nonempty with hY | hY
  · exfalso
    subst hY
    have h2 : (2 : Fin 3) ∈ X := hg.1 (by simp)
    have h1 : (1 : Fin 3) ∈ X := by
      have := hg.2.1 (by rw [phase_paOut]; simp : (1 : Fin 3) ∈ paOut phaseGraph {2})
      simpa using this
    have hXe : X = {1, 2} := by
      apply Finset.Subset.antisymm
      · intro x hx; have := hX hx; simp at this ⊢; tauto
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    exact phase_12_bad (hXe ▸ hg)
  · exact_mod_cast Finset.card_pos.mpr hY

/-- 3-node graph `1 → 2`, `0 ↔ 1`, `0 ↔ 2` (target `S = {0, 2}`, `1 ∈ pa↔(S)`). -/
def ioGraph : SemiMarkovianGraph (Fin 3) (Fin 2) where
  dir x y := x = 1 ∧ y = 2
  decDir x y := inferInstanceAs (Decidable (x = 1 ∧ y = 2))
  uChild₁ _ := 0
  uChild₂ u := if u = 0 then 1 else 2
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 3, Relation.TransGen (fun x y : Fin 3 => x = 1 ∧ y = 2) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩; decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩; omega
    exact lt_irrefl v.val (hlt v v h)

lemma io_S : ioGraph.IsSingleCComp ({0, 2} : Finset (Fin 3)) := by
  unfold SemiMarkovianGraph.IsSingleCComp; decide

/-- **Refutation: role move I → O does not preserve goodness.** `P(0, 2 | do(1))` is good for
`Q[{0,2}]`, but observing `1` instead (`P(V)`) is not. -/
theorem refute_IO :
    GoodInput ioGraph ({0, 2} : Finset (Fin 3)) ({0, 2}, {1}) ∧
      ¬ GoodInput ioGraph ({0, 2} : Finset (Fin 3)) (Finset.univ, ∅) := by
  constructor
  · have := (GoodInput_full_iff io_S (Y := {1})).mpr (by decide)
    have he : (Finset.univ \ {1} : Finset (Fin 3)) = {0, 2} := by decide
    rwa [he] at this
  · intro h
    have := (GoodInput_full_iff io_S (Y := ∅)).mp (by simpa using h)
    revert this
    decide

lemma chain3_S : chain3Graph.IsSingleCComp ({2} : Finset (Fin 3)) := by
  unfold SemiMarkovianGraph.IsSingleCComp; decide

/-- **Marginalization beats the canonical input.** On the chain `0 → 1 → 2` with `S = {2}`,
`cobs = 1`, `cint = 5`: the observational input `P(1, 2)` (marginalizing the ancestor `0`) is good
and optimal (cost `2`, matching `cost_lower_bound`), while the canonical `P(2 | do(1))` costs `6`. -/
theorem chain3_marginalization_optimal :
    GoodDisj chain3Graph ({2} : Finset (Fin 3)) ({1, 2}, ∅) ∧
      inputCost (fun _ => (1 : ℝ)) (fun _ => 5) (({1, 2} : Finset (Fin 3)), ∅) = 2 ∧
      inputCost (fun _ => (1 : ℝ)) (fun _ => 5) (({2} : Finset (Fin 3)), paOut chain3Graph {2}) = 6 ∧
      ∀ p, GoodDisj chain3Graph ({2} : Finset (Fin 3)) p →
        2 ≤ inputCost (fun _ => (1 : ℝ)) (fun _ => 5) p := by
  have hpa : paOut chain3Graph ({2} : Finset (Fin 3)) = {1} := by decide
  refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
  · rw [GoodInput_iff_PGId chain3_S (by simp)]
    have he : (Finset.univ \ {2} : Finset (Fin 3)) = {0, 1} := by decide
    rw [he]
    exact chain3_nonancestral_single_input_identifies_QS.2
  · norm_num [inputCost]
  · rw [hpa]; norm_num [inputCost]
  · intro p hp
    have := cost_lower_bound (cobs := fun _ => (1 : ℝ)) (cint := fun _ => (5 : ℝ))
      (fun _ => zero_le_one) (fun _ => by norm_num) hp
    rw [hpa] at this
    norm_num at this
    linarith

end Examples

/-! ### 6. Computable `GoodInput` test and verified brute-force optimizer -/

section Computable

variable (G : SemiMarkovianGraph V U)

/-- Marginalized set `W = An_{G[V \ Y]}(X) \ X` of an input. -/
def margSet (X Y : Finset V) : Finset V := G.ancIn (Finset.univ \ Y) X \ X

/-- Computable mirror of `ancStep` on `latProjGraph G X Y`, carried out on `V`. -/
def lpAncStep (W T A : Finset V) : Finset V :=
  A ∪ T.filter (fun x => ∃ y ∈ A, PGIDHorizon.latProjDirB G W x y = true)

/-- Computable mirror of `ccompStep` on `latProjGraph G X Y`. -/
def lpCCStep (W T A : Finset V) : Finset V :=
  A ∪ T.filter (fun y => ∃ a ∈ A, a ∈ T ∧ y ∈ T ∧ PGIDHorizon.latProjBiB G W a y = true)

/-- Computable mirror of `idStep` on `latProjGraph G X Y` (`n = |X|` iterations, as in Lean's
`ancIn`/`ccompOfSet` on the subtype). -/
def lpIdStep (W : Finset V) (n : ℕ) (S T : Finset V) : Finset V :=
  (lpCCStep G W ((lpAncStep G W T)^[n] (S ∩ T)))^[n] (S ∩ (lpAncStep G W T)^[n] (S ∩ T))

/-- **Computable single-input criterion.** -/
def goodB (S X Y : Finset V) : Bool :=
  decide (S ⊆ X ∧ paOut G S ⊆ X ∪ Y ∧
    (lpIdStep G (margSet G X Y) X.card S)^[X.card] X = S)

variable {G}

section Bridge

variable {X Y : Finset V}

local notation "Glp" => latProjGraph G X Y

omit [Fintype V] in
lemma img_union (A B : Finset (Vlp X)) :
    (A ∪ B).image Subtype.val = A.image Subtype.val ∪ B.image Subtype.val :=
  Finset.image_union A B

omit [Fintype V] in
lemma img_inter (A B : Finset (Vlp X)) :
    (A ∩ B).image Subtype.val = A.image Subtype.val ∩ B.image Subtype.val :=
  Finset.image_inter A B Subtype.val_injective

omit [Fintype V] in
lemma mem_img {A : Finset (Vlp X)} {v : V} :
    v ∈ A.image Subtype.val ↔ ∃ h : v ∈ X, (⟨v, h⟩ : Vlp X) ∈ A := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨⟨w, hw⟩, hA, rfl⟩; exact ⟨hw, hA⟩
  · rintro ⟨h, hA⟩; exact ⟨⟨v, h⟩, hA, rfl⟩

omit [Fintype V] in
lemma img_sub (A : Finset (Vlp X)) : A.image Subtype.val ⊆ X := by
  intro v hv; obtain ⟨h, _⟩ := mem_img.mp hv; exact h

lemma lp_dir_iff (a b : Vlp X) :
    (Glp).dir a b ↔ PGIDHorizon.latProjDirB G (margSet G X Y) a.val b.val = true := by
  rw [PGIDHorizon.latProjDirB_eq_true_iff]
  rfl

lemma lp_bi_iff (T : Finset (Vlp X)) (a b : Vlp X) :
    (Glp).biAdjIn T a b ↔
      a ∈ T ∧ b ∈ T ∧ PGIDHorizon.latProjBiB G (margSet G X Y) a.val b.val = true := by
  rw [PGIDHorizon.latProjBiB_eq_true_iff]
  unfold SemiMarkovianGraph.biAdjIn
  constructor
  · rintro ⟨ha, hb, u, hu⟩
    refine ⟨ha, hb, ?_⟩
    rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := u.property
      simp only [latProjGraph] at h1 h2
      rw [h1, h2] at this
      exact this
    · have := u.property
      simp only [latProjGraph] at h1 h2
      rw [h1, h2] at this
      exact latProjBi_symm G this
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha, hb, ⟨(a, b), h⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma img_ancStep (T A : Finset (Vlp X)) :
    ((Glp).ancStep T A).image Subtype.val =
      lpAncStep G (margSet G X Y) (T.image Subtype.val) (A.image Subtype.val) := by
  ext v
  simp only [SemiMarkovianGraph.ancStep, lpAncStep, img_union, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨hv, hx⟩ := mem_img.mp h
      obtain ⟨hT, y, hy, hdir⟩ := Finset.mem_filter.mp hx
      exact Or.inr ⟨mem_img.mpr ⟨hv, hT⟩, y.val, Finset.mem_image_of_mem _ hy,
        (lp_dir_iff _ _).mp hdir⟩
  · rintro (h | ⟨hT, y, hy, hdir⟩)
    · exact Or.inl h
    · obtain ⟨hv, hT'⟩ := mem_img.mp hT
      obtain ⟨hyX, hy'⟩ := mem_img.mp hy
      refine Or.inr (mem_img.mpr ⟨hv, Finset.mem_filter.mpr ⟨hT', ⟨y, hyX⟩, hy', ?_⟩⟩)
      exact (lp_dir_iff ⟨v, hv⟩ ⟨y, hyX⟩).mpr hdir

lemma img_ccStep (T A : Finset (Vlp X)) :
    ((Glp).ccompStep T A).image Subtype.val =
      lpCCStep G (margSet G X Y) (T.image Subtype.val) (A.image Subtype.val) := by
  ext v
  simp only [SemiMarkovianGraph.ccompStep, lpCCStep, img_union, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨hv, hx⟩ := mem_img.mp h
      obtain ⟨hT, a, ha, hbi⟩ := Finset.mem_filter.mp hx
      obtain ⟨haT, hvT, hB⟩ := (lp_bi_iff T a _).mp hbi
      exact Or.inr ⟨mem_img.mpr ⟨hv, hT⟩, a.val, Finset.mem_image_of_mem _ ha,
        Finset.mem_image_of_mem _ haT, Finset.mem_image_of_mem _ hvT, hB⟩
  · rintro (h | ⟨hT, a, ha, haT, _, hB⟩)
    · exact Or.inl h
    · obtain ⟨hv, hT'⟩ := mem_img.mp hT
      obtain ⟨haX, ha'⟩ := mem_img.mp ha
      obtain ⟨_, haT'⟩ := mem_img.mp haT
      refine Or.inr (mem_img.mpr ⟨hv, Finset.mem_filter.mpr ⟨hT', ⟨a, haX⟩, ha', ?_⟩⟩)
      exact (lp_bi_iff T ⟨a, haX⟩ ⟨v, hv⟩).mpr ⟨haT', hT', hB⟩

omit [Fintype V] [DecidableEq V] in
lemma card_Vlp : Fintype.card (Vlp X) = X.card := Fintype.card_coe X

lemma img_ancIn (T S' : Finset (Vlp X)) :
    ((Glp).ancIn T S').image Subtype.val =
      (lpAncStep G (margSet G X Y) (T.image Subtype.val))^[X.card]
        (S'.image Subtype.val ∩ T.image Subtype.val) := by
  unfold SemiMarkovianGraph.ancIn
  rw [card_Vlp]
  generalize X.card = n
  induction n with
  | zero => simp [img_inter]
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', img_ancStep, ih]

lemma img_ccompOfSet (T C : Finset (Vlp X)) :
    ((Glp).ccompOfSet T C).image Subtype.val =
      (lpCCStep G (margSet G X Y) (T.image Subtype.val))^[X.card]
        (C.image Subtype.val ∩ T.image Subtype.val) := by
  unfold SemiMarkovianGraph.ccompOfSet
  rw [card_Vlp]
  generalize X.card = n
  induction n with
  | zero => simp [img_inter]
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', img_ccStep, ih]

lemma img_idStep (S' T : Finset (Vlp X)) :
    (idStep (Glp) S' T).image Subtype.val =
      lpIdStep G (margSet G X Y) X.card (S'.image Subtype.val) (T.image Subtype.val) := by
  unfold idStep lpIdStep
  rw [img_ccompOfSet, img_ancIn]

lemma img_iterate_idStep (S' : Finset (Vlp X)) (n : ℕ) :
    ((idStep (Glp) S')^[n] Finset.univ).image Subtype.val =
      (lpIdStep G (margSet G X Y) X.card (S'.image Subtype.val))^[n] X := by
  induction n with
  | zero =>
    ext v; simp only [Function.iterate_zero, id_eq, mem_img, Finset.mem_univ, exists_prop, and_true]
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', img_idStep, ih]

omit [Fintype V] in
lemma img_subtype {S : Finset V} (hSX : S ⊆ X) :
    (S.subtype (· ∈ X)).image Subtype.val = S := by
  ext v
  simp only [Finset.mem_image, Finset.mem_subtype]
  exact ⟨fun ⟨w, hw, h⟩ => h ▸ hw, fun hv => ⟨⟨v, hSX hv⟩, hv, rfl⟩⟩

/-- **Bridge theorem.** The computable `goodB` decides `GoodInput`. -/
theorem goodB_iff {S : Finset V} : goodB G S X Y = true ↔ GoodInput G S (X, Y) := by
  unfold goodB GoodInput
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hSX, hpa, hfix⟩
    refine ⟨hSX, hpa, ?_⟩
    unfold ID_Single ID_Single_In
    simp only [decide_eq_true_eq]
    refine ⟨Finset.subset_univ _, ?_⟩
    apply Finset.image_injective Subtype.val_injective
    rw [card_Vlp, img_iterate_idStep, img_subtype hSX]
    exact hfix
  · rintro ⟨hSX, hpa, hid⟩
    refine ⟨hSX, hpa, ?_⟩
    unfold ID_Single ID_Single_In at hid
    simp only [decide_eq_true_eq] at hid
    have := congrArg (Finset.image Subtype.val) hid.2
    rw [card_Vlp, img_iterate_idStep, img_subtype hSX] at this
    exact this

end Bridge

/-- Computable cost with natural-number costs. -/
def inputCostN (cobs cint : V → ℕ) (p : Finset V × Finset V) : ℕ :=
  ∑ v ∈ p.1, cobs v + ∑ v ∈ p.2, cint v

/-- All disjoint inputs accepted by `goodB`. -/
def goodInputs (G : SemiMarkovianGraph V U) (S : Finset V) : Finset (Finset V × Finset V) :=
  (Finset.univ : Finset (Finset V × Finset V)).filter
    (fun p => Disjoint p.1 p.2 ∧ goodB G S p.1 p.2 = true)

/-- Brute-force optimal cost (`⊤` if no good input exists). -/
def optCost (G : SemiMarkovianGraph V U) (S : Finset V) (cobs cint : V → ℕ) : WithTop ℕ :=
  ((goodInputs G S).image (inputCostN cobs cint)).min

/-- All optimal inputs found by brute force. -/
def optInputs (G : SemiMarkovianGraph V U) (S : Finset V) (cobs cint : V → ℕ) :
    Finset (Finset V × Finset V) :=
  (goodInputs G S).filter (fun p => (inputCostN cobs cint p : WithTop ℕ) = optCost G S cobs cint)

variable {S : Finset V}

lemma mem_goodInputs {p : Finset V × Finset V} : p ∈ goodInputs G S ↔ GoodDisj G S p := by
  unfold goodInputs GoodDisj
  rw [Finset.mem_filter, ← goodB_iff]
  simp

/-- **Correctness of the brute-force optimizer.** For a single c-component `S`, `optCost` is the
least cost of a good disjoint input; by Theorem 1 it is also the least cost of any identifying
family of disjoint inputs. -/
theorem optCost_spec (hS : G.IsSingleCComp S) (cobs cint : V → ℕ) :
    ∃ m : ℕ, optCost G S cobs cint = m ∧
      IsLeast {r | ∃ p, GoodDisj G S p ∧ inputCostN cobs cint p = r} m := by
  have hne : ((goodInputs G S).image (inputCostN cobs cint)).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (mem_goodInputs.mpr
      ⟨disjoint_paOut G S, GoodInput_canonical hS⟩)⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  refine ⟨m, hm, ?_, ?_⟩
  · obtain ⟨p, hp, hpm⟩ := Finset.mem_image.mp (Finset.mem_of_min hm)
    exact ⟨p, mem_goodInputs.mp hp, hpm⟩
  · rintro r ⟨p, hp, rfl⟩
    have := Finset.min_le (Finset.mem_image_of_mem (inputCostN cobs cint) (mem_goodInputs.mpr hp))
    rw [hm] at this
    exact_mod_cast this

/-- Every input listed by `optInputs` is good and optimal. -/
theorem mem_optInputs (hS : G.IsSingleCComp S) {cobs cint : V → ℕ} {p : Finset V × Finset V}
    (hp : p ∈ optInputs G S cobs cint) :
    GoodDisj G S p ∧ ∀ q, GoodDisj G S q → inputCostN cobs cint p ≤ inputCostN cobs cint q := by
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
  refine ⟨mem_goodInputs.mp hp1, fun q hq => ?_⟩
  obtain ⟨m, hm, _, hlow⟩ := optCost_spec hS cobs cint
  rw [hm] at hp2
  have := hlow ⟨q, hq, rfl⟩
  have e : inputCostN cobs cint p = m := by exact_mod_cast hp2
  rw [e]; exact this

/-- The optimizer value is also the least cost of an identifying family (Theorem 1). -/
theorem optCost_family (hS : G.IsSingleCComp S) (cobs cint : V → ℕ) :
    ∃ m : ℕ, optCost G S cobs cint = m ∧
      IsLeast {r | ∃ 𝒟, Identifies G S 𝒟 ∧
        familyCostWith (fun p => (inputCostN cobs cint p : ℝ)) 𝒟 = r} (m : ℝ) := by
  obtain ⟨m, hm, hmin⟩ := optCost_spec hS cobs cint
  refine ⟨m, hm, (minCost_family_eq_minCost_single hS (fun p => Nat.cast_nonneg _) _).mpr ?_⟩
  obtain ⟨⟨p, hp, hpm⟩, hlow⟩ := hmin
  refine ⟨⟨p, hp, by rw [hpm]⟩, ?_⟩
  rintro r ⟨q, hq, rfl⟩
  exact_mod_cast hlow ⟨q, hq, rfl⟩

end Computable

/-! ### 4b. Polynomial special cases: districts and confounded parents -/

section District

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- `S` is a *district*: no latent confounder has exactly one child in `S`
(e.g. any `S` when `G` is Markovian). -/
def IsDistrict (G : SemiMarkovianGraph V U) (S : Finset V) : Prop :=
  ∀ u : U, G.uChild₁ u ∈ S ↔ G.uChild₂ u ∈ S

lemma isDistrict_of_isEmpty [IsEmpty U] : IsDistrict G S := fun u => isEmptyElim u

/-- Marginalized vertices are neither observed nor intervened on. -/
lemma not_mem_of_margSet {X Y : Finset V} {w : V} (hw : w ∈ margSet G X Y) : w ∉ X ∧ w ∉ Y := by
  obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.mp hw
  exact ⟨hw2, (Finset.mem_sdiff.mp (G.ancIn_subset _ _ hw1)).2⟩

/-- Paths through the marginalized set never enter `S` (all parents of `S` are observed or
intervened on): `reachVia G W x a` with `a ∈ S` forces `x = a`. In particular latent-projected
bidirected edges at `S` never come from marginalized forks. -/
lemma reachVia_into_S {X Y : Finset V} (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y) {x a : V}
    (ha : a ∈ S) (h : reachVia G (margSet G X Y) x a) : x = a := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨b, _, hbW, hba⟩
  · exact h.symm
  · exfalso
    obtain ⟨hbX, hbY⟩ := not_mem_of_margSet hbW
    by_cases hbS : b ∈ S
    · exact hbX (hSX hbS)
    · have : b ∈ paOut G S := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbS, a, ha, hba⟩
      rcases Finset.mem_union.mp (hpa this) with h' | h'
      · exact hbX h'
      · exact hbY h'

/-- A path through `W` starting outside `W` is trivial. -/
lemma reachVia_from_notW {W : Finset V} {x b : V} (hx : x ∉ W) (h : reachVia G W x b) : x = b := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, ⟨hxW, _⟩, _⟩
  · exact h
  · exact absurd hxW hx

/-- **Where hedges come from.** Every latent-projected bidirected edge at a target vertex `a ∈ S`
comes from a latent confounder of `G` with child `a` whose other child reaches `b` through the
marginalized set (marginalized forks never attach to `S`). -/
lemma latProjBi_at_S {X Y : Finset V} (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y) {a b : V}
    (ha : a ∈ S) (hab : latProjBi G (margSet G X Y) a b) :
    ∃ u : U, (G.uChild₁ u = a ∧ reachVia G (margSet G X Y) (G.uChild₂ u) b) ∨
      (G.uChild₂ u = a ∧ reachVia G (margSet G X Y) (G.uChild₁ u) b) := by
  rcases hab with ⟨_, ⟨w, hw, hwa, _⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · exact absurd (reachVia_into_S hSX hpa ha hwa ▸ hSX ha) (not_mem_of_margSet hw).1
  · exact ⟨u, Or.inl ⟨reachVia_into_S hSX hpa ha h1, h2⟩⟩
  · exact ⟨u, Or.inr ⟨reachVia_into_S hSX hpa ha h1, h2⟩⟩

/-- In a district, the latent projection has no bidirected edge leaving `S`. -/
lemma latProjBi_closed (hdist : IsDistrict G S) {X Y : Finset V} (hSX : S ⊆ X)
    (hpa : paOut G S ⊆ X ∪ Y) {a b : V} (ha : a ∈ S) (hab : latProjBi G (margSet G X Y) a b) :
    b ∈ S := by
  rcases hab with ⟨_, ⟨w, hw, hwa, _⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · exact absurd (reachVia_into_S hSX hpa ha hwa ▸ hSX ha) (not_mem_of_margSet hw).1
  · have e1 := reachVia_into_S hSX hpa ha h1
    have hc2 : G.uChild₂ u ∈ S := (hdist u).mp (e1 ▸ ha)
    have := reachVia_from_notW (fun h => (not_mem_of_margSet h).1 (hSX hc2)) h2
    exact this ▸ hc2
  · have e1 := reachVia_into_S hSX hpa ha h1
    have hc1 : G.uChild₁ u ∈ S := (hdist u).mpr (e1 ▸ ha)
    have := reachVia_from_notW (fun h => (not_mem_of_margSet h).1 (hSX hc1)) h2
    exact this ▸ hc1

/-- **District targets are easy.** If `S` is a district (e.g. `G` Markovian), an input is good iff
it covers `S` and its outside parents: `S ⊆ X` and `paOut S ⊆ X ∪ Y`. -/
theorem GoodInput_district_iff (hdist : IsDistrict G S) (hne : S.Nonempty) {X Y : Finset V} :
    GoodInput G S (X, Y) ↔ S ⊆ X ∧ paOut G S ⊆ X ∪ Y := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hSX, hpa⟩
    refine ⟨hSX, hpa, ?_⟩
    set Gl := latProjGraph G X Y
    set Sl : Finset (Vlp X) := S.subtype (· ∈ X)
    have hcl : ∀ T : Finset (Vlp X), Gl.ccompOfSet T Sl ⊆ Sl := by
      intro T y hy
      obtain ⟨x, hx, hpath⟩ := Gl.mem_ccompOfSet_iff.mp hy
      have hxS : x ∈ Sl := (Finset.mem_inter.mp hx).1
      clear hy
      induction hpath with
      | refl => exact hxS
      | @tail b c _ hbc ih =>
        obtain ⟨_, _, u, hu⟩ := hbc
        have hbS : b.val ∈ S := Finset.mem_subtype.mp ih
        have hprop := u.property
        have hbi : latProjBi G (margSet G X Y) b.val c.val := by
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [Gl, latProjGraph] at h1 h2
            rw [h1, h2] at hprop; exact hprop
          · simp only [Gl, latProjGraph] at h1 h2
            rw [h1, h2] at hprop; exact latProjBi_symm G hprop
        exact Finset.mem_subtype.mpr (latProjBi_closed hdist hSX hpa hbS hbi)
    have hstep : ∀ T : Finset (Vlp X), Sl ⊆ T → idStep Gl Sl T = Sl := by
      intro T hT
      exact Finset.Subset.antisymm (hcl _) (subset_idStep Gl hT)
    have hiter : ∀ k : ℕ, (idStep Gl Sl)^[k + 1] Finset.univ = Sl := by
      intro k
      induction k with
      | zero => exact hstep _ (Finset.subset_univ _)
      | succ k ih => rw [Function.iterate_succ_apply', ih]; exact hstep _ le_rfl
    have hcard : 0 < Fintype.card (Vlp X) := by
      rw [card_Vlp]; exact Finset.card_pos.mpr (hne.mono hSX)
    unfold ID_Single ID_Single_In
    simp only [decide_eq_true_eq]
    refine ⟨Finset.subset_univ _, ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
    rw [hk]
    exact hiter k

/-- For a district the lower bound `Σ_S cobs + Σ_{paOut} min(cobs, cint)` is attained
(observe a parent iff observing is cheaper): **polynomial-time optimum**. -/
theorem district_optimum (hdist : IsDistrict G S) (hne : S.Nonempty) (cobs cint : V → ℝ) :
    let P := (paOut G S).filter (fun v => cobs v ≤ cint v)
    GoodDisj G S (S ∪ P, paOut G S \ P) ∧
      inputCost cobs cint (S ∪ P, paOut G S \ P) =
        ∑ v ∈ S, cobs v + ∑ v ∈ paOut G S, min (cobs v) (cint v) := by
  intro P
  have hPpa : P ⊆ paOut G S := Finset.filter_subset _ _
  have hdSP : Disjoint S P := (disjoint_paOut G S).mono_right hPpa
  refine ⟨⟨?_, (GoodInput_district_iff hdist hne).mpr ⟨Finset.subset_union_left, ?_⟩⟩, ?_⟩
  · rw [Finset.disjoint_union_left]
    exact ⟨(disjoint_paOut G S).mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  · intro v hv
    by_cases hvP : v ∈ P
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hvP)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvP⟩)
  · unfold inputCost
    simp only
    rw [Finset.sum_union hdSP]
    have hsplit := Finset.sum_filter_add_sum_filter_not (paOut G S) (fun v => cobs v ≤ cint v)
      (fun v => min (cobs v) (cint v))
    have h1 : ∑ v ∈ P, min (cobs v) (cint v) = ∑ v ∈ P, cobs v :=
      Finset.sum_congr rfl (fun v hv => min_eq_left (Finset.mem_filter.mp hv).2)
    have hsd : paOut G S \ P = (paOut G S).filter (fun v => ¬ cobs v ≤ cint v) := by
      ext v; simp only [P, Finset.mem_sdiff, Finset.mem_filter]; tauto
    have h2 : ∑ v ∈ paOut G S \ P, min (cobs v) (cint v) = ∑ v ∈ paOut G S \ P, cint v := by
      refine Finset.sum_congr rfl (fun v hv => min_eq_right ?_)
      rw [hsd] at hv
      exact le_of_lt (not_le.mp (Finset.mem_filter.mp hv).2)
    rw [← hsd] at hsplit
    linarith

end District

section PaBiBound

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- Lower bound using confounded parents: every good input pays `Σ_S cobs + Σ_{pa↔(S)} cint`. -/
theorem cost_lower_bound_paBi (hS : G.IsSingleCComp S) {cobs cint : V → ℝ}
    (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v) {p : Finset V × Finset V}
    (hp : GoodDisj G S p) :
    ∑ v ∈ S, cobs v + ∑ v ∈ paBi G S, cint v ≤ inputCost cobs cint p := by
  obtain ⟨hd, hg⟩ := hp
  have hY := paBi_subset_Y hS hd hg
  have h1 : ∑ v ∈ S, cobs v ≤ ∑ v ∈ p.1, cobs v :=
    Finset.sum_le_sum_of_subset_of_nonneg hg.1 (fun v _ _ => hobs v)
  have h2 : ∑ v ∈ paBi G S, cint v ≤ ∑ v ∈ p.2, cint v :=
    Finset.sum_le_sum_of_subset_of_nonneg hY (fun v _ _ => hint v)
  unfold inputCost
  linarith

/-- **Combined lower bound**: `Σ_S cobs + Σ_{pa↔(S)} cint + Σ_{paOut \ pa↔(S)} min(cobs, cint)`. -/
theorem cost_lower_bound_combined (hS : G.IsSingleCComp S) {cobs cint : V → ℝ}
    (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v) {p : Finset V × Finset V}
    (hp : GoodDisj G S p) :
    ∑ v ∈ S, cobs v + ∑ v ∈ paBi G S, cint v +
        ∑ v ∈ paOut G S \ paBi G S, min (cobs v) (cint v) ≤ inputCost cobs cint p := by
  obtain ⟨hd, hg⟩ := hp
  have hBY := paBi_subset_Y hS hd hg
  set P := paOut G S \ paBi G S
  have hsplit := Finset.sum_filter_add_sum_filter_not P (· ∈ p.1) (fun v => min (cobs v) (cint v))
  have hPX : P.filter (· ∈ p.1) ⊆ p.1 := fun v hv => (Finset.mem_filter.mp hv).2
  have hPY : P.filter (· ∉ p.1) ⊆ p.2 := by
    intro v hv
    obtain ⟨hvP, hvX⟩ := Finset.mem_filter.mp hv
    exact (Finset.mem_union.mp (hg.2.1 (Finset.mem_sdiff.mp hvP).1)).resolve_left hvX
  have hdisjSP : Disjoint S (P.filter (· ∈ p.1)) :=
    (disjoint_paOut G S).mono_right ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hdisjBP : Disjoint (paBi G S) (P.filter (· ∉ p.1)) :=
    Finset.disjoint_left.mpr (fun v hvB hv =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 hvB)
  have h1 : ∑ v ∈ S, cobs v + ∑ v ∈ P.filter (· ∈ p.1), cobs v ≤ ∑ v ∈ p.1, cobs v := by
    rw [← Finset.sum_union hdisjSP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hg.1 hPX)
      (fun v _ _ => hobs v)
  have h2 : ∑ v ∈ paBi G S, cint v + ∑ v ∈ P.filter (· ∉ p.1), cint v ≤ ∑ v ∈ p.2, cint v := by
    rw [← Finset.sum_union hdisjBP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hBY hPY)
      (fun v _ _ => hint v)
  have h3 : ∑ v ∈ P.filter (· ∈ p.1), min (cobs v) (cint v) ≤ ∑ v ∈ P.filter (· ∈ p.1), cobs v :=
    Finset.sum_le_sum (fun v _ => min_le_left _ _)
  have h4 : ∑ v ∈ P.filter (· ∉ p.1), min (cobs v) (cint v) ≤ ∑ v ∈ P.filter (· ∉ p.1), cint v :=
    Finset.sum_le_sum (fun v _ => min_le_right _ _)
  unfold inputCost
  linarith

/-- If every outside parent of `S` is confounded with `S` (`pa↔(S) = paOut S`), the canonical input
is optimal for all nonnegative costs. -/
theorem canonical_optimal_of_paBi_eq (hS : G.IsSingleCComp S) {cobs cint : V → ℝ}
    (hobs : ∀ v, 0 ≤ cobs v) (hint : ∀ v, 0 ≤ cint v) (heq : paBi G S = paOut G S)
    {p : Finset V × Finset V} (hp : GoodDisj G S p) :
    inputCost cobs cint (S, paOut G S) ≤ inputCost cobs cint p := by
  have := cost_lower_bound_paBi hS hobs hint hp
  rw [heq] at this
  exact this

end PaBiBound

/-! ### 7. `decide`-checked optimizer runs (via the verified bridge `goodB_iff`) -/

section DecideExamples

open PGIDHorizon

/-- `goodB` agrees with the hand proofs: front-door graph, `S = {2}`. -/
theorem phase_goodB :
    goodB phaseGraph ({2} : Finset (Fin 3)) Finset.univ ∅ = true ∧
      goodB phaseGraph ({2} : Finset (Fin 3)) {1, 2} ∅ = false ∧
      goodB phaseGraph ({2} : Finset (Fin 3)) {2} {1} = true := by decide

/-- Front-door graph with free observation and unit intervention cost: optimum `0` (`P(V)`),
whereas the canonical input `P(2 | do(1))` costs `1`. -/
theorem phase_optCost_freeObs :
    optCost phaseGraph ({2} : Finset (Fin 3)) (fun _ => 0) (fun _ => 1) = (0 : ℕ) ∧
      inputCostN (fun _ => 0) (fun _ => 1)
        (({2} : Finset (Fin 3)), paOut phaseGraph ({2} : Finset (Fin 3))) = 1 := by decide

/-- Chain `0 → 1 → 2`, `S = {2}`, `cobs = 1`, `cint = 5`: the unique optimum is the observational
input `P(1, 2)` (marginalizing `0`), cost `2`; canonical cost `6`. -/
theorem chain3_optInputs :
    optCost chain3Graph ({2} : Finset (Fin 3)) (fun _ => 1) (fun _ => 5) = (2 : ℕ) ∧
      optInputs chain3Graph ({2} : Finset (Fin 3)) (fun _ => 1) (fun _ => 5) = {({1, 2}, ∅)} := by
  decide

/-- Theorem 1 + verified optimizer: on the chain the least cost of ANY identifying family of
disjoint inputs is `2`. -/
theorem chain3_family_minCost :
    IsLeast {r | ∃ 𝒟, Identifies chain3Graph ({2} : Finset (Fin 3)) 𝒟 ∧
      familyCostWith (fun p => (inputCostN (fun _ => 1) (fun _ => 5) p : ℝ)) 𝒟 = r} (2 : ℝ) := by
  obtain ⟨m, hm, h⟩ := optCost_family chain3_S (fun _ => 1) (fun _ => 5)
  rw [chain3_optInputs.1] at hm
  have hm' : m = 2 := by exact_mod_cast hm.symm
  subst hm'
  exact_mod_cast h

/-- Confounded-mediator chain `0 → 1 → 2 → 3`, `2 ↔ 3`, `S = {3}`: the confounded parent `2` must be
intervened on, so the optimum equals the canonical cost `1 + 5 = 6`. -/
theorem confMed_optCost :
    optCost confMedGraph ({3} : Finset (Fin 4)) (fun _ => 1) (fun _ => 5) = (6 : ℕ) := by
  set_option maxRecDepth 100000 in decide +kernel

/-- Front-door graph with an extra unconfounded root: `0 → 2`, `1 → 2`, `2 → 3`, `0 ↔ 3`. -/
def fd4Graph : SemiMarkovianGraph (Fin 4) Unit where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)))
  uChild₁ _ := 0
  uChild₂ _ := 3
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4, Relation.TransGen (fun x y : Fin 4 =>
        (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- **All three roles in one optimum.** On `fd4Graph` with `S = {3}`, `cobs = 1`, `cint = 4`, the
unique optimal input is `P(0, 2, 3)`: it observes the parent `2`, additionally observes the
non-parent `0` (front-door adjustment), and marginalizes the root `1`; cost `3` versus canonical
`P(3 | do(2))` cost `5`. -/
theorem fd4_optInputs :
    optInputs fd4Graph ({3} : Finset (Fin 4)) (fun _ => 1) (fun _ => 4) = {({0, 2, 3}, ∅)} ∧
      optCost fd4Graph ({3} : Finset (Fin 4)) (fun _ => 1) (fun _ => 4) = (3 : ℕ) ∧
      inputCostN (fun _ => 1) (fun _ => 4)
        (({3} : Finset (Fin 4)), paOut fd4Graph ({3} : Finset (Fin 4))) = 5 := by
  set_option maxRecDepth 100000 in decide +kernel

end DecideExamples

end MinCostInput
end Causality


