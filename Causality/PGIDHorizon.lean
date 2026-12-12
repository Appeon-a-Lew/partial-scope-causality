import Causality.PartialScopeCompleteness

/-!
# Computable Multi-Source Horizon `PGID` Algorithm & Soundness (Case 4)

This file implements the **computable partial-scope general identifiability test**
`PGID_Horizon : Bool` for unrestricted finite domains (Case 4), proves its full soundness
theorem `PGID_Horizon_sound`, proves that it strictly subsumes classical `GID`
(`PGID_Horizon_subsumes_GID`), and verifies executable examples via `decide`.

## Main Components
1. **Computable Latent-Projection Graph Primitives** (with exact equivalence bridges to
   `reachVia`, `latProjBi`, `latProjBlock` from `Causality.PartialScopeCompleteness`):
   - `reachViaSet` (`mem_reachViaSet_iff`)
   - `latProjDirB` (`latProjDirB_eq_true_iff`, `latProjDir_imp_transGen`)
   - `latProjBiB` (`latProjBiB_eq_true_iff`)
   - `latProjBlockB` (`latProjBlockB_eq`)
   - `latProjCCompOf`, `latProjCCompOfSet`, `latProjCComps`
   - `latProjAncIn`
2. **Latent-Projected Multi-Component Factorization & Tian Telescoping**:
   - `QXY_factorize_latProj_ccomps`: generalizes `QXY_factorize_latProj` from a 2-way split to
     the full partition into all latent-projected c-components `C ∈ latProjCComps G W H`.
   - `QXY_latProj_ccomp_eq_of_QXY_eq`: latent-projected Tian–Pearl telescoping using a
     restricted global topological order of `G`, proving that equality of `QXY H (V \ P)`
     implies equality of `QXY C (V \ latProjBlock G W C)` for every `C ∈ latProjCComps G W H`.
   - `LatProj_ID_Factor` & `LatProj_ID_Factor_sound`: single-input recursive latent-projected
     `ID` alternating ancestral reduction and latent-projected c-component splitting.
3. **Computable Multi-Source Horizon Test**:
   - `PGID_Horizon` & `PGID_Horizon_sound`:
     `Disjoint X Y → PGID_Horizon G 𝒟 X Y = true → PGIdentifiable G 𝒟 X Y`.
   - `PGID_Horizon_subsumes_GID`: for ancestral inputs, `GID` implies `PGID_Horizon`.
4. **Executable Verified Examples** (all evaluated by `decide` + `PGID_Horizon_sound`):
   - `chain3_single_nonancestral_horizon_verified`: `chain3Graph`, `{({1, 2}, ∅)}`, `({2}, {0, 1})`
   - `chain3_multi_source_horizon_verified`: `chain3Graph`, `{({1}, ∅), ({2}, {1})}`, `({2}, ∅)`
   - `confMed_horizon_verified`: 4-node confounded-mediator chain `0 → 1 → 2 → 3, 2 ↔ 3`,
     `{({0, 1}, ∅), ({1, 3}, ∅)}`, `({3}, {0})` (skipping confounded mediator `2` via `H = {1, 3}`)
   - `phase_horizon_false_verified`: `phaseGraph`, `phaseInputs`, `({2}, {0, 1})` evaluates to `false`.
-/

open scoped BigOperators

namespace Causality
namespace PGIDHorizon

open GeneralizedQ PartialScope

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 0. Generic Fixed-Point Stabilization & Ancestral Helpers -/

private lemma iterate_stabilizes {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → Finset α)
    (h_inc : ∀ A, A ⊆ f A)
    (_h_mono : ∀ ⦃A B⦄, A ⊆ B → f A ⊆ f B)
    (A₀ : Finset α) :
    f (f^[Fintype.card α] A₀) = f^[Fintype.card α] A₀ := by
  suffices h : ∃ k ≤ Fintype.card α, f (f^[k] A₀) = f^[k] A₀ by
    rcases h with ⟨k, hk, hfix⟩
    have hiter : ∀ m, f^[k + m] A₀ = f^[k] A₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
    have hcard : Fintype.card α = k + (Fintype.card α - k) := (Nat.add_sub_cancel' hk).symm
    rw [hcard, hiter, hfix]
  by_contra hno
  push Not at hno
  have hstrict : ∀ k ≤ Fintype.card α, (f^[k] A₀).card < (f^[k + 1] A₀).card := by
    intro k hk
    have hsub : f^[k] A₀ ⊆ f^[k + 1] A₀ := by
      rw [Function.iterate_succ_apply']
      exact h_inc _
    have hne : f^[k] A₀ ≠ f^[k + 1] A₀ := by
      rw [Function.iterate_succ_apply']
      exact (hno k hk).symm
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hgrow : ∀ k ≤ Fintype.card α + 1, k ≤ (f^[k] A₀).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k ≤ Fintype.card α := Nat.le_of_succ_le_succ hk
      have h1 := ih (Nat.le_succ_of_le hk')
      have h2 := hstrict k hk'
      omega
  have hge : Fintype.card α + 1 ≤ (f^[Fintype.card α + 1] A₀).card :=
    hgrow (Fintype.card α + 1) le_rfl
  have hle : (f^[Fintype.card α + 1] A₀).card ≤ Fintype.card α := Finset.card_le_univ _
  omega

/-- Taking ancestors of `X` inside `G[ancIn S X]` returns `ancIn S X` unchanged. -/
lemma ancIn_ancIn (G : SemiMarkovianGraph V U) (S X : Finset V) :
    G.ancIn (G.ancIn S X) X = G.ancIn S X := by
  apply Finset.Subset.antisymm (G.ancIn_subset _ _)
  intro x hx
  rcases G.mem_ancIn_iff.mp hx with ⟨y, hy, _, hpath⟩
  have hlift : ∀ a, Relation.ReflTransGen (G.dirIn S) a y →
      a ∈ G.ancIn S X ∧ Relation.ReflTransGen (G.dirIn (G.ancIn S X)) a y := by
    intro a hp
    refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
    · exact ⟨G.inter_subset_ancIn S X hy, Relation.ReflTransGen.refl⟩
    · intro p q hpq _ ih
      have hp_anc : p ∈ G.ancIn S X := G.ancIn_closed hpq.1 ih.1 hpq.2.2
      exact ⟨hp_anc, Relation.ReflTransGen.head ⟨hp_anc, ih.1, hpq.2.2⟩ ih.2⟩
  rcases hlift x hpath with ⟨hx_anc, hpath'⟩
  have hy_inter : y ∈ X ∩ G.ancIn S X :=
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, G.inter_subset_ancIn S X hy⟩
  exact G.mem_ancIn_iff.mpr ⟨y, hy_inter, hx_anc, hpath'⟩

/-- `QXY X Y` depends on `Y` only through the ancestral set `D = Anc_{G[V \ Y]}(X)`:
    `QXY X Y = QXY X (V \ D)`. -/
lemma QXY_eq_QXY_sdiff_anc {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {X Y : Finset V} (hXY : Disjoint X Y) (obs : ObsAssign Dom) :
    M.QXY X Y obs = M.QXY X (Finset.univ \ G.ancIn (Finset.univ \ Y) X) obs := by
  set D := G.ancIn (Finset.univ \ Y) X
  have hXD : X ⊆ D := G.subset_ancIn (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩)
  have hX_compl : Disjoint X (Finset.univ \ D) :=
    Finset.disjoint_right.mpr (fun v hv hvX => (Finset.mem_sdiff.mp hv).2 (hXD hvX))
  rw [M.QXY_eq_sumOver_anc hXY obs, M.QXY_eq_sumOver_anc hX_compl obs]
  have hdd : Finset.univ \ (Finset.univ \ D) = D := by ext v; simp
  rw [hdd, ancIn_ancIn]

/-- Marginalizing `QXY A (V \ P)` down to any subset `A' ⊆ A` yields `QXY A' (V \ G.ancIn P A')`. -/
lemma QXY_subset_sdiff_anc {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {A P A' : Finset V}
    (hAP : A ⊆ P) (hA'A : A' ⊆ A) (obs : ObsAssign Dom) :
    M.QXY A' (Finset.univ \ G.ancIn P A') obs =
      CausalModel.sumOver (A \ A') (M.QXY A (Finset.univ \ P)) obs := by
  have hA_disj : Disjoint A (Finset.univ \ P) :=
    Finset.disjoint_right.mpr (fun v hv hvA => (Finset.mem_sdiff.mp hv).2 (hAP hvA))
  have hA'_disj : Disjoint A' (Finset.univ \ P) := Disjoint.mono_left hA'A hA_disj
  have hmarg := QXY_marginal M (Z := A \ A') Finset.sdiff_subset hA_disj obs
  rw [Finset.sdiff_sdiff_eq_self hA'A] at hmarg
  rw [hmarg, QXY_eq_QXY_sdiff_anc M hA'_disj obs]
  have hpp : Finset.univ \ (Finset.univ \ P) = P := by ext v; simp
  rw [hpp]

/-! ### 1. Computable Latent-Projection Graph Primitives & Bridge Lemmas -/

/-- One forward step along `p → q` with `p ∈ W`. -/
def reachViaStep (G : SemiMarkovianGraph V U) (W A : Finset V) : Finset V :=
  A ∪ Finset.univ.filter (fun q => ∃ p ∈ A, p ∈ W ∧ G.dir p q)

/-- Computable set of all vertices reachable from `a` via directed paths whose non-final vertices
    all lie in `W`. -/
def reachViaSet (G : SemiMarkovianGraph V U) (W : Finset V) (a : V) : Finset V :=
  (reachViaStep G W)^[Fintype.card V] {a}

lemma subset_reachViaStep (G : SemiMarkovianGraph V U) (W A : Finset V) :
    A ⊆ reachViaStep G W A :=
  Finset.subset_union_left

lemma reachViaStep_mono (G : SemiMarkovianGraph V U) (W : Finset V) {A B : Finset V} (h : A ⊆ B) :
    reachViaStep G W A ⊆ reachViaStep G W B := by
  intro q hq
  simp only [reachViaStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  rcases hq with hq | ⟨p, hp, hpW, hpq⟩
  · exact Or.inl (h hq)
  · exact Or.inr ⟨p, h hp, hpW, hpq⟩

lemma reachViaStep_reachViaSet (G : SemiMarkovianGraph V U) (W : Finset V) (a : V) :
    reachViaStep G W (reachViaSet G W a) = reachViaSet G W a :=
  iterate_stabilizes (reachViaStep G W) (subset_reachViaStep G W)
    (fun _ _ h => reachViaStep_mono G W h) {a}

lemma self_mem_reachViaSet (G : SemiMarkovianGraph V U) (W : Finset V) (a : V) :
    a ∈ reachViaSet G W a := by
  unfold reachViaSet
  have h0 : a ∈ ({a} : Finset V) := Finset.mem_singleton_self a
  generalize Fintype.card V = n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact subset_reachViaStep G W _ ih

/-- Exact equivalence between computable `reachViaSet` and relational `reachVia`. -/
lemma mem_reachViaSet_iff (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) :
    b ∈ reachViaSet G W a ↔ reachVia G W a b := by
  constructor
  · intro hb
    unfold reachViaSet at hb
    generalize Fintype.card V = n at hb
    induction n generalizing b with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hb
      subst hb
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hb
      simp only [reachViaStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with hb | ⟨p, hp, hpW, hpb⟩
      · exact ih b hb
      · exact Relation.ReflTransGen.tail (ih p hp) ⟨hpW, hpb⟩
  · intro hpath
    induction hpath with
    | refl => exact self_mem_reachViaSet G W a
    | @tail p q _ hpq ih =>
      rw [← reachViaStep_reachViaSet G W a]
      simp only [reachViaStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨p, ih, hpq.1, hpq.2⟩

lemma reachVia_mono (G : SemiMarkovianGraph V U) {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {a b : V}
    (h : reachVia G W₁ a b) : reachVia G W₂ a b :=
  Relation.ReflTransGen.mono (fun _ _ hpq => ⟨hW hpq.1, hpq.2⟩) a b h

lemma reachVia_empty_iff (G : SemiMarkovianGraph V U) (a b : V) :
    reachVia G ∅ a b ↔ a = b := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨_, ⟨hmem, _⟩, _⟩
    · rfl
    · simp at hmem
  · rintro rfl; exact Relation.ReflTransGen.refl

/-- Latent-projected directed edge `a → b` when marginalizing `W`: `a ≠ b` and `a → c →* b`
    through `W`. -/
def latProjDir (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ c : V, G.dir a c ∧ reachVia G W c b

/-- Computable `Bool` test for latent-projected directed edges `latProjDir G W a b`. -/
def latProjDirB (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) : Bool :=
  decide (a ≠ b ∧ ∃ c : V, G.dir a c ∧ b ∈ reachViaSet G W c)

lemma latProjDirB_eq_true_iff (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) :
    latProjDirB G W a b = true ↔ latProjDir G W a b := by
  simp only [latProjDirB, latProjDir, decide_eq_true_eq, mem_reachViaSet_iff]

/-- Every latent-projected directed edge is a nonempty directed path in the underlying DAG `G`. -/
lemma latProjDir_imp_transGen (G : SemiMarkovianGraph V U) {W : Finset V} {a b : V}
    (h : latProjDir G W a b) : Relation.TransGen G.dir a b := by
  rcases h with ⟨_, c, hac, hcb⟩
  have hstep : ∀ y, reachVia G W c y → Relation.TransGen G.dir a y := by
    intro y hy
    induction hy with
    | refl => exact Relation.TransGen.single hac
    | @tail p q _ hpq ih => exact Relation.TransGen.tail ih hpq.2
  exact hstep b hcb

/-- Computable `Bool` test for latent-projected bidirected adjacency `latProjBi G W a b`. -/
def latProjBiB (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) : Bool :=
  decide (a ≠ b ∧
    ((∃ w ∈ W, a ∈ reachViaSet G W w ∧ b ∈ reachViaSet G W w) ∨
     (∃ u : U,
       (a ∈ reachViaSet G W (G.uChild₁ u) ∧ b ∈ reachViaSet G W (G.uChild₂ u)) ∨
       (a ∈ reachViaSet G W (G.uChild₂ u) ∧ b ∈ reachViaSet G W (G.uChild₁ u)))))

lemma latProjBiB_eq_true_iff (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) :
    latProjBiB G W a b = true ↔ latProjBi G W a b := by
  simp only [latProjBiB, latProjBi, decide_eq_true_eq, mem_reachViaSet_iff]

lemma latProjBi_mono (G : SemiMarkovianGraph V U) {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {a b : V}
    (h : latProjBi G W₁ a b) : latProjBi G W₂ a b := by
  rcases h with ⟨hne, ⟨w, hw, hwa, hwb⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · exact ⟨hne, Or.inl ⟨w, hW hw, reachVia_mono G hW hwa, reachVia_mono G hW hwb⟩⟩
  · exact ⟨hne, Or.inr ⟨u, Or.inl ⟨reachVia_mono G hW h1, reachVia_mono G hW h2⟩⟩⟩
  · exact ⟨hne, Or.inr ⟨u, Or.inr ⟨reachVia_mono G hW h1, reachVia_mono G hW h2⟩⟩⟩

/-- Computable latent-projection block `C ∪ {w ∈ W | ∃ c ∈ C, c ∈ reachViaSet G W w}`. -/
def latProjBlockB (G : SemiMarkovianGraph V U) (W C : Finset V) : Finset V :=
  C ∪ W.filter (fun w => ∃ c ∈ C, c ∈ reachViaSet G W w)

lemma latProjBlockB_eq (G : SemiMarkovianGraph V U) (W C : Finset V) :
    latProjBlockB G W C = latProjBlock G W C := by
  classical
  ext v
  simp only [latProjBlockB, latProjBlock, Finset.mem_union, Finset.mem_filter, mem_reachViaSet_iff]

lemma subset_latProjBlock (G : SemiMarkovianGraph V U) (W C : Finset V) :
    C ⊆ latProjBlock G W C := by
  classical
  unfold latProjBlock
  exact Finset.subset_union_left

lemma latProjBlock_empty (G : SemiMarkovianGraph V U) (W : Finset V) :
    latProjBlock G W ∅ = ∅ := by
  classical
  ext v; simp [latProjBlock]

lemma latProjBlock_union (G : SemiMarkovianGraph V U) (W C₁ C₂ : Finset V) :
    latProjBlock G W (C₁ ∪ C₂) = latProjBlock G W C₁ ∪ latProjBlock G W C₂ := by
  classical
  ext v
  simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ((h1 | h2) | ⟨hvW, c, hc1 | hc2, hvc⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (Or.inr ⟨hvW, c, hc1, hvc⟩)
    · exact Or.inr (Or.inr ⟨hvW, c, hc2, hvc⟩)
  · rintro ((h1 | ⟨hvW, c, hc1, hvc⟩) | (h2 | ⟨hvW, c, hc2, hvc⟩))
    · exact Or.inl (Or.inl h1)
    · exact Or.inr ⟨hvW, c, Or.inl hc1, hvc⟩
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨hvW, c, Or.inr hc2, hvc⟩

lemma latProjBlock_empty_W (G : SemiMarkovianGraph V U) (C : Finset V) :
    latProjBlock G ∅ C = C := by
  classical
  ext v; simp [latProjBlock]

lemma latProjBlock_mono_right (G : SemiMarkovianGraph V U) (W : Finset V) {C₁ C₂ : Finset V}
    (h : C₁ ⊆ C₂) : latProjBlock G W C₁ ⊆ latProjBlock G W C₂ := by
  classical
  intro v hv
  simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv ⊢
  rcases hv with hv | ⟨hvW, c, hc, hvc⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨hvW, c, h hc, hvc⟩

/-- Every vertex of `latProjBlock G W C` is an ancestor of `C` inside `G[latProjBlock G W C]`. -/
lemma ancIn_latProjBlock_eq_self (G : SemiMarkovianGraph V U) (W C : Finset V) :
    G.ancIn (latProjBlock G W C) C = latProjBlock G W C := by
  classical
  apply Finset.Subset.antisymm (G.ancIn_subset _ _)
  intro v hv
  simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
  rcases hv with hvC | ⟨hvW, c, hcC, hvc⟩
  · exact G.subset_ancIn (subset_latProjBlock G W C) hvC
  · have hstep : ∀ a, reachVia G W a c → a ∈ W → a ∈ G.ancIn (latProjBlock G W C) C := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp
        (fun _ => G.subset_ancIn (subset_latProjBlock G W C) hcC) ?_
      intro p q hpq hqc ih hpW
      have hp_blk : p ∈ latProjBlock G W C := by
        simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hpW, c, hcC, Relation.ReflTransGen.head hpq hqc⟩
      have hq_anc : q ∈ G.ancIn (latProjBlock G W C) C := by
        rcases Relation.ReflTransGen.cases_head hqc with rfl | ⟨r, hqr, _⟩
        · exact G.subset_ancIn (subset_latProjBlock G W C) hcC
        · exact ih hqr.1
      exact G.ancIn_closed hp_blk hq_anc hpq.2
    exact hstep v hvc hvW

/-- If `W' ⊆ W` contains all vertices of `W` that reach `C` through `W`, then
    `latProjBlock G W' C = latProjBlock G W C`. -/
lemma latProjBlock_eq_of_subset (G : SemiMarkovianGraph V U) {W' W C : Finset V}
    (hsub : W' ⊆ W)
    (hcov : ∀ w ∈ W, (∃ c ∈ C, reachVia G W w c) → w ∈ W') :
    latProjBlock G W' C = latProjBlock G W C := by
  classical
  ext v
  simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hvC | ⟨hvW', c, hcC, hvc⟩)
    · exact Or.inl hvC
    · exact Or.inr ⟨hsub hvW', c, hcC, reachVia_mono G hsub hvc⟩
  · rintro (hvC | ⟨hvW, c, hcC, hvc⟩)
    · exact Or.inl hvC
    · have hlift : ∀ a, reachVia G W a c → reachVia G W' a c := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
        intro p q hpq hqc ih
        have hpW' : p ∈ W' := hcov p hpq.1 ⟨c, hcC, Relation.ReflTransGen.head hpq hqc⟩
        exact Relation.ReflTransGen.head ⟨hpW', hpq.2⟩ ih
      exact Or.inr ⟨hcov v hvW ⟨c, hcC, hvc⟩, c, hcC, hlift v hvc⟩

/-- If `C₁, C₂` are disjoint, disjoint from `W`, and have no `latProjBi G W` edge between them,
    then their latent-projection blocks are disjoint. -/
lemma latProjBlock_disjoint (G : SemiMarkovianGraph V U) {W C₁ C₂ : Finset V}
    (hC_disj : Disjoint C₁ C₂)
    (hC1W : Disjoint C₁ W) (hC2W : Disjoint C₂ W)
    (hno : ∀ a ∈ C₁, ∀ b ∈ C₂, ¬ latProjBi G W a b) :
    Disjoint (latProjBlock G W C₁) (latProjBlock G W C₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv1 hv2
  rcases hv1 with hv1 | ⟨hvW, c₁, hc₁, hvc₁⟩
  · rcases hv2 with hv2 | ⟨hvW, _⟩
    · exact Finset.disjoint_left.mp hC_disj hv1 hv2
    · exact Finset.disjoint_left.mp hC1W hv1 hvW
  · rcases hv2 with hv2 | ⟨_, c₂, hc₂, hvc₂⟩
    · exact Finset.disjoint_left.mp hC2W hv2 hvW
    · have hne : c₁ ≠ c₂ := fun h => Finset.disjoint_left.mp hC_disj hc₁ (h ▸ hc₂)
      exact hno c₁ hc₁ c₂ hc₂ ⟨hne, Or.inl ⟨v, hvW, hvc₁, hvc₂⟩⟩

/-- For `H ⊆ P`, `D = G.ancIn P H`, `W = D \ H`, the latent-projection block of all of `H` is `D`. -/
lemma latProjBlock_eq_ancIn (G : SemiMarkovianGraph V U) {P H : Finset V} (hHP : H ⊆ P) :
    latProjBlock G (G.ancIn P H \ H) H = G.ancIn P H := by
  classical
  set D := G.ancIn P H
  set W := D \ H
  have hHD : H ⊆ D := G.subset_ancIn hHP
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvH | ⟨hvW, _⟩
    · exact hHD hvH
    · exact (Finset.mem_sdiff.mp hvW).1
  · intro v hvD
    simp only [latProjBlock, Finset.mem_union, Finset.mem_filter]
    by_cases hvH : v ∈ H
    · exact Or.inl hvH
    · right
      have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨hvD, hvH⟩
      rcases G.mem_ancIn_iff.mp hvD with ⟨h_end, hh_end, _, hpath⟩
      have hfirst : ∀ a, Relation.ReflTransGen (G.dirIn P) a h_end →
          a ∈ D → ∃ h' ∈ H, reachVia G W a h' := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp
          (fun _ => ⟨h_end, (Finset.mem_inter.mp hh_end).1, Relation.ReflTransGen.refl⟩) ?_
        intro p q hpq hqb ih hpD
        by_cases hpH : p ∈ H
        · exact ⟨p, hpH, Relation.ReflTransGen.refl⟩
        · have hqD : q ∈ D := G.mem_ancIn_iff.mpr ⟨h_end, hh_end, hpq.2.1, hqb⟩
          rcases ih hqD with ⟨h', hh'H, hqh'⟩
          exact ⟨h', hh'H, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpD, hpH⟩, hpq.2.2⟩ hqh'⟩
      exact ⟨hvW, hfirst v hpath hvD⟩

/-! ### 1b. Computable Latent-Projected C-Components & Ancestors -/

/-- Latent-projected bidirected adjacency restricted to `H`. -/
def latProjBiIn (G : SemiMarkovianGraph V U) (W H : Finset V) (x y : V) : Prop :=
  x ∈ H ∧ y ∈ H ∧ latProjBi G W x y

lemma latProjBiIn_symm (G : SemiMarkovianGraph V U) {W H : Finset V} {x y : V}
    (h : latProjBiIn G W H x y) : latProjBiIn G W H y x :=
  ⟨h.2.1, h.1, latProjBi_symm G h.2.2⟩

lemma latProjBiIn_reflTransGen_symm (G : SemiMarkovianGraph V U) {W H : Finset V} {x y : V}
    (h : Relation.ReflTransGen (latProjBiIn G W H) x y) :
    Relation.ReflTransGen (latProjBiIn G W H) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (latProjBiIn_symm G hbc) ih

/-- One step along latent-projected bidirected edges inside `H`. -/
def latProjCCompStep (G : SemiMarkovianGraph V U) (W H A : Finset V) : Finset V :=
  A ∪ H.filter (fun y => ∃ a ∈ A, latProjBiB G W a y = true)

/-- Computable latent-projected c-component of `v` in `H` under `latProjBiB G W`. -/
def latProjCCompOf (G : SemiMarkovianGraph V U) (W H : Finset V) (v : V) : Finset V :=
  (latProjCCompStep G W H)^[Fintype.card V] (if v ∈ H then {v} else ∅)

/-- Computable union of latent-projected c-components of `H` intersecting `C`. -/
def latProjCCompOfSet (G : SemiMarkovianGraph V U) (W H C : Finset V) : Finset V :=
  (latProjCCompStep G W H)^[Fintype.card V] (C ∩ H)

/-- Computable set of all latent-projected c-components of `H` under `latProjBiB G W`. -/
def latProjCComps (G : SemiMarkovianGraph V U) (W H : Finset V) : Finset (Finset V) :=
  H.image (latProjCCompOf G W H)

lemma subset_latProjCCompStep (G : SemiMarkovianGraph V U) (W H A : Finset V) :
    A ⊆ latProjCCompStep G W H A :=
  Finset.subset_union_left

lemma latProjCCompStep_subset (G : SemiMarkovianGraph V U) (W H A : Finset V) (hA : A ⊆ H) :
    latProjCCompStep G W H A ⊆ H := by
  intro x hx
  simp only [latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hx
  rcases hx with hx | ⟨hx, _⟩
  · exact hA hx
  · exact hx

lemma latProjCCompStep_mono (G : SemiMarkovianGraph V U) (W H : Finset V) {A B : Finset V}
    (h : A ⊆ B) : latProjCCompStep G W H A ⊆ latProjCCompStep G W H B := by
  intro x hx
  simp only [latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hx ⊢
  rcases hx with hx | ⟨hxH, a, ha, hab⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨hxH, a, h ha, hab⟩

lemma latProjCCompStep_ccompOf (G : SemiMarkovianGraph V U) (W H : Finset V) (v : V) :
    latProjCCompStep G W H (latProjCCompOf G W H v) = latProjCCompOf G W H v :=
  iterate_stabilizes (latProjCCompStep G W H) (subset_latProjCCompStep G W H)
    (fun _ _ h => latProjCCompStep_mono G W H h) _

lemma latProjCCompStep_ccompOfSet (G : SemiMarkovianGraph V U) (W H C : Finset V) :
    latProjCCompStep G W H (latProjCCompOfSet G W H C) = latProjCCompOfSet G W H C :=
  iterate_stabilizes (latProjCCompStep G W H) (subset_latProjCCompStep G W H)
    (fun _ _ h => latProjCCompStep_mono G W H h) _

lemma latProjCCompOf_subset (G : SemiMarkovianGraph V U) (W H : Finset V) (v : V) :
    latProjCCompOf G W H v ⊆ H := by
  unfold latProjCCompOf
  have h0 : (if v ∈ H then ({v} : Finset V) else ∅) ⊆ H := by
    split_ifs with hv
    · exact Finset.singleton_subset_iff.mpr hv
    · exact Finset.empty_subset _
  generalize Fintype.card V = n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact latProjCCompStep_subset G W H _ ih

lemma latProjCCompOfSet_subset (G : SemiMarkovianGraph V U) (W H C : Finset V) :
    latProjCCompOfSet G W H C ⊆ H := by
  unfold latProjCCompOfSet
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.inter_subset_right
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact latProjCCompStep_subset G W H _ ih

lemma mem_latProjCCompOf_self (G : SemiMarkovianGraph V U) {W H : Finset V} {v : V} (hv : v ∈ H) :
    v ∈ latProjCCompOf G W H v := by
  unfold latProjCCompOf
  have h0 : v ∈ (if v ∈ H then ({v} : Finset V) else ∅) := by simp [hv]
  generalize Fintype.card V = n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact subset_latProjCCompStep G W H _ ih

lemma inter_subset_latProjCCompOfSet (G : SemiMarkovianGraph V U) (W H C : Finset V) :
    C ∩ H ⊆ latProjCCompOfSet G W H C := by
  unfold latProjCCompOfSet
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (subset_latProjCCompStep G W H _)

lemma subset_latProjCCompOfSet (G : SemiMarkovianGraph V U) {W H C : Finset V} (hCH : C ⊆ H) :
    C ⊆ latProjCCompOfSet G W H C :=
  calc C = C ∩ H := (Finset.inter_eq_left.mpr hCH).symm
    _ ⊆ latProjCCompOfSet G W H C := inter_subset_latProjCCompOfSet G W H C

lemma mem_latProjCCompOf_iff (G : SemiMarkovianGraph V U) {W H : Finset V} {x y : V} :
    y ∈ latProjCCompOf G W H x ↔ x ∈ H ∧ Relation.ReflTransGen (latProjBiIn G W H) x y := by
  constructor
  · intro hy
    unfold latProjCCompOf at hy
    generalize Fintype.card V = n at hy
    induction n generalizing y with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hy
      split_ifs at hy with hx
      · rw [Finset.mem_singleton] at hy; subst hy
        exact ⟨hx, Relation.ReflTransGen.refl⟩
      · simp at hy
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hy
      simp only [latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hy | ⟨hyH, a, ha, hay⟩
      · exact ih hy
      · rcases ih ha with ⟨hxH, hxa⟩
        have haH : a ∈ H := by
          cases hxa with
          | refl => exact hxH
          | tail _ hlast => exact hlast.2.1
        exact ⟨hxH, Relation.ReflTransGen.tail hxa
          ⟨haH, hyH, (latProjBiB_eq_true_iff G W a y).mp hay⟩⟩
  · rintro ⟨hx, hpath⟩
    induction hpath with
    | refl => exact mem_latProjCCompOf_self G hx
    | @tail b c _ hbc ih =>
      rw [← latProjCCompStep_ccompOf G W H x]
      simp only [latProjCCompStep, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hbc.2.1, b, ih, (latProjBiB_eq_true_iff G W b c).mpr hbc.2.2⟩

lemma mem_latProjCCompOfSet_iff (G : SemiMarkovianGraph V U) {W H C : Finset V} {y : V} :
    y ∈ latProjCCompOfSet G W H C ↔
      ∃ x ∈ C ∩ H, Relation.ReflTransGen (latProjBiIn G W H) x y := by
  constructor
  · intro hy
    unfold latProjCCompOfSet at hy
    generalize Fintype.card V = n at hy
    induction n generalizing y with
    | zero => exact ⟨y, hy, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hy
      simp only [latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hy | ⟨hyH, a, ha, hay⟩
      · exact ih hy
      · rcases ih ha with ⟨x, hx, hxa⟩
        have haH : a ∈ H := by
          cases hxa with
          | refl => exact (Finset.mem_inter.mp hx).2
          | tail _ hlast => exact hlast.2.1
        exact ⟨x, hx, Relation.ReflTransGen.tail hxa
          ⟨haH, hyH, (latProjBiB_eq_true_iff G W a y).mp hay⟩⟩
  · rintro ⟨x, hx, hpath⟩
    induction hpath with
    | refl => exact inter_subset_latProjCCompOfSet G W H C hx
    | @tail b c _ hbc ih =>
      rw [← latProjCCompStep_ccompOfSet G W H C]
      simp only [latProjCCompStep, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hbc.2.1, b, ih, (latProjBiB_eq_true_iff G W b c).mpr hbc.2.2⟩

lemma latProjCCompOf_eq_of_mem (G : SemiMarkovianGraph V U) {W H : Finset V} {x y : V}
    (hy : y ∈ latProjCCompOf G W H x) :
    latProjCCompOf G W H y = latProjCCompOf G W H x := by
  rcases (mem_latProjCCompOf_iff G).mp hy with ⟨hxH, hxy⟩
  have hyH : y ∈ H := latProjCCompOf_subset G W H x hy
  ext z
  rw [mem_latProjCCompOf_iff, mem_latProjCCompOf_iff]
  constructor
  · rintro ⟨_, hyz⟩; exact ⟨hxH, hxy.trans hyz⟩
  · rintro ⟨_, hxz⟩; exact ⟨hyH, (latProjBiIn_reflTransGen_symm G hxy).trans hxz⟩

lemma latProjCCompOf_disjoint_or_eq (G : SemiMarkovianGraph V U) (W H : Finset V) (x y : V) :
    latProjCCompOf G W H x = latProjCCompOf G W H y ∨
    Disjoint (latProjCCompOf G W H x) (latProjCCompOf G W H y) := by
  by_cases h : ∃ z, z ∈ latProjCCompOf G W H x ∧ z ∈ latProjCCompOf G W H y
  · rcases h with ⟨z, hzx, hzy⟩
    left
    rw [← latProjCCompOf_eq_of_mem G hzx, latProjCCompOf_eq_of_mem G hzy]
  · right
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact h ⟨z, hzx, hzy⟩

lemma latProjCComps_subset (G : SemiMarkovianGraph V U) {W H C : Finset V}
    (hC : C ∈ latProjCComps G W H) : C ⊆ H := by
  simp only [latProjCComps, Finset.mem_image] at hC
  rcases hC with ⟨x, _, rfl⟩
  exact latProjCCompOf_subset G W H x

lemma latProjCComps_biUnion (G : SemiMarkovianGraph V U) (W H : Finset V) :
    (latProjCComps G W H).biUnion id = H := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, latProjCComps, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨y, _, rfl⟩, hxC⟩
    exact latProjCCompOf_subset G W H y hxC
  · intro hx
    exact ⟨latProjCCompOf G W H x, ⟨x, hx, rfl⟩, mem_latProjCCompOf_self G hx⟩

lemma latProjCComps_pairwiseDisjoint (G : SemiMarkovianGraph V U) (W H : Finset V) :
    (latProjCComps G W H : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [Finset.mem_coe, latProjCComps, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨x₁, _, rfl⟩
  rcases hC₂ with ⟨x₂, _, rfl⟩
  rcases latProjCCompOf_disjoint_or_eq G W H x₁ x₂ with heq | hdisj
  · exact absurd heq hne
  · exact hdisj

lemma latProjCComps_no_cross (G : SemiMarkovianGraph V U) {W H C : Finset V}
    (hC : C ∈ latProjCComps G W H) {a b : V} (ha : a ∈ C) (hb : b ∈ H \ C) :
    ¬ latProjBi G W a b := by
  intro hbi
  simp only [latProjCComps, Finset.mem_image] at hC
  rcases hC with ⟨x, _, rfl⟩
  have hbH : b ∈ H := (Finset.mem_sdiff.mp hb).1
  have hbC : b ∉ latProjCCompOf G W H x := (Finset.mem_sdiff.mp hb).2
  have haH : a ∈ H := latProjCCompOf_subset G W H x ha
  rcases (mem_latProjCCompOf_iff G).mp ha with ⟨hxH, hxa⟩
  exact hbC ((mem_latProjCCompOf_iff G).mpr
    ⟨hxH, Relation.ReflTransGen.tail hxa ⟨haH, hbH, hbi⟩⟩)

/-- `latProjCCompOfSet G W H C` is an exact union of c-components in `latProjCComps G W H`. -/
lemma latProjCCompOfSet_eq_biUnion (G : SemiMarkovianGraph V U) (W H C : Finset V) :
    latProjCCompOfSet G W H C =
      ((latProjCComps G W H).filter (fun comp => comp ⊆ latProjCCompOfSet G W H C)).biUnion id := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · intro hy
    have hyH : y ∈ H := latProjCCompOfSet_subset G W H C hy
    refine ⟨latProjCCompOf G W H y, ⟨Finset.mem_image.mpr ⟨y, hyH, rfl⟩, ?_⟩,
      mem_latProjCCompOf_self G hyH⟩
    intro z hz
    rcases (mem_latProjCCompOfSet_iff G).mp hy with ⟨x, hx, hxy⟩
    rcases (mem_latProjCCompOf_iff G).mp hz with ⟨_, hyz⟩
    exact (mem_latProjCCompOfSet_iff G).mpr ⟨x, hx, hxy.trans hyz⟩
  · rintro ⟨comp, ⟨_, hsub⟩, hy⟩
    exact hsub hy

/-- One backward step along latent-projected directed edges inside `H`. -/
def latProjAncStep (G : SemiMarkovianGraph V U) (W H A : Finset V) : Finset V :=
  A ∪ H.filter (fun x => ∃ y ∈ A, latProjDirB G W x y = true)

/-- Computable ancestors of `S ∩ H` inside `H` under `latProjDirB G W`. -/
def latProjAncIn (G : SemiMarkovianGraph V U) (W H S : Finset V) : Finset V :=
  (latProjAncStep G W H)^[Fintype.card V] (S ∩ H)

lemma subset_latProjAncStep (G : SemiMarkovianGraph V U) (W H A : Finset V) :
    A ⊆ latProjAncStep G W H A :=
  Finset.subset_union_left

lemma latProjAncStep_subset (G : SemiMarkovianGraph V U) (W H A : Finset V) (hA : A ⊆ H) :
    latProjAncStep G W H A ⊆ H := by
  intro x hx
  simp only [latProjAncStep, Finset.mem_union, Finset.mem_filter] at hx
  rcases hx with hx | ⟨hx, _⟩
  · exact hA hx
  · exact hx

lemma latProjAncIn_subset (G : SemiMarkovianGraph V U) (W H S : Finset V) :
    latProjAncIn G W H S ⊆ H := by
  unfold latProjAncIn
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.inter_subset_right
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact latProjAncStep_subset G W H _ ih

lemma inter_subset_latProjAncIn (G : SemiMarkovianGraph V U) (W H S : Finset V) :
    S ∩ H ⊆ latProjAncIn G W H S := by
  unfold latProjAncIn
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (subset_latProjAncStep G W H _)

lemma subset_latProjAncIn (G : SemiMarkovianGraph V U) {W H S : Finset V} (hSH : S ⊆ H) :
    S ⊆ latProjAncIn G W H S :=
  calc S = S ∩ H := (Finset.inter_eq_left.mpr hSH).symm
    _ ⊆ latProjAncIn G W H S := inter_subset_latProjAncIn G W H S

/-! ### 2. Multi-Component Latent-Projected Factorization & Tian Telescoping -/

/-- General subset factorization over any subfamily `ℱ ⊆ latProjCComps G W H`:
    `QXY (ℱ.biUnion id) (V \ latProjBlock G W (ℱ.biUnion id))` equals the product of
    `QXY C (V \ latProjBlock G W C)` over `C ∈ ℱ`. -/
lemma QXY_factorize_latProj_subfamily {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {H W : Finset V} (hHW : Disjoint H W)
    {ℱ : Finset (Finset V)} (hℱ : ℱ ⊆ latProjCComps G W H) (obs : ObsAssign Dom) :
    M.QXY (ℱ.biUnion id) (Finset.univ \ latProjBlock G W (ℱ.biUnion id)) obs =
      ∏ C ∈ ℱ, M.QXY C (Finset.univ \ latProjBlock G W C) obs := by
  induction ℱ using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, latProjBlock_empty, Finset.prod_empty]
    rw [M.QXY_eq_Q_of_compl, M.Q_empty]
  | @insert C ℱ' hC ih =>
    have hC_in : C ∈ latProjCComps G W H := hℱ (Finset.mem_insert_self C ℱ')
    have hℱ'_sub : ℱ' ⊆ latProjCComps G W H := Finset.Subset.trans (Finset.subset_insert C ℱ') hℱ
    set H' := ℱ'.biUnion id
    have hC_sub_H : C ⊆ H := latProjCComps_subset G hC_in
    have hH'_sub_H : H' ⊆ H := by
      intro x hx
      simp only [H', Finset.mem_biUnion, id_eq] at hx
      rcases hx with ⟨C', hC'ℱ, hxC'⟩
      exact latProjCComps_subset G (hℱ'_sub hC'ℱ) hxC'
    have hC_disj_H' : Disjoint C H' := by
      rw [Finset.disjoint_right]
      intro x hx hxC
      simp only [H', Finset.mem_biUnion, id_eq] at hx
      rcases hx with ⟨C', hC'ℱ, hxC'⟩
      have hne : C ≠ C' := fun h => hC (h ▸ hC'ℱ)
      exact Finset.disjoint_left.mp
        (latProjCComps_pairwiseDisjoint G W H hC_in (hℱ'_sub hC'ℱ) hne) hxC hxC'
    have hno_lp_W : ∀ a ∈ C, ∀ b ∈ H', ¬ latProjBi G W a b := by
      intro a ha b hb
      have hbH : b ∈ H := hH'_sub_H hb
      have hbNotC : b ∉ C := fun hbC => Finset.disjoint_left.mp hC_disj_H' hbC hb
      exact latProjCComps_no_cross G hC_in ha (Finset.mem_sdiff.mpr ⟨hbH, hbNotC⟩)
    set H_all := C ∪ H'
    set P_all := latProjBlock G W H_all
    have hH_all_eq : (insert C ℱ').biUnion id = H_all := by
      rw [Finset.biUnion_insert, id_eq]
    rw [hH_all_eq, Finset.prod_insert hC, ← ih hℱ'_sub]
    have hH_all_sub_P : H_all ⊆ P_all := subset_latProjBlock G W H_all
    have hDisj_all : Disjoint H_all (Finset.univ \ P_all) :=
      Finset.disjoint_right.mpr (fun v hv hvH => (Finset.mem_sdiff.mp hv).2 (hH_all_sub_P hvH))
    have hD_eq : G.ancIn (Finset.univ \ (Finset.univ \ P_all)) H_all = P_all := by
      have hdd : Finset.univ \ (Finset.univ \ P_all) = P_all := by ext v; simp
      rw [hdd]
      exact ancIn_latProjBlock_eq_self G W H_all
    have hW_all_sub : P_all \ H_all ⊆ W := by
      classical
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvP, hvNotH⟩
      simp only [P_all, latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP
      rcases hvP with hvH | ⟨hvW, _⟩
      · exact absurd hvH hvNotH
      · exact hvW
    have hno_lp_all : ∀ a ∈ C, ∀ b ∈ H',
        ¬ latProjBi G (G.ancIn (Finset.univ \ (Finset.univ \ P_all)) H_all \ H_all) a b := by
      rw [hD_eq]
      intro a ha b hb hbi
      exact hno_lp_W a ha b hb (latProjBi_mono G hW_all_sub hbi)
    have hfac := QXY_factorize_latProj M (X := H_all) (Y := Finset.univ \ P_all)
      (C₁ := C) (C₂ := H') hDisj_all hC_disj_H' rfl hno_lp_all obs
    dsimp only at hfac
    rw [hD_eq] at hfac
    -- Show latProjBlock G (P_all \ H_all) C = latProjBlock G W C
    have hP1_eq : latProjBlock G (P_all \ H_all) C = latProjBlock G W C := by
      apply latProjBlock_eq_of_subset G hW_all_sub
      intro w hw ⟨c, hcC, hwc⟩
      have hwP : w ∈ P_all := by
        classical
        simp only [P_all, latProjBlock, Finset.mem_union, Finset.mem_filter]
        exact Or.inr ⟨hw, c, Finset.mem_union_left H' hcC, hwc⟩
      have hwNotH : w ∉ H_all := fun hwH =>
        Finset.disjoint_left.mp hHW (Finset.union_subset hC_sub_H hH'_sub_H hwH) hw
      exact Finset.mem_sdiff.mpr ⟨hwP, hwNotH⟩
    -- Show P_all \ latProjBlock G W C = latProjBlock G W H'
    have hP2_eq : P_all \ latProjBlock G W C = latProjBlock G W H' := by
      have hdisj_blk : Disjoint (latProjBlock G W C) (latProjBlock G W H') :=
        latProjBlock_disjoint G hC_disj_H'
          (Disjoint.mono_left hC_sub_H hHW)
          (Disjoint.mono_left hH'_sub_H hHW)
          hno_lp_W
      have hunion_blk : P_all = latProjBlock G W C ∪ latProjBlock G W H' :=
        latProjBlock_union G W C H'
      rw [hunion_blk, Finset.union_sdiff_cancel_left hdisj_blk]
    rw [hP1_eq, hP2_eq] at hfac
    exact hfac

/-- **Multi-Component Latent-Projected Factorization Theorem**:
    For any disjoint `H, Y` with `W = Anc_{G[V \ Y]}(H) \ H`,
    `Q(H, Y)` factorizes as the product over ALL latent-projected c-components `C ∈ latProjCComps G W H`:
      `M.QXY H Y obs = ∏ C ∈ latProjCComps G W H, M.QXY C (V \ latProjBlock G W C) obs`. -/
theorem QXY_factorize_latProj_ccomps {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {H Y : Finset V} (hHY : Disjoint H Y) (obs : ObsAssign Dom) :
    let W := G.ancIn (Finset.univ \ Y) H \ H
    M.QXY H Y obs =
      ∏ C ∈ latProjCComps G W H, M.QXY C (Finset.univ \ latProjBlock G W C) obs := by
  intro W
  have hHW : Disjoint H W := Finset.disjoint_sdiff
  have hfac := QXY_factorize_latProj_subfamily M hHW
    (ℱ := latProjCComps G W H) Finset.Subset.rfl obs
  rw [latProjCComps_biUnion G W H] at hfac
  have hHsub : H ⊆ Finset.univ \ Y := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hHY hx⟩
  have hblk : latProjBlock G W H = G.ancIn (Finset.univ \ Y) H :=
    latProjBlock_eq_ancIn G hHsub
  rw [hblk] at hfac
  rw [QXY_eq_QXY_sdiff_anc M hHY obs, hfac]

/-! ### 2b. Restricted Global Topological Order & Latent-Projected Tian Telescoping -/

private lemma sublist_index_mono {α : Type*} :
    ∀ {L L₀ : List α}, List.Sublist L L₀ →
    ∃ f : ℕ → ℕ, (∀ i j, i < j → f i < f j) ∧
      ∀ (i : ℕ) (hi : i < L.length), ∃ hfi : f i < L₀.length, L₀[f i] = L[i] := by
  intro L L₀ hsub
  induction hsub with
  | slnil =>
    exact ⟨id, fun _ _ h => h, fun _ hi => by simp at hi⟩
  | cons _ _ ih =>
    rcases ih with ⟨f, hmono, heq⟩
    refine ⟨fun i => f i + 1, fun i j hij => Nat.add_lt_add_right (hmono i j hij) 1, ?_⟩
    intro i hi
    rcases heq i hi with ⟨hfi, hval⟩
    exact ⟨Nat.add_lt_add_right hfi 1, hval⟩
  | cons_cons _ _ ih =>
    rcases ih with ⟨f, hmono, heq⟩
    refine ⟨fun i => match i with | 0 => 0 | k + 1 => f k + 1, ?_, ?_⟩
    · intro i j hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ k => exact Nat.succ_pos _
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => exact Nat.add_lt_add_right (hmono i' j' (Nat.lt_of_succ_lt_succ hij)) 1
    · intro i hi
      cases i with
      | zero => exact ⟨Nat.succ_pos _, rfl⟩
      | succ k =>
        have hk : k < _ := Nat.lt_of_succ_lt_succ hi
        rcases heq k hk with ⟨hfk, hval⟩
        exact ⟨Nat.add_lt_add_right hfk 1, hval⟩

/-- Restricting a global topological ordering of `G` to `H` yields a duplicate-free list `L`
    whose elements are exactly `H` and along which EVERY nonempty directed path in `G`
    (and hence every latent-projected directed edge `latProjDir G W`) points strictly forward! -/
lemma exists_latProj_topo_list (G : SemiMarkovianGraph V U) (H : Finset V) :
    ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ H) ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        Relation.TransGen G.dir L[i] L[j] → i < j := by
  rcases G.exists_topo_list Finset.univ with ⟨L₀, hnodup₀, hmem₀, hord₀⟩
  have htrans₀ : ∀ a b, Relation.TransGen G.dir a b →
      ∀ (i j : ℕ) (hi : i < L₀.length) (hj : j < L₀.length),
        L₀[i] = a → L₀[j] = b → i < j := by
    intro a b hab
    induction hab with
    | single h =>
      intro i j hi hj rfl rfl
      exact hord₀ i j hi hj h
    | @tail b c _ hbc ih =>
      intro i k hi hk ha hc
      rcases List.mem_iff_getElem.mp ((hmem₀ b).mpr (Finset.mem_univ b)) with ⟨j, hj, hb⟩
      exact lt_trans (ih i j hi hj ha hb) (hord₀ j k hj hk (hb.symm ▸ hc.symm ▸ hbc))
  let L := L₀.filter (fun v => decide (v ∈ H))
  refine ⟨L, hnodup₀.filter _, ?_, ?_⟩
  · intro v
    simp [L, hmem₀]
  · rcases sublist_index_mono (List.filter_sublist (l := L₀) (p := fun v => decide (v ∈ H))) with
      ⟨f, hf_mono, hf_eq⟩
    intro i j hi hj hpath
    rcases hf_eq i hi with ⟨hfi, hvi⟩
    rcases hf_eq j hj with ⟨hfj, hvj⟩
    have hlt : f i < f j := htrans₀ L[i] L[j] hpath (f i) (f j) hfi hfj hvi hvj
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hf_mono j i hji)

/-- **Latent-Projected Tian–Pearl Telescoping Formula**:
    Let `H ⊆ P` with `G.ancIn P H = P` and `W = P \ H`, and let `L` be a restricted global
    topological ordering of `H`. For any positive model `M` and any latent-projected c-component
    `C ∈ latProjCComps G W H`, `QXY C (V \ latProjBlock G W C)` equals the telescoping product
      `∏_{k : L[k] ∈ C} QXY (listPrefix L (k + 1)) (V \ P) / QXY (listPrefix L k) (V \ P)`. -/
theorem QXY_latProj_ccomp_telescoping {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) (hpos : M.IsPositive)
    {H P C : Finset V} (hHP : H ⊆ P) (_hP_anc : G.ancIn P H = P)
    (hC : C ∈ latProjCComps G (P \ H) H)
    {L : List V} (_hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ H)
    (hord : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      Relation.TransGen G.dir L[i] L[j] → i < j)
    (obs : ObsAssign Dom) :
    M.QXY C (Finset.univ \ latProjBlock G (P \ H) C) obs =
      ∏ k ∈ (Finset.range L.length).filter (fun k => ∃ hk : k < L.length, L[k] ∈ C),
        M.QXY (CausalModel.listPrefix L (k + 1)) (Finset.univ \ P) obs /
          M.QXY (CausalModel.listPrefix L k) (Finset.univ \ P) obs := by
  set W := P \ H
  have hHW : Disjoint H W := Finset.disjoint_sdiff
  have hC_sub_H : C ⊆ H := latProjCComps_subset G hC
  -- Key Lemma: for every prefix H_k = listPrefix L k, QXY H_k (V \ P) factorizes into
  --   QXY (C ∩ H_k) (V \ latProjBlock G W (C ∩ H_k))
  -- * QXY ((H \ C) ∩ H_k) (V \ latProjBlock G W ((H \ C) ∩ H_k))!
  have hsplit_Q : ∀ k,
      M.QXY (CausalModel.listPrefix L k) (Finset.univ \ P) obs =
        M.QXY (C ∩ CausalModel.listPrefix L k)
          (Finset.univ \ latProjBlock G W (C ∩ CausalModel.listPrefix L k)) obs *
        M.QXY ((H \ C) ∩ CausalModel.listPrefix L k)
          (Finset.univ \ latProjBlock G W ((H \ C) ∩ CausalModel.listPrefix L k)) obs := by
    intro k
    set Hk := CausalModel.listPrefix L k
    have hHk_sub_H : Hk ⊆ H := fun x hx =>
      (hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hHk_sub_P : Hk ⊆ P := Finset.Subset.trans hHk_sub_H hHP
    have hHk_disj_complP : Disjoint Hk (Finset.univ \ P) :=
      Finset.disjoint_right.mpr (fun v hv hvHk => (Finset.mem_sdiff.mp hv).2 (hHk_sub_P hvHk))
    set Dk := G.ancIn P Hk
    set Wk := Dk \ Hk
    have hDk_eq : G.ancIn (Finset.univ \ (Finset.univ \ P)) Hk = Dk := by
      have hpp : Finset.univ \ (Finset.univ \ P) = P := by ext v; simp
      rw [hpp]
    -- Crucial topological property: no vertex of H \ Hk can be in Dk = G.ancIn P Hk!
    have hWk_sub_W : Wk ⊆ W := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwDk, hwNotHk⟩
      have hwP : w ∈ P := G.ancIn_subset P Hk hwDk
      refine Finset.mem_sdiff.mpr ⟨hwP, fun hwH => ?_⟩
      rcases G.mem_ancIn_iff.mp hwDk with ⟨y, hy, _, hpath⟩
      have hyHk : y ∈ Hk := (Finset.mem_inter.mp hy).1
      have hwy_ne : w ≠ y := fun h => hwNotHk (h ▸ hyHk)
      have htrans : Relation.TransGen G.dir w y := by
        have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn P) a b → a ≠ b →
            Relation.TransGen G.dir a b := by
          intro a b hp
          refine Relation.ReflTransGen.head_induction_on hp (fun hne => absurd rfl hne) ?_
          intro p q hpq hqb ih _
          by_cases hqb_eq : q = b
          · subst hqb_eq; exact Relation.TransGen.single hpq.2.2
          · exact Relation.TransGen.head hpq.2.2 (ih hqb_eq)
        exact hlift w y hpath hwy_ne
      rcases List.mem_iff_getElem.mp ((hmem w).mpr hwH) with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hyHk) with ⟨j, hj, hy_eq⟩
      have hj_lt : j < L.length := by simp only [List.length_take] at hj; omega
      have hLj_eq : L[j] = y := by
        have : (L.take k)[j] = L[j] := List.getElem_take
        rw [← this, hy_eq]
      rw [← hLj_eq] at htrans
      have hij : i < j := hord i j hi hj_lt htrans
      have hi_take : i < (L.take k).length := lt_trans hij hj
      have hi_mem : L[i] ∈ Hk := by
        rw [show Hk = (L.take k).toFinset from rfl, List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨i, hi_take, List.getElem_take⟩
      exact hwNotHk hi_mem
    have hC1_disj_C2 : Disjoint (C ∩ Hk) ((H \ C) ∩ Hk) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv2).1).2 (Finset.mem_inter.mp hv1).1
    have hC12_union : (C ∩ Hk) ∪ ((H \ C) ∩ Hk) = Hk := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
      · intro hv
        by_cases hvC : v ∈ C
        · exact Or.inl ⟨hvC, hv⟩
        · exact Or.inr ⟨⟨hHk_sub_H hv, hvC⟩, hv⟩
    have hno_lp_W : ∀ a ∈ C ∩ Hk, ∀ b ∈ (H \ C) ∩ Hk, ¬ latProjBi G W a b := fun a ha b hb =>
      latProjCComps_no_cross G hC (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
    have hno_lp_Wk : ∀ a ∈ C ∩ Hk, ∀ b ∈ (H \ C) ∩ Hk,
        ¬ latProjBi G (G.ancIn (Finset.univ \ (Finset.univ \ P)) Hk \ Hk) a b := by
      rw [hDk_eq]
      intro a ha b hb hbi
      exact hno_lp_W a ha b hb (latProjBi_mono G hWk_sub_W hbi)
    have hfac := QXY_factorize_latProj M (X := Hk) (Y := Finset.univ \ P)
      (C₁ := C ∩ Hk) (C₂ := (H \ C) ∩ Hk) hHk_disj_complP hC1_disj_C2 hC12_union hno_lp_Wk obs
    dsimp only at hfac
    rw [hDk_eq] at hfac
    -- Helper: any w ∈ W reaching any subset S ⊆ Hk through W lies in Wk = Dk \ Hk!
    have hW_reach_in_Wk : ∀ {S : Finset V}, S ⊆ Hk →
        ∀ w ∈ W, (∃ c ∈ S, reachVia G W w c) → w ∈ Wk := by
      intro S hSHk w hw ⟨c, hcS, hwc⟩
      have hwP : w ∈ P := (Finset.mem_sdiff.mp hw).1
      have hwNotHk : w ∉ Hk := fun h => (Finset.mem_sdiff.mp hw).2 (hHk_sub_H h)
      have hwDk : w ∈ Dk := by
        have hstep : ∀ a, reachVia G W a c → a ∈ P → a ∈ Dk := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp
            (fun _ => G.subset_ancIn hHk_sub_P (hSHk hcS)) ?_
          intro p q hpq hqc ih _
          have hqP : q ∈ P := by
            rcases Relation.ReflTransGen.cases_head hqc with rfl | ⟨_, hqr, _⟩
            · exact hHk_sub_P (hSHk hcS)
            · exact (Finset.mem_sdiff.mp hqr.1).1
          exact G.ancIn_closed (Finset.mem_sdiff.mp hpq.1).1 (ih hqP) hpq.2
        exact hstep w hwc hwP
      exact Finset.mem_sdiff.mpr ⟨hwDk, hwNotHk⟩
    have hP1_eq : latProjBlock G Wk (C ∩ Hk) = latProjBlock G W (C ∩ Hk) :=
      latProjBlock_eq_of_subset G hWk_sub_W (hW_reach_in_Wk Finset.inter_subset_right)
    have hP_all_eq : latProjBlock G W Hk = Dk := by
      rw [← latProjBlock_eq_of_subset G hWk_sub_W (hW_reach_in_Wk Finset.Subset.rfl)]
      exact latProjBlock_eq_ancIn G hHk_sub_P
    have hP2_eq : Dk \ latProjBlock G W (C ∩ Hk) = latProjBlock G W ((H \ C) ∩ Hk) := by
      have hdisj_blk : Disjoint (latProjBlock G W (C ∩ Hk)) (latProjBlock G W ((H \ C) ∩ Hk)) :=
        latProjBlock_disjoint G hC1_disj_C2
          (Disjoint.mono_left (Finset.Subset.trans Finset.inter_subset_right hHk_sub_H) hHW)
          (Disjoint.mono_left (Finset.Subset.trans Finset.inter_subset_right hHk_sub_H) hHW)
          hno_lp_W
      have hunion_blk : Dk = latProjBlock G W (C ∩ Hk) ∪ latProjBlock G W ((H \ C) ∩ Hk) := by
        rw [← latProjBlock_union, hC12_union, hP_all_eq]
      rw [hunion_blk, Finset.union_sdiff_cancel_left hdisj_blk]
    rw [hP1_eq, hP2_eq] at hfac
    exact hfac
  -- Induction on prefix length m ≤ L.length (identical to Tian's telescoping in QFunction.lean!)
  have hprefix_prod : ∀ m ≤ L.length,
      M.QXY (C ∩ CausalModel.listPrefix L m)
        (Finset.univ \ latProjBlock G W (C ∩ CausalModel.listPrefix L m)) obs =
        ∏ k ∈ (Finset.range m).filter (fun k => ∃ hk : k < L.length, L[k] ∈ C),
          M.QXY (CausalModel.listPrefix L (k + 1)) (Finset.univ \ P) obs /
            M.QXY (CausalModel.listPrefix L k) (Finset.univ \ P) obs := by
    intro m hm
    induction m with
    | zero =>
      simp only [CausalModel.listPrefix_zero, Finset.inter_empty, latProjBlock_empty,
        Finset.range_zero, Finset.filter_empty, Finset.prod_empty]
      rw [M.QXY_eq_Q_of_compl, M.Q_empty]
    | succ m ih =>
      have hm_lt : m < L.length := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hLmC : L[m] ∈ C
      · have hcond : ∃ hk : m < L.length, L[m] ∈ C := ⟨hm_lt, hLmC⟩
        simp only [hcond, ↓reduceIte]
        rw [Finset.prod_insert (by simp), ← ih']
        have hother_eq : (H \ C) ∩ CausalModel.listPrefix L (m + 1) =
            (H \ C) ∩ CausalModel.listPrefix L m := by
          rw [CausalModel.listPrefix_succ hm_lt]
          ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hvH, hvC⟩, rfl | hv⟩
            · exact absurd hLmC hvC
            · exact ⟨⟨hvH, hvC⟩, hv⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        rw [hsplit_Q (m + 1), hsplit_Q m, hother_eq]
        have hpos1 : M.QXY (C ∩ CausalModel.listPrefix L m)
            (Finset.univ \ latProjBlock G W (C ∩ CausalModel.listPrefix L m)) obs ≠ 0 :=
          ne_of_gt (M.QXY_pos_of_isPositive hpos _ _ obs)
        have hpos2 : M.QXY ((H \ C) ∩ CausalModel.listPrefix L m)
            (Finset.univ \ latProjBlock G W ((H \ C) ∩ CausalModel.listPrefix L m)) obs ≠ 0 :=
          ne_of_gt (M.QXY_pos_of_isPositive hpos _ _ obs)
        field_simp [hpos1, hpos2]
      · have hcond : ¬ ∃ hk : m < L.length, L[m] ∈ C := by
          rintro ⟨_, h⟩; exact hLmC h
        simp only [hcond, ↓reduceIte]
        rw [← ih']
        have hC_eq : C ∩ CausalModel.listPrefix L (m + 1) = C ∩ CausalModel.listPrefix L m := by
          rw [CausalModel.listPrefix_succ hm_lt]
          ext v; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hvC, rfl | hv⟩
            · exact absurd hvC hLmC
            · exact ⟨hvC, hv⟩
          · rintro ⟨hvC, hv⟩; exact ⟨hvC, Or.inr hv⟩
        rw [hC_eq]
  have hfinal := hprefix_prod L.length le_rfl
  have hCL : C ∩ CausalModel.listPrefix L L.length = C := by
    rw [CausalModel.listPrefix_length]
    ext v
    simp only [Finset.mem_inter, List.mem_toFinset, hmem]
    exact ⟨fun h => h.1, fun hv => ⟨hv, hC_sub_H hv⟩⟩
  rwa [hCL] at hfinal

/-- **Latent-Projected C-Component Extraction under Positivity**:
    If `H ⊆ P`, `G.ancIn P H = P`, `W = P \ H`, and two positive models `M₁, M₂` agree on
    `QXY H (V \ P)`, then they agree on `QXY C (V \ latProjBlock G W C)` for EVERY
    latent-projected c-component `C ∈ latProjCComps G W H`! -/
theorem QXY_latProj_ccomp_eq_of_QXY_eq {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    {M₁ M₂ : CausalModel G Dom} (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    {H P C : Finset V} (hHP : H ⊆ P) (hP_anc : G.ancIn P H = P)
    (hC : C ∈ latProjCComps G (P \ H) H)
    (heq : ∀ obs, M₁.QXY H (Finset.univ \ P) obs = M₂.QXY H (Finset.univ \ P) obs) :
    ∀ obs, M₁.QXY C (Finset.univ \ latProjBlock G (P \ H) C) obs =
      M₂.QXY C (Finset.univ \ latProjBlock G (P \ H) C) obs := by
  rcases exists_latProj_topo_list G H with ⟨L, hnodup, hmem, hord⟩
  have hH_disj : Disjoint H (Finset.univ \ P) :=
    Finset.disjoint_right.mpr (fun v hv hvH => (Finset.mem_sdiff.mp hv).2 (hHP hvH))
  intro obs
  rw [QXY_latProj_ccomp_telescoping M₁ hpos₁ hHP hP_anc hC hnodup hmem hord obs,
      QXY_latProj_ccomp_telescoping M₂ hpos₂ hHP hP_anc hC hnodup hmem hord obs]
  apply Finset.prod_congr rfl
  intro k _
  have hpref : ∀ m, M₁.QXY (CausalModel.listPrefix L m) (Finset.univ \ P) obs =
      M₂.QXY (CausalModel.listPrefix L m) (Finset.univ \ P) obs := by
    intro m
    have hsub : CausalModel.listPrefix L m ⊆ H := fun x hx =>
      (hmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have hm1 := QXY_marginal M₁ (Z := H \ CausalModel.listPrefix L m) Finset.sdiff_subset hH_disj obs
    have hm2 := QXY_marginal M₂ (Z := H \ CausalModel.listPrefix L m) Finset.sdiff_subset hH_disj obs
    rw [Finset.sdiff_sdiff_eq_self hsub] at hm1 hm2
    rw [← hm1, ← hm2]
    exact CausalModel.sumOver_congr (fun o _ => heq o)
  rw [hpref (k + 1), hpref k]

/-- Corollary: Under the same hypotheses, `M₁` and `M₂` also agree on
    `QXY K (V \ latProjBlock G (P \ H) K)` for `K = latProjCCompOfSet G (P \ H) H C`
    (any union of latent-projected c-components of `H`). -/
theorem QXY_latProj_ccompOfSet_eq_of_QXY_eq {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    {M₁ M₂ : CausalModel G Dom} (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    {H P C : Finset V} (hHP : H ⊆ P) (hP_anc : G.ancIn P H = P)
    (heq : ∀ obs, M₁.QXY H (Finset.univ \ P) obs = M₂.QXY H (Finset.univ \ P) obs) :
    let K := latProjCCompOfSet G (P \ H) H C
    ∀ obs, M₁.QXY K (Finset.univ \ latProjBlock G (P \ H) K) obs =
      M₂.QXY K (Finset.univ \ latProjBlock G (P \ H) K) obs := by
  intro K obs
  set W := P \ H
  set ℱ := (latProjCComps G W H).filter (fun comp => comp ⊆ K)
  have hK_eq : K = ℱ.biUnion id := latProjCCompOfSet_eq_biUnion G W H C
  have hHW : Disjoint H W := Finset.disjoint_sdiff
  have hℱ_sub : ℱ ⊆ latProjCComps G W H := Finset.filter_subset _ _
  rw [hK_eq,
      QXY_factorize_latProj_subfamily M₁ hHW hℱ_sub obs,
      QXY_factorize_latProj_subfamily M₂ hHW hℱ_sub obs]
  apply Finset.prod_congr rfl
  intro comp hcomp
  exact QXY_latProj_ccomp_eq_of_QXY_eq hpos₁ hpos₂ hHP hP_anc (hℱ_sub hcomp) heq obs

/-! ### 3. Single-Input Recursive Latent-Projected `ID` (`LatProj_ID_Factor`) -/

/-- Fuel-bounded computable single-input recursive latent-projected `ID`:
    starting from identified `(A, V \ P)` (with `A ⊆ P` and `G.ancIn P A = P`),
    alternates:
    1. Latent-projected ancestral reduction `A' = latProjAncIn G (P \ A) A C`, `P' = G.ancIn P A'`,
    2. Latent-projected c-component split `K = latProjCCompOfSet G (P \ A) A C`, `P_K = latProjBlockB G (P \ A) K`,
    checking if `(C, V \ P_C)` is reached. -/
def LatProj_ID_FactorAux (G : SemiMarkovianGraph V U) :
    ℕ → Finset V → Finset V → Finset V → Finset V → Bool
  | 0, A, P, C, P_C => decide (A = C ∧ P = P_C)
  | fuel + 1, A, P, C, P_C =>
    if A = C ∧ P = P_C then true
    else if ¬ (C ⊆ A ∧ P_C ⊆ P) then false
    else
      let W := P \ A
      let A' := latProjAncIn G W A C
      if A' ≠ A then
        LatProj_ID_FactorAux G fuel A' (G.ancIn P A') C P_C
      else
        let K := latProjCCompOfSet G W A C
        if K ≠ A then
          LatProj_ID_FactorAux G fuel K (latProjBlockB G W K) C P_C
        else false

/-- Computable single-input recursive latent-projected `ID` with sufficient fuel `Fintype.card V`. -/
def LatProj_ID_Factor (G : SemiMarkovianGraph V U) (A P C P_C : Finset V) : Bool :=
  LatProj_ID_FactorAux G (Fintype.card V) A P C P_C

/-- **Soundness of `LatProj_ID_FactorAux`**:
    If `A ⊆ P`, `G.ancIn P A = P`, `PGIdentifiable G 𝒟 A (V \ P)`, and
    `LatProj_ID_FactorAux G fuel A P C P_C = true`, then `PGIdentifiable G 𝒟 C (V \ P_C)`. -/
theorem LatProj_ID_FactorAux_sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} (fuel : ℕ) :
    ∀ {A P C P_C : Finset V},
      A ⊆ P → G.ancIn P A = P →
      LatProj_ID_FactorAux G fuel A P C P_C = true →
      PGIdentifiable G 𝒟 A (Finset.univ \ P) →
      PGIdentifiable G 𝒟 C (Finset.univ \ P_C) := by
  induction fuel with
  | zero =>
    intro A P C P_C _ _ htrue hid
    simp only [LatProj_ID_FactorAux, decide_eq_true_eq] at htrue
    rcases htrue with ⟨rfl, rfl⟩
    exact hid
  | succ fuel ih =>
    intro A P C P_C hAP hP_anc htrue hid
    unfold LatProj_ID_FactorAux at htrue
    dsimp only at htrue
    split_ifs at htrue with hbase hnot_sub hA'_ne hK_ne
    · rcases hbase with ⟨rfl, rfl⟩
      exact hid
    · -- Step 1: Ancestral reduction to A' = latProjAncIn G (P \ A) A C, P' = G.ancIn P A'
      set W := P \ A
      set A' := latProjAncIn G W A C
      set P' := G.ancIn P A'
      have hA'A : A' ⊆ A := latProjAncIn_subset G W A C
      have hA'P' : A' ⊆ P' := G.subset_ancIn (Finset.Subset.trans hA'A hAP)
      have hP'_anc : G.ancIn P' A' = P' := ancIn_ancIn G P A'
      have hid' : PGIdentifiable G 𝒟 A' (Finset.univ \ P') := by
        intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
        rw [QXY_subset_sdiff_anc M₁ hAP hA'A obs, QXY_subset_sdiff_anc M₂ hAP hA'A obs]
        exact CausalModel.sumOver_congr (fun o _ => hid Dom M₁ M₂ hpos₁ hpos₂ heq o)
      exact ih hA'P' hP'_anc htrue hid'
    · -- Step 2: Latent-projected c-component split to K = latProjCCompOfSet G W A C, P_K = latProjBlockB G W K
      set W := P \ A
      set K := latProjCCompOfSet G W A C
      set P_K := latProjBlockB G W K
      have hPK_eq : P_K = latProjBlock G W K := latProjBlockB_eq G W K
      have hK_sub_PK : K ⊆ P_K := hPK_eq ▸ subset_latProjBlock G W K
      have hPK_anc : G.ancIn P_K K = P_K := hPK_eq ▸ ancIn_latProjBlock_eq_self G W K
      have hid' : PGIdentifiable G 𝒟 K (Finset.univ \ P_K) := by
        rw [hPK_eq]
        intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
        exact QXY_latProj_ccompOfSet_eq_of_QXY_eq hpos₁ hpos₂ hAP hP_anc
          (hid Dom M₁ M₂ hpos₁ hpos₂ heq) obs
      exact ih hK_sub_PK hPK_anc htrue hid'

/-- **Soundness of `LatProj_ID_Factor`**:
    If `A ⊆ P`, `G.ancIn P A = P`, `LatProj_ID_Factor G A P C P_C = true`, and
    `PGIdentifiable G 𝒟 A (V \ P)`, then `PGIdentifiable G 𝒟 C (V \ P_C)`. -/
theorem LatProj_ID_Factor_sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {A P C P_C : Finset V}
    (hAP : A ⊆ P) (hP_anc : G.ancIn P A = P)
    (htrue : LatProj_ID_Factor G A P C P_C = true)
    (hid : PGIdentifiable G 𝒟 A (Finset.univ \ P)) :
    PGIdentifiable G 𝒟 C (Finset.univ \ P_C) :=
  LatProj_ID_FactorAux_sound (Fintype.card V) hAP hP_anc htrue hid

/-! ### 4. Computable Multi-Source Horizon Test (`PGID_Horizon`) & Full Soundness -/

/-- **Computable Multi-Source Horizon `PGID` Test (Case 4)**:
    Searches over intermediate horizons `H` with `X ⊆ H ⊆ Anc_{G[V \ Y]}(X)` such that every
    latent-projected c-component factor `(C, V \ latProjBlock G W_H C)` of `Q(H, Y)` is
    identified from some single input `(Xᵢ, Yᵢ) ∈ 𝒟` by `LatProj_ID_Factor`. -/
def PGID_Horizon (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Bool :=
  let D := G.ancIn (Finset.univ \ Y) X
  decide (∃ H ∈ D.powerset, X ⊆ H ∧
    let W := G.ancIn (Finset.univ \ Y) H \ H
    ∀ C ∈ latProjCComps G W H,
      let P_C := latProjBlockB G W C
      ∃ p ∈ 𝒟, Disjoint p.1 p.2 ∧
        LatProj_ID_Factor G p.1 (G.ancIn (Finset.univ \ p.2) p.1) C P_C = true)

/-- **Main Theorem — Full Soundness of `PGID_Horizon` (Case 4)**:
    For ANY semi-Markovian graph `G`, ANY partial-scope family `𝒟`, and ANY disjoint query `(X, Y)`,
    if `PGID_Horizon G 𝒟 X Y = true`, then `Q(X, Y)` IS p-g-identifiable from `𝒟` over `𝕄⁺(G)`
    on ALL finite domains! -/
theorem PGID_Horizon_sound {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (_hXY : Disjoint X Y) (htrue : PGID_Horizon G 𝒟 X Y = true) :
    PGIdentifiable G 𝒟 X Y := by
  simp only [PGID_Horizon, decide_eq_true_eq] at htrue
  rcases htrue with ⟨H, hH_pow, hXH, hC_all⟩
  have hH_sub_D : H ⊆ G.ancIn (Finset.univ \ Y) X := Finset.mem_powerset.mp hH_pow
  have hH_sub_complY : H ⊆ Finset.univ \ Y :=
    Finset.Subset.trans hH_sub_D (G.ancIn_subset _ _)
  have hHY : Disjoint H Y :=
    Finset.disjoint_left.mpr (fun v hv => (Finset.mem_sdiff.mp (hH_sub_complY hv)).2)
  set W := G.ancIn (Finset.univ \ Y) H \ H
  have hC_id : ∀ C ∈ latProjCComps G W H,
      PGIdentifiable G 𝒟 C (Finset.univ \ latProjBlock G W C) := by
    intro C hC
    rcases hC_all C hC with ⟨p, hp𝒟, hp_disj, hlat⟩
    set P := G.ancIn (Finset.univ \ p.2) p.1
    have hp_sub_P : p.1 ⊆ P := G.subset_ancIn (fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hp_disj hx⟩)
    have hP_anc : G.ancIn P p.1 = P := ancIn_ancIn G (Finset.univ \ p.2) p.1
    have hid_p : PGIdentifiable G 𝒟 p.1 (Finset.univ \ P) := by
      intro Dom M₁ M₂ _ _ heq obs
      rw [← QXY_eq_QXY_sdiff_anc M₁ hp_disj obs, ← QXY_eq_QXY_sdiff_anc M₂ hp_disj obs]
      exact heq p hp𝒟 obs
    rw [← latProjBlockB_eq G W C]
    exact LatProj_ID_Factor_sound hp_sub_P hP_anc hlat hid_p
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  have hm1 := QXY_marginal M₁ (Z := H \ X) Finset.sdiff_subset hHY obs
  have hm2 := QXY_marginal M₂ (Z := H \ X) Finset.sdiff_subset hHY obs
  rw [Finset.sdiff_sdiff_eq_self hXH] at hm1 hm2
  rw [← hm1, ← hm2]
  apply CausalModel.sumOver_congr
  intro o _
  rw [QXY_factorize_latProj_ccomps M₁ hHY o, QXY_factorize_latProj_ccomps M₂ hHY o]
  apply Finset.prod_congr rfl
  intro C hC
  exact hC_id C hC Dom M₁ M₂ hpos₁ hpos₂ heq o

/-! ### 5. Subsumption of Classical `GID` (`PGID_Horizon_subsumes_GID`) -/

private lemma latProjDir_empty_iff (G : SemiMarkovianGraph V U) (a b : V) :
    latProjDir G ∅ a b ↔ G.dir a b := by
  constructor
  · rintro ⟨_, c, hac, hcb⟩
    rw [reachVia_empty_iff] at hcb
    rwa [← hcb]
  · intro hab
    exact ⟨fun h => G.acyclic a (Relation.TransGen.single (h ▸ hab)), b, hab,
      Relation.ReflTransGen.refl⟩

private lemma latProjBi_empty_iff (G : SemiMarkovianGraph V U) (a b : V) :
    latProjBi G ∅ a b ↔
      ∃ u : U, (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a) := by
  constructor
  · rintro ⟨_, ⟨w, hw, _⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
    · simp at hw
    · rw [reachVia_empty_iff] at h1 h2
      exact ⟨u, Or.inl ⟨h1, h2⟩⟩
    · rw [reachVia_empty_iff] at h1 h2
      exact ⟨u, Or.inr ⟨h2, h1⟩⟩
  · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨fun h => G.uChild_ne u (h1.trans (h.trans h2.symm)), Or.inr ⟨u, Or.inl ?_⟩⟩
      rw [reachVia_empty_iff, reachVia_empty_iff]; exact ⟨h1, h2⟩
    · refine ⟨fun h => G.uChild_ne u (h1.trans (h.symm.trans h2.symm)), Or.inr ⟨u, Or.inr ?_⟩⟩
      rw [reachVia_empty_iff, reachVia_empty_iff]; exact ⟨h2, h1⟩

private lemma latProjAncIn_empty (G : SemiMarkovianGraph V U) (H S : Finset V) :
    latProjAncIn G ∅ H S = G.ancIn H S := by
  have hstep : ∀ A, latProjAncStep G ∅ H A = G.ancStep H A := by
    intro A; ext x
    simp only [latProjAncStep, SemiMarkovianGraph.ancStep, Finset.mem_union, Finset.mem_filter,
      latProjDirB_eq_true_iff, latProjDir_empty_iff]
  unfold latProjAncIn SemiMarkovianGraph.ancIn
  have hiter : ∀ n, (latProjAncStep G ∅ H)^[n] (S ∩ H) = (G.ancStep H)^[n] (S ∩ H) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  exact hiter (Fintype.card V)

private lemma latProjCCompStep_empty (G : SemiMarkovianGraph V U) (H A : Finset V) (hAH : A ⊆ H) :
    latProjCCompStep G ∅ H A = G.ccompStep H A := by
  ext y
  simp only [latProjCCompStep, SemiMarkovianGraph.ccompStep, Finset.mem_union, Finset.mem_filter]
  simp only [latProjBiB_eq_true_iff, latProjBi_empty_iff, SemiMarkovianGraph.biAdjIn]
  constructor
  · rintro (hy | ⟨hyH, a, ha, hu⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨hyH, a, ha, hAH ha, hyH, hu⟩
  · rintro (hy | ⟨hyH, a, ha, _, _, hu⟩)
    · exact Or.inl hy
    · exact Or.inr ⟨hyH, a, ha, hu⟩

private lemma latProjCCompOf_empty (G : SemiMarkovianGraph V U) (H : Finset V) (v : V) :
    latProjCCompOf G ∅ H v = G.ccompOf H v := by
  unfold latProjCCompOf SemiMarkovianGraph.ccompOf
  have h0 : (if v ∈ H then ({v} : Finset V) else ∅) ⊆ H := by
    split_ifs with hv
    · exact Finset.singleton_subset_iff.mpr hv
    · exact Finset.empty_subset _
  have hiter : ∀ n,
      (latProjCCompStep G ∅ H)^[n] (if v ∈ H then {v} else ∅) =
      (G.ccompStep H)^[n] (if v ∈ H then {v} else ∅) ∧
      (G.ccompStep H)^[n] (if v ∈ H then {v} else ∅) ⊆ H := by
    intro n; induction n with
    | zero => exact ⟨rfl, h0⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨latProjCCompStep_empty G H _ ih.2, G.ccompStep_subset H _ ih.2⟩
  exact (hiter (Fintype.card V)).1

private lemma latProjCComps_empty (G : SemiMarkovianGraph V U) (H : Finset V) :
    latProjCComps G ∅ H = G.ccomps H := by
  ext C
  simp only [latProjCComps, SemiMarkovianGraph.ccomps, Finset.mem_image, latProjCCompOf_empty]

private lemma latProjCCompOfSet_empty (G : SemiMarkovianGraph V U) (H C : Finset V) :
    latProjCCompOfSet G ∅ H C = G.ccompOfSet H C := by
  unfold latProjCCompOfSet SemiMarkovianGraph.ccompOfSet
  have hiter : ∀ n,
      (latProjCCompStep G ∅ H)^[n] (C ∩ H) = (G.ccompStep H)^[n] (C ∩ H) ∧
      (G.ccompStep H)^[n] (C ∩ H) ⊆ H := by
    intro n; induction n with
    | zero => exact ⟨rfl, Finset.inter_subset_right⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨latProjCCompStep_empty G H _ ih.2, G.ccompStep_subset H _ ih.2⟩
  exact (hiter (Fintype.card V)).1

private lemma LatProj_ID_FactorAux_of_idStep (G : SemiMarkovianGraph V U) (S : Finset V) :
    ∀ (m : ℕ) (fuel : ℕ) (A : Finset V),
      A.card = m → m ≤ fuel → S ⊆ A →
      (∃ k, (idStep G S)^[k] A = S) →
      LatProj_ID_FactorAux G fuel A A S S = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro fuel A hcard hmfuel hSA ⟨k, hk⟩
    by_cases hAS : A = S
    · subst hAS
      cases fuel <;> simp [LatProj_ID_FactorAux]
    · have hS_lt : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hSA, fun h => hAS h.symm⟩
      have hm_pos : 0 < m := by
        rw [← hcard]
        exact Finset.card_pos.mpr (by
          rcases Finset.exists_of_ssubset hS_lt with ⟨a, haA, _⟩
          exact ⟨a, haA⟩)
      obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      unfold LatProj_ID_FactorAux
      dsimp only
      simp only [hAS, ↓reduceIte, hSA, and_self, not_true_eq_false]
      split_ifs with hAnc_ne hK_ne
      · have hW0 : A \ A = ∅ := Finset.sdiff_self A
        rw [hW0, latProjAncIn_empty] at hAnc_ne ⊢
        set A' := G.ancIn A S
        have hA'_sub : A' ⊆ A := G.ancIn_subset A S
        have hA'_card : A'.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA'_sub, hAnc_ne⟩)
        have hAnc_A' : G.ancIn A A' = A' :=
          G.ancIn_eq_self_of_isAncestralIn (G.ancIn_isAncestralIn A S)
        rw [hAnc_A']
        have hk_pos : 0 < k := by
          cases k with
          | zero => simp at hk; exact absurd hk hAS
          | succ _ => exact Nat.succ_pos _
        have hidStep_eq : idStep G S A' = idStep G S A := by
          unfold idStep
          rw [ancIn_ancIn]
        have hk' : (idStep G S)^[k] A' = S := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Function.iterate_succ_apply, hidStep_eq, ← Function.iterate_succ_apply]
          exact hk
        exact ih A'.card hA'_card fuel' A' rfl (by omega) (G.subset_ancIn hSA) ⟨k, hk'⟩
      · have hW0 : A \ A = ∅ := Finset.sdiff_self A
        push Not at hAnc_ne
        rw [hW0, latProjAncIn_empty] at hAnc_ne
        rw [hW0, latProjCCompOfSet_empty] at hK_ne ⊢
        have hK_eq : G.ccompOfSet A S = idStep G S A := by
          unfold idStep; rw [hAnc_ne]
        set K := G.ccompOfSet A S
        have hK_sub : K ⊆ A := G.ccompOfSet_subset A S
        have hK_card : K.card < m := by
          rw [← hcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hK_sub, hK_ne⟩)
        have hblk : latProjBlockB G ∅ K = K := by
          rw [latProjBlockB_eq, latProjBlock_empty_W]
        rw [hblk]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
          cases k with
          | zero => simp at hk; exact absurd hk hAS
          | succ k' => exact ⟨k', rfl⟩
        rw [Function.iterate_succ_apply, ← hK_eq] at hk
        exact ih K.card hK_card fuel' K rfl (by omega) (G.subset_ccompOfSet hSA) ⟨k', hk⟩
      · exfalso
        have hW0 : A \ A = ∅ := Finset.sdiff_self A
        push Not at hAnc_ne hK_ne
        rw [hW0, latProjAncIn_empty] at hAnc_ne
        rw [hW0, latProjCCompOfSet_empty] at hK_ne
        have hfix : idStep G S A = A := by
          unfold idStep; rw [hAnc_ne, hK_ne]
        have hiter : ∀ n, (idStep G S)^[n] A = A := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, hfix]
        exact hAS ((hiter k).symm.trans hk)

/-- **Subsumption of Classical `GID`**:
    Whenever every input `(Xᵢ, Yᵢ) ∈ 𝒟` is disjoint and ancestral in `G[V \ Yᵢ]`,
    `PGID_Horizon G 𝒟 X Y` subsumes `GID G (𝒟.image Prod.fst) Y X`. -/
theorem PGID_Horizon_subsumes_GID {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hXY : Disjoint X Y)
    (hanc : ∀ p ∈ 𝒟, Disjoint p.1 p.2 ∧ G.IsAncestralIn p.1 (Finset.univ \ p.2))
    (hgid : GID G (𝒟.image Prod.fst) Y X = true) :
    PGID_Horizon G 𝒟 X Y = true := by
  simp only [GID, GID_Single, ID_Single_In, decide_eq_true_eq] at hgid
  simp only [PGID_Horizon, decide_eq_true_eq]
  set D := G.ancIn (Finset.univ \ Y) X
  refine ⟨D, Finset.mem_powerset.mpr Finset.Subset.rfl,
    G.subset_ancIn (fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩), ?_⟩
  have hD_anc : G.ancIn (Finset.univ \ Y) D = D :=
    G.ancIn_eq_self_of_isAncestralIn (G.ancIn_isAncestralIn (Finset.univ \ Y) X)
  have hW_empty : G.ancIn (Finset.univ \ Y) D \ D = ∅ := by
    rw [hD_anc, Finset.sdiff_self]
  rw [hW_empty, latProjCComps_empty]
  intro C hC
  rcases hgid C hC with ⟨A, hA_img, hCA, hidStep⟩
  rcases Finset.mem_image.mp hA_img with ⟨p, hp𝒟, rfl⟩
  rcases hanc p hp𝒟 with ⟨hp_disj, hp_anc⟩
  refine ⟨p, hp𝒟, hp_disj, ?_⟩
  rw [G.ancIn_eq_self_of_isAncestralIn hp_anc, latProjBlockB_eq, latProjBlock_empty_W]
  exact LatProj_ID_FactorAux_of_idStep G C p.1.card (Fintype.card V) p.1 rfl
    (Finset.card_le_univ p.1) hCA ⟨Fintype.card V, hidStep⟩

/-! ### 6. Executable Verified Examples (`decide` + `PGID_Horizon_sound`) -/

/-- Example 1: On `chain3Graph` (`0 → 1 → 2`) with single non-ancestral input `P(T, S) = Q({1, 2}, ∅)`,
    `PGID_Horizon` decides `true` for `Q({2}, {0, 1}) = Q[{S}]` and certifies identifiability! -/
theorem chain3_single_nonancestral_horizon_verified :
    PGID_Horizon chain3Graph {({1, 2}, ∅)} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) = true ∧
    PGIdentifiable chain3Graph {({1, 2}, ∅)} ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  have hdec : PGID_Horizon chain3Graph {({1, 2}, ∅)}
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) = true := by decide
  exact ⟨hdec, PGID_Horizon_sound (by decide) hdec⟩

/-- Example 2: On `chain3Graph` (`0 → 1 → 2`) with partial-scope inputs `{P(B), P_B(C)}`
    (skipping unobserved `A = 0` via horizon `H = {1, 2}`), `PGID_Horizon` decides `true`
    for `P(C) = Q({2}, ∅)` and certifies identifiability! -/
theorem chain3_multi_source_horizon_verified :
    PGID_Horizon chain3Graph {({1}, ∅), ({2}, {1})} ({2} : Finset (Fin 3)) ∅ = true ∧
    PGIdentifiable chain3Graph {({1}, ∅), ({2}, {1})} ({2} : Finset (Fin 3)) ∅ := by
  have hdec : PGID_Horizon chain3Graph {({1}, ∅), ({2}, {1})}
      ({2} : Finset (Fin 3)) ∅ = true := by decide
  exact ⟨hdec, PGID_Horizon_sound (by decide) hdec⟩

/-- 4-node confounded-mediator chain `0 → 1 → 2 → 3` with bidirected edge `2 ↔ 3`
    (`X = 0, A = 1, B = 2, Y = 3`, where mediator `B` is confounded with outcome `Y`). -/
def confMedGraph : SemiMarkovianGraph (Fin 4) Unit where
  dir x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)))
  uChild₁ _ := 2
  uChild₂ _ := 3
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen (fun x y : Fin 4 =>
          (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- Example 3: On the 4-node confounded-mediator chain `0 → 1 → 2 → 3, 2 ↔ 3` with inputs
    `{P(0, 1), P(1, 3)}` (where confounded mediator `2` is NEVER observed!), `PGID_Horizon`
    discovers horizon `H = {1, 3}`, decides `true` for `P_0(3) = Q({3}, {0})`, and certifies
    identifiability on ALL finite domains! -/
theorem confMed_horizon_verified :
    PGID_Horizon confMedGraph {({0, 1}, ∅), ({1, 3}, ∅)}
      ({3} : Finset (Fin 4)) ({0} : Finset (Fin 4)) = true ∧
    PGIdentifiable confMedGraph {({0, 1}, ∅), ({1, 3}, ∅)}
      ({3} : Finset (Fin 4)) ({0} : Finset (Fin 4)) := by
  have hdec : PGID_Horizon confMedGraph {({0, 1}, ∅), ({1, 3}, ∅)}
      ({3} : Finset (Fin 4)) ({0} : Finset (Fin 4)) = true := by decide
  exact ⟨hdec, PGID_Horizon_sound (by decide) hdec⟩

/-- Example 4: On `phaseGraph` (`0 → 1 → 2, 0 ↔ 2`) with `phaseInputs = {P(1,2), P(0,1), P_0(2)}`,
    `PGID_Horizon` decides `false` for `Q({2}, {0, 1}) = Q[{S}]`, matching the unrestricted-domain
    unidentifiability theorem `phase_unrestricted_unidentifiable`! -/
theorem phase_horizon_false_verified :
    PGID_Horizon phaseGraph phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) = false ∧
    ¬ PGIdentifiable phaseGraph phaseInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  ⟨by decide, phase_unrestricted_unidentifiable⟩

end PGIDHorizon
end Causality
