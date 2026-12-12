import Causality.QFunction
import Causality.SpanningTree
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Kivva et al. (2022) Theorem 1 — Case 1 (C-Forest Construction under Positivity)

This file proves Theorem 1, Case 1 of Kivva, Mokhtarian, Etesami, and Kiyavash (UAI 2022),
"Revisiting the General Identifiability Problem":
Given a single c-component `S ⊆ V` and a family `𝒜` of subsets of `V` such that
1. `𝒜_sup := 𝒜.filter (fun A => S ⊆ A)` is nonempty, and
2. For every `A ∈ 𝒜_sup`, there exists an `S`-rooted c-forest `F` in `G` with `S ⊂ F.verts ⊆ A`,
then `Q[S]` is NOT g-identifiable from `(𝒜, G)` over `𝕄⁺(G)`.

Using a uniform non-dependent product domain `Val Idx := ZMod 4 × (Idx → ZMod 2)` for all variables
avoids dependent type casts completely and keeps compilation fast and clean.
-/

open scoped BigOperators

namespace Causality

section Case1

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def mod4To2 : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private lemma mod4To2_zero : mod4To2 0 = 0 := map_zero _
private lemma mod4To2_one : mod4To2 1 = 1 := map_one _
private lemma mod4To2_two : mod4To2 2 = 0 := by decide

private lemma zmod4_two_add_two : (2 : ZMod 4) + 2 = 0 := by decide
private lemma zmod4_zero_ne_two : (0 : ZMod 4) ≠ 2 := by decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide
private lemma zmod2_eq_zero_of_ne_one {b : ZMod 2} (h : b ≠ 1) : b = 0 := by
  fin_cases b
  · rfl
  · exact absurd rfl h
private lemma zmod2_eq_one_of_ne_zero {b : ZMod 2} (h : b ≠ 0) : b = 1 := by
  fin_cases b
  · exact absurd rfl h
  · rfl

private lemma bool_eq_of_ne {a b c : Bool} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma bernoulli_sub_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_sub_le_pow hx0 hx1 n
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * x * x := by positivity
    push_cast
    rw [pow_succ]
    linarith

private lemma bern_bound (m k : ℕ) (hm : 1 ≤ m) :
    let ε : ℝ := 1 / (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ k)
    ε * (4 : ℝ) ^ k < (1 - 3 * ε) ^ m := by
  intro ε
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hpos4 : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden_pos : (0 : ℝ) < 4 * ((m : ℝ) + 1) * (4 : ℝ) ^ k := by positivity
  have hε_pos : 0 < ε := div_pos one_pos hden_pos
  have h3ε_le : 3 * ε ≤ 1 := by
    dsimp only [ε]
    rw [show 3 * (1 / (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ k)) =
        3 / (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ k) by ring, div_le_one hden_pos]
    nlinarith
  have h1 : 1 - (m : ℝ) * (3 * ε) ≤ (1 - 3 * ε) ^ m :=
    bernoulli_sub_le_pow (by linarith) h3ε_le m
  have hε4 : ε * (4 : ℝ) ^ k = 1 / (4 * ((m : ℝ) + 1)) := by
    dsimp only [ε]
    field_simp [ne_of_gt hpos4]
  have h3mε : (m : ℝ) * (3 * ε) ≤ 3 / 4 := by
    dsimp only [ε]
    rw [show (m : ℝ) * (3 * (1 / (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ k))) =
        3 * (m : ℝ) / (4 * ((m : ℝ) + 1) * (4 : ℝ) ^ k) by ring]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  have hlt_quarter : 1 / (4 * ((m : ℝ) + 1)) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma nsmul_two_zmod4 (n : ℕ) :
    (n : ZMod 4) * 2 = if n % 2 = 1 then 2 else 0 := by
  have h : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [h]
  push_cast
  have h4 : (2 : ZMod 4) * ((n / 2 : ℕ) : ZMod 4) * 2 = 0 := by
    calc (2 : ZMod 4) * ((n / 2 : ℕ) : ZMod 4) * 2
        = ((2 : ZMod 4) * 2) * ((n / 2 : ℕ) : ZMod 4) := by ring
      _ = 0 * ((n / 2 : ℕ) : ZMod 4) := by
        have : (2 : ZMod 4) * 2 = 0 := by decide
        rw [this]
      _ = 0 := zero_mul _
  rw [add_mul, h4, zero_add]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
  interval_cases (n % 2) <;> simp

private lemma nat_cast_zmod2 (n : ℕ) :
    (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  have h : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  conv_lhs => rw [h]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
  interval_cases (n % 2) <;> simp

private lemma sum_zmod4_ite (a : ZMod 4) (ε : ℝ) :
    ∑ x : ZMod 4, (if x = a then (1 - 3 * ε : ℝ) else ε) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl]
  have hrest : ∑ x ∈ Finset.univ.erase a, (if x = a then (1 - 3 * ε : ℝ) else ε) =
      ∑ _x ∈ Finset.univ.erase a, ε :=
    Finset.sum_congr rfl (fun x hx => if_neg (Finset.mem_erase.mp hx).1)
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, ZMod.card 4]
  norm_num

private lemma exists_cross_confounder_of_cforest {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : S.Nonempty) (F : G.CForest S) (hssub : S ⊂ F.verts) :
    ∃ u₀ ∈ F.latEdges, ∃ s₀ ∈ S, ∃ t₀ ∈ F.verts \ S,
      (G.uChild₁ u₀ = s₀ ∧ G.uChild₂ u₀ = t₀) ∨ (G.uChild₁ u₀ = t₀ ∧ G.uChild₂ u₀ = s₀) := by
  have hdiff : (F.verts \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hssub.not_subset h)
  rcases hdiff with ⟨t_start, ht_start⟩
  rcases hS with ⟨s_end, hs_end⟩
  have ht_in : t_start ∈ F.verts := (Finset.mem_sdiff.mp ht_start).1
  have ht_notS : t_start ∉ S := (Finset.mem_sdiff.mp ht_start).2
  have hpath := F.bi_connected t_start ht_in s_end (F.R_sub hs_end)
  clear hssub
  induction hpath with
  | refl => exact absurd hs_end ht_notS
  | @tail a b _ hab ih =>
    by_cases haS : a ∈ S
    · exact ih haS
    · rcases hab with ⟨haV, _, u, huF, hconn⟩
      refine ⟨u, huF, b, hs_end, a, Finset.mem_sdiff.mpr ⟨haV, haS⟩, ?_⟩
      rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩

private lemma exists_parent_of_S_in_cforest {G : SemiMarkovianGraph V U} {S : Finset V}
    (F : G.CForest S) (hssub : S ⊂ F.verts) :
    ∃ t ∈ F.verts \ S, ∃ s ∈ S, F.dirEdge t s := by
  have hdiff : (F.verts \ S).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hssub.not_subset h)
  rcases G.exists_sink_of_nonempty hdiff with ⟨t, ht, htsink⟩
  rcases (F.nonroot_unique_child t ht).exists with ⟨s, hts⟩
  have hsV : s ∈ F.verts := (F.dir_sub t s hts).2.1
  have hdir : G.dir t s := (F.dir_sub t s hts).2.2
  have hsS : s ∈ S := by
    by_contra hsnotS
    exact htsink s (Finset.mem_sdiff.mpr ⟨hsV, hsnotS⟩) hdir
  exact ⟨t, ht, s, hsS, hts⟩

private lemma cforest_boundary_parity {G : SemiMarkovianGraph V U} {S : Finset V}
    (F : G.CForest S) (f : V → ZMod 2) (g : U → ZMod 2)
    (heq : ∀ v ∈ F.verts \ S,
      f v = (∑ w ∈ (F.verts \ S).filter (fun w => F.dirEdge w v), f w) +
            (∑ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), g u)) :
    (∑ w ∈ (F.verts \ S).filter (fun w => ∃ s ∈ S, F.dirEdge w s), f w) +
    (∑ u ∈ F.latEdges.filter (fun u => ¬ (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S) ∧
                                       (G.uChild₁ u ∈ S ∨ G.uChild₂ u ∈ S)), g u) = 0 := by
  classical
  let D := F.verts \ S
  have hsum_zero : ∑ v ∈ D, (f v +
      ((∑ w ∈ D.filter (fun w => F.dirEdge w v), f w) +
       (∑ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), g u))) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [← heq v hv, zmod2_add_self]
  simp_rw [← add_assoc, Finset.sum_add_distrib] at hsum_zero
  have hobs_swap : (∑ v ∈ D, ∑ w ∈ D.filter (fun w => F.dirEdge w v), f w) =
      ∑ w ∈ D.filter (fun w => ∃ v ∈ D, F.dirEdge w v), f w := by
    have h1 : (∑ v ∈ D, ∑ w ∈ D.filter (fun w => F.dirEdge w v), f w) =
        ∑ v ∈ D, ∑ w ∈ D, (if F.dirEdge w v then f w else 0) := by
      apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_filter]
    rw [h1, Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases hex : ∃ v ∈ D, F.dirEdge w v
    · rw [if_pos hex]
      rcases hex with ⟨v₀, hv₀D, hdir₀⟩
      rw [Finset.sum_eq_single v₀]
      · exact if_pos hdir₀
      · intro v _ hne
        rw [if_neg]; intro hdir
        exact hne ((F.nonroot_unique_child w hw).unique hdir hdir₀)
      · intro hv₀_not; exact absurd hv₀D hv₀_not
    · rw [if_neg hex]
      apply Finset.sum_eq_zero
      intro v hv; rw [if_neg]; intro hdir; exact hex ⟨v, hv, hdir⟩
  have hobs_cancel : (∑ w ∈ D, f w) + (∑ w ∈ D.filter (fun w => ∃ v ∈ D, F.dirEdge w v), f w) =
      ∑ w ∈ D.filter (fun w => ∃ s ∈ S, F.dirEdge w s), f w := by
    have hpart : ∀ w ∈ D, (∃ s ∈ S, F.dirEdge w s) ↔ ¬ (∃ v ∈ D, F.dirEdge w v) := by
      intro w hw
      rcases (F.nonroot_unique_child w hw) with ⟨y, hwy, huniq⟩
      have hyV : y ∈ F.verts := (F.dir_sub w y hwy).2.1
      constructor
      · rintro ⟨s, hsS, hws⟩ ⟨v, hvD, hwv⟩
        have h1 := huniq s hws; have h2 := huniq v hwv
        subst h1; subst h2; exact (Finset.mem_sdiff.mp hvD).2 hsS
      · intro hnotD
        by_cases hyS : y ∈ S
        · exact ⟨y, hyS, hwy⟩
        · exact absurd ⟨y, Finset.mem_sdiff.mpr ⟨hyV, hyS⟩, hwy⟩ hnotD
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    by_cases hD : ∃ v ∈ D, F.dirEdge w v
    · rw [if_pos hD, if_neg (by rw [hpart w hw]; exact not_not.mpr hD), zmod2_add_self]
    · rw [if_neg hD, if_pos ((hpart w hw).mpr hD), add_zero]
  have hlat_swap : (∑ v ∈ D, ∑ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), g u) =
      ∑ u ∈ F.latEdges.filter (fun u => ¬ (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S) ∧
                                         (G.uChild₁ u ∈ S ∨ G.uChild₂ u ∈ S)), g u := by
    have h1 : (∑ v ∈ D, ∑ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), g u) =
        ∑ v ∈ D, ∑ u ∈ F.latEdges, (if G.uHasChild u v then g u else 0) := by
      apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_filter]
    rw [h1, Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u hu
    have h12 := F.lat_sub u hu
    have hsum_u : (∑ v ∈ D, if G.uHasChild u v then g u else 0) =
        (if G.uChild₁ u ∈ D then g u else 0) + (if G.uChild₂ u ∈ D then g u else 0) := by
      have hpair : D.filter (fun v => G.uHasChild u v) =
          ({G.uChild₁ u, G.uChild₂ u} : Finset V).filter (fun v => v ∈ D) := by
        ext v
        simp only [Finset.mem_filter, SemiMarkovianGraph.uHasChild, Finset.mem_insert,
          Finset.mem_singleton, eq_comm]
        tauto
      rw [← Finset.sum_filter, hpair, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1D : G.uChild₁ u ∈ D <;> by_cases h2D : G.uChild₂ u ∈ D
      · simp [h1D, h2D, Finset.sum_pair (G.uChild_ne u)]
      · simp [h1D, h2D]
      · simp [h1D, h2D]
      · simp [h1D, h2D]
    rw [hsum_u]
    have h1_iff : G.uChild₁ u ∈ D ↔ G.uChild₁ u ∉ S := by simp [D, h12.1]
    have h2_iff : G.uChild₂ u ∈ D ↔ G.uChild₂ u ∉ S := by simp [D, h12.2]
    by_cases hs1 : G.uChild₁ u ∈ S <;> by_cases hs2 : G.uChild₂ u ∈ S <;>
      simp [h1_iff, h2_iff, hs1, hs2, zmod2_add_self]
  rw [hobs_swap, hobs_cancel, hlat_swap] at hsum_zero
  exact hsum_zero

/-- Uniform non-dependent domain `ZMod 4 × (Idx → ZMod 2)` for Case 1 models. -/
private abbrev Val (Idx : Type) := ZMod 4 × (Idx → ZMod 2)

private abbrev uniformDom (V Idx : Type) [Fintype Idx] [DecidableEq Idx] : ObsDomain V where
  Dom _ := Val Idx
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨(0, fun _ => 0)⟩

set_option maxHeartbeats 800000 in
/-- **Theorem 1, Case 1 (Kivva et al. 2022, Section 5 & Appendix B.3)**:
    If `S` is a single c-component, `𝒜_sup = {A ∈ 𝒜 | S ⊆ A}` is nonempty, and every `A ∈ 𝒜_sup`
    admits an `S`-rooted c-forest witness `F` with `S ⊂ F.verts ⊆ A`, then `Q[S]` is NOT
    g-identifiable from `(𝒜, G)` over `𝕄⁺(G)`. -/
theorem not_QGIdentifiable_of_cforests {G : SemiMarkovianGraph V U}
    {𝒜 : Finset (Finset V)} {S : Finset V}
    (hS : G.IsSingleCComp S)
    (hsup_ne : (𝒜.filter (fun A => S ⊆ A)).Nonempty)
    (hcf : ∀ A ∈ 𝒜.filter (fun A => S ⊆ A), G.HasCForestWitness S A) :
    ¬ QGIdentifiable G 𝒜 S := by
  classical
  intro hgid
  let 𝒜_sup := 𝒜.filter (fun A => S ⊆ A)
  let Idx := ↥𝒜_sup
  have hIdx_ne : Nonempty Idx := ⟨⟨hsup_ne.choose, hsup_ne.choose_spec⟩⟩
  let i₀ : Idx := Classical.arbitrary Idx
  let F : Idx → G.CForest S := fun i => (hcf i.1 i.2).choose
  have hF_ssub : ∀ i : Idx, S ⊂ (F i).verts := fun i => (hcf i.1 i.2).choose_spec.1
  have hF_sub : ∀ i : Idx, (F i).verts ⊆ i.1 := fun i => (hcf i.1 i.2).choose_spec.2
  let B : Idx → Finset V := fun i => (F i).verts
  let V' : Finset V := Finset.univ.biUnion B
  let T : Finset V := V' \ S
  -- Spanning tree U_S of G.uIn S on S, plus its bipartite 2-coloring
  obtain ⟨U_S, hUS_sub, hUS_conn, hUS_min⟩ :=
    G.exists_minimal_connected (G.isConnectedBy_uIn_of_isSingleCComp hS)
  have hUS_ends : ∀ u ∈ U_S, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := fun u hu =>
    (Finset.mem_filter.mp (hUS_sub hu)).2
  obtain ⟨color, hcolor⟩ :=
    G.exists_bipartite_of_minimal_connected hS.1 hUS_ends hUS_conn hUS_min
  -- Cross confounder u₀ ∈ (F i₀).latEdges connecting s₀ ∈ S and t₀ ∈ B i₀ \ S
  obtain ⟨u₀, hu₀_in, s₀, hs₀_S, t₀, ht₀_diff, hu₀_ends⟩ :=
    exists_cross_confounder_of_cforest hS.1 (F i₀) (hF_ssub i₀)
  have hu₀_not_US : u₀ ∉ U_S := by
    intro h
    have h12 := hUS_ends u₀ h
    have ht₀_notS : t₀ ∉ S := (Finset.mem_sdiff.mp ht₀_diff).2
    rcases hu₀_ends with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ht₀_notS (h2 ▸ h12.2)
    · exact ht₀_notS (h1 ▸ h12.1)
  have hu₀_has_s₀ : G.uHasChild u₀ s₀ := by
    unfold SemiMarkovianGraph.uHasChild
    rcases hu₀_ends with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  -- Distinguished parent t_node i ∈ B i \ S with child in S
  have ht_ex : ∀ i : Idx, ∃ t ∈ B i \ S, ∃ s ∈ S, (F i).dirEdge t s :=
    fun i => exists_parent_of_S_in_cforest (F i) (hF_ssub i)
  let t_node : Idx → V := fun i => (ht_ex i).choose
  have ht_node_diff : ∀ i : Idx, t_node i ∈ B i \ S := fun i => (ht_ex i).choose_spec.1
  have ht_node_child : ∀ i : Idx, ∃ s ∈ S, (F i).dirEdge (t_node i) s :=
    fun i => (ht_ex i).choose_spec.2
  -- Non-dependent uniform domain `Val Idx = ZMod 4 × (Idx → ZMod 2)` for ALL observed & latent vars!
  let D := uniformDom V Idx
  let cBit : ℝ := (1 / 2 : ℝ) ^ Fintype.card Idx
  have hcBit_pos : 0 < cBit := by positivity
  have hcBit_sum : ∑ _f : (Idx → ZMod 2), cBit = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2, nsmul_eq_mul]
    dsimp only [cBit]
    push_cast
    have hpow : ((2 : ℝ) ^ Fintype.card Idx) ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp [hpow]
  -- Clean cast-free accessors!
  let bitU (lat : U → Val Idx) (u : U) (i : Idx) : ZMod 2 :=
    if u = u₀ ∧ i = i₀ then mod4To2 (lat u).1 else (lat u).2 i
  let rhsT (i : Idx) (v : V) (obs : V → Val Idx) (lat : U → Val Idx) : ZMod 2 :=
    (∑ w ∈ (B i \ S).filter (fun w => (F i).dirEdge w v), (obs w).2 i) +
    (∑ u ∈ (F i).latEdges.filter (fun u => G.uHasChild u v), bitU lat u i)
  let indS (s : V) (obs : V → Val Idx) (lat : U → Val Idx) : Prop :=
    ∃ i : Idx,
      (∃ w ∈ B i \ S, (F i).dirEdge w s ∧
        ((w = t_node i ∧ (obs w).2 i = 0) ∨ (w ≠ t_node i ∧ (obs w).2 i = 1))) ∨
      (∃ u ∈ (F i).latEdges, G.uHasChild u s ∧
        ¬ (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S) ∧
        ¬ (u = u₀ ∧ i = i₀) ∧
        bitU lat u i = 1)
  let Mval (s : V) (lat : U → Val Idx) : ZMod 4 :=
    (if s = s₀ then (lat u₀).1 else 0) +
    ∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (lat u).1
  let ε : ℝ := 1 / (4 * ((S.card : ℝ) + 1) * (4 : ℝ) ^ U_S.card)
  have hε_pos : 0 < ε := by positivity
  have h3ε_lt : 3 * ε < 1 := by
    have h1 : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
    have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ U_S.card := one_le_pow₀ (by norm_num)
    have hden : (4 : ℝ) ≤ 4 * ((S.card : ℝ) + 1) * (4 : ℝ) ^ U_S.card := by nlinarith
    have hε_le : ε ≤ 1 / 4 := by
      dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  -- Conditional probability pV on `Val Idx = ZMod 4 × (Idx → ZMod 2)`
  let pV_S (v : V) (obs : V → Val Idx) (lat : U → Val Idx) : ℝ :=
    if indS v obs lat then (1 : ℝ) / 4
    else if (obs v).1 = Mval v lat then 1 - 3 * ε else ε
  let pV_fn (v : V) (obs : V → Val Idx) (lat : U → Val Idx) : ℝ :=
    if v ∈ S then pV_S v obs lat * cBit
    else if v ∈ T then
      ((1 : ℝ) / 4) * ∏ i : Idx,
        if v ∈ B i then (if (obs v).2 i = rhsT i v obs lat then 1 else 0) else (1 : ℝ) / 2
    else ((1 : ℝ) / 4) * cBit
  have hpVS_nonneg : ∀ v obs lat, 0 ≤ pV_S v obs lat := by
    intro v obs lat; dsimp only [pV_S]; split_ifs <;> linarith
  have hpVS_le_one : ∀ v obs lat, pV_S v obs lat ≤ 1 := by
    intro v obs lat; dsimp only [pV_S]; split_ifs <;> linarith
  have hpV_nonneg : ∀ v obs lat, 0 ≤ pV_fn v obs lat := by
    intro v obs lat; dsimp only [pV_fn]
    split_ifs
    · exact mul_nonneg (hpVS_nonneg v obs lat) (le_of_lt hcBit_pos)
    · exact mul_nonneg (by norm_num) (Finset.prod_nonneg (fun i _ => by split_ifs <;> norm_num))
    · positivity
  have hpV_local : ∀ v obs₁ obs₂ lat₁ lat₂,
      obs₁ v = obs₂ v →
      (∀ w, G.dir w v → obs₁ w = obs₂ w) →
      (∀ u, G.uHasChild u v → lat₁ u = lat₂ u) →
      pV_fn v obs₁ lat₁ = pV_fn v obs₂ lat₂ := by
    intro v obs₁ obs₂ lat₁ lat₂ hv hdir hlat
    dsimp only [pV_fn]
    split_ifs with hvS hvT
    · congr 1; dsimp only [pV_S]
      have hind : indS v obs₁ lat₁ ↔ indS v obs₂ lat₂ := by
        constructor <;> rintro ⟨i, (⟨w, hw, hdirF, hcond⟩ | ⟨u, hu, huch, h1, h2, hbit⟩)⟩
        · exact ⟨i, Or.inl ⟨w, hw, hdirF, by rwa [← hdir w ((F i).dir_sub w v hdirF).2.2]⟩⟩
        · exact ⟨i, Or.inr ⟨u, hu, huch, h1, h2, by
            have : bitU lat₁ u i = bitU lat₂ u i := by simp [bitU, hlat u huch]
            rwa [← this]⟩⟩
        · exact ⟨i, Or.inl ⟨w, hw, hdirF, by rwa [hdir w ((F i).dir_sub w v hdirF).2.2]⟩⟩
        · exact ⟨i, Or.inr ⟨u, hu, huch, h1, h2, by
            have : bitU lat₁ u i = bitU lat₂ u i := by simp [bitU, hlat u huch]
            rwa [this]⟩⟩
      have hM : Mval v lat₁ = Mval v lat₂ := by
        dsimp only [Mval]; congr 1
        · split_ifs with h0
          · subst h0; rw [hlat u₀ hu₀_has_s₀]
          · rfl
        · apply Finset.sum_congr rfl; intro u hu; rw [hlat u (Finset.mem_filter.mp hu).2]
      simp only [hind, hv, hM]
    · congr 1; apply Finset.prod_congr rfl; intro i _
      by_cases hvB : v ∈ B i
      · rw [if_pos hvB, if_pos hvB]
        have hrhs : rhsT i v obs₁ lat₁ = rhsT i v obs₂ lat₂ := by
          dsimp only [rhsT]; congr 1
          · apply Finset.sum_congr rfl; intro w hw
            rw [hdir w ((F i).dir_sub w v (Finset.mem_filter.mp hw).2).2.2]
          · apply Finset.sum_congr rfl; intro u hu
            simp [bitU, hlat u (Finset.mem_filter.mp hu).2]
        rw [hv, hrhs]
      · rw [if_neg hvB, if_neg hvB]
    · rfl
  have hpV_sum_one : ∀ v obs lat, ∑ val : Val Idx, pV_fn v (Function.update obs v val) lat = 1 := by
    intro v obs lat
    rw [Fintype.sum_prod_type]
    by_cases hvS : v ∈ S
    · have hind_upd : ∀ val : Val Idx, indS v (Function.update obs v val) lat ↔ indS v obs lat := by
        intro val
        constructor <;> rintro ⟨i, (⟨w, hw, hdirF, hcond⟩ | hlat')⟩
        · have hwv : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ ((F i).dir_sub w v hdirF).2.2))
          exact ⟨i, Or.inl ⟨w, hw, hdirF, by rwa [← Function.update_of_ne hwv val obs]⟩⟩
        · exact ⟨i, Or.inr hlat'⟩
        · have hwv : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ ((F i).dir_sub w v hdirF).2.2))
          exact ⟨i, Or.inl ⟨w, hw, hdirF, by rwa [Function.update_of_ne hwv val obs]⟩⟩
        · exact ⟨i, Or.inr hlat'⟩
      have hterm : ∀ (z : ZMod 4) (f : Idx → ZMod 2),
          pV_fn v (Function.update obs v (z, f)) lat =
          (if indS v obs lat then (1 : ℝ) / 4 else if z = Mval v lat then 1 - 3 * ε else ε) * cBit := by
        intro z f
        dsimp only [pV_fn]
        rw [if_pos hvS]; dsimp only [pV_S]
        rw [if_congr (hind_upd (z, f)) rfl rfl, Function.update_self]
      simp_rw [hterm, ← Finset.mul_sum, hcBit_sum, mul_one]
      by_cases hi : indS v obs lat
      · simp [hi, ZMod.card 4]
      · simp only [if_neg hi]; exact sum_zmod4_ite (Mval v lat) ε
    · by_cases hvT : v ∈ T
      · have hrhs_upd : ∀ (i : Idx) (val : Val Idx),
            rhsT i v (Function.update obs v val) lat = rhsT i v obs lat := by
          intro i val; dsimp only [rhsT]; congr 1
          apply Finset.sum_congr rfl; intro w hw
          have hdirF := (Finset.mem_filter.mp hw).2
          have hwv : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ ((F i).dir_sub w v hdirF).2.2))
          rw [Function.update_of_ne hwv val obs]
        have hterm : ∀ (z : ZMod 4) (f : Idx → ZMod 2),
            pV_fn v (Function.update obs v (z, f)) lat =
            ((1 : ℝ) / 4) * ∏ i : Idx,
              if v ∈ B i then (if f i = rhsT i v obs lat then 1 else 0) else (1 : ℝ) / 2 := by
          intro z f
          dsimp only [pV_fn]
          rw [if_neg hvS, if_pos hvT]; congr 1; apply Finset.prod_congr rfl; intro i _
          by_cases hvB : v ∈ B i
          · rw [if_pos hvB, if_pos hvB, Function.update_self, hrhs_upd i (z, f)]
          · rw [if_neg hvB, if_neg hvB]
        simp_rw [hterm, ← Finset.mul_sum]
        have hsumf : (∑ f : (Idx → ZMod 2), ∏ i : Idx,
            if v ∈ B i then (if f i = rhsT i v obs lat then (1 : ℝ) else 0) else (1 : ℝ) / 2) = 1 := by
          rw [← Fintype.prod_sum (fun (i : Idx) (b : ZMod 2) =>
            if v ∈ B i then (if b = rhsT i v obs lat then (1 : ℝ) else 0) else (1 : ℝ) / 2)]
          apply Finset.prod_eq_one; intro i _
          by_cases hvB : v ∈ B i
          · simp [hvB]
          · simp [hvB, ZMod.card 2]
        simp only [hsumf, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card 4, nsmul_eq_mul]
        norm_num
      · have hterm : ∀ (z : ZMod 4) (f : Idx → ZMod 2),
            pV_fn v (Function.update obs v (z, f)) lat = ((1 : ℝ) / 4) * cBit := by
          intro z f; dsimp only [pV_fn]; rw [if_neg hvS, if_neg hvT]
        simp only [hterm, ← Finset.mul_sum, hcBit_sum, mul_one, Finset.sum_const,
          Finset.card_univ, ZMod.card 4, nsmul_eq_mul]
        norm_num
  -- Two distinguished realizations γ_r and γ_t of u₀
  let γ_r : Val Idx := (0, fun _ => 0)
  let γ_t : Val Idx := (2, fun _ => 0)
  have hγ_ne : γ_r ≠ γ_t := fun h => zmod4_zero_ne_two (congr_arg Prod.fst h)
  let d : ℝ := (Fintype.card (Val Idx) : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let delta_u₀ : Val Idx → ℝ := fun x =>
    if x = γ_r then 1 / (2 * d) else if x = γ_t then -(1 / (2 * d)) else 0
  have hdelta_sum : ∑ x : Val Idx, delta_u₀ x = 0 := by
    dsimp only [delta_u₀]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ_r), if_pos rfl]
    have ht_in : γ_t ∈ Finset.univ.erase γ_r := Finset.mem_erase.mpr ⟨hγ_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ ht_in, if_neg hγ_ne.symm, if_pos rfl]
    have hrest : ∑ x ∈ (Finset.univ.erase γ_r).erase γ_t,
        (if x = γ_r then 1 / (2 * d) else if x = γ_t then -(1 / (2 * d)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [if_neg (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
          if_neg (Finset.mem_erase.mp hx).1]
    rw [hrest]; ring
  let pU1 : U → Val Idx → ℝ := fun _ _ => 1 / d
  let pU2 : U → Val Idx → ℝ := fun u x => if u = u₀ then 1 / d + delta_u₀ x else 1 / d
  have hpU1_pos : ∀ u x, 0 < pU1 u x := fun _ _ => div_pos one_pos hd_pos
  have hpU2_pos : ∀ u x, 0 < pU2 u x := by
    intro u x; dsimp only [pU2, delta_u₀]
    split_ifs
    · exact add_pos (div_pos one_pos hd_pos) (div_pos one_pos (by linarith))
    · have hEq : 1 / d + -(1 / (2 * d)) = 1 / (2 * d) := by field_simp; ring
      rw [hEq]; exact div_pos one_pos (by linarith)
    · rw [add_zero]; exact div_pos one_pos hd_pos
    · exact div_pos one_pos hd_pos
  have hpU1_sum : ∀ u, ∑ x : Val Idx, pU1 u x = 1 := by
    intro u; dsimp only [pU1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hd_pos)
  have hpU2_sum : ∀ u, ∑ x : Val Idx, pU2 u x = 1 := by
    intro u
    by_cases hu : u = u₀
    · simp only [pU2, if_pos hu, Finset.sum_add_distrib, hdelta_sum, add_zero]
      exact hpU1_sum u
    · simp only [pU2, if_neg hu]; exact hpU1_sum u
  let M₁ : CausalModel G D :=
    { DomU := fun _ => Val Idx, finU := fun _ => inferInstance, decU := fun _ => inferInstance,
      nonemptyU := fun _ => ⟨(0, fun _ => 0)⟩,
      pU := pU1, pU_nonneg := fun u x => le_of_lt (hpU1_pos u x), pU_sum_one := hpU1_sum,
      pV := pV_fn, pV_nonneg := hpV_nonneg, pV_local := hpV_local, pV_sum_one := hpV_sum_one }
  let M₂ : CausalModel G D :=
    { DomU := fun _ => Val Idx, finU := fun _ => inferInstance, decU := fun _ => inferInstance,
      nonemptyU := fun _ => ⟨(0, fun _ => 0)⟩,
      pU := pU2, pU_nonneg := fun u x => le_of_lt (hpU2_pos u x), pU_sum_one := hpU2_sum,
      pV := pV_fn, pV_nonneg := hpV_nonneg, pV_local := hpV_local, pV_sum_one := hpV_sum_one }
  -- Lemma `lemma: valid model`: positivity of M₁ and M₂
  have hvalid : ∀ obs : V → Val Idx, ∃ lat : U → Val Idx, ∀ v : V, 0 < pV_fn v obs lat := by
    intro obs
    have hP_ex : ∀ (i : Idx) (x : V), x ∈ B i \ S →
        ∃ P ⊆ (F i).latEdges, ∀ v : V,
          G.edgeDeg P v % 2 = ((if v = x then 1 else 0) + (if v = s₀ then 1 else 0)) % 2 :=
      fun i x hx => G.exists_parity_path ((F i).bi_connected x (Finset.mem_sdiff.mp hx).1 s₀ ((F i).R_sub hs₀_S))
    let P_edge : ∀ (i : Idx) (x : V), x ∈ B i \ S → Finset U := fun i x hx => (hP_ex i x hx).choose
    have hP_sub : ∀ i x hx, P_edge i x hx ⊆ (F i).latEdges := fun i x hx => (hP_ex i x hx).choose_spec.1
    have hP_deg : ∀ i x hx v,
        G.edgeDeg (P_edge i x hx) v % 2 = ((if v = x then 1 else 0) + (if v = s₀ then 1 else 0)) % 2 :=
      fun i x hx => (hP_ex i x hx).choose_spec.2
    let diff (i : Idx) (x : V) : ZMod 2 :=
      (obs x).2 i - ∑ w ∈ (B i \ S).filter (fun w => (F i).dirEdge w x), (obs w).2 i
    let b_sol (i : Idx) (u : U) : ZMod 2 :=
      ∑ x ∈ (B i \ S).attach, if u ∈ P_edge i x.1 x.2 then diff i x.1 else 0
    let lat_wit : U → Val Idx := fun u =>
      (if b_sol i₀ u = 1 then (1 : ZMod 4) else 0, fun i => b_sol i u)
    have hbit_wit : ∀ u i, bitU lat_wit u i = b_sol i u := by
      intro u i; dsimp only [bitU, lat_wit]
      split_ifs with h hi
      · rw [h.2, hi, mod4To2_one]
      · rw [h.2, zmod2_eq_zero_of_ne_one hi, mod4To2_zero]
      · rfl
    refine ⟨lat_wit, fun v => ?_⟩
    dsimp only [pV_fn]
    by_cases hvS : v ∈ S
    · rw [if_pos hvS]; apply mul_pos _ hcBit_pos; dsimp only [pV_S]; split_ifs <;> linarith
    · rw [if_neg hvS]
      by_cases hvT : v ∈ T
      · rw [if_pos hvT]; apply mul_pos (by norm_num)
        apply Finset.prod_pos; intro i _
        by_cases hvB : v ∈ B i
        · rw [if_pos hvB]
          have hv_diff : v ∈ B i \ S := Finset.mem_sdiff.mpr ⟨hvB, hvS⟩
          have heq_v : (obs v).2 i = rhsT i v obs lat_wit := by
            dsimp only [rhsT]
            have hlat_sum : ∑ u ∈ (F i).latEdges.filter (fun u => G.uHasChild u v),
                bitU lat_wit u i = diff i v := by
              simp_rw [hbit_wit]; dsimp only [b_sol]; rw [Finset.sum_comm]
              have hterm : ∀ x : ↥(B i \ S),
                  (∑ u ∈ (F i).latEdges.filter (fun u => G.uHasChild u v),
                    if u ∈ P_edge i x.1 x.2 then diff i x.1 else 0) =
                  if x.1 = v then diff i v else 0 := by
                intro x
                have hfilt : ((F i).latEdges.filter (fun u => G.uHasChild u v)).filter
                    (fun u => u ∈ P_edge i x.1 x.2) =
                    (P_edge i x.1 x.2).filter (fun u => G.uHasChild u v) := by
                  ext u; simp only [Finset.mem_filter]
                  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hP_sub i x.1 x.2 h.1, h.2⟩, h.1⟩⟩
                rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
                change (G.edgeDeg (P_edge i x.1 x.2) v : ZMod 2) * diff i x.1 = _
                rw [nat_cast_zmod2, hP_deg i x.1 x.2 v]
                have hvs0 : v ≠ s₀ := fun h => hvS (h ▸ hs₀_S)
                rw [if_neg hvs0, Nat.add_zero]
                by_cases hxv : x.1 = v
                · rw [if_pos hxv.symm, if_pos hxv]; simp [hxv]
                · rw [if_neg (Ne.symm hxv), if_neg hxv]; simp
              simp_rw [hterm]
              rw [Finset.sum_eq_single ⟨v, hv_diff⟩]
              · simp
              · intro x _ hne; rw [if_neg (fun h => hne (Subtype.ext h))]
              · intro h; exact absurd (Finset.mem_attach _ ⟨v, hv_diff⟩) h
            rw [hlat_sum]; dsimp only [diff]; ring
          rw [if_pos heq_v]; norm_num
        · rw [if_neg hvB]; norm_num
      · rw [if_neg hvT]; positivity
  have hpos1 : M₁.IsPositive := fun obs => by
    rcases hvalid obs with ⟨lat₀, hlat₀⟩
    change 0 < ∑ lat : U → Val Idx, (∏ v ∈ Finset.univ, pV_fn v obs lat) * (∏ u : U, pU1 u (lat u))
    exact Finset.sum_pos'
      (fun lat _ => mul_nonneg
        (Finset.prod_nonneg (fun v _ => hpV_nonneg v obs lat))
        (Finset.prod_nonneg (fun u _ => le_of_lt (hpU1_pos u (lat u)))))
      ⟨lat₀, Finset.mem_univ lat₀,
        mul_pos (Finset.prod_pos (fun v _ => hlat₀ v)) (Finset.prod_pos (fun u _ => hpU1_pos u (lat₀ u)))⟩
  have hpos2 : M₂.IsPositive := fun obs => by
    rcases hvalid obs with ⟨lat₀, hlat₀⟩
    change 0 < ∑ lat : U → Val Idx, (∏ v ∈ Finset.univ, pV_fn v obs lat) * (∏ u : U, pU2 u (lat u))
    exact Finset.sum_pos'
      (fun lat _ => mul_nonneg
        (Finset.prod_nonneg (fun v _ => hpV_nonneg v obs lat))
        (Finset.prod_nonneg (fun u _ => le_of_lt (hpU2_pos u (lat u)))))
      ⟨lat₀, Finset.mem_univ lat₀,
        mul_pos (Finset.prod_pos (fun v _ => hlat₀ v)) (Finset.prod_pos (fun u _ => hpU2_pos u (lat₀ u)))⟩
  -- Cast-free +2 involution on P ⊆ U_S!
  let setU0 (γ : Val Idx) (lat : U → Val Idx) : U → Val Idx := Function.update lat u₀ γ
  let shiftUS (P : Finset U) (lat : U → Val Idx) : U → Val Idx := fun u =>
    if u ∈ P then ((lat u).1 + 2, (lat u).2) else lat u
  have hshift_u0 : ∀ {P}, P ⊆ U_S → ∀ lat, shiftUS P lat u₀ = lat u₀ := fun {P} hPUS lat => by
    have hu0 : u₀ ∉ P := fun h => hu₀_not_US (hPUS h)
    dsimp only [shiftUS]; rw [if_neg hu0]
  have hshift_bitU : ∀ {P}, P ⊆ U_S → ∀ lat u i, bitU (shiftUS P lat) u i = bitU lat u i := by
    intro P hPUS lat u i
    dsimp only [bitU, shiftUS]
    split_ifs with h1 h2 h3
    · exact absurd (hPUS h2) (h1.1 ▸ hu₀_not_US)
    · rfl
    · rfl
    · rfl
  have hshift_inv : ∀ P lat, shiftUS P (shiftUS P lat) = lat := by
    intro P lat; funext u; dsimp only [shiftUS]
    split_ifs with h
    · ext
      · simp [add_assoc, zmod4_two_add_two]
      · rfl
    · rfl
  have hγ_bitU : ∀ lat u i, bitU (setU0 γ_r lat) u i = bitU (setU0 γ_t lat) u i := by
    intro lat u i; dsimp only [bitU, setU0]
    by_cases hu : u = u₀
    · subst hu; simp only [Function.update_self, true_and, γ_r, γ_t]
      split_ifs
      · rw [mod4To2_zero, mod4To2_two]
      · rfl
    · simp [Function.update_of_ne hu, hu]
  have hγ_indS : ∀ s obs lat, indS s obs (setU0 γ_r lat) ↔ indS s obs (setU0 γ_t lat) :=
    fun s obs lat => by simp only [indS, hγ_bitU]
  have hshift_indS : ∀ {P}, P ⊆ U_S → ∀ s obs lat, indS s obs (shiftUS P lat) ↔ indS s obs lat :=
    fun hPUS s obs lat => by simp only [indS, hshift_bitU hPUS]
  have hMval_shift : ∀ {s_t : V} {P : Finset U}, P ⊆ U_S →
      (∀ v : V, G.edgeDeg P v % 2 = ((if v = s₀ then 1 else 0) + (if v = s_t then 1 else 0)) % 2) →
      ∀ (lat : U → Val Idx) (s : V), s ≠ s_t →
        Mval s (shiftUS P (setU0 γ_t lat)) = Mval s (setU0 γ_r lat) := by
    intro s_t P hPUS hPdeg lat s hne
    dsimp only [Mval]
    rw [hshift_u0 hPUS]
    simp only [setU0, Function.update_self, γ_r, γ_t]
    have hsum_shift :
        (∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (shiftUS P (Function.update lat u₀ γ_t) u).1) =
        (∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (Function.update lat u₀ γ_r u).1) +
        (G.edgeDeg P s : ZMod 4) * 2 := by
      have hterm : ∀ u ∈ U_S.filter (fun u => G.uHasChild u s),
          (shiftUS P (Function.update lat u₀ γ_t) u).1 =
          (Function.update lat u₀ γ_r u).1 + (if u ∈ P then (2 : ZMod 4) else 0) := by
        intro u hu
        have hu_ne : u ≠ u₀ := fun h => hu₀_not_US (h ▸ (Finset.mem_filter.mp hu).1)
        dsimp only [shiftUS]
        split_ifs <;> simp [Function.update_of_ne hu_ne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      have hfilt : (U_S.filter (fun u => G.uHasChild u s)).filter (fun u => u ∈ P) =
          P.filter (fun u => G.uHasChild u s) := by
        ext u; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hPUS h.1, h.2⟩, h.1⟩⟩
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hsum_shift, nsmul_two_zmod4, hPdeg s, if_neg hne, Nat.add_zero]
    by_cases hs0 : s = s₀
    · simp only [if_pos hs0, show (1 : ℕ) % 2 = 1 by rfl, ↓reduceIte]
      calc (2 : ZMod 4) + ((∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (Function.update lat u₀ γ_r u).1) + 2)
          = (∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (Function.update lat u₀ γ_r u).1) + (2 + 2) := by ring
        _ = 0 + ∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (Function.update lat u₀ γ_r u).1 := by
          rw [zmod4_two_add_two]; ring
    · simp only [if_neg hs0, show ¬ ((0 : ℕ) % 2 = 1) by decide, ↓reduceIte]; ring
  -- θ definition and Q difference identity
  let cU : ℝ := ∏ _u ∈ Finset.univ.erase u₀, (1 / d)
  have hcU_pos : 0 < cU := Finset.prod_pos (fun _ _ => div_pos one_pos hd_pos)
  let θ (A : Finset V) (γ : Val Idx) (obs : V → Val Idx) : ℝ :=
    ∑ lat ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ), (∏ v ∈ A, pV_fn v obs lat)
  have hQ_diff : ∀ (A : Finset V) (obs : V → Val Idx),
      M₂.Q A obs - M₁.Q A obs = (cU / (2 * d)) * (θ A γ_r obs - θ A γ_t obs) := by
    intro A obs
    unfold CausalModel.Q
    dsimp only [M₁, M₂]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ lat : U → Val Idx,
        (∏ v ∈ A, pV_fn v obs lat) * (∏ u : U, pU2 u (lat u)) -
        (∏ v ∈ A, pV_fn v obs lat) * (∏ u : U, pU1 u (lat u)) =
        cU * (delta_u₀ (lat u₀) * (∏ v ∈ A, pV_fn v obs lat)) := by
      intro lat
      have hprod2 : ∏ u : U, pU2 u (lat u) = (1 / d + delta_u₀ (lat u₀)) * cU := by
        rw [← Finset.mul_prod_erase Finset.univ (fun u => pU2 u (lat u)) (Finset.mem_univ u₀)]
        simp only [pU2, if_pos rfl]
        congr 1; apply Finset.prod_congr rfl; intro u hu; simp [(Finset.mem_erase.mp hu).1]
      have hprod1 : ∏ u : U, pU1 u (lat u) = (1 / d) * cU :=
        (Finset.mul_prod_erase Finset.univ (fun u => pU1 u (lat u)) (Finset.mem_univ u₀)).symm
      rw [hprod2, hprod1]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hpart : ∀ f : (U → Val Idx) → ℝ,
        ∑ lat : U → Val Idx, delta_u₀ (lat u₀) * f lat =
        (1 / (2 * d)) * (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_r), f lat -
                         ∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_t), f lat) := by
      intro f
      have hsplit : ∀ lat : U → Val Idx,
          delta_u₀ (lat u₀) * f lat =
          (if lat u₀ = γ_r then (1 / (2 * d)) * f lat else 0) +
          (if lat u₀ = γ_t then -(1 / (2 * d)) * f lat else 0) := by
        intro lat; dsimp only [delta_u₀]
        by_cases hr : lat u₀ = γ_r
        · rw [if_pos hr, if_pos hr, if_neg (hr ▸ hγ_ne)]; ring
        · by_cases ht : lat u₀ = γ_t
          · rw [if_neg hr, if_pos ht, if_neg hr, if_pos ht]; ring
          · rw [if_neg hr, if_neg ht, if_neg hr, if_neg ht]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, neg_mul,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hpart]; ring
  -- Fiber equality via +2 involution bijection
  have hfiber_eq : ∀ (A : Finset V) (obs : V → Val Idx) (s_t : V), s_t ∈ S →
      ∀ (P_pred : (U → Val Idx) → Prop) [DecidablePred P_pred],
      (∀ lat, P_pred lat → (s_t ∉ A ∨ indS s_t obs (setU0 γ_r lat))) →
      (∀ P lat, P ⊆ U_S → (P_pred (shiftUS P lat) ↔ P_pred lat)) →
      (∀ lat, P_pred (setU0 γ_r lat) ↔ P_pred (setU0 γ_t lat)) →
      (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_r ∧ P_pred l), ∏ v ∈ A, pV_fn v obs lat) =
      (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_t ∧ P_pred l), ∏ v ∈ A, pV_fn v obs lat) := by
    intro A obs s_t hs_t P_pred _ hcond hP_shift hP_u0
    obtain ⟨P, hPUS, hPdeg⟩ := G.exists_parity_path (hUS_conn s₀ hs₀_S s_t hs_t)
    let bij (l : U → Val Idx) : U → Val Idx := shiftUS P (setU0 γ_t l)
    refine Finset.sum_bij (fun l _ => bij l) ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      refine ⟨by dsimp only [bij]; rw [hshift_u0 hPUS]; simp [setU0], ?_⟩
      dsimp only [bij]; rw [hP_shift P _ hPUS, ← hP_u0]
      have hl_r : setU0 γ_r l = l := by funext u; by_cases h : u = u₀ <;> simp [setU0, h, hl.1]
      rw [hl_r]; exact hl.2
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl₁ hl₂
      have h1 := congr_arg (shiftUS P) heq
      dsimp only [bij] at h1; rw [hshift_inv, hshift_inv] at h1
      funext u; by_cases hu : u = u₀
      · subst hu; rw [hl₁.1, hl₂.1]
      · have := congr_fun h1 u; simpa [setU0, Function.update_of_ne hu] using this
    · intro l' hl'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
      refine ⟨setU0 γ_r (shiftUS P l'), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [setU0], ?_⟩
        rw [hP_u0]
        have hset : setU0 γ_t (shiftUS P l') = shiftUS P l' := by
          funext u; by_cases hu : u = u₀
          · subst hu; rw [hshift_u0 hPUS]; simp [setU0, hl'.1]
          · simp [setU0, Function.update_of_ne hu]
        rw [hset, hP_shift P _ hPUS]; exact hl'.2
      · dsimp only [bij]
        have hset : setU0 γ_t (setU0 γ_r (shiftUS P l')) = shiftUS P l' := by
          funext u; by_cases hu : u = u₀
          · subst hu; rw [hshift_u0 hPUS]; simp [setU0, hl'.1]
          · simp [setU0, Function.update_of_ne hu]
        rw [hset, hshift_inv]
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have hl_r : setU0 γ_r l = l := by funext u; by_cases h : u = u₀ <;> simp [setU0, h, hl.1]
      apply Finset.prod_congr rfl; intro v hvA
      dsimp only [pV_fn, bij]
      by_cases hvS : v ∈ S
      · rw [if_pos hvS, if_pos hvS]; congr 1; dsimp only [pV_S]
        have hind_eq : indS v obs (shiftUS P (setU0 γ_t l)) ↔ indS v obs l := by
          rw [hshift_indS hPUS, ← hγ_indS, hl_r]
        by_cases hvs : v = s_t
        · subst hvs
          rcases hcond l hl.2 with hnotA | hind_t
          · exact absurd hvA hnotA
          · rw [hl_r] at hind_t; rw [if_pos hind_t, if_pos (hind_eq.mpr hind_t)]
        · rw [if_congr hind_eq rfl rfl]
          have hM := hMval_shift hPUS hPdeg l v hvs
          rw [hl_r] at hM; rw [hM]
      · rw [if_neg hvS, if_neg hvS]
        by_cases hvT : v ∈ T
        · rw [if_pos hvT, if_pos hvT]; congr 1; apply Finset.prod_congr rfl; intro i _
          by_cases hvB : v ∈ B i
          · rw [if_pos hvB, if_pos hvB]
            have hrhs_eq : rhsT i v obs (shiftUS P (setU0 γ_t l)) = rhsT i v obs l := by
              dsimp only [rhsT]; congr 1; apply Finset.sum_congr rfl; intro u _
              rw [hshift_bitU hPUS, ← hγ_bitU, hl_r]
            rw [hrhs_eq]
          · rw [if_neg hvB, if_neg hvB]
        · rw [if_neg hvT, if_neg hvT]
  -- Lemma `lem: theta index`: Q^{M_1}[A] = Q^{M_2}[A] for all A ∈ 𝒜
  have hQ_agree : ∀ A ∈ 𝒜, ∀ obs : V → Val Idx, M₁.Q A obs = M₂.Q A obs := by
    intro A hA obs
    suffices hθ : θ A γ_r obs = θ A γ_t obs by
      have h := hQ_diff A obs; rw [hθ, sub_self, mul_zero] at h; linarith
    by_cases hSA : S ⊆ A
    · let i : Idx := ⟨A, Finset.mem_filter.mpr ⟨hA, hSA⟩⟩
      have hex_ind : ∀ lat : U → Val Idx, (lat u₀ = γ_r ∨ lat u₀ = γ_t) →
          (∀ v ∈ B i \ S, (obs v).2 i = rhsT i v obs lat) → ∃ s ∈ S, indS s obs lat := by
        intro lat hu0_case hvalid_T
        by_contra hnone; push_neg at hnone
        have hpar := cforest_boundary_parity (F i) (fun w => (obs w).2 i) (fun u => bitU lat u i) hvalid_T
        have hobs_sum : ∑ w ∈ (B i \ S).filter (fun w => ∃ s ∈ S, (F i).dirEdge w s), (obs w).2 i = 1 := by
          have ht_mem : t_node i ∈ (B i \ S).filter (fun w => ∃ s ∈ S, (F i).dirEdge w s) :=
            Finset.mem_filter.mpr ⟨ht_node_diff i, ht_node_child i⟩
          rw [Finset.sum_eq_single (t_node i)]
          · rcases ht_node_child i with ⟨s, hsS, hts⟩
            by_contra hne1
            exact hnone s hsS ⟨i, Or.inl ⟨t_node i, ht_node_diff i, hts, Or.inl ⟨rfl, zmod2_eq_zero_of_ne_one hne1⟩⟩⟩
          · intro w hw hne
            rcases Finset.mem_filter.mp hw with ⟨hwD, s, hsS, hws⟩
            by_contra hne0
            exact hnone s hsS ⟨i, Or.inl ⟨w, hwD, hws, Or.inr ⟨hne, zmod2_eq_one_of_ne_zero hne0⟩⟩⟩
          · intro h; exact absurd ht_mem h
        have hlat_sum : ∑ u ∈ (F i).latEdges.filter
            (fun u => ¬ (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S) ∧ (G.uChild₁ u ∈ S ∨ G.uChild₂ u ∈ S)),
            bitU lat u i = 0 := by
          apply Finset.sum_eq_zero; intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huF, hnotboth, hor⟩
          by_cases hu0i : u = u₀ ∧ i = i₀
          · rcases hu0i with ⟨hu0, hi0⟩
            rcases hu0_case with hr | ht
            · simp [bitU, hu0, hi0, hr, γ_r, mod4To2_zero]
            · simp [bitU, hu0, hi0, ht, γ_t, mod4To2_two]
          · rcases hor with h1S | h2S
            · by_contra hne0
              exact hnone (G.uChild₁ u) h1S ⟨i, Or.inr ⟨u, huF, Or.inl rfl, hnotboth, hu0i, zmod2_eq_one_of_ne_zero hne0⟩⟩
            · by_contra hne0
              exact hnone (G.uChild₂ u) h2S ⟨i, Or.inr ⟨u, huF, Or.inr rfl, hnotboth, hu0i, zmod2_eq_one_of_ne_zero hne0⟩⟩
        rw [hobs_sum, hlat_sum, add_zero] at hpar
        exact zmod2_zero_ne_one hpar.symm
      let pickInd (lat : U → Val Idx) : Option V :=
        S.toList.find? (fun s => decide (indS s obs lat))
      have hpick_shift : ∀ {P}, P ⊆ U_S → ∀ lat, pickInd (shiftUS P lat) = pickInd lat := by
        intro P hPUS lat; dsimp only [pickInd]; congr 1; funext s; simp [hshift_indS hPUS]
      have hpick_u0 : ∀ lat, pickInd (setU0 γ_r lat) = pickInd (setU0 γ_t lat) := by
        intro lat; dsimp only [pickInd]; congr 1; funext s; simp [hγ_indS]
      have hsplit_θ : ∀ γ,
          θ A γ obs = ∑ opt : Option V,
            ∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ ∧ pickInd l = opt), ∏ v ∈ A, pV_fn v obs lat := by
        intro γ; dsimp only [θ]
        rw [← Finset.sum_fiberwise_of_maps_to (g := pickInd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro opt _; congr 1; ext l; simp [and_comm]
      rw [hsplit_θ γ_r, hsplit_θ γ_t]
      apply Finset.sum_congr rfl; intro opt _
      cases opt with
      | none =>
        have hzero : ∀ γ, (γ = γ_r ∨ γ = γ_t) →
            ∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ ∧ pickInd l = none), ∏ v ∈ A, pV_fn v obs lat = 0 := by
          intro γ hγ; apply Finset.sum_eq_zero; intro l hl
          rcases Finset.mem_filter.mp hl with ⟨_, hlu0, hlnone⟩
          have hnotind : ∀ s ∈ S, ¬ indS s obs l := by
            intro s hs hi
            have := List.find?_eq_none.mp hlnone s (Finset.mem_toList.mpr hs)
            simp [hi] at this
          have hbad : ∃ v ∈ B i \ S, (obs v).2 i ≠ rhsT i v obs l := by
            by_contra hall; push_neg at hall
            rcases hex_ind l (hlu0.symm ▸ hγ) hall with ⟨s, hsS, hi⟩
            exact hnotind s hsS hi
          rcases hbad with ⟨v, hvD, hne⟩
          have hvB := (Finset.mem_sdiff.mp hvD).1
          have hvS := (Finset.mem_sdiff.mp hvD).2
          have hvT : v ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvB⟩, hvS⟩
          apply Finset.prod_eq_zero (hF_sub i hvB)
          dsimp only [pV_fn]; rw [if_neg hvS, if_pos hvT]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hvB, if_neg hne]), mul_zero]
        rw [hzero γ_r (Or.inl rfl), hzero γ_t (Or.inr rfl)]
      | some s_t =>
        by_cases hs_t : s_t ∈ S
        · have hfilt_both : ∀ γ, (γ = γ_r ∨ γ = γ_t) →
              Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ pickInd l = some s_t) =
              Finset.univ.filter (fun l : U → Val Idx =>
                l u₀ = γ ∧ ((l u₀ = γ_r ∨ l u₀ = γ_t) ∧ pickInd l = some s_t)) := by
            intro γ hγ; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1.symm ▸ hγ, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
          rw [hfilt_both γ_r (Or.inl rfl), hfilt_both γ_t (Or.inr rfl)]
          apply hfiber_eq A obs s_t hs_t (fun l => (l u₀ = γ_r ∨ l u₀ = γ_t) ∧ pickInd l = some s_t)
          · rintro l ⟨hlu0, hl⟩; right
            have h1 : indS s_t obs l := by simpa using List.find?_some hl
            rcases hlu0 with hr | ht
            · have hl_r : setU0 γ_r l = l := by funext u; by_cases h : u = u₀ <;> simp [setU0, h, hr]
              rwa [hl_r]
            · have hl_t : setU0 γ_t l = l := by funext u; by_cases h : u = u₀ <;> simp [setU0, h, ht]
              rw [hγ_indS, hl_t]; exact h1
          · intro P l hPUS; rw [hshift_u0 hPUS, hpick_shift hPUS]
          · intro l; simp [setU0, hpick_u0]
        · have hemp : ∀ γ, Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ pickInd l = some s_t) = ∅ := by
            intro γ; rw [Finset.filter_eq_empty_iff]; intro l _ ⟨_, hsome⟩
            exact hs_t (Finset.mem_toList.mp (List.mem_of_find?_eq_some hsome))
          rw [hemp γ_r, hemp γ_t]
    · have hex : ∃ s_t ∈ S, s_t ∉ A := by by_contra h; push_neg at h; exact hSA h
      rcases hex with ⟨s_t, hs_t, hnotA⟩
      have hfilt_eq : ∀ γ, Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ) =
          Finset.univ.filter (fun l => l u₀ = γ ∧ True) := fun _ => by simp
      dsimp only [θ]; rw [hfilt_eq γ_r, hfilt_eq γ_t]
      exact hfiber_eq A obs s_t hs_t (fun _ => True)
        (fun _ _ => Or.inl hnotA) (fun _ _ _ => Iff.rfl) (fun _ => Iff.rfl)
  -- Lemma `lem: eta index`: θ S γ_r obs₀ > θ S γ_t obs₀
  let obs₀ : V → Val Idx := fun v => (0, fun i => if v = t_node i then 1 else 0)
  have hno_all_zero_t : ∀ lat : U → Val Idx, lat u₀ = γ_t → ∃ s ∈ S, Mval s lat ≠ 0 := by
    intro lat hlu0; by_contra hall; push_neg at hall
    let S₁ := S.filter (fun s => color s = color s₀)
    let S₂ := S.filter (fun s => color s ≠ color s₀)
    have hsum1 : ∑ s ∈ S₁, Mval s lat = 2 + ∑ u ∈ U_S, (lat u).1 := by
      dsimp only [Mval]; rw [Finset.sum_add_distrib]; congr 1
      · have hs0_S1 : s₀ ∈ S₁ := Finset.mem_filter.mpr ⟨hs₀_S, rfl⟩
        rw [Finset.sum_ite_eq' S₁ s₀, if_pos hs0_S1, hlu0]
      · have h1 : (∑ s ∈ S₁, ∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (lat u).1) =
            ∑ s ∈ S₁, ∑ u ∈ U_S, if G.uHasChild u s then (lat u).1 else 0 := by
          apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_filter]
        rw [h1, Finset.sum_comm]; apply Finset.sum_congr rfl; intro u hu
        have h12 := hUS_ends u hu; have hcol := hcolor u hu
        have hpair : S₁.filter (fun s => G.uHasChild u s) =
            ({G.uChild₁ u, G.uChild₂ u} : Finset V).filter (fun s => s ∈ S₁) := by
          ext s; constructor
          · intro h; rcases Finset.mem_filter.mp h with ⟨hs1, hch⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (hch.imp Eq.symm (fun h => Finset.mem_singleton.mpr h.symm)), hs1⟩
          · intro h; rcases Finset.mem_filter.mp h with ⟨hch, hs1⟩
            rcases Finset.mem_insert.mp hch with rfl | h2
            · exact Finset.mem_filter.mpr ⟨hs1, Or.inl rfl⟩
            · exact Finset.mem_filter.mpr ⟨hs1, Or.inr (Finset.mem_singleton.mp h2).symm⟩
        rw [← Finset.sum_filter, hpair, Finset.filter_insert, Finset.filter_singleton]
        by_cases hc1 : color (G.uChild₁ u) = color s₀
        · have h1m : G.uChild₁ u ∈ S₁ := Finset.mem_filter.mpr ⟨h12.1, hc1⟩
          have h2m : G.uChild₂ u ∉ S₁ := fun h => hcol (hc1.trans (Finset.mem_filter.mp h).2.symm)
          simp [h1m, h2m]
        · have h1m : G.uChild₁ u ∉ S₁ := fun h => hc1 (Finset.mem_filter.mp h).2
          have hc2 : color (G.uChild₂ u) = color s₀ := bool_eq_of_ne hcol hc1
          have h2m : G.uChild₂ u ∈ S₁ := Finset.mem_filter.mpr ⟨h12.2, hc2⟩
          simp [h1m, h2m]
    have hsum2 : ∑ s ∈ S₂, Mval s lat = ∑ u ∈ U_S, (lat u).1 := by
      dsimp only [Mval]; rw [Finset.sum_add_distrib]
      have hs0_S2 : s₀ ∉ S₂ := fun h => (Finset.mem_filter.mp h).2 rfl
      rw [Finset.sum_ite_eq' S₂ s₀, if_neg hs0_S2, zero_add]
      have h1 : (∑ s ∈ S₂, ∑ u ∈ U_S.filter (fun u => G.uHasChild u s), (lat u).1) =
          ∑ s ∈ S₂, ∑ u ∈ U_S, if G.uHasChild u s then (lat u).1 else 0 := by
        apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_filter]
      rw [h1, Finset.sum_comm]; apply Finset.sum_congr rfl; intro u hu
      have h12 := hUS_ends u hu; have hcol := hcolor u hu
      have hpair : S₂.filter (fun s => G.uHasChild u s) =
          ({G.uChild₁ u, G.uChild₂ u} : Finset V).filter (fun s => s ∈ S₂) := by
        ext s; constructor
        · intro h; rcases Finset.mem_filter.mp h with ⟨hs2, hch⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (hch.imp Eq.symm (fun h => Finset.mem_singleton.mpr h.symm)), hs2⟩
        · intro h; rcases Finset.mem_filter.mp h with ⟨hch, hs2⟩
          rcases Finset.mem_insert.mp hch with rfl | h2
          · exact Finset.mem_filter.mpr ⟨hs2, Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨hs2, Or.inr (Finset.mem_singleton.mp h2).symm⟩
      rw [← Finset.sum_filter, hpair, Finset.filter_insert, Finset.filter_singleton]
      by_cases hc1 : color (G.uChild₁ u) = color s₀
      · have h1m : G.uChild₁ u ∉ S₂ := by simp [S₂, hc1]
        have h2m : G.uChild₂ u ∈ S₂ := Finset.mem_filter.mpr ⟨h12.2, fun h => hcol (hc1.trans h.symm)⟩
        simp [h1m, h2m]
      · have h1m : G.uChild₁ u ∈ S₂ := Finset.mem_filter.mpr ⟨h12.1, hc1⟩
        have hc2 : color (G.uChild₂ u) = color s₀ := bool_eq_of_ne hcol hc1
        have h2m : G.uChild₂ u ∉ S₂ := by simp [S₂, hc2]
        simp [h1m, h2m]
    have hz1 : ∑ s ∈ S₁, Mval s lat = 0 := Finset.sum_eq_zero (fun s hs => hall s (Finset.mem_filter.mp hs).1)
    have hz2 : ∑ s ∈ S₂, Mval s lat = 0 := Finset.sum_eq_zero (fun s hs => hall s (Finset.mem_filter.mp hs).1)
    rw [hz1] at hsum1; rw [hz2] at hsum2; rw [← hsum2, add_zero] at hsum1
    exact zmod4_zero_ne_two hsum1
  -- Split θ S γ obs₀ by pickInd0
  let pickInd0 (lat : U → Val Idx) : Option V := S.toList.find? (fun s => decide (indS s obs₀ lat))
  have hpick0_shift : ∀ {P}, P ⊆ U_S → ∀ lat, pickInd0 (shiftUS P lat) = pickInd0 lat := by
    intro P hPUS lat; dsimp only [pickInd0]; congr 1; funext s; simp [hshift_indS hPUS]
  have hpick0_u0 : ∀ lat, pickInd0 (setU0 γ_r lat) = pickInd0 (setU0 γ_t lat) := by
    intro lat; dsimp only [pickInd0]; congr 1; funext s; simp [hγ_indS]
  have hsplit_η : ∀ γ,
      θ S γ obs₀ = ∑ opt : Option V,
        ∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ ∧ pickInd0 l = opt), ∏ v ∈ S, pV_fn v obs₀ lat := by
    intro γ; dsimp only [θ]
    rw [← Finset.sum_fiberwise_of_maps_to (g := pickInd0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro opt _; congr 1; ext l; simp [and_comm]
  have hsome_eq : ∀ s_t : V,
      (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_r ∧ pickInd0 l = some s_t), ∏ v ∈ S, pV_fn v obs₀ lat) =
      (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_t ∧ pickInd0 l = some s_t), ∏ v ∈ S, pV_fn v obs₀ lat) := by
    intro s_t
    by_cases hs_t : s_t ∈ S
    · have hfilt_both : ∀ γ, (γ = γ_r ∨ γ = γ_t) →
          Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ pickInd0 l = some s_t) =
          Finset.univ.filter (fun l : U → Val Idx =>
            l u₀ = γ ∧ ((l u₀ = γ_r ∨ l u₀ = γ_t) ∧ pickInd0 l = some s_t)) := by
        intro γ hγ; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1.symm ▸ hγ, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
      rw [hfilt_both γ_r (Or.inl rfl), hfilt_both γ_t (Or.inr rfl)]
      apply hfiber_eq S obs₀ s_t hs_t (fun l => (l u₀ = γ_r ∨ l u₀ = γ_t) ∧ pickInd0 l = some s_t)
      · rintro l ⟨hlu0, hl⟩; right
        have h1 : indS s_t obs₀ l := by simpa using List.find?_some hl
        rcases hlu0 with hr | ht
        · have hl_r : setU0 γ_r l = l := by funext u; by_cases h : u = u₀ <;> simp [setU0, h, hr]
          rwa [hl_r]
        · have hl_t : setU0 γ_t l = l := by funext u; by_cases h : u = u₀ <;> simp [setU0, h, ht]
          rw [hγ_indS, hl_t]; exact h1
      · intro P l hPUS; rw [hshift_u0 hPUS, hpick0_shift hPUS]
      · intro l; simp [setU0, hpick0_u0]
    · have hemp : ∀ γ, Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ pickInd0 l = some s_t) = ∅ := by
        intro γ; rw [Finset.filter_eq_empty_iff]; intro l _ ⟨_, hsome⟩
        exact hs_t (Finset.mem_toList.mp (List.mem_of_find?_eq_some hsome))
      rw [hemp γ_r, hemp γ_t]
  -- For `none` fiber: project onto `projBase l := fun u => (if u ∈ U_S ∨ u = u₀ then 0 else (l u).1, (l u).2)`!
  -- Notice `projBase l` fixes EVERYTHING except `(l u).1` for `u ∈ U_S` and `(l u₀).1`!
  let projBase (l : U → Val Idx) : U → Val Idx := fun u =>
    (if u ∈ U_S ∨ u = u₀ then 0 else (l u).1, (l u).2)
  have hfiber_card : ∀ (γ : Val Idx) (b : U → Val Idx),
      b u₀ = (0, γ.2) → (∀ u ∈ U_S, (b u).1 = 0) →
      (Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ projBase l = b)).card = 4 ^ U_S.card := by
    intro γ b hbu0 hbUS
    let e : {l : U → Val Idx // l u₀ = γ ∧ projBase l = b} ≃ (↥U_S → ZMod 4) :=
      { toFun := fun l u => (l.1 u.1).1
        invFun := fun f => ⟨fun u =>
          if u = u₀ then γ
          else if hu : u ∈ U_S then (f ⟨u, hu⟩, (b u).2)
          else b u,
          by simp,
          by funext u; dsimp only [projBase]
             by_cases hu0 : u = u₀
             · subst hu0; simp [hbu0]
             · by_cases huS : u ∈ U_S
               · simp [hu0, huS]; ext
                 · exact (hbUS u huS).symm
                 · rfl
               · simp [hu0, huS]⟩
        left_inv := by
          rintro ⟨l, hlu0, hpb⟩
          apply Subtype.ext; funext u
          by_cases hu0 : u = u₀
          · subst hu0; simp [hlu0]
          · by_cases huS : u ∈ U_S
            · simp only [if_neg hu0, dif_pos huS]
              have h2 := congr_arg Prod.snd (congr_fun hpb u)
              simp only [projBase] at h2
              exact Prod.ext rfl h2.symm
            · simp only [if_neg hu0, dif_neg huS]
              have hu := congr_fun hpb u
              have hnot : ¬ (u ∈ U_S ∨ u = u₀) := fun h => h.elim huS hu0
              simp only [projBase, if_neg hnot] at hu
              exact hu.symm
        right_inv := by
          intro f; funext ⟨u, hu⟩
          have hne : u ≠ u₀ := fun h => hu₀_not_US (h ▸ hu)
          simp [hne, hu] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card 4, Fintype.card_coe]
  -- Bernoulli bound
  have hbern : ε * (4 : ℝ) ^ U_S.card < (1 - 3 * ε) ^ S.card :=
    bern_bound S.card U_S.card (Finset.card_pos.mpr hS.1)
  -- Compare `none` fiber over `b : U → Val Idx`!
  have hnone_gt :
      (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_t ∧ pickInd0 l = none), ∏ v ∈ S, pV_fn v obs₀ lat) <
      (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_r ∧ pickInd0 l = none), ∏ v ∈ S, pV_fn v obs₀ lat) := by
    have hfactor_cBit : ∀ γ,
        (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ ∧ pickInd0 l = none), ∏ v ∈ S, pV_fn v obs₀ lat) =
        cBit ^ S.card * ∑ b : U → Val Idx,
          ∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ ∧ pickInd0 l = none ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ lat := by
      intro γ
      have hp : ∀ l, ∏ v ∈ S, pV_fn v obs₀ l = cBit ^ S.card * ∏ v ∈ S, pV_S v obs₀ l := by
        intro l
        have h1 : ∀ v ∈ S, pV_fn v obs₀ l = pV_S v obs₀ l * cBit := fun v hv => if_pos hv
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
      simp_rw [hp, ← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (g := projBase) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro b _; congr 1; ext l; simp [and_assoc]
    rw [hfactor_cBit γ_t, hfactor_cBit γ_r]
    apply mul_lt_mul_of_pos_left _ (pow_pos hcBit_pos _)
    -- Note: if projBase l₁ = projBase l₂ and l₁ u₀, l₂ u₀ ∈ {γ_r, γ_t}, then indS s obs₀ l₁ ↔ indS s obs₀ l₂!
    have hind_base : ∀ s l₁ l₂, (l₁ u₀ = γ_r ∨ l₁ u₀ = γ_t) → (l₂ u₀ = γ_r ∨ l₂ u₀ = γ_t) →
        projBase l₁ = projBase l₂ → (indS s obs₀ l₁ ↔ indS s obs₀ l₂) := by
      intro s l₁ l₂ h1 h2 hpb
      have hbit : ∀ u i, ¬ (u = u₀ ∧ i = i₀) → bitU l₁ u i = bitU l₂ u i := by
        intro u i hn0
        have h2u := congr_arg Prod.snd (congr_fun hpb u)
        simp only [projBase] at h2u
        simp [bitU, hn0, h2u]
      constructor <;> rintro ⟨i, hl | ⟨u, hu, huch, hns, hn0, hb⟩⟩
      · exact ⟨i, Or.inl hl⟩
      · exact ⟨i, Or.inr ⟨u, hu, huch, hns, hn0, (hbit u i hn0) ▸ hb⟩⟩
      · exact ⟨i, Or.inl hl⟩
      · exact ⟨i, Or.inr ⟨u, hu, huch, hns, hn0, (hbit u i hn0).symm ▸ hb⟩⟩
    let b₀ : U → Val Idx := fun _ => (0, fun _ => 0)
    have hb₀_none : pickInd0 b₀ = none := by
      rw [List.find?_eq_none]; intro s _; simp only [decide_eq_true_eq]
      rintro ⟨i, (⟨w, _, _, hcond⟩ | ⟨u, _, _, _, _, hb⟩)⟩
      · dsimp only [obs₀] at hcond
        rcases hcond with ⟨rfl, h0⟩ | ⟨hne, h1⟩
        · simp [zmod2_zero_ne_one.symm] at h0
        · simp [hne, zmod2_zero_ne_one] at h1
      · have h0 : bitU b₀ u i = 0 := by dsimp only [bitU, b₀]; split_ifs <;> simp [mod4To2_zero]
        rw [h0] at hb; exact zmod2_zero_ne_one hb
    have hcmp : ∀ b : U → Val Idx,
        (b u₀ = (0, γ_r.2) ∧ (∀ u ∈ U_S, (b u).1 = 0) ∧ pickInd0 b = none →
          (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_t ∧ pickInd0 l = none ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ lat) <
          (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_r ∧ pickInd0 l = none ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ lat)) ∧
        (¬ (b u₀ = (0, γ_r.2) ∧ (∀ u ∈ U_S, (b u).1 = 0) ∧ pickInd0 b = none) →
          (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_t ∧ pickInd0 l = none ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ lat) = 0 ∧
          (∑ lat ∈ Finset.univ.filter (fun l => l u₀ = γ_r ∧ pickInd0 l = none ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ lat) = 0) := by
      intro b
      have hpb_idem : b u₀ = (0, γ_r.2) → (∀ u ∈ U_S, (b u).1 = 0) → projBase b = b := by
        intro hbu0 hbUS; funext u; dsimp only [projBase]
        by_cases hu0 : u = u₀
        · subst hu0; rw [if_pos (Or.inr rfl), hbu0]
        · by_cases huS : u ∈ U_S
          · rw [if_pos (Or.inl huS)]; exact Prod.ext (hbUS u huS).symm rfl
          · rw [if_neg (fun h => h.elim huS hu0)]
      have hpb_b : ∀ l γ, (γ = γ_r ∨ γ = γ_t) → l u₀ = γ → projBase l = b →
          b u₀ = (0, γ_r.2) ∧ (∀ u ∈ U_S, (b u).1 = 0) ∧ pickInd0 l = pickInd0 b := by
        intro l γ hγ hlu0 hpb
        have hbu0 : b u₀ = (0, γ_r.2) := by
          have h1 := congr_fun hpb u₀
          dsimp only [projBase] at h1
          rw [if_pos (Or.inr rfl), hlu0] at h1
          rcases hγ with rfl | rfl <;> exact h1.symm
        have hbUS : ∀ u ∈ U_S, (b u).1 = 0 := by
          intro u hu
          have h1 := congr_arg Prod.fst (congr_fun hpb u)
          dsimp only [projBase] at h1
          rw [if_pos (Or.inl hu)] at h1
          exact h1.symm
        have hpk : pickInd0 l = pickInd0 b := by
          dsimp only [pickInd0]; congr 1; funext s
          have hiff := hind_base s l b (hlu0.symm ▸ hγ) (Or.inl hbu0)
            (hpb.trans (hpb_idem hbu0 hbUS).symm)
          exact decide_eq_decide.mpr hiff
        exact ⟨hbu0, hbUS, hpk⟩
      constructor
      · rintro ⟨hbu0, hbUS, hnone⟩
        have hfilt_eq : ∀ γ, (γ = γ_r ∨ γ = γ_t) →
            Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ pickInd0 l = none ∧ projBase l = b) =
            Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ projBase l = b) := by
          intro γ hγ; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨h1, (hpb_b l γ hγ h1 h3).2.2.trans hnone, h3⟩
        rw [hfilt_eq γ_t (Or.inr rfl), hfilt_eq γ_r (Or.inl rfl)]
        -- Lower bound on γ_r: single element `b` itself has l u₀ = γ_r, projBase b = b, Mval s b = 0!
        have hb_mem : b ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_r ∧ projBase l = b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbu0, hpb_idem hbu0 hbUS⟩
        have hb_val : ∏ v ∈ S, pV_S v obs₀ b = (1 - 3 * ε) ^ S.card := by
          have h1 : ∀ v ∈ S, pV_S v obs₀ b = 1 - 3 * ε := by
            intro v hv
            have hni : ¬ indS v obs₀ b := fun hi => by
              have hfd := List.find?_eq_none.mp hnone v (Finset.mem_toList.mpr hv)
              rw [decide_eq_true hi] at hfd; exact hfd rfl
            have hM0 : Mval v b = 0 := by
              dsimp only [Mval]
              have h0 : (b u₀).1 = 0 := by rw [hbu0]
              have hsum0 : ∑ u ∈ U_S.filter (fun u => G.uHasChild u v), (b u).1 = 0 :=
                Finset.sum_eq_zero (fun u hu => hbUS u (Finset.mem_filter.mp hu).1)
              rw [h0, hsum0]; split_ifs <;> simp only [add_zero]
            dsimp only [pV_S]; rw [if_neg hni, hM0]; dsimp only [obs₀]; rw [if_pos rfl]
          rw [Finset.prod_congr rfl h1, Finset.prod_const]
        have hlower : (1 - 3 * ε) ^ S.card ≤
            ∑ l ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_r ∧ projBase l = b),
              ∏ v ∈ S, pV_S v obs₀ l := by
          rw [← hb_val]
          exact Finset.single_le_sum (fun l _ => Finset.prod_nonneg (fun v _ => hpVS_nonneg v obs₀ l)) hb_mem
        -- Upper bound on γ_t: every term ≤ ε
        have hupper_term : ∀ l ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_t ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ l ≤ ε := by
          intro l hl
          rcases Finset.mem_filter.mp hl with ⟨_, hlu0, hpb⟩
          rcases hno_all_zero_t l hlu0 with ⟨s_bad, hs_bad, hM_ne⟩
          have hni : ¬ indS s_bad obs₀ l := fun hi => by
            have hp := (hpb_b l γ_t (Or.inr rfl) hlu0 hpb).2.2.trans hnone
            have hfd := List.find?_eq_none.mp hp s_bad (Finset.mem_toList.mpr hs_bad)
            rw [decide_eq_true hi] at hfd; exact hfd rfl
          have hbad_eq : pV_S s_bad obs₀ l = ε := by
            dsimp only [pV_S]; rw [if_neg hni]; dsimp only [obs₀]; rw [if_neg hM_ne.symm]
          rw [← Finset.mul_prod_erase S _ hs_bad, hbad_eq]
          have hrest_le : ∏ v ∈ S.erase s_bad, pV_S v obs₀ l ≤ 1 :=
            Finset.prod_le_one₀ (fun v _ => hpVS_nonneg v obs₀ l) (fun v _ => hpVS_le_one v obs₀ l)
          nlinarith
        have hupper : ∑ l ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_t ∧ projBase l = b),
            ∏ v ∈ S, pV_S v obs₀ l ≤ ε * (4 : ℝ) ^ U_S.card := by
          calc ∑ l ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_t ∧ projBase l = b),
                ∏ v ∈ S, pV_S v obs₀ l
              ≤ ∑ _l ∈ Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_t ∧ projBase l = b), ε :=
                Finset.sum_le_sum hupper_term
            _ = ((Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ_t ∧ projBase l = b)).card : ℝ) * ε := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ε * (4 : ℝ) ^ U_S.card := by
                rw [hfiber_card γ_t b (by exact hbu0) hbUS]; push_cast; ring
        linarith
      · intro hnot
        have hemp : ∀ γ, (γ = γ_r ∨ γ = γ_t) →
            Finset.univ.filter (fun l : U → Val Idx => l u₀ = γ ∧ pickInd0 l = none ∧ projBase l = b) = ∅ := by
          intro γ hγ; rw [Finset.filter_eq_empty_iff]; intro l _ ⟨h1, h2, h3⟩
          rcases hpb_b l γ hγ h1 h3 with ⟨hbu0, hbUS, hpk⟩
          exact hnot ⟨hbu0, hbUS, hpk.symm.trans h2⟩
        rw [hemp γ_t (Or.inr rfl), hemp γ_r (Or.inl rfl), Finset.sum_empty]
        exact ⟨rfl, rfl⟩
    apply Finset.sum_lt_sum
    · intro b _
      by_cases h : b u₀ = (0, γ_r.2) ∧ (∀ u ∈ U_S, (b u).1 = 0) ∧ pickInd0 b = none
      · exact le_of_lt ((hcmp b).1 h)
      · rcases (hcmp b).2 h with ⟨h1, h2⟩; rw [h1, h2]
    · exact ⟨b₀, Finset.mem_univ b₀, (hcmp b₀).1 ⟨rfl, fun _ _ => rfl, hb₀_none⟩⟩
  -- Combine fibers to contradict hgid!
  have hθ_lt : θ S γ_t obs₀ < θ S γ_r obs₀ := by
    rw [hsplit_η γ_t, hsplit_η γ_r]
    apply Finset.sum_lt_sum
    · intro opt _
      cases opt with
      | none => exact le_of_lt hnone_gt
      | some s_t => rw [hsome_eq s_t]
    · exact ⟨none, Finset.mem_univ none, hnone_gt⟩
  have heq_S := hgid D M₁ M₂ hpos1 hpos2 hQ_agree obs₀
  have hdiff_S := hQ_diff S obs₀
  rw [heq_S, sub_self] at hdiff_S
  have hpos_factor : 0 < cU / (2 * d) := div_pos hcU_pos (by linarith)
  nlinarith

end Case1
end Causality
