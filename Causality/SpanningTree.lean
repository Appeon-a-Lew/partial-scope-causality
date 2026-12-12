import Causality.Graph
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic

/-!
# Bidirected Spanning Trees, Bipartiteness, and Parity-Boundary Edge Subsets

This file provides three clean, self-contained combinatorial lemmas on the bidirected edges of a
semi-Markovian graph `G`:
1. `exists_minimal_connected`: every bidirected-connected edge set `E` on `S` contains a minimal
   connected subset `T ⊆ E` (a spanning tree of `S`).
2. `exists_bipartite_of_minimal_connected`: every minimal connected edge set `T` on `S` admits a
   proper 2-coloring `color : V → Bool` (used in Lemma `lem: eta index` of Kivva et al. 2022).
3. `exists_parity_path`: for any two vertices `x, y ∈ S` connected by `E`, there exists an edge
   subset `P ⊆ E` whose vertex degrees are odd precisely on `symmDiff {x} {y}` (used in both
   `lemma: valid model` and `lem: theta index` of Kivva et al. 2022 without path-list indexing!).
-/

namespace Causality
namespace SemiMarkovianGraph

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (G : SemiMarkovianGraph V U)

/-- Bidirected adjacency restricted to vertex set `S` and edge set `E`. -/
def edgeAdj (E : Finset U) (S : Finset V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ ∃ u ∈ E,
    (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a)

lemma edgeAdj_symm {E : Finset U} {S : Finset V} {a b : V} (h : G.edgeAdj E S a b) :
    G.edgeAdj E S b a := by
  rcases h with ⟨ha, hb, u, hu, h1 | h2⟩
  · exact ⟨hb, ha, u, hu, Or.inr h1⟩
  · exact ⟨hb, ha, u, hu, Or.inl h2⟩

lemma edgeAdj_mono {E₁ E₂ : Finset U} {S : Finset V} (hE : E₁ ⊆ E₂) {a b : V}
    (h : G.edgeAdj E₁ S a b) : G.edgeAdj E₂ S a b := by
  rcases h with ⟨ha, hb, u, hu, hconn⟩
  exact ⟨ha, hb, u, hE hu, hconn⟩

lemma edgeAdj_reflTransGen_symm {E : Finset U} {S : Finset V} {a b : V}
    (h : Relation.ReflTransGen (G.edgeAdj E S) a b) :
    Relation.ReflTransGen (G.edgeAdj E S) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih => exact Relation.ReflTransGen.head (G.edgeAdj_symm hcd) ih

/-- `S` is connected using bidirected edges in `E`. -/
def IsConnectedBy (E : Finset U) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (G.edgeAdj E S) x y

lemma isConnectedBy_uIn_of_isSingleCComp {S : Finset V} (hS : G.IsSingleCComp S) :
    G.IsConnectedBy (G.uIn S) S := by
  intro x hx y hy
  have hpath := (G.mem_ccompOf_iff.mp (hS.2 x hx y hy)).2
  refine Relation.ReflTransGen.mono ?_ x y hpath
  intro a b ⟨ha, hb, u, hconn⟩
  have hu : u ∈ G.uIn S := by
    simp only [uIn, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩
    · exact ⟨h1.symm ▸ hb, h2.symm ▸ ha⟩
  exact ⟨ha, hb, u, hu, hconn⟩

/-- Every connected edge set `E` on `S` contains a minimal connected subset `T ⊆ E` (spanning tree). -/
lemma exists_minimal_connected {E : Finset U} {S : Finset V} (hconn : G.IsConnectedBy E S) :
    ∃ T ⊆ E, G.IsConnectedBy T S ∧ ∀ u ∈ T, ¬ G.IsConnectedBy (T.erase u) S := by
  induction hn : E.card generalizing E with
  | zero =>
    have hE : E = ∅ := Finset.card_eq_zero.mp hn
    subst hE
    exact ⟨∅, Finset.Subset.rfl, hconn, fun u hu => by simp at hu⟩
  | succ n ih =>
    by_cases hmin : ∀ u ∈ E, ¬ G.IsConnectedBy (E.erase u) S
    · exact ⟨E, Finset.Subset.rfl, hconn, hmin⟩
    · push_neg at hmin
      rcases hmin with ⟨u, huE, hconn'⟩
      have hcard' : (E.erase u).card = n := by
        rw [Finset.card_erase_of_mem huE, hn]
        omega
      rcases ih hconn' hcard' with ⟨T, hTsub, hTconn, hTmin⟩
      exact ⟨T, Finset.Subset.trans hTsub (Finset.erase_subset u E), hTconn, hTmin⟩

/-- Helper: if a path in `T` connects `s₀` to `a`, and `e ∈ T` has endpoints `a` and `b`, then at least
    one of `a` or `b` is reachable from `s₀` in `T.erase e`. -/
private lemma reach_endpoint_without_edge {T : Finset U} {S : Finset V} {e : U} {s₀ x : V}
    (hpath : Relation.ReflTransGen (G.edgeAdj T S) s₀ x) :
    Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ x ∨
    Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ (G.uChild₁ e) ∨
    Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ (G.uChild₂ e) := by
  induction hpath with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail p q _ hpq ih =>
    rcases ih with hp | h1 | h2
    · rcases hpq with ⟨hpS, hqS, u, huT, hconn⟩
      by_cases hue : u = e
      · subst hue
        rcases hconn with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl (h1 ▸ hp))
        · exact Or.inr (Or.inr (h2 ▸ hp))
      · exact Or.inl (Relation.ReflTransGen.tail hp
          ⟨hpS, hqS, u, Finset.mem_erase.mpr ⟨hue, huT⟩, hconn⟩)
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)

/-- **Bipartite 2-Coloring of a Spanning Tree**:
    Every minimal connected set of bidirected edges `T` on a nonempty vertex set `S`
    admits a proper 2-coloring `color : V → Bool` with `color (uChild₁ u) ≠ color (uChild₂ u)`
    for all `u ∈ T`. -/
lemma exists_bipartite_of_minimal_connected {T : Finset U} {S : Finset V}
    (hS : S.Nonempty)
    (hT_sub : ∀ u ∈ T, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    (hconn : G.IsConnectedBy T S)
    (hmin : ∀ u ∈ T, ¬ G.IsConnectedBy (T.erase u) S) :
    ∃ color : V → Bool, ∀ u ∈ T, color (G.uChild₁ u) ≠ color (G.uChild₂ u) := by
  classical
  rcases hS with ⟨s₀, hs₀⟩
  let sep : V → Finset U := fun v =>
    T.filter (fun u => ¬ Relation.ReflTransGen (G.edgeAdj (T.erase u) S) s₀ v)
  refine ⟨fun v => decide ((sep v).card % 2 = 1), ?_⟩
  intro e heT
  set a := G.uChild₁ e
  set b := G.uChild₂ e
  have haS : a ∈ S := (hT_sub e heT).1
  have hbS : b ∈ S := (hT_sub e heT).2
  -- First, show ¬ (Reach (T.erase e) s₀ a ∧ Reach (T.erase e) s₀ b)
  have hnot_both : ¬ (Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ a ∧
                      Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ b) := by
    rintro ⟨ha_r, hb_r⟩
    have hab_r : Relation.ReflTransGen (G.edgeAdj (T.erase e) S) a b :=
      (G.edgeAdj_reflTransGen_symm ha_r).trans hb_r
    -- Then T.erase e is STILL connected on S, contradicting hmin!
    apply hmin e heT
    intro x hx y hy
    have hxy := hconn x hx y hy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      rcases hpq with ⟨hpS, hqS, u, huT, hconn_u⟩
      by_cases hue : u = e
      · subst hue
        rcases hconn_u with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (ih hpS).trans hab_r
        · exact (ih hpS).trans (G.edgeAdj_reflTransGen_symm hab_r)
      · exact Relation.ReflTransGen.tail (ih hpS)
          ⟨hpS, hqS, u, Finset.mem_erase.mpr ⟨hue, huT⟩, hconn_u⟩
  -- Second, at least one of a, b is reachable from s₀ in T.erase e
  have hor : Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ a ∨
             Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ b := by
    rcases G.reach_endpoint_without_edge (e := e) (hconn s₀ hs₀ a haS) with h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  -- Third, for any u ∈ T with u ≠ e, u ∈ sep a ↔ u ∈ sep b
  have hother : ∀ u ∈ T, u ≠ e → (u ∈ sep a ↔ u ∈ sep b) := by
    intro u huT hue
    simp only [sep, Finset.mem_filter, huT, true_and]
    have hab_u : G.edgeAdj (T.erase u) S a b :=
      ⟨haS, hbS, e, Finset.mem_erase.mpr ⟨hue.symm, heT⟩, Or.inl ⟨rfl, rfl⟩⟩
    constructor <;> intro hnot hreach
    · exact hnot (Relation.ReflTransGen.tail hreach (G.edgeAdj_symm hab_u))
    · exact hnot (Relation.ReflTransGen.tail hreach hab_u)
  -- Therefore sep a and sep b differ by inserting e!
  have hcard_diff : (sep a).card + 1 = (sep b).card ∨ (sep b).card + 1 = (sep a).card := by
    rcases hor with ha_r | hb_r
    · have hb_nr : ¬ Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ b :=
        fun hb_r => hnot_both ⟨ha_r, hb_r⟩
      have he_not_a : e ∉ sep a := by simp [sep, ha_r]
      have hsep_eq : sep b = insert e (sep a) := by
        ext u
        simp only [Finset.mem_insert]
        by_cases hue : u = e
        · subst hue; simp [sep, heT, hb_nr]
        · constructor
          · intro hu
            have huT : u ∈ T := (Finset.mem_filter.mp hu).1
            exact Or.inr ((hother u huT hue).mpr hu)
          · rintro (rfl | hu)
            · exact absurd rfl hue
            · have huT : u ∈ T := (Finset.mem_filter.mp hu).1
              exact (hother u huT hue).mp hu
      left
      rw [hsep_eq, Finset.card_insert_of_notMem he_not_a]
    · have ha_nr : ¬ Relation.ReflTransGen (G.edgeAdj (T.erase e) S) s₀ a :=
        fun ha_r => hnot_both ⟨ha_r, hb_r⟩
      have he_not_b : e ∉ sep b := by simp [sep, hb_r]
      have hsep_eq : sep a = insert e (sep b) := by
        ext u
        simp only [Finset.mem_insert]
        by_cases hue : u = e
        · subst hue; simp [sep, heT, ha_nr]
        · constructor
          · intro hu
            have huT : u ∈ T := (Finset.mem_filter.mp hu).1
            exact Or.inr ((hother u huT hue).mp hu)
          · rintro (rfl | hu)
            · exact absurd rfl hue
            · have huT : u ∈ T := (Finset.mem_filter.mp hu).1
              exact (hother u huT hue).mpr hu
      right
      rw [hsep_eq, Finset.card_insert_of_notMem he_not_b]
  intro heq
  have hiff : (sep a).card % 2 = 1 ↔ (sep b).card % 2 = 1 := by
    simpa [decide_eq_decide] using heq
  rcases hcard_diff with h | h <;> omega

/-! ### Parity-Boundary Edge Subsets (Symmetric-Difference Paths) -/

/-- Degree of vertex `v` in an edge subset `P : Finset U`. -/
def edgeDeg (P : Finset U) (v : V) : ℕ :=
  (P.filter (fun u => G.uHasChild u v)).card

lemma edgeDeg_empty (v : V) : G.edgeDeg ∅ v = 0 := by
  simp [edgeDeg]

lemma edgeDeg_symmDiff_singleton (P : Finset U) (u : U) (v : V) :
    G.edgeDeg (symmDiff P {u}) v % 2 =
      (G.edgeDeg P v + if G.uHasChild u v then 1 else 0) % 2 := by
  unfold edgeDeg
  by_cases huP : u ∈ P
  · have hsd : symmDiff P {u} = P.erase u := by
      ext e
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨heP, heu⟩ | ⟨rfl, hnotP⟩)
        · exact ⟨heu, heP⟩
        · exact absurd huP hnotP
      · rintro ⟨heu, heP⟩
        exact Or.inl ⟨heP, heu⟩
    rw [hsd]
    by_cases huv : G.uHasChild u v
    · have hfilt : (P.erase u).filter (fun e => G.uHasChild e v) =
          (P.filter (fun e => G.uHasChild e v)).erase u := by
        ext e; simp [and_assoc]
      have hu_in : u ∈ P.filter (fun e => G.uHasChild e v) :=
        Finset.mem_filter.mpr ⟨huP, huv⟩
      rw [hfilt, Finset.card_erase_of_mem hu_in, if_pos huv]
      have hpos : 0 < (P.filter (fun e => G.uHasChild e v)).card :=
        Finset.card_pos.mpr ⟨u, hu_in⟩
      omega
    · have hfilt : (P.erase u).filter (fun e => G.uHasChild e v) =
          P.filter (fun e => G.uHasChild e v) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, heP⟩, hev⟩; exact ⟨heP, hev⟩
        · rintro ⟨heP, hev⟩
          exact ⟨⟨fun h => huv (h ▸ hev), heP⟩, hev⟩
      rw [hfilt, if_neg huv, Nat.add_zero]
  · have hsd : symmDiff P {u} = insert u P := by
      ext e
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨heP, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr heP
        · exact Or.inl rfl
      · rintro (rfl | heP)
        · exact Or.inr ⟨rfl, huP⟩
        · exact Or.inl ⟨heP, fun h => huP (h ▸ heP)⟩
    rw [hsd]
    rw [Finset.filter_insert]
    by_cases huv : G.uHasChild u v
    · rw [if_pos huv, if_pos huv, Finset.card_insert_of_notMem (by simp [huP])]
    · rw [if_neg huv, if_neg huv, Nat.add_zero]

/-- **Parity-Boundary Path Lemma**:
    Whenever `x` and `y` are connected in `edgeAdj E S`, there exists a subset `P ⊆ E` whose
    vertex-degree parity is `1` at `x` and `y` (if `x ≠ y`), and `0` everywhere else! -/
lemma exists_parity_path {E : Finset U} {S : Finset V} {x y : V}
    (hpath : Relation.ReflTransGen (G.edgeAdj E S) x y) :
    ∃ P ⊆ E, ∀ v : V,
      G.edgeDeg P v % 2 = ((if v = x then 1 else 0) + (if v = y then 1 else 0)) % 2 := by
  induction hpath with
  | refl =>
    refine ⟨∅, Finset.empty_subset E, fun v => ?_⟩
    rw [G.edgeDeg_empty]
    by_cases hvx : v = x <;> simp [hvx]
  | @tail b c _ hbc ih =>
    rcases ih with ⟨P, hPE, hdeg⟩
    rcases hbc with ⟨_, _, u, huE, hconn⟩
    refine ⟨symmDiff P {u}, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_symmDiff, Finset.mem_singleton] at he
      rcases he with ⟨heP, _⟩ | ⟨rfl, _⟩
      · exact hPE heP
      · exact huE
    · intro v
      rw [G.edgeDeg_symmDiff_singleton]
      have hbc_ne : b ≠ c := by
        rcases hconn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact G.uChild_ne u
        · exact (G.uChild_ne u).symm
      have huv_iff : G.uHasChild u v ↔ (v = b ∨ v = c) := by
        unfold uHasChild
        rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
      have h_ind : (if G.uHasChild u v then 1 else 0) =
          (if v = b then 1 else 0) + (if v = c then 1 else 0) := by
        by_cases hvb : v = b
        · subst hvb
          have hvc : v ≠ c := hbc_ne
          rw [if_pos (huv_iff.mpr (Or.inl rfl)), if_pos rfl, if_neg hvc]
        · by_cases hvc : v = c
          · subst hvc
            rw [if_pos (huv_iff.mpr (Or.inr rfl)), if_neg hvb, if_pos rfl]
          · rw [if_neg (by rw [huv_iff]; tauto), if_neg hvb, if_neg hvc]
      rw [h_ind]
      have hmod := hdeg v
      omega

end SemiMarkovianGraph
end Causality
