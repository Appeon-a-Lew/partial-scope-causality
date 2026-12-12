import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

/-!
# Semi-Markovian Causal Graphs

This file formalizes semi-Markovian causal graphs (acyclic directed mixed graphs where each
unobserved confounder `u : U` is a root with two distinct observed children `uChild₁ u, uChild₂ u : V`),
together with induced subgraphs, ancestral sets, c-components, topological orderings, and c-forests.
-/

namespace Causality

/-- A semi-Markovian causal graph over finite observed vertices `V` and unobserved confounders `U`. -/
structure SemiMarkovianGraph (V U : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] where
  /-- Directed edges between observed variables. -/
  dir : V → V → Prop
  /-- Decidability of directed edges. -/
  decDir : DecidableRel dir
  /-- First observed child of each latent confounder. -/
  uChild₁ : U → V
  /-- Second observed child of each latent confounder. -/
  uChild₂ : U → V
  /-- Each latent confounder connects two distinct observed variables. -/
  uChild_ne : ∀ u : U, uChild₁ u ≠ uChild₂ u
  /-- The directed edges form a DAG (no directed cycles). -/
  acyclic : ∀ v : V, ¬ Relation.TransGen dir v v

attribute [instance] SemiMarkovianGraph.decDir

namespace SemiMarkovianGraph

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable (G : SemiMarkovianGraph V U)

/-- `u` is an unobserved parent of `v`. -/
def uHasChild (u : U) (v : V) : Prop :=
  G.uChild₁ u = v ∨ G.uChild₂ u = v

instance : DecidableRel G.uHasChild := fun u v =>
  inferInstanceAs (Decidable (G.uChild₁ u = v ∨ G.uChild₂ u = v))

/-- Unobserved parents of `v` in `G`. -/
def uPa (v : V) : Finset U :=
  Finset.univ.filter (fun u => G.uHasChild u v)

/-- Observed parents of `v` in `G`. -/
def pa (v : V) : Finset V :=
  Finset.univ.filter (fun w => G.dir w v)

/-- Observed children of `v` in `G`. -/
def ch (v : V) : Finset V :=
  Finset.univ.filter (fun w => G.dir v w)

/-- Unobserved variables whose both children lie in `S`. -/
def uIn (S : Finset V) : Finset U :=
  Finset.univ.filter (fun u => G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)

/-- Directed adjacency restricted to `S`. -/
def dirIn (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ G.dir x y

instance (S : Finset V) : DecidableRel (G.dirIn S) := fun x y =>
  inferInstanceAs (Decidable (x ∈ S ∧ y ∈ S ∧ G.dir x y))

/-- Bidirected adjacency restricted to `S` (via an unobserved confounder with both children in `S`). -/
def biAdjIn (S : Finset V) (x y : V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∃ u : U,
    (G.uChild₁ u = x ∧ G.uChild₂ u = y) ∨ (G.uChild₁ u = y ∧ G.uChild₂ u = x)

instance (S : Finset V) : DecidableRel (G.biAdjIn S) := fun x y =>
  inferInstanceAs (Decidable (x ∈ S ∧ y ∈ S ∧ ∃ u : U,
    (G.uChild₁ u = x ∧ G.uChild₂ u = y) ∨ (G.uChild₁ u = y ∧ G.uChild₂ u = x)))

lemma biAdjIn_symm {S : Finset V} {x y : V} (h : G.biAdjIn S x y) : G.biAdjIn S y x := by
  rcases h with ⟨hx, hy, u, h1 | h2⟩
  · exact ⟨hy, hx, u, Or.inr h1⟩
  · exact ⟨hy, hx, u, Or.inl h2⟩

lemma dirIn_mono {S T : Finset V} (hST : S ⊆ T) {x y : V} (h : G.dirIn S x y) : G.dirIn T x y :=
  ⟨hST h.1, hST h.2.1, h.2.2⟩

lemma biAdjIn_mono {S T : Finset V} (hST : S ⊆ T) {x y : V} (h : G.biAdjIn S x y) : G.biAdjIn T x y :=
  ⟨hST h.1, hST h.2.1, h.2.2⟩

/-! ### Fixed-point iteration helpers for finite reachability -/

/-- One backward step along `dir` inside `S`. -/
def ancStep (S A : Finset V) : Finset V :=
  A ∪ S.filter (fun x => ∃ y ∈ A, G.dir x y)

/-- Ancestors of `Y ∩ S` inside the induced subgraph `G[S]`. -/
def ancIn (S Y : Finset V) : Finset V :=
  (G.ancStep S)^[Fintype.card V] (Y ∩ S)

lemma subset_ancStep (S A : Finset V) : A ⊆ G.ancStep S A :=
  Finset.subset_union_left

lemma ancStep_subset (S A : Finset V) (hA : A ⊆ S) : G.ancStep S A ⊆ S := by
  intro x hx
  simp only [ancStep, Finset.mem_union, Finset.mem_filter] at hx
  rcases hx with hx | ⟨hx, _⟩
  · exact hA hx
  · exact hx

lemma ancStep_mono (S : Finset V) {A B : Finset V} (h : A ⊆ B) :
    G.ancStep S A ⊆ G.ancStep S B := by
  intro x hx
  simp only [ancStep, Finset.mem_union, Finset.mem_filter] at hx ⊢
  rcases hx with hx | ⟨hxS, y, hy, hxy⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨hxS, y, h hy, hxy⟩

private lemma iterate_stabilizes {α : Type*} [Fintype α] [DecidableEq α]
    (f : Finset α → Finset α)
    (h_inc : ∀ A, A ⊆ f A)
    (h_mono : ∀ ⦃A B⦄, A ⊆ B → f A ⊆ f B)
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
  push_neg at hno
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

lemma ancStep_ancIn (S Y : Finset V) : G.ancStep S (G.ancIn S Y) = G.ancIn S Y :=
  iterate_stabilizes (G.ancStep S) (G.subset_ancStep S) (fun _ _ h => G.ancStep_mono S h) (Y ∩ S)

lemma ancIn_subset (S Y : Finset V) : G.ancIn S Y ⊆ S := by
  unfold ancIn
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.inter_subset_right
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact G.ancStep_subset S _ ih

lemma inter_subset_ancIn (S Y : Finset V) : Y ∩ S ⊆ G.ancIn S Y := by
  unfold ancIn
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (G.subset_ancStep S _)

lemma subset_ancIn {S Y : Finset V} (hYS : Y ⊆ S) : Y ⊆ G.ancIn S Y :=
  calc Y = Y ∩ S := (Finset.inter_eq_left.mpr hYS).symm
    _ ⊆ G.ancIn S Y := G.inter_subset_ancIn S Y

lemma ancIn_closed {S Y : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ G.ancIn S Y)
    (hdir : G.dir x y) : x ∈ G.ancIn S Y := by
  rw [← G.ancStep_ancIn S Y]
  simp only [ancStep, Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨hx, y, hy, hdir⟩

lemma mem_ancIn_iff {S Y : Finset V} {x : V} :
    x ∈ G.ancIn S Y ↔ ∃ y ∈ Y ∩ S, x ∈ S ∧ Relation.ReflTransGen (G.dirIn S) x y := by
  constructor
  · intro hx
    unfold ancIn at hx
    generalize Fintype.card V = n at hx
    induction n generalizing x with
    | zero =>
      exact ⟨x, hx, (Finset.mem_inter.mp hx).2, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hx
      simp only [ancStep, Finset.mem_union, Finset.mem_filter] at hx
      rcases hx with hx | ⟨hxS, z, hz, hxz⟩
      · exact ih hx
      · rcases ih hz with ⟨y, hy, hzS, hzy⟩
        exact ⟨y, hy, hxS, Relation.ReflTransGen.head ⟨hxS, hzS, hxz⟩ hzy⟩
  · rintro ⟨y, hy, hxS, hpath⟩
    refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
    · exact G.inter_subset_ancIn S Y hy
    · intro a b hab _ ih
      exact G.ancIn_closed hab.1 ih hab.2.2

/-- A subset `W ⊆ S` is ancestral in `G[S]` if no node in `S \ W` has a directed edge into `W`. -/
def IsAncestralIn (W S : Finset V) : Prop :=
  W ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ W, G.dir x y → x ∈ W

lemma ancIn_isAncestralIn (S Y : Finset V) : G.IsAncestralIn (G.ancIn S Y) S :=
  ⟨G.ancIn_subset S Y, fun _ hx _ hy hdir => G.ancIn_closed hx hy hdir⟩

lemma ancIn_eq_self_of_isAncestralIn {W S : Finset V} (h : G.IsAncestralIn W S) :
    G.ancIn S W = W := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases (G.mem_ancIn_iff).mp hx with ⟨y, hy, _, hpath⟩
    have hyW : y ∈ W := (Finset.mem_inter.mp hy).1
    refine Relation.ReflTransGen.head_induction_on hpath hyW ?_
    intro a b hab _ ih
    exact h.2 a hab.1 b ih hab.2.2
  · exact G.subset_ancIn h.1

lemma ancIn_mono_right (S : Finset V) {Y₁ Y₂ : Finset V} (h : Y₁ ⊆ Y₂) :
    G.ancIn S Y₁ ⊆ G.ancIn S Y₂ := by
  intro x hx
  rcases G.mem_ancIn_iff.mp hx with ⟨y, hy, hxS, hp⟩
  refine G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mp hy).1,
    (Finset.mem_inter.mp hy).2⟩, hxS, hp⟩

/-! ### C-components (confounded components) -/

/-- One step along bidirected edges inside `S`. -/
def ccompStep (S A : Finset V) : Finset V :=
  A ∪ S.filter (fun y => ∃ a ∈ A, G.biAdjIn S a y)

/-- The c-component of `x` in `G[S]` (empty if `x ∉ S`). -/
def ccompOf (S : Finset V) (x : V) : Finset V :=
  (G.ccompStep S)^[Fintype.card V] (if x ∈ S then {x} else ∅)

/-- The union of c-components in `G[S]` intersecting `C`. -/
def ccompOfSet (S C : Finset V) : Finset V :=
  (G.ccompStep S)^[Fintype.card V] (C ∩ S)

/-- The set of all c-components of `G[S]`. -/
def ccomps (S : Finset V) : Finset (Finset V) :=
  S.image (G.ccompOf S)

lemma subset_ccompStep (S A : Finset V) : A ⊆ G.ccompStep S A :=
  Finset.subset_union_left

lemma ccompStep_subset (S A : Finset V) (hA : A ⊆ S) : G.ccompStep S A ⊆ S := by
  intro x hx
  simp only [ccompStep, Finset.mem_union, Finset.mem_filter] at hx
  rcases hx with hx | ⟨hx, _⟩
  · exact hA hx
  · exact hx

lemma ccompStep_mono (S : Finset V) {A B : Finset V} (h : A ⊆ B) :
    G.ccompStep S A ⊆ G.ccompStep S B := by
  intro x hx
  simp only [ccompStep, Finset.mem_union, Finset.mem_filter] at hx ⊢
  rcases hx with hx | ⟨hxS, a, ha, hab⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨hxS, a, h ha, hab⟩

lemma ccompStep_ccompOf (S : Finset V) (x : V) :
    G.ccompStep S (G.ccompOf S x) = G.ccompOf S x :=
  iterate_stabilizes (G.ccompStep S) (G.subset_ccompStep S)
    (fun _ _ h => G.ccompStep_mono S h) _

lemma ccompStep_ccompOfSet (S C : Finset V) :
    G.ccompStep S (G.ccompOfSet S C) = G.ccompOfSet S C :=
  iterate_stabilizes (G.ccompStep S) (G.subset_ccompStep S)
    (fun _ _ h => G.ccompStep_mono S h) _

lemma ccompOf_subset (S : Finset V) (x : V) : G.ccompOf S x ⊆ S := by
  unfold ccompOf
  have h0 : (if x ∈ S then ({x} : Finset V) else ∅) ⊆ S := by
    split_ifs with hx
    · exact Finset.singleton_subset_iff.mpr hx
    · exact Finset.empty_subset _
  generalize Fintype.card V = n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact G.ccompStep_subset S _ ih

lemma ccompOfSet_subset (S C : Finset V) : G.ccompOfSet S C ⊆ S := by
  unfold ccompOfSet
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.inter_subset_right
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact G.ccompStep_subset S _ ih

lemma mem_ccompOf_self {S : Finset V} {x : V} (hx : x ∈ S) : x ∈ G.ccompOf S x := by
  unfold ccompOf
  have h0 : x ∈ (if x ∈ S then ({x} : Finset V) else ∅) := by simp [hx]
  generalize Fintype.card V = n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact G.subset_ccompStep S _ ih

lemma inter_subset_ccompOfSet (S C : Finset V) : C ∩ S ⊆ G.ccompOfSet S C := by
  unfold ccompOfSet
  generalize Fintype.card V = n
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (G.subset_ccompStep S _)

lemma subset_ccompOfSet {S C : Finset V} (hCS : C ⊆ S) : C ⊆ G.ccompOfSet S C :=
  calc C = C ∩ S := (Finset.inter_eq_left.mpr hCS).symm
    _ ⊆ G.ccompOfSet S C := G.inter_subset_ccompOfSet S C

lemma mem_ccompOf_iff {S : Finset V} {x y : V} :
    y ∈ G.ccompOf S x ↔ x ∈ S ∧ Relation.ReflTransGen (G.biAdjIn S) x y := by
  constructor
  · intro hy
    unfold ccompOf at hy
    generalize Fintype.card V = n at hy
    induction n generalizing y with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hy
      split_ifs at hy with hx
      · rw [Finset.mem_singleton] at hy
        subst hy
        exact ⟨hx, Relation.ReflTransGen.refl⟩
      · simp at hy
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hy
      simp only [ccompStep, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hy | ⟨_, a, ha, hay⟩
      · exact ih hy
      · rcases ih ha with ⟨hx, hxa⟩
        exact ⟨hx, Relation.ReflTransGen.tail hxa hay⟩
  · rintro ⟨hx, hpath⟩
    induction hpath with
    | refl => exact G.mem_ccompOf_self hx
    | @tail b c _ hbc ih =>
      rw [← G.ccompStep_ccompOf S x]
      simp only [ccompStep, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hbc.2.1, b, ih, hbc⟩

lemma mem_ccompOfSet_iff {S C : Finset V} {y : V} :
    y ∈ G.ccompOfSet S C ↔ ∃ x ∈ C ∩ S, Relation.ReflTransGen (G.biAdjIn S) x y := by
  constructor
  · intro hy
    unfold ccompOfSet at hy
    generalize Fintype.card V = n at hy
    induction n generalizing y with
    | zero => exact ⟨y, hy, Relation.ReflTransGen.refl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at hy
      simp only [ccompStep, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hy | ⟨_, a, ha, hay⟩
      · exact ih hy
      · rcases ih ha with ⟨x, hx, hxa⟩
        exact ⟨x, hx, Relation.ReflTransGen.tail hxa hay⟩
  · rintro ⟨x, hx, hpath⟩
    induction hpath with
    | refl => exact G.inter_subset_ccompOfSet S C hx
    | @tail b c _ hbc ih =>
      rw [← G.ccompStep_ccompOfSet S C]
      simp only [ccompStep, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hbc.2.1, b, ih, hbc⟩

lemma biAdjIn_reflTransGen_symm {S : Finset V} {x y : V}
    (h : Relation.ReflTransGen (G.biAdjIn S) x y) :
    Relation.ReflTransGen (G.biAdjIn S) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih => exact Relation.ReflTransGen.head (G.biAdjIn_symm hbc) ih

lemma ccompOf_eq_of_mem {S : Finset V} {x y : V} (hy : y ∈ G.ccompOf S x) :
    G.ccompOf S y = G.ccompOf S x := by
  rcases G.mem_ccompOf_iff.mp hy with ⟨hxS, hxy⟩
  have hyS : y ∈ S := G.ccompOf_subset S x hy
  ext z
  rw [G.mem_ccompOf_iff, G.mem_ccompOf_iff]
  constructor
  · rintro ⟨_, hyz⟩
    exact ⟨hxS, hxy.trans hyz⟩
  · rintro ⟨_, hxz⟩
    exact ⟨hyS, (G.biAdjIn_reflTransGen_symm hxy).trans hxz⟩

lemma ccompOf_disjoint_or_eq (S : Finset V) (x y : V) :
    G.ccompOf S x = G.ccompOf S y ∨ Disjoint (G.ccompOf S x) (G.ccompOf S y) := by
  by_cases h : ∃ z, z ∈ G.ccompOf S x ∧ z ∈ G.ccompOf S y
  · rcases h with ⟨z, hzx, hzy⟩
    left
    rw [← G.ccompOf_eq_of_mem hzx, G.ccompOf_eq_of_mem hzy]
  · right
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact h ⟨z, hzx, hzy⟩

lemma ccomp_no_cross_confounder {S : Finset V} {C : Finset V} (hC : C ∈ G.ccomps S)
    {u : U} {a b : V} (ha : a ∈ C) (hb : b ∈ S \ C) :
    ¬ ((G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a)) := by
  intro hconn
  simp only [ccomps, Finset.mem_image] at hC
  rcases hC with ⟨x, _, rfl⟩
  have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
  have hbC : b ∉ G.ccompOf S x := (Finset.mem_sdiff.mp hb).2
  have haS : a ∈ S := G.ccompOf_subset S x ha
  have hadj : G.biAdjIn S a b := ⟨haS, hbS, u, hconn⟩
  have hx : x ∈ S ∧ Relation.ReflTransGen (G.biAdjIn S) x a := G.mem_ccompOf_iff.mp ha
  have hb_in : b ∈ G.ccompOf S x := G.mem_ccompOf_iff.mpr ⟨hx.1, Relation.ReflTransGen.tail hx.2 hadj⟩
  exact hbC hb_in

/-- `S` is a single c-component if it is nonempty and connected via bidirected edges in `G[S]`. -/
def IsSingleCComp (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, y ∈ G.ccompOf S x

lemma ccompOfSet_eq_ccompOf_of_isSingleCComp {S T : Finset V} (hST : S ⊆ T)
    (hS : G.IsSingleCComp S) {x : V} (hx : x ∈ S) :
    G.ccompOfSet T S = G.ccompOf T x := by
  ext y
  rw [G.mem_ccompOfSet_iff, G.mem_ccompOf_iff]
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hzS : z ∈ S := (Finset.mem_inter.mp hz).1
    have hxz_S : Relation.ReflTransGen (G.biAdjIn S) x z := (G.mem_ccompOf_iff.mp (hS.2 x hx z hzS)).2
    have hxz_T : Relation.ReflTransGen (G.biAdjIn T) x z :=
      Relation.ReflTransGen.mono (fun _ _ hab => G.biAdjIn_mono hST hab) x z hxz_S
    exact ⟨hST hx, hxz_T.trans hzy⟩
  · rintro ⟨_, hxy⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, hST hx⟩, hxy⟩

lemma ccompOf_isSingleCComp {S : Finset V} {x : V} (hx : x ∈ S) :
    G.IsSingleCComp (G.ccompOf S x) := by
  refine ⟨⟨x, G.mem_ccompOf_self hx⟩, ?_⟩
  intro a ha b hb
  have ha_path := (G.mem_ccompOf_iff.mp ha).2
  have hb_path := (G.mem_ccompOf_iff.mp hb).2
  have hab_S : Relation.ReflTransGen (G.biAdjIn S) a b :=
    (G.biAdjIn_reflTransGen_symm ha_path).trans hb_path
  have hab_C : Relation.ReflTransGen (G.biAdjIn (G.ccompOf S x)) a b := by
    have hlift : ∀ p q, Relation.ReflTransGen (G.biAdjIn S) p q →
        p ∈ G.ccompOf S x → Relation.ReflTransGen (G.biAdjIn (G.ccompOf S x)) p q := by
      intro p q hpq hp
      induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | @tail u v hpu huv ih =>
        have hu : u ∈ G.ccompOf S x := by
          rcases G.mem_ccompOf_iff.mp hp with ⟨hxS, hxp⟩
          exact G.mem_ccompOf_iff.mpr ⟨hxS, hxp.trans hpu⟩
        have hv : v ∈ G.ccompOf S x := by
          rcases G.mem_ccompOf_iff.mp hu with ⟨hxS, hxu⟩
          exact G.mem_ccompOf_iff.mpr ⟨hxS, Relation.ReflTransGen.tail hxu huv⟩
        exact Relation.ReflTransGen.tail ih ⟨hu, hv, huv.2.2⟩
    exact hlift a b hab_S ha
  exact G.mem_ccompOf_iff.mpr ⟨ha, hab_C⟩

lemma ccomps_isSingleCComp {S C : Finset V} (hC : C ∈ G.ccomps S) : G.IsSingleCComp C := by
  simp only [ccomps, Finset.mem_image] at hC
  rcases hC with ⟨x, hx, rfl⟩
  exact G.ccompOf_isSingleCComp hx

lemma ccomps_subset {S C : Finset V} (hC : C ∈ G.ccomps S) : C ⊆ S := by
  simp only [ccomps, Finset.mem_image] at hC
  rcases hC with ⟨x, _, rfl⟩
  exact G.ccompOf_subset S x

lemma ccomps_biUnion (S : Finset V) : (G.ccomps S).biUnion id = S := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, ccomps, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨y, _, rfl⟩, hxC⟩
    exact G.ccompOf_subset S y hxC
  · intro hx
    exact ⟨G.ccompOf S x, ⟨x, hx, rfl⟩, G.mem_ccompOf_self hx⟩

lemma ccomps_pairwiseDisjoint (S : Finset V) :
    (G.ccomps S : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  simp only [Finset.mem_coe, ccomps, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨x₁, _, rfl⟩
  rcases hC₂ with ⟨x₂, _, rfl⟩
  rcases G.ccompOf_disjoint_or_eq S x₁ x₂ with heq | hdisj
  · exact absurd heq hne
  · exact hdisj

/-! ### Sinks and Topological Ordering in Finite DAGs -/

/-- Every nonempty finite set of vertices in a DAG has a sink (a vertex with no children in the set). -/
lemma exists_sink_of_nonempty {A : Finset V} (hA : A.Nonempty) :
    ∃ v ∈ A, ∀ w ∈ A, ¬ G.dir v w := by
  by_contra h
  push_neg at h
  classical
  let next : V → V := fun v =>
    if hv : v ∈ A then (h v hv).choose else v
  have hnext_mem : ∀ v ∈ A, next v ∈ A := by
    intro v hv
    simp only [next, dif_pos hv]
    exact (h v hv).choose_spec.1
  have hnext_dir : ∀ v ∈ A, G.dir v (next v) := by
    intro v hv
    simp only [next, dif_pos hv]
    exact (h v hv).choose_spec.2
  rcases hA with ⟨v₀, hv₀⟩
  have hiter_mem : ∀ n, next^[n] v₀ ∈ A := by
    intro n
    induction n with
    | zero => exact hv₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hnext_mem _ ih
  have hiter_path : ∀ a b, a < b → Relation.TransGen G.dir (next^[a] v₀) (next^[b] v₀) := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction k with
    | zero =>
      rw [Nat.add_zero, Function.iterate_succ_apply']
      exact Relation.TransGen.single (hnext_dir _ (hiter_mem a))
    | succ k ih =>
      have hstep : G.dir (next^[a + k + 1] v₀) (next^[a + (k + 1) + 1] v₀) := by
        have hidx : next^[a + (k + 1) + 1] v₀ = next (next^[a + k + 1] v₀) := by
          rw [show a + (k + 1) + 1 = (a + k + 1) + 1 by omega]
          exact Function.iterate_succ_apply' next (a + k + 1) v₀
        rw [hidx]
        exact hnext_dir _ (hiter_mem _)
      exact Relation.TransGen.tail (ih (by omega)) hstep
  have hnot_inj : ¬ Function.Injective (fun i : Fin (Fintype.card V + 1) => next^[i.val] v₀) := by
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
    omega
  unfold Function.Injective at hnot_inj
  push_neg at hnot_inj
  rcases hnot_inj with ⟨i, j, heq, hne⟩
  have hne_val : i.val ≠ j.val := fun h' => hne (Fin.ext h')
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · have hcyc := hiter_path i.val j.val hlt
    rw [heq] at hcyc
    exact G.acyclic _ hcyc
  · have hcyc := hiter_path j.val i.val hgt
    rw [heq] at hcyc
    exact G.acyclic _ hcyc

/-- Every finite subset `S` has a topological ordering list `L` (no duplicates, exact membership in `S`,
and every directed edge within `S` points strictly forward in `L`). -/
lemma exists_topo_list (S : Finset V) :
    ∃ L : List V, L.Nodup ∧ (∀ v, v ∈ L ↔ v ∈ S) ∧
      ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        G.dir L[i] L[j] → i < j := by
  induction hn : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp hn
    subst hS
    exact ⟨[], List.nodup_nil, by simp, fun i j hi _ _ => by simp at hi⟩
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases G.exists_sink_of_nonempty hne with ⟨v, hvS, hvsink⟩
    have hcard : (S.erase v).card = n := by
      rw [Finset.card_erase_of_mem hvS, hn]
      omega
    rcases ih (S.erase v) hcard with ⟨L', hnodup', hmem', hord'⟩
    refine ⟨L' ++ [v], ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup', List.nodup_singleton v, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb
      subst hab
      exact (Finset.notMem_erase _ S) ((hmem' _).mp ha)
    · intro x
      rw [List.mem_append, List.mem_singleton, hmem', Finset.mem_erase]
      constructor
      · rintro (⟨_, hxS⟩ | rfl)
        · exact hxS
        · exact hvS
      · intro hxS
        by_cases hxv : x = v
        · exact Or.inr hxv
        · exact Or.inl ⟨hxv, hxS⟩
    · intro i j hi hj hdir
      rw [List.length_append, List.length_singleton] at hi hj
      by_cases hi' : i < L'.length
      · by_cases hj' : j < L'.length
        · have h1 : (L' ++ [v])[i] = L'[i] := List.getElem_append_left hi'
          have h2 : (L' ++ [v])[j] = L'[j] := List.getElem_append_left hj'
          rw [h1, h2] at hdir
          exact hord' i j hi' hj' hdir
        · have hj_eq : j = L'.length := by omega
          omega
      · have hi_eq : i = L'.length := by omega
        have h1 : (L' ++ [v])[i] = v := by
          subst hi_eq
          simp
        rw [h1] at hdir
        by_cases hj' : j < L'.length
        · have h2 : (L' ++ [v])[j] = L'[j] := List.getElem_append_left hj'
          rw [h2] at hdir
          have hmem_j : L'[j] ∈ S := Finset.mem_of_mem_erase ((hmem' _).mp (List.getElem_mem hj'))
          exact absurd hdir (hvsink _ hmem_j)
        · have hj_eq : j = L'.length := by omega
          have h2 : (L' ++ [v])[j] = v := by
            subst hj_eq
            simp
          rw [h2] at hdir
          exact absurd (Relation.TransGen.single hdir) (G.acyclic v)

/-- Removing a single directed edge `(a, b)` from `G` produces a valid semi-Markovian graph. -/
def eraseDirEdge (a b : V) : SemiMarkovianGraph V U where
  dir x y := G.dir x y ∧ ¬ (x = a ∧ y = b)
  decDir x y := inferInstanceAs (Decidable (G.dir x y ∧ ¬ (x = a ∧ y = b)))
  uChild₁ := G.uChild₁
  uChild₂ := G.uChild₂
  uChild_ne := G.uChild_ne
  acyclic v h := G.acyclic v (by
    have hlift : ∀ x y, Relation.TransGen (fun p q => G.dir p q ∧ ¬ (p = a ∧ q = b)) x y →
        Relation.TransGen G.dir x y := by
      intro x y hxy
      induction hxy with
      | single h' => exact Relation.TransGen.single h'.1
      | tail _ h' ih => exact Relation.TransGen.tail ih h'.1
    exact hlift v v h)

/-- An `R`-rooted c-forest in `G` (Definition 2 of Kivva et al. 2022 / Shpitser & Pearl 2006). -/
structure CForest (R : Finset V) where
  /-- Observed vertex set `B` of the c-forest. -/
  verts : Finset V
  /-- Directed edges of the c-forest (a directed forest rooted at `R`). -/
  dirEdge : V → V → Prop
  /-- Decidability of c-forest directed edges. -/
  decDirEdge : DecidableRel dirEdge
  /-- Unobserved confounders (bidirected edges) of the c-forest. -/
  latEdges : Finset U
  /-- `R ⊆ verts`. -/
  R_sub : R ⊆ verts
  /-- Every directed edge of the c-forest belongs to `G[verts]`. -/
  dir_sub : ∀ x y, dirEdge x y → x ∈ verts ∧ y ∈ verts ∧ G.dir x y
  /-- Every unobserved confounder of the c-forest has both children in `verts`. -/
  lat_sub : ∀ u ∈ latEdges, G.uChild₁ u ∈ verts ∧ G.uChild₂ u ∈ verts
  /-- Roots have no outgoing directed edges in the c-forest. -/
  root_no_child : ∀ r ∈ R, ∀ y, ¬ dirEdge r y
  /-- Every non-root vertex has a unique directed child in the c-forest. -/
  nonroot_unique_child : ∀ x ∈ verts \ R, ∃! y, dirEdge x y
  /-- The bidirected edges in `latEdges` connect all vertices in `verts`. -/
  bi_connected : ∀ x ∈ verts, ∀ y ∈ verts,
    Relation.ReflTransGen (fun a b => a ∈ verts ∧ b ∈ verts ∧
      ∃ u ∈ latEdges, (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨
                      (G.uChild₁ u = b ∧ G.uChild₂ u = a)) x y

attribute [instance] CForest.decDirEdge

/-- A hedge `⟨F, F'⟩` rooted at `R` with `R ⊆ F'.verts ⊂ F.verts`: when `F' = R` is a single
c-component and `F` is an `R`-rooted c-forest with `R ⊂ F.verts ⊆ A`, this witnesses
non-identifiability of `Q[R]` from `G[A]`. -/
def HasCForestWitness (S A : Finset V) : Prop :=
  ∃ F : G.CForest S, S ⊂ F.verts ∧ F.verts ⊆ A

/-- Every non-empty subset `T ⊆ S` with `S ⊂ T`, `T = Anc_{G[T]}(S)`, and `T` a single c-component
contains an `S`-rooted c-forest over `T` (constructive extraction of the hedge witness when
`ID_Single` halts). -/
lemma exists_cforest_of_fixpoint {S T : Finset V} (hST : S ⊂ T)
    (hAnc : G.ancIn T S = T) (hSingle : G.IsSingleCComp T) :
    ∃ F : G.CForest S, F.verts = T := by
  classical
  -- For each x ∈ T \ S, x ∈ ancIn T S = T, so there is a directed path in G[T] from x to S;
  -- since x ∉ S, x has at least one directed child y ∈ T with G.dir x y.
  have hhas_child : ∀ x ∈ T \ S, ∃ y ∈ T, G.dir x y := by
    intro x hx
    have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hxAnc : x ∈ G.ancIn T S := hAnc.symm ▸ hxT
    rcases G.mem_ancIn_iff.mp hxAnc with ⟨y, hy, _, hpath⟩
    rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hxz, _⟩
    · exact absurd (Finset.mem_inter.mp hy).1 hxS
    · exact ⟨z, hxz.2.1, hxz.2.2⟩
  let chosenChild : ∀ x, x ∈ T \ S → V := fun x hx => (hhas_child x hx).choose
  let dirE : V → V → Prop := fun x y => ∃ hx : x ∈ T \ S, chosenChild x hx = y
  refine ⟨{
    verts := T
    dirEdge := dirE
    decDirEdge := fun x y => Classical.dec (dirE x y)
    latEdges := G.uIn T
    R_sub := hST.subset
    dir_sub := by
      intro x y ⟨hx, hy⟩
      subst hy
      exact ⟨(Finset.mem_sdiff.mp hx).1, (hhas_child x hx).choose_spec.1,
             (hhas_child x hx).choose_spec.2⟩
    lat_sub := by
      intro u hu
      simp only [uIn, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hu
    root_no_child := by
      intro r hr y ⟨hdiff, _⟩
      exact (Finset.mem_sdiff.mp hdiff).2 hr
    nonroot_unique_child := by
      intro x hx
      refine ⟨chosenChild x hx, ⟨hx, rfl⟩, ?_⟩
      rintro y ⟨_, rfl⟩
      rfl
    bi_connected := by
      intro x hx y hy
      have hpath := (G.mem_ccompOf_iff.mp (hSingle.2 x hx y hy)).2
      refine Relation.ReflTransGen.mono ?_ x y hpath
      intro a b hab
      rcases hab with ⟨haT, hbT, u, hconn⟩
      have huT : u ∈ G.uIn T := by
        simp only [uIn, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hconn with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm ▸ haT, h2.symm ▸ hbT⟩
        · exact ⟨h1.symm ▸ hbT, h2.symm ▸ haT⟩
      exact ⟨haT, hbT, u, huT, hconn⟩
  }, rfl⟩

end SemiMarkovianGraph

end Causality
