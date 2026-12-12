import Causality.TCGeneralTNGenInv
import Causality.FixedDomainGeneral
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Goal 2A Structural Obstructions & Binary Collider Twin (`TCGoal2AObstructions`)

This module formalizes three rigorous structural results governing the boundary between
`GeneralTNGenInv` / `EqGeneralTNGenInv` and `PGIdentifiable` (Goal 2A), plus the exact
binary refutation of the 4-parent collider `G_col4`:

## Headline Results

### Part 1: C-Component Preservation under `r2` and `NoCrossLatent` Rules (Route A Barrier)
Connecting directly to the bidirected-connectivity formalism of DeepMind `PaperLib/Statistics/Causal`:
1. **`noCrossLatent_not_split_bidirConn`:** If `C ⊆ S₁ ∪ S₂`, `Disjoint S₁ S₂`,
   `NoCrossLatent G S₁ S₂`, and `IsBidirConnected G C`, then `C ⊆ S₁ ∨ C ⊆ S₂`.
   Thus none of `r4`, `r3`, `hg`, or `tnHyperGenInv` can ever split a bidirected-connected set `C`.
2. **`r2_preserves_bidirConn`:** For ANY finite ADMG `G`, ANY `X ⊆ P` with `G.ancIn P X = P`,
   ANY bidirected-connected `C ⊆ P`, and ANY seed `C_seed`:
   letting `W := P \ X`, `K := latProjCCompOfSet G W X C_seed`, `P_K := latProjBlock G W K`,
   we have **`C ⊆ P_K ∨ Disjoint C P_K`**.
3. **`r2_singleDistrict_trivial`:** On any single-district ADMG (`IsBidirConnected G univ`),
   whenever `G.ancIn univ X = univ`, every `r2` output block is either `univ` or `∅`.

### Part 2: Graph Coboundary Saturation over `ℤ` & Characteristic-`p` Torsion-Freeness (Route B Barrier)
4. **`mem_graphCoboundarySpan_iff_comp_sum_zero`:** For ANY finite undirected graph `(V, E, u, v)`,
   `h : V → ℤ` lies in `Submodule.span ℤ {δ_{u e} - δ_{v e}}` iff `h` sums to `0` on every
   connected component of `(V, E)`.
5. **`graphCoboundarySpan_torsionFree`:** For ANY nonzero integer `n : ℤ`,
   `n • h ∈ graphCoboundarySpan V E u v ↔ h ∈ graphCoboundarySpan V E u v`.
   In particular, no `n · (full(T₁) - full(T₂))` multidegree-`1_E` pure-hypergraph identity can
   ever exhibit characteristic-`2` (or characteristic-`p`) torsion over `ℤ`.
6. **`zmod2_pow_injective`:** For every `k ≥ 1`, `x ↦ x ^ k` is injective on `ZMod 2`.

### Part 3: Binary Real Positive Twin Refuting `G_col4` at `d = 2`
7. **`gCol4_not_PGIdentifiableOn_binary`:** On the 5-node 4-parent collider `G_col4`
   (`B₀, B₁, B₂, B₃ → E`) with premises `{P_{B₀,B₁,B₂,B₃}(E), P_{B₀}(E), P_{B₁}(E), P_{B₂}(E), P_{B₃}(E)}`
   and target `P(E)`, an explicit strictly positive binary twin (`p = 3/4` vs `1/4` with shared
   mechanism `W(b) = 1/2 + (1/100) * (e₁(b) - 12 * e₃(b))`) refutes `PGIdentifiableOn G_col4 (fun _ => Bool)`.
-/

open scoped BigOperators Classical

namespace Causality
namespace TCGoal2AObstructions

open CausalModel GeneralizedQ PartialScope PGIDHorizon
open TransferCalculus FixedDomainGeneral

/-! ### Part 1: C-Component Preservation under `r2` and `NoCrossLatent` Rules -/

section BidirPreservation

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Direct bidirected adjacency between two vertices inside a subset `C : Finset V`. -/
def bidirAdjIn (G : SemiMarkovianGraph V U) (C : Finset V) (a b : V) : Prop :=
  a ∈ C ∧ b ∈ C ∧
  ∃ u : U, (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a)

/-- A vertex subset `C` is bidirected-connected in `G` if every pair of vertices in `C`
is connected by a chain of bidirected edges whose endpoints all lie in `C`. -/
def IsBidirConnected (G : SemiMarkovianGraph V U) (C : Finset V) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen (bidirAdjIn G C) a b

lemma bidirAdjIn_symm (G : SemiMarkovianGraph V U) {C : Finset V} {a b : V}
    (h : bidirAdjIn G C a b) : bidirAdjIn G C b a := by
  rcases h with ⟨ha, hb, u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨hb, ha, u, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨hb, ha, u, Or.inl ⟨h1, h2⟩⟩

/-- No `NoCrossLatent` disjoint bipartition `(S₁, S₂)` can ever split a bidirected-connected
subset `C ⊆ S₁ ∪ S₂`. -/
theorem noCrossLatent_not_split_bidirConn
    (G : SemiMarkovianGraph V U) {C S₁ S₂ : Finset V}
    (hC_sub : C ⊆ S₁ ∪ S₂)
    (hNCL : NoCrossLatent G S₁ S₂)
    (hConn : IsBidirConnected G C) :
    C ⊆ S₁ ∨ C ⊆ S₂ := by
  by_cases hne : C.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hne
    have hstep : ∀ a b, bidirAdjIn G C a b → (a ∈ S₁ → b ∈ S₁) ∧ (a ∈ S₂ → b ∈ S₂) := by
      intro a b hab
      rcases hab with ⟨_, hbC, u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · constructor
        · intro ha1
          rcases Finset.mem_union.mp (hC_sub hbC) with hb1 | hb2
          · exact hb1
          · exact False.elim (hNCL u ⟨⟨a, ha1, Or.inl h1⟩, ⟨b, hb2, Or.inr h2⟩⟩)
        · intro ha2
          rcases Finset.mem_union.mp (hC_sub hbC) with hb1 | hb2
          · exact False.elim (hNCL u ⟨⟨b, hb1, Or.inr h2⟩, ⟨a, ha2, Or.inl h1⟩⟩)
          · exact hb2
      · constructor
        · intro ha1
          rcases Finset.mem_union.mp (hC_sub hbC) with hb1 | hb2
          · exact hb1
          · exact False.elim (hNCL u ⟨⟨a, ha1, Or.inr h2⟩, ⟨b, hb2, Or.inl h1⟩⟩)
        · intro ha2
          rcases Finset.mem_union.mp (hC_sub hbC) with hb1 | hb2
          · exact False.elim (hNCL u ⟨⟨b, hb1, Or.inl h1⟩, ⟨a, ha2, Or.inr h2⟩⟩)
          · exact hb2
    rcases Finset.mem_union.mp (hC_sub hc₀) with h1 | h2
    · left
      intro x hx
      have hpath := hConn c₀ hc₀ x hx
      induction hpath with
      | refl => exact h1
      | @tail a b _ hab ih => exact (hstep a b hab).1 (ih hab.1)
    · right
      intro x hx
      have hpath := hConn c₀ hc₀ x hx
      induction hpath with
      | refl => exact h2
      | @tail a b _ hab ih => exact (hstep a b hab).2 (ih hab.1)
  · left
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Finset.empty_subset _

/-- Every directed path inside `G[P]` from `z` to `X` can be truncated at the first vertex in `X`,
producing `x ∈ X` with `reachVia G (P \ X) z x`. -/
lemma exists_reachVia_of_dirIn_path
    (G : SemiMarkovianGraph V U) {P X : Finset V} {z y : V}
    (hyX : y ∈ X)
    (hpath : Relation.ReflTransGen (G.dirIn P) z y) :
    ∃ x ∈ X, reachVia G (P \ X) z x := by
  refine Relation.ReflTransGen.head_induction_on hpath ?_ ?_
  · exact ⟨y, hyX, Relation.ReflTransGen.refl⟩
  · intro a b hab _ ih
    by_cases haX : a ∈ X
    · exact ⟨a, haX, Relation.ReflTransGen.refl⟩
    · obtain ⟨x, hxX, hbx⟩ := ih
      have haW : a ∈ P \ X := Finset.mem_sdiff.mpr ⟨hab.1, haX⟩
      exact ⟨x, hxX, Relation.ReflTransGen.head ⟨haW, hab.2.2⟩ hbx⟩

/-- Every `z ∈ G.ancIn P X` reaches some `x ∈ X` via `P \ X`. -/
lemma exists_reachVia_of_mem_ancIn
    (G : SemiMarkovianGraph V U) {P X : Finset V} {z : V}
    (hz : z ∈ G.ancIn P X) :
    ∃ x ∈ X, reachVia G (P \ X) z x := by
  obtain ⟨y, hy, _, hpath⟩ := (G.mem_ancIn_iff).mp hz
  exact exists_reachVia_of_dirIn_path G (Finset.mem_inter.mp hy).1 hpath

/-- If `z` reaches both `x₁, x₂ ∈ X` via `W := P \ X`, then `x₁` and `x₂` are connected in
`latProjBiIn G W X`. -/
lemma latProjBiIn_of_common_reachVia
    (G : SemiMarkovianGraph V U) {P X : Finset V} {z x₁ x₂ : V}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (h1 : reachVia G (P \ X) z x₁) (h2 : reachVia G (P \ X) z x₂) :
    Relation.ReflTransGen (latProjBiIn G (P \ X) X) x₁ x₂ := by
  by_cases heq : x₁ = x₂
  · subst heq; exact Relation.ReflTransGen.refl
  · have hzW : z ∈ P \ X := by
      rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨_, step, _⟩
      · rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨_, step, _⟩
        · exact absurd rfl heq
        · exact step.1
      · exact step.1
    exact Relation.ReflTransGen.single ⟨hx₁, hx₂, heq, Or.inl ⟨z, hzW, h1, h2⟩⟩

/-- If `a, b` share a bidirected edge in `G` and reach `x₁, x₂ ∈ X` via `W`, then `x₁` and `x₂`
are connected in `latProjBiIn G W X`. -/
lemma latProjBiIn_of_bidirAdj_reachVia
    (G : SemiMarkovianGraph V U) {W X C : Finset V} {a b x₁ x₂ : V}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    (hab : bidirAdjIn G C a b)
    (h1 : reachVia G W a x₁) (h2 : reachVia G W b x₂) :
    Relation.ReflTransGen (latProjBiIn G W X) x₁ x₂ := by
  by_cases heq : x₁ = x₂
  · subst heq; exact Relation.ReflTransGen.refl
  · rcases hab with ⟨_, _, u, ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩⟩
    · refine Relation.ReflTransGen.single ⟨hx₁, hx₂, heq, Or.inr ⟨u, Or.inl ⟨?_, ?_⟩⟩⟩
      · rwa [hu1]
      · rwa [hu2]
    · refine Relation.ReflTransGen.single ⟨hx₁, hx₂, heq, Or.inr ⟨u, Or.inr ⟨?_, ?_⟩⟩⟩
      · rwa [hu2]
      · rwa [hu1]

/-- **Main Route-A Structural Theorem (`r2` C-Component Preservation):**
For any finite ADMG `G`, any `X ⊆ P` with `G.ancIn P X = P`, any bidirected-connected `C ⊆ P`,
and any seed `C_seed : Finset V`, letting `W := P \ X`, `K := latProjCCompOfSet G W X C_seed`,
and `P_K := latProjBlock G W K`, the `r2` output block `P_K` either contains ALL of `C` or is
DISJOINT from `C`. In particular, `r2` can never split a bidirected-connected component. -/
theorem r2_preserves_bidirConn
    (G : SemiMarkovianGraph V U) {P X C C_seed : Finset V}
    (_hXP : X ⊆ P) (hanc : G.ancIn P X = P)
    (hCP : C ⊆ P) (hConn : IsBidirConnected G C) :
    let W := P \ X
    let K := latProjCCompOfSet G W X C_seed
    let P_K := latProjBlock G W K
    C ⊆ P_K ∨ Disjoint C P_K := by
  intro W K P_K
  -- First show any two `X`-targets reached from `C` via `W` lie in the same `latProjBiIn` component.
  have hSameComp : ∀ a ∈ C, ∀ b ∈ C, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      reachVia G W a x₁ → reachVia G W b x₂ →
      Relation.ReflTransGen (latProjBiIn G W X) x₁ x₂ := by
    intro a ha b hb x₁ hx₁ x₂ hx₂ hax₁ hbx₂
    have hpath := hConn a ha b hb
    induction hpath generalizing x₂ with
    | refl =>
      exact latProjBiIn_of_common_reachVia G hx₁ hx₂ hax₁ hbx₂
    | @tail y z h_ay hyz ih =>
      have hyP : y ∈ P := hCP hyz.1
      have hyAnc : y ∈ G.ancIn P X := hanc.symm ▸ hyP
      obtain ⟨x_y, hxyX, hyx⟩ := exists_reachVia_of_mem_ancIn G hyAnc
      have h1 := ih hyz.1 x_y hxyX hyx
      have h2 := latProjBiIn_of_bidirAdj_reachVia G hxyX hx₂ hyz hyx hbx₂
      exact h1.trans h2
  -- Helper: membership in `P_K = latProjBlock G W K` implies reaching some `k ∈ K` via `W`.
  have hMemPK : ∀ z ∈ P_K, ∃ k ∈ K, reachVia G W z k := by
    intro z hz
    dsimp only [P_K, latProjBlock] at hz
    simp only [Finset.mem_union, Finset.mem_filter] at hz
    rcases hz with hzK | ⟨_, k, hkK, hzk⟩
    · exact ⟨z, hzK, Relation.ReflTransGen.refl⟩
    · exact ⟨k, hkK, hzk⟩
  -- Helper: if `z ∈ P` reaches some `k ∈ K` via `W`, then `z ∈ P_K`.
  have hInPK : ∀ z ∈ P, ∀ k ∈ K, reachVia G W z k → z ∈ P_K := by
    intro z hzP k hkK hzk
    dsimp only [P_K, latProjBlock]
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hzX : z ∈ X
    · left
      have hzk_eq : z = k := by
        rcases Relation.ReflTransGen.cases_head hzk with rfl | ⟨_, step, _⟩
        · rfl
        · exact False.elim ((Finset.mem_sdiff.mp step.1).2 hzX)
      exact hzk_eq ▸ hkK
    · right
      exact ⟨Finset.mem_sdiff.mpr ⟨hzP, hzX⟩, k, hkK, hzk⟩
  by_cases hInt : ∃ c₀ ∈ C, c₀ ∈ P_K
  · left
    obtain ⟨c₀, hc₀C, hc₀PK⟩ := hInt
    obtain ⟨k₀, hk₀K, hc₀k₀⟩ := hMemPK c₀ hc₀PK
    have hk₀X : k₀ ∈ X := latProjCCompOfSet_subset G W X C_seed hk₀K
    obtain ⟨s₀, hs₀, hs₀k₀⟩ := (mem_latProjCCompOfSet_iff G).mp hk₀K
    intro z hzC
    have hzP : z ∈ P := hCP hzC
    obtain ⟨x_z, hxzX, hzx⟩ := exists_reachVia_of_mem_ancIn G (hanc.symm ▸ hzP)
    have hk₀xz := hSameComp c₀ hc₀C z hzC k₀ hk₀X x_z hxzX hc₀k₀ hzx
    have hxzK : x_z ∈ K := (mem_latProjCCompOfSet_iff G).mpr ⟨s₀, hs₀, hs₀k₀.trans hk₀xz⟩
    exact hInPK z hzP x_z hxzK hzx
  · right
    rw [Finset.disjoint_left]
    intro z hzC hzPK
    exact hInt ⟨z, hzC, hzPK⟩

/-- **Corollary (Single-District Triviality of `r2`):**
On any single bidirected-connected district `G` (`IsBidirConnected G Finset.univ`),
whenever `G.ancIn Finset.univ X = Finset.univ`, every `r2` output block is either
`Finset.univ` or `∅`. -/
theorem r2_singleDistrict_trivial
    (G : SemiMarkovianGraph V U) {X C_seed : Finset V}
    (hanc : G.ancIn Finset.univ X = Finset.univ)
    (hConn : IsBidirConnected G Finset.univ) :
    let W := Finset.univ \ X
    let K := latProjCCompOfSet G W X C_seed
    let P_K := latProjBlock G W K
    P_K = Finset.univ ∨ P_K = ∅ := by
  intro W K P_K
  have h := r2_preserves_bidirConn (C_seed := C_seed) G (Finset.subset_univ X) hanc (Finset.Subset.refl _) hConn
  rcases h with hsub | hdisj
  · left; exact Finset.eq_univ_of_forall (fun v => hsub (Finset.mem_univ v))
  · right
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact Finset.disjoint_left.mp hdisj (Finset.mem_univ v) hv

end BidirPreservation

/-! ### Part 2: Graph Coboundary Saturation over `ℤ` & Characteristic-`p` Torsion-Freeness -/

section CoboundaryTorsionFree

/-- Indicator vector `δ_a : V → ℤ`. -/
def deltaZ {V : Type*} [DecidableEq V] (a : V) : V → ℤ :=
  fun x => if x = a then 1 else 0

/-- Undirected edge adjacency induced by `(u, v : E → V)`. -/
def edgeAdj {V E : Type*} (u v : E → V) (a b : V) : Prop :=
  ∃ e : E, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)

/-- The `ℤ`-submodule of `V → ℤ` spanned by all graph edge differences `δ_{u e} - δ_{v e}`. -/
def graphCoboundarySpan (V E : Type*) [DecidableEq V] (u v : E → V) : Submodule ℤ (V → ℤ) :=
  Submodule.span ℤ (Set.range (fun e : E => deltaZ (u e) - deltaZ (v e)))

lemma edgeAdj_symm {V E : Type*} {u v : E → V} {a b : V} (h : edgeAdj u v a b) :
    edgeAdj u v b a := by
  rcases h with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inr ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inl ⟨h1, h2⟩⟩

lemma edgeConn_symm {V E : Type*} {u v : E → V} {a b : V}
    (h : Relation.ReflTransGen (edgeAdj u v) a b) :
    Relation.ReflTransGen (edgeAdj u v) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih => exact Relation.ReflTransGen.head (edgeAdj_symm hcd) ih

/-- If `a` and `b` are connected in `(V, E, u, v)`, then `δ_a - δ_b` lies in `graphCoboundarySpan`. -/
lemma delta_sub_mem_graphCoboundarySpan {V E : Type*} [DecidableEq V]
    {u v : E → V} {a b : V}
    (h : Relation.ReflTransGen (edgeAdj u v) a b) :
    deltaZ a - deltaZ b ∈ graphCoboundarySpan V E u v := by
  induction h with
  | refl =>
    rw [sub_self]; exact Submodule.zero_mem _
  | @tail c d _ hcd ih =>
    have hcd_mem : deltaZ c - deltaZ d ∈ graphCoboundarySpan V E u v := by
      rcases hcd with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [← h1, ← h2]
        exact Submodule.subset_span ⟨e, rfl⟩
      · rw [← h1, ← h2]
        have hneg : deltaZ (v e) - deltaZ (u e) = -(deltaZ (u e) - deltaZ (v e)) := by
          ext x; simp [Pi.sub_apply, Pi.neg_apply]
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨e, rfl⟩)
    have hsplit : deltaZ a - deltaZ d = (deltaZ a - deltaZ c) + (deltaZ c - deltaZ d) := by
      ext x; simp [Pi.sub_apply, Pi.add_apply]
    rw [hsplit]
    exact Submodule.add_mem _ ih hcd_mem

/-- The connected component of `r : V` in `(V, E, u, v)` as a `Finset V`. -/
noncomputable def graphComp {V E : Type*} [Fintype V] (u v : E → V) (r : V) : Finset V :=
  by classical exact Finset.univ.filter (fun x => Relation.ReflTransGen (edgeAdj u v) r x)

/-- **Exact Characterization of Graph Coboundaries over `ℤ`:**
A function `h : V → ℤ` lies in `Submodule.span ℤ {δ_{u e} - δ_{v e}}` iff its sum over every
connected component of `(V, E, u, v)` vanishes. -/
theorem mem_graphCoboundarySpan_iff_comp_sum_zero
    {V E : Type*} [Fintype V] [DecidableEq V] (u v : E → V) (h : V → ℤ) :
    h ∈ graphCoboundarySpan V E u v ↔ ∀ r : V, ∑ x ∈ graphComp u v r, h x = 0 := by
  constructor
  · intro hh r
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
    · rintro _ ⟨e, rfl⟩
      have heqv : (u e ∈ graphComp u v r) ↔ (v e ∈ graphComp u v r) := by
        simp only [graphComp, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hu; exact hu.tail ⟨e, Or.inl ⟨rfl, rfl⟩⟩
        · intro hv; exact hv.tail ⟨e, Or.inr ⟨rfl, rfl⟩⟩
      have hsum_delta : ∀ a : V, ∑ x ∈ graphComp u v r, deltaZ a x =
          if a ∈ graphComp u v r then 1 else 0 := by
        intro a
        simp only [deltaZ]
        rw [Finset.sum_ite_eq']
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum_delta, heqv, sub_self]
    · simp
    · intro x y _ _ hx hy
      simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro c x _ hx
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]
  · intro hzero
    -- Partition `V` into its connected components `comps = univ.image (graphComp u v)`.
    let comps : Finset (Finset V) := Finset.univ.image (graphComp u v)
    -- Every component `C ∈ comps` has `h|_C ∈ graphCoboundarySpan`.
    have hCompMem : ∀ C ∈ comps, (fun x => if x ∈ C then h x else 0) ∈ graphCoboundarySpan V E u v := by
      intro C hC
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC
      have hdecomp : (fun x => if x ∈ graphComp u v r then h x else 0) =
          ∑ y ∈ graphComp u v r, h y • (deltaZ y - deltaZ r) := by
        ext x
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, deltaZ]
        rw [Finset.sum_congr rfl (fun y _ => mul_sub (h y) (if x = y then 1 else 0) (if x = r then 1 else 0))]
        rw [Finset.sum_sub_distrib]
        have h1 : (∑ y ∈ graphComp u v r, h y * (if x = y then (1 : ℤ) else 0)) =
            if x ∈ graphComp u v r then h x else 0 := by
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq]
        have h2 : (∑ y ∈ graphComp u v r, h y * (if x = r then (1 : ℤ) else 0)) = 0 := by
          rw [← Finset.sum_mul, hzero r, zero_mul]
        rw [h1, h2, sub_zero]
      rw [hdecomp]
      refine Submodule.sum_mem _ (fun y hy => ?_)
      have hry : Relation.ReflTransGen (edgeAdj u v) r y :=
        (Finset.mem_filter.mp hy).2
      exact Submodule.smul_mem _ (h y) (delta_sub_mem_graphCoboundarySpan (edgeConn_symm hry))
    -- Distinct components are pairwise disjoint and cover `V`, so `h = ∑ C ∈ comps, h|_C`.
    have hSumAll : h = ∑ C ∈ comps, (fun x => if x ∈ C then h x else 0) := by
      ext x
      rw [Finset.sum_apply]
      have hxMem : graphComp u v x ∈ comps := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      have hxSelf : x ∈ graphComp u v x := by
        simp only [graphComp, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Relation.ReflTransGen.refl
      rw [Finset.sum_eq_single (graphComp u v x)]
      · simp [hxSelf]
      · intro C hC hne
        by_cases hxC : x ∈ C
        · exfalso
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hC
          have hrx : Relation.ReflTransGen (edgeAdj u v) r x := (Finset.mem_filter.mp hxC).2
          apply hne
          ext y
          simp only [graphComp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hry => (edgeConn_symm hrx).trans hry, fun hxy => hrx.trans hxy⟩
        · simp [hxC]
      · intro hxNot; exact False.elim (hxNot hxMem)
    rw [hSumAll]
    exact Submodule.sum_mem _ hCompMem

/-- **Main Route-B Saturation Theorem (Torsion-Freeness of Graph Coboundaries over `ℤ`):**
For ANY finite graph `(V, E, u, v)`, ANY `h : V → ℤ`, and ANY nonzero integer `n : ℤ`,
`n • h ∈ graphCoboundarySpan V E u v ↔ h ∈ graphCoboundarySpan V E u v`.
In particular, `2 • h ∈ span ⟹ h ∈ span` (blocking pure-hypergraph multidegree-`1_E`
characteristic-2 torsion). -/
theorem graphCoboundarySpan_torsionFree
    {V E : Type*} [Fintype V] [DecidableEq V] (u v : E → V)
    (h : V → ℤ) {n : ℤ} (hn : n ≠ 0) :
    n • h ∈ graphCoboundarySpan V E u v ↔ h ∈ graphCoboundarySpan V E u v := by
  rw [mem_graphCoboundarySpan_iff_comp_sum_zero, mem_graphCoboundarySpan_iff_comp_sum_zero]
  constructor
  · intro hnh r
    have h1 := hnh r
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
    exact (mul_eq_zero.mp h1).resolve_left hn
  · intro hh r
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hh r, mul_zero]

/-- On `ZMod 2`, every positive power map `x ↦ x ^ k` (`k ≥ 1`) is injective (in fact the identity),
blocking univariate odd-power separations over `𝔽₂` (Route B Proposition 2). -/
theorem zmod2_pow_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (fun x : ZMod 2 => x ^ k) := by
  intro a b hab
  have hId : ∀ x : ZMod 2, x ^ k = x := by
    intro x
    fin_cases x
    · exact zero_pow (by omega)
    · exact one_pow k
  simpa [hId] using hab

end CoboundaryTorsionFree

/-! ### Part 3: Binary Real Positive Twin Refuting `G_col4` (`B₀, B₁, B₂, B₃ → E`) at `d = 2` -/

section BinaryCol4Twin

/-- 5-node 4-parent Markovian collider DAG `G_col4`: `0, 1, 2, 3 → 4`. -/
def gCol4 : SemiMarkovianGraph (Fin 5) Empty where
  dir u v := u.val < 4 ∧ v.val = 4
  decDir _ _ := inferInstance
  acyclic v hv := by
    have hlt : ∀ a b : Fin 5, Relation.TransGen (fun u w : Fin 5 => u.val < 4 ∧ w.val = 4) a b → a.val < b.val := by
      intro a b h
      induction h with
      | single h => omega
      | tail _ h ih => omega
    exact Nat.lt_irrefl v.val (hlt v v hv)
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- Premises `{P_{0,1,2,3}(4), P_0(4), P_1(4), P_2(4), P_3(4)}` on `G_col4`. -/
def col4Premises : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { ({4}, {0, 1, 2, 3}),
    ({4}, {0}),
    ({4}, {1}),
    ({4}, {2}),
    ({4}, {3}) }

/-- Binary observation domain on `G_col4` (`Dom v = Bool` for all `v : Fin 5`). -/
abbrev col4BinaryDom : ObsDomain (Fin 5) where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨false⟩

private def bSign (b : Bool) : ℝ := if b then 1 else -1

/-- Shared symmetric parity-cubic collider kernel `W(b₀,b₁,b₂,b₃) = 1/2 + (1/100) * (e₁(b) - 12 * e₃(b))`. -/
private noncomputable def col4Kernel (o : ObsAssign col4BinaryDom) : ℝ :=
  let s0 := bSign (o 0)
  let s1 := bSign (o 1)
  let s2 := bSign (o 2)
  let s3 := bSign (o 3)
  let e1 := s0 + s1 + s2 + s3
  let e3 := s0 * s1 * s2 + s0 * s1 * s3 + s0 * s2 * s3 + s1 * s2 * s3
  (1 / 2 : ℝ) + (1 / 100 : ℝ) * (e1 - 12 * e3)

private lemma col4Kernel_bounds (o : ObsAssign col4BinaryDom) :
    0 < col4Kernel o ∧ col4Kernel o < 1 := by
  unfold col4Kernel bSign
  cases (o 0 : Bool) <;> cases (o 1 : Bool) <;> cases (o 2 : Bool) <;> cases (o 3 : Bool) <;> norm_num

/-- Strictly positive binary causal model on `G_col4` with root marginal `pTrue ∈ (0, 1)`
and shared collider kernel `col4Kernel`. -/
private noncomputable def col4Model (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) :
    CausalModel gCol4 col4BinaryDom where
  DomU u := u.elim
  finU u := u.elim
  decU u := u.elim
  nonemptyU u := u.elim
  pU u := u.elim
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v o _ :=
    if v.val < 4 then
      if (o v : Bool) then pTrue else 1 - pTrue
    else
      if (o 4 : Bool) then col4Kernel o else 1 - col4Kernel o
  pV_nonneg v o _ := by
    split_ifs with hv ho
    · exact le_of_lt h0
    · linarith
    · exact le_of_lt (col4Kernel_bounds o).1
    · linarith [(col4Kernel_bounds o).2]
  pV_local v o₁ o₂ _ _ hv hpa _ := by
    by_cases hv4 : v.val < 4
    · simp only [hv4, ↓reduceIte]; rw [hv]
    · have hvEq : v = 4 := by ext; omega
      simp only [hv4, ↓reduceIte]
      have h0eq : o₁ 0 = o₂ 0 := hpa 0 ⟨by decide, by rw [hvEq]; rfl⟩
      have h1eq : o₁ 1 = o₂ 1 := hpa 1 ⟨by decide, by rw [hvEq]; rfl⟩
      have h2eq : o₁ 2 = o₂ 2 := hpa 2 ⟨by decide, by rw [hvEq]; rfl⟩
      have h3eq : o₁ 3 = o₂ 3 := hpa 3 ⟨by decide, by rw [hvEq]; rfl⟩
      have h4eq : o₁ 4 = o₂ 4 := hvEq ▸ hv
      have hk : col4Kernel o₁ = col4Kernel o₂ := by
        unfold col4Kernel; rw [h0eq, h1eq, h2eq, h3eq]
      rw [h4eq, hk]
  pV_sum_one v o _ := by
    rw [Fintype.sum_bool]
    by_cases hv4 : v.val < 4
    · simp only [hv4, ↓reduceIte, Function.update_self, Bool.false_eq_true]; ring
    · have hvEq : v = 4 := by ext; omega
      subst hvEq
      simp only [show ¬ ((4 : Fin 5).val < 4) by decide, ↓reduceIte,
        Function.update_self, Bool.false_eq_true]
      have hkEq : col4Kernel (Function.update o 4 true) = col4Kernel (Function.update o 4 false) := by
        unfold col4Kernel
        simp [Function.update_of_ne]
      rw [hkEq]; ring

/-- Helper: evaluate `QXY {4} Y o` on `col4Model` by summing directly over `AgreeOn ({4} ∪ Y) o`. -/
private lemma col4Model_QXY_eval (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1)
    (Y : Finset (Fin 5)) (o : ObsAssign col4BinaryDom) :
    (col4Model pTrue h0 h1).QXY {4} Y o =
      ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign col4BinaryDom => AgreeOn ({4} ∪ Y) o' o),
        ∏ v ∈ (Finset.univ \ Y : Finset (Fin 5)),
          (col4Model pTrue h0 h1).pV v o' (fun u => u.elim) := by
  unfold CausalModel.QXY CausalModel.Q
  apply Finset.sum_congr rfl; intro o' _
  rw [Fintype.sum_unique, Fintype.prod_empty, mul_one]
  exact Finset.prod_congr rfl (fun _ _ => rfl)

/-- Helper: explicit Boolean sum formula for `col4Model` when `Y = ∅` (`P(4)`). -/
private lemma col4Model_target_true (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) :
    (col4Model pTrue h0 h1).QXY {4} ∅ (fun _ => true) =
      (1 / 2 : ℝ) + (1 / 100 : ℝ) * (4 * (2 * pTrue - 1) - 48 * (2 * pTrue - 1) ^ 3) := by
  rw [col4Model_QXY_eval pTrue h0 h1 ∅]
  have hBij : (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign col4BinaryDom => AgreeOn ({4} ∪ ∅) o' (fun _ => true)),
      ∏ v ∈ (Finset.univ \ ∅ : Finset (Fin 5)), (col4Model pTrue h0 h1).pV v o' (fun u => u.elim)) =
      ∑ p : Bool × Bool × Bool × Bool,
        ∏ v ∈ (Finset.univ \ ∅ : Finset (Fin 5)),
          (col4Model pTrue h0 h1).pV v
            (fun w => if w = 0 then p.1 else if w = 1 then p.2.1 else if w = 2 then p.2.2.1 else if w = 3 then p.2.2.2 else true)
            (fun u => u.elim) := by
    symm
    refine Finset.sum_bij
      (fun p _ => (fun w => if w = 0 then p.1 else if w = 1 then p.2.1 else if w = 2 then p.2.2.1 else if w = 3 then p.2.2.2 else true))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro v hv; simp at hv; subst hv; rfl⟩)
      (fun p₁ _ p₂ _ h => by
        have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
        simp at h0 h1 h2 h3
        ext <;> assumption)
      (fun o' ho' => ⟨(o' 0, o' 1, o' 2, o' 3), Finset.mem_univ _, by
        funext v; fin_cases v
        · rfl
        · rfl
        · rfl
        · rfl
        · exact ((Finset.mem_filter.mp ho').2 4 (by simp)).symm⟩)
      (fun _ _ => rfl)
  rw [hBij]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sdiff_empty,
    Fin.prod_univ_five, col4Model, col4Kernel, bSign]
  norm_num; ring

private lemma col4Model_do_eval (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1)
    (j : Fin 5) (S : Finset (Fin 5)) (hS : Finset.univ \ ({j} : Finset (Fin 5)) = S)
    (o : ObsAssign col4BinaryDom)
    (mk : Bool × Bool × Bool → ObsAssign col4BinaryDom)
    (hmk_agree : ∀ p, AgreeOn ({4} ∪ {j}) (mk p) o)
    (inv : ObsAssign col4BinaryDom → Bool × Bool × Bool)
    (hleft : ∀ p, inv (mk p) = p)
    (hright : ∀ o' : ObsAssign col4BinaryDom, AgreeOn ({4} ∪ {j}) o' o → mk (inv o') = o') :
    (col4Model pTrue h0 h1).QXY {4} {j} o =
      ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
        ∏ v ∈ S, (col4Model pTrue h0 h1).pV v (mk (b1, b2, b3)) (fun u => u.elim) := by
  rw [col4Model_QXY_eval pTrue h0 h1 {j}, hS]
  have hBij : (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign col4BinaryDom => AgreeOn ({4} ∪ {j}) o' o),
      ∏ v ∈ S, (col4Model pTrue h0 h1).pV v o' (fun u => u.elim)) =
      ∑ p : Bool × Bool × Bool,
        ∏ v ∈ S, (col4Model pTrue h0 h1).pV v (mk p) (fun u => u.elim) := by
    symm
    refine Finset.sum_bij (fun p _ => mk p)
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk_agree p⟩)
      (fun p₁ _ p₂ _ h => by rw [← hleft p₁, ← hleft p₂, h])
      (fun o' ho' => ⟨inv o', Finset.mem_univ _, hright o' (Finset.mem_filter.mp ho').2⟩)
      (fun _ _ => rfl)
  rw [hBij]
  simp only [Fintype.sum_prod_type]

private lemma col4Model_do0 (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) (o : ObsAssign col4BinaryDom) :
    (col4Model pTrue h0 h1).QXY {4} {0} o =
      let x := 2 * pTrue - 1; let sj := bSign (o 0)
      let p4 := (1 / 2 : ℝ) + (1 / 100 : ℝ) * (sj * (1 - 36 * x ^ 2) + 3 * x - 12 * x ^ 3)
      if (o 4 : Bool) then p4 else 1 - p4 := by
  let b0 : Bool := o 0
  let b4 : Bool := o 4
  rw [col4Model_do_eval pTrue h0 h1 0 {1, 2, 3, 4} (by decide) o
    (fun p v => if v = 0 then b0 else if v = 1 then p.1 else if v = 2 then p.2.1 else if v = 3 then p.2.2 else b4)
    (by intro p v hv; simp at hv; rcases hv with rfl | rfl <;> rfl)
    (fun f => (f 1, f 2, f 3)) (fun ⟨_, _, _⟩ => rfl)
    (by intro f hf; funext v; fin_cases v
        · exact (hf 0 (by simp)).symm
        · rfl
        · rfl
        · rfl
        · exact (hf 4 (by simp)).symm)]
  have hP : ∀ f : Fin 5 → ℝ, ∏ v ∈ ({1, 2, 3, 4} : Finset (Fin 5)), f v = f 1 * (f 2 * (f 3 * f 4)) := by
    intro f; simp [Finset.prod_insert, Finset.prod_singleton]
  simp_rw [hP]
  change _ = if b4 then (1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b0 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3)
             else 1 - ((1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b0 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3))
  cases b4 <;> cases b0 <;>
  · simp only [Fintype.sum_bool, col4Model, col4Kernel, bSign]
    norm_num; ring

private lemma col4Model_do1 (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) (o : ObsAssign col4BinaryDom) :
    (col4Model pTrue h0 h1).QXY {4} {1} o =
      let x := 2 * pTrue - 1; let sj := bSign (o 1)
      let p4 := (1 / 2 : ℝ) + (1 / 100 : ℝ) * (sj * (1 - 36 * x ^ 2) + 3 * x - 12 * x ^ 3)
      if (o 4 : Bool) then p4 else 1 - p4 := by
  let b1 : Bool := o 1
  let b4 : Bool := o 4
  rw [col4Model_do_eval pTrue h0 h1 1 {0, 2, 3, 4} (by decide) o
    (fun p v => if v = 0 then p.1 else if v = 1 then b1 else if v = 2 then p.2.1 else if v = 3 then p.2.2 else b4)
    (by intro p v hv; simp at hv; rcases hv with rfl | rfl <;> rfl)
    (fun f => (f 0, f 2, f 3)) (fun ⟨_, _, _⟩ => rfl)
    (by intro f hf; funext v; fin_cases v
        · rfl
        · exact (hf 1 (by simp)).symm
        · rfl
        · rfl
        · exact (hf 4 (by simp)).symm)]
  have hP : ∀ f : Fin 5 → ℝ, ∏ v ∈ ({0, 2, 3, 4} : Finset (Fin 5)), f v = f 0 * (f 2 * (f 3 * f 4)) := by
    intro f; simp [Finset.prod_insert, Finset.prod_singleton]
  simp_rw [hP]
  change _ = if b4 then (1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b1 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3)
             else 1 - ((1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b1 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3))
  cases b4 <;> cases b1 <;>
  · simp only [Fintype.sum_bool, col4Model, col4Kernel, bSign]
    norm_num; ring

private lemma col4Model_do2 (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) (o : ObsAssign col4BinaryDom) :
    (col4Model pTrue h0 h1).QXY {4} {2} o =
      let x := 2 * pTrue - 1; let sj := bSign (o 2)
      let p4 := (1 / 2 : ℝ) + (1 / 100 : ℝ) * (sj * (1 - 36 * x ^ 2) + 3 * x - 12 * x ^ 3)
      if (o 4 : Bool) then p4 else 1 - p4 := by
  let b2 : Bool := o 2
  let b4 : Bool := o 4
  rw [col4Model_do_eval pTrue h0 h1 2 {0, 1, 3, 4} (by decide) o
    (fun p v => if v = 0 then p.1 else if v = 1 then p.2.1 else if v = 2 then b2 else if v = 3 then p.2.2 else b4)
    (by intro p v hv; simp at hv; rcases hv with rfl | rfl <;> rfl)
    (fun f => (f 0, f 1, f 3)) (fun ⟨_, _, _⟩ => rfl)
    (by intro f hf; funext v; fin_cases v
        · rfl
        · rfl
        · exact (hf 2 (by simp)).symm
        · rfl
        · exact (hf 4 (by simp)).symm)]
  have hP : ∀ f : Fin 5 → ℝ, ∏ v ∈ ({0, 1, 3, 4} : Finset (Fin 5)), f v = f 0 * (f 1 * (f 3 * f 4)) := by
    intro f; simp [Finset.prod_insert, Finset.prod_singleton]
  simp_rw [hP]
  change _ = if b4 then (1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b2 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3)
             else 1 - ((1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b2 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3))
  cases b4 <;> cases b2 <;>
  · simp only [Fintype.sum_bool, col4Model, col4Kernel, bSign]
    norm_num; ring

private lemma col4Model_do3 (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) (o : ObsAssign col4BinaryDom) :
    (col4Model pTrue h0 h1).QXY {4} {3} o =
      let x := 2 * pTrue - 1; let sj := bSign (o 3)
      let p4 := (1 / 2 : ℝ) + (1 / 100 : ℝ) * (sj * (1 - 36 * x ^ 2) + 3 * x - 12 * x ^ 3)
      if (o 4 : Bool) then p4 else 1 - p4 := by
  let b3 : Bool := o 3
  let b4 : Bool := o 4
  rw [col4Model_do_eval pTrue h0 h1 3 {0, 1, 2, 4} (by decide) o
    (fun p v => if v = 0 then p.1 else if v = 1 then p.2.1 else if v = 2 then p.2.2 else if v = 3 then b3 else b4)
    (by intro p v hv; simp at hv; rcases hv with rfl | rfl <;> rfl)
    (fun f => (f 0, f 1, f 2)) (fun ⟨_, _, _⟩ => rfl)
    (by intro f hf; funext v; fin_cases v
        · rfl
        · rfl
        · rfl
        · exact (hf 3 (by simp)).symm
        · exact (hf 4 (by simp)).symm)]
  have hP : ∀ f : Fin 5 → ℝ, ∏ v ∈ ({0, 1, 2, 4} : Finset (Fin 5)), f v = f 0 * (f 1 * (f 2 * f 4)) := by
    intro f; simp [Finset.prod_insert, Finset.prod_singleton]
  simp_rw [hP]
  change _ = if b4 then (1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b3 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3)
             else 1 - ((1 / 2 : ℝ) + (1 / 100 : ℝ) * (bSign b3 * (1 - 36 * (2 * pTrue - 1) ^ 2) + 3 * (2 * pTrue - 1) - 12 * (2 * pTrue - 1) ^ 3))
  cases b4 <;> cases b3 <;>
  · simp only [Fintype.sum_bool, col4Model, col4Kernel, bSign]
    norm_num; ring

private lemma col4Model_isPositive (pTrue : ℝ) (h0 : 0 < pTrue) (h1 : pTrue < 1) :
    (col4Model pTrue h0 h1).IsPositive := by
  intro o
  unfold CausalModel.Pobs CausalModel.Q
  refine Finset.sum_pos (fun lat _ => mul_pos (Finset.prod_pos (fun v _ => ?_))
    (by rw [Fintype.prod_empty]; norm_num)) ⟨fun u => u.elim, Finset.mem_univ _⟩
  dsimp only [col4Model]
  split_ifs with hv ho
  · exact h0
  · linarith
  · exact (col4Kernel_bounds o).1
  · linarith [(col4Kernel_bounds o).2]

/-- **Binary Real Positive Twin Refuting `G_col4` at `d = 2`:**
On the 5-node 4-parent collider `G_col4`, `PGIdentifiableOn gCol4 col4BinaryDom col4Premises {4} ∅`
is **FALSE** (even over binary domains `(2,2,2,2,2)`!), witnessed by the strictly positive twin
`p₁ = 3/4` vs `p₂ = 1/4` with shared parity-cubic kernel `W(b) = 1/2 + (1/100)(e₁(b) - 12 e₃(b))`. -/
theorem gCol4_not_PGIdentifiableOn_binary :
    ¬ PGIdentifiableOn gCol4 col4BinaryDom col4Premises {4} ∅ := by
  intro hID
  let M₁ := col4Model (3 / 4 : ℝ) (by norm_num) (by norm_num)
  let M₂ := col4Model (1 / 4 : ℝ) (by norm_num) (by norm_num)
  have hPrem : ∀ p ∈ col4Premises, ∀ o : ObsAssign col4BinaryDom,
      M₁.QXY p.1 p.2 o = M₂.QXY p.1 p.2 o := by
    intro p hp o
    simp only [col4Premises, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [col4Model_QXY_eval (3/4) _ _ {0, 1, 2, 3},
          col4Model_QXY_eval (1/4) _ _ {0, 1, 2, 3}]
      apply Finset.sum_congr rfl; intro o' _
      have hEq : (Finset.univ \ ({0, 1, 2, 3} : Finset (Fin 5))) = {4} := by decide
      rw [hEq, Finset.prod_singleton, Finset.prod_singleton]
      simp [col4Model]
    · dsimp only [M₁, M₂]
      rw [col4Model_do0 (3/4) _ _ o, col4Model_do0 (1/4) _ _ o]
      cases o 4 <;> cases o 0 <;> simp [bSign] <;> norm_num
    · dsimp only [M₁, M₂]
      rw [col4Model_do1 (3/4) _ _ o, col4Model_do1 (1/4) _ _ o]
      cases o 4 <;> cases o 1 <;> simp [bSign] <;> norm_num
    · dsimp only [M₁, M₂]
      rw [col4Model_do2 (3/4) _ _ o, col4Model_do2 (1/4) _ _ o]
      cases o 4 <;> cases o 2 <;> simp [bSign] <;> norm_num
    · dsimp only [M₁, M₂]
      rw [col4Model_do3 (3/4) _ _ o, col4Model_do3 (1/4) _ _ o]
      cases o 4 <;> cases o 3 <;> simp [bSign] <;> norm_num
  have hT := hID M₁ M₂ (col4Model_isPositive _ _ _) (col4Model_isPositive _ _ _) hPrem (fun _ => true)
  dsimp only [M₁, M₂] at hT
  rw [col4Model_target_true (3/4), col4Model_target_true (1/4)] at hT
  norm_num at hT

end BinaryCol4Twin

end TCGoal2AObstructions
end Causality
