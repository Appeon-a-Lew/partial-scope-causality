import Causality.TCGeneralTNGenInv
import Causality.TCInfiniteHierarchy
import Causality.TCK10Frontier
import Causality.TCGeneralObstructions
import Causality.TCL12Separation
import Causality.TCUniformDomainAndRealAlg

/-!
# Grand Synthesis of General All-Finite-Domain Partial-Scope Identifiability (`TCGrandSynthesis`)

This capstone module synthesizes the breakthroughs of Modules #90–#95 into unified headline
theorems for the general all-finite-domain partial-scope causal identifiability problem
(`PGIdentifiable G 𝒟 X Y`):

1. **Strict Level-11 → Level-12 Separation (`TNGenInvL11 ⊊ GeneralTNGenInv`) on BOTH Purely
   Markovian DAGs AND Confounded Semi-Markovian ADMGs:**
   - `TNGenInvL11_strictly_weaker_than_GeneralTNGenInv_markovian`: on the 11-node purely Markovian
     3-anchor, 2-layer DAG `G11_L12_3Anchor` (`U = Empty`, 5 premises `𝒟12`), `GeneralTNGenInv`
     identifies `P(E)` (`g11_l12_3anchor_GeneralTNGenInvIdentifies`) via a pure 3-axiom 10-step
     double-generalized-inverse cascade while `TNGenInvL11` provably CANNOT
     (`g11_l12_3anchor_not_TNGenInvL11Identifies`).
   - `TNGenInvL11_strictly_weaker_than_GeneralTNGenInv_admg`: identically on the confounded
     semi-Markovian ADMG `G11_L12_3Anchor_conf` (`U = Fin 4`).

2. **Transcendence of `GeneralTNGenInv` over ALL Finite-Arity Calculi (`∀ r : ℕ`):**
   - `diamond_GeneralTNGenInv_of_disjoint_coprime`: EVERY disjoint-coprime diamond family on ANY
     `k`-branch diamond (`diamondGraph k`) is derivable inside our single unbounded-arity calculus
     `GeneralTNGenInv`.
   - `GeneralTNGenInv_transcends_all_boundedArity`: for **EVERY `r : ℕ`**, there exists a purely
     Markovian DAG (`U = Empty`) identified by `GeneralTNGenInv` yet UNPROVABLE in
     `BoundedArityIdentifies r` (escaping the `no_finite_arity_basis_complete` barrier!).
   - `GeneralTNGenInv_transcends_any_finite_arity_basis`: for **EVERY finite list `ℛ` of sound
     bounded-arity rules**, there exists a purely Markovian DAG identified by `GeneralTNGenInv`
     yet unprovable by every rule in `ℛ`!
-/

set_option autoImplicit false

open scoped BigOperators

namespace Causality
namespace TCGrandSynthesis

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCFourierObstruction TCSwapProj TCFactorSwapProj TCMultiSplitSwap
open TCTNGenInv TCTNGenInvL11 TCGeneralTNGenInv TCInfiniteHierarchy TCL12Separation

/-! ## Part 1: Strict Level-11 → Level-12 Separation (`TNGenInvL11 ⊊ GeneralTNGenInv`) -/

private lemma g11_eq_sep :
    TCGeneralTNGenInv.G11_L12_3Anchor = TCL12Separation.G11_L12_3Anchor := by
  have hd : TCGeneralTNGenInv.G11_L12_3Anchor.dir = TCL12Separation.G11_L12_3Anchor.dir := rfl
  cases h1 : TCGeneralTNGenInv.G11_L12_3Anchor with
  | mk dir1 dec1 ac1 u11 u12 une1 =>
    cases h2 : TCL12Separation.G11_L12_3Anchor with
    | mk dir2 dec2 ac2 u21 u22 une2 =>
      rw [h1, h2] at hd
      subst hd
      congr 1
      · funext u v; exact Subsingleton.elim _ _
      · funext u; exact u.elim
      · funext u; exact u.elim

private lemma g11_conf_eq_sep :
    TCGeneralTNGenInv.G11_L12_3Anchor_conf = TCL12Separation.G11_L12_3Anchor_conf := by
  have hd : TCGeneralTNGenInv.G11_L12_3Anchor_conf.dir = TCL12Separation.G11_L12_3Anchor_conf.dir := rfl
  have hu1 : TCGeneralTNGenInv.G11_L12_3Anchor_conf.uChild₁ = TCL12Separation.G11_L12_3Anchor_conf.uChild₁ := by
    funext u; fin_cases u <;> rfl
  have hu2 : TCGeneralTNGenInv.G11_L12_3Anchor_conf.uChild₂ = TCL12Separation.G11_L12_3Anchor_conf.uChild₂ := by
    funext u; fin_cases u <;> rfl
  cases h1 : TCGeneralTNGenInv.G11_L12_3Anchor_conf with
  | mk dir1 dec1 ac1 u11 u12 une1 =>
    cases h2 : TCL12Separation.G11_L12_3Anchor_conf with
    | mk dir2 dec2 ac2 u21 u22 une2 =>
      rw [h1, h2] at hd hu1 hu2
      subst hd; subst hu1; subst hu2
      congr 1
      funext u v; exact Subsingleton.elim _ _

private lemma prem12_eq_sep : TCGeneralTNGenInv.𝒟12 = TCL12Separation.𝒟12 := rfl

/-- **HEADLINE THEOREM 1A — Strict 12th Level Separation on Purely Markovian DAGs
(`TNGenInvL11 ⊊ GeneralTNGenInv`, `U = Empty`):**
Every `TNGenInvL11`-identifiable query is `GeneralTNGenInv`-identifiable, AND on the 11-node
purely Markovian DAG `G11_L12_3Anchor` with 5 premises `𝒟12`, `GeneralTNGenInv` identifies `P(10)`
while `TNGenInvL11` provably CANNOT! -/
theorem TNGenInvL11_strictly_weaker_than_GeneralTNGenInv_markovian :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        TNGenInvL11Identifies G 𝒟 X Y → GeneralTNGenInvIdentifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 11) Empty)
        (𝒟 : Finset (Finset (Fin 11) × Finset (Fin 11))) (X Y : Finset (Fin 11)),
        GeneralTNGenInvIdentifies G 𝒟 X Y ∧ ¬ TNGenInvL11Identifies G 𝒟 X Y) := by
  refine ⟨fun _ _ _ _ h => TNGenInvL11Derivable.toGeneralTNGenInv h,
    ⟨TCGeneralTNGenInv.G11_L12_3Anchor, TCGeneralTNGenInv.𝒟12, {10}, ∅,
      TCGeneralTNGenInv.g11_l12_3anchor_GeneralTNGenInvIdentifies, ?_⟩⟩
  rw [g11_eq_sep, prem12_eq_sep]
  exact TCL12Separation.g11_l12_3anchor_not_TNGenInvL11Identifies

/-- **HEADLINE THEOREM 1B — Strict 12th Level Separation on Confounded Semi-Markovian ADMGs
(`TNGenInvL11 ⊊ GeneralTNGenInv`, `U = Fin 4`):** -/
theorem TNGenInvL11_strictly_weaker_than_GeneralTNGenInv_admg :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        TNGenInvL11Identifies G 𝒟 X Y → GeneralTNGenInvIdentifies G 𝒟 X Y) ∧
    (∃ (G : SemiMarkovianGraph (Fin 11) (Fin 4))
        (𝒟 : Finset (Finset (Fin 11) × Finset (Fin 11))) (X Y : Finset (Fin 11)),
        GeneralTNGenInvIdentifies G 𝒟 X Y ∧ ¬ TNGenInvL11Identifies G 𝒟 X Y) := by
  refine ⟨fun _ _ _ _ h => TNGenInvL11Derivable.toGeneralTNGenInv h,
    ⟨TCGeneralTNGenInv.G11_L12_3Anchor_conf, TCGeneralTNGenInv.𝒟12, {10}, ∅,
      TCGeneralTNGenInv.g11_l12_3anchor_conf_GeneralTNGenInvIdentifies, ?_⟩⟩
  rw [g11_conf_eq_sep, prem12_eq_sep]
  exact TCL12Separation.g11_l12_3anchor_conf_not_TNGenInvL11Identifies

/-! ## Part 2: `GeneralTNGenInv` Strictly Transcends EVERY Finite-Arity Calculus (`∀ r : ℕ`) -/

/-- Every disjoint-coprime diamond family on ANY `k`-branch diamond is derivable inside
`TNGenInvDerivable` (and hence inside our single unbounded-arity calculus `GeneralTNGenInv`)! -/
theorem diamond_GeneralTNGenInv_of_disjoint_coprime (k : ℕ)
    (ℱ : Finset (Finset (Fin k))) (S₁ S₂ : Finset (Fin k))
    (hS₁_ne : 1 ≤ S₁.card) (hS₂_ne : 1 ≤ S₂.card)
    (hsum3 : 3 ≤ S₁.card + S₂.card) (hdisj : Disjoint S₁ S₂)
    (hcop : Nat.Coprime (S₁.card - 1) (S₂.card - 1))
    (hsingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (hS₁_mem : S₁ ∈ ℱ) (hS₂_mem : S₂ ∈ ℱ) :
    GeneralTNGenInvIdentifies (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  unfold GeneralTNGenInvIdentifies
  rw [Finset.sdiff_empty]
  apply TNGenInvDerivable.toGeneralTNGenInv
  let F_A : Finset (Fin (k + 2)) := {vA k}
  let F_W : Finset (Fin (k + 2)) := {vE k}
  let F : Fin k → Finset (Fin (k + 2)) := fun i => {vB i}
  let I_A : Finset (Fin (k + 2)) := {vA k}
  let I_W : Finset (Fin (k + 2)) := ∅
  let I : Fin k → Finset (Fin (k + 2)) := fun i => {vB i}
  let D_anc : Fin k → Finset (Fin (k + 2)) := fun _ => {vA k}
  have hvA_ne_vE : vA k ≠ vE k := fun h => by
    have := congrArg Fin.val h; simp [vA, vE] at this
  have hvA_ne_vB : ∀ i : Fin k, vA k ≠ vB i := fun i h => by
    have := congrArg Fin.val h; simp [vA, vB] at this
  have hvB_ne_vE : ∀ i : Fin k, vB i ≠ vE k := fun i h => by
    have := congrArg Fin.val h; simp [vB, vE] at this; omega
  have hvB_inj : ∀ i j : Fin k, vB i = vB j → i = j := fun i j h => by
    have := congrArg Fin.val h; simp [vB] at this; exact Fin.ext this
  have hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = Finset.univ := by
    ext v; simp only [F_A, F, F_W, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, iff_true]
    by_cases h0 : v.val = 0
    · exact Or.inl (Or.inl (Fin.ext h0))
    · by_cases hE : v.val = k + 1
      · exact Or.inr (Fin.ext hE)
      · exact Or.inl (Or.inr ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩)
  have hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by
    ext v; simp only [I_A, I, I_W, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.notMem_empty, or_false, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact hvA_ne_vE
      · exact hvB_ne_vE i
    · intro hne
      by_cases h0 : v.val = 0
      · left; exact Fin.ext h0
      · right
        have hlt : v.val < k + 1 := by
          have : v.val ≠ k + 1 := fun h => hne (Fin.ext h); omega
        exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  have hpathLFS : MultiSplitLFSPath D_anc S₁ ℱ := by
    refine ⟨false, ∅, fun _ => rfl, by simp, by simp, by simp,
      by simp only [Finset.biUnion_empty, Finset.notMem_empty, decide_false]; exact Relation.ReflTransGen.refl, ?_⟩
    have hSwap := disjointCoprimeSwapPath S₁ S₂ ℱ hS₁_ne hS₂_ne hsum3 hdisj hcop hsingle hS₁_mem hS₂_mem
    have hlift : ∀ st₁ st₂, Relation.ReflTransGen (SwapStep S₁ ℱ) st₁ st₂ →
        Relation.ReflTransGen (MultiSplitSwapStep D_anc S₁ ℱ) st₁ st₂ := by
      intro st₁ st₂ hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ?_
        rcases hst with ⟨S, hS, hSJ, hmatch, hw2, hs2⟩
        refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, _⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, _⟩
        rcases hSJ with hsub | hdisj'
        · exact (Finset.mem_sdiff.mp hj).2 (hsub (Finset.mem_sdiff.mp hj).1)
        · exact Finset.disjoint_left.mp hdisj' (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2
    simpa only [Finset.biUnion_empty, Finset.empty_union] using hlift _ _ hSwap
  refine TNGenInvDerivable.tnMultiSplitLFS (F_A := F_A) (F_W := F_W) (I_A := I_A) (I_W := I_W)
    (F := F) (I := I) (D_anc := D_anc) S₁ ℱ
    (Finset.subset_univ _) hF_part
    (fun i => Finset.disjoint_singleton.mpr (hvA_ne_vB i))
    (Finset.disjoint_singleton.mpr hvA_ne_vE)
    (fun i j hne => Finset.disjoint_singleton.mpr (fun h => hne (hvB_inj i j h)))
    (fun i => Finset.disjoint_singleton.mpr (hvB_ne_vE i))
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    hI_part
    (fun i => Finset.disjoint_singleton.mpr (hvA_ne_vB i))
    (Finset.disjoint_empty_right _)
    (fun i j hne => Finset.disjoint_singleton.mpr (fun h => hne (hvB_inj i j h)))
    (fun _ => Finset.disjoint_empty_right _)
    (Finset.subset_union_left)
    (fun _ => Finset.subset_union_left)
    (Finset.empty_subset _)
    (fun _ => Finset.Subset.refl _)
    ?_ ?_ ?_ ?_ ?_ hpathLFS
  · intro v hv
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact h1
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      have huA : u = vA k := Finset.mem_singleton.mp hu
      subst huA
      simp only [diamondGraph, diamondDir, vA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      omega
  · intro i v hv
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact Finset.mem_union_right _ h1
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      have huB : u = vB i := Finset.mem_singleton.mp hu
      subst huB
      simp only [diamondGraph, diamondDir, vB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      have hv0 : v.val = 0 := by omega
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext hv0))
  · intro v hv
    have hvNotE : v ≠ vE k := by
      have h1 := (Finset.mem_inter.mp hv).2
      simpa using (Finset.mem_sdiff.mp h1).2
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hv).1 with h1 | h2
    · exact absurd (Finset.mem_singleton.mp h1) hvNotE
    · simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      rcases h2 with ⟨u, hu, hdir⟩
      have huE : u = vE k := Finset.mem_singleton.mp hu
      subst huE
      simp only [diamondGraph, diamondDir, vE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hdir
      have hlo : 1 ≤ v.val := by omega
      have hhi : v.val ≤ k := by omega
      let i : Fin k := ⟨v.val - 1, by omega⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_singleton.mpr (Fin.ext (by simp [vB, i]; omega))⟩)
  · have hX_K : (F_A ∪ Finset.univ.biUnion F) \ I_A = branchSet k := by
      ext v; simp only [F_A, I_A, F, branchSet, Finset.mem_sdiff, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl | ⟨i, rfl⟩, hne⟩
        · exact absurd rfl hne
        · exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inr ⟨i, rfl⟩, (hvA_ne_vB i).symm⟩
    have hP_K : F_A ∪ Finset.univ.biUnion F = Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by
      ext v; simp only [F_A, F, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact hvA_ne_vE
        · exact hvB_ne_vE i
      · intro hne
        by_cases h0 : v.val = 0
        · left; exact Fin.ext h0
        · right
          have hlt : v.val < k + 1 := by
            have : v.val ≠ k + 1 := fun h => hne (Fin.ext h); omega
          exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
    rw [hX_K, hP_K]
    exact TNGenInvDerivable.input (p := (branchSet k, {vE k}))
      (Finset.mem_insert_self _ _)
      (Finset.disjoint_right.mpr fun v hvE hvB => by
        rw [Finset.mem_singleton.mp hvE] at hvB
        rcases Finset.mem_image.mp hvB with ⟨i, _, hi⟩
        exact hvB_ne_vE i hi)
  · intro S hS
    have hX_S : (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) = {vE k} := by
      ext v; simp only [F, I, F_W, I_W, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_singleton, Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | rfl, hnot⟩
        · exact absurd ⟨i, hi, rfl⟩ hnot
        · rfl
      · rintro rfl
        refine ⟨Or.inr rfl, ?_⟩
        rintro ⟨i, _, hi⟩
        exact hvB_ne_vE i hi.symm
    have hP_S : S.biUnion F ∪ F_W =
        Finset.univ \ (Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})) := by
      ext v; simp only [F, F_W, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_not]
      constructor
      · rintro (⟨i, hiS, rfl⟩ | rfl)
        · exact Or.inl ⟨i, hiS, rfl⟩
        · exact Or.inr rfl
      · rintro (⟨i, hiS, rfl⟩ | rfl)
        · exact Or.inl ⟨i, hiS, rfl⟩
        · exact Or.inr rfl
    rw [hX_S, hP_S]
    exact TNGenInvDerivable.input (p := ({vE k}, Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩))
      (Finset.disjoint_left.mpr fun v hvE hvC =>
        (Finset.mem_sdiff.mp hvC).2 (Finset.mem_union_right _ hvE))

private lemma card_dSetA (r : ℕ) : (diamondSetA r).card = r := by
  have hbij : (diamondSetA r).card = (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (Fin.val (n := r)) h)
    · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma disj_dSetA_B (r : ℕ) : Disjoint (diamondSetA r) (diamondSetB r) := by
  rw [Finset.disjoint_left]; intro i hiA hiB
  simp only [diamondSetA, diamondSetB, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
  omega

private lemma card_dSetB (r : ℕ) : (diamondSetB r).card = r + 1 := by
  have hunion : diamondSetA r ∪ diamondSetB r = Finset.univ := by
    ext i; simp only [diamondSetA, diamondSetB, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]; omega
  have hsum := Finset.card_union_of_disjoint (disj_dSetA_B r)
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_dSetA r] at hsum
  omega

/-- **HEADLINE THEOREM 2A — `GeneralTNGenInv` Strictly Transcends EVERY Finite-Arity Calculus
(`GeneralTNGenInv_transcends_all_boundedArity`):**
For **EVERY `r : ℕ`**, there exists a purely Markovian DAG (`U = Empty`) identified by our single
unbounded-arity hypergraph calculus `GeneralTNGenInv` yet UNPROVABLE in `BoundedArityIdentifies r`! -/
theorem GeneralTNGenInv_transcends_all_boundedArity (r : ℕ) :
    ∃ (n : ℕ) (G : SemiMarkovianGraph (Fin n) Empty)
      (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n)),
      GeneralTNGenInvIdentifies G 𝒟 X Y ∧ ¬ BoundedArityIdentifies r G 𝒟 X Y := by
  let w : ℕ := max r 3
  have hw3 : 3 ≤ w := le_max_right r 3
  have hrw : r ≤ w := le_max_left r 3
  refine ⟨2 * w + 3, diamondGraph (2 * w + 1),
    diamondPremises (2 * w + 1) (diamondFam w), {vE (2 * w + 1)}, ∅, ?_, ?_⟩
  · refine diamond_GeneralTNGenInv_of_disjoint_coprime (2 * w + 1) (diamondFam w)
      (diamondSetA w) (diamondSetB w)
      (by rw [card_dSetA]; omega)
      (by rw [card_dSetB]; omega)
      (by rw [card_dSetA, card_dSetB]; omega)
      (disj_dSetA_B w)
      (by rw [card_dSetA, card_dSetB]
          have h1 : w + 1 - 1 = w := by omega
          have h2 : w - 1 + 1 = w := by omega
          rw [h1, ← h2]
          exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
      (fun i => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_self _ _)
  · intro hder
    exact diamondFam_not_boundedArity w hw3 (BoundedArityIdentifies.mono hrw hder)

/-- **HEADLINE THEOREM 2B — `GeneralTNGenInv` Strictly Transcends ANY Finite Basis of
Bounded-Arity Rules (`GeneralTNGenInv_transcends_any_finite_arity_basis`):**
For **EVERY finite list `ℛ`** of sound bounded-arity graphical/algebraic rules, there exists a
purely Markovian DAG identified by `GeneralTNGenInv` yet unprovable by EVERY rule in `ℛ`! -/
theorem GeneralTNGenInv_transcends_any_finite_arity_basis (ℛ : List BoundedArityRule) :
    ∃ (n : ℕ) (G : SemiMarkovianGraph (Fin n) Empty)
      (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n)),
      GeneralTNGenInvIdentifies G 𝒟 X Y ∧ ∀ ρ ∈ ℛ, ¬ ρ.derives G 𝒟 X Y := by
  obtain ⟨n, G, 𝒟, X, Y, hGen, hNot⟩ := GeneralTNGenInv_transcends_all_boundedArity (maxArity ℛ)
  refine ⟨n, G, 𝒟, X, Y, hGen, fun ρ hρ hder => ?_⟩
  have hle : ρ.arity ≤ maxArity ℛ := by
    unfold maxArity
    have hge : ∀ (m : List BoundedArityRule) (a : ℕ),
        a ≤ m.foldl (fun acc r => max acc r.arity) a := by
      intro m; induction m with
      | nil => intro a; exact le_rfl
      | cons hd tl iht => intro a; exact le_trans (le_max_left a hd.arity) (iht _)
    have aux : ∀ (l : List BoundedArityRule) (init : ℕ),
        (∀ x ∈ l, x.arity ≤ l.foldl (fun acc r => max acc r.arity) init) := by
      intro l
      induction l with
      | nil => intro _ _ hx; cases hx
      | cons hd tl ih =>
        intro init x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · exact le_trans (le_max_right init x.arity) (hge tl _)
        · exact ih (max init hd.arity) x htl
    exact aux ℛ 0 ρ hρ
  exact hNot (BoundedArityIdentifies.mono hle (ρ.bounded_by G 𝒟 X Y hder))

end TCGrandSynthesis
end Causality
