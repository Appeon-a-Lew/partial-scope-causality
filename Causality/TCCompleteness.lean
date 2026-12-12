import Causality.TransferCalculus
import Causality.MinCostInput
import Causality.TransferCounterexamples

/-!
# The transfer calculus TC as an inductive closure: soundness, and completeness for c-factor targets

The Track-1 transfer calculus `TC = R1 + R2 + R4 + R3 + HG` (Python: `research/track1/hc.py`,
`gtcore.py`) works on **atoms** `E(X, P) := Q(X, V \ P) = ∑_{P \ X} Q[P]` (c-factor marginals).
Here it is made precise as an inductive derivability predicate `TCDerivable G 𝒟 X P`.

## Rules (constructors of `TCDerivable`)
* `input`      : `(X_i, Y_i) ∈ 𝒟` (disjoint) gives the atom `(X_i, V \ Y_i)`.
* `empty`      : the trivial atom `(∅, P)` (value `1`; Python's `block_elem = None`).
* `canon_down`, `canon_up` : canonicalisation `(X, P) ↔ (X, Anc_{G[P]}(X))` (Python `canon`).
* `r1`         : marginalisation `(X, P) ⊢ (X', P)` for `X' ⊆ X`.
* `r2`         : latent-projected Tian split `(X, P) ⊢ (K, latProjBlock(P \ X, K))` for any union
                 `K` of latent-projected c-components of `X` (projecting out `P \ X`).
* `r4`         : positive division: for a latent-closed split `P = S₁ ⊔ S₂` whose cross parents are
                 all open (pure product), `(X, P)` and `[S₁]` give `[S₂]`.
* `r3`         : 3-block associativity (`r3_PGIdentifiable`).
* `hg`         : the hybrid-flip game over any latent-closed block partition (`hg_PGIdentifiable`).

## Main results
* `TCDerivable.sound`, `TCIdentifies.sound` : **soundness**: every TC-derivable atom is
  p-g-identifiable on all finite domains (positive models).
* `QXY_eq_block_mul_block` : the pure-product factorisation behind R4.
* `tcDerivable_of_goodInput` : a good input (latent-projected `ID_Single`) yields a TC derivation
  of `Q[S]` using only `input`, canonicalisation, R1 and R2 (simulating `ID_Single` on the
  latent projection).
* `tc_complete_singleCComp` : **completeness of TC for single c-component targets**:
  `PGIdentifiable G 𝒟 S (V \ S) ↔ TCDerivable G 𝒟 S S`.
* `tc_complete_cfactor` : **completeness of TC for every c-factor target** `Q[S]` (any number of
  c-components; HG with one move per c-component).
* `tc_complete_ancestral_target` : **completeness of TC for every target** `P_Y(X)` whose outcome
  set `X` is ancestral in `G[V \ Y]`.

These completeness results never need R3, R4, or a non-trivial HG path; they are therefore not
evidence for completeness of TC on general targets (Open Problem `op:tc`). They do use `r2` on a
*union* of latent-projected c-components (the Python R2 splits off single components).

* `signflip_separation_moves_all_roots`, `signflip_summary` : on the collider `A, B, C → D`, every
  separating pair for `{P_ABC(D), P_A(D), P_B(D), P_C(D)} ⊢? P(D)` changes all three root marginals
  (no single-table separating perturbation exists, on any domain).
-/

open scoped BigOperators

namespace Causality
namespace TCCompleteness

open CausalModel GeneralizedQ PartialScope TransferCalculus

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part A: the calculus -/

/-- **TC-derivability** of the atom `E(X, P) = Q(X, V \ P)` from the input family `𝒟`. -/
inductive TCDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  /-- An input `P_{Y_i}(X_i)` is the atom `(X_i, V \ Y_i)`. -/
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  /-- The trivial atom (`Q(∅, ·) = 1`). -/
  | empty (P : Finset V) : TCDerivable G 𝒟 ∅ P
  /-- Canonicalisation, shrinking `P` to `Anc_{G[P]}(X)`. -/
  | canon_down {X P : Finset V} : X ⊆ P → TCDerivable G 𝒟 X P →
      TCDerivable G 𝒟 X (G.ancIn P X)
  /-- Canonicalisation, enlarging `Anc_{G[P]}(X)` back to `P`. -/
  | canon_up {X P : Finset V} : X ⊆ P → TCDerivable G 𝒟 X (G.ancIn P X) →
      TCDerivable G 𝒟 X P
  /-- **R1** (marginalisation). -/
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCDerivable G 𝒟 X P → TCDerivable G 𝒟 X' P
  /-- **R2** (latent-projected Tian split). -/
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCDerivable G 𝒟 X P →
      TCDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  /-- **R4** (positive division along a pure-product latent-closed split `P = S₁ ⊔ S₂`). -/
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCDerivable G 𝒟 X (S₁ ∪ S₂) →
      TCDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  /-- **R3** (3-block associativity). -/
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCDerivable G 𝒟 X (A ∪ Mid ∪ L)
  /-- **HG** (hybrid-flip game over a latent-closed block partition). -/
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCDerivable G 𝒟 X (Finset.univ.biUnion S)

/-- A target `P_Y(X)` is **TC-identifiable** if its atom `(X, V \ Y)` is TC-derivable. -/
def TCIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCDerivable G 𝒟 X (Finset.univ \ Y)

/-! ### Part B: soundness -/

section Soundness

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

omit [Fintype U] [DecidableEq U] in
lemma compl_compl' (P : Finset V) : Finset.univ \ (Finset.univ \ P) = P := by
  ext v; simp

/-- `QXY ∅ (V \ P) = 1` in every model. -/
lemma QXY_empty_eq_one (M : CausalModel G D) (P : Finset V) (obs : ObsAssign D) :
    M.QXY ∅ (Finset.univ \ P) obs = 1 := by
  have hopen : openIdx G ∅ P P = ∅ := by
    ext v
    simp [openIdx, paSet]
  have h := blockQ_eq_one_of_open_empty M hopen obs
  unfold blockQ at h
  rwa [hopen] at h

/-- Canonicalisation identity: `Q(X, V \ P) = Q(X, V \ Anc_{G[P]}(X))` for `X ⊆ P`. -/
lemma QXY_canon (M : CausalModel G D) {X P : Finset V} (hXP : X ⊆ P) (obs : ObsAssign D) :
    M.QXY X (Finset.univ \ P) obs = M.QXY X (Finset.univ \ G.ancIn P X) obs := by
  have hdisj : Disjoint X (Finset.univ \ P) :=
    Finset.disjoint_right.mpr (fun v hv hvX => (Finset.mem_sdiff.mp hv).2 (hXP hvX))
  have h := PGIDHorizon.QXY_eq_QXY_sdiff_anc M hdisj obs
  rwa [compl_compl'] at h

/-- `sumOver Z f` only depends on the coordinates of `T \ Z` when `f` only depends on `T`. -/
lemma sumOver_congr_dep {Z T : Finset V} {f : ObsAssign D → ℝ}
    (hf : ∀ o o', AgreeOn T o o' → f o = f o') :
    ∀ {o o' : ObsAssign D}, AgreeOn (T \ Z) o o' → sumOver Z f o = sumOver Z f o' := by
  induction Z using Finset.induction_on with
  | empty =>
    intro o o' h
    rw [sumOver_empty, sumOver_empty]
    exact hf o o' (fun v hv => h v (by simpa using hv))
  | @insert w Z hw ih =>
    intro o o' h
    rw [sumOver_insert' hw, sumOver_insert' hw]
    apply Finset.sum_congr rfl
    intro val _
    apply ih
    intro v hv
    obtain ⟨hvT, hvZ⟩ := Finset.mem_sdiff.mp hv
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw, Function.update_of_ne hvw]
      exact h v (Finset.mem_sdiff.mpr ⟨hvT, by simp [hvw, hvZ]⟩)

/-- `Q[S]` only depends on the coordinates of `S ∪ pa(S)`. -/
lemma Q_dep (M : CausalModel G D) (S : Finset V) :
    ∀ o o', AgreeOn (S ∪ paSet G S) o o' → M.Q S o = M.Q S o' := by
  intro o o' h
  apply M.Q_depends_on_set_and_pa S
  · intro v hv; exact h v (Finset.mem_union_left _ hv)
  · intro v hv w hw
    exact h w (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, hw⟩))

/-- **Pure-product factorisation (the identity behind R4).** If `P = S₁ ⊔ S₂` is latent-closed and
every cross parent is open (in `X`), then `Q(X, V \ P) = [S₁] · [S₂]`. -/
theorem QXY_eq_block_mul_block (M : CausalModel G D) {X S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) (hlat : NoCrossLatent G S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X)
    (obs : ObsAssign D) :
    M.QXY X (Finset.univ \ (S₁ ∪ S₂)) obs =
      blockQ M X (S₁ ∪ S₂) S₁ obs * blockQ M X (S₁ ∪ S₂) S₂ obs := by
  -- open index sets reduce to `S_i ∩ X`
  have hopen1 : openIdx G X (S₁ ∪ S₂) S₁ = S₁ ∩ X := by
    ext v
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv1, hvX | ⟨y, ⟨hy12, hy1⟩, hdir⟩⟩
      · exact ⟨hv1, hvX⟩
      · rcases hy12 with hy | hy
        · exact absurd hy hy1
        · exact ⟨hv1, h21 y hy v hv1 hdir⟩
    · rintro ⟨hv1, hvX⟩; exact ⟨hv1, Or.inl hvX⟩
  have hopen2 : openIdx G X (S₁ ∪ S₂) S₂ = S₂ ∩ X := by
    ext v
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv2, hvX | ⟨y, ⟨hy12, hy2⟩, hdir⟩⟩
      · exact ⟨hv2, hvX⟩
      · rcases hy12 with hy | hy
        · exact ⟨hv2, h12 y hy v hv2 hdir⟩
        · exact absurd hy hy2
    · rintro ⟨hv2, hvX⟩; exact ⟨hv2, Or.inl hvX⟩
  rw [blockQ_eq_sumOver, blockQ_eq_sumOver, hopen1, hopen2, target_eq_sumOver]
  have hs1 : S₁ \ (S₁ ∩ X) = S₁ \ X := by ext v; simp
  have hs2 : S₂ \ (S₂ ∩ X) = S₂ \ X := by ext v; simp
  rw [hs1, hs2]
  have hsplit : (S₁ ∪ S₂) \ X = (S₁ \ X) ∪ (S₂ \ X) := Finset.union_sdiff_distrib S₁ S₂ X
  have hd : Disjoint (S₁ \ X) (S₂ \ X) :=
    Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
  have hQ : ∀ o, M.Q (S₁ ∪ S₂) o = M.Q S₁ o * M.Q S₂ o :=
    fun o => M.Q_union_of_no_cross_confounder hdisj hlat o
  rw [hsplit, sumOver_union hd]
  -- inner sum over `S₂ \ X`: pull out `Q[S₁]`
  have hinner : ∀ o, sumOver (S₂ \ X) (M.Q (S₁ ∪ S₂)) o =
      M.Q S₁ o * sumOver (S₂ \ X) (M.Q S₂) o := by
    intro o
    rw [← sumOver_mul_indep o]
    · exact sumOver_congr (fun o' _ => hQ o')
    · intro o' hag
      apply Q_dep M S₁ o' o
      intro v hv
      apply hag v
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hvZ
      obtain ⟨hv2, hvX⟩ := Finset.mem_sdiff.mp hvZ
      rcases Finset.mem_union.mp hv with hv1 | hpa
      · exact Finset.disjoint_left.mp hdisj hv1 hv2
      · obtain ⟨_, y, hy, hdir⟩ := Finset.mem_filter.mp hpa
        exact hvX (h12 y hy v hv2 hdir)
  rw [show sumOver (S₁ \ X) (sumOver (S₂ \ X) (M.Q (S₁ ∪ S₂))) obs =
      sumOver (S₁ \ X) (fun o => M.Q S₁ o * sumOver (S₂ \ X) (M.Q S₂) o) obs from
      sumOver_congr (fun o _ => hinner o)]
  -- outer sum over `S₁ \ X`: pull out the `S₂`-block, which does not read `S₁ \ X`
  rw [show (fun o => M.Q S₁ o * sumOver (S₂ \ X) (M.Q S₂) o) =
      (fun o => sumOver (S₂ \ X) (M.Q S₂) o * M.Q S₁ o) from funext (fun o => mul_comm _ _)]
  rw [sumOver_mul_indep obs, mul_comm]
  intro o hag
  apply sumOver_congr_dep (T := S₂ ∪ paSet G S₂) (Q_dep M S₂)
  intro v hv
  obtain ⟨hvT, hvZ2⟩ := Finset.mem_sdiff.mp hv
  apply hag v
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hvZ
  obtain ⟨hv1, hvX⟩ := Finset.mem_sdiff.mp hvZ
  rcases Finset.mem_union.mp hvT with hv2 | hpa
  · exact Finset.disjoint_left.mp hdisj hv1 hv2
  · obtain ⟨_, y, hy, hdir⟩ := Finset.mem_filter.mp hpa
    exact hvX (h21 y hy v hv1 hdir)

/-- **Soundness of TC.** Every TC-derivable atom `(X, P)` is p-g-identifiable:
`Q(X, V \ P)` agrees between any two positive models agreeing on `𝒟`, on every finite domain. -/
theorem TCDerivable.sound {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TCDerivable G 𝒟 X P) : PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp hdisj =>
    intro Dom M₁ M₂ _ _ heq obs
    rw [compl_compl']
    exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs
    rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]
    exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]
    exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT
    exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr

/-- **Soundness of TC for targets.** -/
theorem TCIdentifies.sound {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : TCIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCDerivable.sound h
  rwa [compl_compl'] at this

/-- TC-derivability is monotone in the input family. -/
theorem TCDerivable.mono {𝒟 𝒟' : Finset (Finset V × Finset V)} (hsub : 𝒟 ⊆ 𝒟')
    {X P : Finset V} (h : TCDerivable G 𝒟 X P) : TCDerivable G 𝒟' X P := by
  induction h with
  | input hp hd => exact TCDerivable.input (hsub hp) hd
  | empty P => exact TCDerivable.empty P
  | canon_down hXP _ ih => exact TCDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCDerivable.r2 C hXP hanc ih
  | r4 hdisj hlat h12 h21 _ _ ihT ih1 => exact TCDerivable.r4 hdisj hlat h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCDerivable.hg X 𝒥 hP ih hr

end Soundness

/-! ### Part C: flip paths through singleton moves -/

section Path

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- If every singleton is a legal move, the hybrid-flip game is won (flip one block at a time). -/
lemma singleton_flip_path {ok : Finset ι → Prop} (hok : ∀ i, ok {i}) :
    Relation.ReflTransGen (FlipStep ok) (fun _ => false) (fun _ => true) := by
  have key : ∀ F : Finset ι,
      Relation.ReflTransGen (FlipStep ok) (fun i => decide (i ∉ F)) (fun _ => true) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : (fun i : ι => decide (i ∉ (∅ : Finset ι))) = fun _ => true := by
        funext i; simp
      rw [this]
    | @insert a F ha ih =>
      refine Relation.ReflTransGen.head ?_ ih
      refine ⟨{a}, false, hok a, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_singleton.mp hi]
        simp
      · funext i
        by_cases hi : i = a
        · subst hi; simp [flipOn, ha]
        · simp [flipOn, hi]
  have h := key Finset.univ
  have e : (fun i : ι => decide (i ∉ (Finset.univ : Finset ι))) = fun _ => false := by
    funext i; simp
  rwa [e] at h

end Path

/-! ### Part D: c-factor targets with several c-components (HG, one move per c-component) -/

section CFactor

variable {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}

/-- If every c-component `Q[C]` of `S` is TC-derivable, so is `Q[S]` (HG with singleton moves). -/
theorem tcDerivable_of_ccomps {S : Finset V}
    (h : ∀ C ∈ G.ccomps S, TCDerivable G 𝒟 C C) : TCDerivable G 𝒟 S S := by
  classical
  let B : {C // C ∈ G.ccomps S} → Finset V := fun i => i.val
  have hP : BlockPartition G B := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      exact G.ccomps_pairwiseDisjoint S i.2 j.2 hne
    · intro i j hij u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      have hdisj : Disjoint i.val j.val := G.ccomps_pairwiseDisjoint S i.2 j.2 hne
      have hab : a ≠ b := fun e => Finset.disjoint_left.mp hdisj ha (e ▸ hb)
      have hbS : b ∈ S \ i.val :=
        Finset.mem_sdiff.mpr ⟨G.ccomps_subset j.2 hb, fun hbi => Finset.disjoint_left.mp hdisj hbi hb⟩
      have hno := G.ccomp_no_cross_confounder i.2 (u := u) ha hbS
      rcases hua with h1 | h1 <;> rcases hub with h2 | h2
      · exact hab (h1.symm.trans h2)
      · exact hno (Or.inl ⟨h1, h2⟩)
      · exact hno (Or.inr ⟨h2, h1⟩)
      · exact hab (h1.symm.trans h2)
  have hU : Finset.univ.biUnion B = S := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B]
    constructor
    · rintro ⟨i, hi⟩; exact G.ccomps_subset i.2 hi
    · intro hv
      have := G.ccomps_biUnion S
      rw [← this] at hv
      obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv
      exact ⟨⟨C, hC⟩, hvC⟩
  have hg := TCDerivable.hg (𝒟 := 𝒟) (S := B) S
    (Finset.univ.image (fun i => ({i} : Finset {C // C ∈ G.ccomps S}))) hP ?_
    (singleton_flip_path (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · rwa [hU] at hg
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    rw [hU, Finset.singleton_biUnion]
    have hsub : i.val ⊆ S := G.ccomps_subset i.2
    have ho : openIdx G S S (B i) = B i := by
      ext v
      simp only [openIdx, Finset.mem_inter, Finset.mem_union, B]
      exact ⟨fun h => h.1, fun h => ⟨h, Or.inl (hsub h)⟩⟩
    rw [ho]
    exact h i.val i.2

end CFactor

/-! ### Part E: simulating latent-projected `ID_Single` by R1 + canonicalisation + R2 -/

section SingleCComp

open SingleInputLatProj MultiInputSingleCComp

variable {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}

/-- Path lifting: a directed path in `G[P]` from `z` to `b ∈ B`, with `P \ A ⊆ W`, either starts in
`B` (when `z ∈ A`, using that `B` is closed under latent-projected parents inside `A`) or reaches `B`
through `W`. -/
lemma path_lift {W A B P : Finset V} {b : V} (hPA : P \ A ⊆ W) (hbB : b ∈ B) (_hBA : B ⊆ A)
    (hanc : ∀ x ∈ A, ∀ y ∈ B, SingleInputLatProj.latProjDir G W x y → x ∈ B) :
    ∀ z, Relation.ReflTransGen (G.dirIn P) z b →
      (∃ a' ∈ B, reachVia G W z a') ∧ (z ∈ A → z ∈ B) := by
  intro z hz
  refine Relation.ReflTransGen.head_induction_on hz ⟨⟨b, hbB, Relation.ReflTransGen.refl⟩,
    fun _ => hbB⟩ ?_
  intro p q hpq _ ih
  obtain ⟨⟨a', ha'B, hqa'⟩, _⟩ := ih
  by_cases hpA : p ∈ A
  · have hne : p ≠ a' := by
      intro e
      subst e
      exact G.acyclic p (Relation.TransGen.head' hpq.2.2 (reachVia_reflTransGen_dir hqa'))
    have hpB : p ∈ B := hanc p hpA a' ha'B ⟨hne, q, hpq.2.2, hqa'⟩
    exact ⟨⟨p, hpB, Relation.ReflTransGen.refl⟩, fun _ => hpB⟩
  · have hpW : p ∈ W := hPA (Finset.mem_sdiff.mpr ⟨hpq.1, hpA⟩)
    exact ⟨⟨a', ha'B, Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqa'⟩, fun h => absurd h hpA⟩

/-- **A good input yields a TC derivation of `Q[S]`** (only `input`, `canon_down`, `r1`, `r2`). -/
theorem tcDerivable_of_goodInput {S : Finset V} {p : Finset V × Finset V}
    (hp : p ∈ 𝒟) (hdisj : Disjoint p.1 p.2) (hgood : GoodInput G S p) :
    TCDerivable G 𝒟 S S := by
  classical
  obtain ⟨hSX, hpa, hid⟩ := hgood
  set X₁ := p.1 with hX₁
  set Y₁ := p.2 with hY₁
  set Glp := latProjGraph G X₁ Y₁
  set S_lp : Finset (Vlp X₁) := S.subtype (· ∈ X₁)
  set D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  set W₁ := D₁ \ X₁
  have hXD : X₁ ⊆ D₁ := G.subset_ancIn (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩)
  have himg_univ : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
  have hinv : ∀ n : ℕ,
      S_lp ⊆ (idStep Glp S_lp)^[n] Finset.univ ∧
      ∃ P : Finset V, ((idStep Glp S_lp)^[n] Finset.univ).image Subtype.val ⊆ P ∧ P ⊆ D₁ ∧
        P ∩ X₁ = ((idStep Glp S_lp)^[n] Finset.univ).image Subtype.val ∧
        G.ancIn P (((idStep Glp S_lp)^[n] Finset.univ).image Subtype.val) = P ∧
        TCDerivable G 𝒟 (((idStep Glp S_lp)^[n] Finset.univ).image Subtype.val) P := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [himg_univ]
      refine ⟨Finset.subset_univ _, D₁, hXD, Finset.Subset.rfl, Finset.inter_eq_right.mpr hXD,
        PGIDHorizon.ancIn_ancIn G _ X₁, ?_⟩
      exact TCDerivable.canon_down (fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩)
        (TCDerivable.input hp hdisj)
    | succ n ih =>
      obtain ⟨hSA_lp, P_A, hAP, hPD, hPX, _, hderA⟩ := ih
      rw [Function.iterate_succ_apply']
      set A_lp := (idStep Glp S_lp)^[n] Finset.univ
      set B_lp := Glp.ancIn A_lp S_lp
      set C_lp := Glp.ccompOfSet B_lp S_lp
      have hC_def : idStep Glp S_lp A_lp = C_lp := rfl
      rw [hC_def]
      set A := A_lp.image Subtype.val
      set B := B_lp.image Subtype.val
      set C := C_lp.image Subtype.val
      have hS_B : S_lp ⊆ B_lp := Glp.subset_ancIn hSA_lp
      have hS_C : S_lp ⊆ C_lp := Glp.subset_ccompOfSet hS_B
      have hBA_lp : B_lp ⊆ A_lp := Glp.ancIn_subset A_lp S_lp
      have hCB_lp : C_lp ⊆ B_lp := Glp.ccompOfSet_subset B_lp S_lp
      have hBA : B ⊆ A := Finset.image_subset_image hBA_lp
      have hCB : C ⊆ B := Finset.image_subset_image hCB_lp
      have hBP_A : B ⊆ P_A := hBA.trans hAP
      set P_B := G.ancIn P_A B
      have hB_PB : B ⊆ P_B := G.subset_ancIn hBP_A
      have hPB_PA : P_B ⊆ P_A := G.ancIn_subset P_A B
      have hWA : P_A \ A ⊆ W₁ := by
        intro w hw
        obtain ⟨hwP, hwA⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨hPD hwP, fun hwX => hwA ?_⟩
        rw [← hPX]; exact Finset.mem_inter.mpr ⟨hwP, hwX⟩
      -- `B` is closed under latent-projected parents inside `A`
      have hanc : ∀ x ∈ A, ∀ y ∈ B, SingleInputLatProj.latProjDir G W₁ x y → x ∈ B := by
        intro x hx y hy hdir
        obtain ⟨hxX, hxA⟩ := MinCostInput.mem_img.mp hx
        obtain ⟨hyX, hyB⟩ := MinCostInput.mem_img.mp hy
        have hd : Glp.dir ⟨x, hxX⟩ ⟨y, hyX⟩ := hdir
        exact MinCostInput.mem_img.mpr ⟨hxX, Glp.ancIn_closed hxA hyB hd⟩
      have hPB_X : P_B ∩ X₁ = B := by
        apply Finset.Subset.antisymm
        · intro x hx
          obtain ⟨hxPB, hxX⟩ := Finset.mem_inter.mp hx
          have hxA : x ∈ A := by
            rw [← hPX]; exact Finset.mem_inter.mpr ⟨hPB_PA hxPB, hxX⟩
          obtain ⟨b, hb, _, hpath⟩ := G.mem_ancIn_iff.mp hxPB
          exact (path_lift hWA (Finset.mem_inter.mp hb).1 hBA hanc x hpath).2 hxA
        · intro x hx
          exact Finset.mem_inter.mpr ⟨hB_PB hx, MinCostInput.img_sub B_lp hx⟩
      have hderB : TCDerivable G 𝒟 B P_B :=
        TCDerivable.canon_down hBP_A (TCDerivable.r1 hAP hBA hderA)
      have hPB_anc : G.ancIn P_B B = P_B := PGIDHorizon.ancIn_ancIn G P_A B
      have hWB : P_B \ B ⊆ W₁ := by
        intro w hw
        obtain ⟨hwP, hwB⟩ := Finset.mem_sdiff.mp hw
        refine Finset.mem_sdiff.mpr ⟨hPD (hPB_PA hwP), fun hwX => hwB ?_⟩
        rw [← hPB_X]; exact Finset.mem_inter.mpr ⟨hwP, hwX⟩
      -- the `G_lp` c-component `C` is a union of latent-projected c-components over `P_B \ B`
      have hcc : PGIDHorizon.latProjCCompOfSet G (P_B \ B) B C = C := by
        apply Finset.Subset.antisymm
        · intro y hy
          obtain ⟨x, hx, hpath⟩ := (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy
          clear hy
          induction hpath with
          | refl => exact (Finset.mem_inter.mp hx).1
          | @tail b c _ hbc ihb =>
            obtain ⟨hbB, hcB, hbi⟩ := hbc
            have hbC := ihb
            obtain ⟨hbX, hbC_lp⟩ := MinCostInput.mem_img.mp hbC
            obtain ⟨hcX, hcB_lp⟩ := MinCostInput.mem_img.mp hcB
            have hbB_lp : (⟨b, hbX⟩ : Vlp X₁) ∈ B_lp := hCB_lp hbC_lp
            have hbi1 : latProjBi G W₁ b c := PGIDHorizon.latProjBi_mono G hWB hbi
            have hadj : Glp.biAdjIn B_lp ⟨b, hbX⟩ ⟨c, hcX⟩ :=
              ⟨hbB_lp, hcB_lp, ⟨(⟨b, hbX⟩, ⟨c, hcX⟩), hbi1⟩, Or.inl ⟨rfl, rfl⟩⟩
            obtain ⟨x0, hx0, hp0⟩ := Glp.mem_ccompOfSet_iff.mp hbC_lp
            exact MinCostInput.mem_img.mpr ⟨hcX,
              Glp.mem_ccompOfSet_iff.mpr ⟨x0, hx0, Relation.ReflTransGen.tail hp0 hadj⟩⟩
        · intro y hy
          exact PGIDHorizon.inter_subset_latProjCCompOfSet G (P_B \ B) B C
            (Finset.mem_inter.mpr ⟨hy, hCB hy⟩)
      have hderC := TCDerivable.r2 (𝒟 := 𝒟) C hB_PB hPB_anc hderB
      rw [hcc] at hderC
      set P_C := latProjBlock G (P_B \ B) C
      have hC_PC : C ⊆ P_C := PGIDHorizon.subset_latProjBlock G (P_B \ B) C
      have hPC_PB : P_C ⊆ P_B := by
        intro v hv
        simp only [P_C, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
        rcases hv with hvC | ⟨hvW, _⟩
        · exact hB_PB (hCB hvC)
        · exact (Finset.mem_sdiff.mp hvW).1
      have hPC_X : P_C ∩ X₁ = C := by
        apply Finset.Subset.antisymm
        · intro v hv
          obtain ⟨hvP, hvX⟩ := Finset.mem_inter.mp hv
          simp only [P_C, latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP
          rcases hvP with hvC | ⟨hvW, _⟩
          · exact hvC
          · obtain ⟨hvPB, hvB⟩ := Finset.mem_sdiff.mp hvW
            exact absurd (hPB_X ▸ Finset.mem_inter.mpr ⟨hvPB, hvX⟩) hvB
        · intro v hv
          exact Finset.mem_inter.mpr ⟨hC_PC hv, MinCostInput.img_sub C_lp hv⟩
      exact ⟨hS_C, P_C, hC_PC, hPC_PB.trans (hPB_PA.trans hPD), hPC_X,
        PGIDHorizon.ancIn_latProjBlock_eq_self G (P_B \ B) C, hderC⟩
  -- after `|X₁|` steps the iteration has reached `S_lp`
  unfold ID_Single ID_Single_In at hid
  simp only [decide_eq_true_eq] at hid
  obtain ⟨_, hfinal⟩ := hid
  obtain ⟨_, P_S, hSP, hPD, hPX, hAncS, hderS⟩ := hinv (Fintype.card (Vlp X₁))
  rw [hfinal, MinCostInput.img_subtype hSX] at hSP hPX hAncS hderS
  -- because `paOut G S ⊆ X₁ ∪ Y₁`, the block of `S` is `S` itself
  have hPS_eq : P_S = S := by
    apply Finset.Subset.antisymm _ hSP
    intro w hwP
    by_contra hwNotS
    have hwAnc : w ∈ G.ancIn P_S S := hAncS.symm ▸ hwP
    obtain ⟨s, hs, _, hpath⟩ := G.mem_ancIn_iff.mp hwAnc
    have hsS : s ∈ S := (Finset.mem_inter.mp hs).1
    have hex_edge : ∀ a, Relation.ReflTransGen (G.dirIn P_S) a s → a ∉ S →
        ∃ q ∈ P_S, q ∉ S ∧ ∃ s' ∈ S, G.dir q s' := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hsS h) ?_
      intro q r hqr _ ih hqNotS
      by_cases hrS : r ∈ S
      · exact ⟨q, hqr.1, hqNotS, r, hrS, hqr.2.2⟩
      · exact ih hrS
    obtain ⟨q, hqP, hqNotS, s', hs'S, hdir⟩ := hex_edge w hpath hwNotS
    have hq_pa : q ∈ paOut G S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqNotS, s', hs'S, hdir⟩
    have hq_XY : q ∈ X₁ ∪ Y₁ := hpa hq_pa
    have hq_notY : q ∉ Y₁ :=
      (Finset.mem_sdiff.mp (G.ancIn_subset (Finset.univ \ Y₁) X₁ (hPD hqP))).2
    have hqX : q ∈ X₁ := (Finset.mem_union.mp hq_XY).resolve_right hq_notY
    exact hqNotS (hPX ▸ Finset.mem_inter.mpr ⟨hqP, hqX⟩)
  rwa [hPS_eq] at hderS

/-- **Completeness of TC for single c-component targets.** For a single c-component `S` and any
family of disjoint inputs, `Q[S]` is p-g-identifiable on all finite domains iff it is TC-derivable
(in fact by `input`, canonicalisation, R1 and R2 alone). -/
theorem tc_complete_singleCComp {S : Finset V} (hS : G.IsSingleCComp S)
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G 𝒟 S (Finset.univ \ S) ↔ TCDerivable G 𝒟 S S := by
  constructor
  · intro hid
    obtain ⟨p, hp, hgood⟩ := PGIdentifiable_multi_complete hS hDisj hid
    exact tcDerivable_of_goodInput hp (hDisj p hp) hgood
  · exact TCDerivable.sound

/-- **Completeness of TC for every c-factor target `Q[S]`** (any number of c-components). -/
theorem tc_complete_cfactor {S : Finset V} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G 𝒟 S (Finset.univ \ S) ↔ TCDerivable G 𝒟 S S := by
  constructor
  · intro hid
    apply tcDerivable_of_ccomps
    intro C hC
    have hidC : PGIdentifiable G 𝒟 C (Finset.univ \ C) := by
      intro Dom M₁ M₂ h₁ h₂ heq obs
      rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
      refine CausalModel.Q_ccomp_eq_of_Q_eq h₁ h₂ hC (fun o => ?_) obs
      have := hid Dom M₁ M₂ h₁ h₂ heq o
      rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this
    exact (tc_complete_singleCComp (G.ccomps_isSingleCComp hC) hDisj).mp hidC
  · exact TCDerivable.sound

/-- **Completeness of TC for every target `P_Y(X)` whose outcome set is ancestral in `G[V \ Y]`**
(`Anc_{G[V \ Y]}(X) = X`): `P_Y(X)` is p-g-identifiable iff it is TC-identifiable. -/
theorem tc_complete_ancestral_target {X Y : Finset V} (hXY : Disjoint X Y)
    (hanc : G.ancIn (Finset.univ \ Y) X = X) (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G 𝒟 X Y ↔ TCIdentifies G 𝒟 X Y := by
  have hXV : X ⊆ Finset.univ \ Y := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hXY hx⟩
  have hsem : PGIdentifiable G 𝒟 X Y ↔ PGIdentifiable G 𝒟 X (Finset.univ \ X) := by
    have e : ∀ {Dom : ObsDomain V} (M : CausalModel G Dom) (obs : ObsAssign Dom),
        M.QXY X Y obs = M.QXY X (Finset.univ \ X) obs := by
      intro Dom M obs
      rw [PGIDHorizon.QXY_eq_QXY_sdiff_anc M hXY obs, hanc]
    constructor
    · intro h Dom M₁ M₂ h₁ h₂ heq obs
      rw [← e M₁, ← e M₂]; exact h Dom M₁ M₂ h₁ h₂ heq obs
    · intro h Dom M₁ M₂ h₁ h₂ heq obs
      rw [e M₁, e M₂]; exact h Dom M₁ M₂ h₁ h₂ heq obs
  rw [hsem, tc_complete_cfactor hDisj]
  unfold TCIdentifies
  constructor
  · intro h
    have h' := TCDerivable.canon_up (𝒟 := 𝒟) hXV (by rw [hanc]; exact h)
    exact h'
  · intro h
    have h' := TCDerivable.canon_down hXV h
    rwa [hanc] at h'

end SingleCComp

/-! ### Part F: a concrete TC derivation (the chain bridge, via R3) -/

section Example

open MultiInputCase4 in
/-- The chain-bridge target `P(C)` on `A → B → C` from `{P(B), P_A(B), P_A(C)}` is TC-identifiable:
an explicit derivation by `input`, `canon_down` and one `r3` step. -/
theorem chain3_bridge_TCIdentifies :
    TCIdentifies chain3Graph bridgeInputs ({2} : Finset (Fin 3)) ∅ := by
  have hAM : TCDerivable chain3Graph bridgeInputs
      (openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) ({0} ∪ {1})) ({0} ∪ {1}) := by
    have h0 : TCDerivable chain3Graph bridgeInputs ({1} : Finset (Fin 3)) (Finset.univ \ ∅) :=
      TCDerivable.input (p := ({1}, ∅)) (by decide) (by decide)
    have h1 := TCDerivable.canon_down (by decide) h0
    have e1 : chain3Graph.ancIn (Finset.univ \ ∅) ({1} : Finset (Fin 3)) = {0} ∪ {1} := by decide
    have e2 : openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) ({0} ∪ {1}) = ({1} : Finset (Fin 3)) := by
      decide
    rw [e1] at h1; rw [e2]; exact h1
  have hML : TCDerivable chain3Graph bridgeInputs
      (openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) ({1} ∪ {2})) ({1} ∪ {2}) := by
    have h0 : TCDerivable chain3Graph bridgeInputs ({2} : Finset (Fin 3)) (Finset.univ \ {0}) :=
      TCDerivable.input (p := ({2}, {0})) (by decide) (by decide)
    have e1 : (Finset.univ \ {0} : Finset (Fin 3)) = {1} ∪ {2} := by decide
    have e2 : openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) ({1} ∪ {2}) = ({2} : Finset (Fin 3)) := by
      decide
    rw [e1] at h0; rw [e2]; exact h0
  have hM : TCDerivable chain3Graph bridgeInputs
      (openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) {1}) {1} := by
    have h0 : TCDerivable chain3Graph bridgeInputs ({1} : Finset (Fin 3)) (Finset.univ \ {0}) :=
      TCDerivable.input (p := ({1}, {0})) (by decide) (by decide)
    have h1 := TCDerivable.canon_down (by decide) h0
    have e1 : chain3Graph.ancIn (Finset.univ \ {0}) ({1} : Finset (Fin 3)) = {1} := by decide
    have e2 : openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) {1} = ({1} : Finset (Fin 3)) := by decide
    rw [e1] at h1; rw [e2]; exact h1
  have h := TCDerivable.r3 (by decide) (by decide) (by decide) (fun u => u.elim) (fun u => u.elim)
    (fun u => u.elim) hAM hML hM
  have e : (Finset.univ \ ∅ : Finset (Fin 3)) = {0} ∪ {1} ∪ {2} := by decide
  unfold TCIdentifies; rw [e]; exact h

end Example

/-! ### Part G: no single-table (or two-table) separating pair for the collider sign-flip family

On `A, B, C → D`, the family `{P_ABC(D), P_C(D), P_B(D), P_A(D)}` does not identify `P(D)`
(`collider4_signflip_not_PGIdentifiable`). Adjoining any one root marginal `P(R)` makes `P(D)`
TC-identifiable (one R3 / horizon-composition step `P(D) = ∑_r P(r) P_r(D)`). Hence **every**
separating pair of positive models, on every finite domain, differs in all three root marginals,
while the `D`-table `P(D | A,B,C) = P_ABC(D)` is an input: a separating structure that perturbs a
single table, or two tables, does not exist for this TC-non-identifiable pair. -/

section SignFlip

open TransferCounterexamples

/-- Helper: with `P(r)` and `P_r(D)` available (root `r`), `P(D)` is TC-identifiable on the collider. -/
lemma collider4_root_TC (r : Fin 4) (hr : r ≠ 3) (𝒟 : Finset (Finset (Fin 4) × Finset (Fin 4)))
    (h1 : (({r} : Finset (Fin 4)), (∅ : Finset (Fin 4))) ∈ 𝒟)
    (h2 : (({3} : Finset (Fin 4)), ({r} : Finset (Fin 4))) ∈ 𝒟) :
    TCIdentifies collider4Graph 𝒟 ({3} : Finset (Fin 4)) ∅ := by
  set L : Finset (Fin 4) := Finset.univ \ {r}
  have hAM : TCDerivable collider4Graph 𝒟
      (openIdx collider4Graph {3} ({r} ∪ ∅ ∪ L) ({r} ∪ ∅)) ({r} ∪ ∅) := by
    have h0 : TCDerivable collider4Graph 𝒟 ({r} : Finset (Fin 4)) (Finset.univ \ ∅) :=
      TCDerivable.input (p := ({r}, ∅)) h1 (by simp)
    have h1' := TCDerivable.canon_down (by simp) h0
    have e1 : collider4Graph.ancIn (Finset.univ \ ∅) ({r} : Finset (Fin 4)) = {r} ∪ ∅ := by
      fin_cases r <;> first | decide | exact absurd rfl hr
    have e2 : openIdx collider4Graph {3} ({r} ∪ ∅ ∪ L) ({r} ∪ ∅) = ({r} : Finset (Fin 4)) := by
      simp only [L]; fin_cases r <;> decide
    rw [e1] at h1'; rw [e2]; exact h1'
  have hML : TCDerivable collider4Graph 𝒟
      (openIdx collider4Graph {3} ({r} ∪ ∅ ∪ L) (∅ ∪ L)) (∅ ∪ L) := by
    have h0 : TCDerivable collider4Graph 𝒟 ({3} : Finset (Fin 4)) (Finset.univ \ {r}) :=
      TCDerivable.input (p := ({3}, {r})) h2 (by
        fin_cases r <;> first | decide | exact absurd rfl hr)
    have e2 : openIdx collider4Graph {3} ({r} ∪ ∅ ∪ L) (∅ ∪ L) = ({3} : Finset (Fin 4)) := by
      simp only [L]; fin_cases r <;> first | decide | exact absurd rfl hr
    rw [e2, Finset.empty_union]; exact h0
  have hM : TCDerivable collider4Graph 𝒟
      (openIdx collider4Graph {3} ({r} ∪ ∅ ∪ L) ∅) ∅ := by
    have e : openIdx collider4Graph {3} ({r} ∪ ∅ ∪ L) ∅ = ∅ := by
      simp [openIdx]
    rw [e]; exact TCDerivable.empty ∅
  have h := TCDerivable.r3 (by simp) (by simp [L]) (by simp) (fun u => u.elim) (fun u => u.elim)
    (fun u => u.elim) hAM hML hM
  have e : (Finset.univ \ ∅ : Finset (Fin 4)) = {r} ∪ ∅ ∪ L := by
    ext v; by_cases hv : v = r <;> simp [L, hv]
  unfold TCIdentifies; rw [e]; exact h

/-- **Every separating pair for the sign-flip family moves all three root marginals.** For any two
positive models (any finite domains) that agree on `{P_ABC(D), P_C(D), P_B(D), P_A(D)}` and
disagree on `P(D)`, the marginals `P(A)`, `P(B)` and `P(C)` all differ (and `P(D | A,B,C)` is an
input). So no separating pair changes a single table, or only two. Such pairs exist
(`collider4_signflip_not_PGIdentifiable`). -/
theorem signflip_separation_moves_all_roots {Dom : ObsDomain (Fin 4)}
    (M₁ M₂ : CausalModel collider4Graph Dom) (h₁ : M₁.IsPositive) (h₂ : M₂.IsPositive)
    (heq : ∀ p ∈ flip_Inputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs)
    (hT : ∃ obs, M₁.QXY {3} ∅ obs ≠ M₂.QXY {3} ∅ obs) :
    ∀ r : Fin 4, r ≠ 3 → ∃ obs, M₁.QXY {r} ∅ obs ≠ M₂.QXY {r} ∅ obs := by
  intro r hr
  by_contra hall
  push Not at hall
  have hmem2 : (({3} : Finset (Fin 4)), ({r} : Finset (Fin 4))) ∈ insert ({r}, ∅) flip_Inputs := by
    apply Finset.mem_insert_of_mem
    fin_cases r <;> first | decide | exact absurd rfl hr
  have hid := (collider4_root_TC r hr (insert ({r}, ∅) flip_Inputs) (Finset.mem_insert_self _ _)
    hmem2).sound
  obtain ⟨obs, hne⟩ := hT
  apply hne
  refine hid Dom M₁ M₂ h₁ h₂ ?_ obs
  intro p hp o
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact hall o
  · exact heq p hp o

/-- The sign-flip pair is TC-non-identifiable-and-non-identifiable, yet becomes TC-identifiable
after adjoining any single root marginal. -/
theorem signflip_summary :
    ¬ PGIdentifiable collider4Graph flip_Inputs ({3} : Finset (Fin 4)) ∅ ∧
    ∀ r : Fin 4, r ≠ 3 →
      TCIdentifies collider4Graph (insert ({r}, ∅) flip_Inputs) ({3} : Finset (Fin 4)) ∅ := by
  refine ⟨collider4_signflip_not_PGIdentifiable, fun r hr => ?_⟩
  apply collider4_root_TC r hr _ (Finset.mem_insert_self _ _)
  apply Finset.mem_insert_of_mem
  fin_cases r <;> first | decide | exact absurd rfl hr

end SignFlip

end TCCompleteness
end Causality

