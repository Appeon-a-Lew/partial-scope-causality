import Causality.MultiInputCase4
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Transfer Calculus: Soundness of Block-Associativity (R3) and the Hybrid-Flip Game (HG)

Soundness, on **all finite domains** and **without positivity or rank conditions**, of the two
associativity rules of the Track-1 transfer calculus `TC` (`gtcore.py`):

* Target `T = Q(X, V \ Dset) = ∑_{Dset \ X} Q[Dset]`, with `Dset` partitioned into latent-closed
  blocks `S_i` (pairwise disjoint, no latent confounder across blocks), so `Q[Dset] = ∏ Q[S_i]`.
* Block quantity of a union `T' = ⋃_{i∈J} S_i`: `[T'] = Q(open(T'), V \ T')` with
  `open(T') = T' ∩ (X ∪ pa(Dset \ T'))` (`openIdx`, `blockQ`), exactly `block_elem` in Python.

## Main results
* `sumOver_block_swap`: the single algebraic step (Fubini + factor pull-out).
* `hybrid_flip`: hybrid tensors (block `i` from `M₁` or `M₂`) are invariant under flipping a
  label-uniform union `J` whose block quantity agrees.
* `hg_transfer`, `hg_PGIdentifiable`: **HG rule**: any flip path from all-`M₁` to all-`M₂` using
  identified blocks identifies the target.
* `r3_transfer`, `r3_PGIdentifiable`: **R3 rule**: if `Dset = A ⊔ Mid ⊔ L` (latent-closed) and
  `[A ∪ Mid]`, `[Mid ∪ L]`, `[Mid]` are identified then `Q(X, V \ Dset)` is identified
  (three flips; `Mid = ∅` is horizon composition).
* `three_block_pure`: pure-tensor form; `chain_bridge_associativity` and
  `bilinear_associativity` (MultiInputCase4) have exactly this shape.
* `chain3_bridge_identifiable_via_r3`, `collider3_bilinear_identifiable_via_r3`: the two
  3-node refutations of horizon completeness re-derived from the general rule.
* `blockQ_eq_one_of_open_empty`: blocks with no open index are trivially identified.
* `collider4_five_flip_identifiable`: on the 4-node collider, a 5-move HG path identifies
  `P(D)` from `{P_BC(D), P_AC(D), P_C(D), P_AB(D)}`. This is a 4-block associativity that the
  4-node sweep found to be beyond iterated R3.
-/

open scoped BigOperators

namespace Causality
namespace TransferCalculus

open CausalModel

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {D : ObsDomain V}

/-- Peeling one variable off `sumOver` on the outside. -/
lemma sumOver_insert' {Z : Finset V} {w : V} (hw : w ∉ Z)
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOver (insert w Z) f obs =
      ∑ val : D.Dom w, sumOver Z f (Function.update obs w val) := by
  rw [sumOver_insert hw]
  unfold sumOver
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro val _
  have hmem : ∀ (o b : ObsAssign D), o ∈ Finset.univ.filter
      (fun obs' : ObsAssign D => AgreeOn (Finset.univ \ Z) obs' b) ↔ ∀ v, v ∉ Z → o v = b v := by
    intro o b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
  refine Finset.sum_bij' (fun o _ => Function.update o w val)
    (fun o _ => Function.update o w (obs w)) ?_ ?_ ?_ ?_ ?_
  · intro o ho
    rw [hmem] at ho ⊢
    intro v hv
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw, Function.update_of_ne hvw]; exact ho v hv
  · intro o ho
    rw [hmem] at ho ⊢
    intro v hv
    by_cases hvw : v = w
    · subst hvw; simp
    · rw [Function.update_of_ne hvw]
      have := ho v hv
      rwa [Function.update_of_ne hvw] at this
  · intro o ho
    rw [hmem] at ho
    funext v
    by_cases hvw : v = w
    · subst hvw; simp [ho v hw]
    · simp [Function.update_of_ne hvw]
  · intro o ho
    rw [hmem] at ho
    funext v
    by_cases hvw : v = w
    · subst hvw
      have := ho v hw
      simp only [Function.update_self] at this
      simp [this]
    · simp [Function.update_of_ne hvw]
  · intro o _; rfl

/-- Fubini for `sumOver` over disjoint variable sets. -/
lemma sumOver_union {Z₁ Z₂ : Finset V} (hdisj : Disjoint Z₁ Z₂)
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOver (Z₁ ∪ Z₂) f obs = sumOver Z₁ (sumOver Z₂ f) obs := by
  induction Z₁ using Finset.induction_on generalizing obs with
  | empty => rw [Finset.empty_union, sumOver_empty]
  | @insert w s hws ih =>
    have hw2 : w ∉ Z₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self w s)
    have hdisj' : Disjoint s Z₂ := Disjoint.mono_left (Finset.subset_insert w s) hdisj
    have hwU : w ∉ s ∪ Z₂ := by simp [hws, hw2]
    rw [Finset.insert_union, sumOver_insert' hwU, sumOver_insert' hws]
    apply Finset.sum_congr rfl
    intro val _
    exact ih hdisj' _

/-- A factor that does not depend on the summed variables can be pulled out of `sumOver`. -/
lemma sumOver_mul_indep {Z : Finset V} {g f : ObsAssign D → ℝ} (obs : ObsAssign D)
    (hg : ∀ o, AgreeOn (Finset.univ \ Z) o obs → g o = g obs) :
    sumOver Z (fun o => g o * f o) obs = g obs * sumOver Z f obs := by
  unfold sumOver
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho
  show g o * f o = g obs * f o
  rw [hg o (Finset.mem_filter.mp ho).2]

/-- **Block swap (the single algebraic step behind every transfer rule).**
    If `G` does not depend on the variables `Z₁ ⊆ Z`, and the two block factors `F₁, F₂` have the
    same `Z₁`-marginal everywhere, then `∑_Z F₁ G = ∑_Z F₂ G`. -/
theorem sumOver_block_swap {Z Z₁ : Finset V} (hZ : Z₁ ⊆ Z) {F₁ F₂ G : ObsAssign D → ℝ}
    (hG : ∀ o o', AgreeOn (Finset.univ \ Z₁) o o' → G o = G o')
    (hF : ∀ o, sumOver Z₁ F₁ o = sumOver Z₁ F₂ o) (obs : ObsAssign D) :
    sumOver Z (fun o => F₁ o * G o) obs = sumOver Z (fun o => F₂ o * G o) obs := by
  have hsplit : Z = Z₁ ∪ (Z \ Z₁) := (Finset.union_sdiff_of_subset hZ).symm
  have hdisj : Disjoint (Z \ Z₁) Z₁ := Finset.sdiff_disjoint
  rw [hsplit, Finset.union_comm, sumOver_union hdisj, sumOver_union hdisj]
  apply sumOver_congr
  intro o _
  have h1 : sumOver Z₁ (fun o => F₁ o * G o) o = G o * sumOver Z₁ F₁ o := by
    rw [← sumOver_mul_indep o (fun o' h => hG o' o h)]
    apply sumOver_congr; intro o' _; ring
  have h2 : sumOver Z₁ (fun o => F₂ o * G o) o = G o * sumOver Z₁ F₂ o := by
    rw [← sumOver_mul_indep o (fun o' h => hG o' o h)]
    apply sumOver_congr; intro o' _; ring
  rw [h1, h2, hF o]

/-! ### Part B: Graph-level block quantities and the hybrid-flip invariance -/

section GraphLevel

variable {G : SemiMarkovianGraph V U}

/-- Observed parents of a vertex set: `pa(T) = {w | ∃ v ∈ T, w → v}`. -/
def paSet (G : SemiMarkovianGraph V U) (T : Finset V) : Finset V :=
  Finset.univ.filter (fun w => ∃ v ∈ T, G.dir w v)

/-- Open indices of block `T` inside the target `Q(X, V \ Dset)`:
    `open(T) = T ∩ (X ∪ pa(Dset \ T))` — exactly `block_elem` in `gtcore.py`. -/
def openIdx (G : SemiMarkovianGraph V U) (X Dset T : Finset V) : Finset V :=
  T ∩ (X ∪ paSet G (Dset \ T))

/-- The block quantity `[T] := Q(open(T), V \ T) = ∑_{T \ open(T)} Q[T]`. -/
noncomputable def blockQ (M : CausalModel G D) (X Dset T : Finset V) (obs : ObsAssign D) : ℝ :=
  M.QXY (openIdx G X Dset T) (Finset.univ \ T) obs

lemma blockQ_eq_sumOver (M : CausalModel G D) (X Dset T : Finset V) (obs : ObsAssign D) :
    blockQ M X Dset T obs = sumOver (T \ openIdx G X Dset T) (M.Q T) obs := by
  unfold blockQ
  rw [M.QXY_eq_sumOver]
  have h1 : Finset.univ \ (openIdx G X Dset T ∪ (Finset.univ \ T)) = T \ openIdx G X Dset T := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  have h2 : Finset.univ \ (Finset.univ \ T) = T := by ext v; simp
  rw [h1, h2]

/-- The target `Q(X, V \ Dset)` is the `Dset \ X`-marginal of `Q[Dset]`. -/
lemma target_eq_sumOver (M : CausalModel G D) (X Dset : Finset V) (obs : ObsAssign D) :
    M.QXY X (Finset.univ \ Dset) obs = sumOver (Dset \ X) (M.Q Dset) obs := by
  rw [M.QXY_eq_sumOver]
  have h1 : Finset.univ \ (X ∪ (Finset.univ \ Dset)) = Dset \ X := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  have h2 : Finset.univ \ (Finset.univ \ Dset) = Dset := by ext v; simp
  rw [h1, h2]

/-- A block with no open index is trivially `1` in every model (Python: `block_elem = None`). -/
lemma blockQ_eq_one_of_open_empty (M : CausalModel G D) {X Dset T : Finset V}
    (h : openIdx G X Dset T = ∅) (obs : ObsAssign D) : blockQ M X Dset T obs = 1 := by
  rw [blockQ_eq_sumOver, h, Finset.sdiff_empty]
  have hanc : G.IsAncestralIn ∅ T :=
    ⟨Finset.empty_subset _, fun _ _ y hy _ => absurd hy (Finset.notMem_empty y)⟩
  have := M.Q_marginal_ancestral hanc obs
  rw [Finset.sdiff_empty] at this
  rw [this, M.Q_empty]

/-- A latent-closed block partition: pairwise disjoint blocks, no latent confounder with
    children in two different blocks (i.e. each block is a union of c-components of `G[Dset]`). -/
structure BlockPartition (G : SemiMarkovianGraph V U) {ι : Type} (S : ι → Finset V) : Prop where
  disj : ∀ i j, i ≠ j → Disjoint (S i) (S j)
  noLat : ∀ i j, i ≠ j → ∀ u : U,
    ¬ ((∃ a ∈ S i, G.uHasChild u a) ∧ (∃ b ∈ S j, G.uHasChild u b))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V}

omit [Fintype ι] in
/-- Tian factorization over any union of blocks: `∏_{i ∈ J} Q[S_i] = Q[⋃_{i ∈ J} S_i]`. -/
lemma prod_Q_blocks (hP : BlockPartition G S) (M : CausalModel G D) (J : Finset ι)
    (obs : ObsAssign D) : ∏ i ∈ J, M.Q (S i) obs = M.Q (J.biUnion S) obs := by
  induction J using Finset.induction_on with
  | empty => simp [M.Q_empty]
  | @insert j J hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.biUnion_insert]
    symm
    apply M.Q_union_of_no_cross_confounder
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hP.disj j i (fun h => hj (h ▸ hi))
    · rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      obtain ⟨i, hi, hbi⟩ := Finset.mem_biUnion.mp hb
      exact hP.noLat j i (fun h => hj (h ▸ hi)) u ⟨⟨a, ha, hua⟩, ⟨b, hbi, hub⟩⟩

/-- Flip the model label of every block in `J`. -/
def flipOn (σ : ι → Bool) (J : Finset ι) : ι → Bool :=
  fun i => if i ∈ J then !σ i else σ i

/-- The **hybrid tensor**: block `i` is taken from `M₂` if `σ i` and from `M₁` otherwise. -/
noncomputable def hybrid (M₁ M₂ : CausalModel G D) (X : Finset V) (S : ι → Finset V)
    (σ : ι → Bool) (obs : ObsAssign D) : ℝ :=
  sumOver (Finset.univ.biUnion S \ X)
    (fun o => ∏ i, (if σ i then M₂.Q (S i) o else M₁.Q (S i) o)) obs

lemma hybrid_const (hP : BlockPartition G S) (M₁ M₂ : CausalModel G D) (X : Finset V)
    (b : Bool) (obs : ObsAssign D) :
    hybrid M₁ M₂ X S (fun _ => b) obs =
      (if b then M₂ else M₁).QXY X (Finset.univ \ Finset.univ.biUnion S) obs := by
  rw [target_eq_sumOver]
  unfold hybrid
  apply sumOver_congr
  intro o _
  rw [← prod_Q_blocks hP]
  cases b <;> rfl

/-- **Hybrid-flip invariance (the HG step).** If every block of `J` currently carries the same
    model label, and the block quantity `[⋃_{i∈J} S_i]` agrees between the two models, then
    flipping all labels in `J` leaves the hybrid tensor unchanged. -/
theorem hybrid_flip (hP : BlockPartition G S) (M₁ M₂ : CausalModel G D) (X : Finset V)
    (σ : ι → Bool) (J : Finset ι) (b : Bool) (hσ : ∀ i ∈ J, σ i = b)
    (hagree : ∀ obs, blockQ M₁ X (Finset.univ.biUnion S) (J.biUnion S) obs =
      blockQ M₂ X (Finset.univ.biUnion S) (J.biUnion S) obs)
    (obs : ObsAssign D) :
    hybrid M₁ M₂ X S σ obs = hybrid M₁ M₂ X S (flipOn σ J) obs := by
  classical
  set Dset := Finset.univ.biUnion S with hDset
  set SJ := J.biUnion S with hSJ
  set O := openIdx G X Dset SJ with hO
  let Mb : Bool → CausalModel G D := fun c => if c then M₂ else M₁
  let Gc : ObsAssign D → ℝ := fun o =>
    ∏ i ∈ Jᶜ, (if σ i then M₂.Q (S i) o else M₁.Q (S i) o)
  have hsplit : ∀ τ : ι → Bool, (∀ i ∈ Jᶜ, τ i = σ i) → ∀ c : Bool, (∀ i ∈ J, τ i = c) →
      ∀ o, (∏ i, (if τ i then M₂.Q (S i) o else M₁.Q (S i) o)) = (Mb c).Q SJ o * Gc o := by
    intro τ hτc c hτ o
    rw [← Finset.prod_mul_prod_compl J]
    congr 1
    · rw [← prod_Q_blocks hP]
      apply Finset.prod_congr rfl
      intro i hi
      rw [hτ i hi]; cases c <;> rfl
    · apply Finset.prod_congr rfl
      intro i hi; rw [hτc i hi]
  have hflipc : ∀ i ∈ Jᶜ, flipOn σ J i = σ i := by
    intro i hi; simp [flipOn, Finset.mem_compl.mp hi]
  have hflipJ : ∀ i ∈ J, flipOn σ J i = !b := by
    intro i hi; simp [flipOn, hi, hσ i hi]
  unfold hybrid
  rw [← hDset]
  have e1 := hsplit σ (fun _ _ => rfl) b hσ
  have e2 := hsplit (flipOn σ J) hflipc (!b) hflipJ
  simp_rw [e1, e2]
  apply sumOver_block_swap (Z₁ := SJ \ O)
  · intro v hv
    obtain ⟨hvSJ, hvO⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · obtain ⟨i, hi, hvi⟩ := Finset.mem_biUnion.mp hvSJ
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hvi⟩
    · intro hvX
      exact hvO (Finset.mem_inter.mpr ⟨hvSJ, Finset.mem_union_left _ hvX⟩)
  · intro o o' hagr
    apply Finset.prod_congr rfl
    intro i hi
    have hiJ : i ∉ J := Finset.mem_compl.mp hi
    have hSi : ∀ v ∈ S i, v ∈ Dset \ SJ := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩, ?_⟩
      intro hvSJ
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvSJ
      exact Finset.disjoint_left.mp (hP.disj i j (fun h => hiJ (h ▸ hj))) hv hvj
    have hnotZ : ∀ v ∈ S i, v ∉ SJ \ O := by
      intro v hv hvZ
      exact (Finset.mem_sdiff.mp (hSi v hv)).2 (Finset.mem_sdiff.mp hvZ).1
    have hpaZ : ∀ v ∈ S i, ∀ w, G.dir w v → w ∉ SJ \ O := by
      intro v hv w hw hwZ
      obtain ⟨hwSJ, hwO⟩ := Finset.mem_sdiff.mp hwZ
      apply hwO
      refine Finset.mem_inter.mpr ⟨hwSJ, Finset.mem_union_right _ ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hSi v hv, hw⟩
    have hag : ∀ v, v ∉ SJ \ O → o v = o' v := by
      intro v hv; exact hagr v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩)
    have hQ : ∀ M : CausalModel G D, M.Q (S i) o = M.Q (S i) o' := fun M =>
      M.Q_depends_on_set_and_pa (S i) (fun v hv => hag v (hnotZ v hv))
        (fun v hv w hw => hag w (hpaZ v hv w hw))
    rw [hQ M₁, hQ M₂]
  · intro o
    have k1 : ∀ c : Bool, sumOver (SJ \ O) ((Mb c).Q SJ) o = blockQ (Mb c) X Dset SJ o := by
      intro c; rw [blockQ_eq_sumOver]
    rw [k1, k1]
    cases b
    · exact hagree o
    · exact (hagree o).symm

/-- One legal move of the hybrid-flip game: flip a label-uniform union of blocks `J` whose
    block quantity is available (`ok J`). -/
def FlipStep (ok : Finset ι → Prop) (σ τ : ι → Bool) : Prop :=
  ∃ J b, ok J ∧ (∀ i ∈ J, σ i = b) ∧ τ = flipOn σ J

theorem hybrid_reach (hP : BlockPartition G S) (M₁ M₂ : CausalModel G D) (X : Finset V)
    {ok : Finset ι → Prop}
    (hok : ∀ J, ok J → ∀ obs, blockQ M₁ X (Finset.univ.biUnion S) (J.biUnion S) obs =
      blockQ M₂ X (Finset.univ.biUnion S) (J.biUnion S) obs)
    {σ τ : ι → Bool} (hr : Relation.ReflTransGen (FlipStep ok) σ τ) (obs : ObsAssign D) :
    hybrid M₁ M₂ X S σ obs = hybrid M₁ M₂ X S τ obs := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨J, b, hJ, hσ, rfl⟩ := hstep
    rw [ih]
    exact hybrid_flip hP M₁ M₂ X _ J b hσ (hok J hJ) obs

/-- **HG transfer theorem (two-model form).** If the hybrid-flip game, using only blocks whose
    quantities agree between `M₁` and `M₂`, can move from all-`M₁` to all-`M₂`, then the target
    `Q(X, V \ Dset)` agrees. No positivity, rank or domain-size condition is used. -/
theorem hg_transfer (hP : BlockPartition G S) (M₁ M₂ : CausalModel G D) (X : Finset V)
    {ok : Finset ι → Prop}
    (hok : ∀ J, ok J → ∀ obs, blockQ M₁ X (Finset.univ.biUnion S) (J.biUnion S) obs =
      blockQ M₂ X (Finset.univ.biUnion S) (J.biUnion S) obs)
    (hr : Relation.ReflTransGen (FlipStep ok) (fun _ => false) (fun _ => true))
    (obs : ObsAssign D) :
    M₁.QXY X (Finset.univ \ Finset.univ.biUnion S) obs =
      M₂.QXY X (Finset.univ \ Finset.univ.biUnion S) obs := by
  have h := hybrid_reach hP M₁ M₂ X hok hr obs
  rwa [hybrid_const hP, hybrid_const hP] at h

/-- **HG rule soundness for partial-scope identifiability.** If each block quantity in `𝒥` is
    PG-identifiable from `𝒟` and the flip game over `𝒥` connects all-`M₁` to all-`M₂`, then the
    target `Q(X, V \ Dset)` is PG-identifiable from `𝒟` (on all finite domains). -/
theorem hg_PGIdentifiable (hP : BlockPartition G S) (𝒟 : Finset (Finset V × Finset V))
    (X : Finset V) (𝒥 : Finset (Finset ι))
    (hJ : ∀ J ∈ 𝒥, PGIdentifiable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
      (Finset.univ \ J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    PGIdentifiable G 𝒟 X (Finset.univ \ Finset.univ.biUnion S) := by
  intro Dom M₁ M₂ h₁ h₂ heq obs
  exact hg_transfer hP M₁ M₂ X (fun J hJm o => hJ J hJm Dom M₁ M₂ h₁ h₂ heq o) hr obs

end GraphLevel

/-! ### Part C: The R3 three-block associativity transfer (corollary of HG with three moves) -/

section R3

variable {G : SemiMarkovianGraph V U}

/-- No latent confounder has children in both `S₁` and `S₂`. -/
def NoCrossLatent (G : SemiMarkovianGraph V U) (S₁ S₂ : Finset V) : Prop :=
  ∀ u : U, ¬ ((∃ a ∈ S₁, G.uHasChild u a) ∧ (∃ b ∈ S₂, G.uHasChild u b))

lemma NoCrossLatent.symm {S₁ S₂ : Finset V} (h : NoCrossLatent G S₁ S₂) :
    NoCrossLatent G S₂ S₁ := fun u hu => h u ⟨hu.2, hu.1⟩

private def blocks3 (A Mid L : Finset V) : Fin 3 → Finset V := ![A, Mid, L]

private lemma blocks3_partition {A Mid L : Finset V}
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G A Mid) (lAL : NoCrossLatent G A L) (lML : NoCrossLatent G Mid L) :
    BlockPartition G (blocks3 A Mid L) where
  disj i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [blocks3, disjoint_comm]
  noLat i j hij := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact lAM | exact lAL | exact lML | exact lAM.symm | exact lAL.symm | exact lML.symm

omit [Fintype V] in
private lemma blocks3_univ (A Mid L : Finset V) :
    Finset.univ.biUnion (blocks3 A Mid L) = A ∪ Mid ∪ L := by
  ext v; simp [blocks3, Fin.exists_fin_succ]

omit [Fintype V] in
private lemma blocks3_12 (A Mid L : Finset V) :
    ({1, 2} : Finset (Fin 3)).biUnion (blocks3 A Mid L) = Mid ∪ L := by
  ext v; simp [blocks3]

omit [Fintype V] in
private lemma blocks3_1 (A Mid L : Finset V) :
    ({1} : Finset (Fin 3)).biUnion (blocks3 A Mid L) = Mid := by
  ext v; simp [blocks3]

omit [Fintype V] in
private lemma blocks3_01 (A Mid L : Finset V) :
    ({0, 1} : Finset (Fin 3)).biUnion (blocks3 A Mid L) = A ∪ Mid := by
  ext v; simp [blocks3]

/-- The R3 flip path `(M₁,M₁,M₁) → (M₁,M₂,M₂) → (M₁,M₁,M₂) → (M₂,M₂,M₂)`. -/
private lemma r3_path :
    Relation.ReflTransGen
      (FlipStep (fun J : Finset (Fin 3) => J = {1, 2} ∨ J = {1} ∨ J = {0, 1}))
      (fun _ => false) (fun _ => true) := by
  have s1 : FlipStep (fun J : Finset (Fin 3) => J = {1, 2} ∨ J = {1} ∨ J = {0, 1})
      (fun _ => false) (flipOn (fun _ => false) {1, 2}) :=
    ⟨{1, 2}, false, Or.inl rfl, fun _ _ => rfl, rfl⟩
  have s2 : FlipStep (fun J : Finset (Fin 3) => J = {1, 2} ∨ J = {1} ∨ J = {0, 1})
      (flipOn (fun _ => false) {1, 2}) (flipOn (flipOn (fun _ => false) {1, 2}) {1}) :=
    ⟨{1}, true, Or.inr (Or.inl rfl), by decide, rfl⟩
  have s3 : FlipStep (fun J : Finset (Fin 3) => J = {1, 2} ∨ J = {1} ∨ J = {0, 1})
      (flipOn (flipOn (fun _ => false) {1, 2}) {1}) (fun _ => true) :=
    ⟨{0, 1}, false, Or.inr (Or.inr rfl), by decide, by decide⟩
  exact ((Relation.ReflTransGen.single s1).tail s2).tail s3

/-- **R3: Three-Block Associativity Transfer (two-model form).**
    Let `Dset = A ⊔ Mid ⊔ L` be a partition into latent-closed blocks (pairwise disjoint, no
    latent confounder across blocks). If the block quantities
    `[A ∪ Mid]`, `[Mid ∪ L]`, `[Mid]` (each `[T] = Q(T ∩ (X ∪ pa(Dset \ T)), V \ T)`) agree between
    `M₁` and `M₂`, then the target `Q(X, V \ Dset)` agrees.
    Holds on every finite domain, without positivity and without any rank condition.
    `Mid = ∅` is horizon composition; chain-bridge and collider-bilinear are instances. -/
theorem r3_transfer {A Mid L X : Finset V}
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G A Mid) (lAL : NoCrossLatent G A L) (lML : NoCrossLatent G Mid L)
    (M₁ M₂ : CausalModel G D)
    (h_AM : ∀ obs, blockQ M₁ X (A ∪ Mid ∪ L) (A ∪ Mid) obs = blockQ M₂ X (A ∪ Mid ∪ L) (A ∪ Mid) obs)
    (h_ML : ∀ obs, blockQ M₁ X (A ∪ Mid ∪ L) (Mid ∪ L) obs = blockQ M₂ X (A ∪ Mid ∪ L) (Mid ∪ L) obs)
    (h_M : ∀ obs, blockQ M₁ X (A ∪ Mid ∪ L) Mid obs = blockQ M₂ X (A ∪ Mid ∪ L) Mid obs)
    (obs : ObsAssign D) :
    M₁.QXY X (Finset.univ \ (A ∪ Mid ∪ L)) obs = M₂.QXY X (Finset.univ \ (A ∪ Mid ∪ L)) obs := by
  have hP := blocks3_partition hAM hAL hML lAM lAL lML
  have h := hg_transfer hP M₁ M₂ X (ok := fun J => J = {1, 2} ∨ J = {1} ∨ J = {0, 1})
    (by
      rintro J (rfl | rfl | rfl) o
      · rw [blocks3_univ, blocks3_12]; exact h_ML o
      · rw [blocks3_univ, blocks3_1]; exact h_M o
      · rw [blocks3_univ, blocks3_01]; exact h_AM o)
    r3_path obs
  rwa [blocks3_univ] at h

/-- **R3 rule soundness for partial-scope identifiability** (all finite domains). -/
theorem r3_PGIdentifiable {A Mid L X : Finset V} (𝒟 : Finset (Finset V × Finset V))
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G A Mid) (lAL : NoCrossLatent G A L) (lML : NoCrossLatent G Mid L)
    (h_AM : PGIdentifiable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (Finset.univ \ (A ∪ Mid)))
    (h_ML : PGIdentifiable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Finset.univ \ (Mid ∪ L)))
    (h_M : PGIdentifiable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) (Finset.univ \ Mid)) :
    PGIdentifiable G 𝒟 X (Finset.univ \ (A ∪ Mid ∪ L)) := by
  intro Dom M₁ M₂ h₁ h₂ heq obs
  exact r3_transfer hAM hAL hML lAM lAL lML M₁ M₂
    (fun o => h_AM Dom M₁ M₂ h₁ h₂ heq o) (fun o => h_ML Dom M₁ M₂ h₁ h₂ heq o)
    (fun o => h_M Dom M₁ M₂ h₁ h₂ heq o) obs

end R3

/-! ### Part D: Pure-tensor form and re-derivation of the known 3-node refutations -/

section Instances

/-- Pure two-variable block swap: if the `b`-marginals of the block factors agree for every
    value of the remaining index `c`, they can be exchanged under any `b`-independent factor. -/
theorem block_swap_pure {β γ : Type*} [Fintype β] [Fintype γ] (F₁ F₂ : β → γ → ℝ) (Gc : γ → ℝ)
    (h : ∀ c, ∑ b, F₁ b c = ∑ b, F₂ b c) :
    ∑ c, ∑ b, F₁ b c * Gc c = ∑ c, ∑ b, F₂ b c * Gc c := by
  simp_rw [← Finset.sum_mul, h]

/-- Pure three-block associativity (`A | M | L` with closed variables `a`, none, `b`):
    `[M ∪ L] = ∑_b fM fL`, `[M] = fM`, `[A ∪ M] = ∑_a fA fM` determine `∑_{a,b} fA fM fL`.
    Proved by three applications of `block_swap_pure` (the R3 flip path). Both
    `MultiInputCase4.chain_bridge_associativity` (`fM = K_AB`, `fL = K_BC`) and
    `MultiInputCase4.bilinear_associativity` (`fM = K`, `fL = p_B`) are this statement. -/
theorem three_block_pure {α β : Type*} [Fintype α] [Fintype β]
    (fA₁ fA₂ : α → ℝ) (fM₁ fM₂ : α → β → ℝ) (fL₁ fL₂ : β → ℝ)
    (hML : ∀ a, ∑ b, fM₁ a b * fL₁ b = ∑ b, fM₂ a b * fL₂ b)
    (hM : ∀ a b, fM₁ a b = fM₂ a b)
    (hAM : ∀ b, ∑ a, fA₁ a * fM₁ a b = ∑ a, fA₂ a * fM₂ a b) :
    ∑ a, ∑ b, fA₁ a * fM₁ a b * fL₁ b = ∑ a, ∑ b, fA₂ a * fM₂ a b * fL₂ b := by
  -- flip M ∪ L (closed variable b, rest fA₁ a)
  have s1 : ∑ a, ∑ b, fA₁ a * fM₁ a b * fL₁ b = ∑ a, ∑ b, fA₁ a * fM₂ a b * fL₂ b := by
    have := block_swap_pure (fun b a => fM₁ a b * fL₁ b) (fun b a => fM₂ a b * fL₂ b) fA₁ hML
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  -- flip M back (no closed variable), then flip A ∪ M (closed variable a, rest fL₂ b)
  have s3 : ∑ b, ∑ a, fA₁ a * fM₁ a b * fL₂ b = ∑ b, ∑ a, fA₂ a * fM₂ a b * fL₂ b :=
    block_swap_pure (fun a b => fA₁ a * fM₁ a b) (fun a b => fA₂ a * fM₂ a b) fL₂ hAM
  rw [s1]
  simp_rw [← hM]
  rw [Finset.sum_comm, s3, Finset.sum_comm]
  simp_rw [hM]

open GeneralizedQ MultiInputCase4

/-- The chain-bridge counterexample (`chain3_bridge_identifiable`) re-derived from the general
    graph-level R3 rule with `A = {A}`, `Mid = {B}`, `L = {C}`, `X = {C}`. -/
theorem chain3_bridge_identifiable_via_r3 :
    PGIdentifiable chain3Graph bridgeInputs ({2} : Finset (Fin 3)) ∅ := by
  have h := r3_PGIdentifiable (G := chain3Graph) (A := {0}) (Mid := {1}) (L := {2})
    (X := {2}) bridgeInputs (by decide) (by decide) (by decide)
    (fun u => u.elim) (fun u => u.elim) (fun u => u.elim) ?_ ?_ ?_
  · have hU : (Finset.univ \ ({0} ∪ {1} ∪ {2}) : Finset (Fin 3)) = ∅ := by decide
    rwa [hU] at h
  · have ho : openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) ({0} ∪ {1}) = {1} := by decide
    have hy : (Finset.univ \ ({0} ∪ {1}) : Finset (Fin 3)) = {2} := by decide
    rw [ho, hy]
    intro Dom M₁ M₂ _ _ heq obs
    have k : ∀ M : CausalModel chain3Graph Dom,
        M.QXY ({1} : Finset (Fin 3)) ({2} : Finset (Fin 3)) obs = M.QXY {1} ∅ obs := by
      intro M
      have := QXY_add_nonanc_intervention M (X := {1}) (Y := ∅) (v := 2) (by decide) (by decide) obs
      simpa using this.symm
    rw [k, k]
    exact heq ({1}, ∅) (by simp [bridgeInputs]) obs
  · have ho : openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) ({1} ∪ {2}) = {2} := by decide
    have hy : (Finset.univ \ ({1} ∪ {2}) : Finset (Fin 3)) = {0} := by decide
    rw [ho, hy]
    intro Dom M₁ M₂ _ _ heq obs
    exact heq ({2}, {0}) (by simp [bridgeInputs]) obs
  · have ho : openIdx chain3Graph {2} ({0} ∪ {1} ∪ {2}) {1} = {1} := by decide
    have hy : (Finset.univ \ {1} : Finset (Fin 3)) = {0, 2} := by decide
    rw [ho, hy]
    intro Dom M₁ M₂ _ _ heq obs
    have k : ∀ M : CausalModel chain3Graph Dom,
        M.QXY ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) obs = M.QXY {1} {0} obs := by
      intro M
      have := QXY_add_nonanc_intervention M (X := {1}) (Y := {0}) (v := 2) (by decide) (by decide) obs
      have hi : (insert 2 {0} : Finset (Fin 3)) = {0, 2} := by decide
      rw [hi] at this
      exact this.symm
    rw [k, k]
    exact heq ({1}, {0}) (by simp [bridgeInputs]) obs

/-- The collider-bilinear counterexample (`collider3_bilinear_identifiable`) re-derived from the
    general graph-level R3 rule with `A = {A}`, `Mid = {C}`, `L = {B}`, `X = {C}`. -/
theorem collider3_bilinear_identifiable_via_r3 :
    PGIdentifiable collider3Graph colliderInputs ({2} : Finset (Fin 3)) ∅ := by
  have h := r3_PGIdentifiable (G := collider3Graph) (A := {0}) (Mid := {2}) (L := {1})
    (X := {2}) colliderInputs (by decide) (by decide) (by decide)
    (fun u => u.elim) (fun u => u.elim) (fun u => u.elim) ?_ ?_ ?_
  · have hU : (Finset.univ \ ({0} ∪ {2} ∪ {1}) : Finset (Fin 3)) = ∅ := by decide
    rwa [hU] at h
  · have ho : openIdx collider3Graph {2} ({0} ∪ {2} ∪ {1}) ({0} ∪ {2}) = {2} := by decide
    have hy : (Finset.univ \ ({0} ∪ {2}) : Finset (Fin 3)) = {1} := by decide
    rw [ho, hy]
    intro Dom M₁ M₂ _ _ heq obs
    exact heq ({2}, {1}) (by simp [colliderInputs]) obs
  · have ho : openIdx collider3Graph {2} ({0} ∪ {2} ∪ {1}) ({2} ∪ {1}) = {2} := by decide
    have hy : (Finset.univ \ ({2} ∪ {1}) : Finset (Fin 3)) = {0} := by decide
    rw [ho, hy]
    intro Dom M₁ M₂ _ _ heq obs
    exact heq ({2}, {0}) (by simp [colliderInputs]) obs
  · have ho : openIdx collider3Graph {2} ({0} ∪ {2} ∪ {1}) {2} = {2} := by decide
    have hy : (Finset.univ \ {2} : Finset (Fin 3)) = {0, 1} := by decide
    rw [ho, hy]
    intro Dom M₁ M₂ _ _ heq obs
    exact heq ({2}, {0, 1}) (by simp [colliderInputs]) obs

end Instances

/-! ### Part E: HG is strictly stronger than iterated R3 — the 4-node collider -/

section Collider4

/-- The Markovian 4-node collider `A → D ← B`, `C → D` (vertices `0, 1, 2 → 3`, no latents). -/
def collider4Graph : SemiMarkovianGraph (Fin 4) Empty where
  dir x y := (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen (fun x y : Fin 4 => (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3))
          a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- The input family `{P_BC(D), P_AC(D), P_C(D), P_AB(D)}`. -/
def collider4Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({3}, {1, 2}), ({3}, {0, 2}), ({3}, {2}), ({3}, {0, 1})}

/-- The four flip moves (unions of singleton blocks `A, B, C, D` = `0, 1, 2, 3`). -/
def collider4Moves : Finset (Finset (Fin 4)) := {{0, 3}, {1, 3}, {2, 3}, {0, 1, 3}}

private def c4s1 : Fin 4 → Bool := flipOn (fun _ => false) {0, 1, 3}
private def c4s2 : Fin 4 → Bool := flipOn c4s1 {0, 3}
private def c4s3 : Fin 4 → Bool := flipOn c4s2 {2, 3}
private def c4s4 : Fin 4 → Bool := flipOn c4s3 {1, 3}

/-- The 5-move hybrid-flip path `0000 → 1101 → 0100 → 0111 → 0010 → 1111` (order `A,B,C,D`,
    `1` = block taken from `M₂`). -/
private lemma collider4_path :
    Relation.ReflTransGen (FlipStep (· ∈ collider4Moves)) (fun _ => false) (fun _ => true) := by
  have t1 : FlipStep (· ∈ collider4Moves) (fun _ => false) c4s1 :=
    ⟨{0, 1, 3}, false, by decide, fun _ _ => rfl, rfl⟩
  have t2 : FlipStep (· ∈ collider4Moves) c4s1 c4s2 :=
    ⟨{0, 3}, true, by decide, by decide, rfl⟩
  have t3 : FlipStep (· ∈ collider4Moves) c4s2 c4s3 :=
    ⟨{2, 3}, false, by decide, by decide, rfl⟩
  have t4 : FlipStep (· ∈ collider4Moves) c4s3 c4s4 :=
    ⟨{1, 3}, true, by decide, by decide, rfl⟩
  have t5 : FlipStep (· ∈ collider4Moves) c4s4 (fun _ => true) :=
    ⟨{0, 1, 3}, false, by decide, by decide, by decide⟩
  exact ((((Relation.ReflTransGen.single t1).tail t2).tail t3).tail t4).tail t5

/-- **A genuine 4-block associativity transfer beyond R3.**
    On the Markovian collider `A, B, C → D`, the family
    `{P_BC(D), P_AC(D), P_C(D), P_AB(D)}` identifies `P(D) = Q({D}, ∅)` on **all** finite domains
    (no positivity or rank condition is used), via the 5-move hybrid-flip path over the singleton
    blocks `A, B, C, D` with moves `[A∪B∪D], [A∪D], [C∪D], [B∪D], [A∪B∪D]`. Each block quantity is
    exactly one input (`[A∪D] = P_BC(D)`, `[B∪D] = P_AC(D)`, `[C∪D] = P_AB(D)`,
    `[A∪B∪D] = P_C(D)`), since every open set is `{D}`. The 4-node sweep found this instance
    is not derivable by iterated R3 (3-block associativity) closure over the same inputs, and it
    needs all four inputs. -/
theorem collider4_five_flip_identifiable :
    PGIdentifiable collider4Graph collider4Inputs ({3} : Finset (Fin 4)) ∅ := by
  have hP : BlockPartition collider4Graph (singleton : Fin 4 → Finset (Fin 4)) :=
    ⟨fun i j hij => Finset.disjoint_singleton.mpr hij, fun _ _ _ u => u.elim⟩
  have h := hg_PGIdentifiable hP collider4Inputs {3} collider4Moves ?_ collider4_path
  · rwa [Finset.biUnion_singleton_eq_self, Finset.sdiff_self] at h
  · intro J hJ
    rw [Finset.biUnion_singleton_eq_self, Finset.biUnion_singleton_eq_self]
    simp only [collider4Moves, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl | rfl
    · have ho : openIdx collider4Graph {3} Finset.univ {0, 3} = {3} := by decide
      have hy : (Finset.univ \ {0, 3} : Finset (Fin 4)) = {1, 2} := by decide
      rw [ho, hy]
      intro Dom M₁ M₂ _ _ heq obs
      exact heq ({3}, {1, 2}) (by decide) obs
    · have ho : openIdx collider4Graph {3} Finset.univ {1, 3} = {3} := by decide
      have hy : (Finset.univ \ {1, 3} : Finset (Fin 4)) = {0, 2} := by decide
      rw [ho, hy]
      intro Dom M₁ M₂ _ _ heq obs
      exact heq ({3}, {0, 2}) (by decide) obs
    · have ho : openIdx collider4Graph {3} Finset.univ {2, 3} = {3} := by decide
      have hy : (Finset.univ \ {2, 3} : Finset (Fin 4)) = {0, 1} := by decide
      rw [ho, hy]
      intro Dom M₁ M₂ _ _ heq obs
      exact heq ({3}, {0, 1}) (by decide) obs
    · have ho : openIdx collider4Graph {3} Finset.univ {0, 1, 3} = {3} := by decide
      have hy : (Finset.univ \ {0, 1, 3} : Finset (Fin 4)) = {2} := by decide
      rw [ho, hy]
      intro Dom M₁ M₂ _ _ heq obs
      exact heq ({3}, {2}) (by decide) obs

end Collider4

end TransferCalculus
end Causality
