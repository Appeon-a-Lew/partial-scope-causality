import Causality.TCSupport
import Causality.TCIdentity
import Causality.TCAncestralInputs
import Causality.MultiInputSingleCComp

/-!
# Single-Input Disjunction at σ = 1 (Markovian DAGs)

At σ = 1 on a Markovian DAG `G` (every CPT except that of `v` is TC-derivable from `𝒟`),
both **semantic identifiability** (`PGIdentifiable`) and **TC-derivability** (`TCDerivable`)
satisfy exact **single-input disjunction**:

* `sigma_one_disjunction_semantic`: `PGIdentifiable G 𝒟 X (V \ P)` holds iff either
  `v ∉ Anc_{G[P]}(X)` (so the target reads no table of `v`) or there exists a **single**
  input `p ∈ 𝒟` such that `PGIdentifiable G (insert p (cptInputs {v})) X (V \ P)`.
  Proof: product-block combination (`MultiInputSingleCComp.combModel`, `QXY_comb_expand`)
  applied to `S = {v}` with one block per input `p ∈ 𝒟`.

* `sigma_one_disjunction_TC`: `TCDerivable G 𝒟 X P` holds iff either
  `TCDerivable G (cptInputs {v}) X P` or there exists a **single** input `p ∈ 𝒟` such that
  `TCDerivable G (insert p (cptInputs {v})) X P`.
  Proof: structural induction on `TCDerivable`; in `r4`, `r3`, and `hg`, the free vertex `v`
  lies in at most one block of the disjoint partition, while all other blocks are `v`-free and
  hence derivable from `cptInputs {v}` alone.

* `sigma_one_complete_of_single_input`: full multi-input σ = 1 completeness
  (`TCIdentity.SigmaOneComplete G v`) reduces with zero loss to single-input σ = 1 completeness.
-/

open scoped BigOperators

namespace Causality
namespace TCSigmaOneDisjunction

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport MultiInputSingleCComp

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: General-target glue for singleton `S = {v}` -/

section SingletonGlue

variable {G : SemiMarkovianGraph V U}

/-- **Singleton-block glue for arbitrary targets `(X, Y)`.**
If `v ∉ Y`, a nonempty family of `Block G {v}` blocks (with one normalized block `i₀`) such that
every input `p ∈ 𝒟` is killed on `T = {v}` by some block and every block is nonzero on the target
`(X, Y)` at `T = {v}` refutes `PGIdentifiable G 𝒟 X Y`. -/
theorem not_PGIdentifiable_of_singleton_blocks {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : V} (B : ι → Block G ({v} : Finset V))
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} (hvY : v ∉ Y) (i₀ : ι)
    (hnorm : ∀ (o : ∀ w, (B i₀).Dom w) l,
      ∑ x : (B i₀).Dom v, (B i₀).delta v (Function.update o v x) l = 0)
    (hK : ∀ p ∈ 𝒟, v ∉ p.2 → ∃ i, ∀ o, (B i).Phi ({v} : Finset V) p.1 p.2 o = 0)
    (hN : ∀ i, ∃ o, (B i).Phi ({v} : Finset V) X Y o ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X Y := by
  intro hid
  let γp : V → ℝ := fun _ => 1
  let γm : V → ℝ := fun w => if w = v then -1 else 1
  have hγp : ∀ w, |(1 / 2 : ℝ) * γp w| ≤ 1 / 2 := fun _ => by norm_num [γp]
  have hγm : ∀ w, |(1 / 2 : ℝ) * γm w| ≤ 1 / 2 := fun w => by
    simp only [γm]; split_ifs <;> norm_num
  have hn : ∃ i₀, ∀ s ∈ ({v} : Finset V), ∀ (o : ∀ w, (B i₀).Dom w) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0 :=
    ⟨i₀, fun s hs o l => by rw [Finset.mem_singleton.mp hs]; exact hnorm o l⟩
  let Mp := combModel B γp (1 / 2) hγp hn
  let Mm := combModel B γm (1 / 2) hγm hn
  have hagree : ∀ p ∈ 𝒟, ∀ obs, Mp.QXY p.1 p.2 obs = Mm.QXY p.1 p.2 obs := by
    intro p hp obs
    simp only [Mp, Mm, QXY_comb_expand]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.mem_powerset] at hT
    by_cases hTS : T ⊆ ({v} : Finset V)
    · rcases Finset.subset_singleton_iff.mp hTS with rfl | rfl
      · simp
      · have hvp : v ∉ p.2 := (Finset.mem_sdiff.mp (hT (Finset.mem_singleton_self v))).2
        obtain ⟨i, hi⟩ := hK p hp hvp
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi _)]
        simp
    · obtain ⟨w, hwT, hwS⟩ := Finset.not_subset.mp hTS
      rw [Finset.prod_eq_zero hwT (by simp [hwS]), Finset.prod_eq_zero hwT (by simp [hwS])]
  let obs : ObsAssign (combDom B) := fun w i => (hN i).choose w
  have hdiff := hid (combDom B) Mp Mm (combModel_pos B _ _ hγp hn) (combModel_pos B _ _ hγm hn)
    hagree obs
  simp only [Mp, Mm, QXY_comb_expand] at hdiff
  have hvMem : ({v} : Finset V) ∈ (Finset.univ \ Y).powerset := by
    rw [Finset.mem_powerset, Finset.singleton_subset_iff]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvY⟩
  have hPhi : ∏ i, (B i).Phi ({v} : Finset V) X Y (projO B i obs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hN i).choose_spec)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hdiff
  rw [Finset.sum_eq_single ({v} : Finset V)] at hdiff
  · simp only [Finset.prod_singleton, Finset.mem_singleton, ite_true, γp, γm] at hdiff
    rw [← sub_mul] at hdiff
    rcases mul_eq_zero.mp hdiff with h | h
    · norm_num at h
    · exact hPhi h
  · intro T hT hTne
    by_cases hTS : T ⊆ ({v} : Finset V)
    · rcases Finset.subset_singleton_iff.mp hTS with rfl | rfl
      · simp
      · exact absurd rfl hTne
    · obtain ⟨w, hwT, hwS⟩ := Finset.not_subset.mp hTS
      rw [Finset.prod_eq_zero hwT (by simp [hwS]), Finset.prod_eq_zero hwT (by simp [hwS]),
        sub_self]
  · intro h; exact absurd hvMem h

end SingletonGlue

/-! ### Part 2: Building a `Block G {v}` from a separating pair on a Markovian DAG -/

section MarkovBlock

variable {G : SemiMarkovianGraph V U}

lemma pV_pos_of_isPositive [IsEmpty U] {D : ObsDomain V} {M : CausalModel G D}
    (hpos : M.IsPositive) (w : V) (o : ObsAssign D) (l : ∀ u : U, M.DomU u) :
    0 < M.pV w o l := by
  have hP := hpos o
  unfold CausalModel.Pobs CausalModel.Q at hP
  have huniq : ∀ l' : (∀ u : U, M.DomU u), l' = l := fun l' => funext (fun u => isEmptyElim u)
  have hsum : (∑ lat : (∀ u : U, M.DomU u),
      (∏ x ∈ (Finset.univ : Finset V), M.pV x o lat) * ∏ u : U, M.pU u (lat u)) =
      ∏ x ∈ (Finset.univ : Finset V), M.pV x o l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hne; exact absurd (huniq l') hne
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hsum] at hP
  by_contra hle
  push Not at hle
  have h0 : M.pV w o l = 0 := le_antisymm hle (M.pV_nonneg w o l)
  have : ∏ x ∈ (Finset.univ : Finset V), M.pV x o l = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ w) h0
  linarith

lemma Q_eq_prod_pV [IsEmpty U] {D : ObsDomain V} (M : CausalModel G D) (S : Finset V)
    (o : ObsAssign D) (l : ∀ u : U, M.DomU u) :
    M.Q S o = ∏ w ∈ S, M.pV w o l := by
  unfold CausalModel.Q
  rw [Finset.sum_eq_single l]
  · simp
  · intro l' _ hne; exact absurd (funext fun u => isEmptyElim u) hne
  · intro h; exact absurd (Finset.mem_univ l) h

lemma pV_eq_of_Q_singleton [IsEmpty U] {D : ObsDomain V} {M₁ M₂ : CausalModel G D}
    {w : V} (h : ∀ o, M₁.Q {w} o = M₂.Q {w} o)
    (o : ObsAssign D) (l₁ : ∀ u : U, M₁.DomU u) (l₂ : ∀ u : U, M₂.DomU u) :
    M₁.pV w o l₁ = M₂.pV w o l₂ := by
  have := h o
  rw [Q_eq_prod_pV M₁ {w} o l₁, Q_eq_prod_pV M₂ {w} o l₂,
    Finset.prod_singleton, Finset.prod_singleton] at this
  exact this

/-- Construct a `Block G {v}` from two strictly positive Markovian models `M₁, M₂` that agree
on `Q[{w}]` for every `w ≠ v`. -/
noncomputable def blockOfPair [IsEmpty U] {D : ObsDomain V} {v : V}
    (M₁ M₂ : CausalModel G D) (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive) :
    Block G ({v} : Finset V) where
  Dom := D.Dom
  fin := D.fin
  dec := D.dec
  ne := D.nonempty
  DomU := fun u => isEmptyElim u
  finU := fun u => isEmptyElim u
  decU := fun u => isEmptyElim u
  neU := fun u => isEmptyElim u
  pU := fun u => isEmptyElim u
  pU_pos := fun u => isEmptyElim u
  pU_sum := fun u => isEmptyElim u
  base w o _ := (M₁.pV w o (fun u => isEmptyElim u) + M₂.pV w o (fun u => isEmptyElim u)) / 2
  base_pos w o _ := by
    have h1 := pV_pos_of_isPositive hpos₁ w o (fun u => isEmptyElim u)
    have h2 := pV_pos_of_isPositive hpos₂ w o (fun u => isEmptyElim u)
    linarith
  base_local w o₁ o₂ _ _ hv hdir _ := by
    rw [M₁.pV_local w o₁ o₂ _ _ hv hdir (fun u => isEmptyElim u),
      M₂.pV_local w o₁ o₂ _ _ hv hdir (fun u => isEmptyElim u)]
  base_sum w o _ := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, M₁.pV_sum_one, M₂.pV_sum_one]
    norm_num
  delta w o _ := (M₁.pV w o (fun u => isEmptyElim u) - M₂.pV w o (fun u => isEmptyElim u)) / 2
  delta_local w o₁ o₂ _ _ hv hdir _ := by
    rw [M₁.pV_local w o₁ o₂ _ _ hv hdir (fun u => isEmptyElim u),
      M₂.pV_local w o₁ o₂ _ _ hv hdir (fun u => isEmptyElim u)]
  delta_le s _ o _ := by
    have h1 := M₁.pV_nonneg s o (fun u => isEmptyElim u)
    have h2 := M₂.pV_nonneg s o (fun u => isEmptyElim u)
    rw [abs_le]
    constructor <;> linarith

lemma blockOfPair_delta_sum [IsEmpty U] {D : ObsDomain V} {v : V}
    (M₁ M₂ : CausalModel G D) (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (o : ∀ w, (blockOfPair (v := v) M₁ M₂ hpos₁ hpos₂).Dom w) (l) :
    ∑ x : (blockOfPair (v := v) M₁ M₂ hpos₁ hpos₂).Dom v,
      (blockOfPair (v := v) M₁ M₂ hpos₁ hpos₂).delta v (Function.update o v x) l = 0 := by
  let o' : ObsAssign D := o
  change ∑ x : D.Dom v, (M₁.pV v (Function.update o' v x) (fun u => isEmptyElim u) -
      M₂.pV v (Function.update o' v x) (fun u => isEmptyElim u)) / 2 = 0
  rw [← Finset.sum_div, Finset.sum_sub_distrib, M₁.pV_sum_one, M₂.pV_sum_one]
  norm_num

/-- On `T = {v}` with `v ∉ Y`, the block functional of `blockOfPair M₁ M₂` equals
`(M₁.QXY X Y obs - M₂.QXY X Y obs) / 2`. -/
lemma blockOfPair_Phi_eq [IsEmpty U] {D : ObsDomain V} {v : V}
    (M₁ M₂ : CausalModel G D) (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (hother : ∀ w, w ≠ v → ∀ o, M₁.Q {w} o = M₂.Q {w} o)
    {X Y : Finset V} (hvY : v ∉ Y) (obs : ObsAssign D) :
    (blockOfPair (v := v) M₁ M₂ hpos₁ hpos₂).Phi ({v} : Finset V) X Y obs =
      (M₁.QXY X Y obs - M₂.QXY X Y obs) / 2 := by
  set b := blockOfPair (v := v) M₁ M₂ hpos₁ hpos₂
  let l₀ : ∀ u : U, b.DomU u := fun u => isEmptyElim u
  let l₁ : ∀ u : U, M₁.DomU u := fun u => isEmptyElim u
  let l₂ : ∀ u : U, M₂.DomU u := fun u => isEmptyElim u
  have hvS : v ∈ Finset.univ \ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvY⟩
  have hprod : ∀ o' : ObsAssign D,
      (∏ w ∈ Finset.univ \ Y, b.kern ({v} : Finset V) w o' l₀) =
        (M₁.Q (Finset.univ \ Y) o' - M₂.Q (Finset.univ \ Y) o') / 2 := by
    intro o'
    rw [← Finset.mul_prod_erase _ _ hvS, Q_eq_prod_pV M₁ _ o' l₁, Q_eq_prod_pV M₂ _ o' l₂,
      ← Finset.mul_prod_erase _ _ hvS, ← Finset.mul_prod_erase _ _ hvS]
    have hrest1 : ∏ w ∈ (Finset.univ \ Y).erase v, b.kern ({v} : Finset V) w o' l₀ =
        ∏ w ∈ (Finset.univ \ Y).erase v, M₁.pV w o' l₁ := by
      apply Finset.prod_congr rfl
      intro w hw
      have hwv : w ≠ v := Finset.ne_of_mem_erase hw
      have heq := pV_eq_of_Q_singleton (hother w hwv) o' l₁ l₂
      simp only [Block.kern, Finset.mem_singleton, hwv, ite_false, b, blockOfPair]
      rw [← heq]; ring
    have hrest2 : ∏ w ∈ (Finset.univ \ Y).erase v, M₂.pV w o' l₂ =
        ∏ w ∈ (Finset.univ \ Y).erase v, M₁.pV w o' l₁ := by
      apply Finset.prod_congr rfl
      intro w hw
      exact (pV_eq_of_Q_singleton (hother w (Finset.ne_of_mem_erase hw)) o' l₁ l₂).symm
    rw [hrest1, hrest2]
    simp only [Block.kern, Finset.mem_singleton, ite_true, b, blockOfPair]
    ring
  unfold Block.Phi CausalModel.QXY
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o' _
  have hsumL : (∑ l : (∀ u : U, b.DomU u),
      (∏ w ∈ Finset.univ \ Y, b.kern ({v} : Finset V) w o' l) * ∏ u : U, b.pU u (l u)) =
      ∏ w ∈ Finset.univ \ Y, b.kern ({v} : Finset V) w o' l₀ := by
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro l' _ hne; exact absurd (funext fun u => isEmptyElim u) hne
    · intro h; exact absurd (Finset.mem_univ l₀) h
  rw [hsumL, hprod o']
  let o'' : ObsAssign D := o'
  change (if AgreeOn (X ∪ Y) o'' obs then (1 : ℝ) else 0) *
      ((M₁.Q (Finset.univ \ Y) o'' - M₂.Q (Finset.univ \ Y) o'') / 2) =
    ((if AgreeOn (X ∪ Y) o'' obs then M₁.Q (Finset.univ \ Y) o'' else 0) -
      (if AgreeOn (X ∪ Y) o'' obs then M₂.Q (Finset.univ \ Y) o'' else 0)) / 2
  by_cases hag : AgreeOn (X ∪ Y) o'' obs
  · simp [hag]
  · simp [hag]

/-- Extract a `Block G {v}` from `¬ PGIdentifiable G (ℰ ∪ cptInputs {v}) X Y`: normalized on `v`,
vanishing on `T = {v}` for every `q ∈ ℰ` with `v ∉ q.2`, and nonzero at some assignment on `(X, Y)`. -/
lemma exists_block_of_not_PGIdentifiable [IsEmpty U] {v : V} {ℰ : Finset (Finset V × Finset V)}
    {X Y : Finset V} (hvY : v ∉ Y)
    (hnot : ¬ PGIdentifiable G (ℰ ∪ cptInputs ({v} : Finset V)) X Y) :
    ∃ b : Block G ({v} : Finset V),
      (∀ o l, ∑ x : b.Dom v, b.delta v (Function.update o v x) l = 0) ∧
      (∀ q ∈ ℰ, v ∉ q.2 → ∀ o, b.Phi ({v} : Finset V) q.1 q.2 o = 0) ∧
      (∃ o, b.Phi ({v} : Finset V) X Y o ≠ 0) := by
  unfold PGIdentifiable at hnot
  push Not at hnot
  obtain ⟨D, M₁, M₂, hpos₁, hpos₂, heq, obs, hne⟩ := hnot
  have hother : ∀ w, w ≠ v → ∀ o, M₁.Q {w} o = M₂.Q {w} o := by
    intro w hwv o
    have hmem : (({w} : Finset V), Finset.univ \ {w}) ∈ ℰ ∪ cptInputs ({v} : Finset V) :=
      Finset.mem_union_right _ (mem_cptInputs (by simp [hwv]))
    have hq := heq _ hmem o
    rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at hq
  refine ⟨blockOfPair (v := v) M₁ M₂ hpos₁ hpos₂,
    blockOfPair_delta_sum M₁ M₂ hpos₁ hpos₂, ?_, ?_⟩
  · intro q hq hvq o
    rw [blockOfPair_Phi_eq M₁ M₂ hpos₁ hpos₂ hother hvq o,
      heq q (Finset.mem_union_left _ hq) o, sub_self, zero_div]
  · refine ⟨obs, ?_⟩
    rw [blockOfPair_Phi_eq M₁ M₂ hpos₁ hpos₂ hother hvY obs]
    intro h0
    apply hne
    linarith

/-- **Semantic Single-Input Disjunction at σ = 1 (any Markovian DAG).**
If every CPT except `Q[{v}]` is TC-derivable from `𝒟`, and `v ∉ Y`, then a target `P_Y(X)` is
p-g-identifiable from `𝒟` iff either it is already p-g-identifiable from `cptInputs {v}` alone
or there exists a **single** input `p ∈ 𝒟` such that `P_Y(X)` is p-g-identifiable from
`{p} ∪ cptInputs {v}`. -/
theorem sigma_one_disjunction_semantic [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    (v : V) (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X Y : Finset V} (hvY : v ∉ Y) :
    PGIdentifiable G 𝒟 X Y ↔
      PGIdentifiable G (cptInputs ({v} : Finset V)) X Y ∨
      ∃ p ∈ 𝒟, PGIdentifiable G (insert p (cptInputs ({v} : Finset V))) X Y := by
  classical
  constructor
  · intro hid
    by_contra hnot
    push Not at hnot
    obtain ⟨hn0, hne⟩ := hnot
    have hex : ∀ i : Option {p // p ∈ 𝒟},
        ∃ b : Block G ({v} : Finset V),
          (∀ o l, ∑ x : b.Dom v, b.delta v (Function.update o v x) l = 0) ∧
          (∀ p : {p // p ∈ 𝒟}, i = some p → v ∉ p.1.2 →
            ∀ o, b.Phi ({v} : Finset V) p.1.1 p.1.2 o = 0) ∧
          (∃ o, b.Phi ({v} : Finset V) X Y o ≠ 0) := by
      intro i
      cases i with
      | none =>
        have hn0' : ¬ PGIdentifiable G (∅ ∪ cptInputs ({v} : Finset V)) X Y := by
          simpa using hn0
        obtain ⟨b, hbn, _, hbT⟩ := exists_block_of_not_PGIdentifiable hvY hn0'
        exact ⟨b, hbn, fun _ h => absurd h (by simp), hbT⟩
      | some p =>
        have hnp' : ¬ PGIdentifiable G ({p.1} ∪ cptInputs ({v} : Finset V)) X Y := by
          simpa [Finset.singleton_union] using hne p.1 p.2
        obtain ⟨b, hbn, hbE, hbT⟩ := exists_block_of_not_PGIdentifiable hvY hnp'
        refine ⟨b, hbn, fun q hq hvq o => ?_, hbT⟩
        cases Option.some.inj hq
        exact hbE p.1 (Finset.mem_singleton_self _) hvq o
    let B : Option {p // p ∈ 𝒟} → Block G ({v} : Finset V) := fun i => (hex i).choose
    have hspec : ∀ i, (∀ o l, ∑ x : (B i).Dom v, (B i).delta v (Function.update o v x) l = 0) ∧
        (∀ p : {p // p ∈ 𝒟}, i = some p → v ∉ p.1.2 →
          ∀ o, (B i).Phi ({v} : Finset V) p.1.1 p.1.2 o = 0) ∧
        (∃ o, (B i).Phi ({v} : Finset V) X Y o ≠ 0) := fun i => (hex i).choose_spec
    exact not_PGIdentifiable_of_singleton_blocks B hvY none (hspec none).1
      (fun p hp hvp => ⟨some ⟨p, hp⟩, (hspec (some ⟨p, hp⟩)).2.1 ⟨p, hp⟩ rfl hvp⟩)
      (fun i => (hspec i).2.2) hid
  · rintro (h0 | ⟨p, hp, hp_id⟩)
    · intro D M₁ M₂ h₁ h₂ heq obs
      refine h0 D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
      exact TCDerivable.sound (hcpt w hwv) D M₁ M₂ h₁ h₂ heq o
    · intro D M₁ M₂ h₁ h₂ heq obs
      refine hp_id D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact heq q hp o
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
        have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
        exact TCDerivable.sound (hcpt w hwv) D M₁ M₂ h₁ h₂ heq o

end MarkovBlock

/-! ### Part 3: Syntactic Single-Input Disjunction for `TCDerivable` at σ = 1 -/

section SyntacticDisjunction

variable {G : SemiMarkovianGraph V U}

/-- On a Markovian DAG, ANY atom `(X, P)` (not even requiring `X ⊆ P`) with `v ∉ P` is
TC-derivable from `cptInputs {v}` (via `hg` with singleton blocks). -/
theorem tcDerivable_of_not_mem_P [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {v : V}
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} (hvP : v ∉ P) :
    TCDerivable G 𝒟 X P := by
  classical
  let B : {w // w ∈ P} → Finset V := fun i => {i.val}
  have hP : BlockPartition G B := by
    refine ⟨?_, fun _ _ _ u => isEmptyElim u⟩
    intro i j hij
    exact Finset.disjoint_singleton.mpr (fun h => hij (Subtype.ext h))
  have hU : Finset.univ.biUnion B = P := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, B, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have hgP := TCDerivable.hg (𝒟 := 𝒟) (S := B) X
    (Finset.univ.image (fun i => ({i} : Finset {w // w ∈ P}))) hP ?_
    (singleton_flip_path (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · rwa [hU] at hgP
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    rw [hU, Finset.singleton_biUnion]
    have hi_ne : i.val ≠ v := fun h => hvP (h ▸ i.2)
    have hsub : openIdx G X P (B i) ⊆ B i := Finset.inter_subset_left
    exact TCDerivable.r1 Finset.Subset.rfl hsub (hcpt i.val hi_ne)

/-- If `T₀ ⊆ P`, `v ∈ T₀`, every non-`v` CPT is derivable, and `(openIdx G X P T₀, T₀)` is
derivable, then `(X, P)` is derivable (one `hg` step flipping `T₀` and the singletons of
`P \ T₀`). -/
theorem tcDerivable_of_block_with_v [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {v : V}
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P T₀ : Finset V}
    (hT₀P : T₀ ⊆ P) (hvT₀ : v ∈ T₀)
    (hT₀ : TCDerivable G 𝒟 (openIdx G X P T₀) T₀) :
    TCDerivable G 𝒟 X P := by
  classical
  let ι := Option {w // w ∈ P \ T₀}
  let B : ι → Finset V
    | none => T₀
    | some w => {w.val}
  have hP : BlockPartition G B := by
    refine ⟨?_, fun _ _ _ u => isEmptyElim u⟩
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact absurd rfl hij
      | some w =>
        exact Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp w.2).2
    | some w =>
      cases j with
      | none =>
        exact Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp w.2).2
      | some w' =>
        exact Finset.disjoint_singleton.mpr (fun h => hij (congrArg some (Subtype.ext h)))
  have hU : Finset.univ.biUnion B = P := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | none => exact hT₀P hi
      | some x =>
        rw [Finset.mem_singleton.mp hi]
        exact (Finset.mem_sdiff.mp x.2).1
    · intro hw
      by_cases hwT : w ∈ T₀
      · exact ⟨none, hwT⟩
      · exact ⟨some ⟨w, Finset.mem_sdiff.mpr ⟨hw, hwT⟩⟩, Finset.mem_singleton_self w⟩
  have hgP := TCDerivable.hg (𝒟 := 𝒟) (S := B) X
    (Finset.univ.image (fun i : ι => ({i} : Finset ι))) hP ?_
    (singleton_flip_path (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  · rwa [hU] at hgP
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    rw [hU, Finset.singleton_biUnion]
    cases i with
    | none => exact hT₀
    | some w =>
      have hwv : w.val ≠ v := fun h => (Finset.mem_sdiff.mp w.2).2 (h ▸ hvT₀)
      exact TCDerivable.r1 Finset.Subset.rfl Finset.inter_subset_left (hcpt w.val hwv)

/-- Along any flip path from `σ₁` to `σ₂` with `σ₁ i₀ ≠ σ₂ i₀`, some move `J` contains `i₀`. -/
lemma exists_move_mem_of_flip_path {ι : Type} [DecidableEq ι] {P : Finset ι → Prop}
    {σ₁ σ₂ : ι → Bool} (h : Relation.ReflTransGen (FlipStep P) σ₁ σ₂)
    {i₀ : ι} (hne : σ₁ i₀ ≠ σ₂ i₀) : ∃ J, P J ∧ i₀ ∈ J := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hbc ih =>
    by_cases h1 : σ₁ i₀ = b i₀
    · obtain ⟨J, bval, hPJ, _, rfl⟩ := hbc
      refine ⟨J, hPJ, ?_⟩
      by_contra hni
      apply hne
      rw [h1]
      simp [flipOn, hni]
    · exact ih h1

/-- **Core syntactic disjunction:** on a Markovian DAG, any atom derivable from `𝒟 ∪ cptInputs {v}`
is already derivable from `cptInputs {v}` alone or from `{p} ∪ cptInputs {v}` for a **single**
`p ∈ 𝒟`. -/
theorem tcDerivable_disjunction_core [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} (v : V)
    {X P : Finset V} (hd : TCDerivable G (𝒟 ∪ cptInputs ({v} : Finset V)) X P) :
    TCDerivable G (cptInputs ({v} : Finset V)) X P ∨
    ∃ p ∈ 𝒟, TCDerivable G (insert p (cptInputs ({v} : Finset V))) X P := by
  classical
  have hcpt0 : ∀ w, w ≠ v → TCDerivable G (cptInputs ({v} : Finset V)) {w} {w} := by
    intro w hw
    have h := TCDerivable.input (G := G) (𝒟 := cptInputs ({v} : Finset V))
      (p := ({w}, Finset.univ \ {w})) (mem_cptInputs (by simp [hw])) (by simp)
    simpa [compl_compl''] using h
  have hcpt1 : ∀ p, ∀ w, w ≠ v → TCDerivable G (insert p (cptInputs ({v} : Finset V))) {w} {w} :=
    fun p w hw => TCDerivable.mono (Finset.subset_insert _ _) (hcpt0 w hw)
  induction hd with
  | @input q hq hdisj =>
    rcases Finset.mem_union.mp hq with hq | hq
    · exact Or.inr ⟨q, hq, TCDerivable.input (Finset.mem_insert_self _ _) hdisj⟩
    · exact Or.inl (TCDerivable.input hq hdisj)
  | empty P => exact Or.inl (TCDerivable.empty P)
  | canon_down hXP _ ih =>
    rcases ih with h | ⟨p, hp, h⟩
    · exact Or.inl (TCDerivable.canon_down hXP h)
    · exact Or.inr ⟨p, hp, TCDerivable.canon_down hXP h⟩
  | canon_up hXP _ ih =>
    rcases ih with h | ⟨p, hp, h⟩
    · exact Or.inl (TCDerivable.canon_up hXP h)
    · exact Or.inr ⟨p, hp, TCDerivable.canon_up hXP h⟩
  | r1 hXP hX'X _ ih =>
    rcases ih with h | ⟨p, hp, h⟩
    · exact Or.inl (TCDerivable.r1 hXP hX'X h)
    · exact Or.inr ⟨p, hp, TCDerivable.r1 hXP hX'X h⟩
  | r2 C hXP hanc _ ih =>
    rcases ih with h | ⟨p, hp, h⟩
    · exact Or.inl (TCDerivable.r2 C hXP hanc h)
    · exact Or.inr ⟨p, hp, TCDerivable.r2 C hXP hanc h⟩
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT _ =>
    by_cases hv2 : v ∈ S₂
    · have hv1 : v ∉ S₁ := Finset.disjoint_right.mp hdisj hv2
      rcases ihT with h | ⟨p, hp, h⟩
      · exact Or.inl (TCDerivable.r4 hdisj hlat h12 h21 h (tcDerivable_of_not_mem_P hcpt0 hv1))
      · exact Or.inr ⟨p, hp, TCDerivable.r4 hdisj hlat h12 h21 h
          (tcDerivable_of_not_mem_P (hcpt1 p) hv1)⟩
    · exact Or.inl (tcDerivable_of_not_mem_P hcpt0 hv2)
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    by_cases hv : v ∈ A ∪ Mid ∪ L
    · by_cases hvM : v ∈ Mid
      · have hsub : Mid ⊆ A ∪ Mid ∪ L := fun x hx =>
          Finset.mem_union_left _ (Finset.mem_union_right _ hx)
        rcases ih3 with h | ⟨p, hp, h⟩
        · exact Or.inl (tcDerivable_of_block_with_v hcpt0 hsub hvM h)
        · exact Or.inr ⟨p, hp, tcDerivable_of_block_with_v (hcpt1 p) hsub hvM h⟩
      · by_cases hvA : v ∈ A
        · have hvL : v ∉ L := Finset.disjoint_left.mp hAL hvA
          have hvML : v ∉ Mid ∪ L := by simp [hvM, hvL]
          rcases ih1 with h | ⟨p, hp, h⟩
          · exact Or.inl (TCDerivable.r3 hAM hAL hML lAM lAL lML h
              (tcDerivable_of_not_mem_P hcpt0 hvML) (tcDerivable_of_not_mem_P hcpt0 hvM))
          · exact Or.inr ⟨p, hp, TCDerivable.r3 hAM hAL hML lAM lAL lML h
              (tcDerivable_of_not_mem_P (hcpt1 p) hvML) (tcDerivable_of_not_mem_P (hcpt1 p) hvM)⟩
        · have hvL : v ∈ L := by
            rcases Finset.mem_union.mp hv with h | h
            · rcases Finset.mem_union.mp h with h | h
              · exact absurd h hvA
              · exact absurd h hvM
            · exact h
          have hvAM : v ∉ A ∪ Mid := by simp [hvA, hvM]
          rcases ih2 with h | ⟨p, hp, h⟩
          · exact Or.inl (TCDerivable.r3 hAM hAL hML lAM lAL lML
              (tcDerivable_of_not_mem_P hcpt0 hvAM) h (tcDerivable_of_not_mem_P hcpt0 hvM))
          · exact Or.inr ⟨p, hp, TCDerivable.r3 hAM hAL hML lAM lAL lML
              (tcDerivable_of_not_mem_P (hcpt1 p) hvAM) h
              (tcDerivable_of_not_mem_P (hcpt1 p) hvM)⟩
    · exact Or.inl (tcDerivable_of_not_mem_P hcpt0 hv)
  | @hg ι _ _ S X 𝒥 hP _ hpath ih =>
    by_cases hv : v ∈ Finset.univ.biUnion S
    · obtain ⟨i₀, _, hvi₀⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨J₀, hJ₀, hi₀J₀⟩ := exists_move_mem_of_flip_path hpath (i₀ := i₀) (by decide)
      have hsub : J₀.biUnion S ⊆ Finset.univ.biUnion S :=
        Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J₀)
      have hvT₀ : v ∈ J₀.biUnion S := Finset.mem_biUnion.mpr ⟨i₀, hi₀J₀, hvi₀⟩
      rcases ih J₀ hJ₀ with h | ⟨p, hp, h⟩
      · exact Or.inl (tcDerivable_of_block_with_v hcpt0 hsub hvT₀ h)
      · exact Or.inr ⟨p, hp, tcDerivable_of_block_with_v (hcpt1 p) hsub hvT₀ h⟩
    · exact Or.inl (tcDerivable_of_not_mem_P hcpt0 hv)

/-- **Syntactic Single-Input Disjunction at σ = 1 (any Markovian DAG).** -/
theorem sigma_one_disjunction_TC [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} (v : V)
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} :
    TCDerivable G 𝒟 X P ↔
      TCDerivable G (cptInputs ({v} : Finset V)) X P ∨
      ∃ p ∈ 𝒟, TCDerivable G (insert p (cptInputs ({v} : Finset V))) X P := by
  have hcut : ∀ q ∈ cptInputs ({v} : Finset V), Disjoint q.1 q.2 →
      TCDerivable G 𝒟 q.1 (Finset.univ \ q.2) := by
    intro q hq _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
    simpa [compl_compl''] using hcpt w hwv
  constructor
  · intro hd
    exact tcDerivable_disjunction_core v
      (TCDerivable.mono Finset.subset_union_left hd)
  · rintro (h | ⟨p, hp, h⟩)
    · exact TCDerivable.cut hcut h
    · refine TCDerivable.cut (fun q hq hdisj => ?_) h
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact TCDerivable.input hp hdisj
      · exact hcut q hq hdisj

end SyntacticDisjunction

/-! ### Part 4: Reduction of full σ = 1 completeness to single-input σ = 1 completeness -/

section Reduction

variable {G : SemiMarkovianGraph V U}

/-- Single-input σ = 1 completeness at `v`: for every single disjoint input `p` (together with
all non-`v` CPTs) and every target `(X, P)` with `X ⊆ P` and `v ∈ P`, non-derivability implies
non-identifiability. -/
def SingleInputSigmaOneComplete (G : SemiMarkovianGraph V U) (v : V) : Prop :=
  ∀ (p : Finset V × Finset V) (X P : Finset V), Disjoint p.1 p.2 → X ⊆ P → v ∈ P →
    ¬ TCDerivable G (insert p (cptInputs ({v} : Finset V))) X P →
    ¬ PGIdentifiable G (insert p (cptInputs ({v} : Finset V))) X (Finset.univ \ P)

/-- **Zero-input σ = 1 completeness:** if `T = (X, P)` is not derivable from `cptInputs {v}` alone
(so `v ∈ Anc_{G[P]}(X)`), then `T` is not p-g-identifiable from `cptInputs {v}` alone.
(Follows immediately from `TCAncestralInputs.tc_complete_of_ancestral_inputs` since every
input of `cptInputs {v}` is a CPT atom, hence ancestral!) -/
theorem zero_input_sigma_one_not_PGIdentifiable [IsEmpty U] (v : V) {X P : Finset V}
    (hXP : X ⊆ P) (hnot : ¬ TCDerivable G (cptInputs ({v} : Finset V)) X P) :
    ¬ PGIdentifiable G (cptInputs ({v} : Finset V)) X (Finset.univ \ P) := by
  -- Actually `v ∈ Anc_{G[P]}(X)` since otherwise `tcDerivable_of_not_reads` derives `(X, P)`.
  -- And `cptInputs {v}` consists solely of ancestral inputs (`Q[{w}]` for `w ≠ v`).
  intro hid
  have hXY : Disjoint X (Finset.univ \ P) :=
    Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (hXP hwX))
  have hanc : ∀ q ∈ cptInputs ({v} : Finset V), Disjoint q.1 q.2 ∧
      G.ancIn (Finset.univ \ q.2) q.1 = q.1 := by
    intro q hq
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨by simp, ?_⟩
    rw [compl_compl'']
    apply Finset.Subset.antisymm (G.ancIn_subset _ _) (G.subset_ancIn Finset.Subset.rfl)
  have hd : TCIdentifies G (cptInputs ({v} : Finset V)) X (Finset.univ \ P) :=
    (TCAncestralInputs.tc_complete_of_ancestral_inputs' hXY hanc).mp hid
  unfold TCIdentifies at hd
  rw [compl_compl''] at hd
  exact hnot hd

/-- **Main Reduction Theorem:** On any Markovian DAG `G`, full multi-input σ = 1 completeness
at `v` (`TCIdentity.SigmaOneComplete G v`) is equivalent to single-input σ = 1 completeness
(`SingleInputSigmaOneComplete G v`). -/
theorem sigma_one_complete_of_single_input [IsEmpty U] (v : V)
    (hsingle : SingleInputSigmaOneComplete G v) :
    TCIdentity.SigmaOneComplete G v := by
  intro 𝒟 X P hDisj hXP hcpt hT hid
  by_cases hvP : v ∈ P
  · have hvY : v ∉ Finset.univ \ P := by simp [hvP]
    rcases (sigma_one_disjunction_semantic v hcpt hvY).mp hid with h0 | ⟨p, hp, hpid⟩
    · exact zero_input_sigma_one_not_PGIdentifiable v hXP
        (fun hd => hT ((sigma_one_disjunction_TC v hcpt).mpr (Or.inl hd))) h0
    · exact hsingle p X P (hDisj p hp) hXP hvP
        (fun hd => hT ((sigma_one_disjunction_TC v hcpt).mpr (Or.inr ⟨p, hp, hd⟩))) hpid
  · exact hT (tcDerivable_of_not_mem_P hcpt hvP)

end Reduction

end TCSigmaOneDisjunction
end Causality
