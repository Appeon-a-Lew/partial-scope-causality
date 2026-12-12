import Causality.TCSigmaOneDisjunction
import Causality.TCStrata
import Causality.TCGauge

/-!
# Single-Input σ = 1: Exact `(R1 + canon + R4)* + HG` Calculus and R4-Reduction Equivalence

Combined with `TCSigmaOneDisjunction.sigma_one_complete_of_single_input`, full σ = 1 completeness
on any Markovian DAG `G` reduces to a single `v`-reading input `E = (X_E, P_E)` together with
`cptInputs {v}` (all non-`v` CPTs).

## Contents
* `r4Edge G X P a b`: undirected adjacency along directed edges `a → b` inside `P` whose tail `a`
  is summed (`a ∉ X`).
* `r4Comp G X P v`: connected component of `v` under `r4Edge G X P` inside `P`.
* `r4Comp_derivable`: from `(X, P)` and all non-`v` CPTs, `R4` derives `(X ∩ r4Comp, r4Comp)`.
* `SingleReach G v X_E P_E`: atoms reachable from `(X_E, P_E)` by iterating `R1 + canon` and `R4`.
* `SingleDerives G v X_E P_E X_T P_T`: some `(X, P) ∈ SingleReach` has `P ⊆ P_T` and
  `openIdx G X_T P_T P ⊆ X`.
* `SingleDerives.to_TCDerivable`: soundness of `SingleDerives` into `TCDerivable`.
* `PGIdentifiable_single_iff_r4Comp_input`, `PGIdentifiable_single_iff_r4Comp_target`:
  at σ = 1, `R4`-reducing the single input `E` or the target `T` preserves both `PGIdentifiable`
  and `TCDerivable` identically.
-/

open scoped BigOperators

namespace Causality
namespace TCSingleInputSigmaOne

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

section R4Component

variable (G : SemiMarkovianGraph V U)

/-- Directed edge inside `P` with summed tail (`a ∉ X`). -/
def sumDir (X P : Finset V) (a b : V) : Prop :=
  a ∈ P ∧ b ∈ P ∧ a ∉ X ∧ G.dir a b

/-- Undirected adjacency along `sumDir`. -/
def r4Adj (X P : Finset V) (a b : V) : Prop :=
  sumDir G X P a b ∨ sumDir G X P b a

/-- The `R4`-component of `v` in `(X, P)`: vertices of `P` reachable from `v` via `r4Adj`. -/
noncomputable def r4Comp (X P : Finset V) (v : V) : Finset V := by
  classical
  exact P.filter (fun w => Relation.ReflTransGen (r4Adj G X P) v w)

lemma mem_r4Comp_iff {X P : Finset V} {v w : V} :
    w ∈ r4Comp G X P v ↔ w ∈ P ∧ Relation.ReflTransGen (r4Adj G X P) v w := by
  classical
  unfold r4Comp
  simp

lemma self_mem_r4Comp {X P : Finset V} {v : V} (hvP : v ∈ P) : v ∈ r4Comp G X P v :=
  (mem_r4Comp_iff G).mpr ⟨hvP, Relation.ReflTransGen.refl⟩

lemma r4Comp_subset (X P : Finset V) (v : V) : r4Comp G X P v ⊆ P :=
  fun _ hw => ((mem_r4Comp_iff G).mp hw).1

lemma r4Adj_symm {X P : Finset V} {a b : V} (h : r4Adj G X P a b) : r4Adj G X P b a :=
  h.symm

/-- Every edge crossing between `r4Comp G X P v` and `P \ r4Comp G X P v` has its tail in `X`. -/
lemma r4Comp_cross_open {X P : Finset V} {v : V} :
    (∀ a ∈ P \ r4Comp G X P v, ∀ b ∈ r4Comp G X P v, G.dir b a → b ∈ X) ∧
    (∀ a ∈ r4Comp G X P v, ∀ b ∈ P \ r4Comp G X P v, G.dir b a → b ∈ X) := by
  constructor
  · intro a ha b hb hdir
    by_contra hbX
    have haP : a ∈ P := (Finset.mem_sdiff.mp ha).1
    have hbP : b ∈ P := r4Comp_subset G X P v hb
    have hvb := ((mem_r4Comp_iff G).mp hb).2
    have hva : Relation.ReflTransGen (r4Adj G X P) v a :=
      Relation.ReflTransGen.tail hvb (Or.inl ⟨hbP, haP, hbX, hdir⟩)
    exact (Finset.mem_sdiff.mp ha).2 ((mem_r4Comp_iff G).mpr ⟨haP, hva⟩)
  · intro a ha b hb hdir
    by_contra hbX
    have haP : a ∈ P := r4Comp_subset G X P v ha
    have hbP : b ∈ P := (Finset.mem_sdiff.mp hb).1
    have hva := ((mem_r4Comp_iff G).mp ha).2
    have hvb : Relation.ReflTransGen (r4Adj G X P) v b :=
      Relation.ReflTransGen.tail hva (Or.inr ⟨hbP, haP, hbX, hdir⟩)
    exact (Finset.mem_sdiff.mp hb).2 ((mem_r4Comp_iff G).mpr ⟨hbP, hvb⟩)

/-- **Pure-product factorisation along `r4Comp`** (Markovian DAG):
`Q(X, V \ P) = Q(X ∩ (P \ B), V \ (P \ B)) * Q(X ∩ B, V \ B)` where `B = r4Comp G X P v`. -/
theorem QXY_eq_mul_r4Comp [IsEmpty U] {D : ObsDomain V} (M : CausalModel G D)
    {X P : Finset V} {v : V} (obs : ObsAssign D) :
    M.QXY X (Finset.univ \ P) obs =
      M.QXY (X ∩ (P \ r4Comp G X P v)) (Finset.univ \ (P \ r4Comp G X P v)) obs *
      M.QXY (X ∩ r4Comp G X P v) (Finset.univ \ r4Comp G X P v) obs := by
  set B := r4Comp G X P v
  set S₁ := P \ B
  have hsub : B ⊆ P := r4Comp_subset G X P v
  have hU : S₁ ∪ B = P := Finset.sdiff_union_of_subset hsub
  have hdisj : Disjoint S₁ B := Finset.sdiff_disjoint
  have hlat : NoCrossLatent G S₁ B := fun u => isEmptyElim u
  obtain ⟨h12, h21⟩ := r4Comp_cross_open G (X := X) (P := P) (v := v)
  have hmul := QXY_eq_block_mul_block M hdisj hlat h12 h21 obs
  rw [hU] at hmul
  have ho1 : openIdx G X P S₁ = X ∩ S₁ := by
    ext w
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hw1, hwX | ⟨y, ⟨hyP, hy1⟩, hdir⟩⟩
      · exact ⟨hwX, hw1⟩
      · have hyB : y ∈ B := by
          by_contra hyB
          exact hy1 (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩)
        exact ⟨h21 y hyB w hw1 hdir, hw1⟩
    · rintro ⟨hwX, hw1⟩; exact ⟨hw1, Or.inl hwX⟩
  have ho2 : openIdx G X P B = X ∩ B := by
    ext w
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwB, hwX | ⟨y, ⟨hyP, hyB⟩, hdir⟩⟩
      · exact ⟨hwX, hwB⟩
      · exact ⟨h12 y (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩) w hwB hdir, hwB⟩
    · rintro ⟨hwX, hwB⟩; exact ⟨hwB, Or.inl hwX⟩
  unfold blockQ at hmul
  rw [ho1, ho2] at hmul
  exact hmul

/-- **R4-shrinking in TC:** on a Markovian DAG with all non-`v` CPTs derivable, `(X, P)` with
`v ∈ P` TC-derives `(X ∩ r4Comp G X P v, r4Comp G X P v)`. -/
theorem r4Comp_derivable [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {v : V}
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} (hvP : v ∈ P)
    (hXP : TCDerivable G 𝒟 X P) :
    TCDerivable G 𝒟 (X ∩ r4Comp G X P v) (r4Comp G X P v) := by
  set B := r4Comp G X P v
  set S₁ := P \ B
  have hsub : B ⊆ P := r4Comp_subset G X P v
  have hU : S₁ ∪ B = P := Finset.sdiff_union_of_subset hsub
  have hdisj : Disjoint S₁ B := Finset.sdiff_disjoint
  have hlat : NoCrossLatent G S₁ B := fun u => isEmptyElim u
  obtain ⟨h12, h21⟩ := r4Comp_cross_open G (X := X) (P := P) (v := v)
  have hv1 : v ∉ S₁ := fun h => (Finset.mem_sdiff.mp h).2 (self_mem_r4Comp G hvP)
  have hS1 : TCDerivable G 𝒟 (openIdx G X (S₁ ∪ B) S₁) S₁ :=
    tcDerivable_of_not_mem_P hcpt hv1
  rw [← hU] at hXP
  have h4 := TCDerivable.r4 hdisj hlat h12 h21 hXP hS1
  have ho2 : openIdx G X (S₁ ∪ B) B = X ∩ B := by
    rw [hU]
    ext w
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwB, hwX | ⟨y, ⟨hyP, hyB⟩, hdir⟩⟩
      · exact ⟨hwX, hwB⟩
      · exact ⟨h12 y (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩) w hwB hdir, hwB⟩
    · rintro ⟨hwX, hwB⟩; exact ⟨hwB, Or.inl hwX⟩
  rwa [ho2] at h4

/-- Conversely, `(X ∩ r4Comp, r4Comp)` together with all non-`v` CPTs TC-derives `(X, P)`
(by one `hg` step with `T₀ = r4Comp`). -/
theorem of_r4Comp_derivable [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} {v : V}
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} (hvP : v ∈ P)
    (hB : TCDerivable G 𝒟 (X ∩ r4Comp G X P v) (r4Comp G X P v)) :
    TCDerivable G 𝒟 X P := by
  set B := r4Comp G X P v
  have hsub : B ⊆ P := r4Comp_subset G X P v
  have hvB : v ∈ B := self_mem_r4Comp G hvP
  obtain ⟨h12, _⟩ := r4Comp_cross_open G (X := X) (P := P) (v := v)
  have ho2 : openIdx G X P B = X ∩ B := by
    ext w
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨hwB, hwX | ⟨y, ⟨hyP, hyB⟩, hdir⟩⟩
      · exact ⟨hwX, hwB⟩
      · exact ⟨h12 y (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩) w hwB hdir, hwB⟩
    · rintro ⟨hwX, hwB⟩; exact ⟨hwB, Or.inl hwX⟩
  apply tcDerivable_of_block_with_v hcpt hsub hvB
  rw [ho2]; exact hB

end R4Component

section SingleReachCalculus

variable (G : SemiMarkovianGraph V U)

/-- Atoms `(X, P)` reachable from `(X_E, P_E)` by iterating `R1 + canon_down` and `R4` (`r4Comp`),
always keeping `X ⊆ P` and `v ∈ P`. -/
inductive SingleReach (v : V) (X_E P_E : Finset V) : Finset V → Finset V → Prop
  | start : X_E ⊆ P_E → v ∈ P_E → SingleReach v X_E P_E X_E P_E
  | r1_canon {X P X' : Finset V} : SingleReach v X_E P_E X P → X' ⊆ X →
      v ∈ G.ancIn P X' → SingleReach v X_E P_E X' (G.ancIn P X')
  | r4_step {X P : Finset V} : SingleReach v X_E P_E X P →
      SingleReach v X_E P_E (X ∩ r4Comp G X P v) (r4Comp G X P v)

lemma SingleReach.sub_and_mem {v : V} {X_E P_E X P : Finset V}
    (h : SingleReach G v X_E P_E X P) : X ⊆ P ∧ v ∈ P := by
  induction h with
  | start hsub hv => exact ⟨hsub, hv⟩
  | r1_canon _ hX'X hv ih =>
    exact ⟨G.subset_ancIn (hX'X.trans ih.1), hv⟩
  | r4_step _ ih =>
    exact ⟨Finset.inter_subset_right, self_mem_r4Comp G ih.2⟩

/-- **The exact single-input σ = 1 calculus predicate `(R1 + canon + R4)* + HG`.** -/
def SingleDerives (v : V) (X_E P_E X_T P_T : Finset V) : Prop :=
  ∃ X P : Finset V, SingleReach G v X_E P_E X P ∧ P ⊆ P_T ∧ openIdx G X_T P_T P ⊆ X

/-- Every atom in `SingleReach` is TC-derivable from `{E} ∪ cptInputs {v}`. -/
theorem SingleReach.to_TCDerivable [IsEmpty U] {v : V} {X_E P_E X P : Finset V}
    (h : SingleReach G v X_E P_E X P) :
    TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X P := by
  have hcpt : ∀ w, w ≠ v →
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := ({w}, Finset.univ \ {w}))
      (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
    simpa [compl_compl''] using h0
  induction h with
  | start hsub _ =>
    have hdisj : Disjoint X_E (Finset.univ \ P_E) :=
      Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (hsub hwX))
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := (X_E, Finset.univ \ P_E)) (Finset.mem_insert_self _ _) hdisj
    simpa [compl_compl''] using h0
  | r1_canon hR hX'X _ ih =>
    have hXP := hR.sub_and_mem.1
    exact TCDerivable.canon_down (hX'X.trans hXP) (TCDerivable.r1 hXP hX'X ih)
  | r4_step hR ih =>
    exact r4Comp_derivable G hcpt hR.sub_and_mem.2 ih

/-- **Soundness of `SingleDerives`:** if `SingleDerives G v X_E P_E X_T P_T` holds, then
`(X_T, P_T)` is TC-derivable from `{E} ∪ cptInputs {v}` (using only `R1`, `canon_down`, `R4`,
and one `hg` step). -/
theorem SingleDerives.to_TCDerivable [IsEmpty U] {v : V} {X_E P_E X_T P_T : Finset V}
    (h : SingleDerives G v X_E P_E X_T P_T) :
    TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) X_T P_T := by
  obtain ⟨X, P, hR, hPP, hopen⟩ := h
  have hcpt : ∀ w, w ≠ v →
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := ({w}, Finset.univ \ {w}))
      (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
    simpa [compl_compl''] using h0
  have hder : TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (openIdx G X_T P_T P) P :=
    TCDerivable.r1 hR.sub_and_mem.1 hopen hR.to_TCDerivable
  exact tcDerivable_of_block_with_v hcpt hPP hR.sub_and_mem.2 hder

end SingleReachCalculus

/-! ### Part 3: R4-reduction equivalence at σ = 1 (both semantic and syntactic) -/

section R4Equiv

variable {G : SemiMarkovianGraph V U}

lemma QXY_pos_of_isPositive [IsEmpty U] {D : ObsDomain V} {M : CausalModel G D}
    (hpos : M.IsPositive) (X Y : Finset V) (obs : ObsAssign D) :
    0 < M.QXY X Y obs := by
  unfold CausalModel.QXY
  refine Finset.sum_pos' (fun o' _ => M.Q_nonneg _ o') ⟨obs, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  · rw [Q_eq_prod_pV M _ obs (fun u => isEmptyElim u)]
    exact Finset.prod_pos (fun w _ => pV_pos_of_isPositive hpos w obs (fun u => isEmptyElim u))

/-- On a Markovian DAG, two positive models agreeing on all CPTs except `v` agree on `Q(X, V \ P)`
iff they agree on its `r4Comp`-reduced atom `Q(X ∩ B, V \ B)` (`B = r4Comp G X P v`). -/
lemma QXY_eq_iff_r4Comp [IsEmpty U] {D : ObsDomain V} {v : V}
    {M₁ M₂ : CausalModel G D} (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (hother : ∀ w, w ≠ v → ∀ o, M₁.Q {w} o = M₂.Q {w} o)
    {X P : Finset V} (hvP : v ∈ P) :
    (∀ obs, M₁.QXY X (Finset.univ \ P) obs = M₂.QXY X (Finset.univ \ P) obs) ↔
    (∀ obs, M₁.QXY (X ∩ r4Comp G X P v) (Finset.univ \ r4Comp G X P v) obs =
      M₂.QXY (X ∩ r4Comp G X P v) (Finset.univ \ r4Comp G X P v) obs) := by
  set B := r4Comp G X P v
  set S₁ := P \ B
  have hvS₁ : v ∉ S₁ := fun h => (Finset.mem_sdiff.mp h).2 (self_mem_r4Comp G hvP)
  have hcpt : ∀ w, w ≠ v → TCDerivable G (cptInputs ({v} : Finset V)) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G) (𝒟 := cptInputs ({v} : Finset V))
      (p := ({w}, Finset.univ \ {w})) (mem_cptInputs (by simp [hw])) (by simp)
    simpa [compl_compl''] using h0
  have hS1_der : TCDerivable G (cptInputs ({v} : Finset V)) (X ∩ S₁) S₁ :=
    tcDerivable_of_not_mem_P hcpt hvS₁
  have hS1_eq : ∀ obs, M₁.QXY (X ∩ S₁) (Finset.univ \ S₁) obs =
      M₂.QXY (X ∩ S₁) (Finset.univ \ S₁) obs := by
    intro obs
    refine TCDerivable.sound hS1_der D M₁ M₂ hpos₁ hpos₂ (fun q hq o => ?_) obs
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
    rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
    exact hother w hwv o
  constructor
  · intro h obs
    have hm := h obs
    rw [QXY_eq_mul_r4Comp G M₁ obs, QXY_eq_mul_r4Comp G M₂ obs, hS1_eq obs] at hm
    exact mul_left_cancel₀ (ne_of_gt (QXY_pos_of_isPositive hpos₂ (X ∩ S₁) (Finset.univ \ S₁) obs)) hm
  · intro h obs
    rw [QXY_eq_mul_r4Comp G M₁ obs, QXY_eq_mul_r4Comp G M₂ obs, hS1_eq obs, h obs]

/-- **R4-reduction equivalence for the single input `E` at σ = 1.** -/
theorem PGIdentifiable_single_iff_r4Comp_input [IsEmpty U] {v : V} {X_E P_E X_T P_T : Finset V}
    (hvE : v ∈ P_E) :
    PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) ↔
    PGIdentifiable G
      (insert (X_E ∩ r4Comp G X_E P_E v, Finset.univ \ r4Comp G X_E P_E v)
        (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) := by
  set R := r4Comp G X_E P_E v
  set p₀ : Finset V × Finset V := (X_E, Finset.univ \ P_E)
  set p₁ : Finset V × Finset V := (X_E ∩ R, Finset.univ \ R)
  have helper : ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D) (_ : M₁.IsPositive) (_ : M₂.IsPositive),
      (∀ q ∈ cptInputs ({v} : Finset V), ∀ o, M₁.QXY q.1 q.2 o = M₂.QXY q.1 q.2 o) →
      ∀ w, w ≠ v → ∀ o, M₁.Q {w} o = M₂.Q {w} o := by
    intro D M₁ M₂ _ _ h w hwv o
    have := h ({w}, Finset.univ \ {w}) (mem_cptInputs (by simp [hwv])) o
    rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this
  constructor <;> intro hid D M₁ M₂ h₁ h₂ heq obs
  · have hother := helper D M₁ M₂ h₁ h₂ (fun q hq => heq q (Finset.mem_insert_of_mem hq))
    have hE1 : ∀ o, M₁.QXY (X_E ∩ R) (Finset.univ \ R) o = M₂.QXY (X_E ∩ R) (Finset.univ \ R) o :=
      heq p₁ (Finset.mem_insert_self p₁ _)
    have hE0 := (QXY_eq_iff_r4Comp h₁ h₂ hother hvE).mpr hE1
    refine hid D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hE0 o
    · exact heq q (Finset.mem_insert_of_mem hq) o
  · have hother := helper D M₁ M₂ h₁ h₂ (fun q hq => heq q (Finset.mem_insert_of_mem hq))
    have hE0 : ∀ o, M₁.QXY X_E (Finset.univ \ P_E) o = M₂.QXY X_E (Finset.univ \ P_E) o :=
      heq p₀ (Finset.mem_insert_self p₀ _)
    have hE1 := (QXY_eq_iff_r4Comp h₁ h₂ hother hvE).mp hE0
    refine hid D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hE1 o
    · exact heq q (Finset.mem_insert_of_mem hq) o

/-- **R4-reduction equivalence for the target `T` at σ = 1.** -/
theorem PGIdentifiable_single_iff_r4Comp_target [IsEmpty U] {v : V} {p : Finset V × Finset V}
    {X_T P_T : Finset V} (hvT : v ∈ P_T) :
    PGIdentifiable G (insert p (cptInputs ({v} : Finset V))) X_T (Finset.univ \ P_T) ↔
    PGIdentifiable G (insert p (cptInputs ({v} : Finset V)))
      (X_T ∩ r4Comp G X_T P_T v) (Finset.univ \ r4Comp G X_T P_T v) := by
  have helper : ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D) (_ : M₁.IsPositive) (_ : M₂.IsPositive),
      (∀ q ∈ cptInputs ({v} : Finset V), ∀ o, M₁.QXY q.1 q.2 o = M₂.QXY q.1 q.2 o) →
      ∀ w, w ≠ v → ∀ o, M₁.Q {w} o = M₂.Q {w} o := by
    intro D M₁ M₂ _ _ h w hwv o
    have := h ({w}, Finset.univ \ {w}) (mem_cptInputs (by simp [hwv])) o
    rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this
  constructor <;> intro hid D M₁ M₂ h₁ h₂ heq obs
  · have hother := helper D M₁ M₂ h₁ h₂ (fun q hq => heq q (Finset.mem_insert_of_mem hq))
    exact (QXY_eq_iff_r4Comp h₁ h₂ hother hvT).mp (fun o => hid D M₁ M₂ h₁ h₂ heq o) obs
  · have hother := helper D M₁ M₂ h₁ h₂ (fun q hq => heq q (Finset.mem_insert_of_mem hq))
    exact (QXY_eq_iff_r4Comp h₁ h₂ hother hvT).mpr (fun o => hid D M₁ M₂ h₁ h₂ heq o) obs

end R4Equiv

/-! ### Part 4: Case 1 (Rank-counting kill when a summed vertex of `E` in `{v} ∪ pa(v)` is fixed in `T`) -/

section Case1RankCount

variable {G : SemiMarkovianGraph V U}

/-- Domain giving vertex `q` size `M` and every other vertex `Bool`. -/
def oneBigDom (q : V) (M : ℕ) [NeZero M] : ObsDomain V where
  Dom w := if w = q then Fin M else Bool
  fin w := by split_ifs <;> infer_instance
  dec w := by split_ifs <;> infer_instance
  nonempty w := by
    split_ifs
    · exact ⟨0⟩
    · exact ⟨false⟩

/-- Uniform strictly positive Markovian model on any `ObsDomain V`. -/
noncomputable def unifModel [IsEmpty U] (G : SemiMarkovianGraph V U) (D : ObsDomain V) :
    CausalModel G D where
  DomU u := isEmptyElim u
  finU u := isEmptyElim u
  decU u := isEmptyElim u
  nonemptyU u := isEmptyElim u
  pU u := isEmptyElim u
  pU_nonneg u := isEmptyElim u
  pU_sum_one u := isEmptyElim u
  pV w _ _ := 1 / (Fintype.card (D.Dom w) : ℝ)
  pV_nonneg w _ _ := by positivity
  pV_local _ _ _ _ _ _ _ _ := rfl
  pV_sum_one w _ _ := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (Fintype.card (D.Dom w) : ℝ) := by
      exact Nat.cast_pos.mpr Fintype.card_pos
    field_simp [ne_of_gt hpos]

lemma unifModel_isPositive [IsEmpty U] (G : SemiMarkovianGraph V U) (D : ObsDomain V) :
    (unifModel G D).IsPositive := by
  intro obs
  rw [CausalModel.Pobs, Q_eq_prod_pV (unifModel G D) _ obs (fun u => isEmptyElim u)]
  apply Finset.prod_pos
  intro w _
  show (0 : ℝ) < 1 / (Fintype.card (D.Dom w) : ℝ)
  have hpos : (0 : ℝ) < (Fintype.card (D.Dom w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- A linear map from a higher-dimensional finite-dimensional vector space to a lower-dimensional
one has a nonzero kernel element. -/
lemma exists_ker_ne_zero {α β : Type} [Fintype α] [Fintype β]
    (hcard : Fintype.card β < Fintype.card α) (L : (α → ℝ) →ₗ[ℝ] (β → ℝ)) :
    ∃ g : α → ℝ, g ≠ 0 ∧ L g = 0 := by
  by_contra hall
  push Not at hall
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    by_contra hg0
    exact hall g hg0 hg
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi] at hle
  omega

/-- Cast `oneBigDom q M` at `q` to `Fin M`. -/
def castBig {q : V} {M : ℕ} [NeZero M] (x : (oneBigDom q M).Dom q) : Fin M :=
  cast (by simp [oneBigDom]) x

/-- Cast `Fin M` to `(oneBigDom q M).Dom q`. -/
def uncastBig {q : V} {M : ℕ} [NeZero M] (i : Fin M) : (oneBigDom q M).Dom q :=
  cast (by simp [oneBigDom]) i

/-- Cast `(oneBigDom q M).Dom w` (`w ≠ q`) to `Bool`. -/
def castBool {q w : V} {M : ℕ} [NeZero M] (hw : w ≠ q) (x : (oneBigDom q M).Dom w) : Bool :=
  cast (by simp [oneBigDom, hw]) x

/-- Cast `Bool` to `(oneBigDom q M).Dom w` (`w ≠ q`). -/
def uncastBool {q w : V} {M : ℕ} [NeZero M] (hw : w ≠ q) (b : Bool) : (oneBigDom q M).Dom w :=
  cast (by simp [oneBigDom, hw]) b

omit [Fintype V] in
lemma castBig_uncastBig {q : V} {M : ℕ} [NeZero M] (i : Fin M) :
    castBig (q := q) (M := M) (uncastBig (q := q) (M := M) i) = i := by
  unfold castBig uncastBig; simp

omit [Fintype V] in
lemma castBool_uncastBool {q w : V} {M : ℕ} [NeZero M] (hw : w ≠ q) (b : Bool) :
    castBool (q := q) (M := M) hw (uncastBool (q := q) (M := M) hw b) = b := by
  unfold castBool uncastBool; simp

/-- **Case 1 (Single-Input σ = 1 Rank-Counting, `v ∈ X_T`).**
If `q ∈ (P_E \ X_E) ∩ ({v} ∪ pa(v))` is fixed in `T` (`q ∈ X_T ∪ (V \ P_T)`) and `v ∈ X_T`,
then `T = (X_T, P_T)` is NOT p-g-identifiable from `{E} ∪ cptInputs {v}`. -/
theorem single_input_case1_v_open [IsEmpty U] {v q : V} {X_E P_E X_T P_T : Finset V}
    (hqP : q ∈ P_E) (hqX : q ∉ X_E) (hqv : q = v ∨ G.dir q v)
    (hqT : q ∈ X_T ∪ (Finset.univ \ P_T)) (hvXT : v ∈ X_T) (hvPT : v ∈ P_T) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) := by
  classical
  set N := 2 ^ Fintype.card V
  set M := N + 2
  have : NeZero M := ⟨Nat.succ_ne_zero (N + 1)⟩
  let D := oneBigDom q M
  let M0 := unifModel G D
  have hpos : M0.IsPositive := unifModel_isPositive G D
  have hcpt : ∀ w, w ≠ v →
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := ({w}, Finset.univ \ {w}))
      (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
    simpa [compl_compl''] using h0
  -- Base assignment (0 at q, false elsewhere)
  let o0 : ObsAssign D := fun w =>
    if hw : w = q then hw ▸ uncastBig (q := q) (0 : Fin M) else uncastBool hw false
  -- Index of rows of E: assignments on U_E := X_E ∪ (univ \ P_E)
  set U_E : Finset V := X_E ∪ (Finset.univ \ P_E)
  have hqUE : q ∉ U_E := by simp [U_E, hqX, hqP]
  let RowE := ∀ w : {w // w ∈ U_E}, Bool
  have hcardE : Fintype.card RowE < N + 1 := by
    have h1 : Fintype.card RowE = 2 ^ U_E.card := by
      simp [RowE]
    have h2 : U_E.card ≤ Fintype.card V := Finset.card_le_univ U_E
    have h3 : 2 ^ U_E.card ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by norm_num) h2
    omega
  -- Extend a row assignment `r : RowE` to an `ObsAssign D`
  let extRow : RowE → ObsAssign D := fun r w =>
    if hw : w ∈ U_E then
      have hwq : w ≠ q := fun h => hqUE (h ▸ hw)
      uncastBool hwq (r ⟨w, hw⟩)
    else o0 w
  -- Every `obs : ObsAssign D` agrees on `U_E` with `extRow (projRow obs)`
  let projRow : ObsAssign D → RowE := fun obs w =>
    have hwq : w.val ≠ q := fun h => hqUE (h ▸ w.2)
    castBool hwq (obs w.val)
  have hagree_proj : ∀ obs : ObsAssign D, AgreeOn U_E obs (extRow (projRow obs)) := by
    intro obs w hw
    have hwq : w ≠ q := fun h => hqUE (h ▸ hw)
    simp only [extRow, hw, ↓reduceDIte, projRow]
    unfold uncastBool castBool
    simp
  -- Build a linear family `δOf : (Fin (N + 1) → ℝ) → ObsAssign D → ℝ` with `TLoc G v`
  let pad : (Fin (N + 1) → ℝ) → Fin M → ℝ := fun g i =>
    if h : i.val < N + 1 then g ⟨i.val, h⟩ else - ∑ j : Fin (N + 1), g j
  have hpad_sum : ∀ g, ∑ i : Fin M, pad g i = 0 := by
    intro g
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin (N + 1), pad g i.castSucc = ∑ i : Fin (N + 1), g i := by
      apply Finset.sum_congr rfl; intro i _
      dsimp [pad]
      split_ifs with h
      · rfl
      · exfalso; exact h i.isLt
    have h2 : pad g (Fin.last (N + 1)) = - ∑ j : Fin (N + 1), g j := by
      dsimp [pad]
      split_ifs with h
      · exfalso; exact (lt_irrefl _) h
      · rfl
    rw [h1, h2]; ring
  let δOf : (Fin (N + 1) → ℝ) → ObsAssign D → ℝ := fun g o =>
    if h : q = v then
      pad g (castBig (q := q) (o q))
    else
      (if castBool (Ne.symm h) (o v) then (1 : ℝ) else -1) * pad g (castBig (q := q) (o q))
  have hδ_tloc : ∀ g, GenericID.Realisability.TLoc G v (δOf g) := by
    intro g
    refine ⟨fun o₁ o₂ hv hpa => ?_, fun o => ?_⟩
    · unfold δOf
      by_cases h : q = v
      · simp only [h, ↓reduceDIte]
        subst h
        rw [hv]
      · simp only [h, ↓reduceDIte]
        have hdir : G.dir q v := hqv.resolve_left h
        rw [hv, hpa q hdir]
    · unfold δOf
      by_cases h : q = v
      · simp only [h, ↓reduceDIte]
        subst h
        have e : (∑ x : D.Dom q, pad g (castBig (q := q) (Function.update o q x q))) =
            ∑ i : Fin M, pad g i := by
          simp only [Function.update_self]
          refine Fintype.sum_equiv
            { toFun := castBig (q := q), invFun := uncastBig (q := q),
              left_inv := fun x => by unfold castBig uncastBig; simp,
              right_inv := castBig_uncastBig } _ _ (fun _ => rfl)
        rw [e, hpad_sum]
      · simp only [h, ↓reduceDIte]
        have hvq : v ≠ q := Ne.symm h
        have e : (∑ x : D.Dom v,
            (if castBool hvq (Function.update o v x v) then (1 : ℝ) else -1) *
              pad g (castBig (q := q) (Function.update o v x q))) =
            (∑ b : Bool, if b then (1 : ℝ) else -1) * pad g (castBig (q := q) (o q)) := by
          simp only [Function.update_self, Function.update_of_ne (Ne.symm hvq)]
          rw [Finset.sum_mul]
          refine Fintype.sum_equiv
            { toFun := castBool hvq, invFun := uncastBool hvq,
              left_inv := fun x => by unfold castBool uncastBool; simp,
              right_inv := castBool_uncastBool (M := M) hvq } _ _ (fun _ => rfl)
        rw [e, Fintype.sum_bool]
        norm_num
  -- Linear map `L_E : (Fin (N + 1) → ℝ) →ₗ[ℝ] (RowE → ℝ)`
  let L_E : (Fin (N + 1) → ℝ) →ₗ[ℝ] (RowE → ℝ) :=
    { toFun := fun g r =>
        ∑ o'', GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_E)))
          {v} X_E (Finset.univ \ P_E) (extRow r) o'' * δOf g o''
      map_add' := fun g₁ g₂ => by
        funext r
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro o'' _
        have hadd : δOf (g₁ + g₂) o'' = δOf g₁ o'' + δOf g₂ o'' := by
          unfold δOf pad
          split_ifs <;> simp [Finset.sum_add_distrib] <;> ring
        rw [hadd]; ring
      map_smul' := fun c g => by
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o'' _
        have hsm : δOf (c • g) o'' = c * δOf g o'' := by
          unfold δOf pad
          split_ifs <;> simp [← Finset.mul_sum]
        rw [hsm]; ring }
  obtain ⟨g, hg0, hLg⟩ := exists_ker_ne_zero (by simpa using hcardE) L_E
  obtain ⟨k, hgk⟩ : ∃ k : Fin (N + 1), g k ≠ 0 := by
    by_contra h; push Not at h; exact hg0 (funext h)
  -- Show `δOf g` kills every input of `insert E (cptInputs {v})`
  intro hid
  have hker := (TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mp hid D M0 hpos (δOf g) (hδ_tloc g)
  have hin : ∀ p ∈ insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)), ∀ obs,
      ∑ o'', GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} p.2))
        {v} p.1 p.2 obs o'' * δOf g o'' = 0 := by
    intro p hp obs
    rcases Finset.mem_insert.mp hp with rfl | hp
    · -- `E` itself: `cfCoef` depends on `obs` only through `U_E`
      have heq_coef : ∀ o'',
          GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_E)))
            {v} X_E (Finset.univ \ P_E) obs o'' =
          GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_E)))
            {v} X_E (Finset.univ \ P_E) (extRow (projRow obs)) o'' := by
        intro o''
        unfold GenericID.Criterion.cfCoef
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext o'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h w hw => (h w hw).trans (hagree_proj obs w hw),
          fun h w hw => (h w hw).trans (hagree_proj obs w hw).symm⟩
      simp_rw [heq_coef]
      exact congrFun hLg (projRow obs)
    · -- `p ∈ cptInputs {v}`: `v ∈ p.2`, so `cfCoef = 0` or `∑ δ = 0`
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
      -- `v ∈ univ \ {w}`, so `visPart {v} (univ \ {w}) = ∅`, hence `cfCoef` ignores `v`!
      have hvY : v ∈ Finset.univ \ ({w} : Finset V) := by simp [hwv.symm]
      have hcf_indep : ∀ o'' (x : D.Dom v),
          GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ {w})))
            {v} {w} (Finset.univ \ {w}) obs (Function.update o'' v x) =
          GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ {w})))
            {v} {w} (Finset.univ \ {w}) obs o'' := by
        intro o'' x
        unfold GenericID.Criterion.cfCoef
        apply Finset.sum_congr rfl; intro o' _
        have hvnot : v ∉ Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ {w})) := by
          simp [GenericID.Criterion.visPart, hwv.symm]
        have hiff : AgreeOn (Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ {w})))
            (Function.update o'' v x) o' ↔
            AgreeOn (Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ {w}))) o'' o' := by
          constructor <;> intro h u hu
          · have huv : u ≠ v := fun e => hvnot (e ▸ hu)
            simpa [Function.update_of_ne huv] using h u hu
          · have huv : u ≠ v := fun e => hvnot (e ▸ hu)
            simpa [Function.update_of_ne huv] using h u hu
        simp [hiff]
      -- Sum over the `v`-fibre kills `δOf g` by `hδ_tloc`!
      have hfib := TCGauge.sum_filter_eq_fibre v (fun _ : ObsAssign D => True)
        (fun _ _ => Iff.rfl)
        (fun o'' => GenericID.Criterion.cfCoef
          (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ {w})))
          {v} {w} (Finset.univ \ {w}) obs o'' * δOf g o'')
      simp only [Finset.filter_true, ite_true] at hfib
      rw [hfib]
      apply Finset.sum_eq_zero; intro r _
      set o_r := (Equiv.piSplitAt v D.Dom).symm (Classical.arbitrary _, r)
      simp_rw [hcf_indep o_r, ← Finset.mul_sum, (hδ_tloc g).2 o_r, mul_zero]
  -- Evaluate target at `obs_k` where `obs_k q = k` and `obs_k v = true` (when `q ≠ v`)
  let kM : Fin M := ⟨k.val, by omega⟩
  let obs_k : ObsAssign D := fun w =>
    if hw : w = q then hw ▸ uncastBig (q := q) kM else uncastBool hw true
  have hT0 := hker hin obs_k
  -- Every nonzero `cfCoef` term of the target has `δOf g o'' = g k`!
  have hval : ∀ o'' : ObsAssign D,
      GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_T)))
        {v} X_T (Finset.univ \ P_T) obs_k o'' ≠ 0 →
      δOf g o'' = g k := by
    intro o'' hne
    unfold GenericID.Criterion.cfCoef at hne
    obtain ⟨o', ho', hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hA : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o' obs_k := (Finset.mem_filter.mp ho').2
    have hB : AgreeOn (Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ P_T)))
        o'' o' := by
      by_contra hB; exact hne' (by simp [hB])
    have hvvis : v ∈ GenericID.Criterion.visPart {v} (Finset.univ \ P_T) := by
      simp [GenericID.Criterion.visPart, hvPT]
    have hv_eq : o'' v = obs_k v := by
      rw [hB v (by simp [hvvis]), hA v (Finset.mem_union_left _ hvXT)]
    have hq_eq : o'' q = obs_k q := by
      have hqmem : q ∈ Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ P_T)) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton, not_and,
          not_not]
        rintro rfl; exact hvvis
      rw [hB q hqmem, hA q hqT]
    have hpad_k : pad g kM = g k := by
      dsimp [pad, kM]
      split_ifs with hk
      · rfl
      · exfalso; exact hk k.isLt
    unfold δOf
    by_cases h : q = v
    · simp only [h, ↓reduceDIte]
      subst h
      rw [hq_eq]
      simp [obs_k, castBig_uncastBig, hpad_k]
    · simp only [h, ↓reduceDIte]
      have hvq : v ≠ q := Ne.symm h
      rw [hv_eq, hq_eq]
      simp [obs_k, hvq, castBool_uncastBool, castBig_uncastBig, hpad_k]
  have hfac : (∑ o'', GenericID.Criterion.cfCoef
      (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_T)))
      {v} X_T (Finset.univ \ P_T) obs_k o'' * δOf g o'') =
      (∑ o'', GenericID.Criterion.cfCoef
        (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_T)))
        {v} X_T (Finset.univ \ P_T) obs_k o'') * g k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro o'' _
    by_cases h0 : GenericID.Criterion.cfCoef
        (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_T)))
        {v} X_T (Finset.univ \ P_T) obs_k o'' = 0
    · simp [h0]
    · rw [hval o'' h0]
  rw [hfac] at hT0
  have hsum_pos : 0 < ∑ o'', GenericID.Criterion.cfCoef
      (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_T)))
      {v} X_T (Finset.univ \ P_T) obs_k o'' := by
    refine Finset.sum_pos' (fun o'' _ => ?_) ⟨obs_k, Finset.mem_univ _, ?_⟩
    · unfold GenericID.Criterion.cfCoef
      apply Finset.sum_nonneg; intro o' _
      split_ifs
      · exact M0.Q_nonneg _ _
      · exact le_rfl
    · unfold GenericID.Criterion.cfCoef
      refine Finset.sum_pos' (fun o' _ => by split_ifs; exact M0.Q_nonneg _ _; exact le_rfl)
        ⟨obs_k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, ?_⟩
      simp only [show AgreeOn _ obs_k obs_k from fun _ _ => rfl, ite_true]
      rw [Q_eq_prod_pV M0 _ obs_k (fun u => isEmptyElim u)]
      exact Finset.prod_pos (fun w _ => pV_pos_of_isPositive hpos w obs_k (fun u => isEmptyElim u))
  rcases mul_eq_zero.mp hT0 with h | h
  · linarith
  · exact hgk h

/-! ### Part 5: Single-Input Lemma O Opening & Full Case 1 (`v ∈ G.ancIn P_T X_T`, any `v ∈ X_T` or `v ∉ X_T`) -/

/-- **Single-Input Lemma O (Opening a single parent of `v` fixed in `E`):**
If `p ∈ pa(v)` is fixed in the single input `E = (X_E, V \ P_E)` (i.e. `p ∉ P_E \ X_E`) and summed
in the target `T = (X_T, V \ P_T)` (`p ∈ P_T \ X_T`), then `PGIdentifiable` of `T` implies
`PGIdentifiable` of `(insert p X_T, V \ P_T)`. -/
theorem single_input_open_parent [IsEmpty U] {v p : V} {X_E P_E X_T P_T : Finset V}
    (hpv : G.dir p v) (hpE : p ∈ X_E ∪ (Finset.univ \ P_E))
    (hpPT : p ∈ P_T) (hpXT : p ∉ X_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T)) :
    PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (insert p X_T) (Finset.univ \ P_T) := by
  have hcpt : ∀ w, w ≠ v →
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
    intro w hw
    have h0 := TCDerivable.input (G := G)
      (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (p := ({w}, Finset.univ \ {w}))
      (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
    simpa [compl_compl''] using h0
  refine TCSigmaOneInduction.PGIdentifiable_insert_of_opening v p hpv hcpt ?_ hpXT (by simp [hpPT]) hid
  intro E hE hp1 hp2
  exfalso
  rcases Finset.mem_insert.mp hE with rfl | hE
  · rcases Finset.mem_union.mp hpE with h | h
    · exact hp1 h
    · exact hp2 h
  · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hE
    by_cases hpw : p = w
    · exact hp1 (by simp [hpw])
    · exact hp2 (by simp [hpw])

/-- **Iterated Single-Input Lemma O:** Opening ANY set `S ⊆ (P_T \ X_T) ∩ pa(v)` of parents of `v`
that are fixed in `E` preserves `PGIdentifiable` from `{E} ∪ cptInputs {v}`. -/
theorem single_input_open_parents [IsEmpty U] {v : V} {X_E P_E X_T P_T S : Finset V}
    (hS : ∀ p ∈ S, G.dir p v ∧ p ∈ X_E ∪ (Finset.univ \ P_E) ∧ p ∈ P_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T)) :
    PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      (S ∪ X_T) (Finset.univ \ P_T) := by
  induction S using Finset.induction_on with
  | empty => simpa using hid
  | @insert p S hpS ih =>
    rw [Finset.insert_union]
    have hid' := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    by_cases hp : p ∈ S ∪ X_T
    · rwa [Finset.insert_eq_of_mem hp]
    · obtain ⟨hpv, hpE, hpPT⟩ := hS p (Finset.mem_insert_self p S)
      exact single_input_open_parent hpv hpE hpPT hp hid'

/-- **Full Case 1 (Single-Input σ = 1 Rank-Counting, ANY `T` with `v ∈ G.ancIn P_T X_T`):**
If `q ∈ (P_E \ X_E) ∩ ({v} ∪ pa(v))` is fixed in `T` (`q ∈ X_T ∪ (V \ P_T)`) and
`v ∈ G.ancIn P_T X_T` (whether `v ∈ X_T` or `v ∉ X_T`!), then `T = (X_T, V \ P_T)` is NOT
p-g-identifiable from `{E} ∪ cptInputs {v}`. -/
theorem single_input_case1_all [IsEmpty U] {v q : V} {X_E P_E X_T P_T : Finset V}
    (hXPT : X_T ⊆ P_T) (hqP : q ∈ P_E) (hqX : q ∉ X_E) (hqv : q = v ∨ G.dir q v)
    (hqT : q ∈ X_T ∪ (Finset.univ \ P_T)) (hvA : v ∈ G.ancIn P_T X_T) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
      X_T (Finset.univ \ P_T) := by
  classical
  have hvPT : v ∈ P_T := G.ancIn_subset _ _ hvA
  by_cases hvXT : v ∈ X_T
  · exact single_input_case1_v_open hqP hqX hqv hqT hvXT hvPT
  · have hqv_ne : q ≠ v := by
      rintro rfl
      rcases Finset.mem_union.mp hqT with h | h
      · exact hvXT h
      · exact (Finset.mem_sdiff.mp h).2 hvPT
    have hdir_qv : G.dir q v := hqv.resolve_left hqv_ne
    set D_T := G.ancIn P_T X_T
    set R : Finset V := D_T.filter (fun w => Relation.ReflTransGen (G.dirIn D_T) v w)
    have hvR : v ∈ R := Finset.mem_filter.mpr ⟨hvA, Relation.ReflTransGen.refl⟩
    have hR_sub_D : R ⊆ D_T := Finset.filter_subset _ _
    have hD_sub_P : D_T ⊆ P_T := G.ancIn_subset _ _
    have hlift_dir : ∀ a b, Relation.ReflTransGen (G.dirIn D_T) a b →
        Relation.ReflTransGen G.dir a b := by
      intro a b hp; induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih => exact Relation.ReflTransGen.tail ih hcd.2.2
    have hqNotR : q ∉ R := by
      intro hqR
      have hp := hlift_dir v q (Finset.mem_filter.mp hqR).2
      exact G.acyclic v (Relation.TransGen.tail' hp hdir_qv)
    have hne_q : ∀ w, w ∈ R → w ≠ q := fun w hw e => hqNotR (e ▸ hw)
    let nxt : V → V := fun z => if h : ∃ w ∈ R, G.dir z w then h.choose else z
    have hnxt_spec : ∀ z ∈ R \ X_T, nxt z ∈ R ∧ G.dir z (nxt z) := by
      intro z hz
      obtain ⟨hzR, hzX⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzD, hvz⟩ := Finset.mem_filter.mp hzR
      have hex : ∃ w ∈ R, G.dir z w := by
        rcases G.mem_ancIn_iff.mp hzD with ⟨x, hx, _, hpath⟩
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨w, hzw, hwx⟩
        · exact absurd (Finset.mem_inter.mp hx).1 hzX
        · have hwD : w ∈ D_T := G.mem_ancIn_iff.mpr ⟨x, hx, hzw.2.1, hwx⟩
          have hvw : Relation.ReflTransGen (G.dirIn D_T) v w :=
            Relation.ReflTransGen.tail hvz ⟨hzD, hwD, hzw.2.2⟩
          exact ⟨w, Finset.mem_filter.mpr ⟨hwD, hvw⟩, hzw.2.2⟩
      simp only [nxt, hex, ↓reduceDIte]; exact hex.choose_spec
    let inR : V → Finset V := fun w => (R \ X_T).filter (fun u => nxt u = w)
    have hinR_sub_R : ∀ w u, u ∈ inR w → u ∈ R := fun w u hu =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
    have hinR_dir : ∀ w u, u ∈ inR w → G.dir u w := by
      intro w u hu
      obtain ⟨huRX, hnu⟩ := Finset.mem_filter.mp hu
      exact hnu ▸ (hnxt_spec u huRX).2
    have hinR_not_self : ∀ w, w ∉ inR w := fun w hw =>
      G.acyclic w (Relation.TransGen.single (hinR_dir w w hw))
    have hinR_v_empty : inR v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have huv : G.dir u v := hinR_dir v u hu
      have huR : u ∈ R := hinR_sub_R v u hu
      have hvu := hlift_dir v u (Finset.mem_filter.mp huR).2
      exact G.acyclic v (Relation.TransGen.tail' hvu huv)
    set N := 2 ^ Fintype.card V
    set M := N + 2
    have : NeZero M := ⟨Nat.succ_ne_zero (N + 1)⟩
    let D := oneBigDom q M
    let chiB : Bool → ℝ := fun b => if b then -1 else 1
    let fChi : ObsAssign D → V → ℝ := fun o z =>
      if hz : z = q then 1 else chiB (castBool hz (o z))
    have hfChi_abs : ∀ o z, |fChi o z| = 1 := by
      intro o z; dsimp only [fChi]; split_ifs with hz
      · norm_num
      · cases castBool hz (o z) <;> simp [chiB]
    have hfChi_sq : ∀ o z, fChi o z * fChi o z = 1 := by
      intro o z; dsimp only [fChi]; split_ifs with hz
      · norm_num
      · cases castBool hz (o z) <;> simp [chiB]
    let pV0 : V → ObsAssign D → ℝ := fun w o =>
      if w ∈ R \ {v} then
        1 / 2 + (1 / 4 : ℝ) * fChi o w * ∏ u ∈ inR w, fChi o u
      else 1 / (Fintype.card (D.Dom w) : ℝ)
    have hpV0_pos : ∀ w o, 0 < pV0 w o := by
      intro w o; dsimp only [pV0]; split_ifs with hw
      · have habs : |∏ u ∈ inR w, fChi o u| = 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => hfChi_abs o u)
        have h1 : |(1 / 4 : ℝ) * fChi o w * ∏ u ∈ inR w, fChi o u| = 1 / 4 := by
          rw [abs_mul, abs_mul, habs, hfChi_abs o w, mul_one, mul_one,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        linarith [(abs_le.mp (le_of_eq h1)).1]
      · have : (0 : ℝ) < (Fintype.card (D.Dom w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        positivity
    let M0 : CausalModel G D :=
      { DomU := fun u => isEmptyElim u
        finU := fun u => isEmptyElim u
        decU := fun u => isEmptyElim u
        nonemptyU := fun u => isEmptyElim u
        pU := fun u => isEmptyElim u
        pU_nonneg := fun u => isEmptyElim u
        pU_sum_one := fun u => isEmptyElim u
        pV := fun w o _ => pV0 w o
        pV_nonneg := fun w o _ => le_of_lt (hpV0_pos w o)
        pV_local := fun w o₁ o₂ _ _ hw hpa _ => by
          dsimp only [pV0]; split_ifs with hwR
          · have hf1 : fChi o₁ w = fChi o₂ w := by dsimp only [fChi]; rw [hw]
            have hf2 : ∏ u ∈ inR w, fChi o₁ u = ∏ u ∈ inR w, fChi o₂ u := by
              apply Finset.prod_congr rfl; intro u hu
              dsimp only [fChi]; rw [hpa u (hinR_dir w u hu)]
            rw [hf1, hf2]
          · rfl
        pV_sum_one := fun w o _ => by
          dsimp only [pV0]; split_ifs with hwR
          · have hwq : w ≠ q := hne_q w (Finset.mem_sdiff.mp hwR).1
            have hrest : ∀ x : D.Dom w,
                ∏ u ∈ inR w, fChi (Function.update o w x) u = ∏ u ∈ inR w, fChi o u := by
              intro x; apply Finset.prod_congr rfl; intro u hu
              have huw : u ≠ w := fun e => hinR_not_self w (e ▸ hu)
              dsimp only [fChi]; rw [Function.update_of_ne huw]
            have hself : ∀ x : D.Dom w, fChi (Function.update o w x) w = chiB (castBool hwq x) := by
              intro x; simp [fChi, hwq]
            simp_rw [hself, hrest]
            refine (Fintype.sum_equiv
              { toFun := castBool hwq, invFun := uncastBool hwq
                left_inv := fun x => by unfold castBool uncastBool; simp
                right_inv := castBool_uncastBool (M := M) hwq }
              _ (fun b => 1 / 2 + (1 / 4 : ℝ) * chiB b * ∏ u ∈ inR w, fChi o u) (fun _ => rfl)).trans ?_
            rw [Fintype.sum_bool]; simp [chiB]; ring
          · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hpos : (0 : ℝ) < (Fintype.card (D.Dom w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            field_simp [ne_of_gt hpos] }
    have hpos : M0.IsPositive := fun o => by
      rw [CausalModel.Pobs, Q_eq_prod_pV M0 _ o (fun u => isEmptyElim u)]
      exact Finset.prod_pos (fun w _ => hpV0_pos w o)
    have hcpt : ∀ w, w ≠ v →
        TCDerivable G (insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V))) {w} {w} := by
      intro w hw
      have h0 := TCDerivable.input (G := G)
        (𝒟 := insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)))
        (p := ({w}, Finset.univ \ {w}))
        (Finset.mem_insert_of_mem (mem_cptInputs (by simp [hw]))) (by simp)
      simpa [compl_compl''] using h0
    let o0 : ObsAssign D := fun w =>
      if hw : w = q then hw ▸ uncastBig (q := q) (0 : Fin M) else uncastBool hw false
    set U_E : Finset V := X_E ∪ (Finset.univ \ P_E)
    have hqUE : q ∉ U_E := by simp [U_E, hqX, hqP]
    let RowE := ∀ w : {w // w ∈ U_E}, Bool
    have hcardE : Fintype.card RowE < N + 1 := by
      have h1 : Fintype.card RowE = 2 ^ U_E.card := by simp [RowE]
      have h2 : U_E.card ≤ Fintype.card V := Finset.card_le_univ U_E
      have h3 : 2 ^ U_E.card ≤ 2 ^ Fintype.card V := Nat.pow_le_pow_right (by norm_num) h2
      omega
    let extRow : RowE → ObsAssign D := fun r w =>
      if hw : w ∈ U_E then
        have hwq : w ≠ q := fun h => hqUE (h ▸ hw)
        uncastBool hwq (r ⟨w, hw⟩)
      else o0 w
    let projRow : ObsAssign D → RowE := fun obs w =>
      have hwq : w.val ≠ q := fun h => hqUE (h ▸ w.2)
      castBool hwq (obs w.val)
    have hagree_proj : ∀ obs : ObsAssign D, AgreeOn U_E obs (extRow (projRow obs)) := by
      intro obs w hw
      have hwq : w ≠ q := fun h => hqUE (h ▸ hw)
      simp only [extRow, hw, ↓reduceDIte, projRow]
      unfold uncastBool castBool; simp
    let pad : (Fin (N + 1) → ℝ) → Fin M → ℝ := fun g i =>
      if h : i.val < N + 1 then g ⟨i.val, h⟩ else - ∑ j : Fin (N + 1), g j
    let δOf : (Fin (N + 1) → ℝ) → ObsAssign D → ℝ := fun g o =>
      fChi o v * pad g (castBig (q := q) (o q))
    have hδ_tloc : ∀ g, GenericID.Realisability.TLoc G v (δOf g) := by
      intro g
      refine ⟨fun o₁ o₂ hv hpa => by dsimp only [δOf, fChi]; rw [hv, hpa q hdir_qv], fun o => ?_⟩
      dsimp only [δOf]
      have hvq : v ≠ q := Ne.symm hqv_ne
      simp only [Function.update_of_ne (Ne.symm hvq)]
      rw [← Finset.sum_mul]
      have hsum : ∑ x : D.Dom v, fChi (Function.update o v x) v = 0 := by
        simp only [fChi, hvq, ↓reduceDIte, Function.update_self]
        refine (Fintype.sum_equiv
          { toFun := castBool hvq, invFun := uncastBool hvq
            left_inv := fun x => by unfold castBool uncastBool; simp
            right_inv := castBool_uncastBool (M := M) hvq } _ _ (fun _ => rfl)).trans ?_
        rw [Fintype.sum_bool]; simp [chiB]
      rw [hsum, zero_mul]
    let L_E : (Fin (N + 1) → ℝ) →ₗ[ℝ] (RowE → ℝ) :=
      { toFun := fun g r =>
          ∑ o'', GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_E)))
            {v} X_E (Finset.univ \ P_E) (extRow r) o'' * δOf g o''
        map_add' := fun g₁ g₂ => by
          funext r; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro o'' _
          have hadd : δOf (g₁ + g₂) o'' = δOf g₁ o'' + δOf g₂ o'' := by
            unfold δOf pad; split_ifs <;> simp [Finset.sum_add_distrib] <;> ring
          rw [hadd]; ring
        map_smul' := fun c g => by
          funext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro o'' _
          have hsm : δOf (c • g) o'' = c * δOf g o'' := by
            unfold δOf pad; split_ifs <;> simp [← Finset.mul_sum]
            · ring
            · ring
          rw [hsm]; ring }
    obtain ⟨g, hg0, hLg⟩ := exists_ker_ne_zero (by simpa using hcardE) L_E
    obtain ⟨k, hgk⟩ : ∃ k : Fin (N + 1), g k ≠ 0 := by
      by_contra h; push Not at h; exact hg0 (funext h)
    intro hid
    have hker := (TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mp hid D M0 hpos (δOf g) (hδ_tloc g)
    have hin : ∀ p ∈ insert (X_E, Finset.univ \ P_E) (cptInputs ({v} : Finset V)), ∀ obs,
        ∑ o'', GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} p.2))
          {v} p.1 p.2 obs o'' * δOf g o'' = 0 := by
      intro p hp obs
      rcases Finset.mem_insert.mp hp with rfl | hp
      · have heq_coef : ∀ o'',
            GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_E)))
              {v} X_E (Finset.univ \ P_E) obs o'' =
            GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_E)))
              {v} X_E (Finset.univ \ P_E) (extRow (projRow obs)) o'' := by
          intro o''; unfold GenericID.Criterion.cfCoef
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h w hw => (h w hw).trans (hagree_proj obs w hw),
            fun h w hw => (h w hw).trans (hagree_proj obs w hw).symm⟩
        simp_rw [heq_coef]; exact congrFun hLg (projRow obs)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
        have hwv : w ≠ v := by simpa using (Finset.mem_sdiff.mp hw).2
        have hcf_indep : ∀ o'' (x : D.Dom v),
            GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ {w})))
              {v} {w} (Finset.univ \ {w}) obs (Function.update o'' v x) =
            GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ {w})))
              {v} {w} (Finset.univ \ {w}) obs o'' := by
          intro o'' x; unfold GenericID.Criterion.cfCoef
          apply Finset.sum_congr rfl; intro o' _
          have hvnot : v ∉ Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ {w})) := by
            simp [GenericID.Criterion.visPart, hwv.symm]
          have hiff : AgreeOn (Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ {w})))
              (Function.update o'' v x) o' ↔
              AgreeOn (Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ {w}))) o'' o' := by
            constructor <;> intro h u hu
            · have huv : u ≠ v := fun e => hvnot (e ▸ hu)
              simpa [Function.update_of_ne huv] using h u hu
            · have huv : u ≠ v := fun e => hvnot (e ▸ hu)
              simpa [Function.update_of_ne huv] using h u hu
          simp [hiff]
        have hfib := TCGauge.sum_filter_eq_fibre v (fun _ : ObsAssign D => True)
          (fun _ _ => Iff.rfl)
          (fun o'' => GenericID.Criterion.cfCoef
            (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ {w})))
            {v} {w} (Finset.univ \ {w}) obs o'' * δOf g o'')
        simp only [Finset.filter_true, ite_true] at hfib
        rw [hfib]
        apply Finset.sum_eq_zero; intro r _
        set o_r := (Equiv.piSplitAt v D.Dom).symm (Classical.arbitrary _, r)
        simp_rw [hcf_indep o_r, ← Finset.mul_sum, (hδ_tloc g).2 o_r, mul_zero]
    let kM : Fin M := ⟨k.val, by omega⟩
    let obs_k : ObsAssign D := fun w =>
      if hw : w = q then hw ▸ uncastBig (q := q) kM else uncastBool hw false
    have hT0 := hker hin obs_k
    have hvis_eq : Finset.univ \ ({v} \ GenericID.Criterion.visPart {v} (Finset.univ \ P_T)) = Finset.univ := by
      ext w; simp [GenericID.Criterion.visPart, hvPT]
    have hcf_simp : ∀ o'' : ObsAssign D,
        GenericID.Criterion.cfCoef (M0.Q (GenericID.Criterion.cofSet {v} (Finset.univ \ P_T)))
          {v} X_T (Finset.univ \ P_T) obs_k o'' =
        if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then
          M0.Q (P_T \ {v}) o''
        else 0 := by
      intro o''
      unfold GenericID.Criterion.cfCoef
      rw [hvis_eq, Finset.sum_filter]
      have hagree_eq : ∀ o' : ObsAssign D, AgreeOn Finset.univ o'' o' ↔ o' = o'' := by
        intro o'; exact ⟨fun h => funext (fun w => (h w (Finset.mem_univ w)).symm),
          fun h w _ => h ▸ rfl⟩
      have hcof : GenericID.Criterion.cofSet {v} (Finset.univ \ P_T) = P_T \ {v} := by
        ext w; simp [GenericID.Criterion.cofSet, GenericID.Criterion.visPart, hvPT]
      rw [hcof]
      rw [Finset.sum_eq_single o'']
      · simp only [hagree_eq, ↓reduceIte]
      · intro o' _ hne
        simp [hagree_eq, hne]
      · intro h; exact absurd (Finset.mem_univ o'') h
    simp_rw [hcf_simp] at hT0
    have hpad_k : pad g kM = g k := by
      dsimp [pad, kM]; split_ifs with hk; rfl; exfalso; exact hk k.isLt
    let cUnif : ℝ := ∏ w ∈ P_T \ R, (1 / (Fintype.card (D.Dom w) : ℝ))
    have hcUnif_pos : 0 < cUnif := Finset.prod_pos (fun w _ => by
      have : (0 : ℝ) < (Fintype.card (D.Dom w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      positivity)
    let term : ObsAssign D → V → ℝ := fun o w => fChi o w * ∏ u ∈ inR w, fChi o u
    have hterm_v : ∀ o, term o v = fChi o v := by
      intro o; dsimp only [term]; rw [hinR_v_empty, Finset.prod_empty, mul_one]
    have hrew_sum : (∑ o'' : ObsAssign D,
        (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then M0.Q (P_T \ {v}) o'' else 0) * δOf g o'') =
        cUnif * g k *
        ∑ B ∈ (R \ {v}).powerset,
          ((1 / 4 : ℝ) ^ B.card * (1 / 2 : ℝ) ^ ((R \ {v}) \ B).card) *
          ∑ o'' : ObsAssign D,
            (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then (1 : ℝ) else 0) *
              ∏ w ∈ insert v B, term o'' w := by
      have hterm_o : ∀ o'' : ObsAssign D,
          (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then M0.Q (P_T \ {v}) o'' else 0) * δOf g o'' =
          cUnif * g k *
          ∑ B ∈ (R \ {v}).powerset,
            ((1 / 4 : ℝ) ^ B.card * (1 / 2 : ℝ) ^ ((R \ {v}) \ B).card) *
            ((if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then (1 : ℝ) else 0) *
              ∏ w ∈ insert v B, term o'' w) := by
        intro o''
        by_cases hag : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k
        · simp only [hag, ↓reduceIte, one_mul]
          have hq_eq : o'' q = obs_k q := hag q hqT
          have hδ_val : δOf g o'' = term o'' v * g k := by
            rw [hterm_v]; dsimp only [δOf]; rw [hq_eq]
            simp [obs_k, castBig_uncastBig, hpad_k]
          rw [hδ_val, Q_eq_prod_pV M0 (P_T \ {v}) o'' (fun u => isEmptyElim u)]
          have hsplit : P_T \ {v} = (P_T \ R) ∪ (R \ {v}) := by
            ext w; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
            constructor
            · rintro ⟨hwP, hwv⟩
              by_cases hwR : w ∈ R
              · exact Or.inr ⟨hwR, hwv⟩
              · exact Or.inl ⟨hwP, hwR⟩
            · rintro (⟨hwP, hwR⟩ | ⟨hwR, hwv⟩)
              · exact ⟨hwP, fun e => hwR (e ▸ hvR)⟩
              · exact ⟨hD_sub_P (hR_sub_D hwR), hwv⟩
          have hdisj : Disjoint (P_T \ R) (R \ {v}) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
          rw [hsplit, Finset.prod_union hdisj]
          have h1 : ∏ w ∈ P_T \ R, M0.pV w o'' (fun u => isEmptyElim u) = cUnif := by
            dsimp only [cUnif]
            apply Finset.prod_congr rfl; intro w hw
            have hwNot : w ∉ R \ {v} := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp h).1
            show pV0 w o'' = _
            simp only [pV0, hwNot, ↓reduceIte]
          have h2 : ∏ w ∈ R \ {v}, M0.pV w o'' (fun u => isEmptyElim u) =
              ∑ B ∈ (R \ {v}).powerset,
                ((1 / 4 : ℝ) ^ B.card * (1 / 2 : ℝ) ^ ((R \ {v}) \ B).card) * ∏ w ∈ B, term o'' w := by
            have h2' : ∀ w ∈ R \ {v}, M0.pV w o'' (fun u => isEmptyElim u) =
                (1 / 4 : ℝ) * term o'' w + 1 / 2 := by
              intro w hw
              show pV0 w o'' = _
              simp only [pV0, term, hw, ↓reduceIte]; ring
            rw [Finset.prod_congr rfl h2', Finset.prod_add]
            apply Finset.sum_congr rfl; intro B _
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]; ring
          rw [h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro B hB
          have hvNotB : v ∉ B := fun hvB =>
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hB hvB)).2 (Finset.mem_singleton_self v)
          rw [Finset.prod_insert hvNotB]; ring
        · simp [hag]
      simp_rw [hterm_o, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro B _
      rw [← Finset.mul_sum]
    rw [hrew_sum] at hT0
    have hB_nonneg : ∀ B ∈ (R \ {v}).powerset,
        0 ≤ ∑ o'' : ObsAssign D,
          (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then (1 : ℝ) else 0) *
            ∏ w ∈ insert v B, term o'' w := by
      intro B hB
      set A := insert v B
      have hA_sub : A ⊆ R := Finset.insert_subset hvR ((Finset.mem_powerset.mp hB).trans Finset.sdiff_subset)
      by_cases hodd : ∃ z ∈ R \ X_T, (z ∈ A) ≠ (nxt z ∈ A)
      · obtain ⟨z, hzRX, hne⟩ := hodd
        have hzR : z ∈ R := (Finset.mem_sdiff.mp hzRX).1
        have hzX : z ∉ X_T := (Finset.mem_sdiff.mp hzRX).2
        have hzq : z ≠ q := hne_q z hzR
        have hzNotFix : z ∉ X_T ∪ (Finset.univ \ P_T) := by
          simp [hzX, hD_sub_P (hR_sub_D hzR)]
        let flipZ : ObsAssign D ≃ ObsAssign D :=
          { toFun := fun o => Function.update o z (uncastBool hzq (!castBool hzq (o z)))
            invFun := fun o => Function.update o z (uncastBool hzq (!castBool hzq (o z)))
            left_inv := fun o => by
              funext w; by_cases hw : w = z
              · subst hw; simp [castBool_uncastBool]; unfold uncastBool castBool; simp
              · simp [Function.update_of_ne hw]
            right_inv := fun o => by
              funext w; by_cases hw : w = z
              · subst hw; simp [castBool_uncastBool]; unfold uncastBool castBool; simp
              · simp [Function.update_of_ne hw] }
        have hzero : ∑ o'' : ObsAssign D,
            (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then (1 : ℝ) else 0) *
              ∏ w ∈ A, term o'' w = 0 := by
          apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flipZ
          intro o''
          have hind : AgreeOn (X_T ∪ (Finset.univ \ P_T)) (flipZ o'') obs_k ↔
              AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k := by
            constructor <;> intro h w hw
            · have hwz : w ≠ z := fun e => hzNotFix (e ▸ hw)
              simpa [flipZ, Function.update_of_ne hwz] using h w hw
            · have hwz : w ≠ z := fun e => hzNotFix (e ▸ hw)
              simpa [flipZ, Function.update_of_ne hwz] using h w hw
          have hf_flip : ∀ w, fChi (flipZ o'') w = (if w = z then (-1 : ℝ) else 1) * fChi o'' w := by
            intro w; by_cases hwz : w = z
            · subst hwz
              have hf1 : fChi (flipZ o'') w = chiB (!castBool hzq (o'' w)) := by
                simp only [fChi, hzq, ↓reduceDIte]
                change chiB (castBool hzq (Function.update o'' w (uncastBool hzq (!castBool hzq (o'' w))) w)) = _
                rw [Function.update_self, castBool_uncastBool]
              have hf2 : fChi o'' w = chiB (castBool hzq (o'' w)) := by simp only [fChi, hzq, ↓reduceDIte]
              rw [hf1, hf2, if_pos rfl]
              cases castBool hzq (o'' w) <;> simp [chiB]
            · simp [fChi, flipZ, hwz]
          have ht_flip : ∀ w ∈ A, term (flipZ o'') w =
              (if w = z then (-1 : ℝ) else 1) * (if z ∈ inR w then (-1 : ℝ) else 1) * term o'' w := by
            intro w _
            dsimp only [term]
            rw [hf_flip w]
            have hin : ∏ u ∈ inR w, fChi (flipZ o'') u =
                (if z ∈ inR w then (-1 : ℝ) else 1) * ∏ u ∈ inR w, fChi o'' u := by
              simp_rw [hf_flip, Finset.prod_mul_distrib]
              congr 1
              by_cases hzin : z ∈ inR w
              · rw [if_pos hzin, ← Finset.mul_prod_erase _ _ hzin, if_pos rfl,
                  Finset.prod_eq_one (fun u hu => if_neg (Finset.ne_of_mem_erase hu)), mul_one]
              · rw [if_neg hzin, Finset.prod_eq_one (fun u hu => if_neg (fun (e : u = z) => hzin (e ▸ hu)))]
            rw [hin]; ring
          rw [Finset.prod_congr rfl ht_flip, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          have h1 : ∏ w ∈ A, (if w = z then (-1 : ℝ) else 1) = if z ∈ A then -1 else 1 := by
            by_cases hzA : z ∈ A
            · rw [if_pos hzA, ← Finset.mul_prod_erase A _ hzA, if_pos rfl,
                Finset.prod_eq_one (fun w hw => if_neg (Finset.ne_of_mem_erase hw)), mul_one]
            · rw [if_neg hzA, Finset.prod_eq_one (fun w hw => if_neg (fun (e : w = z) => hzA (e ▸ hw)))]
          have h2 : ∏ w ∈ A, (if z ∈ inR w then (-1 : ℝ) else 1) = if nxt z ∈ A then -1 else 1 := by
            by_cases hnA : nxt z ∈ A
            · have hmem : z ∈ inR (nxt z) := Finset.mem_filter.mpr ⟨hzRX, rfl⟩
              rw [if_pos hnA, ← Finset.mul_prod_erase A _ hnA, if_pos hmem]
              have hrest : ∏ w ∈ A.erase (nxt z), (if z ∈ inR w then (-1 : ℝ) else 1) = 1 :=
                Finset.prod_eq_one (fun w hw => if_neg (fun h =>
                  Finset.ne_of_mem_erase hw (Finset.mem_filter.mp h).2.symm))
              rw [hrest, mul_one]
            · rw [if_neg hnA]
              apply Finset.prod_eq_one; intro w hw
              rw [if_neg]; intro h
              have he : nxt z = w := (Finset.mem_filter.mp h).2
              exact hnA (he ▸ hw)
          rw [h1, h2]
          have hneg : (if z ∈ A then (-1 : ℝ) else 1) * (if nxt z ∈ A then (-1 : ℝ) else 1) = -1 := by
            by_cases h1' : z ∈ A <;> by_cases h2' : nxt z ∈ A
            · exact absurd (eq_iff_iff.mpr ⟨fun _ => h2', fun _ => h1'⟩) hne
            · simp [h1', h2']
            · simp [h1', h2']
            · exact absurd (eq_iff_iff.mpr ⟨fun h => absurd h h1', fun h => absurd h h2'⟩) hne
          rw [hneg]
          by_cases hc : AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k
          · rw [if_pos (hind.mpr hc), if_pos hc]; ring
          · rw [if_neg (fun h => hc (hind.mp h)), if_neg hc]; simp
        rw [hzero]
      · push Not at hodd
        apply Finset.sum_nonneg; intro o'' _
        split_ifs with hc
        · rw [one_mul]
          have h1 : ∏ w ∈ A, term o'' w = 1 := by
            dsimp only [term]
            rw [Finset.prod_mul_distrib]
            have hbi : A.biUnion inR = (R \ X_T).filter (fun u => nxt u ∈ A) := by
              ext u; simp only [Finset.mem_biUnion, inR, Finset.mem_filter]
              exact ⟨fun ⟨w, hwA, huRX, hnu⟩ => ⟨huRX, hnu ▸ hwA⟩,
                fun ⟨huRX, hnuA⟩ => ⟨nxt u, hnuA, huRX, rfl⟩⟩
            have hdisj_in : Set.PairwiseDisjoint (A : Set V) inR := by
              intro w₁ _ w₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hpart : ∏ w ∈ A, ∏ u ∈ inR w, fChi o'' u =
                ∏ u ∈ (R \ X_T).filter (fun u => nxt u ∈ A), fChi o'' u := by
              rw [← hbi, Finset.prod_biUnion hdisj_in]
            rw [hpart]
            have hAsplit : ∏ w ∈ A, fChi o'' w = ∏ w ∈ A \ X_T, fChi o'' w := by
              rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := X_T))]
              have hX : ∏ w ∈ A ∩ X_T, fChi o'' w = 1 :=
                Finset.prod_eq_one (fun w hw => by
                  have hwq : w ≠ q := hne_q w (hA_sub (Finset.mem_inter.mp hw).1)
                  have hw_eq : o'' w = obs_k w := hc w (Finset.mem_union_left _ (Finset.mem_inter.mp hw).2)
                  simp [fChi, hwq, hw_eq, obs_k, castBool_uncastBool, chiB])
              have hsd : A \ (A ∩ X_T) = A \ X_T := by ext w; simp
              rw [hX, mul_one, hsd]
            rw [hAsplit]
            have hset : A \ X_T = (R \ X_T).filter (fun u => nxt u ∈ A) := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_filter]
              constructor
              · rintro ⟨hzA, hzX⟩
                have hzRX : z ∈ R \ X_T := Finset.mem_sdiff.mpr ⟨hA_sub hzA, hzX⟩
                exact ⟨Finset.mem_sdiff.mp hzRX, (hodd z hzRX).mp hzA⟩
              · rintro ⟨⟨hzR, hzX⟩, hnz⟩
                have hzRX : z ∈ R \ X_T := Finset.mem_sdiff.mpr ⟨hzR, hzX⟩
                exact ⟨(hodd z hzRX).mpr hnz, hzX⟩
            rw [hset, ← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one (fun u _ => hfChi_sq o'' u)
          rw [h1]; norm_num
        · simp
    have hsum_pos : 0 < ∑ B ∈ (R \ {v}).powerset,
        ((1 / 4 : ℝ) ^ B.card * (1 / 2 : ℝ) ^ ((R \ {v}) \ B).card) *
        ∑ o'' : ObsAssign D,
          (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then (1 : ℝ) else 0) *
            ∏ w ∈ insert v B, term o'' w := by
      refine Finset.sum_pos' (fun B hB => mul_nonneg (by positivity) (hB_nonneg B hB))
        ⟨R \ {v}, Finset.mem_powerset_self _, mul_pos (by positivity) ?_⟩
      have hRv : insert v (R \ {v}) = R := by
        ext w; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        by_cases h : w = v
        · subst h; simp [hvR]
        · simp [h]
      rw [hRv]
      have hobs_one : ∏ w ∈ R, term obs_k w = 1 := by
        apply Finset.prod_eq_one; intro w hw
        have hwq : w ≠ q := hne_q w hw
        dsimp only [term]
        have h1 : fChi obs_k w = 1 := by simp [fChi, obs_k, hwq, castBool_uncastBool, chiB]
        have h2 : ∏ u ∈ inR w, fChi obs_k u = 1 :=
          Finset.prod_eq_one (fun u hu => by
            have huq : u ≠ q := hne_q u (hinR_sub_R w u hu)
            simp [fChi, obs_k, huq, castBool_uncastBool, chiB])
        rw [h1, h2, mul_one]
      have hterm_ge : ∀ o'' : ObsAssign D,
          0 ≤ (if AgreeOn (X_T ∪ (Finset.univ \ P_T)) o'' obs_k then (1 : ℝ) else 0) *
            ∏ w ∈ R, term o'' w := by
        intro o''
        split_ifs with hc
        · rw [one_mul]
          dsimp only [term]
          rw [Finset.prod_mul_distrib]
          have hbi : R.biUnion inR = R \ X_T := by
            ext u; simp only [Finset.mem_biUnion, inR, Finset.mem_filter]
            exact ⟨fun ⟨_, _, huRX, _⟩ => huRX,
              fun huRX => ⟨nxt u, (hnxt_spec u huRX).1, huRX, rfl⟩⟩
          have hdisj_in : Set.PairwiseDisjoint (R : Set V) inR := by
            intro w₁ _ w₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          have hpart : ∏ w ∈ R, ∏ u ∈ inR w, fChi o'' u = ∏ u ∈ R \ X_T, fChi o'' u := by
            rw [← hbi, Finset.prod_biUnion hdisj_in]
          rw [hpart]
          have hRsplit : ∏ w ∈ R, fChi o'' w = ∏ w ∈ R \ X_T, fChi o'' w := by
            rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := R) (s₂ := X_T))]
            have hX : ∏ w ∈ R ∩ X_T, fChi o'' w = 1 :=
              Finset.prod_eq_one (fun w hw => by
                have hwq : w ≠ q := hne_q w (Finset.mem_inter.mp hw).1
                have hw_eq : o'' w = obs_k w := hc w (Finset.mem_union_left _ (Finset.mem_inter.mp hw).2)
                simp [fChi, hwq, hw_eq, obs_k, castBool_uncastBool, chiB])
            have hsd : R \ (R ∩ X_T) = R \ X_T := by ext w; simp
            rw [hX, mul_one, hsd]
          rw [hRsplit, ← Finset.prod_mul_distrib]
          have h1 : ∏ u ∈ R \ X_T, fChi o'' u * fChi o'' u = 1 :=
            Finset.prod_eq_one (fun u _ => hfChi_sq o'' u)
          rw [h1]; norm_num
        · simp
      refine Finset.sum_pos' (fun o'' _ => hterm_ge o'') ⟨obs_k, Finset.mem_univ _, ?_⟩
      simp only [show AgreeOn (X_T ∪ (Finset.univ \ P_T)) obs_k obs_k from fun _ _ => rfl,
        ↓reduceIte, one_mul, hobs_one]
      norm_num
    rcases mul_eq_zero.mp hT0 with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · linarith
      · exact hgk h2
    · linarith

end Case1RankCount

end TCSingleInputSigmaOne
end Causality
