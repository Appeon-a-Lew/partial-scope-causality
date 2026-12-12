import Causality.TCWalshMultiChar
import Causality.TCPolyEvalSpan
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# General DAG Universal Edge-Bit Walsh Carrier Lift (`TCUniversalWalshLift`)

Generalizes the `diamondGraph k` signed-to-positive equivalence (`TCGroupGaugeObstruction`) to
**ARBITRARY finite Markovian DAGs `G : SemiMarkovianGraph V Empty`**, isolating the exact algebraic
boundary between unconstrained signed real-tensor contractions and strictly positive stochastic
causal models (`𝕄⁺(G)`).

## Core Construction: Universal Edge-Bit Walsh Carrier
For ANY finite Markovian DAG `G : SemiMarkovianGraph V Empty` and ANY payload domain
`I : ObsDomain V`:
- Each vertex `v : V` carries:
  1. its payload `x_v : I.Dom v`,
  2. one binary edge-bit `τ_{v → c} : Bool` for every outgoing edge `c` (`G.dir v c`), and
  3. one binary self-bit `σ_v : Bool` iff `v` is a sink (`G.ch v = ∅`).
- Each vertex kernel is `pV v o = 1 / |D(v)| + ε v * dagChar G I v o * T.f v (projPayload o)`,
  where `dagChar G I v o` multiplies `χ` over ALL outgoing/self bits of `v` and ALL incoming
  edge-bits `τ_{p → v}` (`G.dir p v`).
- Because every vertex `v` has at least one own bit (either an outgoing edge-bit or a self-bit),
  `∑ o_v, dagChar = 0` unconditionally, yielding a **strictly positive `CausalModel`** for EVERY
  finite Markovian DAG `G` and EVERY unconstrained signed real tensor model `T : SignedDAGModel G I`!

## Exact Carrier-Validity Condition & Headline Theorems
For any query `(X, Y)` with `P := univ \ Y`:
```
CarrierValid G X P A  :=  A ⊆ P
                        ∧ (∀ w ∈ P \ X, G.ch w = ∅ → w ∉ A)
                        ∧ (∀ w ∈ P \ X, ∀ c, G.dir w c → (w ∈ A ↔ c ∈ A))
CarrierClean G X P    :=  ∀ A, CarrierValid G X P A → A = ∅ ∨ A = P
```
1. **`walshDAGModel_QXY_expand`:** Exact closed-form expansion for EVERY `G`, `T`, `(X, Y)`, `obs`:
   `M(T).QXY X Y obs = ∑_{CarrierValid G X P A} c(A) * χ_ext(A, obs) * T.QXY (X ∩ A) (univ \ A) x`!
2. **`signed_dag_twin_to_positive_general`:** ANY signed twin `(T₁, T₂)` on ANY Markovian DAG `G`
   matching on all nonempty `CarrierValid` sub-contractions of every premise `p ∈ 𝒟` and separating
   a target with `CarrierValid G X_T P_T P_T` lifts directly (via polynomial `t ∈ (0, 1)` scaling)
   to a strictly positive `CausalModel` twin (`¬ PGIdentifiable G 𝒟 X_T Y_T`).
3. **`signed_dag_twin_to_positive`:** Clean `CarrierClean` form — if every premise `p ∈ 𝒟` is
   `CarrierClean` and the target satisfies `CarrierValid G X_T P_T P_T`, then ANY signed real-tensor
   twin `(T₁, T₂)` on `G` gives `¬ PGIdentifiable G 𝒟 X_T Y_T` in one line!
4. **`dag_PGIdentifiable_iff_signedDAGIdentifiable`:** Exact zero-gap equivalence
   `PGIdentifiable G 𝒟 X_T Y_T ↔ SignedDAGIdentifiable G 𝒟 X_T Y_T` on EVERY carrier-clean
   Markovian DAG problem!
5. **`cycle_twin_to_not_PGIdentifiable`:** Formal one-line bridge from ANY signed real-matrix twin
   on an `L`-cycle (`L ≥ 3`, arbitrary arc set `𝒜`) to `¬ PGIdentifiable (cycleDAG L) ...`,
   establishing `CycleTraceID ↪ PGIdentifiable` formally in Lean 4!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCUniversalWalshLift

open CausalModel GeneralizedQ PartialScope TCWalshMultiChar

set_option linter.unusedSectionVars false

/-! ### Part 1: Unconstrained Signed Real-Tensor Models on Arbitrary Markovian DAGs -/

section SignedDAG

variable {V : Type} [Fintype V] [DecidableEq V]

/-- An unconstrained signed real-tensor model on a finite Markovian DAG `G` over payload
domains `I`: each vertex `v` carries an arbitrary real-valued local factor `f v` depending only
on `o v` and `o w` for `G.dir w v` (NO positivity, NO normalization). -/
structure SignedDAGModel (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) where
  f : ∀ v : V, ObsAssign I → ℝ
  f_local : ∀ v o₁ o₂, o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) → f v o₁ = f v o₂

/-- Signed tensor-network contraction corresponding to partial-scope query `(X, Y)`:
sums `∏ v ∈ univ \ Y, T.f v o'` over all assignments `o'` agreeing with `o` on `X ∪ Y`. -/
noncomputable def SignedDAGModel.QXY {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T : SignedDAGModel G I) (X Y : Finset V) (o : ObsAssign I) : ℝ :=
  ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (X ∪ Y) o' o),
    ∏ v ∈ Finset.univ \ Y, T.f v o'

/-- Unconstrained signed real-tensor identifiability on an arbitrary Markovian DAG `G`. -/
def SignedDAGIdentifiable (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V) : Prop :=
  ∀ (I : ObsDomain V) (T₁ T₂ : SignedDAGModel G I),
    (∀ p ∈ 𝒟, ∀ o, T₁.QXY p.1 p.2 o = T₂.QXY p.1 p.2 o) →
    ∀ o, T₁.QXY X_T Y_T o = T₂.QXY X_T Y_T o

/-- Every Markovian `CausalModel G D` embeds canonically as a `SignedDAGModel G D`. -/
noncomputable def CausalModel.toSignedDAG {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) : SignedDAGModel G D where
  f v o := M.pV v o (fun u => u.elim)
  f_local v o₁ o₂ hv hpa := M.pV_local v o₁ o₂ (fun u => u.elim) (fun u => u.elim) hv hpa (fun u => u.elim)

lemma CausalModel.Q_markovian {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) (S : Finset V) (o : ObsAssign D) :
    M.Q S o = ∏ v ∈ S, M.pV v o (fun u => u.elim) := by
  unfold CausalModel.Q
  have huniq : (Finset.univ : Finset (∀ u : Empty, M.DomU u)) = {fun u => u.elim} := by
    ext l; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext u; exact u.elim
  rw [huniq, Finset.sum_singleton]
  have hprodU : ∏ u : Empty, M.pU u u.elim = 1 := by
    exact Finset.prod_eq_one (fun u => u.elim)
  rw [hprodU, mul_one]

lemma CausalModel.QXY_eq_toSignedDAG {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (o : ObsAssign D) :
    M.QXY X Y o = (CausalModel.toSignedDAG M).QXY X Y o := by
  unfold CausalModel.QXY SignedDAGModel.QXY CausalModel.toSignedDAG
  apply Finset.sum_congr rfl; intro o' _
  exact CausalModel.Q_markovian M (Finset.univ \ Y) o'

/-- Signed real-tensor identifiability always implies positive-model `PGIdentifiable`. -/
theorem signedDAGIdentifiable_imp_PGIdentifiable {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (h : SignedDAGIdentifiable G 𝒟 X_T Y_T) :
    PGIdentifiable G 𝒟 X_T Y_T := by
  intro D M₁ M₂ _ _ heq obs
  rw [CausalModel.QXY_eq_toSignedDAG M₁, CausalModel.QXY_eq_toSignedDAG M₂]
  exact h D (CausalModel.toSignedDAG M₁) (CausalModel.toSignedDAG M₂)
    (fun p hp o => by rw [← CausalModel.QXY_eq_toSignedDAG M₁, ← CausalModel.QXY_eq_toSignedDAG M₂]; exact heq p hp o) obs

lemma SignedDAGModel.QXY_empty_univ {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T : SignedDAGModel G I) (o : ObsAssign I) :
    T.QXY ∅ Finset.univ o = 1 := by
  unfold SignedDAGModel.QXY
  have hfilt : Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (∅ ∪ Finset.univ) o' o) = {o} := by
    ext o'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.empty_union, AgreeOn]
    exact ⟨fun h => funext (fun v => h v True.intro), fun h v _ => h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty]

lemma SignedDAGModel.QXY_inter_sdiff {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T : SignedDAGModel G I) (X Y : Finset V) (o : ObsAssign I) :
    T.QXY (X ∩ (Finset.univ \ Y)) (Finset.univ \ (Finset.univ \ Y)) o = T.QXY X Y o := by
  unfold SignedDAGModel.QXY
  have h1 : (X ∩ (Finset.univ \ Y)) ∪ (Finset.univ \ (Finset.univ \ Y)) = X ∪ Y := by
    ext v; simp; tauto
  have h2 : Finset.univ \ (Finset.univ \ (Finset.univ \ Y)) = Finset.univ \ Y := by
    ext v; simp
  rw [h1, h2]

end SignedDAG

/-! ### Part 2: Universal Edge-Bit Walsh Carrier Architecture -/

section UniversalCarrier

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Outgoing directed edges from vertex `v`. -/
abbrev OutEdge (G : SemiMarkovianGraph V Empty) (v : V) : Type :=
  { c : V // G.dir v c }

/-- Self-normalization bit at vertex `v`, inhabited iff `v` is a sink (`G.ch v = ∅`). -/
abbrev SelfBit (G : SemiMarkovianGraph V Empty) (v : V) : Type :=
  { _u : Unit // G.ch v = ∅ }

/-- Carrier bits stored at vertex `v`: one per outgoing edge, plus one self-bit if `v` is a sink. -/
abbrev VertexBit (G : SemiMarkovianGraph V Empty) (v : V) : Type :=
  Sum (OutEdge G v) (SelfBit G v)

lemma vertexBit_nonempty (G : SemiMarkovianGraph V Empty) (v : V) :
    Nonempty (VertexBit G v) := by
  by_cases h : G.ch v = ∅
  · exact ⟨Sum.inr ⟨(), h⟩⟩
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [SemiMarkovianGraph.ch, Finset.mem_filter] at hc
    exact ⟨Sum.inl ⟨c, hc.2⟩⟩

/-- Lifted observation domain: payload `I.Dom v` paired with carrier bits `VertexBit G v → Bool`. -/
def liftDom (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) : ObsDomain V where
  Dom v := I.Dom v × (VertexBit G v → Bool)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty v := ⟨(Classical.arbitrary (I.Dom v), fun _ => false)⟩

/-- Extract the underlying payload assignment from a lifted observation. -/
def projPayload {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (o : ObsAssign (liftDom G I)) : ObsAssign I :=
  fun v => (o v).1

/-- Lift a payload assignment with all carrier bits set to `false` (where `wchi false = 1`). -/
def mkZeroBits {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (x : ObsAssign I) : ObsAssign (liftDom G I) :=
  fun v => (x v, fun _ => false)

/-- Total lifted domain cardinality `|I.Dom v| * 2 ^ |VertexBit G v|` as a real number. -/
noncomputable def domCard (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V) : ℝ :=
  (Fintype.card ((liftDom G I).Dom v) : ℝ)

lemma domCard_eq (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V) :
    domCard G I v = (Fintype.card (I.Dom v) : ℝ) * (2 : ℝ) ^ Fintype.card (VertexBit G v) := by
  unfold domCard liftDom
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

lemma domCard_pos (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V) :
    0 < domCard G I v := by
  rw [domCard_eq]
  have h1 : (0 : ℝ) < Fintype.card (I.Dom v) := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- Universal edge-bit Walsh character at vertex `v`: product of `χ` over all own bits of `v`
(outgoing edge-bits + sink self-bit) and all incoming edge-bits `τ_{p → v}` (`G.dir p v`). -/
def dagChar (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V)
    (o : ObsAssign (liftDom G I)) : ℝ :=
  (∏ b : VertexBit G v, wchi ((o v).2 b)) *
  (∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩)))

lemma abs_dagChar (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V)
    (o : ObsAssign (liftDom G I)) :
    |dagChar G I v o| = 1 := by
  unfold dagChar
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod,
    Finset.prod_eq_one (fun _ _ => abs_wchi _), Finset.prod_eq_one (fun _ _ => abs_wchi _),
    mul_one]

lemma dagChar_local (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V)
    {o₁ o₂ : ObsAssign (liftDom G I)}
    (hv : o₁ v = o₂ v) (hpa : ∀ w, G.dir w v → o₁ w = o₂ w) :
    dagChar G I v o₁ = dagChar G I v o₂ := by
  unfold dagChar
  congr 1
  · rw [hv]
  · apply Finset.prod_congr rfl; intro p _
    rw [hpa p.1 p.2]

lemma sum_dagChar_zero (G : SemiMarkovianGraph V Empty) (I : ObsDomain V) (v : V)
    (o : ObsAssign (liftDom G I)) :
    ∑ x : (liftDom G I).Dom v, dagChar G I v (Function.update o v x) = 0 := by
  have hpa : ∀ (x : (liftDom G I).Dom v),
      dagChar G I v (Function.update o v x) =
      (∏ b : VertexBit G v, wchi (x.2 b)) *
      (∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩))) := by
    intro x
    unfold dagChar
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl; intro p _
    have hne : p.1 ≠ v := fun e => by
      have hp2 : G.dir p.1 v := p.2
      rw [e] at hp2
      exact G.acyclic v (Relation.TransGen.single hp2)
    rw [Function.update_of_ne hne]
  simp_rw [hpa, ← Finset.sum_mul]
  have hbits : ∑ x : (liftDom G I).Dom v, ∏ b : VertexBit G v, wchi (x.2 b) = 0 := by
    change ∑ x : I.Dom v × (VertexBit G v → Bool), ∏ b : VertexBit G v, wchi (x.2 b) = 0
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro _ _
    rw [← Fintype.prod_sum (fun (_ : VertexBit G v) (t : Bool) => wchi t)]
    obtain ⟨b₀⟩ := vertexBit_nonempty G v
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) sum_wchi_bool
  rw [hbits, zero_mul]

/-- **Universal Edge-Bit Walsh Carrier Lift (`walshDAGModel`):**
Lifts ANY unconstrained signed real-tensor model `T : SignedDAGModel G I` on ANY finite Markovian
DAG `G` to a strictly positive `CausalModel G (liftDom G I)`. -/
noncomputable def walshDAGModel (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (ε : V → ℝ) (T : SignedDAGModel G I)
    (hbound : ∀ v x, |ε v * T.f v x| < 1 / domCard G I v) :
    CausalModel G (liftDom G I) where
  DomU u := u.elim
  finU u := u.elim
  decU u := u.elim
  nonemptyU u := u.elim
  pU u := u.elim
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v o _ := 1 / domCard G I v + ε v * dagChar G I v o * T.f v (projPayload o)
  pV_nonneg v o _ := by
    have habs : |ε v * dagChar G I v o * T.f v (projPayload o)| < 1 / domCard G I v := by
      have hrw : ε v * dagChar G I v o * T.f v (projPayload o) =
          dagChar G I v o * (ε v * T.f v (projPayload o)) := by ring
      rw [hrw, abs_mul, abs_dagChar, one_mul]
      exact hbound v (projPayload o)
    linarith [(abs_lt.mp habs).1]
  pV_local v o₁ o₂ _ _ hv hpa _ := by
    have hch := dagChar_local G I v hv hpa
    have hf : T.f v (projPayload o₁) = T.f v (projPayload o₂) :=
      T.f_local v (projPayload o₁) (projPayload o₂)
        (congrArg Prod.fst hv) (fun w hw => congrArg Prod.fst (hpa w hw))
    rw [hch, hf]
  pV_sum_one v o _ := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ _x : (liftDom G I).Dom v, (1 / domCard G I v) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : domCard G I v ≠ 0 := ne_of_gt (domCard_pos G I v)
      unfold domCard at hne ⊢
      field_simp [hne]
    have h2 : ∑ x : (liftDom G I).Dom v,
        ε v * dagChar G I v (Function.update o v x) * T.f v (projPayload (Function.update o v x)) = 0 := by
      -- Factor out `T.f v` by splitting the sum over `(x_pay, x_bits)`!
      change ∑ x : I.Dom v × (VertexBit G v → Bool),
        ε v * dagChar G I v (Function.update o v x) * T.f v (projPayload (Function.update o v x)) = 0
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro x_pay _
      have hconst_f : ∀ bits : VertexBit G v → Bool,
          T.f v (projPayload (Function.update o v (x_pay, bits))) =
          T.f v (Function.update (projPayload o) v x_pay) := by
        intro bits
        apply T.f_local
        · have hself : Function.update o v ((x_pay, bits) : (liftDom G I).Dom v) v = (x_pay, bits) :=
            Function.update_self v ((x_pay, bits) : (liftDom G I).Dom v) o
          simp [projPayload, hself]
        · intro w hw
          have hne : w ≠ v := fun e => G.acyclic v (Relation.TransGen.single (by subst e; exact hw))
          have hne_eq : Function.update o v ((x_pay, bits) : (liftDom G I).Dom v) w = o w :=
            Function.update_of_ne hne ((x_pay, bits) : (liftDom G I).Dom v) o
          simp [projPayload, hne_eq, Function.update_of_ne hne]
      have hpa_char : ∀ bits : VertexBit G v → Bool,
          dagChar G I v (Function.update o v (x_pay, bits)) =
          (∏ b : VertexBit G v, wchi (bits b)) *
          (∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩))) := by
        intro bits
        unfold dagChar
        have hself : Function.update o v ((x_pay, bits) : (liftDom G I).Dom v) v = (x_pay, bits) :=
          Function.update_self v ((x_pay, bits) : (liftDom G I).Dom v) o
        rw [hself]
        congr 1
        apply Finset.prod_congr rfl; intro p _
        have hne : p.1 ≠ v := fun e => by
          have hp2 : G.dir p.1 v := p.2
          rw [e] at hp2
          exact G.acyclic v (Relation.TransGen.single hp2)
        have hne_eq : Function.update o v ((x_pay, bits) : (liftDom G I).Dom v) p.1 = o p.1 :=
          Function.update_of_ne hne ((x_pay, bits) : (liftDom G I).Dom v) o
        rw [hne_eq]
      have hterm : ∀ bits : VertexBit G v → Bool,
          ε v * dagChar G I v (Function.update o v (x_pay, bits)) *
            T.f v (projPayload (Function.update o v (x_pay, bits))) =
          (ε v * (∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩))) *
            T.f v (Function.update (projPayload o) v x_pay)) *
          (∏ b : VertexBit G v, wchi (bits b)) := fun bits => by
        rw [hconst_f bits, hpa_char bits]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (_ : VertexBit G v) (t : Bool) => wchi t)]
      obtain ⟨b₀⟩ := vertexBit_nonempty G v
      rw [Finset.prod_eq_zero (Finset.mem_univ b₀) sum_wchi_bool, mul_zero]
    rw [h1, h2, add_zero]

private lemma Q_empty_eq {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) (P : Finset V) (o : ObsAssign D) :
    M.Q P o = ∏ v ∈ P, M.pV v o (fun u => u.elim) := by
  simp only [CausalModel.Q, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  apply Finset.prod_congr rfl; intro v _
  congr 1; funext u; exact u.elim

lemma walshDAGModel_isPositive (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (ε : V → ℝ) (T : SignedDAGModel G I)
    (hbound : ∀ v x, |ε v * T.f v x| < 1 / domCard G I v) :
    (walshDAGModel G I ε T hbound).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [Q_empty_eq]
  apply Finset.prod_pos; intro v _
  show 0 < 1 / domCard G I v + ε v * dagChar G I v obs * T.f v (projPayload obs)
  have habs : |ε v * dagChar G I v obs * T.f v (projPayload obs)| < 1 / domCard G I v := by
    have hrw : ε v * dagChar G I v obs * T.f v (projPayload obs) =
        dagChar G I v obs * (ε v * T.f v (projPayload obs)) := by ring
    rw [hrw, abs_mul, abs_dagChar, one_mul]
    exact hbound v (projPayload obs)
  linarith [(abs_lt.mp habs).1]

end UniversalCarrier

/-! ### Part 3: Exact Universal Walsh Carrier Expansion (`walshDAGModel_QXY_expand`) -/

section Expansion

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Multiplicity (0, 1, or 2) of bit `(w, b)` in the product `∏ v ∈ A, dagChar G I v o`. -/
def bitExp (G : SemiMarkovianGraph V Empty) (A : Finset V) (w : V) (b : VertexBit G w) : ℕ :=
  (if w ∈ A then 1 else 0) +
  match b with
  | Sum.inl c => if c.1 ∈ A then 1 else 0
  | Sum.inr _ => 0

/-- **Carrier-Validity Condition (`CarrierValid G X P A`):**
A subset `A ⊆ P` survives summing out all carrier bits of `P \ X` iff:
1. No summed-out sink belongs to `A`, and
2. For every summed-out vertex `w ∈ P \ X` and every directed edge `w → c`, `w ∈ A ↔ c ∈ A`
   (which in particular forces `w ∉ A` whenever `c ∉ P`). -/
def CarrierValid (G : SemiMarkovianGraph V Empty) (X P A : Finset V) : Prop :=
  A ⊆ P ∧
  (∀ w ∈ P \ X, G.ch w = ∅ → w ∉ A) ∧
  (∀ w ∈ P \ X, ∀ c : V, G.dir w c → (w ∈ A ↔ c ∈ A))

/-- **Carrier-Clean Query Condition (`CarrierClean G X P`):**
The ONLY surviving subsets under the universal edge-bit carrier are `A = ∅` (model-independent
constant) and `A = P` (exact signed contraction `T.QXY X Y`). Holds automatically whenever
`(P, {(w, c) | w ∈ P \ X, c ∈ P, G.dir w c})` is connected (or every component is killed). -/
def CarrierClean (G : SemiMarkovianGraph V Empty) (X P : Finset V) : Prop :=
  ∀ A, CarrierValid G X P A → A = ∅ ∨ A = P

lemma carrierValid_empty (G : SemiMarkovianGraph V Empty) (X P : Finset V) :
    CarrierValid G X P ∅ :=
  ⟨Finset.empty_subset P, fun _ _ _ h => Finset.notMem_empty _ h,
   fun _ _ _ _ => by simp⟩

lemma even_bitExp_iff (G : SemiMarkovianGraph V Empty) (X P A : Finset V) (hAP : A ⊆ P) :
    (∀ w ∈ P \ X, ∀ b : VertexBit G w, Even (bitExp G A w b)) ↔ CarrierValid G X P A := by
  constructor
  · intro h
    refine ⟨hAP, ?_, ?_⟩
    · intro w hw hch hwA
      have hev := h w hw (Sum.inr ⟨(), hch⟩)
      simp only [bitExp, hwA, ↓reduceIte, add_zero] at hev
      exact absurd hev (by decide)
    · intro w hw c hdir
      have hev := h w hw (Sum.inl ⟨c, hdir⟩)
      simp only [bitExp] at hev
      by_cases hwA : w ∈ A <;> by_cases hcA : c ∈ A <;> simp only [hwA, hcA, ↓reduceIte] at hev ⊢
      · exact absurd hev (by decide)
      · exact absurd hev (by decide)
  · rintro ⟨_, hsink, hedge⟩ w hw b
    cases b with
    | inl c =>
      have hiff := hedge w hw c.1 c.2
      simp only [bitExp]
      by_cases hwA : w ∈ A
      · have hcA : c.1 ∈ A := hiff.mp hwA
        simp only [hwA, hcA, ↓reduceIte]; exact ⟨1, rfl⟩
      · have hcA : c.1 ∉ A := fun h => hwA (hiff.mpr h)
        simp only [hwA, hcA, ↓reduceIte]; exact ⟨0, rfl⟩
    | inr s =>
      have hwA : w ∉ A := hsink w hw s.2
      simp only [bitExp, hwA, ↓reduceIte, add_zero]; exact ⟨0, rfl⟩

private lemma prod_subtype_eq_prod_dite {α : Type} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : {a : α // P a} → ℝ) :
    ∏ a : {a : α // P a}, f a = ∏ a : α, if h : P a then f ⟨a, h⟩ else 1 := by
  have h1 : ∏ a : α, (if h : P a then f ⟨a, h⟩ else 1) =
      ∏ a ∈ Finset.univ.filter P, (if h : P a then f ⟨a, h⟩ else 1) := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl; intro a _
    by_cases h : P a <;> simp [h]
  rw [h1]
  refine Finset.prod_bij (fun (a : {x : α // P x}) _ => a.1)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    (fun a₁ _ a₂ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
    (fun a _ => by simp only [a.2, ↓reduceDIte])

/-- **Exact Bit-Exponent Factorization of `∏ v ∈ A, dagChar G I v o`:** -/
lemma prod_dagChar_eq (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (A : Finset V) (o : ObsAssign (liftDom G I)) :
    ∏ v ∈ A, dagChar G I v o =
      ∏ w : V, ∏ b : VertexBit G w, wchi ((o w).2 b) ^ bitExp G A w b := by
  unfold dagChar
  rw [Finset.prod_mul_distrib]
  have hrhs : (∏ w : V, ∏ b : VertexBit G w, wchi ((o w).2 b) ^ bitExp G A w b) =
      (∏ w : V, ∏ b : VertexBit G w, wchi ((o w).2 b) ^ (if w ∈ A then 1 else 0)) *
      (∏ w : V, ∏ b : VertexBit G w, wchi ((o w).2 b) ^
        (match b with | Sum.inl c => if c.1 ∈ A then 1 else 0 | Sum.inr _ => 0)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro w _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro b _
    rw [← pow_add]; rfl
  rw [hrhs]
  congr 1
  · -- Own-bit factor: `v ∈ A`
    have h1 : (∏ w : V, ∏ b : VertexBit G w, wchi ((o w).2 b) ^ (if w ∈ A then 1 else 0)) =
        ∏ w : V, if w ∈ A then ∏ b : VertexBit G w, wchi ((o w).2 b) else 1 := by
      apply Finset.prod_congr rfl; intro w _
      by_cases hw : w ∈ A <;> simp [hw]
    rw [h1, ← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w; simp
  · -- Incoming edge-bit factor: swap `∏ v ∈ A, ∏ p : {p // G.dir p v}` with `∏ w : V, ∏ c : {c // G.dir w c}`!
    have hlhs : (∏ v ∈ A, ∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩))) =
        ∏ v : V, ∏ w : V,
          if h : G.dir w v then (if v ∈ A then wchi ((o w).2 (Sum.inl ⟨v, h⟩)) else 1) else 1 := by
      have hA : (∏ v ∈ A, ∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩))) =
          ∏ v : V, if v ∈ A then ∏ p : { p : V // G.dir p v }, wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩)) else 1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext v; simp
      rw [hA]
      apply Finset.prod_congr rfl; intro v _
      by_cases hv : v ∈ A
      · simp only [hv, ↓reduceIte]
        exact prod_subtype_eq_prod_dite (fun w => G.dir w v) (fun p => wchi ((o p.1).2 (Sum.inl ⟨v, p.2⟩)))
      · simp only [hv, ↓reduceIte]
        symm; apply Finset.prod_eq_one; intro w _
        by_cases hdir : G.dir w v <;> simp [hdir]
    have hrhs2 : (∏ w : V, ∏ b : VertexBit G w, wchi ((o w).2 b) ^
          (match b with | Sum.inl c => if c.1 ∈ A then 1 else 0 | Sum.inr _ => 0)) =
        ∏ w : V, ∏ v : V,
          if h : G.dir w v then (if v ∈ A then wchi ((o w).2 (Sum.inl ⟨v, h⟩)) else 1) else 1 := by
      apply Finset.prod_congr rfl; intro w _
      rw [Fintype.prod_sum_type]
      have hinr : (∏ s : SelfBit G w, wchi ((o w).2 (Sum.inr s)) ^ 0) = 1 := by simp
      rw [hinr, mul_one]
      rw [prod_subtype_eq_prod_dite (fun v => G.dir w v)
        (fun c => wchi ((o w).2 (Sum.inl c)) ^ (if c.1 ∈ A then 1 else 0))]
      apply Finset.prod_congr rfl; intro v _
      by_cases hdir : G.dir w v
      · simp only [hdir, ↓reduceDIte]
        by_cases hv : v ∈ A <;> simp [hv]
      · simp [hdir]
    rw [hlhs, hrhs2, Finset.prod_comm]

/-- Positive model-independent coefficient `c(A)` in the universal Walsh carrier expansion. -/
noncomputable def carrierCoeff (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (ε : V → ℝ) (X P A : Finset V) : ℝ :=
  (∏ v ∈ P \ A, 1 / domCard G I v) *
  (∏ v ∈ A, ε v) *
  (∏ w ∈ P \ X, (2 : ℝ) ^ Fintype.card (VertexBit G w)) *
  (∏ w ∈ (P \ X) \ A, (Fintype.card (I.Dom w) : ℝ))

lemma carrierCoeff_pos (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    {ε : V → ℝ} (hε : ∀ v, 0 < ε v) (X P A : Finset V) :
    0 < carrierCoeff G I ε X P A := by
  unfold carrierCoeff
  apply mul_pos
  · apply mul_pos
    · apply mul_pos
      · exact Finset.prod_pos (fun v _ => one_div_pos.mpr (domCard_pos G I v))
      · exact Finset.prod_pos (fun v _ => hε v)
    · exact Finset.prod_pos (fun w _ => by positivity)
  · exact Finset.prod_pos (fun w _ => Nat.cast_pos.mpr Fintype.card_pos)

lemma carrierCoeff_scale (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (ε : V → ℝ) (t : ℝ) (X P A : Finset V) :
    carrierCoeff G I (fun v => t * ε v) X P A = t ^ A.card * carrierCoeff G I ε X P A := by
  unfold carrierCoeff
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- External bit character `χ_ext(A, obs)` depending ONLY on `obs` on `X ∪ Y`. -/
def extChar (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (X P A : Finset V) (obs : ObsAssign (liftDom G I)) : ℝ :=
  ∏ w ∈ Finset.univ \ (P \ X), ∏ b : VertexBit G w, wchi ((obs w).2 b) ^ bitExp G A w b

lemma extChar_mkZeroBits (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (X P A : Finset V) (x : ObsAssign I) :
    extChar G I X P A (mkZeroBits x) = 1 := by
  unfold extChar mkZeroBits
  apply Finset.prod_eq_one; intro w _
  apply Finset.prod_eq_one; intro b _
  simp [wchi]

/-- **HEADLINE THEOREM 1 — Exact Universal Edge-Bit Walsh Expansion (`walshDAGModel_QXY_expand`):**
For EVERY finite Markovian DAG `G`, EVERY `SignedDAGModel G I`, EVERY query `(X, Y)`
(`P := univ \ Y`), and EVERY `obs`:
`M(T).QXY X Y obs = ∑_{CarrierValid G X P A} carrierCoeff(A) * extChar(A, obs) * T.QXY (X ∩ A) (univ \ A) x`! -/
theorem walshDAGModel_QXY_expand (G : SemiMarkovianGraph V Empty) (I : ObsDomain V)
    (ε : V → ℝ) (T : SignedDAGModel G I)
    (hbound : ∀ v x, |ε v * T.f v x| < 1 / domCard G I v)
    (X Y : Finset V) (obs : ObsAssign (liftDom G I)) :
    let P := Finset.univ \ Y
    (walshDAGModel G I ε T hbound).QXY X Y obs =
      ∑ A ∈ P.powerset.filter (CarrierValid G X P),
        carrierCoeff G I ε X P A * extChar G I X P A obs *
        T.QXY (X ∩ A) (Finset.univ \ A) (projPayload obs) := by
  intro P
  set S : Finset V := P \ X
  have hS_eq : Finset.univ \ (X ∪ Y) = S := by
    ext v; simp only [S, P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  -- Step 1: Expand `∏ v ∈ P, (1/domCard + ε * dagChar * f)` over subsets `A ⊆ P`!
  have hprod_expand : ∀ o' : ObsAssign (liftDom G I),
      (walshDAGModel G I ε T hbound).Q P o' =
      ∑ A ∈ P.powerset,
        (∏ v ∈ P \ A, 1 / domCard G I v) * (∏ v ∈ A, ε v) *
        (∏ v ∈ A, T.f v (projPayload o')) *
        (∏ w : V, ∏ b : VertexBit G w, wchi ((o' w).2 b) ^ bitExp G A w b) := by
    intro o'
    rw [Q_empty_eq]
    have hcomm : ∏ v ∈ P, (walshDAGModel G I ε T hbound).pV v o' (fun u => u.elim) =
        ∏ v ∈ P, (ε v * dagChar G I v o' * T.f v (projPayload o') + 1 / domCard G I v) :=
      Finset.prod_congr rfl (fun v _ => add_comm _ _)
    rw [hcomm, Finset.prod_add]
    apply Finset.sum_congr rfl; intro A _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_dagChar_eq]
    ring
  -- Step 2: Biject `{o' | AgreeOn (X ∪ Y) o' obs}` with `{x' | AgreeOn (X ∪ Y) x' x} × (∀ w : S, VertexBit G w.1 → Bool)`!
  let x₀ : ObsAssign I := projPayload obs
  let mkLift : ObsAssign I → (∀ w : S, VertexBit G w.1 → Bool) → ObsAssign (liftDom G I) :=
    fun x' bits v => (x' v, if h : v ∈ S then bits ⟨v, h⟩ else (obs v).2)
  have hQXY_split : (walshDAGModel G I ε T hbound).QXY X Y obs =
      ∑ A ∈ P.powerset,
        (∏ v ∈ P \ A, 1 / domCard G I v) * (∏ v ∈ A, ε v) *
        (∑ x' ∈ Finset.univ.filter (fun x' : ObsAssign I => AgreeOn (X ∪ Y) x' x₀),
          ∏ v ∈ A, T.f v x') *
        (∑ bits : (∀ w : S, VertexBit G w.1 → Bool),
          ∏ w : V, ∏ b : VertexBit G w,
            wchi ((mkLift x₀ bits w).2 b) ^ bitExp G A w b) := by
    unfold CausalModel.QXY
    have hbij :
        ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (liftDom G I) => AgreeOn (X ∪ Y) o' obs),
          (walshDAGModel G I ε T hbound).Q P o' =
        ∑ p ∈ (Finset.univ.filter (fun x' : ObsAssign I => AgreeOn (X ∪ Y) x' x₀)) ×ˢ
            (Finset.univ : Finset (∀ w : S, VertexBit G w.1 → Bool)),
          (walshDAGModel G I ε T hbound).Q P (mkLift p.1 p.2) := by
      refine Finset.sum_bij (fun o' _ => (projPayload o', fun w => (o' w.1).2))
        (fun o' ho' => by
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv =>
            congrArg Prod.fst ((Finset.mem_filter.mp ho').2 v hv)⟩, Finset.mem_univ _⟩)
        (fun o₁ ho₁ o₂ ho₂ heq => by
          have h1 : projPayload o₁ = projPayload o₂ := congrArg Prod.fst heq
          have h2 : (fun w : S => (o₁ w.1).2) = (fun w : S => (o₂ w.1).2) := congrArg Prod.snd heq
          funext v
          apply Prod.ext
          · exact congrFun h1 v
          · by_cases hvS : v ∈ S
            · exact congrFun h2 ⟨v, hvS⟩
            · have hvXY : v ∈ X ∪ Y := by
                by_contra hnot
                exact hvS (hS_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
              rw [congrArg Prod.snd ((Finset.mem_filter.mp ho₁).2 v hvXY),
                  congrArg Prod.snd ((Finset.mem_filter.mp ho₂).2 v hvXY)])
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hx', _⟩
          have hag : AgreeOn (X ∪ Y) (mkLift p.1 p.2) obs := by
            intro v hv
            have hvNotS : v ∉ S := by
              rw [← hS_eq]; simp [hv]
            apply Prod.ext
            · exact (Finset.mem_filter.mp hx').2 v hv
            · simp [mkLift, hvNotS]
          refine ⟨mkLift p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hag⟩, ?_⟩
          apply Prod.ext
          · funext v; rfl
          · funext w; simp [mkLift, w.2])
        (fun o' ho' => by
          congr 1; funext v; apply Prod.ext
          · rfl
          · by_cases hvS : v ∈ S
            · simp [mkLift, hvS]
            · have hvXY : v ∈ X ∪ Y := by
                by_contra hnot
                exact hvS (hS_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
              simp only [mkLift, hvS, ↓reduceDIte]
              exact congrArg Prod.snd ((Finset.mem_filter.mp ho').2 v hvXY))
    rw [hbij, Finset.sum_product]
    simp_rw [hprod_expand]
    have hbit_indep : ∀ (x' : ObsAssign I) (bits : ∀ w : S, VertexBit G w.1 → Bool) (w : V),
        (mkLift x' bits w).2 = (mkLift x₀ bits w).2 := fun _ _ _ => rfl
    have hpay_eq : ∀ (x' : ObsAssign I) (bits : ∀ w : S, VertexBit G w.1 → Bool),
        projPayload (mkLift x' bits) = x' := fun _ _ => rfl
    simp_rw [hbit_indep, hpay_eq]
    -- Swap `∑ A` outside both `∑ x'` and `∑ bits`!
    trans (∑ x' ∈ Finset.univ.filter (fun x' : ObsAssign I => AgreeOn (X ∪ Y) x' x₀),
        ∑ A ∈ P.powerset,
          (∏ v ∈ P \ A, 1 / domCard G I v) * (∏ v ∈ A, ε v) *
          (∏ v ∈ A, T.f v x') *
          (∑ bits : (∀ w : S, VertexBit G w.1 → Bool),
            ∏ w : V, ∏ b : VertexBit G w,
              wchi ((mkLift x₀ bits w).2 b) ^ bitExp G A w b))
    · apply Finset.sum_congr rfl; intro x' _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro A _
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  -- Step 3: Evaluate the bit sum for each `A ⊆ P`!
  have hbit_sum : ∀ A ∈ P.powerset,
      (∑ bits : (∀ w : S, VertexBit G w.1 → Bool),
        ∏ w : V, ∏ b : VertexBit G w, wchi ((mkLift x₀ bits w).2 b) ^ bitExp G A w b) =
      (if CarrierValid G X P A then (∏ w ∈ S, (2 : ℝ) ^ Fintype.card (VertexBit G w)) else 0) *
        extChar G I X P A obs := by
    intro A hA
    have hAP : A ⊆ P := Finset.mem_powerset.mp hA
    have hsplit_w : ∀ bits : (∀ w : S, VertexBit G w.1 → Bool),
        (∏ w : V, ∏ b : VertexBit G w, wchi ((mkLift x₀ bits w).2 b) ^ bitExp G A w b) =
        (∏ w : S, ∏ b : VertexBit G w.1, wchi (bits w b) ^ bitExp G A w.1 b) *
          extChar G I X P A obs := by
      intro bits
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · rw [← Finset.prod_attach S]
        apply Finset.prod_congr rfl; intro w _
        apply Finset.prod_congr rfl; intro b _
        simp [mkLift, w.2]
      · unfold extChar
        apply Finset.prod_congr rfl; intro w hw
        have hwNotS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        apply Finset.prod_congr rfl; intro b _
        simp [mkLift, hwNotS]
    simp_rw [hsplit_w, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun (w : S) (f : VertexBit G w.1 → Bool) =>
      ∏ b : VertexBit G w.1, wchi (f b) ^ bitExp G A w.1 b)]
    have hinner : ∀ w : S,
        (∑ f : VertexBit G w.1 → Bool, ∏ b : VertexBit G w.1, wchi (f b) ^ bitExp G A w.1 b) =
        ∏ b : VertexBit G w.1, if Even (bitExp G A w.1 b) then (2 : ℝ) else 0 := fun w => by
      rw [← Fintype.prod_sum (fun (b : VertexBit G w.1) (t : Bool) => wchi t ^ bitExp G A w.1 b)]
      simp_rw [sum_wchi_pow_bool]
    simp_rw [hinner]
    by_cases hval : CarrierValid G X P A
    · rw [if_pos hval]
      have hev := (even_bitExp_iff G X P A hAP).mpr hval
      rw [← Finset.prod_attach S]
      apply Finset.prod_congr rfl; intro w _
      have h2 : ∀ b : VertexBit G w.1, (if Even (bitExp G A w.1 b) then (2 : ℝ) else 0) = 2 :=
        fun b => if_pos (hev w.1 w.2 b)
      simp_rw [h2, Finset.prod_const, Finset.card_univ]
    · rw [if_neg hval]
      have hnot := (even_bitExp_iff G X P A hAP).not.mpr hval
      push_neg at hnot
      obtain ⟨w, hw, b, hb⟩ := hnot
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨w, hw⟩ : S)) ?_
      exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg (Nat.not_even_iff_odd.mpr hb))
  -- Step 4: For each `CarrierValid G X P A`, evaluate the payload sum as `(|I|^(S\A)) * T.QXY (X∩A) (univ\A) x₀`!
  have hpay_sum : ∀ A, CarrierValid G X P A →
      (∑ x' ∈ Finset.univ.filter (fun x' : ObsAssign I => AgreeOn (X ∪ Y) x' x₀),
        ∏ v ∈ A, T.f v x') =
      (∏ w ∈ S \ A, (Fintype.card (I.Dom w) : ℝ)) *
        T.QXY (X ∩ A) (Finset.univ \ A) x₀ := by
    intro A hval
    rcases hval with ⟨hAP, _, hedge⟩
    -- Notice `v ∈ (X ∩ A) ∪ (univ \ A)` iff `v ∉ S ∩ A`!
    have hfix_iff : ∀ v : V, v ∈ (X ∩ A) ∪ (Finset.univ \ A) ↔ v ∉ S ∩ A := by
      intro v
      simp only [S, P, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hx, _⟩ | hna) ⟨⟨_, hnx⟩, ha⟩
        · exact hnx hx
        · exact hna ha
      · intro h
        by_cases ha : v ∈ A
        · left
          have hp : v ∈ P := hAP ha
          have hy : v ∉ Y := (Finset.mem_sdiff.mp hp).2
          by_cases hx : v ∈ X
          · exact ⟨hx, ha⟩
          · exact absurd ⟨⟨hy, hx⟩, ha⟩ h
        · exact Or.inr ha
    -- Key independence: `∏ v ∈ A, T.f v x'` depends ONLY on `x'` outside `S \ A`!
    have hindep : ∀ x₁ x₂ : ObsAssign I,
        (∀ v, v ∉ S \ A → x₁ v = x₂ v) →
        ∏ v ∈ A, T.f v x₁ = ∏ v ∈ A, T.f v x₂ := by
      intro x₁ x₂ hag
      apply Finset.prod_congr rfl; intro v hvA
      apply T.f_local
      · exact hag v (fun h => (Finset.mem_sdiff.mp h).2 hvA)
      · intro w hdir
        apply hag w
        intro hwSA
        rcases Finset.mem_sdiff.mp hwSA with ⟨hwS, hwNotA⟩
        exact hwNotA ((hedge w hwS v hdir).mpr hvA)
    -- Biject `{x' | AgreeOn (X ∪ Y) x' x₀}` with `{x₁ | AgreeOn ((X∩A) ∪ (univ\A)) x₁ x₀} × (∀ w : S \ A, I.Dom w.1)`!
    let mkX : ObsAssign I → (∀ w : (S \ A : Finset V), I.Dom w.1) → ObsAssign I :=
      fun x₁ x_out v => if h : v ∈ S \ A then x_out ⟨v, h⟩ else x₁ v
    have hbijX :
        (∑ x' ∈ Finset.univ.filter (fun x' : ObsAssign I => AgreeOn (X ∪ Y) x' x₀),
          ∏ v ∈ A, T.f v x') =
        ∑ p ∈ (Finset.univ.filter (fun x₁ : ObsAssign I => AgreeOn ((X ∩ A) ∪ (Finset.univ \ A)) x₁ x₀)) ×ˢ
            (Finset.univ : Finset (∀ w : (S \ A : Finset V), I.Dom w.1)),
          ∏ v ∈ A, T.f v p.1 := by
      refine Finset.sum_bij
        (fun x' _ => (fun v => if v ∈ S \ A then x₀ v else x' v, fun w => x' w.1))
        (fun x' hx' => by
          rw [Finset.mem_product]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩, Finset.mem_univ _⟩
          have hvNotSA : v ∉ S ∩ A := (hfix_iff v).mp hv
          by_cases hvS : v ∈ S \ A
          · simp [hvS]
          · simp only [hvS, ↓reduceIte]
            have hvXY : v ∈ X ∪ Y := by
              by_contra hnot
              have hvInS : v ∈ S := hS_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
              by_cases hvA : v ∈ A
              · exact hvNotSA (Finset.mem_inter.mpr ⟨hvInS, hvA⟩)
              · exact hvS (Finset.mem_sdiff.mpr ⟨hvInS, hvA⟩)
            exact (Finset.mem_filter.mp hx').2 v hvXY)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          funext v
          by_cases hvSA : v ∈ S \ A
          · exact congrFun h2 ⟨v, hvSA⟩
          · have h1v := congrFun h1 v
            simpa [hvSA] using h1v)
        (fun p hp => by
          rcases Finset.mem_product.mp hp with ⟨hx₁, _⟩
          have hagXY : AgreeOn (X ∪ Y) (mkX p.1 p.2) x₀ := by
            intro v hv
            have hvNotS : v ∉ S := by rw [← hS_eq]; simp [hv]
            have hvNotSA : v ∉ S \ A := fun h => hvNotS (Finset.mem_sdiff.mp h).1
            simp only [mkX, hvNotSA, ↓reduceDIte]
            have hvFix : v ∈ (X ∩ A) ∪ (Finset.univ \ A) :=
              (hfix_iff v).mpr (fun h => hvNotS (Finset.mem_inter.mp h).1)
            exact (Finset.mem_filter.mp hx₁).2 v hvFix
          refine ⟨mkX p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hagXY⟩, ?_⟩
          apply Prod.ext
          · funext v
            by_cases hvSA : v ∈ S \ A
            · simp only [hvSA, ↓reduceIte]
              have hvFix : v ∈ (X ∩ A) ∪ (Finset.univ \ A) :=
                (hfix_iff v).mpr (fun h => (Finset.mem_sdiff.mp hvSA).2 (Finset.mem_inter.mp h).2)
              exact ((Finset.mem_filter.mp hx₁).2 v hvFix).symm
            · simp only [mkX, hvSA, ↓reduceDIte, ↓reduceIte]
          · funext w; simp only [mkX, w.2, ↓reduceDIte])
        (fun x' _ => by
          apply hindep
          intro v hvNotSA
          simp [hvNotSA])
    rw [hbijX, Finset.sum_product, Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_pi, Nat.cast_prod,
      Finset.prod_coe_sort (S \ A) (fun w => (Fintype.card (I.Dom w) : ℝ))]
    unfold SignedDAGModel.QXY
    have hAA : Finset.univ \ (Finset.univ \ A) = A := by ext v; simp
    rw [hAA]
  -- Step 5: Assemble!
  rw [hQXY_split]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro A hA
  rw [hbit_sum A hA]
  by_cases hval : CarrierValid G X P A
  · rw [if_pos hval, if_pos hval, hpay_sum A hval]
    unfold carrierCoeff
    ring
  · rw [if_neg hval, if_neg hval]
    ring

end Expansion

/-! ### Part 4: Universal Signed-to-Positive Lift & Zero-Gap Equivalence Theorems -/

section UniversalLiftTheorems

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **HEADLINE THEOREM 2 — General Signed-to-Positive DAG Lift (`signed_dag_twin_to_positive_general`):**
On **ANY** finite Markovian DAG `G`, for **ANY** premise family `𝒟` and **ANY** target `(X_T, Y_T)`
with `P_T := univ \ Y_T` satisfying `CarrierValid G X_T P_T P_T` (no `CarrierClean` needed on the
target!): if there exists a signed real-tensor twin `(T₁, T₂ : SignedDAGModel G I)` agreeing on
every nonempty `CarrierValid` sub-contraction of every premise `p ∈ 𝒟` and disagreeing on `(X_T, Y_T)`,
then **`¬ PGIdentifiable G 𝒟 X_T Y_T`**! -/
theorem signed_dag_twin_to_positive_general
    {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    {I : ObsDomain V} (T₁ T₂ : SignedDAGModel G I)
    (hPrem : ∀ p ∈ 𝒟, ∀ A, A.Nonempty → CarrierValid G p.1 (Finset.univ \ p.2) A →
      ∀ o, T₁.QXY (p.1 ∩ A) (Finset.univ \ A) o = T₂.QXY (p.1 ∩ A) (Finset.univ \ A) o)
    (hTarg : ∃ o₀, T₁.QXY X_T Y_T o₀ ≠ T₂.QXY X_T Y_T o₀) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  obtain ⟨o₀, hneT⟩ := hTarg
  set P_T : Finset V := Finset.univ \ Y_T
  -- Choose uniform positive base scaling `ε₀ v` strictly below `1 / domCard` for both `T₁` and `T₂`!
  let Mv : V → ℝ := fun v => (∑ x : ObsAssign I, (|T₁.f v x| + |T₂.f v x|)) + 1
  have hMv_pos : ∀ v, 0 < Mv v := fun v => by
    have hnn : 0 ≤ ∑ x : ObsAssign I, (|T₁.f v x| + |T₂.f v x|) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    dsimp only [Mv]; linarith
  let ε₀ : V → ℝ := fun v => 1 / (2 * domCard G I v * Mv v)
  have hε₀_pos : ∀ v, 0 < ε₀ v := fun v => by
    have := domCard_pos G I v
    have := hMv_pos v
    dsimp only [ε₀]; positivity
  have hbound₀ : ∀ v x, |ε₀ v * T₁.f v x| < 1 / domCard G I v ∧ |ε₀ v * T₂.f v x| < 1 / domCard G I v := by
    intro v x
    have hcpos := domCard_pos G I v
    have hMvpos := hMv_pos v
    have hεpos := hε₀_pos v
    have hsum1 : |T₁.f v x| < Mv v := by
      have hle : |T₁.f v x| ≤ ∑ y : ObsAssign I, (|T₁.f v y| + |T₂.f v y|) :=
        le_trans (le_add_of_nonneg_right (abs_nonneg _))
          (Finset.single_le_sum (f := fun y => |T₁.f v y| + |T₂.f v y|)
            (fun _ _ => by positivity) (Finset.mem_univ x))
      dsimp only [Mv]; linarith
    have hsum2 : |T₂.f v x| < Mv v := by
      have hle : |T₂.f v x| ≤ ∑ y : ObsAssign I, (|T₁.f v y| + |T₂.f v y|) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _))
          (Finset.single_le_sum (f := fun y => |T₁.f v y| + |T₂.f v y|)
            (fun _ _ => by positivity) (Finset.mem_univ x))
      dsimp only [Mv]; linarith
    constructor
    · rw [abs_mul, abs_of_pos hεpos]
      calc ε₀ v * |T₁.f v x| < ε₀ v * Mv v := mul_lt_mul_of_pos_left hsum1 hεpos
        _ = 1 / (2 * domCard G I v) := by dsimp only [ε₀]; field_simp
        _ < 1 / domCard G I v := by
          have : 1 / (2 * domCard G I v) = (1 / 2) * (1 / domCard G I v) := by ring
          rw [this]; linarith [one_div_pos.mpr hcpos]
    · rw [abs_mul, abs_of_pos hεpos]
      calc ε₀ v * |T₂.f v x| < ε₀ v * Mv v := mul_lt_mul_of_pos_left hsum2 hεpos
        _ = 1 / (2 * domCard G I v) := by dsimp only [ε₀]; field_simp
        _ < 1 / domCard G I v := by
          have : 1 / (2 * domCard G I v) = (1 / 2) * (1 / domCard G I v) := by ring
          rw [this]; linarith [one_div_pos.mpr hcpos]
  -- Construct the polynomial in `t ∈ (0, 1)` for `M₁(t).QXY X_T Y_T (mkZeroBits o₀) - M₂(t).QXY ...`!
  let validT : Finset (Finset V) := P_T.powerset.filter (CarrierValid G X_T P_T)
  let coefA : Finset V → ℝ := fun A =>
    carrierCoeff G I ε₀ X_T P_T A *
      (T₁.QXY (X_T ∩ A) (Finset.univ \ A) o₀ - T₂.QXY (X_T ∩ A) (Finset.univ \ A) o₀)
  let poly : Polynomial ℝ :=
    ∑ A ∈ validT, Polynomial.C (coefA A) * Polynomial.X ^ A.card
  have hsum_coeff : ∀ (s : Finset (Finset V)) (g : Finset V → Polynomial ℝ) (n : ℕ),
      (∑ A ∈ s, g A).coeff n = ∑ A ∈ s, (g A).coeff n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  have hsum_eval : ∀ (s : Finset (Finset V)) (g : Finset V → Polynomial ℝ) (x : ℝ),
      (∑ A ∈ s, g A).eval x = ∑ A ∈ s, (g A).eval x := by
    intro s g x
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
  have hpoly_ne : poly ≠ 0 := by
    intro hzero
    have hcoeff0 : poly.coeff P_T.card = 0 := by rw [hzero]; simp
    have hcoeff_val : poly.coeff P_T.card = coefA P_T := by
      dsimp only [poly]
      rw [hsum_coeff]
      rw [Finset.sum_eq_single P_T]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro A hA hAne
        have hAP : A ⊆ P_T := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
        have hcard_ne : A.card ≠ P_T.card := fun hc =>
          hAne (Finset.eq_of_subset_of_card_le hAP (le_of_eq hc.symm))
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hcard_ne.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset_self P_T, hValidT⟩) hnot
    rw [hcoeff_val] at hcoeff0
    have hcpos : 0 < carrierCoeff G I ε₀ X_T P_T P_T := carrierCoeff_pos G I hε₀_pos X_T P_T P_T
    have hdiff_ne : T₁.QXY (X_T ∩ P_T) (Finset.univ \ P_T) o₀ -
        T₂.QXY (X_T ∩ P_T) (Finset.univ \ P_T) o₀ ≠ 0 := by
      rw [T₁.QXY_inter_sdiff X_T Y_T o₀, T₂.QXY_inter_sdiff X_T Y_T o₀]
      exact sub_ne_zero.mpr hneT
    exact mul_ne_zero (ne_of_gt hcpos) hdiff_ne hcoeff0
  -- Pick `t ∈ (0, 1)` where `poly.eval t ≠ 0`!
  have hinf : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hfin : (poly.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, htIoo, htNotRoot⟩ := (hinf.sdiff hfin).nonempty
  have ht_pos : 0 < t := htIoo.1
  have ht_lt : t < 1 := htIoo.2
  have hpeval : poly.eval t ≠ 0 := by
    intro h0
    apply htNotRoot
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
    exact h0
  -- Build the strictly positive twin models at scaling `t * ε₀`!
  let ε : V → ℝ := fun v => t * ε₀ v
  have hb1 : ∀ v x, |ε v * T₁.f v x| < 1 / domCard G I v := fun v x => by
    have h1 := (hbound₀ v x).1
    have hrw : |ε v * T₁.f v x| = t * |ε₀ v * T₁.f v x| := by
      dsimp only [ε]; rw [mul_assoc, abs_mul, abs_of_pos ht_pos]
    rw [hrw]
    calc t * |ε₀ v * T₁.f v x| ≤ 1 * |ε₀ v * T₁.f v x| :=
          mul_le_mul_of_nonneg_right (le_of_lt ht_lt) (abs_nonneg _)
      _ = |ε₀ v * T₁.f v x| := one_mul _
      _ < 1 / domCard G I v := h1
  have hb2 : ∀ v x, |ε v * T₂.f v x| < 1 / domCard G I v := fun v x => by
    have h2 := (hbound₀ v x).2
    have hrw : |ε v * T₂.f v x| = t * |ε₀ v * T₂.f v x| := by
      dsimp only [ε]; rw [mul_assoc, abs_mul, abs_of_pos ht_pos]
    rw [hrw]
    calc t * |ε₀ v * T₂.f v x| ≤ 1 * |ε₀ v * T₂.f v x| :=
          mul_le_mul_of_nonneg_right (le_of_lt ht_lt) (abs_nonneg _)
      _ = |ε₀ v * T₂.f v x| := one_mul _
      _ < 1 / domCard G I v := h2
  let M₁ := walshDAGModel G I ε T₁ hb1
  let M₂ := walshDAGModel G I ε T₂ hb2
  have hpos₁ : M₁.IsPositive := walshDAGModel_isPositive G I ε T₁ hb1
  have hpos₂ : M₂.IsPositive := walshDAGModel_isPositive G I ε T₂ hb2
  have heqPrem : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    rw [walshDAGModel_QXY_expand, walshDAGModel_QXY_expand]
    apply Finset.sum_congr rfl; intro A hA
    have hvalA : CarrierValid G p.1 (Finset.univ \ p.2) A := (Finset.mem_filter.mp hA).2
    by_cases hAne : A.Nonempty
    · rw [hPrem p hp A hAne hvalA (projPayload obs)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]
      simp only [Finset.inter_empty, Finset.sdiff_empty, SignedDAGModel.QXY_empty_univ]
  intro hid
  have hTargEq := hid (liftDom G I) M₁ M₂ hpos₁ hpos₂ heqPrem (mkZeroBits o₀)
  have hdiff : M₁.QXY X_T Y_T (mkZeroBits o₀) - M₂.QXY X_T Y_T (mkZeroBits o₀) = poly.eval t := by
    rw [walshDAGModel_QXY_expand, walshDAGModel_QXY_expand, ← Finset.sum_sub_distrib]
    dsimp only [poly, validT]
    rw [hsum_eval]
    apply Finset.sum_congr rfl; intro A _
    have hproj : projPayload (mkZeroBits (G := G) o₀) = o₀ := rfl
    rw [hproj, extChar_mkZeroBits, mul_one, carrierCoeff_scale]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, coefA]
    ring
  exact hpeval (by linarith)

/-- **HEADLINE THEOREM 3 — Clean `CarrierClean` Signed-to-Positive Lift (`signed_dag_twin_to_positive`):**
For ANY finite Markovian DAG `G`, ANY premise family `𝒟` of `CarrierClean` queries, and ANY target
`(X_T, Y_T)` satisfying `CarrierValid G X_T (univ \ Y_T) (univ \ Y_T)`:
ANY unconstrained signed real-tensor twin `(T₁, T₂)` on `G` lifts directly to `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem signed_dag_twin_to_positive
    {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean G p.1 (Finset.univ \ p.2))
    {I : ObsDomain V} (T₁ T₂ : SignedDAGModel G I)
    (hPrem : ∀ p ∈ 𝒟, ∀ o, T₁.QXY p.1 p.2 o = T₂.QXY p.1 p.2 o)
    (hTarg : ∃ o₀, T₁.QXY X_T Y_T o₀ ≠ T₂.QXY X_T Y_T o₀) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  refine signed_dag_twin_to_positive_general hValidT T₁ T₂ ?_ hTarg
  intro p hp A hAne hvalA o
  rcases hClean p hp A hvalA with rfl | rfl
  · exact absurd hAne (by simp)
  · rw [T₁.QXY_inter_sdiff, T₂.QXY_inter_sdiff]
    exact hPrem p hp o

/-- **HEADLINE THEOREM 4 — Zero Positivity/Stochasticity Gap on ALL Carrier-Clean Markovian DAGs
(`dag_PGIdentifiable_iff_signedDAGIdentifiable`):**
Whenever every premise `p ∈ 𝒟` is `CarrierClean` and the target satisfies `CarrierValid G X_T P_T P_T`,
strict positivity and stochastic normalization give **ZERO** additional identifiability power:
`PGIdentifiable G 𝒟 X_T Y_T ↔ SignedDAGIdentifiable G 𝒟 X_T Y_T`! -/
theorem dag_PGIdentifiable_iff_signedDAGIdentifiable
    {G : SemiMarkovianGraph V Empty}
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean G p.1 (Finset.univ \ p.2)) :
    PGIdentifiable G 𝒟 X_T Y_T ↔ SignedDAGIdentifiable G 𝒟 X_T Y_T := by
  constructor
  · intro hid I T₁ T₂ hPrem o
    by_contra hne
    exact signed_dag_twin_to_positive hValidT hClean T₁ T₂ hPrem ⟨o, hne⟩ hid
  · exact signedDAGIdentifiable_imp_PGIdentifiable

end UniversalLiftTheorems

/-! ### Part 5: Formal `CycleTraceID ↪ PGIdentifiable` Bridge for ALL `L ≥ 3` -/

section CycleTraceBridge

/-- Directed edge predicate of the `(L + 1)`-node `L`-cycle Markovian DAG `cycleDAG L`:
`0 → 1 → ⋯ → L` and `0 → L`. -/
def cycleDir (L : ℕ) (u v : Fin (L + 1)) : Prop :=
  v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val = L)

instance (L : ℕ) : DecidableRel (cycleDir L) := fun u v =>
  inferInstanceAs (Decidable (v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val = L)))

private lemma cycleDir_lt {L : ℕ} (hL : 1 ≤ L) {u v : Fin (L + 1)} (h : cycleDir L u v) :
    u.val < v.val := by
  rcases h with h1 | ⟨h0, hL'⟩ <;> omega

private lemma cycleDir_acyclic {L : ℕ} (hL : 1 ≤ L) :
    ∀ v : Fin (L + 1), ¬ Relation.TransGen (cycleDir L) v v := by
  intro v h
  have hlt : ∀ a b : Fin (L + 1), Relation.TransGen (cycleDir L) a b → a.val < b.val := by
    intro a b hp
    induction hp with
    | single hab => exact cycleDir_lt hL hab
    | tail _ hab ih => exact lt_trans ih (cycleDir_lt hL hab)
  exact lt_irrefl _ (hlt v v h)

/-- The `(L + 1)`-node `L`-cycle Markovian DAG `cycleDAG L` (`0 → 1 → ⋯ → L`, `0 → L`).
Specializes to `G6_Cycle5` at `L = 5` and `G7_Cycle6` at `L = 6`! -/
def cycleDAG (L : ℕ) (hL : 1 ≤ L) : SemiMarkovianGraph (Fin (L + 1)) Empty where
  dir := cycleDir L
  decDir := inferInstance
  acyclic := cycleDir_acyclic hL
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- Sink vertex `L : Fin (L + 1)` of `cycleDAG L`. -/
def cycleSink (L : ℕ) : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩

/-- Canonical partial-scope query `(X, Y)` on `cycleDAG L` encoding the contiguous matrix arc
`M_i * M_{i+1} * ⋯ * M_{j-1}` (mod `L`) for `i ≠ j` in `Fin L`:
- If `i < j`: `P = {i+1, ..., j}`, `X = {j}`.
- If `j = 0 < i`: `P = {i+1, ..., L}`, `X = {L}`.
- If `0 < j < i`: `P = {i+1, ..., L, 0, 1, ..., j}`, `X = {j, L}`. -/
def cycleArcP (L : ℕ) (i j : Fin L) : Finset (Fin (L + 1)) :=
  if i.val < j.val then
    Finset.univ.filter (fun v : Fin (L + 1) => i.val < v.val ∧ v.val ≤ j.val)
  else if j.val = 0 then
    Finset.univ.filter (fun v : Fin (L + 1) => i.val < v.val)
  else
    Finset.univ.filter (fun v : Fin (L + 1) => i.val < v.val ∨ v.val ≤ j.val)

def cycleArcX (L : ℕ) (i j : Fin L) : Finset (Fin (L + 1)) :=
  if i.val < j.val then {⟨j.val, Nat.lt_succ_of_lt j.2⟩}
  else if j.val = 0 then {cycleSink L}
  else {⟨j.val, Nat.lt_succ_of_lt j.2⟩, cycleSink L}

def cycleArcQuery (L : ℕ) (i j : Fin L) : Finset (Fin (L + 1)) × Finset (Fin (L + 1)) :=
  (cycleArcX L i j, Finset.univ \ cycleArcP L i j)

/-- Target `({L}, ∅)` on `cycleDAG L` always satisfies `CarrierValid`! -/
theorem cycleDAG_target_carrierValid (L : ℕ) (hL : 1 ≤ L) :
    CarrierValid (cycleDAG L hL) {cycleSink L} (Finset.univ \ ∅) (Finset.univ \ ∅) := by
  refine ⟨Finset.Subset.rfl, ?_, ?_⟩
  · intro w hw hch _
    have hwne : w ≠ cycleSink L := by
      intro h; exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_singleton.mpr h)
    have hlt : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hwne (Fin.ext h))
    let w1 : Fin (L + 1) := ⟨w.val + 1, Nat.succ_lt_succ hlt⟩
    have hmem : w1 ∈ (cycleDAG L hL).ch w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    rw [hch] at hmem
    exact Finset.notMem_empty _ hmem
  · intro w _ c _
    simp

/-- Every contiguous arc query `cycleArcQuery L i j` (`i ≠ j`) on `cycleDAG L` is `CarrierClean`! -/
theorem cycleDAG_arc_carrierClean (L : ℕ) (hL : 2 ≤ L) (i j : Fin L) (hij : i ≠ j) :
    CarrierClean (cycleDAG L (by omega)) (cycleArcX L i j) (Finset.univ \ (Finset.univ \ cycleArcP L i j)) := by
  have hPP : Finset.univ \ (Finset.univ \ cycleArcP L i j) = cycleArcP L i j := by ext v; simp
  rw [hPP]
  intro A ⟨hAP, _, hedge⟩
  have hiL : i.val < L := i.2
  have hjL : j.val < L := j.2
  -- Helper: chain propagation `a ∈ A ↔ b ∈ A` along consecutive vertices in `P \ X`.
  have hstep : ∀ (v : Fin (L + 1)) (hv : v.val < L), v ∈ cycleArcP L i j \ cycleArcX L i j →
      (v ∈ A ↔ ⟨v.val + 1, Nat.succ_lt_succ hv⟩ ∈ A) := fun v hv hvS =>
    hedge v hvS ⟨v.val + 1, Nat.succ_lt_succ hv⟩ (Or.inl rfl)
  -- Helper: interval induction `a ≤ b` inside `P \ X` (except possibly `b`) implies `a ∈ A ↔ b ∈ A`.
  have hchain : ∀ (a b : ℕ) (hb : b ≤ L) (hab : a ≤ b),
      (∀ (k : ℕ) (_hk1 : a ≤ k) (_hk2 : k < b), (⟨k, by omega⟩ : Fin (L + 1)) ∈ cycleArcP L i j \ cycleArcX L i j) →
      ((⟨a, by omega⟩ : Fin (L + 1)) ∈ A ↔ (⟨b, by omega⟩ : Fin (L + 1)) ∈ A) := by
    intro a b hb hab hmem
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Iff.rfl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact Iff.rfl
      · have hab' : a ≤ b := by omega
        have hbL : b < L := by omega
        have h1 := ih (by omega) hab' (fun k hk1 hk2 => hmem k hk1 (by omega))
        have h2 := hstep ⟨b, by omega⟩ hbL (hmem b hab' (by omega))
        exact h1.trans h2
  -- Split into the 3 cases of `cycleArcP` / `cycleArcX`!
  by_cases hlt : i.val < j.val
  · -- Case 1: `i < j`, `P = (i, j]`, `X = {j}`. Every `v ∈ P` connects to `j`!
    have hall : ∀ v ∈ cycleArcP L i j, v ∈ A ↔ (⟨j.val, Nat.lt_succ_of_lt j.2⟩ : Fin (L + 1)) ∈ A := by
      intro v hv
      simp only [cycleArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have h := hchain v.val j.val (le_of_lt j.2) hv.2 (fun k hk1 hk2 => by
        simp only [Finset.mem_sdiff, cycleArcP, cycleArcX, hlt, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨⟨by omega, by omega⟩, by omega⟩)
      exact h
    by_cases hjA : (⟨j.val, Nat.lt_succ_of_lt j.2⟩ : Fin (L + 1)) ∈ A
    · right; exact Finset.Subset.antisymm hAP (fun v hv => (hall v hv).mpr hjA)
    · left; exact Finset.eq_empty_iff_forall_notMem.mpr (fun v hvA => hjA ((hall v (hAP hvA)).mp hvA))
  · by_cases hj0 : j.val = 0
    · -- Case 2: `j = 0 < i`, `P = (i, L]`, `X = {L}`. Every `v ∈ P` connects to `L`!
      have hall : ∀ v ∈ cycleArcP L i j, v ∈ A ↔ cycleSink L ∈ A := by
        intro v hv
        simp only [cycleArcP, hj0, Nat.not_lt_zero, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have h := hchain v.val L le_rfl (Nat.lt_succ_iff.mp v.2) (fun k hk1 hk2 => by
          simp only [Finset.mem_sdiff, cycleArcP, cycleArcX, hj0, Nat.not_lt_zero, ↓reduceIte, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_singleton, cycleSink, Fin.ext_iff]
          exact ⟨by omega, by omega⟩)
        exact h
      by_cases hLA : cycleSink L ∈ A
      · right; exact Finset.Subset.antisymm hAP (fun v hv => (hall v hv).mpr hLA)
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr (fun v hvA => hLA ((hall v (hAP hvA)).mp hvA))
    · -- Case 3: `0 < j < i`, `P = (i, L] ∪ [0, j]`, `X = {j, L}`.
      -- Both `0 → L` (edge `0 → L`!) and `0 → 1 → ⋯ → j` and `(i+1) → ⋯ → L` connect ALL of `P` to `L`!
      have h0S : (⟨0, by omega⟩ : Fin (L + 1)) ∈ cycleArcP L i j \ cycleArcX L i j := by
        simp only [Finset.mem_sdiff, cycleArcP, cycleArcX, hlt, hj0, ↓reduceIte, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, cycleSink, Fin.ext_iff]
        refine ⟨Or.inr (Nat.zero_le _), ?_⟩
        rintro (h1 | h2) <;> omega
      have h0L : (⟨0, by omega⟩ : Fin (L + 1)) ∈ A ↔ cycleSink L ∈ A :=
        hedge ⟨0, by omega⟩ h0S (cycleSink L) (Or.inr ⟨rfl, rfl⟩)
      have hall : ∀ v ∈ cycleArcP L i j, v ∈ A ↔ cycleSink L ∈ A := by
        intro v hv
        simp only [cycleArcP, hlt, hj0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with hvHi | hvLo
        · exact hchain v.val L le_rfl (Nat.lt_succ_iff.mp v.2) (fun k hk1 hk2 => by
            simp only [Finset.mem_sdiff, cycleArcP, cycleArcX, hlt, hj0, ↓reduceIte, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, cycleSink, Fin.ext_iff]
            have hji : j.val < i.val := by
              have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              omega
            refine ⟨Or.inl (by omega), ?_⟩
            rintro (h1 | h2) <;> omega)
        · have h0v : (⟨0, by omega⟩ : Fin (L + 1)) ∈ A ↔ v ∈ A :=
            hchain 0 v.val (by omega) (Nat.zero_le _) (fun k hk1 hk2 => by
              simp only [Finset.mem_sdiff, cycleArcP, cycleArcX, hlt, hj0, ↓reduceIte, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, cycleSink, Fin.ext_iff]
              refine ⟨Or.inr (by omega), ?_⟩
              rintro (h1 | h2) <;> omega)
          exact h0v.symm.trans h0L
      by_cases hLA : cycleSink L ∈ A
      · right; exact Finset.Subset.antisymm hAP (fun v hv => (hall v hv).mpr hLA)
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr (fun v hvA => hLA ((hall v (hAP hvA)).mp hvA))

/-- Cyclic matrix product along the `L`-cycle from vertex `i` for `steps` edges. -/
noncomputable def cycleWalkProd {L : ℕ} (hL : 1 ≤ L)
    {D : Fin L → Type} [∀ r, Fintype (D r)] [∀ r, DecidableEq (D r)]
    (M : ∀ r : Fin L, Matrix (D r) (D ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ℝ) :
    ∀ (i : Fin L) (steps : ℕ),
      Matrix (D i) (D ⟨(i.val + steps) % L, Nat.mod_lt _ (by omega)⟩) ℝ
  | i, 0 =>
    let eq : (⟨(i.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i :=
      Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
    Matrix.of fun r c => if r = cast (congrArg D eq) c then 1 else 0
  | i, steps + 1 =>
    let next : Fin L := ⟨(i.val + steps) % L, Nat.mod_lt _ (by omega)⟩
    have hmod : (next.val + 1) % L = (i.val + (steps + 1)) % L := by
      dsimp only [next]
      rw [Nat.mod_add_mod, Nat.add_assoc]
    let eq : (⟨(next.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        (⟨(i.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) :=
      Fin.ext hmod
    Matrix.of fun r c => (cycleWalkProd hL M i steps * M next) r (cast (congrArg D eq.symm) c)

/-- Number of edges in the forward cyclic arc from `i` to `j` on `Fin L`. -/
def cycleArcLen {L : ℕ} (i j : Fin L) : ℕ :=
  if i.val < j.val then j.val - i.val else L - i.val + j.val

/-- Embed ANY `L`-cycle matrix tuple `M : ∀ r : Fin L, Matrix (D r) (D (r+1)) ℝ` into a
`SignedDAGModel (cycleDAG L hL)`! -/
noncomputable def cycleToSignedDAG {L : ℕ} (hL : 2 ≤ L)
    {D : Fin L → Type} [∀ r, Fintype (D r)] [∀ r, DecidableEq (D r)] [∀ r, Nonempty (D r)]
    (M : ∀ r : Fin L, Matrix (D r) (D ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) ℝ) :
    SignedDAGModel (cycleDAG L (by omega))
      { Dom := fun v => if h : v.val < L then D ⟨v.val, h⟩ else Unit
        fin := fun v => by split_ifs <;> infer_instance
        dec := fun v => by split_ifs <;> infer_instance
        nonempty := fun v => by split_ifs <;> infer_instance } where
  f v o :=
    if hv0 : v.val = 0 then 1
    else if hvL : v.val < L then
      let r : Fin L := ⟨v.val - 1, by omega⟩
      let h1 : r.val < L := r.2
      let h2 : (r.val + 1) % L = v.val := by
        dsimp only [r]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ v.val), Nat.mod_eq_of_lt hvL]
      let hv_eq : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨v.val, hvL⟩ :=
        Fin.ext h2
      let x_prev : D r := cast (dif_pos h1) (o ⟨r.val, by omega⟩)
      let x_cur : D ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
        cast (congrArg D hv_eq.symm) (cast (dif_pos hvL) (o v))
      M r x_prev x_cur
    else
      -- Sink `v = L` encodes the closing matrix `M_{L - 1} : Matrix (D (L - 1)) (D 0) ℝ`!
      let r : Fin L := ⟨L - 1, by omega⟩
      let h1 : r.val < L := r.2
      let h0 : (0 : ℕ) < L := by omega
      let h2 : (r.val + 1) % L = 0 := by
        dsimp only [r]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
      let h0_eq : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, h0⟩ :=
        Fin.ext h2
      let x_prev : D r := cast (dif_pos h1) (o ⟨L - 1, by omega⟩)
      let x_zero : D ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ :=
        cast (congrArg D h0_eq.symm) (cast (dif_pos h0) (o ⟨0, by omega⟩))
      M r x_prev x_zero
  f_local v o₁ o₂ hv hpa := by
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceDIte]
    · by_cases hvL : v.val < L
      · simp only [hv0, hvL, ↓reduceDIte]
        have hdir : (cycleDAG L (by omega)).dir ⟨v.val - 1, by omega⟩ v :=
          Or.inl (by dsimp only; omega)
        have hprev := hpa ⟨v.val - 1, by omega⟩ hdir
        rw [hprev, hv]
      · simp only [hv0, hvL, ↓reduceDIte]
        have hv_eq : v.val = L := by omega
        have hdir1 : (cycleDAG L (by omega)).dir ⟨L - 1, by omega⟩ v :=
          Or.inl (by dsimp only; omega)
        have hdir0 : (cycleDAG L (by omega)).dir ⟨0, by omega⟩ v :=
          Or.inr ⟨rfl, hv_eq⟩
        rw [hpa ⟨L - 1, by omega⟩ hdir1, hpa ⟨0, by omega⟩ hdir0]

/-- **HEADLINE THEOREM 5 — Formal `CycleTraceID ↪ PGIdentifiable` One-Line Bridge
(`cycle_signed_twin_to_not_PGIdentifiable`):**
For EVERY `L ≥ 2` and EVERY arc set `𝒜 ⊆ Fin L × Fin L` (`∀ (i, j) ∈ 𝒜, i ≠ j`), ANY signed
real-matrix twin on `cycleDAG L` (agreeing on all arcs in `𝒜` and disagreeing on the target)
lifts directly to `¬ PGIdentifiable (cycleDAG L) (𝒜.image ...) {cycleSink L} ∅`! -/
theorem cycle_signed_twin_to_not_PGIdentifiable
    (L : ℕ) (hL : 2 ≤ L)
    (𝒜 : Finset (Fin L × Fin L)) (h𝒜 : ∀ p ∈ 𝒜, p.1 ≠ p.2)
    {I : ObsDomain (Fin (L + 1))}
    (T₁ T₂ : SignedDAGModel (cycleDAG L (by omega)) I)
    (hPrem : ∀ p ∈ 𝒜, ∀ o,
      T₁.QXY (cycleArcQuery L p.1 p.2).1 (cycleArcQuery L p.1 p.2).2 o =
      T₂.QXY (cycleArcQuery L p.1 p.2).1 (cycleArcQuery L p.1 p.2).2 o)
    (hTarg : ∃ o₀, T₁.QXY {cycleSink L} ∅ o₀ ≠ T₂.QXY {cycleSink L} ∅ o₀) :
    ¬ PGIdentifiable (cycleDAG L (by omega))
      (𝒜.image (fun p => cycleArcQuery L p.1 p.2)) {cycleSink L} ∅ := by
  refine signed_dag_twin_to_positive
    (cycleDAG_target_carrierValid L (by omega))
    (fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact cycleDAG_arc_carrierClean L hL p.1 p.2 (h𝒜 p hp))
    T₁ T₂
    (fun q hq o => by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact hPrem p hp o)
    hTarg

end CycleTraceBridge

end TCUniversalWalshLift
end Causality
