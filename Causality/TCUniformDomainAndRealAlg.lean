import Causality.TCInfiniteHierarchy

/-!
# State-Splitting 1D Uniform-Domain Collapse, Oracle-Free Rational Counterexamples, & Real Positivstellensatz Soundness (`TCUniformDomainAndRealAlg`)

This module advances the general all-finite-domain causal identifiability theory in two clean,
self-contained parts (with Part 3 ready to plug in `GeneralTNGenInv` transcendence):

## Part 1: Explicit State-Splitting Domain-Monotonicity & 1D Uniform-Cardinality Collapse
For ANY semi-Markovian ADMG `G : SemiMarkovianGraph V U` and any positive cardinality tuples
`d, d' : V → ℕ` with `∀ v, d v ≤ d' v`:
1. **`splitProj d d' hd`** & **`splitWeight d d'`** & **`splitModel d d' hd hle M`**:
   Explicit constructive state-splitting surjection collapsing `{d v - 1, …, d' v - 1}` onto
   `d v - 1` and dividing `pV` uniformly by `d' v - d v + 1` on split states, keeping `pU`
   unchanged, with exact scaling identity:
   - **`splitModel_isPositive`**: preserves strict positivity `IsPositive`,
   - **`splitModel_QXY`**:
     `(splitModel d d' hd hle M).QXY X Y o' = M.QXY X Y (fun v => splitProj d d' hd v (o' v)) * ∏ v ∈ X \ Y, splitWeight d d' v (o' v)`.
2. **`PGIdentifiableFixed_anti`**:
   `(∀ v, d v ≤ d' v) → PGIdentifiableFixed G d' hd' 𝒟 X Y → PGIdentifiableFixed G d hd 𝒟 X Y`.
3. **`PGIdentifiable_iff_forall_uniform_card`**:
   `PGIdentifiable G 𝒟 X Y ↔ ∀ k : ℕ, (hk : 1 ≤ k) → PGIdentifiableFixed G (fun _ => k) (fun _ => hk) 𝒟 X Y`!
   Collapses arbitrary heterogeneous finite domains to a **single uniform domain cardinality `k ≥ 1`**,
   and the uniform sequence is monotonically antitone (`PGIdentifiable_uniform_anti`).
4. **`PGIdentifiableInst_iff_forall_uniform_checker`**:
   Simplifies the `Π₁⁰` characterization of `PGIdentifiableCode` (coded instances, see
   `TCInfiniteHierarchy.PGCode`) from enumerating all domain vectors to the pure 1D uniform sweep
   `∀ k : ℕ, pgUniformChecker T c k = true`; `pgUniformChecker_computable` shows the checker is
   `Computable₂`.
5. **`PGIdentifiable_decidable_of_uniform_cutoff`**:
   Formalizes the **Dimension-Cutoff Dichotomy**: a Mathlib-`Computable` upper bound
   `bound : PGCode → ℕ` on the minimum uniform counterexample cardinality yields
   `IsDelta01 PGIdentifiableCode` (a Mathlib-computable decider), relative to a computable
   Tarski–Seidenberg procedure `T : TSOracle`. The existence of such a `T` is not proved in
   Lean, and no computable `bound` is known.

**CORRECTION 2026-12-05.** Items 4–5 previously used the classically trivial
`IsDelta01` / `TSOracle` of `TCInfiniteHierarchy` (no computability requirement), and an arbitrary
`bound : PGInstance → ℕ`; item 5 was therefore vacuous as a decidability claim. They now use the
Mathlib-`Computable` notions on codes `PGCode`, and item 5 requires `Computable bound`.

## Part 2: Oracle-Free Computable Rational Counterexample Verifier & Real Positivstellensatz Soundness
6. **`RatParams`**, **`ratQ`**, **`ratQXY`**, **`checkRatValid : Bool`**, **`checkRatCounterexample : Bool`**:
   Executable (kernel-`decide`-able), oracle-free `ℚ`-valued positive causal model twin verifier
   ("computable" here means executable Lean code, not a Mathlib `Computable` statement).
   - **`checkRatCounterexample_not_PGIdentifiableOn`** & **`checkRatCounterexample_not_PGIdentifiable`**:
     Soundness lifting valid `ℚ`-twins via `Rat.cast : ℚ → ℝ` to strictly positive real `CausalModel`s.
   - **`chain2_ratCounterexample_verified`**: Executable `by decide` oracle-free non-ID certification!
7. **`PositivstellensatzCert`** (Krivine–Stengle 1974):
   Algebraic certificate in the two-copy polynomial ring `MvPolynomial (PVar V U D N ⊕ PVar V U D N) ℝ`
   witnessing `M(qPoly > 0) * Δ^(2 * pow) + ∑ S_t^2 * ∏ h_j = ∑ C_i * g_i` (with normalization,
   locality, and premise-agreement ideal generators, non-negativity preordering cone, and strict
   positivity multiplicative monoid):
   - **`PositivstellensatzCert.sound_polySentence`**
   - **`PositivstellensatzCert.sound`** (fixed-domain `PGIdentifiableOn`)
   - **`PositivstellensatzCert.sound_all_domains`** (all-domain `PGIdentifiable` via Part 1!)
   - **`PositivstellensatzCert.of_premise`** (explicit non-vacuity witness).
-/

set_option autoImplicit false

open scoped BigOperators

namespace Causality
namespace TCUniformDomainAndRealAlg

open CausalModel GeneralizedQ PartialScope FixedDomain FixedDomainGeneral
open TCBoxShiftGeneral TCInfiniteHierarchy

/-! ## Part 1: Explicit State-Splitting Domain-Monotonicity & 1D Uniform-Cardinality Collapse -/

section UniformDomainCollapse

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Fixed-domain identifiability on the canonical domain `finDomain d hd`. -/
def PGIdentifiableFixed (G : SemiMarkovianGraph V U) (d : V → ℕ) (hd : ∀ v, 1 ≤ d v)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  PGIdentifiableOn G (finDomain d hd) 𝒟 X Y

/-- Uniform finite observed domain `v ↦ Fin k` for `1 ≤ k`. -/
def uniformDomain (V : Type) (k : ℕ) (hk : 1 ≤ k) : ObsDomain V :=
  finDomain (fun _ => k) (fun _ => hk)

/-- Explicit state-splitting surjection `Fin (d' v) → Fin (d v)` collapsing
`{d v - 1, …, d' v - 1}` onto `d v - 1` and acting as the identity on `{0, …, d v - 2}`. -/
def splitProj (d d' : V → ℕ) (hd : ∀ v, 1 ≤ d v) (v : V) (x : Fin (d' v)) : Fin (d v) :=
  if h : x.val < d v - 1 then ⟨x.val, by have := hd v; omega⟩
  else ⟨d v - 1, by have := hd v; omega⟩

/-- Explicit model-independent fibre weight of state-splitting:
`1` on unsplit states `x < d v - 1`, and `1 / (d' v - d v + 1)` on the split states `x ≥ d v - 1`. -/
noncomputable def splitWeight (d d' : V → ℕ) (v : V) (x : Fin (d' v)) : ℝ :=
  if x.val < d v - 1 then 1 else 1 / ((d' v - d v + 1 : ℕ) : ℝ)

omit [Fintype V] [DecidableEq V] in
lemma splitWeight_pos {d d' : V → ℕ} (v : V) (x : Fin (d' v)) :
    0 < splitWeight d d' v x := by
  unfold splitWeight
  split_ifs
  · exact one_pos
  · have hpos : (0 : ℝ) < ((d' v - d v + 1 : ℕ) : ℝ) := by
      have : 0 < d' v - d v + 1 := Nat.succ_pos _
      exact_mod_cast this
    exact div_pos one_pos hpos

omit [Fintype V] [DecidableEq V] in
lemma splitProj_surjective (d d' : V → ℕ) (hd : ∀ v, 1 ≤ d v) (hle : ∀ v, d v ≤ d' v) (v : V) :
    Function.Surjective (splitProj d d' hd v) := by
  intro a
  refine ⟨⟨a.val, lt_of_lt_of_le a.isLt (hle v)⟩, ?_⟩
  unfold splitProj
  by_cases h : a.val < d v - 1
  · simp [h]
  · simp only [h, ↓reduceDIte]
    apply Fin.ext
    dsimp only
    have ha := a.isLt
    have hdv := hd v
    omega

omit [Fintype V] [DecidableEq V] in
private lemma fib_splitProj (d d' : V → ℕ) (hd : ∀ v, 1 ≤ d v) (hle : ∀ v, d v ≤ d' v)
    (v : V) (x : Fin (d' v)) :
    FixedDomainGeneral.fib (D := finDomain d hd) (D' := finDomain d' (fun w => le_trans (hd w) (hle w)))
      (splitProj d d' hd) v (splitProj d d' hd v x) =
      if x.val < d v - 1 then 1 else d' v - d v + 1 := by
  unfold FixedDomainGeneral.fib
  change (Finset.univ.filter
    (fun y : Fin (d' v) => splitProj d d' hd v y = splitProj d d' hd v x)).card = _
  by_cases hx : x.val < d v - 1
  · simp only [hx, ↓reduceIte]
    have hfilt : (Finset.univ.filter
        (fun y : Fin (d' v) => splitProj d d' hd v y = splitProj d d' hd v x)) = {x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro heq
        unfold splitProj at heq
        simp only [hx, ↓reduceDIte] at heq
        by_cases hy : y.val < d v - 1
        · simp only [hy, ↓reduceDIte] at heq
          exact Fin.ext (congrArg (Fin.val (n := d v)) heq)
        · simp only [hy, ↓reduceDIte] at heq
          have hval := congrArg (Fin.val (n := d v)) heq
          dsimp only at hval
          omega
      · intro h; subst h; rfl
    rw [hfilt, Finset.card_singleton]
  · simp only [hx, ↓reduceIte]
    have hfilt : (Finset.univ.filter
        (fun y : Fin (d' v) => splitProj d d' hd v y = splitProj d d' hd v x)) =
        Finset.univ.filter (fun y : Fin (d' v) => d v - 1 ≤ y.val) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold splitProj
      simp only [hx, ↓reduceDIte]
      constructor
      · intro heq
        by_cases hy : y.val < d v - 1
        · simp only [hy, ↓reduceDIte] at heq
          have hval := congrArg (Fin.val (n := d v)) heq
          dsimp only at hval
          omega
        · omega
      · intro hge
        have hy : ¬ y.val < d v - 1 := by omega
        simp [hy]
    rw [hfilt]
    have hbij : (Finset.univ.filter (fun y : Fin (d' v) => d v - 1 ≤ y.val)).card =
        (Finset.univ : Finset (Fin (d' v - d v + 1))).card := by
      refine Finset.card_bij
        (fun y hy => ⟨y.val - (d v - 1), by
          have := (Finset.mem_filter.mp hy).2
          have := y.isLt
          have := hd v
          have := hle v
          omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ ha₁ a₂ ha₂ h
        have h1 := (Finset.mem_filter.mp ha₁).2
        have h2 := (Finset.mem_filter.mp ha₂).2
        have hval := congrArg (Fin.val (n := d' v - d v + 1)) h
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro b _
        have hdv := hd v
        have hlev := hle v
        have hblt := b.isLt
        refine ⟨⟨b.val + (d v - 1), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        apply Fin.ext; dsimp only; omega
    rw [hbij, Finset.card_univ, Fintype.card_fin]

omit [Fintype V] [DecidableEq V] in
private lemma wt_splitProj_eq (d d' : V → ℕ) (hd : ∀ v, 1 ≤ d v) (hle : ∀ v, d v ≤ d' v)
    (v : V) (x : Fin (d' v)) :
    FixedDomainGeneral.wt (D := finDomain d hd) (D' := finDomain d' (fun w => le_trans (hd w) (hle w)))
      (splitProj d d' hd) v x = splitWeight d d' v x := by
  unfold FixedDomainGeneral.wt splitWeight
  rw [fib_splitProj d d' hd hle v x]
  split_ifs <;> simp

/-- **Explicit State-Splitting Lift (`splitModel`):**
Lifts any `CausalModel G (finDomain d hd)` to `finDomain d' hd'` (whenever `∀ v, d v ≤ d' v`)
by splitting state `d v - 1` uniformly into `d' v - d v + 1` copies via `splitProj`. -/
noncomputable def splitModel {G : SemiMarkovianGraph V U} (d d' : V → ℕ)
    (hd : ∀ v, 1 ≤ d v) (hle : ∀ v, d v ≤ d' v)
    (M : CausalModel G (finDomain d hd)) :
    CausalModel G (finDomain d' (fun v => le_trans (hd v) (hle v))) :=
  FixedDomainGeneral.liftModel (splitProj_surjective d d' hd hle) M

theorem splitModel_isPositive {G : SemiMarkovianGraph V U} (d d' : V → ℕ)
    (hd : ∀ v, 1 ≤ d v) (hle : ∀ v, d v ≤ d' v)
    {M : CausalModel G (finDomain d hd)} (hpos : M.IsPositive) :
    (splitModel d d' hd hle M).IsPositive :=
  FixedDomainGeneral.liftModel_isPositive (splitProj_surjective d d' hd hle) hpos

/-- **Exact State-Splitting Scaling Identity (`splitModel_QXY`):**
Every partial-scope query of `splitModel M` equals the projected query of `M` times the
strictly positive, model-independent product of splitting weights over `X \ Y`! -/
theorem splitModel_QXY {G : SemiMarkovianGraph V U} (d d' : V → ℕ)
    (hd : ∀ v, 1 ≤ d v) (hle : ∀ v, d v ≤ d' v)
    (M : CausalModel G (finDomain d hd)) (X Y : Finset V)
    (o' : ObsAssign (finDomain d' (fun v => le_trans (hd v) (hle v)))) :
    (splitModel d d' hd hle M).QXY X Y o' =
      M.QXY X Y (fun v => splitProj d d' hd v (o' v)) *
        ∏ v ∈ X \ Y, splitWeight d d' v (o' v) := by
  unfold splitModel
  have h := FixedDomainGeneral.liftModel_QXY
    (G := G) (D := finDomain d hd) (D' := finDomain d' (fun v => le_trans (hd v) (hle v)))
    (π := splitProj d d' hd) (splitProj_surjective d d' hd hle) M X Y o'
  refine h.trans ?_
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  exact wt_splitProj_eq d d' hd hle v (o' v)

/-- **Fixed-Domain Antitonicity (`PGIdentifiableFixed_anti`):**
Identifiability at larger domain cardinalities `d' ≥ d` implies identifiability at `d`. -/
theorem PGIdentifiableFixed_anti {G : SemiMarkovianGraph V U}
    {d d' : V → ℕ} (hd : ∀ v, 1 ≤ d v) (hd' : ∀ v, 1 ≤ d' v) (hle : ∀ v, d v ≤ d' v)
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : PGIdentifiableFixed G d' hd' 𝒟 X Y) :
    PGIdentifiableFixed G d hd 𝒟 X Y := by
  refine PGIdentifiableOn_antitone (D := finDomain d hd) (D' := finDomain d' hd') ?_ h
  intro v
  change Fintype.card (Fin (d v)) ≤ Fintype.card (Fin (d' v))
  simpa [Fintype.card_fin] using hle v

/-- Uniform-cardinality antitonicity: identifiability at uniform size `k₂` implies identifiability
at every smaller uniform size `k₁ ≤ k₂`. -/
theorem PGIdentifiable_uniform_anti {G : SemiMarkovianGraph V U}
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hle : k₁ ≤ k₂)
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : PGIdentifiableFixed G (fun _ => k₂) (fun _ => hk₂) 𝒟 X Y) :
    PGIdentifiableFixed G (fun _ => k₁) (fun _ => hk₁) 𝒟 X Y :=
  PGIdentifiableFixed_anti (fun _ => hk₁) (fun _ => hk₂) (fun _ => hle) h

/-- **1D Uniform-Cardinality Equivalence (`PGIdentifiable_iff_forall_uniform_card`):**
General all-finite-domain partial-scope identifiability `PGIdentifiable G 𝒟 X Y` holds if and
only if it holds on every **uniform** domain `v ↦ Fin k` (`k ≥ 1`)! -/
theorem PGIdentifiable_iff_forall_uniform_card {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔
      ∀ (k : ℕ) (hk : 1 ≤ k), PGIdentifiableFixed G (fun _ => k) (fun _ => hk) 𝒟 X Y := by
  rw [PGIdentifiable_iff_forall_fin_PGIdentifiableOn]
  constructor
  · intro hall k hk
    exact hall (fun _ => k) (fun _ => hk)
  · intro hunif d hd
    let k : ℕ := max 1 (Finset.univ.sup d)
    have hk : 1 ≤ k := le_max_left 1 _
    have hle : ∀ v : V, d v ≤ k := fun v =>
      le_trans (Finset.le_sup (f := d) (Finset.mem_univ v)) (le_max_right 1 _)
    exact PGIdentifiableFixed_anti hd (fun _ => hk) hle (hunif k hk)

/-- **1D Uniform First-Order Real Reduction (`PGIdentifiable_iff_forall_uniform_polySentence`):**
All-finite-domain identifiability is equivalent to the 1D universal sequence of Tarski–Seidenberg
real polynomial sentences at uniform domain sizes `k + 1` (`k = 0, 1, 2, …`). -/
theorem PGIdentifiable_iff_forall_uniform_polySentence {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} :
    PGIdentifiable G 𝒟 X Y ↔
      ∀ k : ℕ, PolySentence G (uniformDomain V (k + 1) (Nat.succ_pos k)) 𝒟 X Y
        (pgBound (uniformDomain V (k + 1) (Nat.succ_pos k)) 𝒟 X Y) := by
  rw [PGIdentifiable_iff_forall_uniform_card]
  constructor
  · intro hall k
    exact (PGIdentifiableOn_iff_polySentence_pgBound
      (G := G) (D := uniformDomain V (k + 1) (Nat.succ_pos k)) 𝒟 X Y).mp
      (hall (k + 1) (Nat.succ_pos k))
  · intro hpoly k hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    exact (PGIdentifiableOn_iff_polySentence_pgBound
      (G := G) (D := uniformDomain V (m + 1) (Nat.succ_pos m)) 𝒟 X Y).mpr (hpoly m)

/-- `listDomain n (replicate n k)` is the uniform domain-size vector `k + 1`. -/
theorem listDomain_replicate (n k : ℕ) :
    listDomain n (List.replicate n k) = fun _ => k + 1 := by
  funext v
  simp [listDomain, List.getD_eq_getElem?_getD, v.isLt]

/-- `List.replicate` is primitive recursive (as `(List.range n).map (fun _ => k)`). -/
theorem replicate_primrec : Primrec₂ (fun n k : ℕ => List.replicate n k) := by
  have h : Primrec₂ (fun n k : ℕ => (List.range n).map (fun _ => k)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) (Primrec.snd.comp Primrec.fst).to₂
  exact h.of_eq fun n k => by simp

/-- Simplified 1D uniform-domain `Π₁⁰` checker induced by a Tarski–Seidenberg procedure `T`:
stage `k` tests the uniform cardinality `k + 1` (list `replicate n k`, read by `listDomain`). -/
def pgUniformChecker (T : TSOracle) (c : PGCode) (k : ℕ) : Bool :=
  T.decidePoly c (List.replicate c.1 k)

/-- `pgUniformChecker T` is `Computable₂`. -/
theorem pgUniformChecker_computable (T : TSOracle) : Computable₂ (pgUniformChecker T) :=
  T.computable.comp Computable.fst
    (replicate_primrec.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)

/-- **Simplified 1D `Π₁⁰` Characterization (`PGIdentifiableInst_iff_forall_uniform_checker`):**
relative to a computable Tarski–Seidenberg procedure `T`, `PGIdentifiableCode c` holds iff
`pgUniformChecker T c k = true` for every `k` (pure 1D uniform cardinality sweep). -/
theorem PGIdentifiableInst_iff_forall_uniform_checker (T : TSOracle) (c : PGCode) :
    PGIdentifiableCode c ↔ ∀ k : ℕ, pgUniformChecker T c k = true := by
  unfold PGIdentifiableCode PGIdentifiableInst
  rw [PGIdentifiable_iff_forall_uniform_polySentence]
  constructor
  · intro hall k
    exact (T.decidePoly_iff_of_eq c _ (fun _ => k + 1) (fun _ => Nat.succ_pos k)
      (listDomain_replicate _ k)).mp (hall k)
  · intro hchk k
    exact (T.decidePoly_iff_of_eq c _ (fun _ => k + 1) (fun _ => Nat.succ_pos k)
      (listDomain_replicate _ k)).mpr (hchk k)

/-- **Dimension-Cutoff Decidability (`PGIdentifiable_decidable_of_uniform_cutoff`):**
relative to a computable Tarski–Seidenberg procedure `T`, if a **`Computable`** function
`bound : PGCode → ℕ` is such that identifiability at uniform cardinality `bound c + 1` already
implies all-domain identifiability, then `PGIdentifiableCode` is `Δ₁⁰` (Mathlib-computable),
decided by `c ↦ pgUniformChecker T c (bound c)`.

(CORRECTION 2026-12-05: before this date `bound` was an arbitrary function on `PGInstance` and
the conclusion was the classically trivial old `IsDelta01`.) -/
theorem PGIdentifiable_decidable_of_uniform_cutoff (T : TSOracle) (bound : PGCode → ℕ)
    (hbound : Computable bound)
    (hcut : ∀ c : PGCode,
      PGIdentifiableFixed c.toInstance.G (fun _ => bound c + 1) (fun _ => Nat.succ_pos (bound c))
        c.toInstance.𝒟 c.toInstance.X c.toInstance.Y →
      PGIdentifiableCode c) :
    IsDelta01 PGIdentifiableCode := by
  refine ⟨fun c => pgUniformChecker T c (bound c),
    (pgUniformChecker_computable T).comp Computable.id hbound, fun c => ?_⟩
  constructor
  · intro hPG
    exact (PGIdentifiableInst_iff_forall_uniform_checker T c).mp hPG (bound c)
  · intro hchk
    apply hcut c
    exact (PGIdentifiableOn_iff_polySentence_pgBound
      (G := c.toInstance.G)
      (D := uniformDomain (Fin c.toInstance.n) (bound c + 1) (Nat.succ_pos (bound c)))
      c.toInstance.𝒟 c.toInstance.X c.toInstance.Y).mpr
      ((T.decidePoly_iff_of_eq c _ (fun _ => bound c + 1) (fun _ => Nat.succ_pos (bound c))
        (listDomain_replicate _ _)).mpr hchk)

end UniformDomainCollapse

/-! ## Part 2A: Oracle-Free Computable Rational Counterexample Verifier (`Σ₁⁰` Non-ID) -/

section RatCounterexampleVerifier

/-- Concrete computable rational parameter table for a finite semi-Markovian causal model
on `Fin n` observed variables (domain sizes `d`) and `Fin m` latent variables (domain sizes `dU`). -/
structure RatParams (n m : ℕ) (d : Fin n → ℕ) (dU : Fin m → ℕ) where
  pU : (u : Fin m) → Fin (dU u) → ℚ
  pV : (v : Fin n) → (∀ w : Fin n, Fin (d w)) → (∀ u : Fin m, Fin (dU u)) → ℚ

/-- Computable `ℚ`-valued c-factor `Q[S](obs)`. -/
def ratQ {n m : ℕ} (d : Fin n → ℕ) (dU : Fin m → ℕ) (θ : RatParams n m d dU)
    (S : Finset (Fin n)) (obs : ∀ w : Fin n, Fin (d w)) : ℚ :=
  ∑ lat : (∀ u : Fin m, Fin (dU u)),
    (∏ v ∈ S, θ.pV v obs lat) * (∏ u : Fin m, θ.pU u (lat u))

/-- Computable `ℚ`-valued partial-scope query `Q(X, Y)(obs)`. -/
def ratQXY {n m : ℕ} (d : Fin n → ℕ) (dU : Fin m → ℕ) (θ : RatParams n m d dU)
    (X Y : Finset (Fin n)) (obs : ∀ w : Fin n, Fin (d w)) : ℚ :=
  ∑ obs' ∈ Finset.univ.filter (fun o : (∀ w : Fin n, Fin (d w)) => ∀ v ∈ X ∪ Y, o v = obs v),
    ratQ d dU θ (Finset.univ \ Y) obs'

/-- Computable `Bool` validity & strict-positivity checker for `RatParams` on `G`. -/
def checkRatValid {n m : ℕ} (G : SemiMarkovianGraph (Fin n) (Fin m))
    (d : Fin n → ℕ) (dU : Fin m → ℕ) (θ : RatParams n m d dU) : Bool :=
  decide (∀ u : Fin m, ∀ x : Fin (dU u), 0 ≤ θ.pU u x) &&
  decide (∀ u : Fin m, ∑ x : Fin (dU u), θ.pU u x = 1) &&
  decide (∀ (v : Fin n) (obs : ∀ w : Fin n, Fin (d w)) (lat : ∀ u : Fin m, Fin (dU u)),
    0 ≤ θ.pV v obs lat) &&
  decide (∀ (v : Fin n) (obs : ∀ w : Fin n, Fin (d w)) (lat : ∀ u : Fin m, Fin (dU u)),
    ∑ val : Fin (d v), θ.pV v (Function.update obs v val) lat = 1) &&
  decide (∀ (v : Fin n) (o₁ o₂ : ∀ w : Fin n, Fin (d w))
    (l₁ l₂ : ∀ u : Fin m, Fin (dU u)),
    o₁ v = o₂ v → (∀ w : Fin n, G.dir w v → o₁ w = o₂ w) →
    (∀ u : Fin m, G.uHasChild u v → l₁ u = l₂ u) → θ.pV v o₁ l₁ = θ.pV v o₂ l₂) &&
  decide (∀ obs : (∀ w : Fin n, Fin (d w)), 0 < ratQ d dU θ Finset.univ obs)

/-- **Oracle-Free Computable Rational Twin-Counterexample Verifier (`checkRatCounterexample`):**
Checks in exact rational arithmetic that `θ₁, θ₂` define strictly positive causal models on `G`
that agree on every premise `(X_i, Y_i) ∈ 𝒟` and strictly disagree on `(X, Y)`! -/
def checkRatCounterexample {n m : ℕ} (G : SemiMarkovianGraph (Fin n) (Fin m))
    (𝒟 : Finset (Finset (Fin n) × Finset (Fin n))) (X Y : Finset (Fin n))
    (d : Fin n → ℕ) (dU₁ dU₂ : Fin m → ℕ)
    (θ₁ : RatParams n m d dU₁) (θ₂ : RatParams n m d dU₂) : Bool :=
  checkRatValid G d dU₁ θ₁ &&
  checkRatValid G d dU₂ θ₂ &&
  decide (∀ p ∈ 𝒟, ∀ obs : (∀ w : Fin n, Fin (d w)),
    ratQXY d dU₁ θ₁ p.1 p.2 obs = ratQXY d dU₂ θ₂ p.1 p.2 obs) &&
  decide (∃ obs : (∀ w : Fin n, Fin (d w)),
    ratQXY d dU₁ θ₁ X Y obs ≠ ratQXY d dU₂ θ₂ X Y obs)

/-- Lift a verified rational parameter table `θ` into a real `CausalModel G (finDomain d hd)`. -/
noncomputable def RatParams.toCausalModel {n m : ℕ} {G : SemiMarkovianGraph (Fin n) (Fin m)}
    {d : Fin n → ℕ} {dU : Fin m → ℕ} (hd : ∀ v, 1 ≤ d v) (hdU : ∀ u, 1 ≤ dU u)
    (θ : RatParams n m d dU) (hvalid : checkRatValid G d dU θ = true) :
    CausalModel G (finDomain d hd) := by
  simp only [checkRatValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨hpU0, hpU1⟩, hpV0⟩, hpV1⟩, hloc⟩, _⟩
  exact
    { DomU := fun u => Fin (dU u)
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun u => ⟨⟨0, hdU u⟩⟩
      pU := fun u x => (θ.pU u x : ℝ)
      pU_nonneg := fun u x => Rat.cast_nonneg.mpr (hpU0 u x)
      pU_sum_one := fun u => by
        rw [← Rat.cast_sum, hpU1 u, Rat.cast_one]
      pV := fun v obs lat => (θ.pV v obs lat : ℝ)
      pV_nonneg := fun v obs lat => Rat.cast_nonneg.mpr (hpV0 v obs lat)
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat =>
        congrArg Rat.cast (hloc v o₁ o₂ l₁ l₂ hv hdir hlat)
      pV_sum_one := fun v obs lat => by
        change ∑ val : Fin (d v), (θ.pV v (Function.update obs v val) lat : ℝ) = 1
        rw [← Rat.cast_sum, hpV1 v obs lat, Rat.cast_one] }

lemma RatParams.toCausalModel_Q {n m : ℕ} {G : SemiMarkovianGraph (Fin n) (Fin m)}
    {d : Fin n → ℕ} {dU : Fin m → ℕ} (hd : ∀ v, 1 ≤ d v) (hdU : ∀ u, 1 ≤ dU u)
    (θ : RatParams n m d dU) (hvalid : checkRatValid G d dU θ = true)
    (S : Finset (Fin n)) (obs : ObsAssign (finDomain d hd)) :
    (θ.toCausalModel hd hdU hvalid).Q S obs = ((ratQ d dU θ S obs : ℚ) : ℝ) := by
  unfold CausalModel.Q ratQ RatParams.toCausalModel
  push_cast
  rfl

lemma RatParams.toCausalModel_QXY {n m : ℕ} {G : SemiMarkovianGraph (Fin n) (Fin m)}
    {d : Fin n → ℕ} {dU : Fin m → ℕ} (hd : ∀ v, 1 ≤ d v) (hdU : ∀ u, 1 ≤ dU u)
    (θ : RatParams n m d dU) (hvalid : checkRatValid G d dU θ = true)
    (X Y : Finset (Fin n)) (obs : ObsAssign (finDomain d hd)) :
    (θ.toCausalModel hd hdU hvalid).QXY X Y obs = ((ratQXY d dU θ X Y obs : ℚ) : ℝ) := by
  unfold CausalModel.QXY ratQXY
  simp_rw [θ.toCausalModel_Q hd hdU hvalid]
  change (∑ o ∈ Finset.univ.filter (fun o : (∀ w : Fin n, Fin (d w)) => AgreeOn (X ∪ Y) o obs),
      (ratQ d dU θ (Finset.univ \ Y) o : ℝ)) = _
  rw [← Rat.cast_sum]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  dsimp only [ObsAssign, finDomain] at obs
  convert @Finset.filter_congr_decidable _ Finset.univ
    (fun o : (∀ w : Fin n, Fin (d w)) => ∀ v ∈ X ∪ Y, o v = obs v)
    (Classical.decPred _) inferInstance
  rfl

lemma RatParams.toCausalModel_isPositive {n m : ℕ} {G : SemiMarkovianGraph (Fin n) (Fin m)}
    {d : Fin n → ℕ} {dU : Fin m → ℕ} (hd : ∀ v, 1 ≤ d v) (hdU : ∀ u, 1 ≤ dU u)
    (θ : RatParams n m d dU) (hvalid : checkRatValid G d dU θ = true) :
    (θ.toCausalModel hd hdU hvalid).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [θ.toCausalModel_Q hd hdU hvalid]
  simp only [checkRatValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  exact Rat.cast_pos.mpr (hvalid.2 obs)

/-- **Soundness of Oracle-Free Rational Counterexample Verification (Fixed-Domain):** -/
theorem checkRatCounterexample_not_PGIdentifiableOn {n m : ℕ}
    {G : SemiMarkovianGraph (Fin n) (Fin m)}
    {𝒟 : Finset (Finset (Fin n) × Finset (Fin n))} {X Y : Finset (Fin n)}
    {d : Fin n → ℕ} (hd : ∀ v, 1 ≤ d v)
    {dU₁ dU₂ : Fin m → ℕ} (hdU₁ : ∀ u, 1 ≤ dU₁ u) (hdU₂ : ∀ u, 1 ≤ dU₂ u)
    {θ₁ : RatParams n m d dU₁} {θ₂ : RatParams n m d dU₂}
    (hchk : checkRatCounterexample G 𝒟 X Y d dU₁ dU₂ θ₁ θ₂ = true) :
    ¬ PGIdentifiableOn G (finDomain d hd) 𝒟 X Y := by
  simp only [checkRatCounterexample, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hv₁, hv₂⟩, heq⟩, ⟨obs₀, hne⟩⟩
  intro hid
  let M₁ := θ₁.toCausalModel hd hdU₁ hv₁
  let M₂ := θ₂.toCausalModel hd hdU₂ hv₂
  let obs₀' : ObsAssign (finDomain d hd) := obs₀
  have hTeq : M₁.QXY X Y obs₀' = M₂.QXY X Y obs₀' :=
    hid M₁ M₂ (θ₁.toCausalModel_isPositive hd hdU₁ hv₁)
      (θ₂.toCausalModel_isPositive hd hdU₂ hv₂)
      (fun p hp o => by
        rw [θ₁.toCausalModel_QXY hd hdU₁ hv₁, θ₂.toCausalModel_QXY hd hdU₂ hv₂, heq p hp o])
      obs₀'
  have h1 := θ₁.toCausalModel_QXY hd hdU₁ hv₁ X Y obs₀'
  have h2 := θ₂.toCausalModel_QXY hd hdU₂ hv₂ X Y obs₀'
  dsimp only [M₁, M₂] at hTeq
  rw [h1, h2] at hTeq
  exact hne (Rat.cast_injective hTeq)

/-- **Soundness of Oracle-Free Rational Counterexample Verification (All-Finite-Domain):** -/
theorem checkRatCounterexample_not_PGIdentifiable {n m : ℕ}
    {G : SemiMarkovianGraph (Fin n) (Fin m)}
    {𝒟 : Finset (Finset (Fin n) × Finset (Fin n))} {X Y : Finset (Fin n)}
    {d : Fin n → ℕ} (hd : ∀ v, 1 ≤ d v)
    {dU₁ dU₂ : Fin m → ℕ} (hdU₁ : ∀ u, 1 ≤ dU₁ u) (hdU₂ : ∀ u, 1 ≤ dU₂ u)
    {θ₁ : RatParams n m d dU₁} {θ₂ : RatParams n m d dU₂}
    (hchk : checkRatCounterexample G 𝒟 X Y d dU₁ dU₂ θ₁ θ₂ = true) :
    ¬ PGIdentifiable G 𝒟 X Y :=
  fun h => checkRatCounterexample_not_PGIdentifiableOn hd hdU₁ hdU₂ hchk
    (PGIdentifiableOn_of_PGIdentifiable h (finDomain d hd))

/-! ### Executable Oracle-Free Verification Example (`by decide`) -/

private def chain2FinDir (u v : Fin 2) : Bool := u.val + 1 == v.val

private def chain2FinGraph : SemiMarkovianGraph (Fin 2) (Fin 0) where
  dir u v := chain2FinDir u v = true
  decDir u v := inferInstanceAs (Decidable (chain2FinDir u v = true))
  acyclic := by
    intro v h
    have hlt : ∀ u w : Fin 2, Relation.TransGen (fun a b => chain2FinDir a b = true) u w → u.val < w.val := by
      intro u w hr; induction hr with
      | single hab => simp only [chain2FinDir, beq_iff_eq] at hab; omega
      | tail _ hab ih => simp only [chain2FinDir, beq_iff_eq] at hab; omega
    exact lt_irrefl _ (hlt v v h)
  uChild₁ u := Fin.elim0 u
  uChild₂ u := Fin.elim0 u
  uChild_ne u := Fin.elim0 u

private def ratWitness1 : RatParams 2 0 (fun _ => 2) Fin.elim0 where
  pU u := Fin.elim0 u
  pV _ _ _ := 1 / 2

private def ratWitness2 : RatParams 2 0 (fun _ => 2) Fin.elim0 where
  pU u := Fin.elim0 u
  pV v obs _ := if v = 1 then (if obs 1 = 1 then 3 / 4 else 1 / 4) else 1 / 2

/-- Oracle-free non-ID certification via `checkRatCounterexample`. -/
theorem chain2_ratCounterexample_verified :
    checkRatCounterexample chain2FinGraph {({0}, {1})} ({1} : Finset (Fin 2)) ∅
      (fun _ => 2) Fin.elim0 Fin.elim0 ratWitness1 ratWitness2 = true ∧
    ¬ PGIdentifiable chain2FinGraph {({0}, {1})} ({1} : Finset (Fin 2)) ∅ := by
  have hratQ : ∀ (θ : RatParams 2 0 (fun _ => 2) Fin.elim0)
      (S : Finset (Fin 2)) (o : ∀ _ : Fin 2, Fin 2),
      ratQ (fun _ => 2) Fin.elim0 θ S o = ∏ v ∈ S, θ.pV v o (fun u => Fin.elim0 u) := by
    intro θ S o
    unfold ratQ
    rw [Finset.sum_eq_single_of_mem (fun u : Fin 0 => Fin.elim0 u) (Finset.mem_univ _)
      (fun f _ hf => absurd (funext fun u => Fin.elim0 u) hf)]
    have hempty : (∏ u : Fin 0, θ.pU u (Fin.elim0 u)) = 1 := Finset.prod_eq_one (fun u _ => Fin.elim0 u)
    rw [hempty, mul_one]
  have hdec : checkRatCounterexample chain2FinGraph {({0}, {1})} ({1} : Finset (Fin 2)) ∅
      (fun _ => 2) Fin.elim0 Fin.elim0 ratWitness1 ratWitness2 = true := by
    simp only [checkRatCounterexample, checkRatValid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · refine ⟨⟨⟨⟨⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩,
        fun _ _ _ => by simp [ratWitness1]⟩,
        fun v obs lat => by rw [Fin.sum_univ_two]; simp [ratWitness1]; norm_num⟩,
        fun _ _ _ _ _ _ _ _ => rfl⟩,
        fun obs => by rw [hratQ, Fin.prod_univ_two]; simp [ratWitness1]⟩
    · refine ⟨⟨⟨⟨⟨fun u => Fin.elim0 u, fun u => Fin.elim0 u⟩,
        fun v obs lat => by dsimp only [ratWitness2]; split_ifs <;> norm_num⟩,
        fun v obs lat => by
          rw [Fin.sum_univ_two]
          fin_cases v
          · simp [ratWitness2]; norm_num
          · simp [ratWitness2]; norm_num⟩,
        fun v o₁ o₂ _ _ hv _ _ => by
          dsimp only [ratWitness2]
          by_cases hv1 : v = 1
          · subst hv1; simp [hv]
          · simp [hv1]⟩,
        fun obs => by
          rw [hratQ, Fin.prod_univ_two]
          dsimp only [ratWitness2]
          simp only [Fin.reduceEq, ↓reduceIte]
          split_ifs <;> norm_num⟩
    · intro p hp obs
      have hp0 : p = ({0}, {1}) := Finset.mem_singleton.mp hp
      subst hp0
      unfold ratQXY
      have hcomp : (Finset.univ : Finset (Fin 2)) \ {1} = {0} := by decide
      have hfilt : (Finset.univ.filter (fun o : (∀ _ : Fin 2, Fin 2) =>
          ∀ v ∈ ({0} : Finset (Fin 2)) ∪ {1}, o v = obs v)) = {obs} := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext v; fin_cases v
          · exact h 0 (by decide)
          · exact h 1 (by decide)
        · intro h; subst h; intro _ _; rfl
      rw [hfilt, hcomp, Finset.sum_singleton, Finset.sum_singleton, hratQ, hratQ]
      simp [ratWitness1, ratWitness2]
    · refine ⟨fun _ => 1, ?_⟩
      unfold ratQXY
      have hfilt : (Finset.univ.filter (fun o : (∀ _ : Fin 2, Fin 2) =>
          ∀ v ∈ ({1} : Finset (Fin 2)) ∪ ∅, o v = 1)) =
          {![(0 : Fin 2), 1], ![(1 : Fin 2), 1]} := by
        ext o
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Finset.union_empty]
        constructor
        · intro h
          have ho1 : o 1 = 1 := h 1 rfl
          have h0 : o 0 = 0 ∨ o 0 = 1 := by
            generalize hb : o 0 = b
            fin_cases b <;> simp
          rcases h0 with h0 | h0
          · left; funext v; fin_cases v <;> simp [h0, ho1]
          · right; funext v; fin_cases v <;> simp [h0, ho1]
        · rintro (rfl | rfl) v hv
          · rw [hv]; rfl
          · rw [hv]; rfl
      have hne01 : (![(0 : Fin 2), 1] : Fin 2 → Fin 2) ≠ ![(1 : Fin 2), 1] := by
        intro h; have := congrFun h 0; simp at this
      rw [hfilt, Finset.sdiff_empty, Finset.sum_pair hne01, Finset.sum_pair hne01,
        hratQ, hratQ, hratQ, hratQ, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [ratWitness1, ratWitness2, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.reduceEq, ↓reduceIte]
      norm_num
  exact ⟨hdec, checkRatCounterexample_not_PGIdentifiable (fun _ => by omega)
    (fun u => Fin.elim0 u) (fun u => Fin.elim0 u) hdec⟩

end RatCounterexampleVerifier

/-! ## Part 2B: Real Positivstellensatz Certificate Soundness -/

section Positivstellensatz

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Two-copy parameter variable type for `PolySentence`: left copy `x₁`, right copy `x₂`. -/
abbrev TwoCopyVar (V U : Type) (D : ObsDomain V) (N : ℕ) :=
  PVar V U D N ⊕ PVar V U D N

/-- Combined real assignment `evalTwo x₁ x₂ : TwoCopyVar V U D N → ℝ`. -/
def evalTwo {D : ObsDomain V} {N : ℕ}
    (x₁ x₂ : PVar V U D N → ℝ) : TwoCopyVar V U D N → ℝ
  | Sum.inl j => x₁ j
  | Sum.inr j => x₂ j

/-- Embed an integer-coefficient single-copy polynomial into copy 1 of the two-copy real polynomial ring. -/
noncomputable def copy1 {D : ObsDomain V} {N : ℕ}
    (p : MvPolynomial (PVar V U D N) ℤ) : MvPolynomial (TwoCopyVar V U D N) ℝ :=
  MvPolynomial.aeval (fun j => (MvPolynomial.X (Sum.inl j) : MvPolynomial (TwoCopyVar V U D N) ℝ)) p

/-- Embed an integer-coefficient single-copy polynomial into copy 2 of the two-copy real polynomial ring. -/
noncomputable def copy2 {D : ObsDomain V} {N : ℕ}
    (p : MvPolynomial (PVar V U D N) ℤ) : MvPolynomial (TwoCopyVar V U D N) ℝ :=
  MvPolynomial.aeval (fun j => (MvPolynomial.X (Sum.inr j) : MvPolynomial (TwoCopyVar V U D N) ℝ)) p

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
private lemma aeval_copy1 {D : ObsDomain V} {N : ℕ}
    (x₁ x₂ : PVar V U D N → ℝ) (p : MvPolynomial (PVar V U D N) ℤ) :
    MvPolynomial.aeval (evalTwo x₁ x₂) (copy1 p) = MvPolynomial.aeval x₁ p := by
  unfold copy1
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ihp => simp [map_mul, ihp, evalTwo]

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
private lemma aeval_copy2 {D : ObsDomain V} {N : ℕ}
    (x₁ x₂ : PVar V U D N → ℝ) (p : MvPolynomial (PVar V U D N) ℤ) :
    MvPolynomial.aeval (evalTwo x₁ x₂) (copy2 p) = MvPolynomial.aeval x₂ p := by
  unfold copy2
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ihp => simp [map_mul, ihp, evalTwo]

private lemma aeval_list_sum {σ : Type*} (x : σ → ℝ) (l : List (MvPolynomial σ ℝ)) :
    MvPolynomial.aeval x l.sum = (l.map (MvPolynomial.aeval x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [map_add, ih]

private lemma aeval_list_prod {σ : Type*} (x : σ → ℝ) (l : List (MvPolynomial σ ℝ)) :
    MvPolynomial.aeval x l.prod = (l.map (MvPolynomial.aeval x)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [map_mul, ih]

/-- Target difference polynomial `qxyPoly X Y obs₀ (x₁) - qxyPoly X Y obs₀ (x₂)`. -/
noncomputable def targetDiff {D : ObsDomain V} (X Y : Finset V) (N : ℕ) (obs₀ : ObsAssign D) :
    MvPolynomial (TwoCopyVar V U D N) ℝ :=
  copy1 (qxyPoly (N := N) X Y obs₀) - copy2 (qxyPoly (N := N) X Y obs₀)

/-- Multiplicative monoid product of strict positivity polynomials `qPoly univ obs` (copy 1 or 2). -/
noncomputable def posMonoidPoly {D : ObsDomain V} {N : ℕ}
    (factors : List (Bool × ObsAssign D)) : MvPolynomial (TwoCopyVar V U D N) ℝ :=
  (factors.map (fun f =>
    if f.1 then copy2 (qPoly (N := N) Finset.univ f.2)
    else copy1 (qPoly (N := N) Finset.univ f.2))).prod

/-- Preordering cone sum-of-squares polynomial `∑_t S_t^2 * ∏_{j ∈ J_t} X_j`. -/
noncomputable def sosConePoly {D : ObsDomain V} {N : ℕ}
    (terms : List (MvPolynomial (TwoCopyVar V U D N) ℝ × List (TwoCopyVar V U D N))) :
    MvPolynomial (TwoCopyVar V U D N) ℝ :=
  (terms.map (fun t => t.1 ^ 2 * (t.2.map MvPolynomial.X).prod)).sum

/-- Ideal combination of copy-1 constraints, copy-2 constraints, and premise-agreement equations. -/
noncomputable def idealPoly (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (N : ℕ)
    (eqTerms1 : List (MvPolynomial (TwoCopyVar V U D N) ℝ × EqIdx G D N))
    (eqTerms2 : List (MvPolynomial (TwoCopyVar V U D N) ℝ × EqIdx G D N))
    (premTerms : List (MvPolynomial (TwoCopyVar V U D N) ℝ ×
      {p : Finset V × Finset V // p ∈ 𝒟} × ObsAssign D)) :
    MvPolynomial (TwoCopyVar V U D N) ℝ :=
  (eqTerms1.map (fun t => t.1 * copy1 (eqPoly t.2))).sum +
  (eqTerms2.map (fun t => t.1 * copy2 (eqPoly t.2))).sum +
  (premTerms.map (fun t =>
    t.1 * (copy1 (qxyPoly (N := N) t.2.1.1.1 t.2.1.1.2 t.2.2) -
           copy2 (qxyPoly (N := N) t.2.1.1.1 t.2.1.1.2 t.2.2)))).sum

/-- **Real Positivstellensatz Certificate (`PositivstellensatzCert`):**
An algebraic Krivine–Stengle certificate witnessing that `qxyPoly X Y obs₀` agrees on all pairs
`(x₁, x₂)` satisfying `PolyConstraints G` and agreeing on all premises `p ∈ 𝒟`:
`posMonoidPoly posFactors * (targetDiff X Y N obs₀)^(2 * pow) + sosConePoly sosTerms = idealPoly ...`. -/
structure PositivstellensatzCert (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (N : ℕ) (obs₀ : ObsAssign D) where
  pow : ℕ
  posFactors : List (Bool × ObsAssign D)
  sosTerms : List (MvPolynomial (TwoCopyVar V U D N) ℝ × List (TwoCopyVar V U D N))
  eqTerms1 : List (MvPolynomial (TwoCopyVar V U D N) ℝ × EqIdx G D N)
  eqTerms2 : List (MvPolynomial (TwoCopyVar V U D N) ℝ × EqIdx G D N)
  premTerms : List (MvPolynomial (TwoCopyVar V U D N) ℝ ×
    {p : Finset V × Finset V // p ∈ 𝒟} × ObsAssign D)
  identity :
    posMonoidPoly posFactors * (targetDiff X Y N obs₀) ^ (2 * pow) +
    sosConePoly sosTerms =
    idealPoly G D 𝒟 N eqTerms1 eqTerms2 premTerms

private lemma list_prod_pos_real (l : List ℝ) (h : ∀ r ∈ l, 0 < r) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact mul_pos (h a (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun r hr => h r (List.mem_cons.mpr (Or.inr hr))))

private lemma list_prod_nonneg_real (l : List ℝ) (h : ∀ r ∈ l, 0 ≤ r) : 0 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact mul_nonneg (h a (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun r hr => h r (List.mem_cons.mpr (Or.inr hr))))

private lemma list_sum_nonneg_real (l : List ℝ) (h : ∀ r ∈ l, 0 ≤ r) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    exact add_nonneg (h a (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun r hr => h r (List.mem_cons.mpr (Or.inr hr))))

private lemma list_sum_eq_zero_real (l : List ℝ) (h : ∀ r ∈ l, r = 0) : l.sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, h a (List.mem_cons.mpr (Or.inl rfl)), zero_add]
    exact ih (fun r hr => h r (List.mem_cons.mpr (Or.inr hr)))

/-- Pointwise soundness of a single `PositivstellensatzCert` at `obs₀`. -/
theorem PositivstellensatzCert.sound_at {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} {N : ℕ} {obs₀ : ObsAssign D}
    (cert : PositivstellensatzCert G D 𝒟 X Y N obs₀)
    {x₁ x₂ : PVar V U D N → ℝ}
    (c₁ : PolyConstraints G x₁) (c₂ : PolyConstraints G x₂)
    (heq : ∀ p ∈ 𝒟, ∀ obs,
      MvPolynomial.aeval x₁ (qxyPoly (N := N) p.1 p.2 obs) =
      MvPolynomial.aeval x₂ (qxyPoly (N := N) p.1 p.2 obs)) :
    MvPolynomial.aeval x₁ (qxyPoly (N := N) X Y obs₀) =
      MvPolynomial.aeval x₂ (qxyPoly (N := N) X Y obs₀) := by
  have heval := congrArg (MvPolynomial.aeval (evalTwo x₁ x₂)) cert.identity
  simp only [map_add, map_mul, map_pow] at heval
  have hPos : 0 < MvPolynomial.aeval (evalTwo x₁ x₂) (posMonoidPoly cert.posFactors) := by
    unfold posMonoidPoly
    rw [aeval_list_prod]
    apply list_prod_pos_real
    intro r hr
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨⟨b, obs⟩, _, rfl⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, aeval_copy1]
      exact c₁.2.2 obs
    · simp only [↓reduceIte, aeval_copy2]
      exact c₂.2.2 obs
  have hSOS : 0 ≤ MvPolynomial.aeval (evalTwo x₁ x₂) (sosConePoly cert.sosTerms) := by
    unfold sosConePoly
    rw [aeval_list_sum]
    apply list_sum_nonneg_real
    intro r hr
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨⟨s, js⟩, _, rfl⟩
    simp only [map_mul, map_pow]
    apply mul_nonneg (sq_nonneg _)
    rw [aeval_list_prod]
    apply list_prod_nonneg_real
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
    simp only [MvPolynomial.aeval_X]
    cases w with
    | inl j => simpa [evalTwo] using c₁.2.1 j
    | inr j => simpa [evalTwo] using c₂.2.1 j
  have hIdeal : MvPolynomial.aeval (evalTwo x₁ x₂)
      (idealPoly G D 𝒟 N cert.eqTerms1 cert.eqTerms2 cert.premTerms) = 0 := by
    unfold idealPoly
    simp only [map_add]
    have h1 : MvPolynomial.aeval (evalTwo x₁ x₂)
        (cert.eqTerms1.map (fun t => t.1 * copy1 (eqPoly t.2))).sum = 0 := by
      rw [aeval_list_sum]
      apply list_sum_eq_zero_real
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨⟨c, i⟩, _, rfl⟩
      simp [map_mul, aeval_copy1, c₁.1 i]
    have h2 : MvPolynomial.aeval (evalTwo x₁ x₂)
        (cert.eqTerms2.map (fun t => t.1 * copy2 (eqPoly t.2))).sum = 0 := by
      rw [aeval_list_sum]
      apply list_sum_eq_zero_real
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨⟨c, i⟩, _, rfl⟩
      simp [map_mul, aeval_copy2, c₂.1 i]
    have h3 : MvPolynomial.aeval (evalTwo x₁ x₂)
        (cert.premTerms.map (fun t =>
          t.1 * (copy1 (qxyPoly (N := N) t.2.1.1.1 t.2.1.1.2 t.2.2) -
                 copy2 (qxyPoly (N := N) t.2.1.1.1 t.2.1.1.2 t.2.2)))).sum = 0 := by
      rw [aeval_list_sum]
      apply list_sum_eq_zero_real
      intro r hr
      rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
      rcases List.mem_map.mp hp with ⟨⟨c, ⟨q, hq⟩, obs⟩, _, rfl⟩
      simp [map_mul, map_sub, aeval_copy1, aeval_copy2, heq q hq obs]
    rw [h1, h2, h3, add_zero, add_zero]
  rw [hIdeal] at heval
  set Δ : ℝ := MvPolynomial.aeval (evalTwo x₁ x₂) (targetDiff X Y N obs₀)
  have hΔ_pow_nn : 0 ≤ Δ ^ (2 * cert.pow) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg Δ) cert.pow
  have hprod_nn : 0 ≤ MvPolynomial.aeval (evalTwo x₁ x₂) (posMonoidPoly cert.posFactors) *
      Δ ^ (2 * cert.pow) := mul_nonneg (le_of_lt hPos) hΔ_pow_nn
  have hprod_eq0 : MvPolynomial.aeval (evalTwo x₁ x₂) (posMonoidPoly cert.posFactors) *
      Δ ^ (2 * cert.pow) = 0 := by linarith
  have hpow0 : Δ ^ (2 * cert.pow) = 0 :=
    (mul_eq_zero.mp hprod_eq0).resolve_left (ne_of_gt hPos)
  have hΔ0 : Δ = 0 := by
    cases hpow : cert.pow with
    | zero =>
      rw [hpow, mul_zero, pow_zero] at hpow0
      norm_num at hpow0
    | succ k =>
      exact (pow_eq_zero_iff (by omega)).mp hpow0
  have hΔ_def : Δ = MvPolynomial.aeval x₁ (qxyPoly (N := N) X Y obs₀) -
      MvPolynomial.aeval x₂ (qxyPoly (N := N) X Y obs₀) := by
    simp only [Δ, targetDiff, map_sub, aeval_copy1, aeval_copy2]
  linarith

/-- **Positivstellensatz Soundness for `PolySentence` (`PositivstellensatzCert.sound_polySentence`):** -/
theorem PositivstellensatzCert.sound_polySentence {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} {N : ℕ}
    (hcert : ∀ obs₀ : ObsAssign D, Nonempty (PositivstellensatzCert G D 𝒟 X Y N obs₀)) :
    PolySentence G D 𝒟 X Y N := fun _ _ c₁ c₂ heq obs₀ =>
  (hcert obs₀).some.sound_at c₁ c₂ heq

/-- **Unconditional Fixed-Domain Positivstellensatz Soundness (`PositivstellensatzCert.sound`):** -/
theorem PositivstellensatzCert.sound {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hcert : ∀ obs₀ : ObsAssign D,
      Nonempty (PositivstellensatzCert G D 𝒟 X Y (pgBound D 𝒟 X Y) obs₀)) :
    PGIdentifiableOn G D 𝒟 X Y :=
  (PGIdentifiableOn_iff_polySentence_pgBound (G := G) (D := D) 𝒟 X Y).mpr
    (PositivstellensatzCert.sound_polySentence hcert)

/-- **Uniform-Family Positivstellensatz Soundness for All-Finite-Domain `PGIdentifiable`:**
Combines Part 1's 1D uniform-domain reduction with Part 2B's Positivstellensatz soundness. -/
theorem PositivstellensatzCert.sound_all_domains {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hcert : ∀ (k : ℕ) (obs₀ : ObsAssign (uniformDomain V (k + 1) (Nat.succ_pos k))),
      Nonempty (PositivstellensatzCert G (uniformDomain V (k + 1) (Nat.succ_pos k)) 𝒟 X Y
        (pgBound (uniformDomain V (k + 1) (Nat.succ_pos k)) 𝒟 X Y) obs₀)) :
    PGIdentifiable G 𝒟 X Y :=
  PGIdentifiable_iff_forall_uniform_polySentence.mpr fun k =>
    PositivstellensatzCert.sound_polySentence (hcert k)

/-- Explicit non-vacuity witness: every input premise `(X, Y) ∈ 𝒟` admits a 1-term
`PositivstellensatzCert` (`pow = 1`, `posFactors = []`, `sosTerms = []`). -/
noncomputable def PositivstellensatzCert.of_premise {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V} (hmem : (X, Y) ∈ 𝒟)
    (N : ℕ) (obs₀ : ObsAssign D) :
    PositivstellensatzCert G D 𝒟 X Y N obs₀ where
  pow := 1
  posFactors := []
  sosTerms := []
  eqTerms1 := []
  eqTerms2 := []
  premTerms := [(targetDiff X Y N obs₀, ⟨(X, Y), hmem⟩, obs₀)]
  identity := by
    simp [posMonoidPoly, sosConePoly, idealPoly, targetDiff, sq]

end Positivstellensatz

end TCUniformDomainAndRealAlg
end Causality
