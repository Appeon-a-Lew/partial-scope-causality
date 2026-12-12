import Causality.TCChannelTransferAndProtectedPairs

/-!
# Module #130: Erasure-Augmented Gap A Closures (Height-One & Parallel-Arrow Residual ADMGs) and Protected-Gate Transports (`TCErasureGapAClosures`)

Machine-checked formalization of the Round 12 Gap A closure theorems and protected-gate same-alphabet
transports with zero `sorry`, zero `native_decide`, and zero `Analysis` imports:

## Part 1 — Core Erasure-Augmentation & Connected-Table Active-Moment Interpolation Engine
* `augDom D Up`: erasure-augmented observed domain keeping upstream Markovian vertices `v ∈ Up` on
  `D.Dom v` and adding one erasure state (`Option (D.Dom v)`) on residual vertices `v ∉ Up`.
* `singleLabel_connectedMoments`: descending-cardinality single-label subprobability realization of
  arbitrary connected moment tables on any padded finite label set `LabAll`.
* `edgeLabel_connectedMoments`: replaces the global label with independent uniform labels on each
  original bidirected edge `u : U` (integrating a private uniform label into isolated vertices).
* `edgeLabel_posRealize_connectedMoments`: ascending-cardinality elementary `ε`-inversion achieving
  strictly positive active AND erasure rates at every local setting and latent assignment while
  reproducing the exact connected active moments across all induced components.

## Part 2 — Headline Theorem 1: Upstream Markovian DAG Feeding a Height-`≤ 1` Residual ADMG
* `UpstreamHeightOne G Up`: no bidirected edge meets `Up`, no arrow enters `Up` from `Res = univ \ Up`,
  and `Res` has no directed path of length two.
* `heightOne_rawActiveQuery`: exact raw active-query identity `c_A * csQuery M X Y (toOrig o)`.
* `terminalTremble_QXY` & `terminalTremble_eq_iff`: postcomposing terminal residual vertices
  by `(I + J) / 2` makes every CPT strictly positive while preserving all premises and target separation.
* `upstreamHeightOne_gapA`: `PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T`
  unconditionally for EVERY disjoint partial-scope premise family `𝒟` and EVERY disjoint target `(X_T, Y_T)`.

## Part 3 — Headline Theorem 2: Arbitrary Directed Depth When Every Residual Arrow Is Paralleled
* `ResidualArrowsParalleled G Up`: `Up` is upstream Markovian and every arrow `a → b` inside `Res`
  has a parallel bidirected edge `HasBiEdge G a b`.
* `tagPartition_activeQuery`: real/dummy provisional model
  decomposing every active query over real/dummy report partitions with positive model-independent weights.
* `allActive_localMoments_determine_Q`: finite inclusion–exclusion at fixed augmented local settings
  upgrading the provisional pair to strictly positive SEMs with identical `Q[S]` on every scope `S`.
* `residualArrowsParalleled_gapA`: `PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T`
  for EVERY disjoint `𝒟` and EVERY disjoint `(X_T, Y_T)`.
* `completeBidir_gapA`: unconditional Gap A closure on EVERY complete-bidirected ADMG of arbitrary depth.

## Part 4 — Concrete Protected-Gate Transports
* `protectedBowLeaf_crossScope_twin_to_SEM` (Gate 1): same-alphabet exact joint transport on
  `bowLeafGraph` preserving BOTH numerical premises `P(Y, A)` and `P(L)` AND each model's own leaf
  kernel `q_L⁰, q_L¹` while separating `P(A | do(Y))`.
* `protectedTriangle_crossScope_twin_to_SEM` (Gate 3): same-alphabet joint transport on
  `triangleSinkGraph` preserving agreement on `P(A,C,L), P(C,D,L), P(D,A,L)` while separating
  `P(C,D,L | do(A))`.
* `chshSink_gapA` & `triangleSink_gapA`: all-scope Gap A corollaries for Gate 2 & Gate 3 graphs.
-/

namespace Causality.TCErasureGapAClosures

open scoped BigOperators
open Causality
open Causality.CausalModel
open Causality.GeneralizedQ
open Causality.PartialScope
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCGluingAndDepolarizingLift
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCGoal2AClosureAndSingletonSep
open Causality.TCChannelTransferAndProtectedPairs
open Causality.TransferCalculus (NoCrossLatent)

/-! ==========================================================================
## Section 1 — Elementary Algebraic, Combinatorial, and Measure Helpers
========================================================================== -/

section ElemHelpers

private lemma mem_paSet_iff {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {S : Finset V} {w : V} :
    w ∈ paSet G S ↔ ∃ v ∈ S, G.dir w v := by
  simp [paSet]

private lemma sumOverSet_singleton_eq {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    (w : V) (f : ObsAssign D → ℝ) (o : ObsAssign D) :
    sumOverSet {w} f o = ∑ x : D.Dom w, f (Function.update o w x) := by
  have h1 : ({w} : Finset V) = insert w ∅ := rfl
  rw [h1, sumOverSet_insert (Finset.notMem_empty w)]
  simp_rw [sumOverSet_empty]

private lemma finset_prod_add_powerset {α : Type*} [DecidableEq α]
    (S : Finset α) (f g : α → ℝ) :
    ∏ v ∈ S, (f v + g v) =
      ∑ T ∈ S.powerset, (∏ v ∈ T, f v) * (∏ v ∈ S \ T, g v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases Finset.mem_image.mp h2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a T'))
    rw [Finset.sum_union hdisj, Finset.sum_image (fun T₁ h1 T₂ h2 heq => by
      ext v
      by_cases hv : v = a
      · subst hv
        exact ⟨fun h => absurd (Finset.mem_powerset.mp h1 h) ha,
               fun h => absurd (Finset.mem_powerset.mp h2 h) ha⟩
      · have hmem := Finset.ext_iff.mp heq v
        simpa [hv] using hmem)]
    rw [add_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      have hsdiff : insert a s \ T = insert a (s \ T) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hv : v = a <;> simp [hv, haT]
      rw [hsdiff, Finset.prod_insert (fun h => ha (Finset.mem_sdiff.mp h).1)]
      ring
    · apply Finset.sum_congr rfl
      intro T hT
      have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
      have hsdiff : insert a s \ insert a T = s \ T := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hv : v = a <;> simp [hv, ha]
      rw [hsdiff, Finset.prod_insert haT]
      ring

private lemma one_sub_mul_le_pow_real {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have hnn : 0 ≤ (n : ℝ) * (ε * ε) := mul_nonneg (Nat.cast_nonneg n) (mul_nonneg h0 h0)
    have h1m : 0 ≤ 1 - ε := by linarith
    have hmul : (1 - (n : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ n * (1 - ε) :=
      mul_le_mul_of_nonneg_right ih h1m
    linarith

private lemma pow_le_one_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (k : ℕ) : x ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc x ^ k * x ≤ 1 * x := mul_le_mul_of_nonneg_right ih h0
      _ = x := one_mul x
      _ ≤ 1 := h1

private lemma pow_le_pow_of_le_one_real {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  calc x ^ a * x ^ k ≤ x ^ a * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one_real h0 h1 k) (pow_nonneg h0 a)
    _ = x ^ a := mul_one _

private lemma finset_prod_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa1 := h1 a (Finset.mem_insert_self a s)
    have hps0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hps1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hfa1 hps0
      _ = ∏ i ∈ s, f i := one_mul _
      _ ≤ 1 := hps1

private lemma finset_prod_le_const_pow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    {c : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i) (hc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hfa0 := h0 a (Finset.mem_insert_self a s)
    have hfac := hc a (Finset.mem_insert_self a s)
    have hc0 : 0 ≤ c := le_trans hfa0 hfac
    have hps0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hps := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hc i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfac hps hps0 hc0

private lemma sum_option_real {α : Type} [Fintype α] [DecidableEq α] (f : Option α → ℝ) :
    ∑ x : Option α, f x = f none + ∑ a : α, f (some a) := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (none : Option α))]
  congr 1
  refine Finset.sum_bij (fun (x : Option α) (hx : x ∈ Finset.univ.erase none) =>
      x.get (Option.isSome_iff_ne_none.mpr (Finset.mem_erase.mp hx).1))
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      cases x₁ with
      | none => exact absurd rfl (Finset.mem_erase.mp hx₁).1
      | some a₁ =>
        cases x₂ with
        | none => exact absurd rfl (Finset.mem_erase.mp hx₂).1
        | some a₂ => exact congrArg some h)
    (fun a _ => ⟨some a, Finset.mem_erase.mpr ⟨Option.some_ne_none a, Finset.mem_univ _⟩, rfl⟩)
    (fun x hx => by
      cases x with
      | none => exact absurd rfl (Finset.mem_erase.mp hx).1
      | some a => rfl)

private lemma exists_min_card {α : Type} [DecidableEq α] {S : Finset (Finset α)}
    (hS : S.Nonempty) :
    ∃ B ∈ S, ∀ B' ∈ S, B.card ≤ B'.card := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert A S' _ ih =>
    by_cases hne : S'.Nonempty
    · obtain ⟨B, hB, hmin⟩ := ih hne
      by_cases hle : A.card ≤ B.card
      · refine ⟨A, Finset.mem_insert_self A S', ?_⟩
        intro B' hB'
        rcases Finset.mem_insert.mp hB' with rfl | hB'S
        · exact le_rfl
        · exact le_trans hle (hmin B' hB'S)
      · refine ⟨B, Finset.mem_insert_of_mem hB, ?_⟩
        intro B' hB'
        rcases Finset.mem_insert.mp hB' with rfl | hB'S
        · omega
        · exact hmin B' hB'S
    · refine ⟨A, Finset.mem_insert_self A S', ?_⟩
      intro B' hB'
      rcases Finset.mem_insert.mp hB' with rfl | hB'S
      · exact le_rfl
      · exact absurd ⟨B', hB'S⟩ hne

private instance instDecIsSingleCComp {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] (G : SemiMarkovianGraph V U) (C : Finset V) :
    Decidable (G.IsSingleCComp C) :=
  decidable_of_iff (C ≠ ∅ ∧ ∀ x ∈ C, ∀ y ∈ C, y ∈ G.ccompOf C x) (by
    unfold SemiMarkovianGraph.IsSingleCComp
    rw [Finset.nonempty_iff_ne_empty])

private def piSplitEquiv {U α : Type} [DecidableEq U] (A : Finset U) :
    (U → α) ≃ (({ u : U // u ∈ A } → α) × ({ u : U // u ∉ A } → α)) where
  toFun f := (fun u => f u.1, fun u => f u.1)
  invFun p u := if h : u ∈ A then p.1 ⟨u, h⟩ else p.2 ⟨u, h⟩
  left_inv f := by
    funext u
    by_cases h : u ∈ A
    · exact dite_eq_left h
    · exact dite_eq_right h
  right_inv p :=
    Prod.ext
      (funext fun u => dite_eq_left u.2)
      (funext fun u => dite_eq_right u.2)

private lemma prod_split_sub {U : Type} [Fintype U] [DecidableEq U]
    (A : Finset U) (g : U → ℝ) :
    ∏ u : U, g u = (∏ u : { u : U // u ∈ A }, g u.1) * (∏ u : { u : U // u ∉ A }, g u.1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U => u ∈ A) g]
  congr 1
  · refine Finset.prod_bij (fun (u : U) (hu : u ∈ Finset.univ.filter (fun u : U => u ∈ A)) =>
        (⟨u, (Finset.mem_filter.mp hu).2⟩ : { u : U // u ∈ A }))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨u, hu⟩ _ => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun (u : U) (hu : u ∈ Finset.univ.filter (fun u : U => u ∉ A)) =>
        (⟨u, (Finset.mem_filter.mp hu).2⟩ : { u : U // u ∉ A }))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun ⟨u, hu⟩ _ => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)
      (fun _ _ => rfl)

/-- Under a product distribution `∏ u : U, pU u (lat u)`, the expectation of two functions depending
on disjoint coordinate subsets `A` and `B` factors into the product of their expectations. -/
private lemma expect_mul_disjoint_support {U α : Type} [Fintype U] [DecidableEq U]
    [Fintype α] [Nonempty α]
    (pU : U → α → ℝ) (hpU_sum : ∀ u : U, ∑ x : α, pU u x = 1)
    (A : Finset U) (f g : (U → α) → ℝ)
    (hf : ∀ l₁ l₂, (∀ u ∈ A, l₁ u = l₂ u) → f l₁ = f l₂)
    (hg : ∀ l₁ l₂, (∀ u, u ∉ A → l₁ u = l₂ u) → g l₁ = g l₂) :
    ∑ l : U → α, (f l * g l) * (∏ u : U, pU u (l u)) =
      (∑ l : U → α, f l * (∏ u : U, pU u (l u))) *
      (∑ l : U → α, g l * (∏ u : U, pU u (l u))) := by
  let e := piSplitEquiv (α := α) A
  have h1 : ∀ (h : (U → α) → ℝ),
      ∑ l : U → α, h l * (∏ u : U, pU u (l u)) =
        ∑ p : ({ u : U // u ∈ A } → α), ∑ q : ({ u : U // u ∉ A } → α),
          h (e.symm (p, q)) *
            ((∏ u : { u : U // u ∈ A }, pU u.1 (p u)) *
             (∏ u : { u : U // u ∉ A }, pU u.1 (q u))) := by
    intro h
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    congr 1
    rw [prod_split_sub A (fun u => pU u (e.symm (p, q) u))]
    congr 1
    · apply Finset.prod_congr rfl; intro u _
      exact congrArg (pU u.1) (dite_eq_left u.2)
    · apply Finset.prod_congr rfl; intro u _
      exact congrArg (pU u.1) (dite_eq_right u.2)
  have hsumP : ∑ p : ({ u : U // u ∈ A } → α), ∏ u : { u : U // u ∈ A }, pU u.1 (p u) = 1 := by
    rw [← Fintype.prod_sum (fun (u : { u : U // u ∈ A }) x => pU u.1 x)]
    exact Finset.prod_eq_one (fun u _ => hpU_sum u.1)
  have hsumQ : ∑ q : ({ u : U // u ∉ A } → α), ∏ u : { u : U // u ∉ A }, pU u.1 (q u) = 1 := by
    rw [← Fintype.prod_sum (fun (u : { u : U // u ∉ A }) x => pU u.1 x)]
    exact Finset.prod_eq_one (fun u _ => hpU_sum u.1)
  let a₀ : α := Classical.arbitrary α
  let p₀ : { u : U // u ∈ A } → α := fun _ => a₀
  let q₀ : { u : U // u ∉ A } → α := fun _ => a₀
  have hf_eq : ∀ p q, f (e.symm (p, q)) = f (e.symm (p, q₀)) := fun p q =>
    hf _ _ (fun u hu => by rw [show e.symm (p, q) u = p ⟨u, hu⟩ from dite_eq_left hu,
      show e.symm (p, q₀) u = p ⟨u, hu⟩ from dite_eq_left hu])
  have hg_eq : ∀ p q, g (e.symm (p, q)) = g (e.symm (p₀, q)) := fun p q =>
    hg _ _ (fun u hu => by rw [show e.symm (p, q) u = q ⟨u, hu⟩ from dite_eq_right hu,
      show e.symm (p₀, q) u = q ⟨u, hu⟩ from dite_eq_right hu])
  rw [h1 (fun l => f l * g l), h1 f, h1 g]
  have hF : (∑ p : { u : U // u ∈ A } → α, ∑ q : { u : U // u ∉ A } → α,
        f (e.symm (p, q)) * ((∏ u : { u : U // u ∈ A }, pU u.1 (p u)) *
          (∏ u : { u : U // u ∉ A }, pU u.1 (q u)))) =
      ∑ p : { u : U // u ∈ A } → α,
        f (e.symm (p, q₀)) * (∏ u : { u : U // u ∈ A }, pU u.1 (p u)) := by
    apply Finset.sum_congr rfl; intro p _
    have hrew : ∀ q, f (e.symm (p, q)) * ((∏ u : { u : U // u ∈ A }, pU u.1 (p u)) *
          (∏ u : { u : U // u ∉ A }, pU u.1 (q u))) =
        (f (e.symm (p, q₀)) * (∏ u : { u : U // u ∈ A }, pU u.1 (p u))) *
          (∏ u : { u : U // u ∉ A }, pU u.1 (q u)) := fun q => by
      rw [hf_eq p q]; ring
    simp_rw [hrew, ← Finset.mul_sum, hsumQ, mul_one]
  have hG : (∑ p : { u : U // u ∈ A } → α, ∑ q : { u : U // u ∉ A } → α,
        g (e.symm (p, q)) * ((∏ u : { u : U // u ∈ A }, pU u.1 (p u)) *
          (∏ u : { u : U // u ∉ A }, pU u.1 (q u)))) =
      ∑ q : { u : U // u ∉ A } → α,
        g (e.symm (p₀, q)) * (∏ u : { u : U // u ∉ A }, pU u.1 (q u)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q _
    have hrew : ∀ p, g (e.symm (p, q)) * ((∏ u : { u : U // u ∈ A }, pU u.1 (p u)) *
          (∏ u : { u : U // u ∉ A }, pU u.1 (q u))) =
        (g (e.symm (p₀, q)) * (∏ u : { u : U // u ∉ A }, pU u.1 (q u))) *
          (∏ u : { u : U // u ∈ A }, pU u.1 (p u)) := fun p => by
      rw [hg_eq p q]; ring
    simp_rw [hrew, ← Finset.mul_sum, hsumP, mul_one]
  rw [hF, hG, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro q _
  rw [hf_eq p q, hg_eq p q]
  ring

/-- Product-distribution factorization across a finite family of functions with pairwise disjoint
coordinate supports. -/
private lemma prod_expect_disjoint_support {ι U α : Type} [DecidableEq ι]
    [Fintype U] [DecidableEq U] [Fintype α] [Nonempty α]
    (pU : U → α → ℝ) (hpU_sum : ∀ u : U, ∑ x : α, pU u x = 1)
    (I : Finset ι) (supp : ι → Finset U) (f : ι → (U → α) → ℝ)
    (hsupp : ∀ i ∈ I, ∀ l₁ l₂, (∀ u ∈ supp i, l₁ u = l₂ u) → f i l₁ = f i l₂)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (supp i) (supp j)) :
    ∑ l : U → α, (∏ i ∈ I, f i l) * (∏ u : U, pU u (l u)) =
      ∏ i ∈ I, ∑ l : U → α, f i l * (∏ u : U, pU u (l u)) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    rw [← Fintype.prod_sum pU]
    exact Finset.prod_eq_one (fun u _ => hpU_sum u)
  | @insert a I ha ih =>
    have hprod_eq : ∀ l : U → α, (∏ i ∈ insert a I, f i l) = f a l * ∏ i ∈ I, f i l :=
      fun l => Finset.prod_insert ha
    simp_rw [hprod_eq]
    rw [Finset.prod_insert ha]
    rw [expect_mul_disjoint_support pU hpU_sum (supp a) (f a) (fun l => ∏ i ∈ I, f i l)
      (hsupp a (Finset.mem_insert_self a I))
      (fun l₁ l₂ heq => Finset.prod_congr rfl (fun i hi =>
        hsupp i (Finset.mem_insert_of_mem hi) l₁ l₂ (fun u hu => by
          apply heq u
          intro hua
          have hne : a ≠ i := fun h => ha (h ▸ hi)
          exact Finset.disjoint_left.mp
            (hdisj a (Finset.mem_insert_self a I) i (Finset.mem_insert_of_mem hi) hne) hua hu)))]
    congr 1
    exact ih (fun i hi => hsupp i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)

private lemma crossScope_q_empty {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (o : ObsAssign D) :
    M.q ∅ o = 1 := by
  have hd := M.districtFactor ∅ o
  have hc : G.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
  rw [hc, Finset.prod_empty] at hd
  exact hd

private lemma crossScope_q_le_one {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (C : Finset V) (o : ObsAssign D) :
    M.q C o ≤ 1 := by
  have hanc : G.ancIn C ∅ = ∅ := by ext v; simp [SemiMarkovianGraph.mem_ancIn_iff]
  have hm := M.ancMarginal (Finset.empty_subset C) hanc o
  rw [Finset.sdiff_empty, crossScope_q_empty] at hm
  rw [← hm]
  unfold sumOverSet
  exact Finset.single_le_sum (f := fun o' => M.q C o')
    (fun o' _ => le_of_lt (M.pos C o'))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ o, fun _ _ => rfl⟩)

/-- Summing out any vertex subset `E` from the product of its own CPTs `∏ v ∈ E, N.pV v o' lat`
yields `1`, by reverse-topological sink elimination. -/
private lemma sumOverSet_elim_set {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {D' : ObsDomain V}
    (N : CausalModel G D') (lat : ∀ u, N.DomU u) (E : Finset V) (o : ObsAssign D') :
    sumOverSet E (fun o' => ∏ v ∈ E, N.pV v o' lat) o = 1 := by
  induction hn : E.card generalizing E o with
  | zero =>
    have hE : E = ∅ := Finset.card_eq_zero.mp hn
    subst hE
    simp [sumOverSet_empty]
  | succ n ih =>
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hwE, hwsink⟩ := G.exists_sink_of_nonempty hne
    have hsp : E = E.erase w ∪ {w} := by
      ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
      by_cases hv : v = w
      · subst hv; simp [hwE]
      · simp [hv]
    have hdisj : Disjoint (E.erase w) {w} := by simp
    conv_lhs => arg 1; rw [hsp]
    rw [sumOverSet_union_disjoint hdisj]
    have hinner : ∀ o' : ObsAssign D',
        sumOverSet {w} (fun o'' => ∏ v ∈ E, N.pV v o'' lat) o' =
          ∏ v ∈ E.erase w, N.pV v o' lat := by
      intro o'
      rw [sumOverSet_singleton_eq]
      have hterm : ∀ val : D'.Dom w,
          (∏ v ∈ E, N.pV v (Function.update o' w val) lat) =
            N.pV w (Function.update o' w val) lat * (∏ v ∈ E.erase w, N.pV v o' lat) := by
        intro val
        rw [← Finset.mul_prod_erase E (fun v => N.pV v (Function.update o' w val) lat) hwE]
        congr 1
        apply Finset.prod_congr rfl
        intro v hv
        have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
        have hvE : v ∈ E := (Finset.mem_erase.mp hv).2
        exact N.pV_local v _ _ lat lat
          (Function.update_of_ne hvw val o')
          (fun p hp => Function.update_of_ne (fun hpw => by subst hpw; exact hwsink v hvE hp) val o')
          (fun _ _ => rfl)
      simp_rw [hterm, ← Finset.sum_mul, N.pV_sum_one w o' lat, one_mul]
    rw [sumOverSet_congr (fun o' _ => hinner o')]
    have hcard : (E.erase w).card = n := by
      rw [Finset.card_erase_of_mem hwE, hn]; omega
    exact ih (E.erase w) o hcard

end ElemHelpers

/-! ==========================================================================
## Section 2 — Structural Predicates, Erasure-Augmented Domain, & Local Settings
========================================================================== -/

section ErasureDomain

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- `UpstreamMarkovian G Up`: `Up` is an upstream Markovian DAG feeding `Res = univ \ Up`:
(i) no bidirected edge meets `Up`, and
(ii) no directed edge enters `Up` from outside `Up`. -/
def UpstreamMarkovian (G : SemiMarkovianGraph V U) (Up : Finset V) : Prop :=
  (∀ u : U, G.uChild₁ u ∉ Up ∧ G.uChild₂ u ∉ Up) ∧
  (∀ x y : V, G.dir x y → y ∈ Up → x ∈ Up)

/-- `UpstreamHeightOne G Up`: `Up` is upstream Markovian and the residual subgraph `Res = univ \ Up`
has directed height at most `1` (no directed path `a → b → c` inside `Res`). -/
def UpstreamHeightOne (G : SemiMarkovianGraph V U) (Up : Finset V) : Prop :=
  UpstreamMarkovian G Up ∧
  ∀ a b c : V, a ∉ Up → b ∉ Up → c ∉ Up → G.dir a b → G.dir b c → False

/-- `ResidualArrowsParalleled G Up`: `Up` is upstream Markovian and every directed arrow `a → b`
inside `Res = univ \ Up` has a parallel bidirected edge `HasBiEdge G a b`. -/
def ResidualArrowsParalleled (G : SemiMarkovianGraph V U) (Up : Finset V) : Prop :=
  UpstreamMarkovian G Up ∧
  ∀ a b : V, a ∉ Up → b ∉ Up → G.dir a b → HasBiEdge G a b

/-- `IsCompleteBidir G`: every pair of distinct observed vertices is connected by a bidirected edge. -/
def IsCompleteBidir (G : SemiMarkovianGraph V U) : Prop :=
  ∀ a b : V, a ≠ b → HasBiEdge G a b

/-- Value type at vertex `v` in the erasure-augmented domain: `D.Dom v` on `Up`,
`Option (D.Dom v)` on `Res = univ \ Up`. -/
def AugDomVal (D : ObsDomain V) (Up : Finset V) (v : V) : Type :=
  if v ∈ Up then D.Dom v else Option (D.Dom v)

/-- Erasure-augmented observed domain keeping `Up` on `D.Dom v` and adding one erasure state
`none` on every residual vertex `v ∉ Up`. -/
def augDom (D : ObsDomain V) (Up : Finset V) : ObsDomain V where
  Dom := AugDomVal D Up
  fin v := by unfold AugDomVal; split_ifs <;> infer_instance
  dec v := by unfold AugDomVal; split_ifs <;> infer_instance
  nonempty v := by unfold AugDomVal; split_ifs <;> infer_instance

/-- Type equivalence `(augDom D Up).Dom v ≃ D.Dom v` for an upstream vertex `v ∈ Up`. -/
def upEquiv {D : ObsDomain V} {Up : Finset V} {v : V} (hv : v ∈ Up) :
    (augDom D Up).Dom v ≃ D.Dom v :=
  Equiv.cast (by simp only [augDom, AugDomVal, hv, ↓reduceIte])

/-- Type equivalence `(augDom D Up).Dom v ≃ Option (D.Dom v)` for a residual vertex `v ∉ Up`. -/
def resEquiv {D : ObsDomain V} {Up : Finset V} {v : V} (hv : v ∉ Up) :
    (augDom D Up).Dom v ≃ Option (D.Dom v) :=
  Equiv.cast (by simp only [augDom, AugDomVal, hv, ↓reduceIte])

/-- An augmented assignment `o` is active (non-erased) at vertex `v`. Automatically true on `Up`. -/
def IsActiveAt {D : ObsDomain V} {Up : Finset V} (o : ObsAssign (augDom D Up)) (v : V) : Prop :=
  ∀ hv : v ∉ Up, (resEquiv hv (o v)).isSome = true

private instance instDecIsActiveAt {D : ObsDomain V} {Up : Finset V}
    (o : ObsAssign (augDom D Up)) (v : V) : Decidable (IsActiveAt o v) := by
  unfold IsActiveAt
  by_cases hv : v ∈ Up
  · exact isTrue (fun h => absurd hv h)
  · exact decidable_of_iff ((resEquiv hv (o v)).isSome = true)
      ⟨fun h _ => h, fun h => h hv⟩

/-- Project an augmented assignment to `ObsAssign D`, filling erased residual sites with an
arbitrary default value. -/
noncomputable def toOrig {D : ObsDomain V} {Up : Finset V}
    (o : ObsAssign (augDom D Up)) : ObsAssign D :=
  fun v =>
    if hv : v ∈ Up then upEquiv hv (o v)
    else (resEquiv hv (o v)).getD (Classical.arbitrary (D.Dom v))

/-- Embed an original assignment `o : ObsAssign D` as an all-active augmented assignment. -/
def ofOrig {D : ObsDomain V} {Up : Finset V}
    (o : ObsAssign D) : ObsAssign (augDom D Up) :=
  fun v =>
    if hv : v ∈ Up then (upEquiv hv).symm (o v)
    else (resEquiv hv).symm (some (o v))

omit [Fintype V] in
private lemma toOrig_ofOrig {D : ObsDomain V} {Up : Finset V} (o : ObsAssign D) :
    toOrig (Up := Up) (ofOrig o) = o := by
  funext v
  unfold toOrig ofOrig
  by_cases hv : v ∈ Up
  · rw [dite_eq_left hv, dite_eq_left hv, Equiv.apply_symm_apply]
  · rw [dite_eq_right hv, dite_eq_right hv, Equiv.apply_symm_apply]; rfl

omit [Fintype V] in
private lemma isActiveAt_ofOrig {D : ObsDomain V} {Up : Finset V} (o : ObsAssign D) (v : V) :
    IsActiveAt (ofOrig (Up := Up) o) v := by
  intro hv
  unfold ofOrig
  rw [dite_eq_right hv, Equiv.apply_symm_apply]; rfl

omit [Fintype V] in
private lemma isActiveAt_of_mem_up {D : ObsDomain V} {Up : Finset V}
    (o : ObsAssign (augDom D Up)) {v : V} (hv : v ∈ Up) :
    IsActiveAt o v :=
  fun h => absurd hv h

omit [Fintype V] in
private lemma resEquiv_eq_some_toOrig {D : ObsDomain V} {Up : Finset V}
    {o : ObsAssign (augDom D Up)} {v : V} (hv : v ∉ Up) (hact : IsActiveAt o v) :
    resEquiv hv (o v) = some (toOrig o v) := by
  have hs := hact hv
  cases h : resEquiv hv (o v) with
  | none => rw [h] at hs; simp at hs
  | some a =>
    have ht : toOrig o v = a := by
      unfold toOrig
      rw [dite_eq_right hv, h]; rfl
    rw [ht]

omit [Fintype V] in
private lemma resEquiv_eq_none_of_not_active {D : ObsDomain V} {Up : Finset V}
    {o : ObsAssign (augDom D Up)} {v : V} (hv : v ∉ Up) (hnot : ¬ IsActiveAt o v) :
    resEquiv hv (o v) = none := by
  cases h : resEquiv hv (o v) with
  | none => rfl
  | some a =>
    exfalso
    apply hnot
    intro hv'
    rw [h]; rfl

omit [Fintype V] in
private lemma toOrig_update_up {D : ObsDomain V} {Up : Finset V}
    (o : ObsAssign (augDom D Up)) {v : V} (hv : v ∈ Up) (a : D.Dom v) :
    toOrig (Function.update o v ((upEquiv hv).symm a)) = Function.update (toOrig o) v a := by
  funext w
  by_cases h : w = v
  · subst h
    unfold toOrig
    rw [dite_eq_left hv, Function.update_self, Function.update_self, Equiv.apply_symm_apply]
  · unfold toOrig
    rw [Function.update_of_ne h, Function.update_of_ne h]

omit [Fintype V] in
private lemma toOrig_update_res_some {D : ObsDomain V} {Up : Finset V}
    (o : ObsAssign (augDom D Up)) {v : V} (hv : v ∉ Up) (a : D.Dom v) :
    toOrig (Function.update o v ((resEquiv hv).symm (some a))) = Function.update (toOrig o) v a := by
  funext w
  by_cases h : w = v
  · subst h
    unfold toOrig
    rw [dite_eq_right hv, Function.update_self, Function.update_self, Equiv.apply_symm_apply]; rfl
  · unfold toOrig
    rw [Function.update_of_ne h, Function.update_of_ne h]

omit [Fintype V] in
private lemma toOrig_congr_at {D : ObsDomain V} {Up : Finset V}
    {o₁ o₂ : ObsAssign (augDom D Up)} {v : V} (h : o₁ v = o₂ v) :
    toOrig o₁ v = toOrig o₂ v := by
  unfold toOrig
  by_cases hv : v ∈ Up
  · rw [dite_eq_left hv, dite_eq_left hv, h]
  · rw [dite_eq_right hv, dite_eq_right hv, h]

/-- Summing a function of `toOrig o'` restricted to active values on `Z` over the augmented domain
equals summing over `Z` in the original domain `D`. -/
private lemma sumOverSet_active_eq_orig {D : ObsDomain V} {Up : Finset V}
    (Z : Finset V) (f : ObsAssign D → ℝ) (o : ObsAssign (augDom D Up)) :
    sumOverSet Z (fun o' => if ∀ v ∈ Z, IsActiveAt o' v then f (toOrig o') else 0) o =
      sumOverSet Z f (toOrig o) := by
  induction Z using Finset.induction_on generalizing o with
  | empty =>
    rw [sumOverSet_empty, sumOverSet_empty]
    rw [ite_eq_left (fun _ h => absurd h (Finset.notMem_empty _))]
  | @insert w Z hw ih =>
    rw [sumOverSet_insert hw, sumOverSet_insert hw]
    by_cases hwUp : w ∈ Up
    · rw [← Equiv.sum_comp (upEquiv hwUp).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [← toOrig_update_up o hwUp a, ← ih]
      apply sumOverSet_congr; intro o' ho'
      have hact_w : IsActiveAt o' w := isActiveAt_of_mem_up o' hwUp
      have hiff : (∀ v ∈ insert w Z, IsActiveAt o' v) ↔ (∀ v ∈ Z, IsActiveAt o' v) := by
        constructor
        · intro h v hv; exact h v (Finset.mem_insert_of_mem hv)
        · intro h v hv
          rcases Finset.mem_insert.mp hv with rfl | hvZ
          · exact hact_w
          · exact h v hvZ
      by_cases hZ : ∀ v ∈ Z, IsActiveAt o' v
      · rw [ite_eq_left (hiff.mpr hZ), ite_eq_left hZ]
      · rw [ite_eq_right (fun h => hZ (hiff.mp h)), ite_eq_right hZ]
    · rw [← Equiv.sum_comp (resEquiv hwUp).symm, sum_option_real]
      have hnone : sumOverSet Z
          (fun o' => if ∀ v ∈ insert w Z, IsActiveAt o' v then f (toOrig o') else 0)
          (Function.update o w ((resEquiv hwUp).symm none)) = 0 := by
        have hzero : ∀ o', AgreeOn (Finset.univ \ Z) o'
            (Function.update o w ((resEquiv hwUp).symm none)) →
            (if ∀ v ∈ insert w Z, IsActiveAt o' v then f (toOrig o') else 0) = 0 := by
          intro o' ho'
          apply ite_eq_right
          intro hall
          have hw_in : w ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
          have how : o' w = (resEquiv hwUp).symm none := by
            rw [ho' w hw_in, Function.update_self]
          have hact := hall w (Finset.mem_insert_self w Z) hwUp
          rw [how, Equiv.apply_symm_apply] at hact
          simp at hact
        rw [sumOverSet_congr hzero]
        unfold sumOverSet; simp
      rw [hnone, zero_add]
      apply Finset.sum_congr rfl; intro a _
      rw [← toOrig_update_res_some o hwUp a, ← ih]
      apply sumOverSet_congr; intro o' ho'
      have hw_in : w ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
      have hact_w : IsActiveAt o' w := by
        intro hw'
        rw [ho' w hw_in, Function.update_self, Equiv.apply_symm_apply]; rfl
      have hiff : (∀ v ∈ insert w Z, IsActiveAt o' v) ↔ (∀ v ∈ Z, IsActiveAt o' v) := by
        constructor
        · intro h v hv; exact h v (Finset.mem_insert_of_mem hv)
        · intro h v hv
          rcases Finset.mem_insert.mp hv with rfl | hvZ
          · exact hact_w
          · exact h v hvZ
      by_cases hZ : ∀ v ∈ Z, IsActiveAt o' v
      · rw [ite_eq_left (hiff.mpr hZ), ite_eq_left hZ]
      · rw [ite_eq_right (fun h => hZ (hiff.mp h)), ite_eq_right hZ]

/-- **Inclusion–Exclusion for Erased Reports (`qxy_eq_all_of_active_eq_subsets`):**
If two SEMs on `augDom D Up` agree on `QXY X Y_P o` for every subset `X ⊆ X_P` and every `o`
that is active on `X`, then they agree on `QXY X Y_P o` for EVERY `X ⊆ X_P` and EVERY `o`
(including arbitrary erasures in `X` and `Y_P`). -/
private lemma qxy_eq_all_of_active_eq_subsets {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up X_P Y_P : Finset V} (hDisj : Disjoint X_P Y_P)
    (N₁ N₂ : CausalModel G (augDom D Up))
    (hAct : ∀ X ⊆ X_P, ∀ o : ObsAssign (augDom D Up),
      (∀ v ∈ X, IsActiveAt o v) → N₁.QXY X Y_P o = N₂.QXY X Y_P o) :
    ∀ X ⊆ X_P, ∀ o : ObsAssign (augDom D Up), N₁.QXY X Y_P o = N₂.QXY X Y_P o := by
  suffices h : ∀ n : ℕ, ∀ X ⊆ X_P, ∀ o : ObsAssign (augDom D Up),
      (X.filter (fun v => ¬ IsActiveAt o v)).card ≤ n → N₁.QXY X Y_P o = N₂.QXY X Y_P o by
    intro X hX o
    exact h (X.filter (fun v => ¬ IsActiveAt o v)).card X hX o le_rfl
  intro n
  induction n with
  | zero =>
    intro X hX o hcard
    apply hAct X hX o
    intro v hv
    by_contra hnot
    have hmem : v ∈ X.filter (fun v => ¬ IsActiveAt o v) := Finset.mem_filter.mpr ⟨hv, hnot⟩
    have hpos : 0 < (X.filter (fun v => ¬ IsActiveAt o v)).card := Finset.card_pos.mpr ⟨v, hmem⟩
    omega
  | succ n ih =>
    intro X hX o hcard
    by_cases h0 : (X.filter (fun v => ¬ IsActiveAt o v)).card = 0
    · exact ih X hX o (by omega)
    · have hne : (X.filter (fun v => ¬ IsActiveAt o v)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨w, hwF⟩ := hne
      have hwX : w ∈ X := (Finset.mem_filter.mp hwF).1
      have hwNot : ¬ IsActiveAt o w := (Finset.mem_filter.mp hwF).2
      have hwRes : w ∉ Up := fun hUp => hwNot (isActiveAt_of_mem_up o hUp)
      have hDisjX : Disjoint X Y_P := Disjoint.mono_left hX hDisj
      have hmarg : ∀ N : CausalModel G (augDom D Up),
          N.QXY X Y_P o +
            ∑ a : D.Dom w, N.QXY X Y_P (Function.update o w ((resEquiv hwRes).symm (some a))) =
          N.QXY (X.erase w) Y_P o := by
        intro N
        have hm := QXY_marginal N (Finset.singleton_subset_iff.mpr hwX) hDisjX o
        rw [← sumOverSet_eq_sumOver, sumOverSet_singleton_eq,
            show X \ {w} = X.erase w from by ext v; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]] at hm
        rw [← hm, ← Equiv.sum_comp (resEquiv hwRes).symm, sum_option_real]
        congr 1
        have hnone : (resEquiv hwRes).symm none = o w := by
          have := resEquiv_eq_none_of_not_active hwRes hwNot
          rw [← this, Equiv.symm_apply_apply]
        rw [hnone, Function.update_eq_self]
      have hEr_sub : X.erase w ⊆ X_P := Finset.Subset.trans (Finset.erase_subset w X) hX
      have hEr_card : ((X.erase w).filter (fun v => ¬ IsActiveAt o v)).card ≤ n := by
        have hsub : (X.erase w).filter (fun v => ¬ IsActiveAt o v) =
            (X.filter (fun v => ¬ IsActiveAt o v)).erase w := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hsub, Finset.card_erase_of_mem hwF]
        omega
      have hEq_er : N₁.QXY (X.erase w) Y_P o = N₂.QXY (X.erase w) Y_P o :=
        ih (X.erase w) hEr_sub o hEr_card
      have hEq_some : ∀ a : D.Dom w,
          N₁.QXY X Y_P (Function.update o w ((resEquiv hwRes).symm (some a))) =
          N₂.QXY X Y_P (Function.update o w ((resEquiv hwRes).symm (some a))) := by
        intro a
        apply ih X hX _
        have hsub : X.filter (fun v => ¬ IsActiveAt (Function.update o w ((resEquiv hwRes).symm (some a))) v) ⊆
            (X.filter (fun v => ¬ IsActiveAt o v)).erase w := by
          intro v hv
          have hvX := (Finset.mem_filter.mp hv).1
          have hvNot := (Finset.mem_filter.mp hv).2
          have hvw : v ≠ w := by
            intro heq; subst heq; apply hvNot
            intro hw'; rw [Function.update_self, Equiv.apply_symm_apply]; rfl
          refine Finset.mem_erase.mpr ⟨hvw, Finset.mem_filter.mpr ⟨hvX, ?_⟩⟩
          intro hact
          apply hvNot
          intro hv'
          rw [Function.update_of_ne hvw]
          exact hact hv'
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hwF] at hle
        omega
      have h1 := hmarg N₁
      have h2 := hmarg N₂
      have hsum_eq :
          (∑ a : D.Dom w, N₁.QXY X Y_P (Function.update o w ((resEquiv hwRes).symm (some a)))) =
          (∑ a : D.Dom w, N₂.QXY X Y_P (Function.update o w ((resEquiv hwRes).symm (some a)))) :=
        Finset.sum_congr rfl (fun a _ => hEq_some a)
      linarith

/-- Decomposition of `M.q H o` across upstream `H ∩ Up` and residual `H \ Up` when `Up` has no
incident bidirected edges. -/
private lemma crossScope_q_split_up_res {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V} (hUp : UpstreamMarkovian G Up)
    (M : CrossScopeDistrictModel G D) (H : Finset V) (o : ObsAssign D) :
    M.q H o = (∏ v ∈ H ∩ Up, M.q {v} o) * (∏ C ∈ G.ccomps (H \ Up), M.q C o) := by
  have hNoUp : ∀ S₁ S₂ : Finset V, S₁ ⊆ Up → NoCrossLatent G S₁ S₂ := by
    intro S₁ S₂ hS₁ u ⟨⟨x, hx, hux⟩, _⟩
    rcases hux with h1 | h2
    · exact (hUp.1 u).1 (h1 ▸ hS₁ hx)
    · exact (hUp.1 u).2 (h2 ▸ hS₁ hx)
  have hU : H = (H ∩ Up) ∪ (H \ Up) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hv : v ∈ Up <;> simp [hv]
  have hDisj : Disjoint (H ∩ Up) (H \ Up) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hU]
  rw [crossScope_q_union_of_noCrossLatent M hDisj
      (hNoUp (H ∩ Up) (H \ Up) Finset.inter_subset_right) o,
      M.districtFactor (H \ Up) o]
  congr 1
  have hUpProd : ∀ S : Finset V, S ⊆ Up → M.q S o = ∏ v ∈ S, M.q {v} o := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [crossScope_q_empty]
    | @insert a S ha ih =>
      intro hSub
      have haUp : ({a} : Finset V) ⊆ Up :=
        Finset.singleton_subset_iff.mpr (hSub (Finset.mem_insert_self a S))
      have hSUp : S ⊆ Up := Finset.Subset.trans (Finset.subset_insert a S) hSub
      have hDisjA : Disjoint ({a} : Finset V) S := Finset.disjoint_singleton_left.mpr ha
      rw [Finset.prod_insert ha, ← ih hSUp,
          show insert a S = {a} ∪ S from (Finset.singleton_union a S).symm,
          crossScope_q_union_of_noCrossLatent M hDisjA (hNoUp {a} S haUp) o]
  exact hUpProd (H ∩ Up) Finset.inter_subset_right

/-- Original directed-parent tuple domain at vertex `v`. -/
abbrev OrigPaDom (G : SemiMarkovianGraph V U) (D : ObsDomain V) (v : V) : Type :=
  ∀ w : G.pa v, D.Dom w.1

/-- Consistency of an independent local-setting tuple `(a, s)` on `C`: all copies of a shared parent
agree, and every parent inside `C` matches `a`. -/
def IsConsistent {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (C : Finset V) (a : ObsAssign D) (s : ∀ v : V, OrigPaDom G D v) : Prop :=
  (∀ v₁ ∈ C, ∀ v₂ ∈ C, ∀ (w : V) (h1 : w ∈ G.pa v₁) (h2 : w ∈ G.pa v₂),
    s v₁ ⟨w, h1⟩ = s v₂ ⟨w, h2⟩) ∧
  (∀ v ∈ C, ∀ w ∈ C, ∀ (h : w ∈ G.pa v), s v ⟨w, h⟩ = a w)

private instance instDecIsConsistent {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (C : Finset V) (a : ObsAssign D) (s : ∀ v : V, OrigPaDom G D v) :
    Decidable (IsConsistent C a s) := by
  unfold IsConsistent
  infer_instance

/-- Canonical full observed assignment glued from `(a, s)` on `C ∪ paSet G C`. -/
noncomputable def glueAssign {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (C : Finset V) (a : ObsAssign D) (s : ∀ v : V, OrigPaDom G D v) : ObsAssign D :=
  fun w =>
    if w ∈ C then a w
    else if hwPa : ∃ v ∈ C, w ∈ G.pa v then
      let v := Classical.choose hwPa
      let hv := Classical.choose_spec hwPa
      s v ⟨w, hv.2⟩
    else Classical.arbitrary (D.Dom w)

private lemma glueAssign_eq_on_C {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {C : Finset V} {a : ObsAssign D} {s : ∀ v : V, OrigPaDom G D v}
    {w : V} (hw : w ∈ C) :
    glueAssign C a s w = a w := by
  unfold glueAssign
  exact ite_eq_left hw

private lemma glueAssign_eq_pa {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {C : Finset V} {a : ObsAssign D} {s : ∀ v : V, OrigPaDom G D v}
    (hCon : IsConsistent C a s) {v w : V} (hv : v ∈ C) (hw : w ∈ G.pa v) :
    glueAssign C a s w = s v ⟨w, hw⟩ := by
  unfold glueAssign
  by_cases hwC : w ∈ C
  · rw [ite_eq_left hwC]
    exact (hCon.2 v hv w hwC hw).symm
  · rw [ite_eq_right hwC]
    have hex : ∃ v' ∈ C, w ∈ G.pa v' := ⟨v, hv, hw⟩
    rw [dite_eq_left hex]
    have hsp := Classical.choose_spec hex
    exact hCon.1 (Classical.choose hex) hsp.1 v hv w hsp.2 hw

/-- Extended connected kernel table `extQ M C a s`: equals `M.q C (glueAssign C a s)` on consistent
tuples and `1/2` on inconsistent tuples. -/
noncomputable def extQ {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D)
    (C : Finset V) (a : ObsAssign D) (s : ∀ v : V, OrigPaDom G D v) : ℝ :=
  if IsConsistent C a s then M.q C (glueAssign C a s) else (1 : ℝ) / 2

private lemma extQ_pos {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (C : Finset V) (a : ObsAssign D)
    (s : ∀ v : V, OrigPaDom G D v) : 0 < extQ M C a s := by
  unfold extQ
  split_ifs
  · exact M.pos C _
  · norm_num

private lemma extQ_le_one {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CrossScopeDistrictModel G D) (C : Finset V) (a : ObsAssign D)
    (s : ∀ v : V, OrigPaDom G D v) : extQ M C a s ≤ 1 := by
  unfold extQ
  split_ifs
  · exact crossScope_q_le_one M C _
  · norm_num

private lemma extQ_local {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M : CrossScopeDistrictModel G D} (hLoc : IsParentLocal M)
    (C : Finset V) {a₁ a₂ : ObsAssign D} {s₁ s₂ : ∀ v : V, OrigPaDom G D v}
    (ha : ∀ v ∈ C, a₁ v = a₂ v) (hs : ∀ v ∈ C, s₁ v = s₂ v) :
    extQ M C a₁ s₁ = extQ M C a₂ s₂ := by
  have hiff : IsConsistent C a₁ s₁ ↔ IsConsistent C a₂ s₂ := by
    unfold IsConsistent
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · intro v₁ hv₁ v₂ hv₂ w hw1 hw2
      rw [← hs v₁ hv₁, ← hs v₂ hv₂]; exact h1 v₁ hv₁ v₂ hv₂ w hw1 hw2
    · intro v hv w hw hpa
      rw [← hs v hv, ← ha w hw]; exact h2 v hv w hw hpa
    · intro v₁ hv₁ v₂ hv₂ w hw1 hw2
      rw [hs v₁ hv₁, hs v₂ hv₂]; exact h1 v₁ hv₁ v₂ hv₂ w hw1 hw2
    · intro v hv w hw hpa
      rw [hs v hv, ha w hw]; exact h2 v hv w hw hpa
  unfold extQ
  by_cases hC1 : IsConsistent C a₁ s₁
  · have hC2 : IsConsistent C a₂ s₂ := hiff.mp hC1
    rw [ite_eq_left hC1, ite_eq_left hC2]
    apply hLoc C
    intro w hw
    rcases Finset.mem_union.mp hw with hwC | hwPa
    · rw [glueAssign_eq_on_C hwC, glueAssign_eq_on_C hwC, ha w hwC]
    · rcases mem_paSet_iff.mp hwPa with ⟨v, hvC, hdir⟩
      have hmem : w ∈ G.pa v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdir⟩
      rw [glueAssign_eq_pa hC1 hvC hmem, glueAssign_eq_pa hC2 hvC hmem, hs v hvC]
  · have hC2 : ¬ IsConsistent C a₂ s₂ := fun h => hC1 (hiff.mpr h)
    rw [ite_eq_right hC1, ite_eq_right hC2]

private lemma extQ_consistent_eq {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M : CrossScopeDistrictModel G D} (hLoc : IsParentLocal M)
    (C : Finset V) (o : ObsAssign D) :
    extQ M C o (fun _ w => o w.1) = M.q C o := by
  have hCon : IsConsistent (G := G) C o (fun _ w => o w.1) :=
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  unfold extQ
  rw [ite_eq_left hCon]
  apply hLoc C
  intro w hw
  rcases Finset.mem_union.mp hw with hwC | hwPa
  · exact glueAssign_eq_on_C hwC
  · rcases mem_paSet_iff.mp hwPa with ⟨v, hvC, hdir⟩
    have hmem : w ∈ G.pa v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdir⟩
    exact glueAssign_eq_pa hCon hvC hmem

end ErasureDomain

/-! ==========================================================================
## Section 3 — Connected-Table Moment Realization & Strict Positivity Engine
========================================================================== -/

section MomentEngine

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Non-dependent label type indexing finite connected cells `(C, a_C, s_C)` with an extra `none`
padding element so `Fintype.card ≥ 2` unconditionally. -/
def LabType (V : Type) (Act SetDom : V → Type) : Type :=
  Option ((V → Bool) × (∀ v : V, Act v) × (∀ v : V, SetDom v))

instance instFintypeLabType {V : Type} [Fintype V] [DecidableEq V] {Act SetDom : V → Type}
    [∀ v, Fintype (Act v)] [∀ v, Fintype (SetDom v)] :
    Fintype (LabType V Act SetDom) :=
  inferInstanceAs (Fintype (Option ((V → Bool) × (∀ v : V, Act v) × (∀ v : V, SetDom v))))

noncomputable instance instDecEqLabType {V : Type} {Act SetDom : V → Type} :
    DecidableEq (LabType V Act SetDom) :=
  Classical.decEq _

instance instNonemptyLabType {V : Type} {Act SetDom : V → Type} :
    Nonempty (LabType V Act SetDom) :=
  ⟨Option.none⟩

/-- Boolean indicator mask of a `Finset V`. -/
def maskOf (C : Finset V) : V → Bool :=
  fun v => decide (v ∈ C)

omit [Fintype V] in
private lemma maskOf_injective : Function.Injective (maskOf (V := V)) := by
  intro C₁ C₂ h
  ext v
  have hv := congrFun h v
  simp only [maskOf, decide_eq_decide] at hv
  exact hv

/-- Canonical extension of an active tuple `a` outside `C` using `Classical.arbitrary`. -/
noncomputable def canonA {Act : V → Type} [∀ v, Nonempty (Act v)]
    (C : Finset V) (a : ∀ v : V, Act v) : ∀ v : V, Act v :=
  fun v => if v ∈ C then a v else Classical.arbitrary (Act v)

/-- Canonical extension of a local-setting tuple `s` outside `C` using `Classical.arbitrary`. -/
noncomputable def canonS {SetDom : V → Type} [∀ v, Nonempty (SetDom v)]
    (C : Finset V) (s : ∀ v : V, SetDom v) : ∀ v : V, SetDom v :=
  fun v => if v ∈ C then s v else Classical.arbitrary (SetDom v)

omit [Fintype V] in
private lemma canonA_eq_on {Act : V → Type} [∀ v, Nonempty (Act v)]
    (C : Finset V) (a : ∀ v : V, Act v) {v : V} (hv : v ∈ C) :
    canonA C a v = a v := ite_eq_left hv

omit [Fintype V] in
private lemma canonS_eq_on {SetDom : V → Type} [∀ v, Nonempty (SetDom v)]
    (C : Finset V) (s : ∀ v : V, SetDom v) {v : V} (hv : v ∈ C) :
    canonS C s v = s v := ite_eq_left hv

omit [Fintype V] in
private lemma canonA_idem {Act : V → Type} [∀ v, Nonempty (Act v)]
    (C : Finset V) (a : ∀ v : V, Act v) :
    canonA C (canonA C a) = canonA C a := by
  funext v; unfold canonA
  by_cases hv : v ∈ C
  · rw [ite_eq_left hv, ite_eq_left hv]
  · rw [ite_eq_right hv, ite_eq_right hv]

omit [Fintype V] in
private lemma canonS_idem {SetDom : V → Type} [∀ v, Nonempty (SetDom v)]
    (C : Finset V) (s : ∀ v : V, SetDom v) :
    canonS C (canonS C s) = canonS C s := by
  funext v; unfold canonS
  by_cases hv : v ∈ C
  · rw [ite_eq_left hv, ite_eq_left hv]
  · rw [ite_eq_right hv, ite_eq_right hv]

private lemma card_labType_ge_two {Act SetDom : V → Type}
    [∀ v, Fintype (Act v)] [∀ v, DecidableEq (Act v)] [∀ v, Nonempty (Act v)]
    [∀ v, Fintype (SetDom v)] [∀ v, DecidableEq (SetDom v)] [∀ v, Nonempty (SetDom v)] :
    2 ≤ Fintype.card (LabType V Act SetDom) := by
  let t₀ : LabType V Act SetDom := Option.none
  let t₁ : LabType V Act SetDom :=
    Option.some (maskOf ∅, fun v => Classical.arbitrary (Act v), fun v => Classical.arbitrary (SetDom v))
  have hne : t₀ ≠ t₁ := fun h => by
    change (Option.none : Option _) = Option.some _ at h
    cases h
  have hsub : ({t₀, t₁} : Finset (LabType V Act SetDom)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, Finset.card_univ] at hcard
  exact hcard

/-- All bidirected edges incident to at least one vertex in `C`. -/
def uTouch (G : SemiMarkovianGraph V U) (C : Finset V) : Finset U :=
  C.biUnion G.uPa

/-- Edge-matching multiplicity `d_C = (k ^ (h_C - 1))⁻¹` where `h_C = max 1 |uTouch G C|`. -/
noncomputable def edgeMult (G : SemiMarkovianGraph V U) (k : ℕ) (C : Finset V) : ℝ :=
  ((k : ℝ) ^ (max 1 (uTouch G C).card - 1))⁻¹

private lemma edgeMult_pos (G : SemiMarkovianGraph V U) {k : ℕ} (hk : 1 ≤ k) (C : Finset V) :
    0 < edgeMult G k C := by
  unfold edgeMult
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact inv_pos.mpr (pow_pos hk_pos _)

private lemma edgeMult_le_one (G : SemiMarkovianGraph V U) {k : ℕ} (hk : 1 ≤ k) (C : Finset V) :
    edgeMult G k C ≤ 1 := by
  unfold edgeMult
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hpow : (1 : ℝ) ≤ (k : ℝ) ^ (max 1 (uTouch G C).card - 1) := one_le_pow₀ hk_ge1
  rw [inv_eq_one_div, div_le_one (pow_pos hk_pos _)]
  exact hpow

private lemma edgeMult_ge_min (G : SemiMarkovianGraph V U) {k : ℕ} (hk : 1 ≤ k) (C : Finset V) :
    ((k : ℝ) ^ Fintype.card U)⁻¹ ≤ edgeMult G k C := by
  unfold edgeMult
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hexp : max 1 (uTouch G C).card - 1 ≤ Fintype.card U := by
    have hle : (uTouch G C).card ≤ Fintype.card U := Finset.card_le_univ _
    omega
  have hpow : (k : ℝ) ^ (max 1 (uTouch G C).card - 1) ≤ (k : ℝ) ^ Fintype.card U :=
    pow_le_pow_right₀ hk_ge1 hexp
  rw [inv_eq_one_div, inv_eq_one_div, div_le_div_iff₀ (pow_pos hk_pos _) (pow_pos hk_pos _)]
  linarith

/-- **Engine Lemma 1A (`singleLabel_connectedMoments`):**
Descending-cardinality realization of any unaveraged connected-moment table `T C a s` on a padded
finite label set `LabAll` (via an embedding `emb : LabType V Act SetDom ↪ LabAll`).
Each label admits at most ONE active outcome per `(v, sv)`, with row sum at most `λ`. -/
private theorem singleLabel_connectedMoments
    (G : SemiMarkovianGraph V U) (Res : Finset V)
    (Act SetDom : V → Type)
    [∀ v, Fintype (Act v)] [∀ v, DecidableEq (Act v)] [∀ v, Nonempty (Act v)]
    [∀ v, Fintype (SetDom v)] [∀ v, DecidableEq (SetDom v)] [∀ v, Nonempty (SetDom v)]
    (LabAll : Type) [Fintype LabAll] [DecidableEq LabAll]
    (emb : LabType V Act SetDom ↪ LabAll)
    (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1 / 2)
    (T : Finset V → (∀ v : V, Act v) → (∀ v : V, SetDom v) → ℝ)
    (hT_loc : ∀ C a s, T C (canonA C a) (canonS C s) = T C a s)
    (hT_lo : ∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s,
      (Fintype.card LabAll : ℝ) * lam ^ (C.card * (C.card + 1)) < T C a s)
    (hT_hi : ∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s,
      T C a s ≤ lam ^ (C.card * C.card) / 2) :
    ∃ K : ∀ v : V, LabAll → Act v → SetDom v → ℝ,
      (∀ v t av sv, 0 ≤ K v t av sv) ∧
      (∀ v t av sv, K v t av sv ≠ 0 → t ∈ Set.range emb) ∧
      (∀ v t sv, ∑ av : Act v, K v t av sv ≤ lam) ∧
      (∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s,
        ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v) = T C a s) := by
  classical
  let k : ℕ := Fintype.card LabAll
  have hlam_le1 : lam ≤ 1 := by linarith
  -- Inductive statement over `m : ℕ`: realizes all connected `C ⊆ Res` with `Fintype.card V - m < C.card`.
  have hInd : ∀ m : ℕ, ∃ K : ∀ v : V, LabAll → Act v → SetDom v → ℝ,
      (∀ v t av sv, 0 ≤ K v t av sv) ∧
      (∀ v t av sv, K v t av sv ≠ 0 →
        ∃ (C : Finset V) (a : ∀ v, Act v) (s : ∀ v, SetDom v),
          C ⊆ Res ∧ G.IsSingleCComp C ∧ Fintype.card V - m < C.card ∧
          a = canonA C a ∧ s = canonS C s ∧
          t = emb (some (maskOf C, a, s)) ∧ v ∈ C ∧ av = a v ∧ sv = s v ∧
          K v t av sv ≤ lam ^ C.card) ∧
      (∀ C, C ⊆ Res → G.IsSingleCComp C → Fintype.card V - m < C.card → ∀ a s,
        ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v) = T C a s) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ _ _ _ => 0, fun _ _ _ _ => le_rfl, fun _ _ _ _ h => absurd rfl h, ?_⟩
      intro C _ _ hlt
      have hle : C.card ≤ Fintype.card V := Finset.card_le_univ C
      omega
    | succ m ih =>
      obtain ⟨Kp, hKp_nn, hKp_supp, hKp_mom⟩ := ih
      let j : ℕ := Fintype.card V - m
      by_cases hj0 : j = 0
      · have hsub : Fintype.card V - (m + 1) = Fintype.card V - m := by omega
        rw [hsub]
        exact ⟨Kp, hKp_nn, hKp_supp, hKp_mom⟩
      · have hj_pos : 1 ≤ j := by omega
        have hsub : Fintype.card V - (m + 1) = j - 1 := by omega
        -- Residual function for size-`j` connected components
        let R : Finset V → (∀ v, Act v) → (∀ v, SetDom v) → ℝ :=
          fun C a s => T C a s - ∑ t : LabAll, ∏ v ∈ C, Kp v t (a v) (s v)
        -- Bound every `Kp` contribution on a size-`j` component `C`
        have hKp_bound : ∀ C, C ⊆ Res → G.IsSingleCComp C → C.card = j →
            ∀ (a : ∀ v, Act v) (s : ∀ v, SetDom v),
            0 ≤ ∑ t : LabAll, ∏ v ∈ C, Kp v t (a v) (s v) ∧
            ∑ t : LabAll, ∏ v ∈ C, Kp v t (a v) (s v) ≤
              (k : ℝ) * lam ^ (j * (j + 1)) := by
          intro C _ _ hCj a s
          constructor
          · exact Finset.sum_nonneg (fun t _ => Finset.prod_nonneg (fun v _ => hKp_nn v t (a v) (s v)))
          · have hterm : ∀ t : LabAll, ∏ v ∈ C, Kp v t (a v) (s v) ≤ lam ^ (j * (j + 1)) := by
              intro t
              by_cases h0 : ∏ v ∈ C, Kp v t (a v) (s v) = 0
              · rw [h0]; exact pow_nonneg (le_of_lt hlam_pos) _
              · have hfac : ∀ v ∈ C, Kp v t (a v) (s v) ≤ lam ^ (j + 1) := by
                  intro v hv
                  have hne : Kp v t (a v) (s v) ≠ 0 := fun hz =>
                    h0 (Finset.prod_eq_zero hv hz)
                  obtain ⟨C', _, _, _, _, hgt, _, _, _, _, _, _, hleC'⟩ := hKp_supp v t (a v) (s v) hne
                  have hj1 : j + 1 ≤ C'.card := by omega
                  exact le_trans hleC' (pow_le_pow_of_le_one_real (le_of_lt hlam_pos) hlam_le1 hj1)
                have hpr := finset_prod_le_const_pow C (fun v => Kp v t (a v) (s v))
                  (fun v _ => hKp_nn v t (a v) (s v)) hfac
                rw [hCj, ← pow_mul, mul_comm (j + 1) j] at hpr
                exact hpr
            calc ∑ t : LabAll, ∏ v ∈ C, Kp v t (a v) (s v)
                ≤ ∑ _t : LabAll, lam ^ (j * (j + 1)) := Finset.sum_le_sum (fun t _ => hterm t)
              _ = (k : ℝ) * lam ^ (j * (j + 1)) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        -- Predicate picking out a valid newly-assigned size-`j` label
        let IsNewLab (t : LabAll) : Prop :=
          ∃ (C : Finset V) (a : ∀ v, Act v) (s : ∀ v, SetDom v),
            C ⊆ Res ∧ G.IsSingleCComp C ∧ C.card = j ∧
            a = canonA C a ∧ s = canonS C s ∧
            t = emb (some (maskOf C, a, s))
        -- Unique unpacking of a size-`j` label
        have hNew_uniq : ∀ {C₁ C₂ : Finset V} {a₁ a₂ : ∀ v, Act v} {s₁ s₂ : ∀ v, SetDom v},
            emb (some (maskOf C₁, a₁, s₁)) = emb (some (maskOf C₂, a₂, s₂)) →
            C₁ = C₂ ∧ a₁ = a₂ ∧ s₁ = s₂ := by
          intro C₁ C₂ a₁ a₂ s₁ s₂ heq
          have h1 := Option.some.inj (emb.injective heq)
          have hC : C₁ = C₂ := maskOf_injective (congrArg Prod.fst h1)
          have h2 := congrArg Prod.snd h1
          exact ⟨hC, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
        -- Define `Knew`
        let Knew : ∀ v : V, LabAll → Act v → SetDom v → ℝ := fun v t av sv =>
          if ht : IsNewLab t then
            let C := Classical.choose ht
            let a := Classical.choose (Classical.choose_spec ht)
            let s := Classical.choose (Classical.choose_spec (Classical.choose_spec ht))
            let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ht))
            if v ∈ C ∧ av = a v ∧ sv = s v then
              if v = Classical.choose hspec.2.1.1 then
                R C a s / (lam ^ j) ^ (j - 1)
              else
                lam ^ j
            else 0
          else Kp v t av sv
        -- Clean evaluation lemma for `Knew` on any size-`j` label
        have hKnew_on_new : ∀ (C : Finset V) (hRes : C ⊆ Res) (hConn : G.IsSingleCComp C)
            (hCj : C.card = j) (a : ∀ v, Act v) (s : ∀ v, SetDom v)
            (ha : a = canonA C a) (hs : s = canonS C s) (v : V) (av : Act v) (sv : SetDom v),
            Knew v (emb (some (maskOf C, a, s))) av sv =
              if v ∈ C ∧ av = a v ∧ sv = s v then
                if v = Classical.choose hConn.1 then
                  R C a s / (lam ^ j) ^ (j - 1)
                else lam ^ j
              else 0 := by
          intro C hRes hConn hCj a s ha hs v av sv
          have ht : IsNewLab (emb (some (maskOf C, a, s))) :=
            ⟨C, a, s, hRes, hConn, hCj, ha, hs, rfl⟩
          dsimp only [Knew]
          rw [dite_eq_left ht]
          have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ht))
          obtain ⟨hCeq, haeq, hseq⟩ := hNew_uniq hsp.2.2.2.2.2.symm
          have hch : Classical.choose hsp.2.1.1 = Classical.choose hConn.1 := by
            have h : ∀ {C₁ C₂ : Finset V} (h1 : C₁.Nonempty) (h2 : C₂.Nonempty),
                C₁ = C₂ → Classical.choose h1 = Classical.choose h2 := by
              rintro C₁ _ h1 h2 rfl; rfl
            exact h hsp.2.1.1 hConn.1 hCeq
          rw [hch, hseq, haeq, hCeq]
        have hKnew_on_old : ∀ v t av sv, ¬ IsNewLab t → Knew v t av sv = Kp v t av sv := by
          intro v t av sv hnt
          dsimp only [Knew]
          rw [dite_eq_right hnt]
        -- Residual bounds for size-`j` components
        have hR_bounds : ∀ (C : Finset V) (hRes : C ⊆ Res) (hConn : G.IsSingleCComp C)
            (hCj : C.card = j) (a : ∀ v, Act v) (s : ∀ v, SetDom v),
            0 < R C a s ∧ R C a s / (lam ^ j) ^ (j - 1) ≤ lam ^ j := by
          intro C hRes hConn hCj a s
          have hlo := hT_lo C hRes hConn a s
          have hhi := hT_hi C hRes hConn a s
          have hbd := hKp_bound C hRes hConn hCj a s
          rw [hCj] at hlo hhi
          have hR_pos : 0 < R C a s := by dsimp only [R]; linarith
          have hR_le : R C a s ≤ lam ^ (j * j) / 2 := by dsimp only [R]; linarith
          have hden_pos : 0 < (lam ^ j) ^ (j - 1) := pow_pos (pow_pos hlam_pos j) (j - 1)
          have hpow_eq : (lam ^ j) ^ (j - 1) * lam ^ j = lam ^ (j * j) := by
            rw [← pow_succ, Nat.sub_add_cancel hj_pos, ← pow_mul]
          refine ⟨hR_pos, ?_⟩
          rw [div_le_iff₀ hden_pos]
          have hpos_jj : 0 < lam ^ (j * j) := pow_pos hlam_pos (j * j)
          calc R C a s ≤ lam ^ (j * j) / 2 := hR_le
            _ ≤ lam ^ (j * j) := by linarith
            _ = (lam ^ j) ^ (j - 1) * lam ^ j := hpow_eq.symm
            _ = lam ^ j * (lam ^ j) ^ (j - 1) := mul_comm _ _
        refine ⟨Knew, ?_, ?_, ?_⟩
        · -- Nonnegativity
          intro v t av sv
          by_cases ht : IsNewLab t
          · rcases ht with ⟨C, a, s, hRes, hConn, hCj, ha, hs, rfl⟩
            rw [hKnew_on_new C hRes hConn hCj a s ha hs]
            split_ifs
            · exact le_of_lt (div_pos (hR_bounds C hRes hConn hCj a s).1
                (pow_pos (pow_pos hlam_pos j) (j - 1)))
            · exact le_of_lt (pow_pos hlam_pos j)
            · exact le_rfl
          · rw [hKnew_on_old v t av sv ht]
            exact hKp_nn v t av sv
        · -- Support & upper bound
          intro v t av sv hne
          by_cases ht : IsNewLab t
          · rcases ht with ⟨C, a, s, hRes, hConn, hCj, ha, hs, rfl⟩
            rw [hKnew_on_new C hRes hConn hCj a s ha hs] at hne ⊢
            by_cases hmatch : v ∈ C ∧ av = a v ∧ sv = s v
            · rw [ite_eq_left hmatch]
              refine ⟨C, a, s, hRes, hConn, by omega, ha, hs, rfl, hmatch.1, hmatch.2.1, hmatch.2.2, ?_⟩
              rw [hCj]
              split_ifs
              · exact (hR_bounds C hRes hConn hCj a s).2
              · exact le_rfl
            · rw [ite_eq_right hmatch] at hne
              exact absurd rfl hne
          · rw [hKnew_on_old v t av sv ht] at hne ⊢
            obtain ⟨C, a, s, hRes, hConn, hgt, ha, hs, hteq, hvC, hav, hsv, hle⟩ :=
              hKp_supp v t av sv hne
            exact ⟨C, a, s, hRes, hConn, by omega, ha, hs, hteq, hvC, hav, hsv, hle⟩
        · -- Exact moments for `C.card > Fintype.card V - (m + 1)`
          intro C hRes hConn hgt a' s'
          by_cases hgt_old : j < C.card
          · -- Old size `C.card > j`: new labels of size `j` all give `0`!
            have hcongr : ∀ t : LabAll,
                (∏ v ∈ C, Knew v t (a' v) (s' v)) = ∏ v ∈ C, Kp v t (a' v) (s' v) := by
              intro t
              by_cases ht : IsNewLab t
              · rcases ht with ⟨C₁, a₁, s₁, hRes₁, hConn₁, hC₁j, ha₁, hs₁, rfl⟩
                have hnotSub : ¬ C ⊆ C₁ := fun hsub => by
                  have := Finset.card_le_card hsub; omega
                obtain ⟨w, hwC, hwNotC₁⟩ := Finset.not_subset.mp hnotSub
                have hL0 : Knew w (emb (some (maskOf C₁, a₁, s₁))) (a' w) (s' w) = 0 := by
                  rw [hKnew_on_new C₁ hRes₁ hConn₁ hC₁j a₁ s₁ ha₁ hs₁]
                  exact ite_eq_right (fun h => hwNotC₁ h.1)
                have hR0 : Kp w (emb (some (maskOf C₁, a₁, s₁))) (a' w) (s' w) = 0 := by
                  by_contra hne
                  obtain ⟨C₂, _, _, _, _, hgt₂, _, _, heq₂, _, _, _, _⟩ := hKp_supp w _ _ _ hne
                  obtain ⟨hCeq, _, _⟩ := hNew_uniq heq₂
                  subst hCeq; omega
                rw [Finset.prod_eq_zero hwC hL0, Finset.prod_eq_zero hwC hR0]
              · exact Finset.prod_congr rfl (fun v _ => hKnew_on_old v t (a' v) (s' v) ht)
            simp_rw [hcongr]
            exact hKp_mom C hRes hConn hgt_old a' s'
          · -- New size `C.card = j`
            have hCj : C.card = j := by omega
            let a := canonA C a'
            let s := canonS C s'
            let t₀ : LabAll := emb (some (maskOf C, a, s))
            have ha_id : a = canonA C a := (canonA_idem C a').symm
            have hs_id : s = canonS C s := (canonS_idem C s').symm
            have ht₀_new : IsNewLab t₀ := ⟨C, a, s, hRes, hConn, hCj, ha_id, hs_id, rfl⟩
            -- Value of `Knew` product at `t₀` equals `R C a s`
            have hprod_t0 : ∏ v ∈ C, Knew v t₀ (a' v) (s' v) = R C a s := by
              let v₀ : V := Classical.choose hConn.1
              have hv₀C : v₀ ∈ C := Classical.choose_spec hConn.1
              rw [← Finset.mul_prod_erase C (fun v => Knew v t₀ (a' v) (s' v)) hv₀C]
              have hv0_val : Knew v₀ t₀ (a' v₀) (s' v₀) = R C a s / (lam ^ j) ^ (j - 1) := by
                rw [hKnew_on_new C hRes hConn hCj a s ha_id hs_id]
                rw [ite_eq_left ⟨hv₀C, (canonA_eq_on C a' hv₀C).symm, (canonS_eq_on C s' hv₀C).symm⟩,
                    ite_eq_left rfl]
              have hrest_val : ∀ v ∈ C.erase v₀, Knew v t₀ (a' v) (s' v) = lam ^ j := by
                intro v hv
                have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
                have hvC : v ∈ C := (Finset.mem_erase.mp hv).2
                rw [hKnew_on_new C hRes hConn hCj a s ha_id hs_id]
                rw [ite_eq_left ⟨hvC, (canonA_eq_on C a' hvC).symm, (canonS_eq_on C s' hvC).symm⟩,
                    ite_eq_right hne]
              rw [hv0_val, Finset.prod_congr rfl hrest_val, Finset.prod_const,
                  Finset.card_erase_of_mem hv₀C, hCj]
              exact div_mul_cancel₀ _ (ne_of_gt (pow_pos (pow_pos hlam_pos j) (j - 1)))
            -- Value of `Kp` product at every `IsNewLab` label is `0`
            have hKp_new_zero : ∀ t, IsNewLab t → ∏ v ∈ C, Kp v t (a' v) (s' v) = 0 := by
              intro t ht
              rcases ht with ⟨C₁, a₁, s₁, _, _, hC₁j, _, _, rfl⟩
              obtain ⟨v₀, hv₀⟩ := hConn.1
              apply Finset.prod_eq_zero hv₀
              by_contra hne
              obtain ⟨C₂, _, _, _, _, hgt₂, _, _, heq₂, _, _, _, _⟩ := hKp_supp v₀ _ _ _ hne
              obtain ⟨hCeq, _, _⟩ := hNew_uniq heq₂
              subst hCeq; omega
            -- Value of `Knew` product at every `t ≠ t₀` equals `Kp` product at `t`
            have hother_eq : ∀ t : LabAll, t ≠ t₀ →
                (∏ v ∈ C, Knew v t (a' v) (s' v)) = ∏ v ∈ C, Kp v t (a' v) (s' v) := by
              intro t hne
              by_cases ht : IsNewLab t
              · rw [hKp_new_zero t ht]
                rcases ht with ⟨C₁, a₁, s₁, hRes₁, hConn₁, hC₁j, ha₁, hs₁, rfl⟩
                by_contra hprod_ne
                have hall : ∀ v ∈ C, v ∈ C₁ ∧ a' v = a₁ v ∧ s' v = s₁ v := by
                  intro v hv
                  have hvne : Knew v (emb (some (maskOf C₁, a₁, s₁))) (a' v) (s' v) ≠ 0 :=
                    fun hz => hprod_ne (Finset.prod_eq_zero hv hz)
                  rw [hKnew_on_new C₁ hRes₁ hConn₁ hC₁j a₁ s₁ ha₁ hs₁] at hvne
                  by_contra hnm
                  rw [ite_eq_right hnm] at hvne
                  exact hvne rfl
                have hCsub : C ⊆ C₁ := fun v hv => (hall v hv).1
                have hCeq : C = C₁ := Finset.eq_of_subset_of_card_le hCsub (by omega)
                subst hCeq
                have haeq : a = a₁ := by
                  funext v
                  rw [ha₁]; dsimp only [a]; unfold canonA
                  by_cases hv : v ∈ C
                  · rw [ite_eq_left hv, ite_eq_left hv]; exact (hall v hv).2.1
                  · rw [ite_eq_right hv, ite_eq_right hv]
                have hseq : s = s₁ := by
                  funext v
                  rw [hs₁]; dsimp only [s]; unfold canonS
                  by_cases hv : v ∈ C
                  · rw [ite_eq_left hv, ite_eq_left hv]; exact (hall v hv).2.2
                  · rw [ite_eq_right hv, ite_eq_right hv]
                exact hne (by simp only [t₀, haeq, hseq])
              · exact Finset.prod_congr rfl (fun v _ => hKnew_on_old v t (a' v) (s' v) ht)
            -- Sum over `LabAll` by splitting off `t₀`
            rw [← Finset.add_sum_erase Finset.univ (fun t => ∏ v ∈ C, Knew v t (a' v) (s' v)) (Finset.mem_univ t₀),
                hprod_t0,
                Finset.sum_congr rfl (fun t ht => hother_eq t (Finset.mem_erase.mp ht).1)]
            have hKp_sum_er :
                ∑ t ∈ Finset.univ.erase t₀, ∏ v ∈ C, Kp v t (a' v) (s' v) =
                ∑ t : LabAll, ∏ v ∈ C, Kp v t (a v) (s v) := by
              have hadd := Finset.add_sum_erase Finset.univ
                (fun t => ∏ v ∈ C, Kp v t (a' v) (s' v)) (Finset.mem_univ t₀)
              rw [hKp_new_zero t₀ ht₀_new, zero_add] at hadd
              rw [hadd]
              apply Finset.sum_congr rfl; intro t _
              apply Finset.prod_congr rfl; intro v hv
              dsimp only [a, s]
              rw [canonA_eq_on C a' hv, canonS_eq_on C s' hv]
            rw [hKp_sum_er]
            dsimp only [R]
            rw [sub_add_cancel, hT_loc C a' s']
  -- Extract `m = Fintype.card V`
  obtain ⟨K, hK_nn, hK_supp, hK_mom⟩ := hInd (Fintype.card V)
  refine ⟨K, hK_nn, ?_, ?_, ?_⟩
  · intro v t av sv hne
    obtain ⟨C, a, s, _, _, _, _, _, hteq, _, _, _, _⟩ := hK_supp v t av sv hne
    exact ⟨some (maskOf C, a, s), hteq.symm⟩
  · intro v t sv
    by_cases hex : ∃ av : Act v, K v t av sv ≠ 0
    · obtain ⟨av₀, hav₀⟩ := hex
      obtain ⟨C₀, a₀, s₀, _, hConn₀, _, _, _, ht₀, _, hav₀_eq, _, hle₀⟩ := hK_supp v t av₀ sv hav₀
      have huniq : ∀ av : Act v, av ≠ av₀ → K v t av sv = 0 := by
        intro av hne
        by_contra hk
        obtain ⟨C₁, a₁, s₁, _, _, _, _, _, ht₁, _, hav₁_eq, _, _⟩ := hK_supp v t av sv hk
        have h1 := Option.some.inj (emb.injective (ht₀.symm.trans ht₁))
        have haeq : a₀ = a₁ := congrArg Prod.fst (congrArg Prod.snd h1)
        exact hne (hav₁_eq.trans (by rw [← haeq, hav₀_eq]))
      rw [Finset.sum_eq_single av₀ (fun av _ hne => huniq av hne)
          (fun h => absurd (Finset.mem_univ av₀) h)]
      have hC1 : 1 ≤ C₀.card := Finset.card_pos.mpr hConn₀.1
      calc K v t av₀ sv ≤ lam ^ C₀.card := hle₀
        _ ≤ lam ^ 1 := pow_le_pow_of_le_one_real (le_of_lt hlam_pos) hlam_le1 hC1
        _ = lam := pow_one lam
    · have hall0 : ∀ av : Act v, K v t av sv = 0 := fun av => by
        by_contra hne; exact hex ⟨av, hne⟩
      simp_rw [hall0, Finset.sum_const_zero]
      exact le_of_lt hlam_pos
  · intro C hRes hConn a s
    have hgt : Fintype.card V - Fintype.card V < C.card := by
      rw [Nat.sub_self]; exact Finset.card_pos.mpr hConn.1
    exact hK_mom C hRes hConn hgt a s

/-- All incident bidirected edge labels at vertex `v` agree. -/
def AllIncidentMatch (G : SemiMarkovianGraph V U) {LabAll : Type}
    (v : V) (lat : U → LabAll) : Prop :=
  ∀ u₁ ∈ G.uPa v, ∀ u₂ ∈ G.uPa v, lat u₁ = lat u₂

private instance instDecAllIncidentMatch (G : SemiMarkovianGraph V U)
    {LabAll : Type} [DecidableEq LabAll] (v : V) (lat : U → LabAll) :
    Decidable (AllIncidentMatch G v lat) := by
  unfold AllIncidentMatch; infer_instance

/-- Convert a single-label kernel `K` on `LabAll` into an edge-label kernel `edgeKernel`
using `AllIncidentMatch` on vertices with incident bidirected edges and a private uniform average
on isolated vertices. -/
noncomputable def edgeKernel (G : SemiMarkovianGraph V U)
    {Act SetDom : V → Type} {LabAll : Type} [Fintype LabAll] [DecidableEq LabAll]
    (K : ∀ v : V, LabAll → Act v → SetDom v → ℝ)
    (v : V) (lat : U → LabAll) (av : Act v) (sv : SetDom v) : ℝ :=
  if hv : (G.uPa v).Nonempty then
    if AllIncidentMatch G v lat then
      K v (lat (Classical.choose hv)) av sv
    else 0
  else
    ((Fintype.card LabAll : ℝ)⁻¹) * ∑ t : LabAll, K v t av sv

private lemma edgeKernel_nonneg (G : SemiMarkovianGraph V U)
    {Act SetDom : V → Type} {LabAll : Type} [Fintype LabAll] [DecidableEq LabAll]
    (K : ∀ v : V, LabAll → Act v → SetDom v → ℝ) (hK : ∀ v t av sv, 0 ≤ K v t av sv)
    (v : V) (lat : U → LabAll) (av : Act v) (sv : SetDom v) :
    0 ≤ edgeKernel G K v lat av sv := by
  unfold edgeKernel
  by_cases hv : (G.uPa v).Nonempty
  · rw [dite_eq_left hv]
    split_ifs
    · exact hK v _ av sv
    · exact le_rfl
  · rw [dite_eq_right hv]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun t _ => hK v t av sv))

private lemma edgeKernel_local (G : SemiMarkovianGraph V U)
    {Act SetDom : V → Type} {LabAll : Type} [Fintype LabAll] [DecidableEq LabAll]
    (K : ∀ v : V, LabAll → Act v → SetDom v → ℝ)
    (v : V) {l₁ l₂ : U → LabAll} (hl : ∀ u, G.uHasChild u v → l₁ u = l₂ u)
    (av : Act v) (sv : SetDom v) :
    edgeKernel G K v l₁ av sv = edgeKernel G K v l₂ av sv := by
  unfold edgeKernel
  by_cases hv : (G.uPa v).Nonempty
  · rw [dite_eq_left hv, dite_eq_left hv]
    have hmem : ∀ u, u ∈ G.uPa v → l₁ u = l₂ u := fun u hu => hl u (Finset.mem_filter.mp hu).2
    have hiff : AllIncidentMatch G v l₁ ↔ AllIncidentMatch G v l₂ := by
      unfold AllIncidentMatch
      constructor <;> intro h u₁ hu₁ u₂ hu₂
      · rw [← hmem u₁ hu₁, ← hmem u₂ hu₂]; exact h u₁ hu₁ u₂ hu₂
      · rw [hmem u₁ hu₁, hmem u₂ hu₂]; exact h u₁ hu₁ u₂ hu₂
    by_cases hm : AllIncidentMatch G v l₁
    · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm), hmem _ (Classical.choose_spec hv)]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hiff.mpr h))]
  · rw [dite_eq_right hv, dite_eq_right hv]

private lemma edgeKernel_sum_le (G : SemiMarkovianGraph V U)
    {Act SetDom : V → Type} [∀ v, Fintype (Act v)]
    {LabAll : Type} [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (K : ∀ v : V, LabAll → Act v → SetDom v → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hK_sum : ∀ v t sv, ∑ av : Act v, K v t av sv ≤ lam)
    (v : V) (lat : U → LabAll) (sv : SetDom v) :
    ∑ av : Act v, edgeKernel G K v lat av sv ≤ lam := by
  unfold edgeKernel
  by_cases hv : (G.uPa v).Nonempty
  · simp_rw [dite_eq_left hv]
    by_cases hm : AllIncidentMatch G v lat
    · simp_rw [ite_eq_left hm]; exact hK_sum v _ sv
    · simp_rw [ite_eq_right hm, Finset.sum_const_zero]; exact hlam
  · simp_rw [dite_eq_right hv]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hk_pos : (0 : ℝ) < (Fintype.card LabAll : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    calc ((Fintype.card LabAll : ℝ)⁻¹) * ∑ t : LabAll, ∑ av : Act v, K v t av sv
        ≤ ((Fintype.card LabAll : ℝ)⁻¹) * ∑ _t : LabAll, lam :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => hK_sum v t sv))
            (le_of_lt (inv_pos.mpr hk_pos))
      _ = ((Fintype.card LabAll : ℝ)⁻¹) * ((Fintype.card LabAll : ℝ) * lam) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = lam := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hk_pos), one_mul]

/-- **Engine Lemma 1B (`edgeLabel_connectedMoments`):**
For any single-label kernel `K` on `LabAll` (`k = |LabAll| ≥ 1`), the expectation of
`∏ v ∈ S, edgeKernel G K v lat (a v) (s v)` under independent uniform edge labels `lat : U → LabAll`
factors across `C ∈ G.ccomps S` as `∏ C ∈ G.ccomps S, edgeMult G k C * (k⁻¹ * ∑ t, ∏ v ∈ C, K v t (a v) (s v))`. -/
private theorem edgeLabel_connectedMoments
    (G : SemiMarkovianGraph V U)
    {Act SetDom : V → Type}
    {LabAll : Type} [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (K : ∀ v : V, LabAll → Act v → SetDom v → ℝ)
    (S : Finset V) (a : ∀ v : V, Act v) (s : ∀ v : V, SetDom v) :
    let k := Fintype.card LabAll
    ∑ lat : U → LabAll,
        (∏ v ∈ S, edgeKernel G K v lat (a v) (s v)) * (∏ _u : U, (k : ℝ)⁻¹) =
      ∏ C ∈ G.ccomps S,
        edgeMult G k C * ((k : ℝ)⁻¹ * ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v)) := by
  intro k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpU_sum : ∀ _u : U, ∑ _t : LabAll, (k : ℝ)⁻¹ = 1 := fun _ => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hk_pos)]
  -- Step 1: Factor `∏ v ∈ S` over `C ∈ G.ccomps S`
  have hprod_cc : ∀ lat : U → LabAll,
      ∏ v ∈ S, edgeKernel G K v lat (a v) (s v) =
        ∏ C ∈ G.ccomps S, ∏ v ∈ C, edgeKernel G K v lat (a v) (s v) := by
    intro lat
    conv_lhs => rw [← G.ccomps_biUnion S]
    rw [Finset.prod_biUnion (G.ccomps_pairwiseDisjoint S)]
    rfl
  simp_rw [hprod_cc]
  -- Step 2: Apply `prod_expect_disjoint_support` since `uTouch G C` are pairwise disjoint across `G.ccomps S`
  rw [prod_expect_disjoint_support (fun _ _ => (k : ℝ)⁻¹) hpU_sum (G.ccomps S)
      (uTouch G) (fun C lat => ∏ v ∈ C, edgeKernel G K v lat (a v) (s v))
      (fun C _ l₁ l₂ heq => Finset.prod_congr rfl (fun v hv =>
        edgeKernel_local G K v (fun u hu => heq u (Finset.mem_biUnion.mpr
          ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)) (a v) (s v)))
      (fun C₁ hC₁ C₂ hC₂ hne => by
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rcases Finset.mem_biUnion.mp hu₁ with ⟨v₁, hv₁, huv₁⟩
        rcases Finset.mem_biUnion.mp hu₂ with ⟨v₂, hv₂, huv₂⟩
        have hdisjC : Disjoint C₁ C₂ := G.ccomps_pairwiseDisjoint S hC₁ hC₂ hne
        have hv₂_not : v₂ ∉ C₁ := Finset.disjoint_right.mp hdisjC hv₂
        have hv₂_sdiff : v₂ ∈ S \ C₁ := Finset.mem_sdiff.mpr ⟨G.ccomps_subset hC₂ hv₂, hv₂_not⟩
        have h1 := (Finset.mem_filter.mp huv₁).2
        have h2 := (Finset.mem_filter.mp huv₂).2
        rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
        · exact hv₂_not (h2a ▸ h1a ▸ hv₁)
        · exact G.ccomp_no_cross_confounder hC₁ hv₁ hv₂_sdiff (Or.inl ⟨h1a, h2b⟩)
        · exact G.ccomp_no_cross_confounder hC₁ hv₁ hv₂_sdiff (Or.inr ⟨h2a, h1b⟩)
        · exact hv₂_not (h2b ▸ h1b ▸ hv₁))]
  -- Step 3: Evaluate each single connected component `C ∈ G.ccomps S`
  apply Finset.prod_congr rfl
  intro C hC
  have hConn : G.IsSingleCComp C := G.ccomps_isSingleCComp hC
  by_cases huC : (uTouch G C).Nonempty
  · -- Non-isolated connected component: every `v ∈ C` has `(G.uPa v).Nonempty`
    have hall_uPa : ∀ v ∈ C, (G.uPa v).Nonempty := by
      intro v hv
      rcases huC with ⟨u₀, hu₀⟩
      rcases Finset.mem_biUnion.mp hu₀ with ⟨w, hwC, hu₀w⟩
      have hpath := (G.mem_ccompOf_iff.mp (hConn.2 v hv w hwC)).2
      rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hvz, _⟩
      · exact ⟨u₀, hu₀w⟩
      · rcases hvz.2.2 with ⟨u, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl h1⟩⟩
        · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr h2⟩⟩
    -- Joint matching on all `v ∈ C` ↔ all `u ∈ uTouch G C` agree
    have hmatch_iff : ∀ lat : U → LabAll,
        (∀ v ∈ C, AllIncidentMatch G v lat) ↔
          (∀ u₁ ∈ uTouch G C, ∀ u₂ ∈ uTouch G C, lat u₁ = lat u₂) := by
      intro lat
      constructor
      · intro hall u₁ hu₁ u₂ hu₂
        rcases Finset.mem_biUnion.mp hu₁ with ⟨v₁, hv₁, huv₁⟩
        rcases Finset.mem_biUnion.mp hu₂ with ⟨v₂, hv₂, huv₂⟩
        have hpath := (G.mem_ccompOf_iff.mp (hConn.2 v₁ hv₁ v₂ hv₂)).2
        have hstep : ∀ x y, Relation.ReflTransGen (G.biAdjIn C) x y → x ∈ C →
            ∀ ux ∈ G.uPa x, ∀ uy ∈ G.uPa y, lat ux = lat uy := by
          intro x y hp
          induction hp with
          | refl =>
            intro hx ux hux uy huy
            exact hall x hx ux hux uy huy
          | @tail a b hxa hab ih =>
            intro hx ux hux ub hub
            rcases hab with ⟨haC, hbC, u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · have hua : u ∈ G.uPa a := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl h1⟩
              have hub' : u ∈ G.uPa b := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr h2⟩
              exact (ih hx ux hux u hua).trans (hall b hbC u hub' ub hub)
            · have hua : u ∈ G.uPa a := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr h2⟩
              have hub' : u ∈ G.uPa b := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl h1⟩
              exact (ih hx ux hux u hua).trans (hall b hbC u hub' ub hub)
        exact hstep v₁ v₂ hpath hv₁ u₁ huv₁ u₂ huv₂
      · intro hall v hv u₁ hu₁ u₂ hu₂
        exact hall u₁ (Finset.mem_biUnion.mpr ⟨v, hv, hu₁⟩) u₂ (Finset.mem_biUnion.mpr ⟨v, hv, hu₂⟩)
    -- Split `U` into `A := uTouch G C` and its complement
    let A := uTouch G C
    let e := piSplitEquiv (α := LabAll) A
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsumQ : ∑ q : ({ u : U // u ∉ A } → LabAll),
        ∏ _u : { u : U // u ∉ A }, (k : ℝ)⁻¹ = 1 := by
      rw [← Fintype.prod_sum (fun (_u : { u : U // u ∉ A }) (_t : LabAll) => (k : ℝ)⁻¹)]
      exact Finset.prod_eq_one (fun u _ => hpU_sum u.1)
    have hinner : ∀ p : { u : U // u ∈ A } → LabAll,
        (∑ q : { u : U // u ∉ A } → LabAll,
          (∏ v ∈ C, edgeKernel G K v (e.symm (p, q)) (a v) (s v)) *
            (∏ _u : U, (k : ℝ)⁻¹)) =
        (if ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂ then
          ∏ v ∈ C, K v (p ⟨Classical.choose huC, Classical.choose_spec huC⟩) (a v) (s v)
        else 0) * ((k : ℝ)⁻¹ ^ A.card) := by
      intro p
      have hterm : ∀ q : { u : U // u ∉ A } → LabAll,
          (∏ v ∈ C, edgeKernel G K v (e.symm (p, q)) (a v) (s v)) * (∏ _u : U, (k : ℝ)⁻¹) =
          ((if ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂ then
              ∏ v ∈ C, K v (p ⟨Classical.choose huC, Classical.choose_spec huC⟩) (a v) (s v)
            else 0) * ((k : ℝ)⁻¹ ^ A.card)) *
            (∏ _u : { u : U // u ∉ A }, (k : ℝ)⁻¹) := by
        intro q
        have hprodU : (∏ _u : U, (k : ℝ)⁻¹) =
            ((k : ℝ)⁻¹ ^ A.card) * (∏ _u : { u : U // u ∉ A }, (k : ℝ)⁻¹) := by
          rw [prod_split_sub A (fun _ => (k : ℝ)⁻¹)]
          congr 1
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        rw [hprodU]
        have hmatch_p : (∀ v ∈ C, AllIncidentMatch G v (e.symm (p, q))) ↔
            (∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂) := by
          rw [hmatch_iff]
          constructor
          · intro h u₁ u₂
            have h12 := h u₁.1 u₁.2 u₂.1 u₂.2
            rwa [show e.symm (p, q) u₁.1 = p u₁ from dite_eq_left u₁.2,
                 show e.symm (p, q) u₂.1 = p u₂ from dite_eq_left u₂.2] at h12
          · intro h u₁ hu₁ u₂ hu₂
            rw [show e.symm (p, q) u₁ = p ⟨u₁, hu₁⟩ from dite_eq_left hu₁,
                show e.symm (p, q) u₂ = p ⟨u₂, hu₂⟩ from dite_eq_left hu₂]
            exact h ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        have hprodK : (∏ v ∈ C, edgeKernel G K v (e.symm (p, q)) (a v) (s v)) =
            if ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂ then
              ∏ v ∈ C, K v (p ⟨Classical.choose huC, Classical.choose_spec huC⟩) (a v) (s v)
            else 0 := by
          by_cases hm : ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂
          · rw [ite_eq_left hm]
            have hallm := hmatch_p.mpr hm
            apply Finset.prod_congr rfl; intro v hv
            unfold edgeKernel
            rw [dite_eq_left (hall_uPa v hv), ite_eq_left (hallm v hv)]
            have hu_mem : Classical.choose (hall_uPa v hv) ∈ A :=
              Finset.mem_biUnion.mpr ⟨v, hv, Classical.choose_spec (hall_uPa v hv)⟩
            have hval : e.symm (p, q) (Classical.choose (hall_uPa v hv)) =
                p ⟨Classical.choose huC, Classical.choose_spec huC⟩ := by
              rw [show e.symm (p, q) (Classical.choose (hall_uPa v hv)) =
                  p ⟨Classical.choose (hall_uPa v hv), hu_mem⟩ from dite_eq_left hu_mem]
              exact hm _ _
            rw [hval]
          · rw [ite_eq_right hm]
            have hnm : ¬ ∀ v ∈ C, AllIncidentMatch G v (e.symm (p, q)) :=
              fun h => hm (hmatch_p.mp h)
            have hex : ∃ v ∈ C, ¬ AllIncidentMatch G v (e.symm (p, q)) := by
              by_contra hno
              exact hnm (fun v hv => by by_contra h'; exact hno ⟨v, hv, h'⟩)
            obtain ⟨v, hv, hnv⟩ := hex
            apply Finset.prod_eq_zero hv
            unfold edgeKernel
            rw [dite_eq_left (hall_uPa v hv), ite_eq_right hnv]
        rw [hprodK]; ring
      simp_rw [hterm, ← Finset.mul_sum, hsumQ, mul_one]
    simp_rw [hinner, ← Finset.sum_mul]
    -- Collapse sum over constant functions `p : A → LabAll` to `∑ t : LabAll`
    let constP : LabAll → ({ u : U // u ∈ A } → LabAll) := fun t _ => t
    have hsum_const :
        (∑ p : { u : U // u ∈ A } → LabAll,
          if ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂ then
            ∏ v ∈ C, K v (p ⟨Classical.choose huC, Classical.choose_spec huC⟩) (a v) (s v)
          else 0) =
        ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v) := by
      have hfilt :
          (∑ p : { u : U // u ∈ A } → LabAll,
            if ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂ then
              ∏ v ∈ C, K v (p ⟨Classical.choose huC, Classical.choose_spec huC⟩) (a v) (s v)
            else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : { u : U // u ∈ A } → LabAll =>
              ∀ u₁ u₂ : { u : U // u ∈ A }, p u₁ = p u₂),
            ∏ v ∈ C, K v (p ⟨Classical.choose huC, Classical.choose_spec huC⟩) (a v) (s v) := by
        rw [Finset.sum_filter]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun t _ => constP t)
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩)
        (fun t₁ _ t₂ _ h => congrFun h ⟨Classical.choose huC, Classical.choose_spec huC⟩)
        (fun p hp => ⟨p ⟨Classical.choose huC, Classical.choose_spec huC⟩, Finset.mem_univ _,
          funext fun u => (Finset.mem_filter.mp hp).2 ⟨Classical.choose huC, Classical.choose_spec huC⟩ u⟩)
        (fun _ _ => rfl)
    rw [hsum_const]
    -- Match powers of `k⁻¹`
    unfold edgeMult
    have hA_ge1 : 1 ≤ A.card := Finset.card_pos.mpr huC
    have hmax : max 1 A.card = A.card := Nat.max_eq_right hA_ge1
    rw [show uTouch G C = A from rfl, hmax]
    have hpow : ((k : ℝ) ^ (A.card - 1))⁻¹ * (k : ℝ)⁻¹ = (k : ℝ)⁻¹ ^ A.card := by
      rw [← mul_inv, ← pow_succ, Nat.sub_add_cancel hA_ge1, inv_pow]
    calc (∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v)) * (k : ℝ)⁻¹ ^ A.card
        = ((k : ℝ)⁻¹ ^ A.card) * ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v) := mul_comm _ _
      _ = (((k : ℝ) ^ (A.card - 1))⁻¹ * (k : ℝ)⁻¹) * ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v) := by
          rw [hpow]
      _ = ((k : ℝ) ^ (A.card - 1))⁻¹ * ((k : ℝ)⁻¹ * ∑ t : LabAll, ∏ v ∈ C, K v t (a v) (s v)) := by
          ring
  · -- Isolated vertex: `uTouch G C = ∅`, so `C = {v₀}` is a singleton!
    have htouch0 : uTouch G C = ∅ := Finset.not_nonempty_iff_eq_empty.mp huC
    obtain ⟨v₀, hv₀C⟩ := hConn.1
    have hC_sing : C = {v₀} := by
      ext w
      rw [Finset.mem_singleton]
      constructor
      · intro hwC
        have hpath := (G.mem_ccompOf_iff.mp (hConn.2 v₀ hv₀C w hwC)).2
        rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨z, hvz, _⟩
        · rfl
        · rcases hvz.2.2 with ⟨u, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · have huA : u ∈ uTouch G C := Finset.mem_biUnion.mpr
              ⟨v₀, hv₀C, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl h1⟩⟩
            rw [htouch0] at huA; exact absurd huA (Finset.notMem_empty u)
          · have huA : u ∈ uTouch G C := Finset.mem_biUnion.mpr
              ⟨v₀, hv₀C, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr h2⟩⟩
            rw [htouch0] at huA; exact absurd huA (Finset.notMem_empty u)
      · rintro rfl; exact hv₀C
    have hv₀_noU : ¬ (G.uPa v₀).Nonempty := by
      rintro ⟨u, hu⟩
      have huA : u ∈ uTouch G C := Finset.mem_biUnion.mpr ⟨v₀, hv₀C, hu⟩
      rw [htouch0] at huA; exact absurd huA (Finset.notMem_empty u)
    have hmult1 : edgeMult G k C = 1 := by
      unfold edgeMult; rw [htouch0, Finset.card_empty]; simp
    rw [hmult1, one_mul, hC_sing]
    simp_rw [Finset.prod_singleton]
    have hconst : ∀ lat : U → LabAll,
        edgeKernel G K v₀ lat (a v₀) (s v₀) =
          (k : ℝ)⁻¹ * ∑ t : LabAll, K v₀ t (a v₀) (s v₀) := fun lat => by
      unfold edgeKernel; exact dite_eq_right hv₀_noU
    simp_rw [hconst, ← Finset.mul_sum]
    have hsumU : ∑ _lat : U → LabAll, (∏ _u : U, (k : ℝ)⁻¹) = 1 := by
      rw [← Fintype.prod_sum (fun (_u : U) (_t : LabAll) => (k : ℝ)⁻¹)]
      exact Finset.prod_eq_one (fun u _ => hpU_sum u)
    rw [hsumU, mul_one]

/-- **Engine Theorem 1C (`edgeLabel_posRealize_connectedMoments`):**
For ANY residual subset `Res`, ANY finite active/setting alphabets `Act, SetDom`, ANY padded label
set `LabAll` (`emb : LabType V Act SetDom ↪ LabAll`), ANY positive connected table `q C a s ∈ [qmin, 1]`
depending only on `(a|_C, s|_C)`, and ANY `0 < λ < min (1/2) (qmin / (8 * k))`, there exists an
edge-local active kernel `K_eps` with:
1. Strict positivity of every active rate (`0 < K_eps v lat av sv`),
2. Strict positivity of every erasure complement (`∑ av, K_eps v lat av sv < 1`),
3. Exact all-subset active moments across ALL induced components:
   `∑ lat, (∏ v ∈ S, K_eps v lat (a v) (s v)) * (∏ u, k⁻¹) = ∏ C ∈ G.ccomps S, (edgeMult G k C * λ ^ (|C|^2) / (4 * k) * q C a s)`. -/
private theorem edgeLabel_posRealize_connectedMoments
    (G : SemiMarkovianGraph V U) (Res : Finset V)
    (Act SetDom : V → Type)
    [∀ v, Fintype (Act v)] [∀ v, DecidableEq (Act v)] [∀ v, Nonempty (Act v)]
    [∀ v, Fintype (SetDom v)] [∀ v, DecidableEq (SetDom v)] [∀ v, Nonempty (SetDom v)]
    (LabAll : Type) [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (emb : LabType V Act SetDom ↪ LabAll)
    {qmin lam : ℝ} (hqmin_pos : 0 < qmin)
    (hlam_pos : 0 < lam)
    (hlam_half : lam < 1 / 2)
    (hlam_small : lam < qmin / (8 * (Fintype.card LabAll : ℝ)))
    (q : Finset V → (∀ v : V, Act v) → (∀ v : V, SetDom v) → ℝ)
    (hq_loc : ∀ C a s, q C (canonA C a) (canonS C s) = q C a s)
    (hq_lo : ∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s, qmin ≤ q C a s)
    (hq_hi : ∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s, q C a s ≤ 1) :
    let k := Fintype.card LabAll
    ∃ K_eps : ∀ v : V, (U → LabAll) → Act v → SetDom v → ℝ,
      (∀ v l₁ l₂ av sv, (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
        K_eps v l₁ av sv = K_eps v l₂ av sv) ∧
      (∀ v lat av sv, 0 < K_eps v lat av sv) ∧
      (∀ v lat sv, ∑ av : Act v, K_eps v lat av sv < 1) ∧
      (∀ S, S ⊆ Res → ∀ a s,
        ∑ lat : U → LabAll,
            (∏ v ∈ S, K_eps v lat (a v) (s v)) * (∏ _u : U, (k : ℝ)⁻¹) =
          ∏ C ∈ G.ccomps S,
            (edgeMult G k C * lam ^ (C.card * C.card) / (4 * (k : ℝ)) * q C a s)) := by
  intro k
  have hk_ge2 : 2 ≤ k :=
    le_trans (card_labType_ge_two (V := V) (Act := Act) (SetDom := SetDom))
      (Fintype.card_le_of_injective emb emb.injective)
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_le1 : lam ≤ 1 := by linarith
  -- Target connected moment `g C a s`
  let g : Finset V → (∀ v : V, Act v) → (∀ v : V, SetDom v) → ℝ :=
    fun C a s => edgeMult G k C * lam ^ (C.card * C.card) / (4 * (k : ℝ)) * q C a s
  let uAct : Finset V → ℝ := fun T => ∏ v ∈ T, ((Fintype.card (Act v) : ℝ)⁻¹)
  have huAct_pos : ∀ T, 0 < uAct T := fun T =>
    Finset.prod_pos (fun v _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  have huAct_le1 : ∀ T, uAct T ≤ 1 := fun T =>
    finset_prod_le_one T (fun v => (Fintype.card (Act v) : ℝ)⁻¹)
      (fun v _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun v _ => by
        have hc : (1 : ℝ) ≤ (Fintype.card (Act v) : ℝ) := by
          exact_mod_cast (Fintype.card_pos (α := Act v))
        rw [inv_eq_one_div, div_le_one (by linarith)]
        exact hc)
  -- Uniform positive lower bound `gmin` for `g C a s`
  let gmin : ℝ := ((k : ℝ) ^ Fintype.card U)⁻¹ * lam ^ (Fintype.card V * Fintype.card V) /
      (4 * (k : ℝ)) * qmin
  have hgmin_pos : 0 < gmin := by
    dsimp only [gmin]
    have h1 : 0 < ((k : ℝ) ^ Fintype.card U)⁻¹ := inv_pos.mpr (pow_pos hk_pos _)
    have h2 : 0 < lam ^ (Fintype.card V * Fintype.card V) := pow_pos hlam_pos _
    have h3 : (0 : ℝ) < 4 * (k : ℝ) := by linarith
    exact mul_pos (div_pos (mul_pos h1 h2) h3) hqmin_pos
  have hg_ge_gmin : ∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s, gmin ≤ g C a s := by
    intro C hRes hConn a s
    dsimp only [gmin, g]
    have h1 := edgeMult_ge_min G hk_ge1 C
    have h2 : lam ^ (Fintype.card V * Fintype.card V) ≤ lam ^ (C.card * C.card) := by
      apply pow_le_pow_of_le_one_real (le_of_lt hlam_pos) hlam_le1
      have hle := Finset.card_le_univ C
      exact Nat.mul_le_mul hle hle
    have h3 := hq_lo C hRes hConn a s
    have h2nn : 0 ≤ lam ^ (Fintype.card V * Fintype.card V) := pow_nonneg (le_of_lt hlam_pos) _
    have h4k : (0 : ℝ) < 4 * (k : ℝ) := by linarith
    have hmul1 : ((k : ℝ) ^ Fintype.card U)⁻¹ * lam ^ (Fintype.card V * Fintype.card V) ≤
        edgeMult G k C * lam ^ (C.card * C.card) :=
      mul_le_mul h1 h2 h2nn (le_of_lt (edgeMult_pos G hk_ge1 C))
    have hdiv : ((k : ℝ) ^ Fintype.card U)⁻¹ * lam ^ (Fintype.card V * Fintype.card V) / (4 * (k : ℝ)) ≤
        edgeMult G k C * lam ^ (C.card * C.card) / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_right hmul1 (le_of_lt h4k)
    exact mul_le_mul hdiv h3 (le_of_lt hqmin_pos)
      (le_of_lt (div_pos (mul_pos (edgeMult_pos G hk_ge1 C) (pow_pos hlam_pos _)) h4k))
  -- Choose common small positive `ε`
  let eps : ℝ := min (1 / (3 * ((Fintype.card V : ℝ) + 1)))
                     (gmin / (3 * (2 : ℝ) ^ Fintype.card V))
  have heps_pos : 0 < eps := by
    dsimp only [eps]
    apply lt_min
    · exact one_div_pos.mpr (by positivity)
    · exact div_pos hgmin_pos (by positivity)
  have heps_lt_half : eps < 1 / 2 := by
    have hle := min_le_left (1 / (3 * ((Fintype.card V : ℝ) + 1)))
      (gmin / (3 * (2 : ℝ) ^ Fintype.card V))
    have h1 : 1 / (3 * ((Fintype.card V : ℝ) + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      linarith
    exact lt_of_le_of_lt hle h1
  have heps_le1 : eps ≤ 1 := by linarith
  have h1me_pow_gt_half : ∀ S : Finset V, (1 : ℝ) / 2 < (1 - eps) ^ S.card := by
    intro S
    have hbern := one_sub_mul_le_pow_real (le_of_lt heps_pos) heps_le1 S.card
    have hle := min_le_left (1 / (3 * ((Fintype.card V : ℝ) + 1)))
      (gmin / (3 * (2 : ℝ) ^ Fintype.card V))
    have hS_le : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ S
    have hmul : (S.card : ℝ) * eps < 1 / 2 := by
      have hden : (0 : ℝ) < 3 * ((Fintype.card V : ℝ) + 1) := by positivity
      calc (S.card : ℝ) * eps
          ≤ (Fintype.card V : ℝ) * (1 / (3 * ((Fintype.card V : ℝ) + 1))) :=
            mul_le_mul hS_le hle (le_of_lt heps_pos) (Nat.cast_nonneg _)
        _ < 1 / 2 := by
            rw [mul_one_div, div_lt_div_iff₀ hden (by norm_num)]
            have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
            linarith
    linarith
  have heps_err_bound : (2 : ℝ) ^ Fintype.card V * eps < gmin / 2 := by
    have hle := min_le_right (1 / (3 * ((Fintype.card V : ℝ) + 1)))
      (gmin / (3 * (2 : ℝ) ^ Fintype.card V))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := pow_pos (by norm_num) _
    have h2ne : (2 : ℝ) ^ Fintype.card V ≠ 0 := ne_of_gt h2pos
    calc (2 : ℝ) ^ Fintype.card V * eps
        ≤ (2 : ℝ) ^ Fintype.card V * (gmin / (3 * (2 : ℝ) ^ Fintype.card V)) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt h2pos)
      _ = gmin / 3 := by field_simp [h2ne]
      _ < gmin / 2 := by linarith
  -- Ascending induction on `n` constructing the corrected moments `m C a s` for `C.card ≤ n`
  have hAsc : ∀ n : ℕ, ∃ m : Finset V → (∀ v : V, Act v) → (∀ v : V, SetDom v) → ℝ,
      (∀ C a s, m C (canonA C a) (canonS C s) = m C a s) ∧
      (∀ C, C ⊆ Res → G.IsSingleCComp C → C.card ≤ n → ∀ a s,
        lam ^ (C.card * (C.card + 1)) < m C a s ∧
        m C a s ≤ lam ^ (C.card * C.card) / (2 * (k : ℝ))) ∧
      (∀ S, S ⊆ Res → G.IsSingleCComp S → S.card ≤ n → ∀ a s,
        ∑ T ∈ S.powerset,
            eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
              (∏ C ∈ G.ccomps T, edgeMult G k C * m C a s) = g S a s) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ _ => 0, fun _ _ _ => rfl, ?_, ?_⟩
      · intro C _ hConn hle
        have hpos := Finset.card_pos.mpr hConn.1; omega
      · intro S _ hConn hle
        have hpos := Finset.card_pos.mpr hConn.1; omega
    | succ n ih =>
      obtain ⟨mp, hmp_loc, hmp_bd, hmp_eq⟩ := ih
      let Eerr : Finset V → (∀ v : V, Act v) → (∀ v : V, SetDom v) → ℝ := fun S a s =>
        ∑ T ∈ S.powerset.erase S,
          eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
            (∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s)
      let mnew : Finset V → (∀ v : V, Act v) → (∀ v : V, SetDom v) → ℝ := fun S a s =>
        if S.card = n + 1 then
          (g S a s - Eerr S a s) / ((1 - eps) ^ S.card * edgeMult G k S)
        else mp S a s
      have hEerr_loc : ∀ S a s, Eerr S (canonA S a) (canonS S s) = Eerr S a s := by
        intro S a s
        dsimp only [Eerr]
        apply Finset.sum_congr rfl; intro T hT
        congr 1
        apply Finset.prod_congr rfl; intro C hC
        have hCS : C ⊆ S := Finset.Subset.trans (G.ccomps_subset hC)
          (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT))
        have hca : canonA C (canonA S a) = canonA C a := by
          funext v; unfold canonA
          by_cases hv : v ∈ C
          · rw [ite_eq_left hv, ite_eq_left (hCS hv), ite_eq_left hv]
          · rw [ite_eq_right hv, ite_eq_right hv]
        have hcs : canonS C (canonS S s) = canonS C s := by
          funext v; unfold canonS
          by_cases hv : v ∈ C
          · rw [ite_eq_left hv, ite_eq_left (hCS hv), ite_eq_left hv]
          · rw [ite_eq_right hv, ite_eq_right hv]
        rw [← hmp_loc C (canonA S a) (canonS S s), ← hmp_loc C a s, hca, hcs]
      have hEerr_bd : ∀ S, S ⊆ Res → G.IsSingleCComp S → S.card = n + 1 → ∀ a s,
          0 ≤ Eerr S a s ∧ Eerr S a s < g S a s / 2 := by
        intro S hRes hConn hSn a s
        have hterm : ∀ T ∈ S.powerset.erase S,
            0 ≤ eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
                  (∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s) ∧
            eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
                  (∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s) ≤ eps := by
          intro T hT
          have hTne : T ≠ S := (Finset.mem_erase.mp hT).1
          have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
          have hTlt : T.card < S.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
          have hdiff_ge1 : 1 ≤ (S \ T).card :=
            Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr (fun h => hTne (Finset.Subset.antisymm hTsub h)))
          have hfac_bd : ∀ C ∈ G.ccomps T, 0 ≤ edgeMult G k C * mp C a s ∧ edgeMult G k C * mp C a s ≤ 1 := by
            intro C hC
            have hCsub : C ⊆ T := G.ccomps_subset hC
            have hCRes : C ⊆ Res := Finset.Subset.trans (Finset.Subset.trans hCsub hTsub) hRes
            have hCConn : G.IsSingleCComp C := G.ccomps_isSingleCComp hC
            have hCle : C.card ≤ n := by have := Finset.card_le_card hCsub; omega
            have hmbd := hmp_bd C hCRes hCConn hCle a s
            have hmp_pos : 0 < mp C a s := lt_trans (pow_pos hlam_pos _) hmbd.1
            have hmp_le1 : mp C a s ≤ 1 := by
              have h1 : lam ^ (C.card * C.card) ≤ 1 := pow_le_one_real (le_of_lt hlam_pos) hlam_le1 _
              have h2k : (1 : ℝ) ≤ 2 * (k : ℝ) := by
                have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
                linarith
              have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
              calc mp C a s ≤ lam ^ (C.card * C.card) / (2 * (k : ℝ)) := hmbd.2
                _ ≤ 1 := by rw [div_le_one h2k_pos]; linarith
            have hd_pos : 0 < edgeMult G k C := edgeMult_pos G hk_ge1 C
            have hd_le1 : edgeMult G k C ≤ 1 := edgeMult_le_one G hk_ge1 C
            refine ⟨mul_nonneg (le_of_lt hd_pos) (le_of_lt hmp_pos), ?_⟩
            calc edgeMult G k C * mp C a s ≤ 1 * mp C a s :=
                  mul_le_mul_of_nonneg_right hd_le1 (le_of_lt hmp_pos)
              _ = mp C a s := one_mul _
              _ ≤ 1 := hmp_le1
          have hP0 : 0 ≤ ∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s :=
            Finset.prod_nonneg (fun C hC => (hfac_bd C hC).1)
          have hP1 : ∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s ≤ 1 :=
            finset_prod_le_one (G.ccomps T) _ (fun C hC => (hfac_bd C hC).1)
              (fun C hC => (hfac_bd C hC).2)
          have he1 : eps ^ (S \ T).card ≤ eps := by
            calc eps ^ (S \ T).card ≤ eps ^ 1 :=
                  pow_le_pow_of_le_one_real (le_of_lt heps_pos) heps_le1 hdiff_ge1
              _ = eps := pow_one eps
          have h1m0 : 0 ≤ (1 - eps) ^ T.card := pow_nonneg (by linarith) _
          have h1m1 : (1 - eps) ^ T.card ≤ 1 := pow_le_one_real (by linarith) (by linarith) _
          have hu0 : 0 ≤ uAct (S \ T) := le_of_lt (huAct_pos _)
          have hu1 : uAct (S \ T) ≤ 1 := huAct_le1 _
          have he0 : 0 ≤ eps ^ (S \ T).card := pow_nonneg (le_of_lt heps_pos) _
          refine ⟨mul_nonneg (mul_nonneg (mul_nonneg he0 hu0) h1m0) hP0, ?_⟩
          calc eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
                  (∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s)
              ≤ eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card * 1 :=
                mul_le_mul_of_nonneg_left hP1 (mul_nonneg (mul_nonneg he0 hu0) h1m0)
            _ = eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card := mul_one _
            _ ≤ eps ^ (S \ T).card * uAct (S \ T) * 1 :=
                mul_le_mul_of_nonneg_left h1m1 (mul_nonneg he0 hu0)
            _ = eps ^ (S \ T).card * uAct (S \ T) := mul_one _
            _ ≤ eps ^ (S \ T).card * 1 := mul_le_mul_of_nonneg_left hu1 he0
            _ = eps ^ (S \ T).card := mul_one _
            _ ≤ eps := he1
        constructor
        · exact Finset.sum_nonneg (fun T hT => (hterm T hT).1)
        · have hcard : ((S.powerset.erase S).card : ℝ) ≤ (2 : ℝ) ^ Fintype.card V := by
            have h1 : (S.powerset.erase S).card ≤ S.powerset.card :=
              Finset.card_le_card (Finset.erase_subset S S.powerset)
            rw [Finset.card_powerset] at h1
            have h2 : 2 ^ S.card ≤ 2 ^ Fintype.card V :=
              Nat.pow_le_pow_right (by norm_num) (Finset.card_le_univ S)
            exact_mod_cast le_trans h1 h2
          calc Eerr S a s
              ≤ ∑ _T ∈ S.powerset.erase S, eps := Finset.sum_le_sum (fun T hT => (hterm T hT).2)
            _ = ((S.powerset.erase S).card : ℝ) * eps := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 : ℝ) ^ Fintype.card V * eps := mul_le_mul_of_nonneg_right hcard (le_of_lt heps_pos)
            _ < gmin / 2 := heps_err_bound
            _ ≤ g S a s / 2 := by linarith [hg_ge_gmin S hRes hConn a s]
      refine ⟨mnew, ?_, ?_, ?_⟩
      · -- Locality
        intro S a s
        dsimp only [mnew]
        by_cases hS : S.card = n + 1
        · rw [ite_eq_left hS, ite_eq_left hS, hEerr_loc]
          dsimp only [g]; rw [hq_loc]
        · rw [ite_eq_right hS, ite_eq_right hS, hmp_loc]
      · -- Bounds for `C.card ≤ n + 1`
        intro C hRes hConn hCle a s
        dsimp only [mnew]
        by_cases hCn : C.card = n + 1
        · rw [ite_eq_left hCn]
          have hE := hEerr_bd C hRes hConn hCn a s
          have hd_pos : 0 < edgeMult G k C := edgeMult_pos G hk_ge1 C
          have h1m_pos : 0 < (1 - eps) ^ C.card := lt_trans (by norm_num) (h1me_pow_gt_half C)
          have h1m_le1 : (1 - eps) ^ C.card ≤ 1 := pow_le_one_real (by linarith) (by linarith) _
          have h1m_gt : (1 : ℝ) / 2 < (1 - eps) ^ C.card := h1me_pow_gt_half C
          have hC_ge1 : 1 ≤ C.card := by omega
          constructor
          · -- Lower bound `lam ^ (|C| * (|C| + 1)) < mnew C a s`
            have hnum_gt : g C a s / 2 < g C a s - Eerr C a s := by linarith [hE.2]
            have hstep1 : (g C a s / 2) / edgeMult G k C <
                (g C a s - Eerr C a s) / ((1 - eps) ^ C.card * edgeMult G k C) := by
              rw [div_lt_div_iff₀ hd_pos (mul_pos h1m_pos hd_pos)]
              have h1 : (g C a s / 2) * ((1 - eps) ^ C.card * edgeMult G k C) ≤
                  (g C a s / 2) * (1 * edgeMult G k C) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1m_le1 (le_of_lt hd_pos))
                  (by linarith [hgmin_pos, hg_ge_gmin C hRes hConn a s])
              have h2 : (g C a s / 2) * edgeMult G k C < (g C a s - Eerr C a s) * edgeMult G k C :=
                mul_lt_mul_of_pos_right hnum_gt hd_pos
              linarith
            have hstep2 : (g C a s / 2) / edgeMult G k C =
                lam ^ (C.card * C.card) * q C a s / (8 * (k : ℝ)) := by
              dsimp only [g]
              have hd_ne : edgeMult G k C ≠ 0 := ne_of_gt hd_pos
              field_simp [hd_ne]; ring
            have hstep3 : lam ^ (C.card * (C.card + 1)) <
                lam ^ (C.card * C.card) * q C a s / (8 * (k : ℝ)) := by
              have hexp : C.card * (C.card + 1) = C.card * C.card + C.card := by ring
              rw [hexp, pow_add]
              have hlam_pow : lam ^ C.card ≤ lam := by
                calc lam ^ C.card ≤ lam ^ 1 :=
                      pow_le_pow_of_le_one_real (le_of_lt hlam_pos) hlam_le1 hC_ge1
                  _ = lam := pow_one lam
              have hq_ge : qmin / (8 * (k : ℝ)) ≤ q C a s / (8 * (k : ℝ)) :=
                div_le_div_of_nonneg_right (hq_lo C hRes hConn a s) (by positivity)
              calc lam ^ (C.card * C.card) * lam ^ C.card
                  ≤ lam ^ (C.card * C.card) * lam :=
                    mul_le_mul_of_nonneg_left hlam_pow (pow_nonneg (le_of_lt hlam_pos) _)
                _ < lam ^ (C.card * C.card) * (qmin / (8 * (k : ℝ))) :=
                    mul_lt_mul_of_pos_left hlam_small (pow_pos hlam_pos _)
                _ ≤ lam ^ (C.card * C.card) * (q C a s / (8 * (k : ℝ))) :=
                    mul_le_mul_of_nonneg_left hq_ge (pow_nonneg (le_of_lt hlam_pos) _)
                _ = lam ^ (C.card * C.card) * q C a s / (8 * (k : ℝ)) := by ring
            linarith
          · -- Upper bound `mnew C a s ≤ lam ^ (|C|^2) / (2 * k)`
            have hnum_le : g C a s - Eerr C a s ≤ g C a s := by linarith [hE.1]
            have hden_ge : (1 / 2) * edgeMult G k C ≤ (1 - eps) ^ C.card * edgeMult G k C :=
              mul_le_mul_of_nonneg_right (le_of_lt h1m_gt) (le_of_lt hd_pos)
            have hg_pos : 0 < g C a s := lt_of_lt_of_le hgmin_pos (hg_ge_gmin C hRes hConn a s)
            have hstep1 : (g C a s - Eerr C a s) / ((1 - eps) ^ C.card * edgeMult G k C) ≤
                g C a s / ((1 / 2) * edgeMult G k C) := by
              rw [div_le_div_iff₀ (mul_pos h1m_pos hd_pos) (mul_pos (by norm_num) hd_pos)]
              have h1 : (g C a s - Eerr C a s) * ((1 / 2) * edgeMult G k C) ≤
                  g C a s * ((1 / 2) * edgeMult G k C) :=
                mul_le_mul_of_nonneg_right hnum_le (le_of_lt (mul_pos (by norm_num) hd_pos))
              have h2 : g C a s * ((1 / 2) * edgeMult G k C) ≤
                  g C a s * ((1 - eps) ^ C.card * edgeMult G k C) :=
                mul_le_mul_of_nonneg_left hden_ge (le_of_lt hg_pos)
              linarith
            have hstep2 : g C a s / ((1 / 2) * edgeMult G k C) =
                lam ^ (C.card * C.card) / (2 * (k : ℝ)) * q C a s := by
              dsimp only [g]
              have hd_ne : edgeMult G k C ≠ 0 := ne_of_gt hd_pos
              field_simp [hd_ne]; ring
            calc (g C a s - Eerr C a s) / ((1 - eps) ^ C.card * edgeMult G k C)
                ≤ lam ^ (C.card * C.card) / (2 * (k : ℝ)) * q C a s := by linarith
              _ ≤ lam ^ (C.card * C.card) / (2 * (k : ℝ)) * 1 :=
                  mul_le_mul_of_nonneg_left (hq_hi C hRes hConn a s)
                    (div_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (by positivity))
              _ = lam ^ (C.card * C.card) / (2 * (k : ℝ)) := mul_one _
        · rw [ite_eq_right hCn]
          exact hmp_bd C hRes hConn (by omega) a s
      · -- Exact moment equation for `S.card ≤ n + 1`
        intro S hRes hConn hSle a s
        by_cases hSn : S.card = n + 1
        · rw [← Finset.add_sum_erase S.powerset _ (Finset.mem_powerset_self S)]
          have hS_cc : G.ccomps S = {S} := by
            ext K
            simp only [SemiMarkovianGraph.ccomps, Finset.mem_image, Finset.mem_singleton]
            constructor
            · rintro ⟨x, hx, rfl⟩
              apply Finset.Subset.antisymm (G.ccompOf_subset S x)
              intro y hy; exact hConn.2 x hx y hy
            · intro hK
              subst K
              obtain ⟨x, hx⟩ := hConn.1
              refine ⟨x, hx, Finset.Subset.antisymm (G.ccompOf_subset S x) (fun y hy => hConn.2 x hx y hy)⟩
          have hself :
              eps ^ (S \ S).card * uAct (S \ S) * (1 - eps) ^ S.card *
                (∏ C ∈ G.ccomps S, edgeMult G k C * mnew C a s) = g S a s - Eerr S a s := by
            rw [Finset.sdiff_self, Finset.card_empty, pow_zero,
                show uAct ∅ = 1 from Finset.prod_empty, one_mul, one_mul,
                hS_cc, Finset.prod_singleton]
            dsimp only [mnew]
            rw [ite_eq_left hSn]
            have hden_ne : (1 - eps) ^ S.card * edgeMult G k S ≠ 0 :=
              ne_of_gt (mul_pos (lt_trans (by norm_num) (h1me_pow_gt_half S))
                (edgeMult_pos G hk_ge1 S))
            calc (1 - eps) ^ S.card * (edgeMult G k S * ((g S a s - Eerr S a s) /
                    ((1 - eps) ^ S.card * edgeMult G k S)))
                = ((1 - eps) ^ S.card * edgeMult G k S) *
                    ((g S a s - Eerr S a s) / ((1 - eps) ^ S.card * edgeMult G k S)) := by ring
              _ = g S a s - Eerr S a s := mul_div_cancel₀ _ hden_ne
          have hrest :
              ∑ T ∈ S.powerset.erase S,
                eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
                  (∏ C ∈ G.ccomps T, edgeMult G k C * mnew C a s) = Eerr S a s := by
            dsimp only [Eerr]
            apply Finset.sum_congr rfl; intro T hT
            congr 1
            apply Finset.prod_congr rfl; intro C hC
            have hTne : T ≠ S := (Finset.mem_erase.mp hT).1
            have hTsub : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)
            have hTlt : T.card < S.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTne⟩)
            have hCle : C.card ≤ T.card := Finset.card_le_card (G.ccomps_subset hC)
            have hCne : C.card ≠ n + 1 := by omega
            dsimp only [mnew]; rw [ite_eq_right hCne]
          rw [hself, hrest, sub_add_cancel]
        · have hcongr : ∀ T ∈ S.powerset,
              (∏ C ∈ G.ccomps T, edgeMult G k C * mnew C a s) =
              (∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s) := by
            intro T hT
            apply Finset.prod_congr rfl; intro C hC
            have hCle : C.card ≤ S.card :=
              Finset.card_le_card (Finset.Subset.trans (G.ccomps_subset hC) (Finset.mem_powerset.mp hT))
            have hCne : C.card ≠ n + 1 := by omega
            dsimp only [mnew]; rw [ite_eq_right hCne]
          have hsum_eq :
              (∑ T ∈ S.powerset, eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
                (∏ C ∈ G.ccomps T, edgeMult G k C * mnew C a s)) =
              (∑ T ∈ S.powerset, eps ^ (S \ T).card * uAct (S \ T) * (1 - eps) ^ T.card *
                (∏ C ∈ G.ccomps T, edgeMult G k C * mp C a s)) :=
            Finset.sum_congr rfl (fun T hT => by rw [hcongr T hT])
          rw [hsum_eq]
          exact hmp_eq S hRes hConn (by omega) a s
  -- Extract corrected moments `m` at `n = Fintype.card V`
  obtain ⟨m, hm_loc, hm_bd, hm_eq⟩ := hAsc (Fintype.card V)
  -- Realize `T C a s = k * m C a s` via `singleLabel_connectedMoments`
  obtain ⟨K, hK_nn, _, hK_sum, hK_mom⟩ :=
    singleLabel_connectedMoments G Res Act SetDom LabAll emb lam hlam_pos (le_of_lt hlam_half)
      (fun C a s => (k : ℝ) * m C a s)
      (fun C a s => by rw [hm_loc])
      (fun C hRes hConn a s =>
        mul_lt_mul_of_pos_left (hm_bd C hRes hConn (Finset.card_le_univ C) a s).1 hk_pos)
      (fun C hRes hConn a s => by
        have hhi := (hm_bd C hRes hConn (Finset.card_le_univ C) a s).2
        calc (k : ℝ) * m C a s
            ≤ (k : ℝ) * (lam ^ (C.card * C.card) / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hhi (le_of_lt hk_pos)
          _ = lam ^ (C.card * C.card) / 2 := by
              have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
              field_simp [hk_ne])
  -- Define `K_eps`
  let K_eps : ∀ v : V, (U → LabAll) → Act v → SetDom v → ℝ :=
    fun v lat av sv =>
      eps * ((Fintype.card (Act v) : ℝ)⁻¹) + (1 - eps) * edgeKernel G K v lat av sv
  have hpU_sum : ∀ _u : U, ∑ _t : LabAll, (k : ℝ)⁻¹ = 1 := fun _ => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hk_pos)]
  refine ⟨K_eps, ?_, ?_, ?_, ?_⟩
  · -- Locality in `lat`
    intro v l₁ l₂ av sv hl
    dsimp only [K_eps]
    rw [edgeKernel_local G K v hl av sv]
  · -- Strict positivity of active entries
    intro v lat av sv
    dsimp only [K_eps]
    have h1 : 0 < eps * ((Fintype.card (Act v) : ℝ)⁻¹) :=
      mul_pos heps_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    have h2 : 0 ≤ (1 - eps) * edgeKernel G K v lat av sv :=
      mul_nonneg (by linarith) (edgeKernel_nonneg G K hK_nn v lat av sv)
    linarith
  · -- Strict positivity of erasure complement (`∑ av, K_eps < 1`)
    intro v lat sv
    dsimp only [K_eps]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Act v) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hfirst : (Fintype.card (Act v) : ℝ) * (eps * ((Fintype.card (Act v) : ℝ)⁻¹)) = eps := by
      rw [← mul_assoc, mul_comm (Fintype.card (Act v) : ℝ) eps, mul_assoc,
          mul_inv_cancel₀ (ne_of_gt hcard_pos), mul_one]
    have hsec : ∑ av : Act v, edgeKernel G K v lat av sv ≤ lam :=
      edgeKernel_sum_le G K (le_of_lt hlam_pos) hK_sum v lat sv
    have h1m_pos : 0 < 1 - eps := by linarith
    have hmul : (1 - eps) * ∑ av : Act v, edgeKernel G K v lat av sv ≤ (1 - eps) * lam :=
      mul_le_mul_of_nonneg_left hsec (le_of_lt h1m_pos)
    have hlt : eps + (1 - eps) * lam < 1 := by
      have : (1 - eps) * lam < (1 - eps) * 1 := mul_lt_mul_of_pos_left (by linarith) h1m_pos
      linarith
    linarith
  · -- Exact all-subset active moments across all induced components
    intro S hSRes a s
    -- Factor across `G.ccomps S` using `prod_expect_disjoint_support`
    have hprod_cc : ∀ lat : U → LabAll,
        ∏ v ∈ S, K_eps v lat (a v) (s v) =
          ∏ C ∈ G.ccomps S, ∏ v ∈ C, K_eps v lat (a v) (s v) := by
      intro lat
      conv_lhs => rw [← G.ccomps_biUnion S]
      rw [Finset.prod_biUnion (G.ccomps_pairwiseDisjoint S)]
      rfl
    simp_rw [hprod_cc]
    rw [prod_expect_disjoint_support (fun _ _ => (k : ℝ)⁻¹) hpU_sum (G.ccomps S)
        (uTouch G) (fun C lat => ∏ v ∈ C, K_eps v lat (a v) (s v))
        (fun C _ l₁ l₂ heq => Finset.prod_congr rfl (fun v hv => by
          dsimp only [K_eps]
          rw [edgeKernel_local G K v (fun u hu => heq u (Finset.mem_biUnion.mpr
            ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)) (a v) (s v)]))
        (fun C₁ hC₁ C₂ hC₂ hne => by
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rcases Finset.mem_biUnion.mp hu₁ with ⟨v₁, hv₁, huv₁⟩
          rcases Finset.mem_biUnion.mp hu₂ with ⟨v₂, hv₂, huv₂⟩
          have hdisjC : Disjoint C₁ C₂ := G.ccomps_pairwiseDisjoint S hC₁ hC₂ hne
          have hv₂_not : v₂ ∉ C₁ := Finset.disjoint_right.mp hdisjC hv₂
          have hv₂_sdiff : v₂ ∈ S \ C₁ := Finset.mem_sdiff.mpr ⟨G.ccomps_subset hC₂ hv₂, hv₂_not⟩
          have h1 := (Finset.mem_filter.mp huv₁).2
          have h2 := (Finset.mem_filter.mp huv₂).2
          rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
          · exact hv₂_not (h2a ▸ h1a ▸ hv₁)
          · exact G.ccomp_no_cross_confounder hC₁ hv₁ hv₂_sdiff (Or.inl ⟨h1a, h2b⟩)
          · exact G.ccomp_no_cross_confounder hC₁ hv₁ hv₂_sdiff (Or.inr ⟨h2a, h1b⟩)
          · exact hv₂_not (h2b ▸ h1b ▸ hv₁))]
    -- Evaluate each connected component `C ∈ G.ccomps S`
    apply Finset.prod_congr rfl
    intro C hC
    have hCRes : C ⊆ Res := Finset.Subset.trans (G.ccomps_subset hC) hSRes
    have hCConn : G.IsSingleCComp C := G.ccomps_isSingleCComp hC
    have hexpand : ∀ lat : U → LabAll,
        (∏ v ∈ C, K_eps v lat (a v) (s v)) =
          ∑ T ∈ C.powerset,
            (eps ^ (C \ T).card * uAct (C \ T) * (1 - eps) ^ T.card) *
              (∏ v ∈ T, edgeKernel G K v lat (a v) (s v)) := by
      intro lat
      have hcomm : ∏ v ∈ C, K_eps v lat (a v) (s v) =
          ∏ v ∈ C, ((1 - eps) * edgeKernel G K v lat (a v) (s v) +
            eps * ((Fintype.card (Act v) : ℝ)⁻¹)) :=
        Finset.prod_congr rfl (fun v _ => add_comm _ _)
      rw [hcomm, finset_prod_add_powerset]
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_mul_distrib, Finset.prod_const]
      dsimp only [uAct]; ring
    simp_rw [hexpand, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm_eq : ∀ T ∈ C.powerset,
        (∑ lat : U → LabAll,
          (eps ^ (C \ T).card * uAct (C \ T) * (1 - eps) ^ T.card) *
            (∏ v ∈ T, edgeKernel G K v lat (a v) (s v)) * (∏ _u : U, (k : ℝ)⁻¹)) =
        eps ^ (C \ T).card * uAct (C \ T) * (1 - eps) ^ T.card *
          (∏ D' ∈ G.ccomps T, edgeMult G k D' * m D' a s) := by
      intro T hT
      have hrearr : ∀ lat : U → LabAll,
          (eps ^ (C \ T).card * uAct (C \ T) * (1 - eps) ^ T.card) *
            (∏ v ∈ T, edgeKernel G K v lat (a v) (s v)) * (∏ _u : U, (k : ℝ)⁻¹) =
          (eps ^ (C \ T).card * uAct (C \ T) * (1 - eps) ^ T.card) *
            ((∏ v ∈ T, edgeKernel G K v lat (a v) (s v)) * (∏ _u : U, (k : ℝ)⁻¹)) :=
        fun _ => mul_assoc _ _ _
      simp_rw [hrearr, ← Finset.mul_sum]
      congr 1
      rw [edgeLabel_connectedMoments G K T a s]
      apply Finset.prod_congr rfl; intro D' hD'
      have hD'Res : D' ⊆ Res :=
        Finset.Subset.trans (G.ccomps_subset hD') (Finset.Subset.trans (Finset.mem_powerset.mp hT) hCRes)
      have hD'Conn : G.IsSingleCComp D' := G.ccomps_isSingleCComp hD'
      rw [hK_mom D' hD'Res hD'Conn a s]
      change edgeMult G k D' * ((k : ℝ)⁻¹ * ((k : ℝ) * m D' a s)) = edgeMult G k D' * m D' a s
      have hkne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      field_simp [hkne]
    rw [Finset.sum_congr rfl hterm_eq]
    exact hm_eq C hCRes hCConn (Finset.card_le_univ C) a s

end MomentEngine

/-! ==========================================================================
## Section 4 — Headline Theorem 1: Upstream Markovian DAG + Height-`≤ 1` Residual
========================================================================== -/

section HeightOneClosure

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- All directed parents of `v` are active in `o`. -/
def AllPaActive (G : SemiMarkovianGraph V U) {D : ObsDomain V} {Up : Finset V}
    (v : V) (o : ObsAssign (augDom D Up)) : Prop :=
  ∀ w ∈ G.pa v, IsActiveAt o w

private instance instDecAllPaActive (G : SemiMarkovianGraph V U) {D : ObsDomain V} {Up : Finset V}
    (v : V) (o : ObsAssign (augDom D Up)) : Decidable (AllPaActive G v o) := by
  unfold AllPaActive; infer_instance

/-- Some vertex in `H_Res` has an erased directed parent outside `H_Res`. -/
def HasErasedPa (G : SemiMarkovianGraph V U) {D : ObsDomain V} {Up : Finset V}
    (H_Res : Finset V) (o : ObsAssign (augDom D Up)) : Prop :=
  ∃ v ∈ H_Res, ∃ w ∈ G.pa v, w ∉ H_Res ∧ ¬ IsActiveAt o w

private instance instDecHasErasedPa (G : SemiMarkovianGraph V U) {D : ObsDomain V} {Up : Finset V}
    (H_Res : Finset V) (o : ObsAssign (augDom D Up)) : Decidable (HasErasedPa G H_Res o) := by
  unfold HasErasedPa; infer_instance

private lemma dir_ne_self (G : SemiMarkovianGraph V U) {v w : V} (h : G.dir w v) : w ≠ v :=
  fun heq => G.acyclic v (Relation.TransGen.single (heq ▸ h))

private lemma pa_ne_self (G : SemiMarkovianGraph V U) {v w : V} (hw : w ∈ G.pa v) : w ≠ v :=
  dir_ne_self G (Finset.mem_filter.mp hw).2

/-- Raw (pre-terminal-tremble) height-one SEM built from an edge-local active kernel `K_eps`. -/
private noncomputable def mkRawHeightOneModel {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (Lab : Type) [Fintype Lab] [DecidableEq Lab] [Nonempty Lab]
    (K_eps : ∀ v : V, (U → Lab) → D.Dom v → OrigPaDom G D v → ℝ)
    (hK_loc : ∀ v l₁ l₂ av sv, (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
      K_eps v l₁ av sv = K_eps v l₂ av sv)
    (hK_pos : ∀ v lat av sv, 0 < K_eps v lat av sv)
    (hK_sum : ∀ v lat sv, ∑ av : D.Dom v, K_eps v lat av sv < 1) :
    CausalModel G (augDom D Up) where
  DomU _ := Lab
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := ((Fintype.card Lab : ℝ)⁻¹)
  pU_nonneg _ _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  pU_sum_one _ := by
    have hk : (0 : ℝ) < (Fintype.card Lab : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hk)]
  pV v o lat :=
    if hv : v ∈ Up then
      M.q {v} (toOrig o)
    else if AllPaActive G v o then
      match resEquiv hv (o v) with
      | some a => K_eps v lat a (fun w => toOrig o w.1)
      | none => 1 - ∑ a : D.Dom v, K_eps v lat a (fun w => toOrig o w.1)
    else
      match resEquiv hv (o v) with
      | some _ => 0
      | none => 1
  pV_nonneg v o lat := by
    by_cases hv : v ∈ Up
    · rw [dite_eq_left hv]; exact le_of_lt (M.pos {v} _)
    · rw [dite_eq_right hv]
      by_cases hpa : AllPaActive G v o
      · rw [ite_eq_left hpa]
        cases resEquiv hv (o v) with
        | some a => exact le_of_lt (hK_pos v lat a _)
        | none => linarith [hK_sum v lat (fun w => toOrig o w.1)]
      · rw [ite_eq_right hpa]
        cases resEquiv hv (o v) with
        | some _ => exact le_rfl
        | none => norm_num
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    by_cases hvUp : v ∈ Up
    · rw [dite_eq_left hvUp, dite_eq_left hvUp]
      apply hLoc {v}
      intro w hw
      rcases Finset.mem_union.mp hw with hws | hwpa
      · have hwv : w = v := Finset.mem_singleton.mp hws
        subst hwv; exact toOrig_congr_at hv
      · rcases mem_paSet_iff.mp hwpa with ⟨v', hv', hdw⟩
        have hv'v : v' = v := Finset.mem_singleton.mp hv'
        subst hv'v
        exact toOrig_congr_at (hdir w hdw)
    · rw [dite_eq_right hvUp, dite_eq_right hvUp]
      have hpa_iff : AllPaActive G v o₁ ↔ AllPaActive G v o₂ := by
        unfold AllPaActive IsActiveAt
        constructor <;> intro h w hw hwUp
        · rw [← hdir w (Finset.mem_filter.mp hw).2]; exact h w hw hwUp
        · rw [hdir w (Finset.mem_filter.mp hw).2]; exact h w hw hwUp
      have hsv : (fun w : G.pa v => toOrig o₁ w.1) = (fun w : G.pa v => toOrig o₂ w.1) := by
        funext w; exact toOrig_congr_at (hdir w.1 (Finset.mem_filter.mp w.2).2)
      by_cases hpa : AllPaActive G v o₁
      · rw [ite_eq_left hpa, ite_eq_left (hpa_iff.mp hpa), hv, hsv]
        cases resEquiv hvUp (o₂ v) with
        | some a => exact hK_loc v l₁ l₂ a _ hlat
        | none =>
          dsimp only
          congr 1
          exact Finset.sum_congr rfl (fun a _ => hK_loc v l₁ l₂ a _ hlat)
      · rw [ite_eq_right hpa, ite_eq_right (fun h => hpa (hpa_iff.mpr h)), hv]
  pV_sum_one v o lat := by
    by_cases hvUp : v ∈ Up
    · simp_rw [dite_eq_left hvUp]
      rw [← Equiv.sum_comp (upEquiv hvUp).symm]
      have hrew : ∀ a : D.Dom v,
          M.q {v} (toOrig (Function.update o v ((upEquiv hvUp).symm a))) =
          M.q {v} (Function.update (toOrig o) v a) := fun a => by
        rw [toOrig_update_up o hvUp a]
      simp_rw [hrew]
      have hanc : G.ancIn {v} ∅ = ∅ := by ext x; simp [SemiMarkovianGraph.mem_ancIn_iff]
      have hm := M.ancMarginal (Finset.empty_subset {v}) hanc (toOrig o)
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq, crossScope_q_empty] at hm
      exact hm
    · simp_rw [dite_eq_right hvUp]
      have hpa_upd : ∀ x : (augDom D Up).Dom v,
          AllPaActive G v (Function.update o v x) ↔ AllPaActive G v o := by
        intro x
        unfold AllPaActive IsActiveAt
        constructor <;> intro h w hw hwUp
        · have hne := pa_ne_self G hw
          have := h w hw hwUp
          rwa [Function.update_of_ne hne] at this
        · have hne := pa_ne_self G hw
          rw [Function.update_of_ne hne]
          exact h w hw hwUp
      have hsv_upd : ∀ x : (augDom D Up).Dom v,
          (fun w : G.pa v => toOrig (Function.update o v x) w.1) =
          (fun w : G.pa v => toOrig o w.1) := by
        intro x; funext w
        exact toOrig_congr_at (Function.update_of_ne (pa_ne_self G w.2) x o)
      rw [← Equiv.sum_comp (resEquiv hvUp).symm, sum_option_real]
      by_cases hpa : AllPaActive G v o
      · have hnone : (if AllPaActive G v (Function.update o v ((resEquiv hvUp).symm none)) then
            match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm none) v) with
            | some a => K_eps v lat a (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm none)) w.1)
            | none => 1 - ∑ a : D.Dom v, K_eps v lat a (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm none)) w.1)
          else match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm none) v) with
            | some _ => (0 : ℝ) | none => 1) =
            1 - ∑ a : D.Dom v, K_eps v lat a (fun w => toOrig o w.1) := by
          rw [ite_eq_left ((hpa_upd _).mpr hpa), Function.update_self, Equiv.apply_symm_apply, hsv_upd]
        have hsome : ∀ a : D.Dom v,
            (if AllPaActive G v (Function.update o v ((resEquiv hvUp).symm (some a))) then
              match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm (some a)) v) with
              | some a' => K_eps v lat a' (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm (some a))) w.1)
              | none => 1 - ∑ a' : D.Dom v, K_eps v lat a' (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm (some a))) w.1)
            else match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm (some a)) v) with
              | some _ => (0 : ℝ) | none => 1) = K_eps v lat a (fun w => toOrig o w.1) := by
          intro a
          rw [ite_eq_left ((hpa_upd _).mpr hpa), Function.update_self, Equiv.apply_symm_apply, hsv_upd]
        rw [hnone, Finset.sum_congr rfl (fun a _ => hsome a)]
        ring
      · have hnone : (if AllPaActive G v (Function.update o v ((resEquiv hvUp).symm none)) then
            match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm none) v) with
            | some a => K_eps v lat a (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm none)) w.1)
            | none => 1 - ∑ a : D.Dom v, K_eps v lat a (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm none)) w.1)
          else match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm none) v) with
            | some _ => (0 : ℝ) | none => 1) = 1 := by
          rw [ite_eq_right (fun h => hpa ((hpa_upd _).mp h)), Function.update_self, Equiv.apply_symm_apply]
        have hsome : ∀ a : D.Dom v,
            (if AllPaActive G v (Function.update o v ((resEquiv hvUp).symm (some a))) then
              match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm (some a)) v) with
              | some a' => K_eps v lat a' (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm (some a))) w.1)
              | none => 1 - ∑ a' : D.Dom v, K_eps v lat a' (fun w => toOrig (Function.update o v ((resEquiv hvUp).symm (some a))) w.1)
            else match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm (some a)) v) with
              | some _ => (0 : ℝ) | none => 1) = 0 := by
          intro a
          rw [ite_eq_right (fun h => hpa ((hpa_upd _).mp h)), Function.update_self, Equiv.apply_symm_apply]
        rw [hnone, Finset.sum_congr rfl (fun a _ => hsome a), Finset.sum_const_zero, add_zero]

/-- **Raw Active-Query Formula (`heightOne_rawActiveQuery`):**
For any disjoint `(X, Y)` and any `o` active on `X`, the raw model `Nraw` satisfies
`Nraw.QXY X Y o = if HasErasedPa G (H \ Up) o then 0 else c_{H \ Up} * csQuery M X Y (toOrig o)`
where `H = G.ancIn (univ \ Y) X` and `c_{H \ Up} > 0` depends ONLY on `G, Up, X, Y, k, λ`. -/
private theorem heightOne_rawActiveQuery {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V} (hUp : UpstreamMarkovian G Up)
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (Lab : Type) [Fintype Lab] [DecidableEq Lab] [Nonempty Lab]
    (lam : ℝ)
    (K_eps : ∀ v : V, (U → Lab) → D.Dom v → OrigPaDom G D v → ℝ)
    (hK_loc : ∀ v l₁ l₂ av sv, (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
      K_eps v l₁ av sv = K_eps v l₂ av sv)
    (hK_pos : ∀ v lat av sv, 0 < K_eps v lat av sv)
    (hK_sum : ∀ v lat sv, ∑ av : D.Dom v, K_eps v lat av sv < 1)
    (hK_mom : ∀ S, S ⊆ Finset.univ \ Up → ∀ a s,
      ∑ lat : U → Lab, (∏ v ∈ S, K_eps v lat (a v) (s v)) *
          (∏ _u : U, (Fintype.card Lab : ℝ)⁻¹) =
        ∏ C ∈ G.ccomps S,
          (edgeMult G (Fintype.card Lab) C * lam ^ (C.card * C.card) /
            (4 * (Fintype.card Lab : ℝ)) * extQ M C a s))
    {X Y : Finset V} (hDisj : Disjoint X Y)
    (o : ObsAssign (augDom D Up)) (hActX : ∀ v ∈ X, IsActiveAt o v) :
    let Nraw := mkRawHeightOneModel M hLoc Lab K_eps hK_loc hK_pos hK_sum
    let H := G.ancIn (Finset.univ \ Y) X
    let H_Res := H \ Up
    let cH := ∏ C ∈ G.ccomps H_Res,
      (edgeMult G (Fintype.card Lab) C * lam ^ (C.card * C.card) / (4 * (Fintype.card Lab : ℝ)))
    Nraw.QXY X Y o = if HasErasedPa G H_Res o then 0 else cH * csQuery M X Y (toOrig o) := by
  intro Nraw H H_Res cH
  rw [Nraw.QXY_eq_sumOver_anc hDisj o, ← sumOverSet_eq_sumOver]
  have hXH : X ⊆ H := G.subset_ancIn (fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hDisj hv⟩)
  -- Helper: if any `w ∈ H_Res` is erased in `o'`, then `Nraw.Q H o' = 0`!
  have hQ_zero_of_erased : ∀ o' : ObsAssign (augDom D Up),
      AgreeOn (Finset.univ \ (H \ X)) o' o →
      (∃ w ∈ H_Res, ¬ IsActiveAt o' w) →
      Nraw.Q H o' = 0 := by
    intro o' ho' ⟨w, hwHR, hwNot⟩
    have hwH : w ∈ H := (Finset.mem_sdiff.mp hwHR).1
    rcases G.mem_ancIn_iff.mp hwH with ⟨x, hx, _, hpath⟩
    have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
    have hxAct : IsActiveAt o' x := by
      have hxNot : x ∈ Finset.univ \ (H \ X) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxX]⟩
      intro hxUp
      rw [ho' x hxNot]; exact hActX x hxX hxUp
    -- Walk along `hpath : ReflTransGen (dirIn (univ \ Y)) w x` to find an edge `a → b` from erased to active
    have hexEdge : ∀ a b, Relation.ReflTransGen (G.dirIn (Finset.univ \ Y)) a b →
        a ∈ H → b ∈ H → ¬ IsActiveAt o' a → IsActiveAt o' b →
        ∃ p q : V, p ∈ H ∧ q ∈ H ∧ G.dir p q ∧ ¬ IsActiveAt o' p ∧ IsActiveAt o' q := by
      intro a b hp
      induction hp with
      | refl => intro _ _ hna ha; exact absurd ha hna
      | @tail c d hac hcd ih =>
        intro haH hdH hna hdAct
        have hcH : c ∈ H := G.ancIn_closed hcd.1 hdH hcd.2.2
        by_cases hcAct : IsActiveAt o' c
        · exact ih haH hcH hna hcAct
        · exact ⟨c, d, hcH, hdH, hcd.2.2, hcAct, hdAct⟩
    obtain ⟨p, q, _, hqH, hpq, hpNot, hqAct⟩ := hexEdge w x hpath hwH (hXH hxX) hwNot hxAct
    have hpRes : p ∉ Up := fun hpUp => hpNot (isActiveAt_of_mem_up o' hpUp)
    have hqRes : q ∉ Up := fun hqUp => hpRes (hUp.2 p q hpq hqUp)
    have hq_zero : ∀ lat : U → Lab, Nraw.pV q o' lat = 0 := by
      intro lat
      change (if hv : q ∈ Up then _ else if AllPaActive G q o' then _ else _) = 0
      rw [dite_eq_right hqRes]
      have hnotPa : ¬ AllPaActive G q o' := fun hall =>
        hpNot (hall p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq⟩))
      rw [ite_eq_right hnotPa, resEquiv_eq_some_toOrig hqRes hqAct]
    unfold CausalModel.Q
    apply Finset.sum_eq_zero; intro lat _
    rw [Finset.prod_eq_zero hqH (hq_zero lat), zero_mul]
  -- Case split on `HasErasedPa G H_Res o`
  by_cases hEr : HasErasedPa G H_Res o
  · rw [ite_eq_left hEr]
    have hall0 : ∀ o' : ObsAssign (augDom D Up), AgreeOn (Finset.univ \ (H \ X)) o' o →
        Nraw.Q H o' = 0 := by
      intro o' ho'
      by_cases hactH : ∀ v ∈ H_Res, IsActiveAt o' v
      · rcases hEr with ⟨v, hvHR, w, hwPa, hwNotHR, hwNotAct⟩
        have hvH : v ∈ H := (Finset.mem_sdiff.mp hvHR).1
        have hvRes : v ∉ Up := (Finset.mem_sdiff.mp hvHR).2
        have hwRes : w ∉ Up := fun hwUp => hwNotAct (isActiveAt_of_mem_up o hwUp)
        have hwNotH : w ∉ H := fun hwH => hwNotHR (Finset.mem_sdiff.mpr ⟨hwH, hwRes⟩)
        have hwNotHX : w ∈ Finset.univ \ (H \ X) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hwNotH (Finset.mem_sdiff.mp h).1⟩
        have hwNotAct' : ¬ IsActiveAt o' w := fun h =>
          hwNotAct (fun hwUp' => by rw [← ho' w hwNotHX]; exact h hwUp')
        have hv_zero : ∀ lat : U → Lab, Nraw.pV v o' lat = 0 := by
          intro lat
          change (if hv : v ∈ Up then _ else if AllPaActive G v o' then _ else _) = 0
          rw [dite_eq_right hvRes]
          have hnotPa : ¬ AllPaActive G v o' := fun hall => hwNotAct' (hall w hwPa)
          rw [ite_eq_right hnotPa, resEquiv_eq_some_toOrig hvRes (hactH v hvHR)]
        unfold CausalModel.Q
        apply Finset.sum_eq_zero; intro lat _
        rw [Finset.prod_eq_zero hvH (hv_zero lat), zero_mul]
      · apply hQ_zero_of_erased o' ho'
        by_contra hno
        exact hactH (fun v hv => by by_contra hn; exact hno ⟨v, hv, hn⟩)
    rw [sumOverSet_congr hall0]
    unfold sumOverSet; simp
  · rw [ite_eq_right hEr]
    -- When `¬ HasErasedPa G H_Res o`, evaluate `Nraw.Q H o'` on active `o'`
    have hQ_eval : ∀ o' : ObsAssign (augDom D Up), AgreeOn (Finset.univ \ (H \ X)) o' o →
        Nraw.Q H o' =
          if ∀ v ∈ H \ X, IsActiveAt o' v then cH * M.q H (toOrig o') else 0 := by
      intro o' ho'
      have hact_iff : (∀ v ∈ H \ X, IsActiveAt o' v) ↔ (∀ v ∈ H_Res, IsActiveAt o' v) := by
        constructor
        · intro h v hvHR
          have hvH := (Finset.mem_sdiff.mp hvHR).1
          by_cases hvX : v ∈ X
          · have hvMem : v ∈ Finset.univ \ (H \ X) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by simp [hvX]⟩
            intro hvUp; rw [ho' v hvMem]; exact hActX v hvX hvUp
          · exact h v (Finset.mem_sdiff.mpr ⟨hvH, hvX⟩)
        · intro h v hvHX
          by_cases hvUp : v ∈ Up
          · exact isActiveAt_of_mem_up o' hvUp
          · exact h v (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvHX).1, hvUp⟩)
      by_cases hact : ∀ v ∈ H \ X, IsActiveAt o' v
      · rw [ite_eq_left hact]
        have hactHR := hact_iff.mp hact
        have hallPa : ∀ v ∈ H_Res, AllPaActive G v o' := by
          intro v hvHR w hwPa
          by_cases hwHR : w ∈ H_Res
          · exact hactHR w hwHR
          · by_cases hwUp : w ∈ Up
            · exact isActiveAt_of_mem_up o' hwUp
            · have hwNotH : w ∉ H := fun hwH => hwHR (Finset.mem_sdiff.mpr ⟨hwH, hwUp⟩)
              have hwMem : w ∈ Finset.univ \ (H \ X) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hwNotH (Finset.mem_sdiff.mp h).1⟩
              have hwActO : IsActiveAt o w := by
                by_contra hnot
                exact hEr ⟨v, hvHR, w, hwPa, hwHR, hnot⟩
              intro hwUp'; rw [ho' w hwMem]; exact hwActO hwUp'
        -- Split `∏ v ∈ H` into `H ∩ Up` and `H_Res`
        have hHsplit : H = (H ∩ Up) ∪ H_Res := by
          ext v; simp only [H_Res, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hv : v ∈ Up <;> simp [hv]
        have hHdisj : Disjoint (H ∩ Up) H_Res := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        unfold CausalModel.Q
        have hterm : ∀ lat : U → Lab,
            (∏ v ∈ H, Nraw.pV v o' lat) * (∏ _u : U, (Fintype.card Lab : ℝ)⁻¹) =
            (∏ v ∈ H ∩ Up, M.q {v} (toOrig o')) *
              ((∏ v ∈ H_Res, K_eps v lat (toOrig o' v) (fun w => toOrig o' w.1)) *
                (∏ _u : U, (Fintype.card Lab : ℝ)⁻¹)) := by
          intro lat
          conv_lhs => rw [hHsplit, Finset.prod_union hHdisj]
          have hUp_eq : ∏ v ∈ H ∩ Up, Nraw.pV v o' lat = ∏ v ∈ H ∩ Up, M.q {v} (toOrig o') := by
            apply Finset.prod_congr rfl; intro v hv
            have hvUp := (Finset.mem_inter.mp hv).2
            change (if h : v ∈ Up then M.q {v} (toOrig o') else _) = _
            rw [dite_eq_left hvUp]
          have hRes_eq : ∏ v ∈ H_Res, Nraw.pV v o' lat =
              ∏ v ∈ H_Res, K_eps v lat (toOrig o' v) (fun w => toOrig o' w.1) := by
            apply Finset.prod_congr rfl; intro v hv
            have hvRes := (Finset.mem_sdiff.mp hv).2
            change (if h : v ∈ Up then _ else if AllPaActive G v o' then _ else _) = _
            rw [dite_eq_right hvRes, ite_eq_left (hallPa v hv),
                resEquiv_eq_some_toOrig hvRes (hactHR v hv)]
          rw [hUp_eq, hRes_eq, mul_assoc]
        change ∑ lat : U → Lab, (∏ v ∈ H, Nraw.pV v o' lat) * (∏ _u : U, (Fintype.card Lab : ℝ)⁻¹) = _
        simp_rw [hterm, ← Finset.mul_sum]
        have hHR_sub : H_Res ⊆ Finset.univ \ Up := fun v hv =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
        rw [hK_mom H_Res hHR_sub (toOrig o') (fun _ w => toOrig o' w.1)]
        have hcongrC : ∀ C ∈ G.ccomps H_Res,
            edgeMult G (Fintype.card Lab) C * lam ^ (C.card * C.card) /
              (4 * (Fintype.card Lab : ℝ)) * extQ M C (toOrig o') (fun _ w => toOrig o' w.1) =
            (edgeMult G (Fintype.card Lab) C * lam ^ (C.card * C.card) /
              (4 * (Fintype.card Lab : ℝ))) * M.q C (toOrig o') := fun C _ => by
          rw [extQ_consistent_eq hLoc C (toOrig o')]
        rw [Finset.prod_congr rfl hcongrC, Finset.prod_mul_distrib,
            crossScope_q_split_up_res hUp M H (toOrig o')]
        dsimp only [cH]; ring
      · rw [ite_eq_right hact]
        apply hQ_zero_of_erased o' ho'
        by_contra hno
        exact hact (hact_iff.mpr (fun v hv => by by_contra hn; exact hno ⟨v, hv, hn⟩))
    rw [sumOverSet_congr hQ_eval,
        sumOverSet_active_eq_orig (H \ X) (fun o_orig => cH * M.q H o_orig) o,
        sumOverSet_mul_const_left (fun _ _ => rfl),
        ← csQuery_eq_anc M hDisj (toOrig o)]

/-- Terminal residual vertices: `v ∉ Up` with no outgoing directed edge in `G`. -/
def termRes (G : SemiMarkovianGraph V U) (Up : Finset V) : Finset V :=
  (Finset.univ \ Up).filter (fun v => ∀ w : V, ¬ G.dir v w)

/-- Postcomposing every terminal residual vertex by the invertible strictly positive channel
`(I + J) / 2` yields a valid `CausalModel G (augDom D Up)`. -/
private noncomputable def terminalTrembleModel {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (Up : Finset V) (Nraw : CausalModel G (augDom D Up)) :
    CausalModel G (augDom D Up) where
  DomU := Nraw.DomU
  finU := Nraw.finU
  decU := Nraw.decU
  nonemptyU := Nraw.nonemptyU
  pU := Nraw.pU
  pU_nonneg := Nraw.pU_nonneg
  pU_sum_one := Nraw.pU_sum_one
  pV v o lat :=
    if v ∈ termRes G Up then
      (Nraw.pV v o lat + ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) / 2
    else
      Nraw.pV v o lat
  pV_nonneg v o lat := by
    by_cases hv : v ∈ termRes G Up
    · rw [ite_eq_left hv]
      have h1 := Nraw.pV_nonneg v o lat
      have h2 : 0 ≤ ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) :=
        inv_nonneg.mpr (Nat.cast_nonneg _)
      linarith
    · rw [ite_eq_right hv]; exact Nraw.pV_nonneg v o lat
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    by_cases ht : v ∈ termRes G Up
    · rw [ite_eq_left ht, ite_eq_left ht, Nraw.pV_local v o₁ o₂ l₁ l₂ hv hdir hlat]
    · rw [ite_eq_right ht, ite_eq_right ht, Nraw.pV_local v o₁ o₂ l₁ l₂ hv hdir hlat]
  pV_sum_one v o lat := by
    by_cases ht : v ∈ termRes G Up
    · simp_rw [ite_eq_left ht]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Nraw.pV_sum_one v o lat,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (0 : ℝ) < (Fintype.card ((augDom D Up).Dom v) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      rw [mul_inv_cancel₀ (ne_of_gt hc)]
      norm_num
    · simp_rw [ite_eq_right ht]
      exact Nraw.pV_sum_one v o lat

/-- Exact upper-triangular channel expansion for `terminalTrembleModel` on ANY disjoint `(X, Y)`. -/
private theorem terminalTremble_QXY {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (Up : Finset V) (Nraw : CausalModel G (augDom D Up))
    {X Y : Finset V} (hDisj : Disjoint X Y) (o : ObsAssign (augDom D Up)) :
    let N := terminalTrembleModel Up Nraw
    let S := X ∩ termRes G Up
    N.QXY X Y o = ∑ A ∈ S.powerset,
      ((1 : ℝ) / 2) ^ S.card *
        (∏ v ∈ S \ A, ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) *
        Nraw.QXY (X \ (S \ A)) Y o := by
  intro N S
  let H := G.ancIn (Finset.univ \ Y) X
  rw [N.QXY_eq_sumOver_anc hDisj o, ← sumOverSet_eq_sumOver]
  have hXH : X ⊆ H := G.subset_ancIn (fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hDisj hv⟩)
  -- Every terminal vertex in `H` must already lie in `X` (`H ∩ termRes = S`)
  have hHT : H ∩ termRes G Up = S := by
    ext v
    simp only [S, Finset.mem_inter]
    constructor
    · rintro ⟨hvH, hvT⟩
      refine ⟨?_, hvT⟩
      rcases G.mem_ancIn_iff.mp hvH with ⟨x, hx, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨z, hvz, _⟩
      · exact (Finset.mem_inter.mp hx).1
      · exact absurd hvz.2.2 ((Finset.mem_filter.mp hvT).2 z)
    · rintro ⟨hvX, hvT⟩
      exact ⟨hXH hvX, hvT⟩
  have hSH : S ⊆ H := fun v hv => hXH (Finset.mem_inter.mp hv).1
  have hSplitH : H = S ∪ (H \ S) := by
    ext v; simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases hv : v ∈ S
    · simp [hv, hSH hv]
    · simp [hv]
  have hDisjS : Disjoint S (H \ S) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
  -- Expand `N.Q H o'` over `A ∈ S.powerset`
  have hQ_exp : ∀ o' : ObsAssign (augDom D Up),
      N.Q H o' = ∑ A ∈ S.powerset,
        ((1 : ℝ) / 2) ^ S.card *
          (∏ v ∈ S \ A, ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) *
          Nraw.Q (H \ (S \ A)) o' := by
    intro o'
    unfold CausalModel.Q
    have hprod_exp : ∀ lat : ∀ u, Nraw.DomU u,
        ∏ v ∈ H, N.pV v o' lat =
          ∑ A ∈ S.powerset,
            ((1 : ℝ) / 2) ^ S.card *
              (∏ v ∈ S \ A, ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) *
              (∏ v ∈ H \ (S \ A), Nraw.pV v o' lat) := by
      intro lat
      conv_lhs => rw [hSplitH, Finset.prod_union hDisjS]
      have hNonS : ∏ v ∈ H \ S, N.pV v o' lat = ∏ v ∈ H \ S, Nraw.pV v o' lat := by
        apply Finset.prod_congr rfl; intro v hv
        have hvNotT : v ∉ termRes G Up := fun hvT =>
          (Finset.mem_sdiff.mp hv).2 (hHT ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvT⟩)
        change (if v ∈ termRes G Up then _ else Nraw.pV v o' lat) = Nraw.pV v o' lat
        rw [ite_eq_right hvNotT]
      have hOnS : ∏ v ∈ S, N.pV v o' lat =
          ∑ A ∈ S.powerset,
            ((1 : ℝ) / 2) ^ S.card *
              (∏ v ∈ S \ A, ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) *
              (∏ v ∈ A, Nraw.pV v o' lat) := by
        have hrew : ∏ v ∈ S, N.pV v o' lat =
            ∏ v ∈ S, (((1 : ℝ) / 2) * Nraw.pV v o' lat +
              ((1 : ℝ) / 2) * ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) := by
          apply Finset.prod_congr rfl; intro v hv
          have hvT : v ∈ termRes G Up := (Finset.mem_inter.mp hv).2
          change (if v ∈ termRes G Up then _ else _) = _
          rw [ite_eq_left hvT]; ring
        rw [hrew, finset_prod_add_powerset]
        apply Finset.sum_congr rfl; intro A hA
        rw [Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_mul_distrib, Finset.prod_const]
        have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
        have hcard : A.card + (S \ A).card = S.card := by
          have hd : Disjoint A (S \ A) := by
            rw [Finset.disjoint_left]; intro v hv h; exact (Finset.mem_sdiff.mp h).2 hv
          rw [← Finset.card_union_of_disjoint hd, Finset.union_sdiff_of_subset hAsub]
        have hpow : ((1 : ℝ) / 2) ^ A.card * ((1 : ℝ) / 2) ^ (S \ A).card = ((1 : ℝ) / 2) ^ S.card := by
          rw [← pow_add, hcard]
        calc ((1 : ℝ) / 2) ^ A.card * (∏ v ∈ A, Nraw.pV v o' lat) *
              (((1 : ℝ) / 2) ^ (S \ A).card * ∏ v ∈ S \ A, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)
            = (((1 : ℝ) / 2) ^ A.card * ((1 : ℝ) / 2) ^ (S \ A).card) *
              (∏ v ∈ S \ A, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) *
              (∏ v ∈ A, Nraw.pV v o' lat) := by ring
          _ = ((1 : ℝ) / 2) ^ S.card *
              (∏ v ∈ S \ A, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) *
              (∏ v ∈ A, Nraw.pV v o' lat) := by rw [hpow]
      rw [hNonS, hOnS, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro A hA
      have hAsub : A ⊆ S := Finset.mem_powerset.mp hA
      have hSetEq : H \ (S \ A) = A ∪ (H \ S) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        by_cases hvS : v ∈ S
        · by_cases hvA : v ∈ A
          · simp [hvS, hvA, hSH hvS]
          · simp [hvS, hvA]
        · have hvA : v ∉ A := fun h => hvS (hAsub h)
          simp [hvS, hvA]
      have hDisjA : Disjoint A (H \ S) := Disjoint.mono_left hAsub hDisjS
      rw [hSetEq, Finset.prod_union hDisjA, mul_assoc]
    change ∑ lat : ∀ u, Nraw.DomU u, (∏ v ∈ H, N.pV v o' lat) * (∏ u : U, Nraw.pU u (lat u)) = _
    simp_rw [hprod_exp, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _
    have hpull : ∀ lat : ∀ u, Nraw.DomU u,
        ((1 : ℝ) / 2) ^ S.card * (∏ v ∈ S \ A, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) *
          (∏ v ∈ H \ (S \ A), Nraw.pV v o' lat) * (∏ u : U, Nraw.pU u (lat u)) =
        (((1 : ℝ) / 2) ^ S.card * (∏ v ∈ S \ A, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹)) *
          ((∏ v ∈ H \ (S \ A), Nraw.pV v o' lat) * (∏ u : U, Nraw.pU u (lat u))) := fun _ => by ring
    simp_rw [hpull, ← Finset.mul_sum]
  -- Swap `sumOverSet (H \ X)` with `∑ A ∈ S.powerset`, then identify each term with `Nraw.QXY`
  unfold sumOverSet
  change ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (Finset.univ \ (H \ X)) o' o), N.Q H o' = _
  simp_rw [hQ_exp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro A _
  rw [← Finset.mul_sum]
  congr 1
  -- Show `sumOverSet (H \ X) (Nraw.Q (H \ (S \ A))) o = Nraw.QXY (X \ (S \ A)) Y o`
  have hSA_X : S \ A ⊆ X := fun v hv => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
  have hDisj_HX_SA : Disjoint (H \ X) (S \ A) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (hSA_X h2)
  have hAnc_sub : G.IsAncestralIn (H \ (S \ A)) H := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro x hxH y hyH' hdir
    refine Finset.mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxSA
    have hxT : x ∈ termRes G Up := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxSA).1).2
    exact (Finset.mem_filter.mp hxT).2 y hdir
  have hDiff_H : H \ (H \ (S \ A)) = S \ A := by
    ext v
    rw [Finset.mem_sdiff, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvH, hnot⟩
      exact Classical.byContradiction fun h => hnot ⟨hvH, h⟩
    · intro hv
      exact ⟨hXH (hSA_X hv), fun h => h.2 hv⟩
  have hQ_marg : ∀ o' : ObsAssign (augDom D Up),
      Nraw.Q (H \ (S \ A)) o' = sumOverSet (S \ A) (Nraw.Q H) o' := fun o' => by
    calc Nraw.Q (H \ (S \ A)) o'
        = sumOver (H \ (H \ (S \ A))) (Nraw.Q H) o' := (Nraw.Q_marginal_ancestral hAnc_sub o').symm
      _ = sumOver (S \ A) (Nraw.Q H) o' := by rw [hDiff_H]
      _ = sumOverSet (S \ A) (Nraw.Q H) o' := (sumOverSet_eq_sumOver _ _ _).symm
  have hLHS : ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (augDom D Up) =>
      AgreeOn (Finset.univ \ (H \ X)) o' o), Nraw.Q (H \ (S \ A)) o' =
      sumOverSet (H \ X) (Nraw.Q (H \ (S \ A))) o := rfl
  rw [hLHS, sumOverSet_congr (fun o' _ => hQ_marg o'),
      ← sumOverSet_union_disjoint hDisj_HX_SA, Finset.union_comm,
      sumOverSet_union_disjoint hDisj_HX_SA.symm]
  have hinner : ∀ o' : ObsAssign (augDom D Up),
      sumOverSet (H \ X) (Nraw.Q H) o' = Nraw.QXY X Y o' := fun o' => by
    rw [sumOverSet_eq_sumOver, ← Nraw.QXY_eq_sumOver_anc hDisj o']
  rw [sumOverSet_congr (fun o' _ => hinner o'), sumOverSet_eq_sumOver,
      QXY_marginal Nraw hSA_X hDisj o]

/-- Invertibility of `terminalTrembleModel`: two raw models agree on `QXY X Y` iff their
terminal-trembled counterparts agree on `QXY X Y`. -/
private theorem terminalTremble_eq_iff {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (Up : Finset V) (Nraw₁ Nraw₂ : CausalModel G (augDom D Up))
    {X Y : Finset V} (hDisj : Disjoint X Y) :
    (∀ o, (terminalTrembleModel Up Nraw₁).QXY X Y o = (terminalTrembleModel Up Nraw₂).QXY X Y o) ↔
    (∀ o, Nraw₁.QXY X Y o = Nraw₂.QXY X Y o) := by
  let N₁ := terminalTrembleModel Up Nraw₁
  let N₂ := terminalTrembleModel Up Nraw₂
  let S := X ∩ termRes G Up
  constructor
  · intro hN
    -- Strong induction on `n`: for all `A ⊆ S` with `A.card ≤ n`, `Nraw₁` and `Nraw₂` agree on `X \ (S \ A)`.
    have hInd : ∀ n : ℕ, ∀ A : Finset V, A ⊆ S → A.card ≤ n →
        ∀ o, Nraw₁.QXY (X \ (S \ A)) Y o = Nraw₂.QXY (X \ (S \ A)) Y o := by
      intro n
      induction n with
      | zero =>
        intro A hAS hA0 o
        have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hA0)
        subst hAe
        have hSA_X : S \ ∅ ⊆ X := fun v hv => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        have hNsub : N₁.QXY (X \ (S \ ∅)) Y o = N₂.QXY (X \ (S \ ∅)) Y o := by
          rw [← QXY_marginal N₁ hSA_X hDisj o, ← QXY_marginal N₂ hSA_X hDisj o,
              ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
          exact sumOverSet_congr (fun o' _ => hN o')
        have hDisj' : Disjoint (X \ (S \ ∅)) Y := Disjoint.mono_left Finset.sdiff_subset hDisj
        have hInt0 : (X \ (S \ ∅)) ∩ termRes G Up = ∅ := by
          ext v; simp only [S, Finset.sdiff_empty, Finset.mem_inter, Finset.mem_sdiff,
            Finset.notMem_empty, iff_false]
          tauto
        rw [terminalTremble_QXY Up Nraw₁ hDisj' o, terminalTremble_QXY Up Nraw₂ hDisj' o,
            hInt0] at hNsub
        simpa using hNsub
      | succ n ih =>
        intro A hAS hAle o
        let X' := X \ (S \ A)
        have hSA_X : S \ A ⊆ X := fun v hv => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
        have hDisj' : Disjoint X' Y := Disjoint.mono_left Finset.sdiff_subset hDisj
        have hIntA : X' ∩ termRes G Up = A := by
          ext v; simp only [X', S, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hvX, hvnot⟩, hvT⟩
            by_contra hvA
            exact hvnot ⟨⟨hvX, hvT⟩, hvA⟩
          · intro hvA
            have hvS := hAS hvA
            exact ⟨⟨(Finset.mem_inter.mp hvS).1, fun h => h.2 hvA⟩, (Finset.mem_inter.mp hvS).2⟩
        have hNsub : N₁.QXY X' Y o = N₂.QXY X' Y o := by
          rw [← QXY_marginal N₁ hSA_X hDisj o, ← QXY_marginal N₂ hSA_X hDisj o,
              ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
          exact sumOverSet_congr (fun o' _ => hN o')
        rw [terminalTremble_QXY Up Nraw₁ hDisj' o, terminalTremble_QXY Up Nraw₂ hDisj' o,
            hIntA] at hNsub
        rw [← Finset.add_sum_erase A.powerset _ (Finset.mem_powerset_self A),
            ← Finset.add_sum_erase A.powerset _ (Finset.mem_powerset_self A)] at hNsub
        have hrest_eq :
            (∑ B ∈ A.powerset.erase A,
              ((1 : ℝ) / 2) ^ A.card * (∏ v ∈ A \ B, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) *
                Nraw₁.QXY (X' \ (A \ B)) Y o) =
            (∑ B ∈ A.powerset.erase A,
              ((1 : ℝ) / 2) ^ A.card * (∏ v ∈ A \ B, (Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) *
                Nraw₂.QXY (X' \ (A \ B)) Y o) := by
          apply Finset.sum_congr rfl; intro B hB
          have hBne : B ≠ A := (Finset.mem_erase.mp hB).1
          have hBA : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
          have hBlt : B.card < A.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBne⟩)
          have hSetEq : X' \ (A \ B) = X \ (S \ B) := by
            ext v; simp only [X', Finset.mem_sdiff]
            by_cases hvB : v ∈ B
            · have hvA := hBA hvB; simp [hvB, hvA]
            · by_cases hvA : v ∈ A
              · simp [hvB, hvA, hAS hvA]
              · simp [hvB, hvA]
          rw [hSetEq, ih B (Finset.Subset.trans hBA hAS) (by omega) o]
        rw [hrest_eq, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.sdiff_empty] at hNsub
        have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ A.card := pow_pos (by norm_num) _
        have hmul_eq : ((1 : ℝ) / 2) ^ A.card * Nraw₁.QXY X' Y o =
            ((1 : ℝ) / 2) ^ A.card * Nraw₂.QXY X' Y o := by linarith
        exact mul_left_cancel₀ (ne_of_gt hpos) hmul_eq
    intro o
    have hS := hInd S.card S Finset.Subset.rfl le_rfl o
    simpa [Finset.sdiff_self, Finset.sdiff_empty] using hS
  · intro hRaw o
    rw [terminalTremble_QXY Up Nraw₁ hDisj o, terminalTremble_QXY Up Nraw₂ hDisj o]
    apply Finset.sum_congr rfl; intro A _
    congr 1
    have hSA_X : S \ A ⊆ X := fun v hv => (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
    rw [← QXY_marginal Nraw₁ hSA_X hDisj o, ← QXY_marginal Nraw₂ hSA_X hDisj o,
        ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
    exact sumOverSet_congr (fun o' _ => hRaw o')

/-- **Explicit Witness Transport for `UpstreamHeightOne` (`upstreamHeightOne_crossScope_twin_to_SEM`):**
Any positive parent-local `CrossScopeDistrictModel` twin `(M₁, M₂)` agreeing on a disjoint premise
family `𝒟` and separating a disjoint target `(X_T, Y_T)` on `D` transports to a strictly positive
SEM twin `(N₁, N₂)` on `augDom D Up` agreeing on ALL premises in `𝒟` and separating `(X_T, Y_T)`. -/
theorem upstreamHeightOne_crossScope_twin_to_SEM {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up X_T Y_T : Finset V} {𝒟 : Finset (Finset V × Finset V)}
    (hg : UpstreamHeightOne G Up)
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T)
    (M₁ M₂ : CrossScopeDistrictModel G D) (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hPrem : ∀ p ∈ 𝒟, ∀ o, csQuery M₁ p.1 p.2 o = csQuery M₂ p.1 p.2 o)
    (o₀ : ObsAssign D) (hSep : csQuery M₁ X_T Y_T o₀ ≠ csQuery M₂ X_T Y_T o₀) :
    ∃ N₁ N₂ : CausalModel G (augDom D Up),
      N₁.IsPositive ∧ N₂.IsPositive ∧
      (∀ p ∈ 𝒟, ∀ o, N₁.QXY p.1 p.2 o = N₂.QXY p.1 p.2 o) ∧
      ∃ o : ObsAssign (augDom D Up), N₁.QXY X_T Y_T o ≠ N₂.QXY X_T Y_T o := by
  let Res := Finset.univ \ Up
  let Lab := LabType V D.Dom (OrigPaDom G D)
  let k := Fintype.card Lab
  have hk_ge2 : 2 ≤ k := card_labType_ge_two (V := V) (Act := D.Dom) (SetDom := OrigPaDom G D)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Common strict lower bound `qmin > 0` for `extQ M₁` and `extQ M₂`
  let Sinv : ℝ := 2 + ∑ C ∈ (Finset.univ : Finset V).powerset,
    ∑ a : ObsAssign D, ∑ s : (∀ v : V, OrigPaDom G D v),
      ((extQ M₁ C a s)⁻¹ + (extQ M₂ C a s)⁻¹)
  have hSinv_pos : 0 < Sinv := by
    dsimp only [Sinv]
    have hnn : 0 ≤ ∑ C ∈ (Finset.univ : Finset V).powerset,
        ∑ a : ObsAssign D, ∑ s : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C a s)⁻¹ + (extQ M₂ C a s)⁻¹) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        add_nonneg (le_of_lt (inv_pos.mpr (extQ_pos M₁ _ _ _)))
          (le_of_lt (inv_pos.mpr (extQ_pos M₂ _ _ _))))))
    linarith
  let qmin : ℝ := 1 / Sinv
  have hqmin_pos : 0 < qmin := one_div_pos.mpr hSinv_pos
  have hqmin_le : ∀ C a s, qmin ≤ extQ M₁ C a s ∧ qmin ≤ extQ M₂ C a s := by
    intro C a s
    have hnn : ∀ C' a' s', 0 ≤ (extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹ := fun C' a' s' =>
      add_nonneg (le_of_lt (inv_pos.mpr (extQ_pos M₁ C' a' s')))
        (le_of_lt (inv_pos.mpr (extQ_pos M₂ C' a' s')))
    have h1 : (extQ M₁ C a s)⁻¹ + (extQ M₂ C a s)⁻¹ ≤
        ∑ s' : (∀ v : V, OrigPaDom G D v), ((extQ M₁ C a s')⁻¹ + (extQ M₂ C a s')⁻¹) :=
      Finset.single_le_sum (f := fun s' => (extQ M₁ C a s')⁻¹ + (extQ M₂ C a s')⁻¹)
        (fun s' _ => hnn C a s') (Finset.mem_univ s)
    have h2 : (∑ s' : (∀ v : V, OrigPaDom G D v), ((extQ M₁ C a s')⁻¹ + (extQ M₂ C a s')⁻¹)) ≤
        ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹) :=
      Finset.single_le_sum
        (f := fun a' => ∑ s' : (∀ v : V, OrigPaDom G D v), ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹))
        (fun a' _ => Finset.sum_nonneg (fun s' _ => hnn C a' s')) (Finset.mem_univ a)
    have h3 : (∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹)) ≤
        ∑ C' ∈ (Finset.univ : Finset V).powerset,
          ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
            ((extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹) :=
      Finset.single_le_sum
        (f := fun C' => ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹))
        (fun C' _ => Finset.sum_nonneg (fun a' _ => Finset.sum_nonneg (fun s' _ => hnn C' a' s')))
        (Finset.mem_powerset.mpr (Finset.subset_univ C))
    have hinv1 : (extQ M₁ C a s)⁻¹ < Sinv := by
      have hpos2 := inv_pos.mpr (extQ_pos M₂ C a s)
      dsimp only [Sinv]; linarith
    have hinv2 : (extQ M₂ C a s)⁻¹ < Sinv := by
      have hpos1 := inv_pos.mpr (extQ_pos M₁ C a s)
      dsimp only [Sinv]; linarith
    constructor
    · dsimp only [qmin]
      rw [div_le_iff₀ hSinv_pos]
      have hm := mul_lt_mul_of_pos_left hinv1 (extQ_pos M₁ C a s)
      rw [mul_inv_cancel₀ (ne_of_gt (extQ_pos M₁ C a s))] at hm
      linarith
    · dsimp only [qmin]
      rw [div_le_iff₀ hSinv_pos]
      have hm := mul_lt_mul_of_pos_left hinv2 (extQ_pos M₂ C a s)
      rw [mul_inv_cancel₀ (ne_of_gt (extQ_pos M₂ C a s))] at hm
      linarith
  let lam : ℝ := min ((1 : ℝ) / 4) (qmin / (16 * (k : ℝ)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hqmin_pos (by positivity))
  have hlam_half : lam < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_small : lam < qmin / (8 * (k : ℝ)) := by
    have hle := min_le_right ((1 : ℝ) / 4) (qmin / (16 * (k : ℝ)))
    have hlt : qmin / (16 * (k : ℝ)) < qmin / (8 * (k : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 < qmin * (k : ℝ) := mul_pos hqmin_pos hk_pos
      linarith
    exact lt_of_le_of_lt hle hlt
  -- Obtain strictly positive edge-local active kernels `K₁, K₂` for `M₁, M₂` with common `Lab, lam`
  obtain ⟨K₁, hK₁_loc, hK₁_pos, hK₁_sum, hK₁_mom⟩ :=
    edgeLabel_posRealize_connectedMoments G Res D.Dom (OrigPaDom G D) Lab (Function.Embedding.refl Lab)
      hqmin_pos hlam_pos hlam_half hlam_small (extQ M₁)
      (fun C a s => extQ_local hLoc₁ C (fun v hv => canonA_eq_on C a hv) (fun v hv => canonS_eq_on C s hv))
      (fun C _ _ a s => (hqmin_le C a s).1)
      (fun C _ _ a s => extQ_le_one M₁ C a s)
  obtain ⟨K₂, hK₂_loc, hK₂_pos, hK₂_sum, hK₂_mom⟩ :=
    edgeLabel_posRealize_connectedMoments G Res D.Dom (OrigPaDom G D) Lab (Function.Embedding.refl Lab)
      hqmin_pos hlam_pos hlam_half hlam_small (extQ M₂)
      (fun C a s => extQ_local hLoc₂ C (fun v hv => canonA_eq_on C a hv) (fun v hv => canonS_eq_on C s hv))
      (fun C _ _ a s => (hqmin_le C a s).2)
      (fun C _ _ a s => extQ_le_one M₂ C a s)
  let Nraw₁ := mkRawHeightOneModel (Up := Up) M₁ hLoc₁ Lab K₁ hK₁_loc hK₁_pos hK₁_sum
  let Nraw₂ := mkRawHeightOneModel (Up := Up) M₂ hLoc₂ Lab K₂ hK₂_loc hK₂_pos hK₂_sum
  let N₁ := terminalTrembleModel Up Nraw₁
  let N₂ := terminalTrembleModel Up Nraw₂
  -- Strict positivity of `N₁` and `N₂` (height ≤ 1 ensures nonterminal residual vertices have all parents in `Up`)
  have hPos_of_raw : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
      (K : ∀ v : V, (U → Lab) → D.Dom v → OrigPaDom G D v → ℝ)
      (hKl : ∀ v l₁ l₂ av sv, (∀ u, G.uHasChild u v → l₁ u = l₂ u) → K v l₁ av sv = K v l₂ av sv)
      (hKp : ∀ v lat av sv, 0 < K v lat av sv)
      (hKs : ∀ v lat sv, ∑ av : D.Dom v, K v lat av sv < 1),
      (terminalTrembleModel Up (mkRawHeightOneModel (Up := Up) M hLoc Lab K hKl hKp hKs)).IsPositive := by
    intro M hLoc K hKl hKp hKs
    apply isPositive_of_pos
    · intro _ _; exact inv_pos.mpr hk_pos
    · intro v o lat
      dsimp only [terminalTrembleModel]
      by_cases htV : v ∈ termRes G Up
      · rw [ite_eq_left htV]
        have hnn := (mkRawHeightOneModel (Up := Up) M hLoc Lab K hKl hKp hKs).pV_nonneg v o lat
        have hinv : (0 : ℝ) < ((Fintype.card ((augDom D Up).Dom v) : ℝ)⁻¹) :=
          inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        linarith
      · rw [ite_eq_right htV]
        dsimp only [mkRawHeightOneModel]
        by_cases hvUp : v ∈ Up
        · rw [dite_eq_left hvUp]; exact M.pos {v} _
        · rw [dite_eq_right hvUp]
          -- `v ∉ Up` and `v ∉ termRes G Up` implies `v` has a directed child `c ∉ Up`
          have hexChild : ∃ c : V, G.dir v c := by
            by_contra hno
            apply htV
            exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvUp⟩,
              fun c hc => hno ⟨c, hc⟩⟩
          obtain ⟨c, hvc⟩ := hexChild
          have hcRes : c ∉ Up := fun hcUp => hvUp (hg.1.2 v c hvc hcUp)
          have hpa_all : AllPaActive G v o := by
            intro w hw
            have hwv : G.dir w v := (Finset.mem_filter.mp hw).2
            have hwUp : w ∈ Up := by
              by_contra hwRes
              exact hg.2 w v c hwRes hvUp hcRes hwv hvc
            exact isActiveAt_of_mem_up o hwUp
          rw [ite_eq_left hpa_all]
          cases resEquiv hvUp (o v) with
          | some a => exact hKp v lat a _
          | none => linarith [hKs v lat (fun w => toOrig o w.1)]
  refine ⟨N₁, N₂, hPos_of_raw M₁ hLoc₁ K₁ hK₁_loc hK₁_pos hK₁_sum,
    hPos_of_raw M₂ hLoc₂ K₂ hK₂_loc hK₂_pos hK₂_sum, ?_, ?_⟩
  · -- Agreement on every premise `(X_P, Y_P) ∈ 𝒟`
    intro p hp
    have hDisjP := hd p hp
    rw [terminalTremble_eq_iff Up Nraw₁ Nraw₂ hDisjP]
    intro o'
    have hall := qxy_eq_all_of_active_eq_subsets hDisjP Nraw₁ Nraw₂ (by
      intro X hX o'' hAct
      have hDisjX : Disjoint X p.2 := Disjoint.mono_left hX hDisjP
      rw [heightOne_rawActiveQuery hg.1 M₁ hLoc₁ Lab lam K₁ hK₁_loc hK₁_pos hK₁_sum hK₁_mom hDisjX o'' hAct,
          heightOne_rawActiveQuery hg.1 M₂ hLoc₂ Lab lam K₂ hK₂_loc hK₂_pos hK₂_sum hK₂_mom hDisjX o'' hAct]
      have hcs : csQuery M₁ X p.2 (toOrig o'') = csQuery M₂ X p.2 (toOrig o'') := by
        rw [← csQuery_marginalize M₁ hDisjP hX (toOrig o''),
            ← csQuery_marginalize M₂ hDisjP hX (toOrig o'')]
        exact sumOverSet_congr (fun o_orig _ => hPrem p hp o_orig)
      rw [hcs])
    exact hall p.1 Finset.Subset.rfl o'
  · -- Separation on target `(X_T, Y_T)`
    by_contra hno
    have hEqAll : ∀ o : ObsAssign (augDom D Up), N₁.QXY X_T Y_T o = N₂.QXY X_T Y_T o := by
      intro o; by_contra hne; exact hno ⟨o, hne⟩
    have hRawEq := (terminalTremble_eq_iff Up Nraw₁ Nraw₂ ht).mp hEqAll (ofOrig (Up := Up) o₀)
    rw [heightOne_rawActiveQuery hg.1 M₁ hLoc₁ Lab lam K₁ hK₁_loc hK₁_pos hK₁_sum hK₁_mom ht
          (ofOrig o₀) (fun v _ => isActiveAt_ofOrig o₀ v),
        heightOne_rawActiveQuery hg.1 M₂ hLoc₂ Lab lam K₂ hK₂_loc hK₂_pos hK₂_sum hK₂_mom ht
          (ofOrig o₀) (fun v _ => isActiveAt_ofOrig o₀ v)] at hRawEq
    have hNoEr : ¬ HasErasedPa G (G.ancIn (Finset.univ \ Y_T) X_T \ Up) (ofOrig (Up := Up) o₀) := by
      rintro ⟨_, _, w, _, _, hnot⟩
      exact hnot (isActiveAt_ofOrig o₀ w)
    rw [ite_eq_right hNoEr, ite_eq_right hNoEr, toOrig_ofOrig] at hRawEq
    have hcPos : 0 < ∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) X_T \ Up),
        (edgeMult G (Fintype.card Lab) C * lam ^ (C.card * C.card) /
          (4 * (Fintype.card Lab : ℝ))) :=
      Finset.prod_pos (fun C _ => div_pos
        (mul_pos (edgeMult_pos G (by change 1 ≤ k; omega) C) (pow_pos hlam_pos _))
        (by positivity))
    exact hSep (mul_left_cancel₀ (ne_of_gt hcPos) hRawEq)

/-- **HEADLINE THEOREM 1 (`upstreamHeightOne_gapA`):**
For ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U`, ANY partition of `V` into an
upstream Markovian DAG `Up` and a residual ADMG `Res = univ \ Up` of directed height `≤ 1`, ANY
disjoint partial-scope premise family `𝒟`, and ANY disjoint target `(X_T, Y_T)`:
`PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T`. -/
theorem upstreamHeightOne_gapA {G : SemiMarkovianGraph V U}
    {Up X_T Y_T : Finset V} {𝒟 : Finset (Finset V × Finset V)}
    (hg : UpstreamHeightOne G Up)
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T) :
    PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  constructor
  · intro hPG D M₁ M₂ hLoc₁ hLoc₂ hPrem o₀
    by_contra hSep
    obtain ⟨N₁, N₂, hpos₁, hpos₂, hNPrem, o, hNSep⟩ :=
      upstreamHeightOne_crossScope_twin_to_SEM hg hd ht M₁ M₂ hLoc₁ hLoc₂ hPrem o₀ hSep
    exact hNSep (hPG (augDom D Up) N₁ N₂ hpos₁ hpos₂ hNPrem o)
  · exact CrossScopeIdentifiable.imp_PGIdentifiable

end HeightOneClosure

/-! ==========================================================================
## Section 5 — Headline Theorem 2: Arbitrary Depth with Paralleled Residual Arrows
========================================================================== -/

section ParallelArrowsClosure

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Augmented directed-parent tuple domain at vertex `v`. -/
abbrev AugPaDom (G : SemiMarkovianGraph V U) (D : ObsDomain V) (Up : Finset V) (v : V) : Type :=
  ∀ w : G.pa v, (augDom D Up).Dom w.1

/-- Every entry of an augmented parent tuple `sv : AugPaDom G D Up v` is active (non-erased). -/
def AllPaActiveSet {G : SemiMarkovianGraph V U} {D : ObsDomain V} {Up : Finset V}
    (v : V) (sv : AugPaDom G D Up v) : Prop :=
  ∀ (w : G.pa v) (hw : w.1 ∉ Up), (resEquiv hw (sv w)).isSome = true

private instance instDecAllPaActiveSet {G : SemiMarkovianGraph V U} {D : ObsDomain V} {Up : Finset V}
    (v : V) (sv : AugPaDom G D Up v) : Decidable (AllPaActiveSet v sv) := by
  unfold AllPaActiveSet; infer_instance

/-- Project an augmented parent tuple to `OrigPaDom G D v`, using arbitrary defaults at erased sites. -/
noncomputable def toOrigPa {G : SemiMarkovianGraph V U} {D : ObsDomain V} {Up : Finset V}
    {v : V} (sv : AugPaDom G D Up v) : OrigPaDom G D v :=
  fun w =>
    if hw : w.1 ∈ Up then upEquiv hw (sv w)
    else (resEquiv hw (sv w)).getD (Classical.arbitrary (D.Dom w.1))

private lemma toOrigPa_of_assign {G : SemiMarkovianGraph V U} {D : ObsDomain V} {Up : Finset V}
    (v : V) (o : ObsAssign (augDom D Up)) :
    toOrigPa (fun w : G.pa v => o w.1) = (fun w : G.pa v => toOrig o w.1) := by
  funext w; rfl

private lemma allPaActiveSet_iff_allPaActive {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V} (v : V) (o : ObsAssign (augDom D Up)) :
    AllPaActiveSet v (fun w : G.pa v => o w.1) ↔ AllPaActive G v o := by
  unfold AllPaActiveSet AllPaActive IsActiveAt
  exact ⟨fun h w hw hwUp => h ⟨w, hw⟩ hwUp, fun h w hwUp => h w.1 w.2 hwUp⟩

/-- **Inclusion–Exclusion at Fixed Local Settings (`allActive_localMoments_determine_Q`):**
If two `CausalModel G (augDom D Up)`s agree identically on upstream CPTs `v ∈ Up` (independent of
latents) and have identical all-active independent-setting moments on every residual subset
`T ⊆ univ \ Up`, then `N₁.Q S o = N₂.Q S o` for EVERY `S : Finset V` and EVERY `o`! -/
private theorem allActive_localMoments_determine_Q {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V}
    (N₁ N₂ : CausalModel G (augDom D Up))
    (hUp_eq : ∀ v ∈ Up, ∀ (o : ObsAssign (augDom D Up))
      (l₁ : ∀ u, N₁.DomU u) (l₂ : ∀ u, N₂.DomU u),
      N₁.pV v o l₁ = N₂.pV v o l₂)
    (hUp_indep₁ : ∀ v ∈ Up, ∀ (o : ObsAssign (augDom D Up)) (l₁ l₂ : ∀ u, N₁.DomU u),
      N₁.pV v o l₁ = N₁.pV v o l₂)
    (hMom : ∀ (T : Finset V), T ⊆ Finset.univ \ Up →
      ∀ (a : ObsAssign D) (o : ObsAssign (augDom D Up)),
      (∑ lat : ∀ u, N₁.DomU u,
        (∏ v ∈ T, if hv : v ∉ Up then
          N₁.pV v (Function.update o v ((resEquiv hv).symm (some (a v)))) lat else 1) *
        (∏ u : U, N₁.pU u (lat u))) =
      (∑ lat : ∀ u, N₂.DomU u,
        (∏ v ∈ T, if hv : v ∉ Up then
          N₂.pV v (Function.update o v ((resEquiv hv).symm (some (a v)))) lat else 1) *
        (∏ u : U, N₂.pU u (lat u)))) :
    ∀ (S : Finset V) (o : ObsAssign (augDom D Up)), N₁.Q S o = N₂.Q S o := by
  intro S o
  let l1₀ : ∀ u, N₁.DomU u := fun u => Classical.arbitrary (N₁.DomU u)
  let l2₀ : ∀ u, N₂.DomU u := fun u => Classical.arbitrary (N₂.DomU u)
  let S_Up := S ∩ Up
  let S_Res := S \ Up
  let S_act := S_Res.filter (fun v => IsActiveAt o v)
  let S_er := S_Res.filter (fun v => ¬ IsActiveAt o v)
  -- Helper: expand `N.Q S o` into upstream product times inclusion–exclusion over `B ∈ S_er.powerset`
  have hExpand : ∀ (N : CausalModel G (augDom D Up)) (l₀ : ∀ u, N.DomU u),
      (∀ v ∈ Up, ∀ l, N.pV v o l = N.pV v o l₀) →
      N.Q S o = (∏ v ∈ S_Up, N.pV v o l₀) *
        ∑ B ∈ S_er.powerset, ((-1 : ℝ) ^ B.card) *
          ∑ aB : (∀ v : B, D.Dom v.1),
            let aFull : ObsAssign D := fun v =>
              if h : v ∈ B then aB ⟨v, h⟩ else toOrig o v
            ∑ lat : ∀ u, N.DomU u,
              (∏ v ∈ S_act ∪ B,
                if hv : v ∉ Up then
                  N.pV v (Function.update o v ((resEquiv hv).symm (some (aFull v)))) lat
                else 1) * (∏ u : U, N.pU u (lat u)) := by
    intro N l₀ hInd
    have hSplitS : S = S_Up ∪ S_Res := by
      ext v; simp only [S_Up, S_Res, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hv : v ∈ Up <;> simp [hv]
    have hDisjS : Disjoint S_Up S_Res := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hSplitRes : S_Res = S_act ∪ S_er := by
      ext v; simp only [S_act, S_er, Finset.mem_union, Finset.mem_filter]
      by_cases h : IsActiveAt o v <;> simp [h]
    have hDisjAE : Disjoint S_act S_er := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    unfold CausalModel.Q
    have hprod_lat : ∀ lat : ∀ u, N.DomU u,
        (∏ v ∈ S, N.pV v o lat) =
          (∏ v ∈ S_Up, N.pV v o l₀) *
            ∑ B ∈ S_er.powerset, ((-1 : ℝ) ^ B.card) *
              ∑ aB : (∀ v : B, D.Dom v.1),
                let aFull : ObsAssign D := fun v =>
                  if h : v ∈ B then aB ⟨v, h⟩ else toOrig o v
                ∏ v ∈ S_act ∪ B,
                  if hv : v ∉ Up then
                    N.pV v (Function.update o v ((resEquiv hv).symm (some (aFull v)))) lat
                  else 1 := by
      intro lat
      conv_lhs => rw [hSplitS, Finset.prod_union hDisjS, hSplitRes, Finset.prod_union hDisjAE]
      have hUpP : ∏ v ∈ S_Up, N.pV v o lat = ∏ v ∈ S_Up, N.pV v o l₀ :=
        Finset.prod_congr rfl (fun v hv => hInd v (Finset.mem_inter.mp hv).2 lat)
      rw [hUpP]
      congr 1
      -- Expand each erased vertex `v ∈ S_er` as `1 + (- ∑ a, N.pV v (upd_some a) lat)`
      have her_eq : ∏ v ∈ S_er, N.pV v o lat =
          ∏ v ∈ S_er, ((if hv : v ∉ Up then
              -(∑ a : D.Dom v, N.pV v (Function.update o v ((resEquiv hv).symm (some a))) lat)
            else 0) + 1) := by
        apply Finset.prod_congr rfl; intro v hv
        have hvRes : v ∉ Up := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvNot : ¬ IsActiveAt o v := (Finset.mem_filter.mp hv).2
        rw [dite_eq_left hvRes]
        have hsum1 := N.pV_sum_one v o lat
        rw [← Equiv.sum_comp (resEquiv hvRes).symm, sum_option_real] at hsum1
        have hnone : (resEquiv hvRes).symm none = o v := by
          have := resEquiv_eq_none_of_not_active hvRes hvNot
          rw [← this, Equiv.symm_apply_apply]
        rw [hnone, Function.update_eq_self] at hsum1
        linarith
      rw [her_eq, finset_prod_add_powerset, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro B hB
      have hBsub : B ⊆ S_er := Finset.mem_powerset.mp hB
      rw [Finset.prod_const_one, mul_one]
      have hneg : ∏ v ∈ B, (if hv : v ∉ Up then
            -(∑ a : D.Dom v, N.pV v (Function.update o v ((resEquiv hv).symm (some a))) lat)
          else 0) =
          ((-1 : ℝ) ^ B.card) * ∏ v : B,
            (∑ a : D.Dom v.1, N.pV v.1 (Function.update o v.1
              ((resEquiv (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBsub v.2)).1).2).symm (some a))) lat) := by
        rw [← Finset.prod_coe_sort B]
        have hrew : ∀ v : B,
            (if hv : v.1 ∉ Up then
              -(∑ a : D.Dom v.1, N.pV v.1 (Function.update o v.1 ((resEquiv hv).symm (some a))) lat)
            else 0) =
            (-1 : ℝ) * ∑ a : D.Dom v.1, N.pV v.1 (Function.update o v.1
              ((resEquiv (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBsub v.2)).1).2).symm (some a))) lat := by
          intro v
          have hvRes : v.1 ∉ Up := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBsub v.2)).1).2
          rw [dite_eq_left hvRes]; ring
        simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [hneg, Fintype.prod_sum, ← mul_assoc, mul_comm (∏ v ∈ S_act, N.pV v o lat),
          mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro aB _
      let aFull : ObsAssign D := fun v => if h : v ∈ B then aB ⟨v, h⟩ else toOrig o v
      have hDisjAB : Disjoint S_act B := Disjoint.mono_right hBsub hDisjAE
      rw [Finset.prod_union hDisjAB]
      congr 1
      · apply Finset.prod_congr rfl; intro v hv
        have hvRes : v ∉ Up := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        have hvAct : IsActiveAt o v := (Finset.mem_filter.mp hv).2
        have hvNotB : v ∉ B := Finset.disjoint_left.mp hDisjAB hv
        rw [dite_eq_left hvRes]
        dsimp only
        rw [dite_eq_right hvNotB, ← resEquiv_eq_some_toOrig hvRes hvAct, Equiv.symm_apply_apply,
            Function.update_eq_self]
      · rw [← Finset.prod_coe_sort B]
        apply Finset.prod_congr rfl; intro v _
        have hvRes : v.1 ∉ Up := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBsub v.2)).1).2
        rw [dite_eq_left hvRes]
        dsimp only
        rw [dite_eq_left v.2]
    simp_rw [hprod_lat, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro B _
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  -- Apply `hExpand` to both `N₁` and `N₂`
  have hInd₂ : ∀ v ∈ Up, ∀ l, N₂.pV v o l = N₂.pV v o l2₀ := fun v hv l =>
    (hUp_eq v hv o l1₀ l).symm.trans (hUp_eq v hv o l1₀ l2₀)
  rw [hExpand N₁ l1₀ (fun v hv l => hUp_indep₁ v hv o l l1₀), hExpand N₂ l2₀ hInd₂]
  have hUpProd : ∏ v ∈ S_Up, N₁.pV v o l1₀ = ∏ v ∈ S_Up, N₂.pV v o l2₀ :=
    Finset.prod_congr rfl (fun v hv => hUp_eq v (Finset.mem_inter.mp hv).2 o l1₀ l2₀)
  rw [hUpProd]
  congr 1
  apply Finset.sum_congr rfl; intro B hB
  congr 1
  apply Finset.sum_congr rfl; intro aB _
  let aFull : ObsAssign D := fun v => if h : v ∈ B then aB ⟨v, h⟩ else toOrig o v
  have hTsub : S_act ∪ B ⊆ Finset.univ \ Up := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvA | hvB
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvA).1).2⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hvB)).1).2⟩
  exact hMom (S_act ∪ B) hTsub aFull o

/-- Provisional real+dummy SEM on `augDom D Up` using combined edge-local kernel `Kcomb`. -/
private noncomputable def mkProvParalleledModel {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (LabAll : Type) [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (Kcomb : ∀ v : V, LabAll → D.Dom v → AugPaDom G D Up v → ℝ)
    (hK_nn : ∀ v t av sv, 0 ≤ Kcomb v t av sv)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt1 : lam < 1)
    (hK_sum : ∀ v t sv, ∑ av : D.Dom v, Kcomb v t av sv ≤ lam) :
    CausalModel G (augDom D Up) where
  DomU _ := LabAll
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := ((Fintype.card LabAll : ℝ)⁻¹)
  pU_nonneg _ _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  pU_sum_one _ := by
    have hk : (0 : ℝ) < (Fintype.card LabAll : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hk)]
  pV v o lat :=
    if hv : v ∈ Up then
      M.q {v} (toOrig o)
    else
      match resEquiv hv (o v) with
      | some a => edgeKernel G Kcomb v lat a (fun w => o w.1)
      | none => 1 - ∑ a : D.Dom v, edgeKernel G Kcomb v lat a (fun w => o w.1)
  pV_nonneg v o lat := by
    by_cases hv : v ∈ Up
    · rw [dite_eq_left hv]; exact le_of_lt (M.pos {v} _)
    · rw [dite_eq_right hv]
      cases resEquiv hv (o v) with
      | some a => exact edgeKernel_nonneg G Kcomb hK_nn v lat a _
      | none =>
        have hle := edgeKernel_sum_le G Kcomb (le_of_lt hlam_pos) hK_sum v lat (fun w => o w.1)
        linarith
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    by_cases hvUp : v ∈ Up
    · rw [dite_eq_left hvUp, dite_eq_left hvUp]
      apply hLoc {v}
      intro w hw
      rcases Finset.mem_union.mp hw with hws | hwpa
      · have hwv : w = v := Finset.mem_singleton.mp hws
        subst hwv; exact toOrig_congr_at hv
      · rcases mem_paSet_iff.mp hwpa with ⟨v', hv', hdw⟩
        have hv'v : v' = v := Finset.mem_singleton.mp hv'
        subst hv'v
        exact toOrig_congr_at (hdir w hdw)
    · rw [dite_eq_right hvUp, dite_eq_right hvUp]
      have hsv : (fun w : G.pa v => o₁ w.1) = (fun w : G.pa v => o₂ w.1) := by
        funext w; exact hdir w.1 (Finset.mem_filter.mp w.2).2
      rw [hv, hsv]
      cases resEquiv hvUp (o₂ v) with
      | some a => exact edgeKernel_local G Kcomb v hlat a _
      | none =>
        dsimp only
        congr 1
        exact Finset.sum_congr rfl (fun a _ => edgeKernel_local G Kcomb v hlat a _)
  pV_sum_one v o lat := by
    by_cases hvUp : v ∈ Up
    · simp_rw [dite_eq_left hvUp]
      rw [← Equiv.sum_comp (upEquiv hvUp).symm]
      have hrew : ∀ a : D.Dom v,
          M.q {v} (toOrig (Function.update o v ((upEquiv hvUp).symm a))) =
          M.q {v} (Function.update (toOrig o) v a) := fun a => by
        rw [toOrig_update_up o hvUp a]
      simp_rw [hrew]
      have hanc : G.ancIn {v} ∅ = ∅ := by ext x; simp [SemiMarkovianGraph.mem_ancIn_iff]
      have hm := M.ancMarginal (Finset.empty_subset {v}) hanc (toOrig o)
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq, crossScope_q_empty] at hm
      exact hm
    · simp_rw [dite_eq_right hvUp]
      have hsv_upd : ∀ x : (augDom D Up).Dom v,
          (fun w : G.pa v => Function.update o v x w.1) = (fun w : G.pa v => o w.1) := by
        intro x; funext w
        exact Function.update_of_ne (pa_ne_self G w.2) x o
      rw [← Equiv.sum_comp (resEquiv hvUp).symm, sum_option_real]
      have hnone :
          (match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm none) v) with
           | some a => edgeKernel G Kcomb v lat a (fun w => Function.update o v ((resEquiv hvUp).symm none) w.1)
           | none => 1 - ∑ a : D.Dom v, edgeKernel G Kcomb v lat a
               (fun w => Function.update o v ((resEquiv hvUp).symm none) w.1)) =
          1 - ∑ a : D.Dom v, edgeKernel G Kcomb v lat a (fun w => o w.1) := by
        rw [Function.update_self, Equiv.apply_symm_apply, hsv_upd]
      have hsome : ∀ a : D.Dom v,
          (match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm (some a)) v) with
           | some a' => edgeKernel G Kcomb v lat a' (fun w => Function.update o v ((resEquiv hvUp).symm (some a)) w.1)
           | none => 1 - ∑ a' : D.Dom v, edgeKernel G Kcomb v lat a'
               (fun w => Function.update o v ((resEquiv hvUp).symm (some a)) w.1)) =
          edgeKernel G Kcomb v lat a (fun w => o w.1) := by
        intro a
        rw [Function.update_self, Equiv.apply_symm_apply, hsv_upd]
      rw [hnone, Finset.sum_congr rfl (fun a _ => hsome a)]
      ring

/-- Strictly positive SEM on `augDom D Up` built from an edge-local augmented-setting kernel `K_pos`. -/
private noncomputable def mkPosAugModel {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (LabAll : Type) [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (K_pos : ∀ v : V, (U → LabAll) → D.Dom v → AugPaDom G D Up v → ℝ)
    (hK_loc : ∀ v l₁ l₂ av sv, (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
      K_pos v l₁ av sv = K_pos v l₂ av sv)
    (hK_pos : ∀ v lat av sv, 0 < K_pos v lat av sv)
    (hK_sum : ∀ v lat sv, ∑ av : D.Dom v, K_pos v lat av sv < 1) :
    CausalModel G (augDom D Up) where
  DomU _ := LabAll
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU _ _ := ((Fintype.card LabAll : ℝ)⁻¹)
  pU_nonneg _ _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  pU_sum_one _ := by
    have hk : (0 : ℝ) < (Fintype.card LabAll : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hk)]
  pV v o lat :=
    if hv : v ∈ Up then
      M.q {v} (toOrig o)
    else
      match resEquiv hv (o v) with
      | some a => K_pos v lat a (fun w => o w.1)
      | none => 1 - ∑ a : D.Dom v, K_pos v lat a (fun w => o w.1)
  pV_nonneg v o lat := by
    by_cases hv : v ∈ Up
    · rw [dite_eq_left hv]; exact le_of_lt (M.pos {v} _)
    · rw [dite_eq_right hv]
      cases resEquiv hv (o v) with
      | some a => exact le_of_lt (hK_pos v lat a _)
      | none => linarith [hK_sum v lat (fun w => o w.1)]
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    by_cases hvUp : v ∈ Up
    · rw [dite_eq_left hvUp, dite_eq_left hvUp]
      apply hLoc {v}
      intro w hw
      rcases Finset.mem_union.mp hw with hws | hwpa
      · have hwv : w = v := Finset.mem_singleton.mp hws
        subst hwv; exact toOrig_congr_at hv
      · rcases mem_paSet_iff.mp hwpa with ⟨v', hv', hdw⟩
        have hv'v : v' = v := Finset.mem_singleton.mp hv'
        subst hv'v
        exact toOrig_congr_at (hdir w hdw)
    · rw [dite_eq_right hvUp, dite_eq_right hvUp]
      have hsv : (fun w : G.pa v => o₁ w.1) = (fun w : G.pa v => o₂ w.1) := by
        funext w; exact hdir w.1 (Finset.mem_filter.mp w.2).2
      rw [hv, hsv]
      cases resEquiv hvUp (o₂ v) with
      | some a => exact hK_loc v l₁ l₂ a _ hlat
      | none =>
        dsimp only
        congr 1
        exact Finset.sum_congr rfl (fun a _ => hK_loc v l₁ l₂ a _ hlat)
  pV_sum_one v o lat := by
    by_cases hvUp : v ∈ Up
    · simp_rw [dite_eq_left hvUp]
      rw [← Equiv.sum_comp (upEquiv hvUp).symm]
      have hrew : ∀ a : D.Dom v,
          M.q {v} (toOrig (Function.update o v ((upEquiv hvUp).symm a))) =
          M.q {v} (Function.update (toOrig o) v a) := fun a => by
        rw [toOrig_update_up o hvUp a]
      simp_rw [hrew]
      have hanc : G.ancIn {v} ∅ = ∅ := by ext x; simp [SemiMarkovianGraph.mem_ancIn_iff]
      have hm := M.ancMarginal (Finset.empty_subset {v}) hanc (toOrig o)
      rw [Finset.sdiff_empty, sumOverSet_singleton_eq, crossScope_q_empty] at hm
      exact hm
    · simp_rw [dite_eq_right hvUp]
      have hsv_upd : ∀ x : (augDom D Up).Dom v,
          (fun w : G.pa v => Function.update o v x w.1) = (fun w : G.pa v => o w.1) := by
        intro x; funext w
        exact Function.update_of_ne (pa_ne_self G w.2) x o
      rw [← Equiv.sum_comp (resEquiv hvUp).symm, sum_option_real]
      have hnone :
          (match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm none) v) with
           | some a => K_pos v lat a (fun w => Function.update o v ((resEquiv hvUp).symm none) w.1)
           | none => 1 - ∑ a : D.Dom v, K_pos v lat a
               (fun w => Function.update o v ((resEquiv hvUp).symm none) w.1)) =
          1 - ∑ a : D.Dom v, K_pos v lat a (fun w => o w.1) := by
        rw [Function.update_self, Equiv.apply_symm_apply, hsv_upd]
      have hsome : ∀ a : D.Dom v,
          (match resEquiv hvUp (Function.update o v ((resEquiv hvUp).symm (some a)) v) with
           | some a' => K_pos v lat a' (fun w => Function.update o v ((resEquiv hvUp).symm (some a)) w.1)
           | none => 1 - ∑ a' : D.Dom v, K_pos v lat a'
               (fun w => Function.update o v ((resEquiv hvUp).symm (some a)) w.1)) =
          K_pos v lat a (fun w => o w.1) := by
        intro a
        rw [Function.update_self, Equiv.apply_symm_apply, hsv_upd]
      rw [hnone, Finset.sum_congr rfl (fun a _ => hsome a)]
      ring

private lemma mkPosAugModel_isPositive {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V}
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (LabAll : Type) [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (K_pos : ∀ v : V, (U → LabAll) → D.Dom v → AugPaDom G D Up v → ℝ)
    (hK_loc : ∀ v l₁ l₂ av sv, (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
      K_pos v l₁ av sv = K_pos v l₂ av sv)
    (hK_pos : ∀ v lat av sv, 0 < K_pos v lat av sv)
    (hK_sum : ∀ v lat sv, ∑ av : D.Dom v, K_pos v lat av sv < 1) :
    (mkPosAugModel (Up := Up) M hLoc LabAll K_pos hK_loc hK_pos hK_sum).IsPositive := by
  apply isPositive_of_pos
  · intro _ _; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  · intro v o lat
    change 0 < if hv : v ∈ Up then M.q {v} (toOrig o) else _
    by_cases hv : v ∈ Up
    · rw [dite_eq_left hv]; exact M.pos {v} _
    · rw [dite_eq_right hv]
      cases resEquiv hv (o v) with
      | some a => exact hK_pos v lat a _
      | none => linarith [hK_sum v lat (fun w => o w.1)]

/-- Admissibility condition for a real/dummy tag partition `B ⊆ X \ Up` at active report `o`:
(1) `D_set = (X \ Up) \ B` is disjoint from `A_Res = ancIn (univ \ Y) ((X ∩ Up) ∪ B) \ Up`,
(2) no bidirected edge joins `D_set` and `A_Res`, and
(3) no erased intervention in `Y` is a parent of `A_Res`. -/
def GoodTag (G : SemiMarkovianGraph V U) {D : ObsDomain V} (Up X Y B : Finset V)
    (o : ObsAssign (augDom D Up)) : Prop :=
  let A_Res := G.ancIn (Finset.univ \ Y) ((X ∩ Up) ∪ B) \ Up
  let D_set := (X \ Up) \ B
  Disjoint D_set A_Res ∧ NoCrossLatent G D_set A_Res ∧ ¬ HasErasedPa G A_Res o

private instance instDecGoodTag (G : SemiMarkovianGraph V U) {D : ObsDomain V}
    (Up X Y B : Finset V) (o : ObsAssign (augDom D Up)) :
    Decidable (GoodTag G Up X Y B o) := by
  unfold GoodTag NoCrossLatent
  infer_instance

/-- **Tag-Partition Active-Query Formula (`tagPartition_activeQuery`):**
Under `ResidualArrowsParalleled G Up`, for ANY disjoint `(X, Y)` and ANY `o` active on `X`, the
provisional real+dummy model `Nprov` decomposes as a sum over real/dummy report partitions
`B ⊆ X \ Up` with strictly positive, model-independent multipliers times `csQuery M ((X ∩ Up) ∪ B) Y (toOrig o)`. -/
private theorem tagPartition_activeQuery {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up : Finset V} (hg : ResidualArrowsParalleled G Up)
    (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
    (LabReal LabDummy LabAll : Type)
    [Fintype LabReal] [DecidableEq LabReal] [Nonempty LabReal]
    [Fintype LabDummy] [DecidableEq LabDummy] [Nonempty LabDummy]
    [Fintype LabAll] [DecidableEq LabAll] [Nonempty LabAll]
    (embR : LabReal ↪ LabAll) (embD : LabDummy ↪ LabAll)
    (hDisjEmb : ∀ tR tD, embR tR ≠ embD tD)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_lt1 : lam < 1)
    (Kreal : ∀ v : V, LabAll → D.Dom v → OrigPaDom G D v → ℝ)
    (hKR_nn : ∀ v t av sv, 0 ≤ Kreal v t av sv)
    (hKR_supp : ∀ v t av sv, Kreal v t av sv ≠ 0 → t ∈ Set.range embR)
    (hKR_sum : ∀ v t sv, ∑ av : D.Dom v, Kreal v t av sv ≤ lam)
    (hKR_mom : ∀ C, C ⊆ Finset.univ \ Up → G.IsSingleCComp C → ∀ a s,
      ∑ t : LabAll, ∏ v ∈ C, Kreal v t (a v) (s v) = lam ^ (C.card * C.card) * extQ M C a s / 8)
    (Kdummy : ∀ v : V, LabAll → D.Dom v → Unit → ℝ)
    (hKD_nn : ∀ v t av sv, 0 ≤ Kdummy v t av sv)
    (hKD_supp : ∀ v t av sv, Kdummy v t av sv ≠ 0 → t ∈ Set.range embD)
    (hKD_sum : ∀ v t sv, ∑ av : D.Dom v, Kdummy v t av sv ≤ lam)
    (hKD_mom : ∀ C, C ⊆ Finset.univ \ Up → G.IsSingleCComp C →
      ∀ (a : ObsAssign D) (s : ∀ _v : V, Unit),
      ∑ t : LabAll, ∏ v ∈ C, Kdummy v t (a v) (s v) = lam ^ (C.card * C.card) * unifWeight D C / 8)
    {X Y : Finset V} (hDisj : Disjoint X Y)
    (o : ObsAssign (augDom D Up)) (hActX : ∀ v ∈ X, IsActiveAt o v) :
    let Kcomb : ∀ v : V, LabAll → D.Dom v → AugPaDom G D Up v → ℝ :=
      fun v t av sv => (if AllPaActiveSet v sv then Kreal v t av (toOrigPa sv) else 0) + Kdummy v t av ()
    have hKc_nn : ∀ v t av sv, 0 ≤ Kcomb v t av sv := fun v t av sv =>
      add_nonneg (by split_ifs; exact hKR_nn v t av _; exact le_rfl) (hKD_nn v t av ())
    have hKc_sum : ∀ v t sv, ∑ av : D.Dom v, Kcomb v t av sv ≤ lam := fun v t sv => by
      dsimp only [Kcomb]
      by_cases htR : t ∈ Set.range embR
      · have hD0 : ∀ av : D.Dom v, Kdummy v t av () = 0 := fun av => by
          by_contra hne
          rcases htR with ⟨tR, rfl⟩
          rcases hKD_supp v _ av () hne with ⟨tD, hEq⟩
          exact hDisjEmb tR tD hEq.symm
        simp_rw [hD0, add_zero]
        by_cases hpa : AllPaActiveSet v sv
        · simp_rw [ite_eq_left hpa]; exact hKR_sum v t _
        · simp_rw [ite_eq_right hpa, Finset.sum_const_zero]; exact le_of_lt hlam_pos
      · have hR0 : ∀ av : D.Dom v, (if AllPaActiveSet v sv then Kreal v t av (toOrigPa sv) else 0) = 0 :=
          fun av => by
            split_ifs
            · by_contra hne; exact htR (hKR_supp v t av _ hne)
            · rfl
        simp_rw [hR0, zero_add]; exact hKD_sum v t ()
    let Nprov := mkProvParalleledModel (Up := Up) M hLoc LabAll Kcomb hKc_nn hlam_pos hlam_lt1 hKc_sum
    let k := Fintype.card LabAll
    let rC := fun C : Finset V => edgeMult G k C * lam ^ (C.card * C.card) / (8 * (k : ℝ))
    Nprov.QXY X Y o = ∑ B ∈ (X \ Up).powerset,
      if GoodTag G Up X Y B o then
        ((∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y) ((X ∩ Up) ∪ B) \ Up), rC C) *
         (∏ C ∈ G.ccomps ((X \ Up) \ B), rC C) * unifWeight D ((X \ Up) \ B)) *
          csQuery M ((X ∩ Up) ∪ B) Y (toOrig o)
      else 0 := by
  intro Kcomb hKc_nn hKc_sum Nprov k rC
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpU_sum : ∀ _u : U, ∑ _t : LabAll, (k : ℝ)⁻¹ = 1 := fun _ => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hk_pos)]
  let P := Finset.univ \ Y
  let P_Up := P ∩ Up
  let P_Res := P \ Up
  let X_Up := X ∩ Up
  let X_Res := X \ Up
  have hXP : X ⊆ P := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hDisj hv⟩
  -- Edge-level real and dummy response parts
  let KrealE : ∀ v : V, (U → LabAll) → D.Dom v → ObsAssign (augDom D Up) → ℝ :=
    fun v lat av o' => if AllPaActive G v o' then edgeKernel G Kreal v lat av (fun w => toOrig o' w.1) else 0
  let KdummyE : ∀ v : V, (U → LabAll) → D.Dom v → ℝ :=
    fun v lat av => edgeKernel G Kdummy v lat av ()
  -- Exact additive split of `Nprov.pV v o' lat` when `v ∉ Up` and `IsActiveAt o' v`
  have hpV_split : ∀ (v : V) (hv : v ∉ Up) (o' : ObsAssign (augDom D Up)) (lat : U → LabAll),
      IsActiveAt o' v →
      Nprov.pV v o' lat = KrealE v lat (toOrig o' v) o' + KdummyE v lat (toOrig o' v) := by
    intro v hv o' lat hact
    dsimp only [Nprov, mkProvParalleledModel]
    rw [dite_eq_right hv, resEquiv_eq_some_toOrig hv hact]
    dsimp only [KrealE, KdummyE]
    unfold edgeKernel
    dsimp only [Kcomb]
    by_cases hu : (G.uPa v).Nonempty
    · rw [dite_eq_left hu, dite_eq_left hu, dite_eq_left hu]
      by_cases hm : AllIncidentMatch G v lat
      · rw [ite_eq_left hm, ite_eq_left hm, ite_eq_left hm, toOrigPa_of_assign]
        by_cases hpa : AllPaActive G v o'
        · rw [ite_eq_left ((allPaActiveSet_iff_allPaActive v o').mpr hpa), ite_eq_left hpa]
        · rw [ite_eq_right (fun h => hpa ((allPaActiveSet_iff_allPaActive v o').mp h)), ite_eq_right hpa]
      · rw [ite_eq_right hm, ite_eq_right hm, ite_eq_right hm]
        split_ifs <;> ring
    · rw [dite_eq_right hu, dite_eq_right hu, dite_eq_right hu, Finset.sum_add_distrib, mul_add]
      congr 1
      by_cases hpa : AllPaActive G v o'
      · simp_rw [ite_eq_left ((allPaActiveSet_iff_allPaActive v o').mpr hpa),
          ite_eq_left hpa, toOrigPa_of_assign]
      · simp_rw [ite_eq_right (fun h => hpa ((allPaActiveSet_iff_allPaActive v o').mp h)),
          ite_eq_right hpa, Finset.sum_const_zero, mul_zero]
  -- Support implications for `KrealE` and `KdummyE` on non-isolated vertices
  have hKrealE_imp : ∀ v lat av o', KrealE v lat av o' ≠ 0 →
      AllPaActive G v o' ∧ ∀ u ∈ G.uPa v, lat u ∈ Set.range embR := by
    intro v lat av o' hne
    dsimp only [KrealE] at hne
    by_cases hpa : AllPaActive G v o'
    · rw [ite_eq_left hpa] at hne
      refine ⟨hpa, ?_⟩
      intro u hu
      have huNe : (G.uPa v).Nonempty := ⟨u, hu⟩
      unfold edgeKernel at hne
      rw [dite_eq_left huNe] at hne
      by_cases hm : AllIncidentMatch G v lat
      · rw [ite_eq_left hm] at hne
        have heq : lat u = lat (Classical.choose huNe) := hm u hu _ (Classical.choose_spec huNe)
        rw [heq]
        exact hKR_supp v _ av _ hne
      · rw [ite_eq_right hm] at hne; exact absurd rfl hne
    · rw [ite_eq_right hpa] at hne; exact absurd rfl hne
  have hKdummyE_imp : ∀ v lat av, KdummyE v lat av ≠ 0 →
      ∀ u ∈ G.uPa v, lat u ∈ Set.range embD := by
    intro v lat av hne u hu
    have huNe : (G.uPa v).Nonempty := ⟨u, hu⟩
    dsimp only [KdummyE] at hne
    unfold edgeKernel at hne
    rw [dite_eq_left huNe] at hne
    by_cases hm : AllIncidentMatch G v lat
    · rw [ite_eq_left hm] at hne
      have heq : lat u = lat (Classical.choose huNe) := hm u hu _ (Classical.choose_spec huNe)
      rw [heq]
      exact hKD_supp v _ av () hne
    · rw [ite_eq_right hm] at hne; exact absurd rfl hne
  -- Step 1: Rewrite `Nprov.QXY X Y o` as sum over `B ∈ X_Res.powerset`
  have hPX_eq : Finset.univ \ (X ∪ Y) = P \ X := by
    ext v; simp only [P, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto
  rw [Nprov.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, hPX_eq]
  have hSplitP : P = P_Up ∪ (X_Res ∪ (P_Res \ X_Res)) := by
    ext v; simp only [P, P_Up, P_Res, X_Res, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hvUp : v ∈ Up
    · simp [hvUp]
    · by_cases hvX : v ∈ X
      · have hvNotY : v ∉ Y := (Finset.mem_sdiff.mp (hXP hvX)).2
        simp [hvUp, hvX, hvNotY]
      · simp [hvUp, hvX]
  have hDisj_Up_Res : Disjoint P_Up (X_Res ∪ (P_Res \ X_Res)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hvUp := (Finset.mem_inter.mp h1).2
    rcases Finset.mem_union.mp h2 with h | h
    · exact (Finset.mem_sdiff.mp h).2 hvUp
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hvUp
  have hDisj_XR : Disjoint X_Res (P_Res \ X_Res) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
  -- Expand `Nprov.Q P o'` over `B ∈ X_Res.powerset` for every `o'` agreeing with `o` outside `P \ X`
  let F_B (B : Finset V) (lat : U → LabAll) (o' : ObsAssign (augDom D Up)) : ℝ :=
    (∏ v ∈ P_Up, M.q {v} (toOrig o')) *
    ((∏ v ∈ B, KrealE v lat (toOrig o' v) o') *
     (∏ v ∈ X_Res \ B, KdummyE v lat (toOrig o' v))) *
    (∏ v ∈ P_Res \ X_Res, Nprov.pV v o' lat)
  have hQ_splitB : ∀ o' : ObsAssign (augDom D Up), AgreeOn (Finset.univ \ (P \ X)) o' o →
      Nprov.Q P o' = ∑ B ∈ X_Res.powerset,
        ∑ lat : U → LabAll, F_B B lat o' * (∏ _u : U, (k : ℝ)⁻¹) := by
    intro o' ho'
    unfold CausalModel.Q
    have hprod : ∀ lat : U → LabAll,
        ∏ v ∈ P, Nprov.pV v o' lat = ∑ B ∈ X_Res.powerset, F_B B lat o' := by
      intro lat
      conv_lhs => rw [hSplitP, Finset.prod_union hDisj_Up_Res, Finset.prod_union hDisj_XR]
      have hUpP : ∏ v ∈ P_Up, Nprov.pV v o' lat = ∏ v ∈ P_Up, M.q {v} (toOrig o') := by
        apply Finset.prod_congr rfl; intro v hv
        have hvUp := (Finset.mem_inter.mp hv).2
        change (if h : v ∈ Up then M.q {v} (toOrig o') else _) = _
        rw [dite_eq_left hvUp]
      have hXR : ∏ v ∈ X_Res, Nprov.pV v o' lat =
          ∑ B ∈ X_Res.powerset,
            (∏ v ∈ B, KrealE v lat (toOrig o' v) o') *
            (∏ v ∈ X_Res \ B, KdummyE v lat (toOrig o' v)) := by
        have hrew : ∏ v ∈ X_Res, Nprov.pV v o' lat =
            ∏ v ∈ X_Res, (KrealE v lat (toOrig o' v) o' + KdummyE v lat (toOrig o' v)) := by
          apply Finset.prod_congr rfl; intro v hv
          have hvX := (Finset.mem_sdiff.mp hv).1
          have hvRes := (Finset.mem_sdiff.mp hv).2
          have hvMem : v ∈ Finset.univ \ (P \ X) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h => (Finset.mem_sdiff.mp h).2 hvX⟩
          have hvAct : IsActiveAt o' v := fun hv' => by rw [ho' v hvMem]; exact hActX v hvX hv'
          exact hpV_split v hvRes o' lat hvAct
        rw [hrew, finset_prod_add_powerset]
      rw [hUpP, hXR, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro B _
      dsimp only [F_B]; ring
    change ∑ lat : U → LabAll, (∏ v ∈ P, Nprov.pV v o' lat) * (∏ _u : U, (k : ℝ)⁻¹) = _
    simp_rw [hprod, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [sumOverSet_congr hQ_splitB]
  unfold sumOverSet
  rw [Finset.sum_comm]
  -- Step 2: Evaluate each tag partition `B ∈ X_Res.powerset`
  apply Finset.sum_congr rfl; intro B hB
  have hBsub : B ⊆ X_Res := Finset.mem_powerset.mp hB
  let D_set := X_Res \ B
  let A_full := G.ancIn P (X_Up ∪ B)
  let A_Up := A_full ∩ Up
  let A_Res := A_full \ Up
  -- Key characterization: `A_Res = G.ancIn P_Res B` (since no arrow enters `Up` from `Res`)
  have hARes_anc : ∀ v ∈ A_Res, ∃ b ∈ B, Relation.ReflTransGen (G.dirIn P_Res) v b := by
    intro v hv
    have hvA := (Finset.mem_sdiff.mp hv).1
    have hvRes := (Finset.mem_sdiff.mp hv).2
    rcases G.mem_ancIn_iff.mp hvA with ⟨x, hx, _, hp⟩
    have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn P) a b → a ∉ Up →
        b ∉ Up ∧ Relation.ReflTransGen (G.dirIn P_Res) a b := by
      intro a b hpath
      induction hpath with
      | refl => intro ha; exact ⟨ha, Relation.ReflTransGen.refl⟩
      | @tail c d hac hcd ih =>
        intro ha
        obtain ⟨hcRes, hpath'⟩ := ih ha
        have hdRes : d ∉ Up := fun hdUp => hcRes (hg.1.2 c d hcd.2.2 hdUp)
        exact ⟨hdRes, Relation.ReflTransGen.tail hpath'
          ⟨Finset.mem_sdiff.mpr ⟨hcd.1, hcRes⟩, Finset.mem_sdiff.mpr ⟨hcd.2.1, hdRes⟩, hcd.2.2⟩⟩
    obtain ⟨hxRes, hp'⟩ := hlift v x hp hvRes
    have hxU : x ∈ X_Up ∪ B := (Finset.mem_inter.mp hx).1
    have hxB : x ∈ B := (Finset.mem_union.mp hxU).resolve_left
      (fun h => hxRes (Finset.mem_inter.mp h).2)
    exact ⟨x, hxB, hp'⟩
  -- Backward propagation lemma (`realActive_forces_realAncestors`) for fixed `lat, o'`
  have hBackProp : ∀ (lat : U → LabAll) (o' : ObsAssign (augDom D Up)),
      AgreeOn (Finset.univ \ (P \ X)) o' o →
      F_B B lat o' ≠ 0 →
      (∀ v ∈ A_Res, IsActiveAt o' v ∧ AllPaActive G v o' ∧
        (∀ u ∈ G.uPa v, lat u ∈ Set.range embR) ∧ v ∉ D_set ∧
        (v ∈ A_Res \ B → Nprov.pV v o' lat = KrealE v lat (toOrig o' v) o')) := by
    intro lat o' ho' hFne
    -- Extract non-vanishing of each factor in `F_B B lat o'`
    have hBne : ∀ b ∈ B, KrealE b lat (toOrig o' b) o' ≠ 0 := by
      intro b hb hz
      apply hFne; dsimp only [F_B]
      rw [Finset.prod_eq_zero hb hz, zero_mul, mul_zero, zero_mul]
    have hDne : ∀ d ∈ D_set, KdummyE d lat (toOrig o' d) ≠ 0 := by
      intro d hd hz
      apply hFne; dsimp only [F_B]
      rw [Finset.prod_eq_zero hd hz, mul_zero, mul_zero, zero_mul]
    have hRne : ∀ v ∈ P_Res \ X_Res, Nprov.pV v o' lat ≠ 0 := by
      intro v hv hz
      apply hFne; dsimp only [F_B]
      rw [Finset.prod_eq_zero hv hz, mul_zero]
    -- One backward step along `G.dirIn P_Res`
    have hStep : ∀ x y, G.dirIn P_Res x y →
        (IsActiveAt o' y ∧ AllPaActive G y o' ∧ ∀ u ∈ G.uPa y, lat u ∈ Set.range embR) →
        (IsActiveAt o' x ∧ AllPaActive G x o' ∧ (∀ u ∈ G.uPa x, lat u ∈ Set.range embR) ∧
          x ∉ D_set ∧ (x ∉ B → Nprov.pV x o' lat = KrealE x lat (toOrig o' x) o')) := by
      intro x y ⟨hxPR, hyPR, hxy⟩ ⟨_, hyPa, hyLab⟩
      have hxRes : x ∉ Up := (Finset.mem_sdiff.mp hxPR).2
      have hyRes : y ∉ Up := (Finset.mem_sdiff.mp hyPR).2
      have hxAct : IsActiveAt o' x := hyPa x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩)
      -- Parallel bidirected edge `u` between `x` and `y`!
      obtain ⟨u, hu⟩ := hg.2 x y hxRes hyRes hxy
      have hux : u ∈ G.uPa x := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        by rcases hu with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩
      have huy : u ∈ G.uPa y := Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        by rcases hu with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1⟩
      have huR : lat u ∈ Set.range embR := hyLab u huy
      have hxNotD : x ∉ D_set := by
        intro hxD
        have huD : lat u ∈ Set.range embD := hKdummyE_imp x lat (toOrig o' x) (hDne x hxD) u hux
        rcases huR with ⟨tR, htR⟩; rcases huD with ⟨tD, htD⟩
        exact hDisjEmb tR tD (htR.trans htD.symm)
      by_cases hxB : x ∈ B
      · obtain ⟨hxPa, hxLab⟩ := hKrealE_imp x lat (toOrig o' x) o' (hBne x hxB)
        exact ⟨hxAct, hxPa, hxLab, hxNotD, fun h => absurd hxB h⟩
      · have hxNotXR : x ∉ X_Res := fun h => hxNotD (Finset.mem_sdiff.mpr ⟨h, hxB⟩)
        have hxRem : x ∈ P_Res \ X_Res := Finset.mem_sdiff.mpr ⟨hxPR, hxNotXR⟩
        have hKD0 : KdummyE x lat (toOrig o' x) = 0 := by
          by_contra hne
          have huD := hKdummyE_imp x lat (toOrig o' x) hne u hux
          rcases huR with ⟨tR, htR⟩; rcases huD with ⟨tD, htD⟩
          exact hDisjEmb tR tD (htR.trans htD.symm)
        have hpV_eq : Nprov.pV x o' lat = KrealE x lat (toOrig o' x) o' := by
          rw [hpV_split x hxRes o' lat hxAct, hKD0, add_zero]
        have hKR_ne : KrealE x lat (toOrig o' x) o' ≠ 0 := by
          rw [← hpV_eq]; exact hRne x hxRem
        obtain ⟨hxPa, hxLab⟩ := hKrealE_imp x lat (toOrig o' x) o' hKR_ne
        exact ⟨hxAct, hxPa, hxLab, hxNotD, fun _ => hpV_eq⟩
    intro v hvAR
    obtain ⟨b, hbB, hpath⟩ := hARes_anc v hvAR
    have hbAct : IsActiveAt o' b := by
      have hbX : b ∈ X := (Finset.mem_sdiff.mp (hBsub hbB)).1
      have hbMem : b ∈ Finset.univ \ (P \ X) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h => (Finset.mem_sdiff.mp h).2 hbX⟩
      intro hbUp; rw [ho' b hbMem]; exact hActX b hbX hbUp
    obtain ⟨hbPa, hbLab⟩ := hKrealE_imp b lat (toOrig o' b) o' (hBne b hbB)
    have hWalk : ∀ a, Relation.ReflTransGen (G.dirIn P_Res) a b →
        IsActiveAt o' a ∧ AllPaActive G a o' ∧ (∀ u ∈ G.uPa a, lat u ∈ Set.range embR) ∧
        a ∉ D_set ∧ (a ∉ B → Nprov.pV a o' lat = KrealE a lat (toOrig o' a) o') := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · exact ⟨hbAct, hbPa, hbLab, fun h => (Finset.mem_sdiff.mp h).2 hbB, fun h => absurd hbB h⟩
      · intro x y hxy _ ih
        exact hStep x y hxy ⟨ih.1, ih.2.1, ih.2.2.1⟩
    have hw := hWalk v hpath
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, fun h => hw.2.2.2.2 (Finset.mem_sdiff.mp h).2⟩
  -- Case split on `GoodTag G Up X Y B o`
  by_cases hGood : GoodTag G Up X Y B o
  · rw [ite_eq_left hGood]
    obtain ⟨hDisjDA, hNCL_DA, hNoErA⟩ := hGood
    -- Define the cleaned product `F_clean` with `KrealE` on all of `A_Res` and `Nprov.pV` on `E := P \ (A_full ∪ D_set)`
    let E := P \ (A_full ∪ D_set)
    -- Pointwise replacement: for every `o'` agreeing with `o` outside `P \ X` and every `lat`,
    -- `F_B B lat o'` vanishes unless `o'` is active on `A_Res`, where it equals `F_clean`!
    let F_clean (lat : U → LabAll) (o' : ObsAssign (augDom D Up)) : ℝ :=
      (∏ v ∈ E, Nprov.pV v o' lat) *
      ((∏ v ∈ A_Up, M.q {v} (toOrig o')) *
       (∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o') *
       (∏ v ∈ D_set, KdummyE v lat (toOrig o' v)))
    have hFB_eq_clean : ∀ (lat : U → LabAll) (o' : ObsAssign (augDom D Up)),
        AgreeOn (Finset.univ \ (P \ X)) o' o →
        F_B B lat o' = if ∀ v ∈ A_Res, IsActiveAt o' v then F_clean lat o' else 0 := by
      intro lat o' ho'
      by_cases hactA : ∀ v ∈ A_Res, IsActiveAt o' v
      · rw [ite_eq_left hactA]
        -- Helper: every `v ∈ A_Res \ B` has a directed child in `A_Res` and hence a parallel bidirected edge
        have hARes_uPa : ∀ v ∈ A_Res \ B, (G.uPa v).Nonempty := by
          intro v hv
          have hvAR := (Finset.mem_sdiff.mp hv).1
          have hvNotB := (Finset.mem_sdiff.mp hv).2
          obtain ⟨b, hbB, hp⟩ := hARes_anc v hvAR
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hvw, _⟩
          · exact absurd hbB hvNotB
          · obtain ⟨u, hu⟩ := hg.2 v w (Finset.mem_sdiff.mp hvw.1).2 (Finset.mem_sdiff.mp hvw.2.1).2 hvw.2.2
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
              by rcases hu with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2⟩⟩
        -- Split `P_Up = A_Up ∪ (P_Up \ A_Up)` and `P_Res \ X_Res = (A_Res \ B) ∪ (P_Res \ (A_Res ∪ X_Res))`
        have hSubA : A_full ⊆ P := G.ancIn_subset P _
        have hAUp_sub : A_Up ⊆ P_Up := Finset.inter_subset_inter hSubA Finset.Subset.rfl
        have hARes_sub : A_Res ⊆ P_Res := Finset.sdiff_subset_sdiff hSubA Finset.Subset.rfl
        have hB_ARes : B ⊆ A_Res := fun b hb => Finset.mem_sdiff.mpr
          ⟨G.subset_ancIn (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
            Finset.disjoint_left.mp hDisj (by
              rcases Finset.mem_union.mp hw with h | h
              · exact (Finset.mem_inter.mp h).1
              · exact (Finset.mem_sdiff.mp (hBsub h)).1)⟩) (Finset.mem_union_right _ hb),
           (Finset.mem_sdiff.mp (hBsub hb)).2⟩
        have hE_split : E = (P_Up \ A_Up) ∪ (P_Res \ (A_Res ∪ X_Res)) := by
          ext v
          simp only [E, P_Up, P_Res, A_Up, A_Res, D_set, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
          by_cases hvUp : v ∈ Up
          · have hvNotD : ¬ (v ∈ X_Res ∧ v ∉ B) := fun h => (Finset.mem_sdiff.mp h.1).2 hvUp
            simp [hvUp, hvNotD]
          · constructor
            · rintro ⟨hvP, hvNot⟩
              right; refine ⟨⟨hvP, hvUp⟩, ?_⟩
              rintro (⟨hvA, _⟩ | hvXR)
              · exact hvNot (Or.inl hvA)
              · by_cases hvB : v ∈ B
                · exact hvNot (Or.inl (Finset.mem_sdiff.mp (hB_ARes hvB)).1)
                · exact hvNot (Or.inr ⟨hvXR, hvB⟩)
            · rintro (⟨⟨_, hvUp'⟩, _⟩ | ⟨⟨hvP, _⟩, hvNot⟩)
              · exact absurd hvUp' hvUp
              · refine ⟨hvP, ?_⟩
                rintro (hvA | ⟨hvXR, _⟩)
                · exact hvNot (Or.inl ⟨hvA, hvUp⟩)
                · exact hvNot (Or.inr hvXR)
        have hDisjE : Disjoint (P_Up \ A_Up) (P_Res \ (A_Res ∪ X_Res)) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2
        have hSplitPUp : P_Up = A_Up ∪ (P_Up \ A_Up) := (Finset.union_sdiff_of_subset hAUp_sub).symm
        have hDisjPUp : Disjoint A_Up (P_Up \ A_Up) := by
          rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
        have hSplitPR : P_Res \ X_Res = (A_Res \ B) ∪ (P_Res \ (A_Res ∪ X_Res)) := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hvPR, hvNotXR⟩
            by_cases hvA : v ∈ A_Res
            · exact Or.inl ⟨hvA, fun hvB => hvNotXR (hBsub hvB)⟩
            · exact Or.inr ⟨hvPR, fun h => h.elim hvA hvNotXR⟩
          · rintro (⟨hvA, hvNotB⟩ | ⟨hvPR, hvNot⟩)
            · refine ⟨hARes_sub hvA, fun hvXR => ?_⟩
              exact Finset.disjoint_left.mp hDisjDA (Finset.mem_sdiff.mpr ⟨hvXR, hvNotB⟩) hvA
            · exact ⟨hvPR, fun hvXR => hvNot (Or.inr hvXR)⟩
        have hDisjPR : Disjoint (A_Res \ B) (P_Res \ (A_Res ∪ X_Res)) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
        have hSplitAR : A_Res = B ∪ (A_Res \ B) := (Finset.union_sdiff_of_subset hB_ARes).symm
        have hDisjAR : Disjoint B (A_Res \ B) := by
          rw [Finset.disjoint_left]; intro v h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
        have hEUp : ∏ v ∈ P_Up \ A_Up, Nprov.pV v o' lat = ∏ v ∈ P_Up \ A_Up, M.q {v} (toOrig o') := by
          apply Finset.prod_congr rfl; intro v hv
          have hvUp := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).2
          change (if h : v ∈ Up then M.q {v} (toOrig o') else _) = _
          rw [dite_eq_left hvUp]
        have hAR_prod : ∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o' =
            (∏ v ∈ B, KrealE v lat (toOrig o' v) o') *
            ∏ v ∈ A_Res \ B, KrealE v lat (toOrig o' v) o' := by
          conv_lhs => rw [hSplitAR]
          exact Finset.prod_union hDisjAR
        -- Case split on whether `F_B = 0` and `F_clean = 0`
        by_cases hFne : F_B B lat o' ≠ 0
        · have hbp := hBackProp lat o' ho' hFne
          have hRepl : ∏ v ∈ A_Res \ B, Nprov.pV v o' lat =
              ∏ v ∈ A_Res \ B, KrealE v lat (toOrig o' v) o' :=
            Finset.prod_congr rfl (fun v hv => (hbp v (Finset.mem_sdiff.mp hv).1).2.2.2.2 hv)
          dsimp only [F_B, F_clean]
          conv_lhs => rw [hSplitPUp, Finset.prod_union hDisjPUp, hSplitPR, Finset.prod_union hDisjPR, hRepl]
          conv_rhs => rw [hE_split, Finset.prod_union hDisjE, hEUp, hAR_prod]; dsimp only [D_set]
          ring
        · by_cases hCne : F_clean lat o' ≠ 0
          · -- If `F_clean ≠ 0`, then every `v ∈ A_Res \ B` has `KrealE v ≠ 0` and `(G.uPa v).Nonempty`,
            -- so `KdummyE v = 0`, hence `Nprov.pV v = KrealE v`!
            have hRepl : ∏ v ∈ A_Res \ B, Nprov.pV v o' lat =
                ∏ v ∈ A_Res \ B, KrealE v lat (toOrig o' v) o' := by
              apply Finset.prod_congr rfl; intro v hv
              have hvAR := (Finset.mem_sdiff.mp hv).1
              have hvRes := (Finset.mem_sdiff.mp hvAR).2
              have hKR_ne : KrealE v lat (toOrig o' v) o' ≠ 0 := by
                intro hz; apply hCne; dsimp only [F_clean]
                rw [Finset.prod_eq_zero hvAR hz, mul_zero, zero_mul, mul_zero]
              obtain ⟨_, hvLab⟩ := hKrealE_imp v lat (toOrig o' v) o' hKR_ne
              obtain ⟨u, hu⟩ := hARes_uPa v hv
              have hKD0 : KdummyE v lat (toOrig o' v) = 0 := by
                by_contra hne
                rcases hvLab u hu with ⟨tR, htR⟩
                rcases hKdummyE_imp v lat (toOrig o' v) hne u hu with ⟨tD, htD⟩
                exact hDisjEmb tR tD (htR.trans htD.symm)
              rw [hpV_split v hvRes o' lat (hactA v hvAR), hKD0, add_zero]
            dsimp only [F_B, F_clean]
            conv_lhs => rw [hSplitPUp, Finset.prod_union hDisjPUp, hSplitPR, Finset.prod_union hDisjPR, hRepl]
            conv_rhs => rw [hE_split, Finset.prod_union hDisjE, hEUp, hAR_prod]; dsimp only [D_set]
            ring
          · push Not at hFne hCne
            rw [hFne, hCne]
      · rw [ite_eq_right hactA]
        by_contra hFne
        exact hactA (fun v hv => (hBackProp lat o' ho' hFne v hv).1)
    -- Swap `∑ o'` and `∑ lat`, then eliminate `E` by `sumOverSet_elim_set`!
    have hLHS_eq :
        (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (augDom D Up) => AgreeOn (Finset.univ \ (P \ X)) o' o),
          ∑ lat : U → LabAll, F_B B lat o' * (∏ _u : U, (k : ℝ)⁻¹)) =
        ∑ lat : U → LabAll, (∏ _u : U, (k : ℝ)⁻¹) *
          sumOverSet (P \ X) (fun o' => if ∀ v ∈ A_Res, IsActiveAt o' v then F_clean lat o' else 0) o := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro lat _
      unfold sumOverSet
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o' ho'
      rw [hFB_eq_clean lat o' (Finset.mem_filter.mp ho').2, mul_comm]
    rw [hLHS_eq]
    -- Split `P \ X = (A_full \ (X_Up ∪ B)) ∪ E` (disjoint!)
    have hPX_split : P \ X = (A_full \ (X_Up ∪ B)) ∪ E := by
      ext v
      simp only [E, X_Up, D_set, X_Res, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hvP, hvNotX⟩
        by_cases hvA : v ∈ A_full
        · exact Or.inl ⟨hvA, fun h => h.elim (fun h' => hvNotX h'.1) (fun h' => hvNotX (Finset.mem_sdiff.mp (hBsub h')).1)⟩
        · exact Or.inr ⟨hvP, fun h => h.elim hvA (fun h' => hvNotX h'.1.1)⟩
      · rintro (⟨hvA, hvNot⟩ | ⟨hvP, hvNot⟩)
        · refine ⟨G.ancIn_subset P _ hvA, fun hvX => ?_⟩
          by_cases hvUp : v ∈ Up
          · exact hvNot (Or.inl ⟨hvX, hvUp⟩)
          · by_cases hvB : v ∈ B
            · exact hvNot (Or.inr hvB)
            · exact Finset.disjoint_left.mp hDisjDA
                (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hvX, hvUp⟩, hvB⟩)
                (Finset.mem_sdiff.mpr ⟨hvA, hvUp⟩)
        · refine ⟨hvP, fun hvX => hvNot ?_⟩
          by_cases hvUp : v ∈ Up
          · exact Or.inl (G.subset_ancIn (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
              Finset.disjoint_left.mp hDisj (by
                rcases Finset.mem_union.mp hw with h | h
                · exact (Finset.mem_inter.mp h).1
                · exact (Finset.mem_sdiff.mp (hBsub h)).1)⟩)
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvX, hvUp⟩)))
          · by_cases hvB : v ∈ B
            · exact Or.inl (G.subset_ancIn (fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ w,
                Finset.disjoint_left.mp hDisj (by
                  rcases Finset.mem_union.mp hw with h | h
                  · exact (Finset.mem_inter.mp h).1
                  · exact (Finset.mem_sdiff.mp (hBsub h)).1)⟩)
                (Finset.mem_union_right _ hvB))
            · exact Or.inr ⟨⟨hvX, hvUp⟩, hvB⟩
    have hDisj_AE : Disjoint (A_full \ (X_Up ∪ B)) E := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp h1).1)
    -- Eliminate `E` from the inner sum for every `lat`
    have hElim : ∀ lat : U → LabAll,
        sumOverSet (P \ X) (fun o' => if ∀ v ∈ A_Res, IsActiveAt o' v then F_clean lat o' else 0) o =
        sumOverSet (A_full \ (X_Up ∪ B)) (fun o' =>
          if ∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o' v then
            (∏ v ∈ A_Up, M.q {v} (toOrig o')) *
            (∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o') *
            (∏ v ∈ D_set, KdummyE v lat (toOrig o' v))
          else 0) o := by
      intro lat
      rw [hPX_split, sumOverSet_union_disjoint hDisj_AE]
      apply sumOverSet_congr; intro o₁ ho₁
      -- Notice `A_Res` is disjoint from `E`, so `∀ v ∈ A_Res, IsActiveAt o' v` is invariant over `E`!
      have hact_E : ∀ o', AgreeOn (Finset.univ \ E) o' o₁ →
          ((∀ v ∈ A_Res, IsActiveAt o' v) ↔ (∀ v ∈ A_Res, IsActiveAt o₁ v)) := by
        intro o' h'
        constructor <;> intro h v hv hvUp
        · have hvNotE : v ∈ Finset.univ \ E :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hE =>
              (Finset.mem_sdiff.mp hE).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1)⟩
          rw [← h' v hvNotE]; exact h v hv hvUp
        · have hvNotE : v ∈ Finset.univ \ E :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hE =>
              (Finset.mem_sdiff.mp hE).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hv).1)⟩
          rw [h' v hvNotE]; exact h v hv hvUp
      -- Also `(∀ v ∈ A_Res, IsActiveAt o₁ v) ↔ (∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o₁ v)`
      have hact_eq : (∀ v ∈ A_Res, IsActiveAt o₁ v) ↔ (∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o₁ v) := by
        constructor
        · intro h v hv
          by_cases hvUp : v ∈ Up
          · exact isActiveAt_of_mem_up o₁ hvUp
          · exact h v (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hvUp⟩)
        · intro h v hvAR
          have hvA := (Finset.mem_sdiff.mp hvAR).1
          have hvRes := (Finset.mem_sdiff.mp hvAR).2
          by_cases hvB : v ∈ B
          · have hvX : v ∈ X := (Finset.mem_sdiff.mp (hBsub hvB)).1
            have hvNot : v ∈ Finset.univ \ (A_full \ (X_Up ∪ B)) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h' =>
                (Finset.mem_sdiff.mp h').2 (Finset.mem_union_right _ hvB)⟩
            intro hvUp; rw [ho₁ v hvNot]; exact hActX v hvX hvUp
          · exact h v (Finset.mem_sdiff.mpr ⟨hvA, fun hu =>
              (Finset.mem_union.mp hu).elim (fun h' => hvRes (Finset.mem_inter.mp h').2) hvB⟩)
      by_cases hact1 : ∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o₁ v
      · rw [ite_eq_left hact1]
        have hact1A := hact_eq.mpr hact1
        have hcongrE : ∀ o', AgreeOn (Finset.univ \ E) o' o₁ →
            (if ∀ v ∈ A_Res, IsActiveAt o' v then F_clean lat o' else 0) = F_clean lat o' :=
          fun o' h' => ite_eq_left ((hact_E o' h').mpr hact1A)
        rw [sumOverSet_congr hcongrE]
        -- The second factor of `F_clean` is constant over `E` (since `A_full` is ancestral in `P` and `D_set` ignores parents!)
        have hconst : ∀ o', AgreeOn (Finset.univ \ E) o' o₁ →
            (∏ v ∈ A_Up, M.q {v} (toOrig o')) *
            (∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o') *
            (∏ v ∈ D_set, KdummyE v lat (toOrig o' v)) =
            (∏ v ∈ A_Up, M.q {v} (toOrig o₁)) *
            (∏ v ∈ A_Res, KrealE v lat (toOrig o₁ v) o₁) *
            (∏ v ∈ D_set, KdummyE v lat (toOrig o₁ v)) := by
          intro o' h'
          have hPaNotE : ∀ v ∈ A_full, ∀ w, G.dir w v → w ∈ Finset.univ \ E := by
            intro v hvA w hdw
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwE => ?_⟩
            have hwP := (Finset.mem_sdiff.mp hwE).1
            exact (Finset.mem_sdiff.mp hwE).2 (Finset.mem_union_left _ (G.ancIn_closed hwP hvA hdw))
          have hEq1 : ∏ v ∈ A_Up, M.q {v} (toOrig o') = ∏ v ∈ A_Up, M.q {v} (toOrig o₁) := by
            apply Finset.prod_congr rfl; intro v hv
            have hvA := (Finset.mem_inter.mp hv).1
            apply hLoc {v}
            intro w hw
            rcases Finset.mem_union.mp hw with hws | hwpa
            · have hwv : w = v := Finset.mem_singleton.mp hws
              rw [hwv]
              exact toOrig_congr_at (h' v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
                fun hE => (Finset.mem_sdiff.mp hE).2 (Finset.mem_union_left _ hvA)⟩))
            · rcases mem_paSet_iff.mp hwpa with ⟨v', hv', hdw⟩
              have hv'v : v' = v := Finset.mem_singleton.mp hv'
              rw [hv'v] at hdw
              exact toOrig_congr_at (h' w (hPaNotE v hvA w hdw))
          have hEq2 : ∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o' =
              ∏ v ∈ A_Res, KrealE v lat (toOrig o₁ v) o₁ := by
            apply Finset.prod_congr rfl; intro v hv
            have hvA := (Finset.mem_sdiff.mp hv).1
            have hvEq : o' v = o₁ v := h' v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
              fun hE => (Finset.mem_sdiff.mp hE).2 (Finset.mem_union_left _ hvA)⟩)
            have hpaEq : ∀ w ∈ G.pa v, o' w = o₁ w := fun w hw =>
              h' w (hPaNotE v hvA w (Finset.mem_filter.mp hw).2)
            dsimp only [KrealE]
            have hpa_iff : AllPaActive G v o' ↔ AllPaActive G v o₁ := by
              unfold AllPaActive IsActiveAt
              constructor <;> intro h w hw hwUp
              · rw [← hpaEq w hw]; exact h w hw hwUp
              · rw [hpaEq w hw]; exact h w hw hwUp
            have hsv : (fun w : G.pa v => toOrig o' w.1) = (fun w : G.pa v => toOrig o₁ w.1) := by
              funext w; exact toOrig_congr_at (hpaEq w.1 w.2)
            rw [toOrig_congr_at hvEq, hsv]
            by_cases hpa : AllPaActive G v o'
            · rw [ite_eq_left hpa, ite_eq_left (hpa_iff.mp hpa)]
            · rw [ite_eq_right hpa, ite_eq_right (fun h => hpa (hpa_iff.mpr h))]
          have hEq3 : ∏ v ∈ D_set, KdummyE v lat (toOrig o' v) =
              ∏ v ∈ D_set, KdummyE v lat (toOrig o₁ v) := by
            apply Finset.prod_congr rfl; intro v hv
            have hvEq : o' v = o₁ v := h' v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
              fun hE => (Finset.mem_sdiff.mp hE).2 (Finset.mem_union_right _ hv)⟩)
            rw [toOrig_congr_at hvEq]
          rw [hEq1, hEq2, hEq3]
        rw [sumOverSet_mul_const_right hconst, sumOverSet_elim_set Nprov lat E o₁, one_mul]
      · rw [ite_eq_right hact1]
        have hnotA : ¬ ∀ v ∈ A_Res, IsActiveAt o₁ v := fun h => hact1 (hact_eq.mp h)
        have hzero : ∀ o', AgreeOn (Finset.univ \ E) o' o₁ →
            (if ∀ v ∈ A_Res, IsActiveAt o' v then F_clean lat o' else 0) = 0 :=
          fun o' h' => ite_eq_right (fun h => hnotA ((hact_E o' h').mp h))
        rw [sumOverSet_congr hzero]
        unfold sumOverSet; simp
    simp_rw [hElim]
    -- Swap `∑ lat` back inside `sumOverSet (A_full \ (X_Up ∪ B))` and factor across `A_Res` and `D_set`!
    unfold sumOverSet
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hInnerLat : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign (augDom D Up) =>
        AgreeOn (Finset.univ \ (A_full \ (X_Up ∪ B))) o' o),
        (∑ lat : U → LabAll, (∏ _u : U, (k : ℝ)⁻¹) *
          (if ∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o' v then
            (∏ v ∈ A_Up, M.q {v} (toOrig o')) *
            (∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o') *
            (∏ v ∈ D_set, KdummyE v lat (toOrig o' v))
          else 0)) =
        if ∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o' v then
          ((∏ C ∈ G.ccomps A_Res, rC C) * (∏ C ∈ G.ccomps D_set, rC C) * unifWeight D D_set) *
            M.q A_full (toOrig o')
        else 0 := by
      intro o' ho'
      have hAgr := (Finset.mem_filter.mp ho').2
      by_cases hact : ∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o' v
      · simp_rw [ite_eq_left hact]
        -- All parents of `A_Res` are active in `o'` (since `¬ HasErasedPa G A_Res o`)
        have hallPa : ∀ v ∈ A_Res, AllPaActive G v o' := by
          intro v hvAR w hwPa
          by_cases hwAR : w ∈ A_Res
          · by_cases hwB : w ∈ B
            · have hwX : w ∈ X := (Finset.mem_sdiff.mp (hBsub hwB)).1
              have hwNot : w ∈ Finset.univ \ (A_full \ (X_Up ∪ B)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h =>
                  (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hwB)⟩
              intro hwUp; rw [hAgr w hwNot]; exact hActX w hwX hwUp
            · exact hact w (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hwAR).1,
                fun hu => (Finset.mem_union.mp hu).elim
                  (fun h' => (Finset.mem_sdiff.mp hwAR).2 (Finset.mem_inter.mp h').2) hwB⟩)
          · by_cases hwUp : w ∈ Up
            · exact isActiveAt_of_mem_up o' hwUp
            · have hwNotA : w ∉ A_full := fun hwA => hwAR (Finset.mem_sdiff.mpr ⟨hwA, hwUp⟩)
              have hwNot : w ∈ Finset.univ \ (A_full \ (X_Up ∪ B)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hwNotA (Finset.mem_sdiff.mp h).1⟩
              have hwActO : IsActiveAt o w := by
                by_contra hnot; exact hNoErA ⟨v, hvAR, w, hwPa, hwAR, hnot⟩
              intro hwUp'; rw [hAgr w hwNot]; exact hwActO hwUp'
        have hrew : ∀ lat : U → LabAll,
            (∏ _u : U, (k : ℝ)⁻¹) *
              ((∏ v ∈ A_Up, M.q {v} (toOrig o')) *
               (∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o') *
               (∏ v ∈ D_set, KdummyE v lat (toOrig o' v))) =
            (∏ v ∈ A_Up, M.q {v} (toOrig o')) *
              (((∏ v ∈ A_Res, edgeKernel G Kreal v lat (toOrig o' v) (fun w => toOrig o' w.1)) *
                (∏ v ∈ D_set, edgeKernel G Kdummy v lat (toOrig o' v) ())) *
               (∏ _u : U, (k : ℝ)⁻¹)) := by
          intro lat
          have hKR_eq : ∏ v ∈ A_Res, KrealE v lat (toOrig o' v) o' =
              ∏ v ∈ A_Res, edgeKernel G Kreal v lat (toOrig o' v) (fun w => toOrig o' w.1) :=
            Finset.prod_congr rfl (fun v hv => by dsimp only [KrealE]; rw [ite_eq_left (hallPa v hv)])
          rw [hKR_eq]; dsimp only [KdummyE]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        -- Apply `expect_mul_disjoint_support` separating `uTouch G A_Res` and `uTouch G D_set`!
        rw [expect_mul_disjoint_support (fun _ _ => (k : ℝ)⁻¹) hpU_sum (uTouch G A_Res)
            (fun lat => ∏ v ∈ A_Res, edgeKernel G Kreal v lat (toOrig o' v) (fun w => toOrig o' w.1))
            (fun lat => ∏ v ∈ D_set, edgeKernel G Kdummy v lat (toOrig o' v) ())
            (fun l₁ l₂ heq => Finset.prod_congr rfl (fun v hv =>
              edgeKernel_local G Kreal v (fun u hu => heq u (Finset.mem_biUnion.mpr
                ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩)) _ _))
            (fun l₁ l₂ heq => Finset.prod_congr rfl (fun v hv =>
              edgeKernel_local G Kdummy v (fun u hu => heq u (by
                intro huA
                rcases Finset.mem_biUnion.mp huA with ⟨a, ha, hua⟩
                exact hNCL_DA u ⟨⟨v, hv, hu⟩, ⟨a, ha, (Finset.mem_filter.mp hua).2⟩⟩)) _ _))]
        rw [edgeLabel_connectedMoments G Kreal A_Res (toOrig o') (fun _ w => toOrig o' w.1),
            edgeLabel_connectedMoments G Kdummy D_set (toOrig o') (fun _ => ())]
        have hARes_sub : A_Res ⊆ Finset.univ \ Up := fun v hv =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
        have hD_sub : D_set ⊆ Finset.univ \ Up := fun v hv =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2⟩
        have hA_eval :
            (∏ C ∈ G.ccomps A_Res, edgeMult G k C * ((k : ℝ)⁻¹ *
              ∑ t : LabAll, ∏ v ∈ C, Kreal v t (toOrig o' v) (fun w => toOrig o' w.1))) =
            (∏ C ∈ G.ccomps A_Res, rC C) * (∏ C ∈ G.ccomps A_Res, M.q C (toOrig o')) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro C hC
          have hCRes : C ⊆ Finset.univ \ Up := Finset.Subset.trans (G.ccomps_subset hC) hARes_sub
          have hCConn : G.IsSingleCComp C := G.ccomps_isSingleCComp hC
          rw [hKR_mom C hCRes hCConn (toOrig o') (fun _ w => toOrig o' w.1),
              extQ_consistent_eq hLoc C (toOrig o')]
          dsimp only [rC]; field_simp [ne_of_gt hk_pos]
        have hD_eval :
            (∏ C ∈ G.ccomps D_set, edgeMult G k C * ((k : ℝ)⁻¹ *
              ∑ t : LabAll, ∏ v ∈ C, Kdummy v t (toOrig o' v) ())) =
            (∏ C ∈ G.ccomps D_set, rC C) * unifWeight D D_set := by
          have huSplit : unifWeight D D_set = ∏ C ∈ G.ccomps D_set, unifWeight D C := by
            unfold unifWeight
            conv_lhs => rw [← G.ccomps_biUnion D_set]
            rw [Finset.prod_biUnion (G.ccomps_pairwiseDisjoint D_set)]
            rfl
          rw [huSplit, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro C hC
          have hCRes : C ⊆ Finset.univ \ Up := Finset.Subset.trans (G.ccomps_subset hC) hD_sub
          have hCConn : G.IsSingleCComp C := G.ccomps_isSingleCComp hC
          rw [hKD_mom C hCRes hCConn (toOrig o') (fun _ => ())]
          dsimp only [rC]; field_simp [ne_of_gt hk_pos]
        rw [hA_eval, hD_eval, crossScope_q_split_up_res hg.1 M A_full (toOrig o')]
        ring
      · simp_rw [ite_eq_right hact, mul_zero, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl hInnerLat]
    have hDisjXB : Disjoint (X_Up ∪ B) Y := by
      refine Disjoint.mono_left ?_ hDisj
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_sdiff.mp (hBsub h)).1
    change sumOverSet (A_full \ (X_Up ∪ B))
      (fun o' => if ∀ v ∈ A_full \ (X_Up ∪ B), IsActiveAt o' v then
        ((∏ C ∈ G.ccomps A_Res, rC C) * (∏ C ∈ G.ccomps D_set, rC C) * unifWeight D D_set) *
          M.q A_full (toOrig o')
        else 0) o = _
    rw [sumOverSet_active_eq_orig (A_full \ (X_Up ∪ B))
          (fun o'' => ((∏ C ∈ G.ccomps A_Res, rC C) * (∏ C ∈ G.ccomps D_set, rC C) * unifWeight D D_set) *
            M.q A_full o'') o,
        sumOverSet_mul_const_left (fun _ _ => rfl),
        ← csQuery_eq_anc M hDisjXB (toOrig o)]
  · -- `¬ GoodTag G Up X Y B o`: every `(o', lat)` term vanishes!
    rw [ite_eq_right hGood]
    apply Finset.sum_eq_zero; intro o' ho'
    apply Finset.sum_eq_zero; intro lat _
    suffices hF0 : F_B B lat o' = 0 by rw [hF0, zero_mul]
    by_contra hFne
    have hbp := hBackProp lat o' (Finset.mem_filter.mp ho').2 hFne
    apply hGood
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro v hvD hvAR
      exact (hbp v hvAR).2.2.2.1 hvD
    · intro u ⟨⟨d, hdD, hud⟩, ⟨a, haAR, hua⟩⟩
      have hd_ne : KdummyE d lat (toOrig o' d) ≠ 0 := by
        intro hz; apply hFne; dsimp only [F_B]
        rw [Finset.prod_eq_zero hdD hz, mul_zero, mul_zero, zero_mul]
      have huD := hKdummyE_imp d lat (toOrig o' d) hd_ne u
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hud⟩)
      have huR := (hbp a haAR).2.2.1 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hua⟩)
      rcases huR with ⟨tR, htR⟩; rcases huD with ⟨tD, htD⟩
      exact hDisjEmb tR tD (htR.trans htD.symm)
    · rintro ⟨v, hvAR, w, hwPa, hwNotAR, hwNotAct⟩
      have hwAct' : IsActiveAt o' w := (hbp v hvAR).2.1 w hwPa
      have hwRes : w ∉ Up := fun hwUp => hwNotAct (isActiveAt_of_mem_up o hwUp)
      have hwNotA : w ∉ A_full := fun hwA => hwNotAR (Finset.mem_sdiff.mpr ⟨hwA, hwRes⟩)
      have hwNotP : w ∉ P := fun hwP =>
        hwNotA (G.ancIn_closed hwP (Finset.mem_sdiff.mp hvAR).1 (Finset.mem_filter.mp hwPa).2)
      have hwMem : w ∈ Finset.univ \ (P \ X) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun h => hwNotP (Finset.mem_sdiff.mp h).1⟩
      apply hwNotAct
      intro hwUp'
      rw [← (Finset.mem_filter.mp ho').2 w hwMem]
      exact hwAct' hwUp'

/-- **Explicit Witness Transport for `ResidualArrowsParalleled` (`residualArrowsParalleled_crossScope_twin_to_SEM`):**
Any positive parent-local `CrossScopeDistrictModel` twin `(M₁, M₂)` agreeing on a disjoint premise
family `𝒟` and separating a disjoint target `(X_T, Y_T)` on `D` transports to a strictly positive
SEM twin `(N₁, N₂)` on `augDom D Up` agreeing on ALL premises in `𝒟` and separating `(X_T, Y_T)`. -/
theorem residualArrowsParalleled_crossScope_twin_to_SEM {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {Up X_T Y_T : Finset V} {𝒟 : Finset (Finset V × Finset V)}
    (hg : ResidualArrowsParalleled G Up)
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T)
    (M₁ M₂ : CrossScopeDistrictModel G D) (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hPrem : ∀ p ∈ 𝒟, ∀ o, csQuery M₁ p.1 p.2 o = csQuery M₂ p.1 p.2 o)
    (o₀ : ObsAssign D) (hSep : csQuery M₁ X_T Y_T o₀ ≠ csQuery M₂ X_T Y_T o₀) :
    ∃ N₁ N₂ : CausalModel G (augDom D Up),
      N₁.IsPositive ∧ N₂.IsPositive ∧
      (∀ p ∈ 𝒟, ∀ o, N₁.QXY p.1 p.2 o = N₂.QXY p.1 p.2 o) ∧
      ∃ o : ObsAssign (augDom D Up), N₁.QXY X_T Y_T o ≠ N₂.QXY X_T Y_T o := by
  let Res := Finset.univ \ Up
  let LabReal := LabType V D.Dom (OrigPaDom G D)
  let LabDummy := LabType V D.Dom (fun _ => Unit)
  let LabAug := LabType V D.Dom (AugPaDom G D Up)
  let LabAll := LabReal ⊕ (LabDummy ⊕ LabAug)
  let embR : LabReal ↪ LabAll := ⟨Sum.inl, Sum.inl_injective⟩
  let embD : LabDummy ↪ LabAll :=
    ⟨fun t => Sum.inr (Sum.inl t), fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩
  let embA : LabAug ↪ LabAll :=
    ⟨fun t => Sum.inr (Sum.inr t), fun _ _ h => Sum.inr_injective (Sum.inr_injective h)⟩
  have hDisjRD : ∀ tR tD, embR tR ≠ embD tD := fun tR tD h => by
    change Sum.inl tR = Sum.inr (Sum.inl tD) at h
    cases h
  let k := Fintype.card LabAll
  have hk_ge2 : 2 ≤ k :=
    le_trans (card_labType_ge_two (V := V) (Act := D.Dom) (SetDom := AugPaDom G D Up))
      (Fintype.card_le_of_injective embA embA.injective)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Common strict lower bound `qmin > 0` for `extQ M₁`, `extQ M₂`, and `unifWeight D`
  let Sinv : ℝ := 2 + ∑ C ∈ (Finset.univ : Finset V).powerset,
    ((unifWeight D C)⁻¹ + ∑ a : ObsAssign D, ∑ s : (∀ v : V, OrigPaDom G D v),
      ((extQ M₁ C a s)⁻¹ + (extQ M₂ C a s)⁻¹))
  have hSinv_pos : 0 < Sinv := by
    dsimp only [Sinv]
    have hnn : 0 ≤ ∑ C ∈ (Finset.univ : Finset V).powerset,
        ((unifWeight D C)⁻¹ + ∑ a : ObsAssign D, ∑ s : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C a s)⁻¹ + (extQ M₂ C a s)⁻¹)) :=
      Finset.sum_nonneg (fun C _ => add_nonneg (le_of_lt (inv_pos.mpr (unifWeight_pos D C)))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          add_nonneg (le_of_lt (inv_pos.mpr (extQ_pos M₁ _ _ _)))
            (le_of_lt (inv_pos.mpr (extQ_pos M₂ _ _ _)))))))
    linarith
  let qmin : ℝ := 1 / Sinv
  have hqmin_pos : 0 < qmin := one_div_pos.mpr hSinv_pos
  have hqmin_unif : ∀ C : Finset V, qmin ≤ unifWeight D C := by
    intro C
    have hnn_inner : ∀ C' : Finset V, 0 ≤ (unifWeight D C')⁻¹ +
        ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹) := fun C' =>
      add_nonneg (le_of_lt (inv_pos.mpr (unifWeight_pos D C')))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          add_nonneg (le_of_lt (inv_pos.mpr (extQ_pos M₁ _ _ _)))
            (le_of_lt (inv_pos.mpr (extQ_pos M₂ _ _ _))))))
    have hsum_nn : 0 ≤ ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
        ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        add_nonneg (le_of_lt (inv_pos.mpr (extQ_pos M₁ _ _ _)))
          (le_of_lt (inv_pos.mpr (extQ_pos M₂ _ _ _)))))
    have hle := Finset.single_le_sum
      (f := fun C' => (unifWeight D C')⁻¹ + ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
        ((extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹))
      (fun C' _ => hnn_inner C') (Finset.mem_powerset.mpr (Finset.subset_univ C))
    have hinv : (unifWeight D C)⁻¹ < Sinv := by dsimp only [Sinv]; linarith
    dsimp only [qmin]
    rw [div_le_iff₀ hSinv_pos]
    have hm := mul_lt_mul_of_pos_left hinv (unifWeight_pos D C)
    rw [mul_inv_cancel₀ (ne_of_gt (unifWeight_pos D C))] at hm
    linarith
  have hqmin_ext : ∀ C a s, qmin ≤ extQ M₁ C a s ∧ qmin ≤ extQ M₂ C a s := by
    intro C a s
    have hnn : ∀ C' a' s', 0 ≤ (extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹ := fun C' a' s' =>
      add_nonneg (le_of_lt (inv_pos.mpr (extQ_pos M₁ C' a' s')))
        (le_of_lt (inv_pos.mpr (extQ_pos M₂ C' a' s')))
    have h1 : (extQ M₁ C a s)⁻¹ + (extQ M₂ C a s)⁻¹ ≤
        ∑ s' : (∀ v : V, OrigPaDom G D v), ((extQ M₁ C a s')⁻¹ + (extQ M₂ C a s')⁻¹) :=
      Finset.single_le_sum (f := fun s' => (extQ M₁ C a s')⁻¹ + (extQ M₂ C a s')⁻¹)
        (fun s' _ => hnn C a s') (Finset.mem_univ s)
    have h2 : (∑ s' : (∀ v : V, OrigPaDom G D v), ((extQ M₁ C a s')⁻¹ + (extQ M₂ C a s')⁻¹)) ≤
        ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹) :=
      Finset.single_le_sum
        (f := fun a' => ∑ s' : (∀ v : V, OrigPaDom G D v), ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹))
        (fun a' _ => Finset.sum_nonneg (fun s' _ => hnn C a' s')) (Finset.mem_univ a)
    have h3 : (unifWeight D C)⁻¹ + (∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C a' s')⁻¹ + (extQ M₂ C a' s')⁻¹)) ≤
        ∑ C' ∈ (Finset.univ : Finset V).powerset,
          ((unifWeight D C')⁻¹ + ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
            ((extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹)) :=
      Finset.single_le_sum
        (f := fun C' => (unifWeight D C')⁻¹ + ∑ a' : ObsAssign D, ∑ s' : (∀ v : V, OrigPaDom G D v),
          ((extQ M₁ C' a' s')⁻¹ + (extQ M₂ C' a' s')⁻¹))
        (fun C' _ => add_nonneg (le_of_lt (inv_pos.mpr (unifWeight_pos D C')))
          (Finset.sum_nonneg (fun a' _ => Finset.sum_nonneg (fun s' _ => hnn C' a' s'))))
        (Finset.mem_powerset.mpr (Finset.subset_univ C))
    have hu_pos : 0 < (unifWeight D C)⁻¹ := inv_pos.mpr (unifWeight_pos D C)
    have hinv1 : (extQ M₁ C a s)⁻¹ < Sinv := by
      have hpos2 := inv_pos.mpr (extQ_pos M₂ C a s)
      dsimp only [Sinv]; linarith
    have hinv2 : (extQ M₂ C a s)⁻¹ < Sinv := by
      have hpos1 := inv_pos.mpr (extQ_pos M₁ C a s)
      dsimp only [Sinv]; linarith
    constructor
    · dsimp only [qmin]
      rw [div_le_iff₀ hSinv_pos]
      have hm := mul_lt_mul_of_pos_left hinv1 (extQ_pos M₁ C a s)
      rw [mul_inv_cancel₀ (ne_of_gt (extQ_pos M₁ C a s))] at hm
      linarith
    · dsimp only [qmin]
      rw [div_le_iff₀ hSinv_pos]
      have hm := mul_lt_mul_of_pos_left hinv2 (extQ_pos M₂ C a s)
      rw [mul_inv_cancel₀ (ne_of_gt (extQ_pos M₂ C a s))] at hm
      linarith
  have hunif_le1 : ∀ C : Finset V, unifWeight D C ≤ 1 := fun C =>
    finset_prod_le_one C (fun v => (Fintype.card (D.Dom v) : ℝ)⁻¹)
      (fun v _ => inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun v _ => by
        have hc : (1 : ℝ) ≤ (Fintype.card (D.Dom v) : ℝ) := by
          exact_mod_cast (Fintype.card_pos (α := D.Dom v))
        rw [inv_eq_one_div, div_le_one (by linarith)]
        exact hc)
  -- Common `lam` small enough for BOTH the provisional real/dummy tables (`qmin`) AND `qTilde` (`qmin / 2`)
  let lam : ℝ := min ((1 : ℝ) / 4) (qmin / (32 * (k : ℝ)))
  have hlam_pos : 0 < lam := lt_min (by norm_num) (div_pos hqmin_pos (by positivity))
  have hlam_half : lam < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_le1 : lam ≤ 1 := by linarith
  have hlam_small_half : lam < (qmin / 2) / (8 * (k : ℝ)) := by
    have hle := min_le_right ((1 : ℝ) / 4) (qmin / (32 * (k : ℝ)))
    have hlt : qmin / (32 * (k : ℝ)) < (qmin / 2) / (8 * (k : ℝ)) := by
      rw [show (qmin / 2) / (8 * (k : ℝ)) = qmin / (16 * (k : ℝ)) by ring,
          div_lt_div_iff₀ (by positivity) (by positivity)]
      have hprod : 0 < qmin * (k : ℝ) := mul_pos hqmin_pos hk_pos
      linarith
    exact lt_of_le_of_lt hle hlt
  have hlam_lo_8 : ∀ (C : Finset V) (val : ℝ), 1 ≤ C.card → qmin ≤ val →
      (k : ℝ) * lam ^ (C.card * (C.card + 1)) < lam ^ (C.card * C.card) * val / 8 := by
    intro C val hC1 hval
    have hexp : C.card * (C.card + 1) = C.card * C.card + C.card := by ring
    rw [hexp, pow_add]
    have hlp : lam ^ C.card ≤ lam := by
      calc lam ^ C.card ≤ lam ^ 1 := pow_le_pow_of_le_one_real (le_of_lt hlam_pos) hlam_le1 hC1
        _ = lam := pow_one lam
    have hkl : (k : ℝ) * lam < qmin / 8 := by
      have hle := min_le_right ((1 : ℝ) / 4) (qmin / (32 * (k : ℝ)))
      have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
      calc (k : ℝ) * lam ≤ (k : ℝ) * (qmin / (32 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hle (le_of_lt hk_pos)
        _ = qmin / 32 := by field_simp [hk_ne]
        _ < qmin / 8 := by linarith
    have h1 : (k : ℝ) * (lam ^ (C.card * C.card) * lam ^ C.card) ≤
        lam ^ (C.card * C.card) * ((k : ℝ) * lam) := by
      have hm := mul_le_mul_of_nonneg_left hlp
        (mul_nonneg (le_of_lt hk_pos) (pow_nonneg (le_of_lt hlam_pos) (C.card * C.card)))
      linarith
    have h2 : lam ^ (C.card * C.card) * ((k : ℝ) * lam) < lam ^ (C.card * C.card) * (qmin / 8) :=
      mul_lt_mul_of_pos_left hkl (pow_pos hlam_pos _)
    have h3 : lam ^ (C.card * C.card) * (qmin / 8) ≤ lam ^ (C.card * C.card) * (val / 8) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (le_of_lt hlam_pos) _)
    linarith
  -- Construct provisional real kernels `Kreal₁, Kreal₂` and shared dummy kernel `Kdummy`
  obtain ⟨Kreal₁, hKR₁_nn, hKR₁_supp, hKR₁_sum, hKR₁_mom⟩ :=
    singleLabel_connectedMoments G Res D.Dom (OrigPaDom G D) LabAll embR lam hlam_pos (le_of_lt hlam_half)
      (fun C a s => lam ^ (C.card * C.card) * extQ M₁ C a s / 8)
      (fun C a s => by rw [extQ_local hLoc₁ C (fun v hv => canonA_eq_on C a hv) (fun v hv => canonS_eq_on C s hv)])
      (fun C _ hConn a s => hlam_lo_8 C _ (Finset.card_pos.mpr hConn.1) (hqmin_ext C a s).1)
      (fun C _ _ a s => by
        have hle := extQ_le_one M₁ C a s
        have hnn : 0 ≤ lam ^ (C.card * C.card) := pow_nonneg (le_of_lt hlam_pos) _
        have hm := mul_le_mul_of_nonneg_left hle hnn
        linarith)
  obtain ⟨Kreal₂, hKR₂_nn, hKR₂_supp, hKR₂_sum, hKR₂_mom⟩ :=
    singleLabel_connectedMoments G Res D.Dom (OrigPaDom G D) LabAll embR lam hlam_pos (le_of_lt hlam_half)
      (fun C a s => lam ^ (C.card * C.card) * extQ M₂ C a s / 8)
      (fun C a s => by rw [extQ_local hLoc₂ C (fun v hv => canonA_eq_on C a hv) (fun v hv => canonS_eq_on C s hv)])
      (fun C _ hConn a s => hlam_lo_8 C _ (Finset.card_pos.mpr hConn.1) (hqmin_ext C a s).2)
      (fun C _ _ a s => by
        have hle := extQ_le_one M₂ C a s
        have hnn : 0 ≤ lam ^ (C.card * C.card) := pow_nonneg (le_of_lt hlam_pos) _
        have hm := mul_le_mul_of_nonneg_left hle hnn
        linarith)
  obtain ⟨Kdummy, hKD_nn, hKD_supp, hKD_sum, hKD_mom⟩ :=
    singleLabel_connectedMoments G Res D.Dom (fun _ => Unit) LabAll embD lam hlam_pos (le_of_lt hlam_half)
      (fun C _ _ => lam ^ (C.card * C.card) * unifWeight D C / 8)
      (fun _ _ _ => rfl)
      (fun C _ hConn _ _ => hlam_lo_8 C _ (Finset.card_pos.mpr hConn.1) (hqmin_unif C))
      (fun C _ _ _ _ => by
        have hle := hunif_le1 C
        have hnn : 0 ≤ lam ^ (C.card * C.card) := pow_nonneg (le_of_lt hlam_pos) _
        have hm := mul_le_mul_of_nonneg_left hle hnn
        linarith)
  -- Helper constructing the combined provisional model AND matching strictly positive model `Npos` for either `M`!
  have hBuildPair : ∀ (M : CrossScopeDistrictModel G D) (hLoc : IsParentLocal M)
      (Kreal : ∀ v : V, LabAll → D.Dom v → OrigPaDom G D v → ℝ)
      (hKR_nn : ∀ v t av sv, 0 ≤ Kreal v t av sv)
      (hKR_supp : ∀ v t av sv, Kreal v t av sv ≠ 0 → t ∈ Set.range embR)
      (hKR_sum : ∀ v t sv, ∑ av : D.Dom v, Kreal v t av sv ≤ lam)
      (hKR_mom : ∀ C, C ⊆ Res → G.IsSingleCComp C → ∀ a s,
        ∑ t : LabAll, ∏ v ∈ C, Kreal v t (a v) (s v) = lam ^ (C.card * C.card) * extQ M C a s / 8),
      let Kcomb : ∀ v : V, LabAll → D.Dom v → AugPaDom G D Up v → ℝ :=
        fun v t av sv => (if AllPaActiveSet v sv then Kreal v t av (toOrigPa sv) else 0) + Kdummy v t av ()
      have hKc_nn : ∀ v t av sv, 0 ≤ Kcomb v t av sv := fun v t av sv =>
        add_nonneg (by split_ifs; exact hKR_nn v t av _; exact le_rfl) (hKD_nn v t av ())
      have hKc_sum : ∀ v t sv, ∑ av : D.Dom v, Kcomb v t av sv ≤ lam := fun v t sv => by
        dsimp only [Kcomb]
        by_cases htR : t ∈ Set.range embR
        · have hD0 : ∀ av : D.Dom v, Kdummy v t av () = 0 := fun av => by
            by_contra hne
            rcases htR with ⟨tR, rfl⟩
            rcases hKD_supp v _ av () hne with ⟨tD, hEq⟩
            exact hDisjRD tR tD hEq.symm
          simp_rw [hD0, add_zero]
          by_cases hpa : AllPaActiveSet v sv
          · simp_rw [ite_eq_left hpa]; exact hKR_sum v t _
          · simp_rw [ite_eq_right hpa, Finset.sum_const_zero]; exact le_of_lt hlam_pos
        · have hR0 : ∀ av : D.Dom v, (if AllPaActiveSet v sv then Kreal v t av (toOrigPa sv) else 0) = 0 :=
            fun av => by
              split_ifs
              · by_contra hne; exact htR (hKR_supp v t av _ hne)
              · rfl
          simp_rw [hR0, zero_add]; exact hKD_sum v t ()
      ∃ Npos : CausalModel G (augDom D Up),
        Npos.IsPositive ∧
        ∀ (X Y : Finset V) (o : ObsAssign (augDom D Up)),
          Npos.QXY X Y o =
            (mkProvParalleledModel (Up := Up) M hLoc LabAll Kcomb hKc_nn hlam_pos (by linarith) hKc_sum).QXY X Y o := by
    intro M hLoc Kreal hKR_nn hKR_supp hKR_sum hKR_mom Kcomb hKc_nn hKc_sum
    let Nprov := mkProvParalleledModel (Up := Up) M hLoc LabAll Kcomb hKc_nn hlam_pos (by linarith) hKc_sum
    let qTilde : Finset V → ObsAssign D → (∀ v : V, AugPaDom G D Up v) → ℝ :=
      fun C a s_aug =>
        (unifWeight D C + if ∀ v ∈ C, AllPaActiveSet v (s_aug v) then
            extQ M C a (fun v => toOrigPa (s_aug v)) else 0) / 2
    obtain ⟨Kpos, hKp_loc, hKp_pos, hKp_sum, hKp_mom⟩ :=
      edgeLabel_posRealize_connectedMoments G Res D.Dom (AugPaDom G D Up) LabAll embA
        (half_pos hqmin_pos) hlam_pos hlam_half hlam_small_half qTilde
        (fun C a s_aug => by
          dsimp only [qTilde]
          have hiff : (∀ v ∈ C, AllPaActiveSet v (canonS C s_aug v)) ↔
              (∀ v ∈ C, AllPaActiveSet v (s_aug v)) := by
            constructor <;> intro h v hv
            · rw [← canonS_eq_on C s_aug hv]; exact h v hv
            · rw [canonS_eq_on C s_aug hv]; exact h v hv
          by_cases hall : ∀ v ∈ C, AllPaActiveSet v (s_aug v)
          · rw [ite_eq_left (hiff.mpr hall), ite_eq_left hall,
                extQ_local hLoc C (fun v hv => canonA_eq_on C a hv)
                  (fun v hv => by rw [canonS_eq_on C s_aug hv])]
          · rw [ite_eq_right (fun h => hall (hiff.mp h)), ite_eq_right hall])
        (fun C _ _ a s_aug => by
          dsimp only [qTilde]
          have h1 := hqmin_unif C
          have h2 : 0 ≤ if ∀ v ∈ C, AllPaActiveSet v (s_aug v) then
              extQ M C a (fun v => toOrigPa (s_aug v)) else 0 := by
            split_ifs
            · exact le_of_lt (extQ_pos M _ _ _)
            · exact le_rfl
          linarith)
        (fun C _ _ a s_aug => by
          dsimp only [qTilde]
          have h1 := hunif_le1 C
          have h2 : (if ∀ v ∈ C, AllPaActiveSet v (s_aug v) then
              extQ M C a (fun v => toOrigPa (s_aug v)) else 0) ≤ 1 := by
            split_ifs
            · exact extQ_le_one M _ _ _
            · norm_num
          linarith)
    let Npos := mkPosAugModel (Up := Up) M hLoc LabAll Kpos hKp_loc hKp_pos hKp_sum
    -- Prove `Npos.Q S o = Nprov.Q S o` for ALL `S, o` via `allActive_localMoments_determine_Q`!
    have hQeq : ∀ S o, Npos.Q S o = Nprov.Q S o := by
      apply allActive_localMoments_determine_Q Npos Nprov
      · intro v hv o _ _
        dsimp only [Npos, Nprov, mkPosAugModel, mkProvParalleledModel]
        rw [dite_eq_left hv, dite_eq_left hv]
      · intro v hv o _ _
        dsimp only [Npos, mkPosAugModel]
        rw [dite_eq_left hv, dite_eq_left hv]
      · intro T hT a o
        have hLHS : ∀ lat : U → LabAll,
            (∏ v ∈ T, if hv : v ∉ Up then
              Npos.pV v (Function.update o v ((resEquiv hv).symm (some (a v)))) lat else 1) =
            ∏ v ∈ T, Kpos v lat (a v) (fun w => o w.1) := by
          intro lat
          apply Finset.prod_congr rfl; intro v hv
          have hvRes := (Finset.mem_sdiff.mp (hT hv)).2
          rw [dite_eq_left hvRes]
          dsimp only [Npos, mkPosAugModel]
          rw [dite_eq_right hvRes, Function.update_self, Equiv.apply_symm_apply]
          have hsv : (fun w : G.pa v => Function.update o v ((resEquiv hvRes).symm (some (a v))) w.1) =
              (fun w : G.pa v => o w.1) := by
            funext w; exact Function.update_of_ne (pa_ne_self G w.2) _ o
          rw [hsv]
        have hRHS : ∀ lat : U → LabAll,
            (∏ v ∈ T, if hv : v ∉ Up then
              Nprov.pV v (Function.update o v ((resEquiv hv).symm (some (a v)))) lat else 1) =
            ∏ v ∈ T, edgeKernel G Kcomb v lat (a v) (fun w => o w.1) := by
          intro lat
          apply Finset.prod_congr rfl; intro v hv
          have hvRes := (Finset.mem_sdiff.mp (hT hv)).2
          rw [dite_eq_left hvRes]
          dsimp only [Nprov, mkProvParalleledModel]
          rw [dite_eq_right hvRes, Function.update_self, Equiv.apply_symm_apply]
          have hsv : (fun w : G.pa v => Function.update o v ((resEquiv hvRes).symm (some (a v))) w.1) =
              (fun w : G.pa v => o w.1) := by
            funext w; exact Function.update_of_ne (pa_ne_self G w.2) _ o
          rw [hsv]
        change (∑ lat : U → LabAll,
            (∏ v ∈ T, if hv : v ∉ Up then
              Npos.pV v (Function.update o v ((resEquiv hv).symm (some (a v)))) lat else 1) *
            (∏ _u : U, (k : ℝ)⁻¹)) =
          (∑ lat : U → LabAll,
            (∏ v ∈ T, if hv : v ∉ Up then
              Nprov.pV v (Function.update o v ((resEquiv hv).symm (some (a v)))) lat else 1) *
            (∏ _u : U, (k : ℝ)⁻¹))
        simp_rw [hLHS, hRHS]
        rw [hKp_mom T hT a (fun _ w => o w.1),
            edgeLabel_connectedMoments G Kcomb T a (fun _ w => o w.1)]
        apply Finset.prod_congr rfl; intro C hC
        have hCRes : C ⊆ Res := Finset.Subset.trans (G.ccomps_subset hC) hT
        have hCConn : G.IsSingleCComp C := G.ccomps_isSingleCComp hC
        -- Show `∑ t, ∏ v ∈ C, Kcomb = lam^(|C|^2) * qTilde / 4` (no cross terms between `embR` and `embD`!)
        have hProdSplit : ∀ t : LabAll,
            ∏ v ∈ C, Kcomb v t (a v) (fun w : G.pa v => o w.1) =
              (if ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1) then
                ∏ v ∈ C, Kreal v t (a v) (toOrigPa (fun w : G.pa v => o w.1)) else 0) +
              ∏ v ∈ C, Kdummy v t (a v) () := by
          intro t
          obtain ⟨v₀, hv₀C⟩ := hCConn.1
          by_cases htR : t ∈ Set.range embR
          · have hD0 : ∀ v : V, Kdummy v t (a v) () = 0 := fun v => by
              by_contra hne
              rcases htR with ⟨tR, rfl⟩
              rcases hKD_supp v _ (a v) () hne with ⟨tD, hEq⟩
              exact hDisjRD tR tD hEq.symm
            have hDprod0 : ∏ v ∈ C, Kdummy v t (a v) () = 0 :=
              Finset.prod_eq_zero hv₀C (hD0 v₀)
            rw [hDprod0, add_zero]
            by_cases hall : ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1)
            · rw [ite_eq_left hall]
              apply Finset.prod_congr rfl; intro v hv
              dsimp only [Kcomb]; rw [ite_eq_left (hall v hv), hD0 v, add_zero]
            · rw [ite_eq_right hall]
              have hex : ∃ v ∈ C, ¬ AllPaActiveSet v (fun w : G.pa v => o w.1) := by
                by_contra hno
                exact hall (fun v hv => by by_contra hn; exact hno ⟨v, hv, hn⟩)
              obtain ⟨v, hv, hnv⟩ := hex
              apply Finset.prod_eq_zero hv
              dsimp only [Kcomb]; rw [ite_eq_right hnv, hD0 v, add_zero]
          · have hR0 : ∀ v : V, Kreal v t (a v) (toOrigPa (fun w : G.pa v => o w.1)) = 0 := fun v => by
              by_contra hne; exact htR (hKR_supp v t (a v) _ hne)
            have hL0 : (if ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1) then
                ∏ v ∈ C, Kreal v t (a v) (toOrigPa (fun w : G.pa v => o w.1)) else 0) = 0 := by
              split_ifs
              · exact Finset.prod_eq_zero hv₀C (hR0 v₀)
              · rfl
            rw [hL0, zero_add]
            apply Finset.prod_congr rfl; intro v _
            dsimp only [Kcomb]
            have hz : (if AllPaActiveSet v (fun w : G.pa v => o w.1) then
                Kreal v t (a v) (toOrigPa (fun w : G.pa v => o w.1)) else 0) = 0 := by
              split_ifs; exact hR0 v; rfl
            rw [hz, zero_add]
        simp_rw [hProdSplit]
        rw [Finset.sum_add_distrib, hKD_mom C hCRes hCConn a (fun _ => ())]
        have hRealSum :
            (∑ t : LabAll, if ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1) then
              ∏ v ∈ C, Kreal v t (a v) (toOrigPa (fun w : G.pa v => o w.1)) else 0) =
            if ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1) then
              lam ^ (C.card * C.card) * extQ M C a (fun v => toOrigPa (fun w : G.pa v => o w.1)) / 8
            else 0 := by
          by_cases hall : ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1)
          · simp_rw [ite_eq_left hall]; exact hKR_mom C hCRes hCConn a (fun v => toOrigPa (fun w : G.pa v => o w.1))
          · simp_rw [ite_eq_right hall, Finset.sum_const_zero]
        rw [hRealSum]
        dsimp only [qTilde]
        have hk_ne : (Fintype.card LabAll : ℝ) ≠ 0 := ne_of_gt hk_pos
        by_cases hall : ∀ v ∈ C, AllPaActiveSet v (fun w : G.pa v => o w.1)
        · rw [ite_eq_left hall, ite_eq_left hall]; field_simp [hk_ne]; ring
        · rw [ite_eq_right hall, ite_eq_right hall]; field_simp [hk_ne]; ring
    refine ⟨Npos, mkPosAugModel_isPositive M hLoc LabAll Kpos hKp_loc hKp_pos hKp_sum, ?_⟩
    intro X Y o
    rw [Npos.QXY_eq_sumOver, Nprov.QXY_eq_sumOver, ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
    exact sumOverSet_congr (fun o' _ => hQeq (Finset.univ \ Y) o')
  -- Instantiate `hBuildPair` for BOTH `M₁` and `M₂`!
  obtain ⟨N₁, hPos₁, hEq₁⟩ := hBuildPair M₁ hLoc₁ Kreal₁ hKR₁_nn hKR₁_supp hKR₁_sum hKR₁_mom
  obtain ⟨N₂, hPos₂, hEq₂⟩ := hBuildPair M₂ hLoc₂ Kreal₂ hKR₂_nn hKR₂_supp hKR₂_sum hKR₂_mom
  refine ⟨N₁, N₂, hPos₁, hPos₂, ?_, ?_⟩
  · -- Agreement on every premise `(X_P, Y_P) ∈ 𝒟`
    intro p hp o
    have hDisjP := hd p hp
    have hall := qxy_eq_all_of_active_eq_subsets hDisjP N₁ N₂ (by
      intro X hX o' hAct
      have hDisjX : Disjoint X p.2 := Disjoint.mono_left hX hDisjP
      rw [hEq₁ X p.2 o', hEq₂ X p.2 o',
          tagPartition_activeQuery hg M₁ hLoc₁ LabReal LabDummy LabAll embR embD hDisjRD
            hlam_pos (by linarith) Kreal₁ hKR₁_nn hKR₁_supp hKR₁_sum hKR₁_mom
            Kdummy hKD_nn hKD_supp hKD_sum hKD_mom hDisjX o' hAct,
          tagPartition_activeQuery hg M₂ hLoc₂ LabReal LabDummy LabAll embR embD hDisjRD
            hlam_pos (by linarith) Kreal₂ hKR₂_nn hKR₂_supp hKR₂_sum hKR₂_mom
            Kdummy hKD_nn hKD_supp hKD_sum hKD_mom hDisjX o' hAct]
      apply Finset.sum_congr rfl; intro B hB
      have hBsub : B ⊆ X \ Up := Finset.mem_powerset.mp hB
      have hSubP : (X ∩ Up) ∪ B ⊆ p.1 := by
        intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · exact hX (Finset.mem_inter.mp h).1
        · exact hX (Finset.mem_sdiff.mp (hBsub h)).1
      have hcs : csQuery M₁ ((X ∩ Up) ∪ B) p.2 (toOrig o') =
          csQuery M₂ ((X ∩ Up) ∪ B) p.2 (toOrig o') := by
        rw [← csQuery_marginalize M₁ hDisjP hSubP (toOrig o'),
            ← csQuery_marginalize M₂ hDisjP hSubP (toOrig o')]
        exact sumOverSet_congr (fun o_orig _ => hPrem p hp o_orig)
      rw [hcs])
    exact hall p.1 Finset.Subset.rfl o
  · -- Separation on target `(X_T, Y_T)` via inclusion-minimal differing residual marginal `B*`!
    classical
    let X_Up := X_T ∩ Up
    let X_Res := X_T \ Up
    let Diff : Finset (Finset V) :=
      X_Res.powerset.filter (fun B => ∃ o : ObsAssign D,
        csQuery M₁ (X_Up ∪ B) Y_T o ≠ csQuery M₂ (X_Up ∪ B) Y_T o)
    have hDiff_ne : Diff.Nonempty := by
      refine ⟨X_Res, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self X_Res, o₀, ?_⟩⟩
      have hU : X_Up ∪ X_Res = X_T := by
        ext v; simp only [X_Up, X_Res, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases hv : v ∈ Up <;> simp [hv]
      rw [hU]; exact hSep
    obtain ⟨Bstar, hBs_mem, hBs_min⟩ := exists_min_card hDiff_ne
    have hBs_sub : Bstar ⊆ X_Res := Finset.mem_powerset.mp (Finset.mem_filter.mp hBs_mem).1
    obtain ⟨oStar, hStar_sep⟩ := (Finset.mem_filter.mp hBs_mem).2
    let Xstar := X_Up ∪ Bstar
    have hXstar_sub : Xstar ⊆ X_T := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (Finset.mem_inter.mp h).1
      · exact (Finset.mem_sdiff.mp (hBs_sub h)).1
    have hDisjStar : Disjoint Xstar Y_T := Disjoint.mono_left hXstar_sub ht
    -- Show `N₁.QXY Xstar Y_T (ofOrig oStar) ≠ N₂.QXY Xstar Y_T (ofOrig oStar)`!
    have hSepStar : N₁.QXY Xstar Y_T (ofOrig (Up := Up) oStar) ≠
        N₂.QXY Xstar Y_T (ofOrig (Up := Up) oStar) := by
      rw [hEq₁ Xstar Y_T (ofOrig oStar), hEq₂ Xstar Y_T (ofOrig oStar),
          tagPartition_activeQuery hg M₁ hLoc₁ LabReal LabDummy LabAll embR embD hDisjRD
            hlam_pos (by linarith) Kreal₁ hKR₁_nn hKR₁_supp hKR₁_sum hKR₁_mom
            Kdummy hKD_nn hKD_supp hKD_sum hKD_mom hDisjStar (ofOrig oStar)
            (fun v _ => isActiveAt_ofOrig oStar v),
          tagPartition_activeQuery hg M₂ hLoc₂ LabReal LabDummy LabAll embR embD hDisjRD
            hlam_pos (by linarith) Kreal₂ hKR₂_nn hKR₂_supp hKR₂_sum hKR₂_mom
            Kdummy hKD_nn hKD_supp hKD_sum hKD_mom hDisjStar (ofOrig oStar)
            (fun v _ => isActiveAt_ofOrig oStar v)]
      have hXstar_Res : Xstar \ Up = Bstar := by
        ext v; simp only [Xstar, X_Up, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨(⟨_, hvUp⟩ | hvB), hvNotUp⟩
          · exact absurd hvUp hvNotUp
          · exact hvB
        · intro hvB
          exact ⟨Or.inr hvB, (Finset.mem_sdiff.mp (hBs_sub hvB)).2⟩
      have hXstar_Up : Xstar ∩ Up = X_Up := by
        ext v; simp only [Xstar, X_Up, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨(h | hvB), hvUp⟩
          · exact h
          · exact absurd hvUp (Finset.mem_sdiff.mp (hBs_sub hvB)).2
        · intro h; exact ⟨Or.inl h, h.2⟩
      rw [hXstar_Res, hXstar_Up, toOrig_ofOrig]
      intro hSumEq
      rw [← Finset.add_sum_erase Bstar.powerset _ (Finset.mem_powerset_self Bstar),
          ← Finset.add_sum_erase Bstar.powerset _ (Finset.mem_powerset_self Bstar)] at hSumEq
      -- Every proper subset `B ⊂ Bstar` agrees between `M₁` and `M₂` by minimality of `Bstar`!
      have hProperEq :
          (∑ B ∈ Bstar.powerset.erase Bstar,
            if GoodTag G Up Xstar Y_T B (ofOrig (Up := Up) oStar) then
              ((∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) (X_Up ∪ B) \ Up),
                  edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
               (∏ C ∈ G.ccomps (Bstar \ B),
                  edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
                unifWeight D (Bstar \ B)) *
                csQuery M₁ (X_Up ∪ B) Y_T oStar
            else 0) =
          (∑ B ∈ Bstar.powerset.erase Bstar,
            if GoodTag G Up Xstar Y_T B (ofOrig (Up := Up) oStar) then
              ((∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) (X_Up ∪ B) \ Up),
                  edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
               (∏ C ∈ G.ccomps (Bstar \ B),
                  edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
                unifWeight D (Bstar \ B)) *
                csQuery M₂ (X_Up ∪ B) Y_T oStar
            else 0) := by
        apply Finset.sum_congr rfl; intro B hB
        have hBne : B ≠ Bstar := (Finset.mem_erase.mp hB).1
        have hBsub : B ⊆ Bstar := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hB)
        have hBlt : B.card < Bstar.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBne⟩)
        have hBeq : csQuery M₁ (X_Up ∪ B) Y_T oStar = csQuery M₂ (X_Up ∪ B) Y_T oStar := by
          by_contra hne
          have hBmem : B ∈ Diff := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.Subset.trans hBsub hBs_sub), oStar, hne⟩
          have hle := hBs_min B hBmem
          omega
        rw [hBeq]
      rw [hProperEq] at hSumEq
      -- The `B = Bstar` term has `GoodTag = True` and strictly positive weight!
      have hGoodStar : GoodTag G Up Xstar Y_T Bstar (ofOrig (Up := Up) oStar) := by
        unfold GoodTag
        rw [hXstar_Res, Finset.sdiff_self]
        refine ⟨Finset.disjoint_empty_left _, fun _ h => ?_, ?_⟩
        · rcases h.1 with ⟨v, hv, _⟩; exact absurd hv (Finset.notMem_empty v)
        · rintro ⟨_, _, w, _, _, hnot⟩; exact hnot (isActiveAt_ofOrig oStar w)
      rw [ite_eq_left hGoodStar, ite_eq_left hGoodStar] at hSumEq
      have hW_pos : 0 <
          (∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) (X_Up ∪ Bstar) \ Up),
              edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
          (∏ C ∈ G.ccomps (Bstar \ Bstar),
              edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
          unifWeight D (Bstar \ Bstar) := by
        have h1 : 0 < ∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) (X_Up ∪ Bstar) \ Up),
            edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ)) :=
          Finset.prod_pos (fun C _ => div_pos
            (mul_pos (edgeMult_pos G (by change 1 ≤ k; omega) C) (pow_pos hlam_pos _)) (by positivity))
        have h2 : 0 < ∏ C ∈ G.ccomps (Bstar \ Bstar),
            edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ)) :=
          Finset.prod_pos (fun C _ => div_pos
            (mul_pos (edgeMult_pos G (by change 1 ≤ k; omega) C) (pow_pos hlam_pos _)) (by positivity))
        exact mul_pos (mul_pos h1 h2) (unifWeight_pos D _)
      have hTermEq :
          ((∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) (X_Up ∪ Bstar) \ Up),
              edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
           (∏ C ∈ G.ccomps (Bstar \ Bstar),
              edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
           unifWeight D (Bstar \ Bstar)) * csQuery M₁ (X_Up ∪ Bstar) Y_T oStar =
          ((∏ C ∈ G.ccomps (G.ancIn (Finset.univ \ Y_T) (X_Up ∪ Bstar) \ Up),
              edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
           (∏ C ∈ G.ccomps (Bstar \ Bstar),
              edgeMult G (Fintype.card LabAll) C * lam ^ (C.card * C.card) / (8 * (Fintype.card LabAll : ℝ))) *
           unifWeight D (Bstar \ Bstar)) * csQuery M₂ (X_Up ∪ Bstar) Y_T oStar := by
        linarith
      exact hStar_sep (mul_left_cancel₀ (ne_of_gt hW_pos) hTermEq)
    -- Lift separation on marginal `Xstar ⊆ X_T` back to full target `(X_T, Y_T)`!
    by_contra hno
    have hEqAll : ∀ o : ObsAssign (augDom D Up), N₁.QXY X_T Y_T o = N₂.QXY X_T Y_T o := by
      intro o; by_contra hne; exact hno ⟨o, hne⟩
    have hMarg : N₁.QXY Xstar Y_T (ofOrig (Up := Up) oStar) =
        N₂.QXY Xstar Y_T (ofOrig (Up := Up) oStar) := by
      have hSet : X_T \ (X_T \ Xstar) = Xstar := by
        ext v; simp only [Finset.mem_sdiff]
        by_cases hv : v ∈ Xstar
        · simp [hv, hXstar_sub hv]
        · simp [hv]
      rw [← hSet, ← QXY_marginal N₁ Finset.sdiff_subset ht, ← QXY_marginal N₂ Finset.sdiff_subset ht,
          ← sumOverSet_eq_sumOver, ← sumOverSet_eq_sumOver]
      exact sumOverSet_congr (fun o' _ => hEqAll o')
    exact hSepStar hMarg

/-- **HEADLINE THEOREM 2 (`residualArrowsParalleled_gapA`):**
For ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U`, ANY upstream Markovian DAG `Up`
feeding a residual ADMG `Res = univ \ Up` in which EVERY directed arrow `a → b` inside `Res` has a
parallel bidirected edge `HasBiEdge G a b` (arbitrary directed depth inside `Res`!), ANY disjoint
premise family `𝒟`, and ANY disjoint target `(X_T, Y_T)`:
`PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T`. -/
theorem residualArrowsParalleled_gapA {G : SemiMarkovianGraph V U}
    {Up X_T Y_T : Finset V} {𝒟 : Finset (Finset V × Finset V)}
    (hg : ResidualArrowsParalleled G Up)
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T) :
    PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  constructor
  · intro hPG D M₁ M₂ hLoc₁ hLoc₂ hPrem o₀
    by_contra hSep
    obtain ⟨N₁, N₂, hpos₁, hpos₂, hNPrem, o, hNSep⟩ :=
      residualArrowsParalleled_crossScope_twin_to_SEM hg hd ht M₁ M₂ hLoc₁ hLoc₂ hPrem o₀ hSep
    exact hNSep (hPG (augDom D Up) N₁ N₂ hpos₁ hpos₂ hNPrem o)
  · exact CrossScopeIdentifiable.imp_PGIdentifiable

/-- **COROLLARY (`completeBidir_gapA`):**
On ANY complete-bidirected ADMG (every pair of distinct vertices is joined by a bidirected edge,
with arbitrary acyclic directed orientation of arbitrary depth!), Gap A closes unconditionally
for ALL disjoint `(𝒟, X_T, Y_T)`. -/
theorem completeBidir_gapA {G : SemiMarkovianGraph V U}
    (hComp : IsCompleteBidir G)
    {X_T Y_T : Finset V} {𝒟 : Finset (Finset V × Finset V)}
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T) :
    PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T := by
  apply residualArrowsParalleled_gapA (Up := ∅) _ hd ht
  refine ⟨⟨fun _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩,
      fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩, ?_⟩
  intro a b _ _ hdir
  exact hComp a b (dir_ne_self G hdir)

end ParallelArrowsClosure

/-! ==========================================================================
## Section 6 — Concrete Protected-Gate Same-Alphabet Transports & Corollaries
========================================================================== -/

section ProtectedGates

/-! ### 6a. Gate 1 — Protected Bow + Leaf Same-Alphabet Exact Joint Transport -/

private def mkObs3 {D : ObsDomain (Fin 3)}
    (y : D.Dom 0) (a : D.Dom 1) (l : D.Dom 2) : ObsAssign D :=
  fun v => match v with
    | ⟨0, _⟩ => y
    | ⟨1, _⟩ => a
    | ⟨2, _⟩ => l

private lemma bowLeaf_q_empty {D : ObsDomain (Fin 3)}
    (M : CrossScopeDistrictModel bowLeafGraph D) (o : ObsAssign D) :
    M.q ∅ o = 1 := crossScope_q_empty M o

private lemma bowLeaf_local_0 {D : ObsDomain (Fin 3)}
    {M : CrossScopeDistrictModel bowLeafGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) : M.q {0} o₁ = M.q {0} o₂ := by
  apply hLoc {0} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hv0 | hvPa
  · rw [Finset.mem_singleton.mp hv0]; exact h0
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    rw [Finset.mem_singleton.mp hw] at hdir
    simp [bowLeafGraph] at hdir

private lemma bowLeaf_local_01 {D : ObsDomain (Fin 3)}
    {M : CrossScopeDistrictModel bowLeafGraph D} (hLoc : IsParentLocal M)
    {S : Finset (Fin 3)} (hS : S ⊆ {0, 1})
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) (h1 : o₁ 1 = o₂ 1) :
    M.q S o₁ = M.q S o₂ := by
  apply hLoc S o₁ o₂
  intro v hv
  have hv01 : v ∈ ({0, 1} : Finset (Fin 3)) := by
    rcases Finset.mem_union.mp hv with hvS | hvPa
    · exact hS hvS
    · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
      have hw01 := hS hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw01
      rcases hw01 with rfl | rfl
      · simp [bowLeafGraph] at hdir
      · rcases hdir with ⟨rfl, _⟩ | ⟨_, hcontra⟩
        · decide
        · exact absurd hcontra (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv01
  rcases hv01 with rfl | rfl
  · exact h0
  · exact h1

private lemma bowLeaf_local_2 {D : ObsDomain (Fin 3)}
    {M : CrossScopeDistrictModel bowLeafGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h1 : o₁ 1 = o₂ 1) (h2 : o₁ 2 = o₂ 2) :
    M.q {2} o₁ = M.q {2} o₂ := by
  apply hLoc {2} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hv2 | hvPa
  · rw [Finset.mem_singleton.mp hv2]; exact h2
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    rw [Finset.mem_singleton.mp hw] at hdir
    rcases hdir with ⟨_, hcontra⟩ | ⟨rfl, _⟩
    · exact absurd hcontra (by decide)
    · exact h1

/-- **Gate 1 Same-Alphabet Exact Joint Transport (`protectedBowLeaf_crossScope_twin_to_SEM`):**
On `bowLeafGraph` (`0 = Y, 1 = A, 2 = L`; `0 → 1 → 2`, `0 ↔ 1`), for ANY finite domain `D` with
`2 ≤ |D.Dom 0|` and ANY parent-local `CrossScopeDistrictModel` twin `(M₁, M₂)` agreeing on BOTH
`P(Y, A)` and `P(L)` while separating `P(A | do(Y))` at `o₀`, there exist strictly positive SEMs
`(N₁, N₂)` on the **SAME ORIGINAL ALPHABET `D`** that:
1. Preserve the **exact numerical premise** `P(Y, A)` identically (`N_i.QXY {0, 1} ∅ = csQuery M_i {0, 1} ∅`),
2. Preserve **each model's own leaf kernel** identically (`N_i.Q {2} = M_i.q {2}`),
3. Preserve the **exact numerical premise** `P(L)` identically (`N_i.QXY {2} ∅ = csQuery M_i {2} ∅`), and
4. Separate `P(A | do(Y))` at `o₀` (`N₁.QXY {1} {0} o₀ ≠ N₂.QXY {1} {0} o₀`)! -/
theorem protectedBowLeaf_crossScope_twin_to_SEM (D : ObsDomain (Fin 3))
    (h0 : 2 ≤ Fintype.card (D.Dom 0))
    (M₁ M₂ : CrossScopeDistrictModel bowLeafGraph D)
    (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hYA : ∀ o, csQuery M₁ {0, 1} ∅ o = csQuery M₂ {0, 1} ∅ o)
    (hL : ∀ o, csQuery M₁ {2} ∅ o = csQuery M₂ {2} ∅ o)
    (o₀ : ObsAssign D)
    (hSep : csQuery M₁ {1} {0} o₀ ≠ csQuery M₂ {1} {0} o₀) :
    ∃ N₁ N₂ : CausalModel bowLeafGraph D,
      N₁.IsPositive ∧ N₂.IsPositive ∧
      (∀ o, N₁.QXY {0, 1} ∅ o = csQuery M₁ {0, 1} ∅ o) ∧
      (∀ o, N₂.QXY {0, 1} ∅ o = csQuery M₂ {0, 1} ∅ o) ∧
      (∀ o, N₁.Q {2} o = M₁.q {2} o) ∧
      (∀ o, N₂.Q {2} o = M₂.q {2} o) ∧
      (∀ o, N₁.QXY {2} ∅ o = csQuery M₁ {2} ∅ o) ∧
      (∀ o, N₂.QXY {2} ∅ o = csQuery M₂ {2} ∅ o) ∧
      (∀ o, N₁.QXY {0, 1} ∅ o = N₂.QXY {0, 1} ∅ o) ∧
      (∀ o, N₁.QXY {2} ∅ o = N₂.QXY {2} ∅ o) ∧
      N₁.QXY {1} {0} o₀ ≠ N₂.QXY {1} {0} o₀ := by
  let y₀ : D.Dom 0 := Classical.arbitrary (D.Dom 0)
  let a₀ : D.Dom 1 := Classical.arbitrary (D.Dom 1)
  let l₀ : D.Dom 2 := Classical.arbitrary (D.Dom 2)
  -- Identify `csQuery M {0, 1} ∅ = M.q {0, 1}` and `csQuery M {1} {0} = M.q {1}`
  have hcsYA : ∀ (M : CrossScopeDistrictModel bowLeafGraph D) (o : ObsAssign D),
      csQuery M {0, 1} ∅ o = M.q {0, 1} o := fun M o => by
    rw [csQuery_eq_anc M (by decide) o,
        show bowLeafGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 3))) {0, 1} = {0, 1} from by decide,
        Finset.sdiff_self, sumOverSet_empty]
  have hcsDo : ∀ (M : CrossScopeDistrictModel bowLeafGraph D) (o : ObsAssign D),
      csQuery M {1} {0} o = M.q {1} o := fun M o => by
    rw [csQuery_eq_anc M (by decide) o,
        show bowLeafGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 3))) {1} = {1} from by decide,
        Finset.sdiff_self, sumOverSet_empty]
  have hq01_eq : ∀ o, M₁.q {0, 1} o = M₂.q {0, 1} o := fun o => by
    rw [← hcsYA M₁ o, ← hcsYA M₂ o]; exact hYA o
  -- Extract coordinates `p, J, R, H₁, H₂, K₁, K₂`
  let p : D.Dom 0 → ℝ := fun y => M₁.q {0} (mkObs3 y a₀ l₀)
  let J : D.Dom 0 → D.Dom 1 → ℝ := fun y a => M₁.q {0, 1} (mkObs3 y a l₀)
  let R : D.Dom 0 → D.Dom 1 → ℝ := fun y a => J y a / p y
  let H₁ : D.Dom 0 → D.Dom 1 → ℝ := fun y a => M₁.q {1} (mkObs3 y a l₀)
  let H₂ : D.Dom 0 → D.Dom 1 → ℝ := fun y a => M₂.q {1} (mkObs3 y a l₀)
  let K₁ : D.Dom 1 → D.Dom 2 → ℝ := fun a l => M₁.q {2} (mkObs3 y₀ a l)
  let K₂ : D.Dom 1 → D.Dom 2 → ℝ := fun a l => M₂.q {2} (mkObs3 y₀ a l)
  let uA : ℝ := (Fintype.card (D.Dom 1) : ℝ)⁻¹
  have hp_pos : ∀ y, 0 < p y := fun y => M₁.pos {0} _
  have hJ_pos : ∀ y a, 0 < J y a := fun y a => M₁.pos {0, 1} _
  have hR_pos : ∀ y a, 0 < R y a := fun y a => div_pos (hJ_pos y a) (hp_pos y)
  have hK₁_pos : ∀ a l, 0 < K₁ a l := fun a l => M₁.pos {2} _
  have hK₂_pos : ∀ a l, 0 < K₂ a l := fun a l => M₂.pos {2} _
  have hp_eq₁ : ∀ o, M₁.q {0} o = p (o 0) := fun o => bowLeaf_local_0 hLoc₁ rfl
  have hJ_eq₁ : ∀ o, M₁.q {0, 1} o = J (o 0) (o 1) := fun o => bowLeaf_local_01 hLoc₁ (by decide) rfl rfl
  have hH₁_eq : ∀ o, M₁.q {1} o = H₁ (o 0) (o 1) := fun o => bowLeaf_local_01 hLoc₁ (by decide) rfl rfl
  have hH₂_eq : ∀ o, M₂.q {1} o = H₂ (o 0) (o 1) := fun o => bowLeaf_local_01 hLoc₂ (by decide) rfl rfl
  have hK₁_eq : ∀ o, M₁.q {2} o = K₁ (o 1) (o 2) := fun o => bowLeaf_local_2 hLoc₁ rfl rfl
  have hK₂_eq : ∀ o, M₂.q {2} o = K₂ (o 1) (o 2) := fun o => bowLeaf_local_2 hLoc₂ rfl rfl
  have hp_sum : ∑ y : D.Dom 0, p y = 1 := by
    have hm := M₁.ancMarginal (Finset.empty_subset {0}) (by decide) (mkObs3 y₀ a₀ l₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, bowLeaf_q_empty] at hm
    rw [← hm]; apply Finset.sum_congr rfl; intro y _
    rw [hp_eq₁, Function.update_self]
  have hp_lt1 : ∀ y, p y < 1 := by
    intro y
    have her_pos : 0 < (Finset.univ.erase y).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]; omega
    obtain ⟨y', hy'⟩ := Finset.card_pos.mp her_pos
    have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
    have hle : p y' ≤ ∑ z ∈ Finset.univ.erase y, p z :=
      Finset.single_le_sum (f := p) (fun z _ => le_of_lt (hp_pos z)) hy'
    linarith [hp_pos y']
  have hR_sum : ∀ y, ∑ a : D.Dom 1, R y a = 1 := fun y => by
    dsimp only [R]
    rw [← Finset.sum_div]
    have hJsum : ∑ a : D.Dom 1, J y a = p y := by
      have hm := M₁.ancMarginal (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1}) (by decide) (mkObs3 y a₀ l₀)
      rw [show ({0, 1} : Finset (Fin 3)) \ {0} = {1} from by decide, sumOverSet_singleton_eq, hp_eq₁] at hm
      change _ = p y at hm
      rw [← hm]; apply Finset.sum_congr rfl; intro a _
      rw [hJ_eq₁, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self]; rfl
    rw [hJsum, div_self (ne_of_gt (hp_pos y))]
  have hH_sum : ∀ (M : CrossScopeDistrictModel bowLeafGraph D) (hLoc : IsParentLocal M) (y : D.Dom 0),
      ∑ a : D.Dom 1, M.q {1} (mkObs3 y a l₀) = 1 := fun M hLoc y => by
    have hm := M.ancMarginal (Finset.empty_subset {1}) (by decide) (mkObs3 y a₀ l₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, bowLeaf_q_empty] at hm
    rw [← hm]; apply Finset.sum_congr rfl; intro a _
    exact bowLeaf_local_01 hLoc (by decide)
      (Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1) a _).symm
      (Function.update_self 1 a _).symm
  have hK_sum : ∀ (M : CrossScopeDistrictModel bowLeafGraph D) (hLoc : IsParentLocal M) (a : D.Dom 1),
      ∑ l : D.Dom 2, M.q {2} (mkObs3 y₀ a l) = 1 := fun M hLoc a => by
    have hm := M.ancMarginal (Finset.empty_subset {2}) (by decide) (mkObs3 y₀ a l₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, bowLeaf_q_empty] at hm
    rw [← hm]; apply Finset.sum_congr rfl; intro l _
    exact bowLeaf_local_2 hLoc
      (Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2) l _).symm
      (Function.update_self 2 l _).symm
  -- Gate 1 exact bow kernels `kY` and `f`
  let kY : D.Dom 0 → D.Dom 0 → ℝ := fun y u => (p y + if u = y then (1 : ℝ) else 0) / 2
  let f : D.Dom 0 → D.Dom 0 → ℝ := fun y u =>
    1 - 2 * ((if u = y then (1 : ℝ) else 0) - p y) / (1 - p y)
  have hkY_pos : ∀ y u, 0 < kY y u := fun y u => by
    dsimp only [kY]
    have h0 : (0 : ℝ) ≤ if u = y then 1 else 0 := by split_ifs <;> norm_num
    linarith [hp_pos y]
  have hkY_sum : ∀ u, ∑ y : D.Dom 0, kY y u = 1 := fun u => by
    dsimp only [kY]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp_sum]
    have hind : ∑ y : D.Dom 0, (if u = y then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single u]
      · rw [ite_eq_left rfl]
      · intro y _ hne; rw [ite_eq_right (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hind]; norm_num
  have hkY_marg : ∀ y, ∑ u : D.Dom 0, p u * kY y u = p y := fun y => by
    dsimp only [kY]
    have hrew : ∀ u, p u * ((p y + if u = y then (1 : ℝ) else 0) / 2) =
        (p y / 2) * p u + (if u = y then p u / 2 else 0) := fun u => by
      by_cases h : u = y
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
      · rw [ite_eq_right h, ite_eq_right h]; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]
    have hsing : ∑ u : D.Dom 0, (if u = y then p u / 2 else 0) = p y / 2 := by
      rw [Finset.sum_eq_single y]
      · rw [ite_eq_left rfl]
      · intro u _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hsing]; ring
  have hf_mean : ∀ y, ∑ u : D.Dom 0, p u * f y u = 1 := fun y => by
    have h1m_ne : 1 - p y ≠ 0 := ne_of_gt (sub_pos.mpr (hp_lt1 y))
    rw [← Finset.add_sum_erase Finset.univ (fun u => p u * f y u) (Finset.mem_univ y)]
    have hy : p y * f y y = -p y := by
      dsimp only [f]; rw [ite_eq_left rfl]; field_simp [h1m_ne]; ring
    have hrest : ∑ u ∈ Finset.univ.erase y, p u * f y u = 1 + p y := by
      have hcongr : ∀ u ∈ Finset.univ.erase y, p u * f y u = p u * ((1 + p y) / (1 - p y)) := by
        intro u hu
        dsimp only [f]; rw [ite_eq_right (Finset.mem_erase.mp hu).1]
        field_simp [h1m_ne]; ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hsum_er : ∑ u ∈ Finset.univ.erase y, p u = 1 - p y := by
        have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
        linarith
      rw [hsum_er, mul_div_cancel₀ _ h1m_ne]
    rw [hy, hrest]; ring
  have hkYf_zero : ∀ y, ∑ u : D.Dom 0, p u * kY y u * f y u = 0 := fun y => by
    have h1m_ne : 1 - p y ≠ 0 := ne_of_gt (sub_pos.mpr (hp_lt1 y))
    rw [← Finset.add_sum_erase Finset.univ (fun u => p u * kY y u * f y u) (Finset.mem_univ y)]
    have hy : p y * kY y y * f y y = -(p y * (p y + 1) / 2) := by
      dsimp only [kY, f]; rw [ite_eq_left rfl]; field_simp [h1m_ne]; ring
    have hrest : ∑ u ∈ Finset.univ.erase y, p u * kY y u * f y u = p y * (p y + 1) / 2 := by
      have hcongr : ∀ u ∈ Finset.univ.erase y,
          p u * kY y u * f y u = p u * (p y * (p y + 1) / (2 * (1 - p y))) := by
        intro u hu
        have hne := (Finset.mem_erase.mp hu).1
        dsimp only [kY, f]; rw [ite_eq_right hne]; field_simp [h1m_ne]; ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
      have hsum_er : ∑ u ∈ Finset.univ.erase y, p u = 1 - p y := by
        have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
        linarith
      rw [hsum_er]; field_simp [h1m_ne]
    rw [hy, hrest]; ring
  -- Choose small positive `t` ensuring strict positivity of `kA₁` and `kA₂`
  let Rinv : ℝ := 1 + ∑ y : D.Dom 0, ∑ a : D.Dom 1, (R y a)⁻¹
  let Bmax : ℝ := 1 + ∑ y : D.Dom 0, ∑ a : D.Dom 1, ∑ u : D.Dom 0,
    (|f y u * (H₁ y a - uA)| + |f y u * (H₂ y a - uA)|)
  have hRinv_pos : 0 < Rinv := by
    dsimp only [Rinv]
    have hnn : 0 ≤ ∑ y : D.Dom 0, ∑ a : D.Dom 1, (R y a)⁻¹ :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => le_of_lt (inv_pos.mpr (hR_pos _ _))))
    linarith
  have hBmax_pos : 0 < Bmax := by
    dsimp only [Bmax]
    have hnn : 0 ≤ ∑ y : D.Dom 0, ∑ a : D.Dom 1, ∑ u : D.Dom 0,
        (|f y u * (H₁ y a - uA)| + |f y u * (H₂ y a - uA)|) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _))))
    linarith
  let t : ℝ := 1 / (2 * Rinv * Bmax)
  have ht_pos : 0 < t := one_div_pos.mpr (by positivity)
  have ht_small : ∀ y a u,
      |t * (f y u * (H₁ y a - uA))| < R y a ∧ |t * (f y u * (H₂ y a - uA))| < R y a := by
    intro y a u
    have hRle1 : (R y a)⁻¹ ≤ ∑ a' : D.Dom 1, (R y a')⁻¹ :=
      Finset.single_le_sum (f := fun a' => (R y a')⁻¹)
        (fun a' _ => le_of_lt (inv_pos.mpr (hR_pos y a'))) (Finset.mem_univ a)
    have hRle2 : (∑ a' : D.Dom 1, (R y a')⁻¹) ≤ ∑ y' : D.Dom 0, ∑ a' : D.Dom 1, (R y' a')⁻¹ :=
      Finset.single_le_sum (f := fun y' => ∑ a' : D.Dom 1, (R y' a')⁻¹)
        (fun y' _ => Finset.sum_nonneg (fun a' _ => le_of_lt (inv_pos.mpr (hR_pos y' a')))) (Finset.mem_univ y)
    have hRlt : (R y a)⁻¹ < Rinv := by dsimp only [Rinv]; linarith
    have h1lt : 1 < Rinv * R y a := by
      have hm := mul_lt_mul_of_pos_right hRlt (hR_pos y a)
      rwa [inv_mul_cancel₀ (ne_of_gt (hR_pos y a))] at hm
    have hBle1 : |f y u * (H₁ y a - uA)| + |f y u * (H₂ y a - uA)| ≤
        ∑ u' : D.Dom 0, (|f y u' * (H₁ y a - uA)| + |f y u' * (H₂ y a - uA)|) :=
      Finset.single_le_sum (f := fun u' => |f y u' * (H₁ y a - uA)| + |f y u' * (H₂ y a - uA)|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ u)
    have hBle2 : (∑ u' : D.Dom 0, (|f y u' * (H₁ y a - uA)| + |f y u' * (H₂ y a - uA)|)) ≤
        ∑ a' : D.Dom 1, ∑ u' : D.Dom 0, (|f y u' * (H₁ y a' - uA)| + |f y u' * (H₂ y a' - uA)|) :=
      Finset.single_le_sum
        (f := fun a' => ∑ u' : D.Dom 0, (|f y u' * (H₁ y a' - uA)| + |f y u' * (H₂ y a' - uA)|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) (Finset.mem_univ a)
    have hBle3 : (∑ a' : D.Dom 1, ∑ u' : D.Dom 0, (|f y u' * (H₁ y a' - uA)| + |f y u' * (H₂ y a' - uA)|)) ≤
        ∑ y' : D.Dom 0, ∑ a' : D.Dom 1, ∑ u' : D.Dom 0,
          (|f y' u' * (H₁ y' a' - uA)| + |f y' u' * (H₂ y' a' - uA)|) :=
      Finset.single_le_sum
        (f := fun y' => ∑ a' : D.Dom 1, ∑ u' : D.Dom 0,
          (|f y' u' * (H₁ y' a' - uA)| + |f y' u' * (H₂ y' a' - uA)|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          add_nonneg (abs_nonneg _) (abs_nonneg _)))) (Finset.mem_univ y)
    have hBlt : |f y u * (H₁ y a - uA)| + |f y u * (H₂ y a - uA)| < Bmax := by
      dsimp only [Bmax]; linarith
    have htB : t * Bmax < R y a := by
      dsimp only [t]
      have hBne : Bmax ≠ 0 := ne_of_gt hBmax_pos
      have hrew : 1 / (2 * Rinv * Bmax) * Bmax = 1 / (2 * Rinv) := by field_simp [hBne]
      rw [hrew, div_lt_iff₀ (by positivity)]
      linarith
    constructor
    · rw [abs_mul, abs_of_pos ht_pos]
      have hle : |f y u * (H₁ y a - uA)| < Bmax := by linarith [abs_nonneg (f y u * (H₂ y a - uA))]
      exact lt_trans (mul_lt_mul_of_pos_left hle ht_pos) htB
    · rw [abs_mul, abs_of_pos ht_pos]
      have hle : |f y u * (H₂ y a - uA)| < Bmax := by linarith [abs_nonneg (f y u * (H₁ y a - uA))]
      exact lt_trans (mul_lt_mul_of_pos_left hle ht_pos) htB
  -- Build a positive SEM for either `(H, K)` pair
  let mkBowLeafSEM : ∀ (H : D.Dom 0 → D.Dom 1 → ℝ) (K : D.Dom 1 → D.Dom 2 → ℝ),
      (∀ y, ∑ a : D.Dom 1, H y a = 1) →
      (∀ y a u, |t * (f y u * (H y a - uA))| < R y a) →
      (∀ a l, 0 < K a l) → (∀ a, ∑ l : D.Dom 2, K a l = 1) →
      CausalModel bowLeafGraph D := fun H K hHsum hSmall hKpos hKsum =>
    { DomU := fun _ => D.Dom 0
      finU := fun _ => D.fin 0
      decU := fun _ => D.dec 0
      nonemptyU := fun _ => D.nonempty 0
      pU := fun _ u => p u
      pU_nonneg := fun _ u => le_of_lt (hp_pos u)
      pU_sum_one := fun _ => hp_sum
      pV := fun v o lat => match v with
        | ⟨0, _⟩ => kY (o 0) (lat ())
        | ⟨1, _⟩ => R (o 0) (o 1) + t * (f (o 0) (lat ()) * (H (o 0) (o 1) - uA))
        | ⟨2, _⟩ => K (o 1) (o 2)
      pV_nonneg := fun v o lat => match v with
        | ⟨0, _⟩ => le_of_lt (hkY_pos _ _)
        | ⟨1, _⟩ => by linarith [(abs_le.mp (le_of_lt (hSmall (o 0) (o 1) (lat ())))).1]
        | ⟨2, _⟩ => le_of_lt (hKpos _ _)
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => match v with
        | ⟨0, _⟩ => by
            have hv0 : o₁ 0 = o₂ 0 := hv
            have hl : l₁ () = l₂ () := hlat () (Or.inl rfl)
            show kY (o₁ 0) (l₁ ()) = kY (o₂ 0) (l₂ ())
            rw [hv0, hl]
        | ⟨1, _⟩ => by
            have hv1 : o₁ 1 = o₂ 1 := hv
            have ho0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inl ⟨rfl, rfl⟩)
            have hl : l₁ () = l₂ () := hlat () (Or.inr rfl)
            show R (o₁ 0) (o₁ 1) + t * (f (o₁ 0) (l₁ ()) * (H (o₁ 0) (o₁ 1) - uA)) =
                 R (o₂ 0) (o₂ 1) + t * (f (o₂ 0) (l₂ ()) * (H (o₂ 0) (o₂ 1) - uA))
            rw [ho0, hv1, hl]
        | ⟨2, _⟩ => by
            have hv2 : o₁ 2 = o₂ 2 := hv
            have ho1 : o₁ 1 = o₂ 1 := hdir 1 (Or.inr ⟨rfl, rfl⟩)
            show K (o₁ 1) (o₁ 2) = K (o₂ 1) (o₂ 2)
            rw [ho1, hv2]
      pV_sum_one := fun v o lat => match v with
        | ⟨0, _⟩ => by
            show ∑ y : D.Dom 0, kY (Function.update o 0 y 0) (lat ()) = 1
            simp_rw [Function.update_self]; exact hkY_sum (lat ())
        | ⟨1, _⟩ => by
            show ∑ a : D.Dom 1, (R (Function.update o 1 a 0) (Function.update o 1 a 1) +
              t * (f (Function.update o 1 a 0) (lat ()) * (H (Function.update o 1 a 0) (Function.update o 1 a 1) - uA))) = 1
            simp_rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
            rw [Finset.sum_add_distrib, hR_sum (o 0), ← Finset.mul_sum, ← Finset.mul_sum,
                Finset.sum_sub_distrib, hHsum (o 0), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hc1 : (0 : ℝ) < (Fintype.card (D.Dom 1) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            dsimp only [uA]
            rw [mul_inv_cancel₀ (ne_of_gt hc1)]; ring
        | ⟨2, _⟩ => by
            show ∑ l : D.Dom 2, K (Function.update o 2 l 1) (Function.update o 2 l 2) = 1
            simp_rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
            exact hKsum (o 1) }
  let N₁ := mkBowLeafSEM H₁ K₁ (hH_sum M₁ hLoc₁) (fun y a u => (ht_small y a u).1) hK₁_pos (hK_sum M₁ hLoc₁)
  let N₂ := mkBowLeafSEM H₂ K₂ (hH_sum M₂ hLoc₂) (fun y a u => (ht_small y a u).2) hK₂_pos (hK_sum M₂ hLoc₂)
  -- Helper evaluating `N.Q S o` for `N = mkBowLeafSEM H K ...`
  have hEval : ∀ (H : D.Dom 0 → D.Dom 1 → ℝ) (K : D.Dom 1 → D.Dom 2 → ℝ)
      (hHsum : ∀ y, ∑ a : D.Dom 1, H y a = 1)
      (hSmall : ∀ y a u, |t * (f y u * (H y a - uA))| < R y a)
      (hKpos : ∀ a l, 0 < K a l) (hKsum : ∀ a, ∑ l : D.Dom 2, K a l = 1),
      let N := mkBowLeafSEM H K hHsum hSmall hKpos hKsum
      N.IsPositive ∧
      (∀ o, N.Q {0, 1} o = J (o 0) (o 1)) ∧
      (∀ o, N.Q {1} o = R (o 0) (o 1) + t * (H (o 0) (o 1) - uA)) ∧
      (∀ o, N.Q {2} o = K (o 1) (o 2)) ∧
      (∀ o, N.Q {0, 1, 2} o = J (o 0) (o 1) * K (o 1) (o 2)) := by
    intro H K hHsum hSmall hKpos hKsum N
    have hQ_unit : ∀ (S : Finset (Fin 3)) (o : ObsAssign D),
        N.Q S o = ∑ u : D.Dom 0, (∏ v ∈ S, N.pV v o (fun _ => u)) * p u := by
      intro S o
      unfold CausalModel.Q
      let eU : (Unit → D.Dom 0) ≃ D.Dom 0 := Equiv.funUnique Unit (D.Dom 0)
      change ∑ l : Unit → D.Dom 0, (∏ v ∈ S, N.pV v o l) * (∏ u : Unit, N.pU u (l u)) = _
      rw [← Equiv.sum_comp eU.symm]
      apply Finset.sum_congr rfl; intro u _
      have hprodU : (∏ _u : Unit, N.pU _u (eU.symm u _u)) = p u := by
        rw [show (Finset.univ : Finset Unit) = {()} from by ext x; cases x; simp, Finset.prod_singleton]
        rfl
      rw [hprodU]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply isPositive_of_pos (fun _ u => hp_pos u)
      intro v o lat; fin_cases v
      · exact hkY_pos _ _
      · change 0 < R (o 0) (o 1) + t * (f (o 0) (lat ()) * (H (o 0) (o 1) - uA))
        linarith [(abs_lt.mp (hSmall (o 0) (o 1) (lat ()))).1]
      · exact hKpos _ _
    · intro o
      rw [hQ_unit {0, 1} o]
      simp_rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), Finset.prod_singleton]
      have hrew : ∀ u : D.Dom 0,
          kY (o 0) u * (R (o 0) (o 1) + t * (f (o 0) u * (H (o 0) (o 1) - uA))) * p u =
          R (o 0) (o 1) * (p u * kY (o 0) u) +
            t * (H (o 0) (o 1) - uA) * (p u * kY (o 0) u * f (o 0) u) := fun _ => by ring
      change ∑ u : D.Dom 0,
        kY (o 0) u * (R (o 0) (o 1) + t * (f (o 0) u * (H (o 0) (o 1) - uA))) * p u = _
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hkY_marg (o 0), hkYf_zero (o 0), mul_zero, add_zero]
      dsimp only [R]; exact div_mul_cancel₀ _ (ne_of_gt (hp_pos (o 0)))
    · intro o
      rw [hQ_unit {1} o]
      simp_rw [Finset.prod_singleton]
      have hrew : ∀ u : D.Dom 0,
          (R (o 0) (o 1) + t * (f (o 0) u * (H (o 0) (o 1) - uA))) * p u =
          R (o 0) (o 1) * p u + t * (H (o 0) (o 1) - uA) * (p u * f (o 0) u) := fun _ => by ring
      change ∑ u : D.Dom 0, (R (o 0) (o 1) + t * (f (o 0) u * (H (o 0) (o 1) - uA))) * p u = _
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, hf_mean (o 0), mul_one]
    · intro o
      rw [hQ_unit {2} o]
      simp_rw [Finset.prod_singleton]
      change ∑ u : D.Dom 0, K (o 1) (o 2) * p u = K (o 1) (o 2)
      rw [← Finset.mul_sum, hp_sum, mul_one]
    · intro o
      rw [hQ_unit {0, 1, 2} o]
      have hprod3 : ∀ u : D.Dom 0,
          (∏ v ∈ ({0, 1, 2} : Finset (Fin 3)), N.pV v o (fun _ => u)) * p u =
          ((∏ v ∈ ({0, 1} : Finset (Fin 3)), N.pV v o (fun _ => u)) * p u) * K (o 1) (o 2) := by
        intro u
        rw [show ({0, 1, 2} : Finset (Fin 3)) = insert 2 {0, 1} from by decide,
            Finset.prod_insert (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))]
        change K (o 1) (o 2) * _ * p u = _; ring
      simp_rw [hprod3, ← Finset.sum_mul, ← hQ_unit {0, 1} o]
      congr 1
      -- Re-use `{0, 1}` calculation
      rw [hQ_unit {0, 1} o]
      simp_rw [Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))), Finset.prod_singleton]
      have hrew : ∀ u : D.Dom 0,
          kY (o 0) u * (R (o 0) (o 1) + t * (f (o 0) u * (H (o 0) (o 1) - uA))) * p u =
          R (o 0) (o 1) * (p u * kY (o 0) u) +
            t * (H (o 0) (o 1) - uA) * (p u * kY (o 0) u * f (o 0) u) := fun _ => by ring
      change ∑ u : D.Dom 0,
        kY (o 0) u * (R (o 0) (o 1) + t * (f (o 0) u * (H (o 0) (o 1) - uA))) * p u = _
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hkY_marg (o 0), hkYf_zero (o 0), mul_zero, add_zero]
      dsimp only [R]; exact div_mul_cancel₀ _ (ne_of_gt (hp_pos (o 0)))
  obtain ⟨hPos₁, hN₁_01, hN₁_1, hN₁_2, hN₁_012⟩ :=
    hEval H₁ K₁ (hH_sum M₁ hLoc₁) (fun y a u => (ht_small y a u).1) hK₁_pos (hK_sum M₁ hLoc₁)
  obtain ⟨hPos₂, hN₂_01, hN₂_1, hN₂_2, hN₂_012⟩ :=
    hEval H₂ K₂ (hH_sum M₂ hLoc₂) (fun y a u => (ht_small y a u).2) hK₂_pos (hK_sum M₂ hLoc₂)
  -- Helper: `M.q {0, 1, 2} = M.q {0, 1} * M.q {2}`
  have hM_fac : ∀ (M : CrossScopeDistrictModel bowLeafGraph D) (o : ObsAssign D),
      M.q {0, 1, 2} o = M.q {0, 1} o * M.q {2} o := fun M o => by
    rw [show ({0, 1, 2} : Finset (Fin 3)) = {0, 1} ∪ {2} from by decide]
    apply crossScope_q_union_of_noCrossLatent M (by decide)
    intro u ⟨_, ⟨y, hy, huy⟩⟩
    rw [Finset.mem_singleton.mp hy] at huy
    simp [bowLeafGraph, SemiMarkovianGraph.uHasChild] at huy
  have hN_YA : ∀ (N : CausalModel bowLeafGraph D) (o : ObsAssign D),
      N.QXY {0, 1} ∅ o = N.Q {0, 1} o := fun N o => by
    rw [N.QXY_eq_sumOver_anc (by decide : Disjoint ({0, 1} : Finset (Fin 3)) ∅) o,
        show bowLeafGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 3))) {0, 1} = {0, 1} from by decide,
        Finset.sdiff_self, CausalModel.sumOver_empty]
  have hN_Do : ∀ (N : CausalModel bowLeafGraph D) (o : ObsAssign D),
      N.QXY {1} {0} o = N.Q {1} o := fun N o => by
    rw [N.QXY_eq_sumOver_anc (by decide : Disjoint ({1} : Finset (Fin 3)) {0}) o,
        show bowLeafGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 3))) {1} = {1} from by decide,
        Finset.sdiff_self, CausalModel.sumOver_empty]
  have hN₁_YA : ∀ o, N₁.QXY {0, 1} ∅ o = csQuery M₁ {0, 1} ∅ o := fun o => by
    rw [hN_YA, hN₁_01, hcsYA, hJ_eq₁]
  have hN₂_YA : ∀ o, N₂.QXY {0, 1} ∅ o = csQuery M₂ {0, 1} ∅ o := fun o => by
    rw [hN_YA, hN₂_01, hcsYA, ← hq01_eq, hJ_eq₁]
  have hN₁_L : ∀ o, N₁.QXY {2} ∅ o = csQuery M₁ {2} ∅ o := fun o => by
    rw [N₁.QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 3)) ∅) o,
        csQuery_eq_anc M₁ (by decide) o,
        show bowLeafGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 3))) {2} = {0, 1, 2} from by decide,
        ← sumOverSet_eq_sumOver]
    apply sumOverSet_congr; intro o' _
    rw [hN₁_012, hM_fac, hJ_eq₁, hK₁_eq]
  have hN₂_L : ∀ o, N₂.QXY {2} ∅ o = csQuery M₂ {2} ∅ o := fun o => by
    rw [N₂.QXY_eq_sumOver_anc (by decide : Disjoint ({2} : Finset (Fin 3)) ∅) o,
        csQuery_eq_anc M₂ (by decide) o,
        show bowLeafGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 3))) {2} = {0, 1, 2} from by decide,
        ← sumOverSet_eq_sumOver]
    apply sumOverSet_congr; intro o' _
    rw [hN₂_012, hM_fac, ← hq01_eq, hJ_eq₁, hK₂_eq]
  refine ⟨N₁, N₂, hPos₁, hPos₂, hN₁_YA, hN₂_YA,
    fun o => by rw [hN₁_2, hK₁_eq],
    fun o => by rw [hN₂_2, hK₂_eq],
    hN₁_L, hN₂_L,
    fun o => by rw [hN₁_YA, hN₂_YA, hYA o],
    fun o => by rw [hN₁_L, hN₂_L, hL o], ?_⟩
  rw [hN_Do, hN_Do, hN₁_1, hN₂_1]
  rw [hcsDo M₁ o₀, hcsDo M₂ o₀, hH₁_eq o₀, hH₂_eq o₀] at hSep
  intro heq
  have hmul : t * (H₁ (o₀ 0) (o₀ 1) - H₂ (o₀ 0) (o₀ 1)) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with ht0 | hsub0
  · linarith
  · exact hSep (by linarith)

/-! ### 6b. Gate 3 — Protected Triangle + Sink Same-Alphabet Joint Transport & All-Scope Closure -/

/-- Gate 3 graph (`triangleSinkGraph`): bidirected triangle on `{0=A, 1=C, 2=D}` feeding a common
observed sink `3 = L` (`0→3, 1→3, 2→3`; `0↔1, 1↔2, 2↔0`). -/
def triangleSinkGraph : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir x y := (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)
  decDir x y := inferInstance
  uChild₁ u := match u with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  uChild₂ u := match u with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 4,
        Relation.TransGen (fun x y : Fin 4 =>
          (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 3)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

private def mkObs4T {D : ObsDomain (Fin 4)}
    (a : D.Dom 0) (c : D.Dom 1) (d : D.Dom 2) (l : D.Dom 3) : ObsAssign D :=
  fun v => match v with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => c
    | ⟨2, _⟩ => d
    | ⟨3, _⟩ => l

private lemma triSink_local_012 {D : ObsDomain (Fin 4)}
    {M : CrossScopeDistrictModel triangleSinkGraph D} (hLoc : IsParentLocal M)
    {o₁ o₂ : ObsAssign D} (h0 : o₁ 0 = o₂ 0) (h1 : o₁ 1 = o₂ 1) (h2 : o₁ 2 = o₂ 2) :
    M.q {0, 1, 2} o₁ = M.q {0, 1, 2} o₂ := by
  apply hLoc {0, 1, 2} o₁ o₂
  intro v hv
  rcases Finset.mem_union.mp hv with hvS | hvPa
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hvS
    rcases hvS with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  · rcases mem_paSet_iff.mp hvPa with ⟨w, hw, hdir⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> simp [triangleSinkGraph] at hdir

/-- **Gate 3 Same-Alphabet Joint Transport (`protectedTriangle_crossScope_twin_to_SEM`):**
On `triangleSinkGraph` (`A,C,D → L`; `A↔C↔D↔A`), for ANY finite domain `D` with `2 ≤ |D.Dom 3|`
and ANY parent-local `CrossScopeDistrictModel` twin `(M₁, M₂)` agreeing on the three partial
premises `P(A,C,L)`, `P(C,D,L)`, `P(D,A,L)` and separating `P(C,D,L | do(A))` at `o₀`, there exist
strictly positive SEMs `(N₁, N₂)` on the **SAME ORIGINAL ALPHABET `D`** (with trivial unit latents!)
agreeing on all three premises while separating `P(C,D,L | do(A))` at `o₀`. -/
theorem protectedTriangle_crossScope_twin_to_SEM (D : ObsDomain (Fin 4))
    (h3 : 2 ≤ Fintype.card (D.Dom 3))
    (M₁ M₂ : CrossScopeDistrictModel triangleSinkGraph D)
    (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (hACL : ∀ o, csQuery M₁ {0, 1, 3} ∅ o = csQuery M₂ {0, 1, 3} ∅ o)
    (hCDL : ∀ o, csQuery M₁ {1, 2, 3} ∅ o = csQuery M₂ {1, 2, 3} ∅ o)
    (hDAL : ∀ o, csQuery M₁ {2, 0, 3} ∅ o = csQuery M₂ {2, 0, 3} ∅ o)
    (o₀ : ObsAssign D)
    (hSep : csQuery M₁ {1, 2, 3} {0} o₀ ≠ csQuery M₂ {1, 2, 3} {0} o₀) :
    ∃ N₁ N₂ : CausalModel triangleSinkGraph D,
      N₁.IsPositive ∧ N₂.IsPositive ∧
      (∀ o, N₁.QXY {0, 1, 3} ∅ o = N₂.QXY {0, 1, 3} ∅ o) ∧
      (∀ o, N₁.QXY {1, 2, 3} ∅ o = N₂.QXY {1, 2, 3} ∅ o) ∧
      (∀ o, N₁.QXY {2, 0, 3} ∅ o = N₂.QXY {2, 0, 3} ∅ o) ∧
      N₁.QXY {1, 2, 3} {0} o₀ ≠ N₂.QXY {1, 2, 3} {0} o₀ := by
  let l₀ : D.Dom 3 := o₀ 3
  let p₁ : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun a c d => M₁.q {0, 1, 2} (mkObs4T a c d l₀)
  let p₂ : D.Dom 0 → D.Dom 1 → D.Dom 2 → ℝ := fun a c d => M₂.q {0, 1, 2} (mkObs4T a c d l₀)
  let K₁ : D.Dom 0 → D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ := fun a c d l => M₁.q {3} (mkObs4T a c d l)
  let K₂ : D.Dom 0 → D.Dom 1 → D.Dom 2 → D.Dom 3 → ℝ := fun a c d l => M₂.q {3} (mkObs4T a c d l)
  have hK₁_eq : ∀ o, M₁.q {3} o = K₁ (o 0) (o 1) (o 2) (o 3) := fun o => by
    dsimp only [K₁]; apply congrArg (M₁.q {3}); funext v; fin_cases v <;> rfl
  have hK₂_eq : ∀ o, M₂.q {3} o = K₂ (o 0) (o 1) (o 2) (o 3) := fun o => by
    dsimp only [K₂]; apply congrArg (M₂.q {3}); funext v; fin_cases v <;> rfl
  -- Factorization `M.q (S ∪ {3}) = M.q S * M.q {3}` for any `S ⊆ {0, 1, 2}`
  have hFac3 : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D) (S : Finset (Fin 4)),
      (3 : Fin 4) ∉ S → ∀ (o : ObsAssign D),
      M.q (S ∪ {3}) o = M.q S o * M.q {3} o := fun M S hS o => by
    apply crossScope_q_union_of_noCrossLatent M (Finset.disjoint_singleton_right.mpr hS)
    intro u ⟨_, ⟨y, hy, huy⟩⟩
    rw [Finset.mem_singleton.mp hy] at huy
    fin_cases u <;> simp [triangleSinkGraph, SemiMarkovianGraph.uHasChild] at huy
  -- Deduce `K₁ ≠ K₂` at `o₀` from separation on `P(C,D,L | do(A))` and shared `P(C,D)`!
  have hCD_eq : ∀ o, M₁.q {1, 2} o = M₂.q {1, 2} o := fun o => by
    have h1 := csQuery_marginalize M₁ (by decide : Disjoint ({1, 2, 3} : Finset (Fin 4)) ∅)
      (by decide : ({1, 2} : Finset (Fin 4)) ⊆ {1, 2, 3}) o
    have h2 := csQuery_marginalize M₂ (by decide : Disjoint ({1, 2, 3} : Finset (Fin 4)) ∅)
      (by decide : ({1, 2} : Finset (Fin 4)) ⊆ {1, 2, 3}) o
    have hcs12 : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D),
        csQuery M {1, 2} ∅ o = M.q {1, 2} o := fun M => by
      rw [csQuery_eq_anc M (by decide) o,
          show triangleSinkGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 4))) {1, 2} = {1, 2} from by decide,
          Finset.sdiff_self, sumOverSet_empty]
    rw [← hcs12 M₁, ← hcs12 M₂, ← h1, ← h2]
    exact sumOverSet_congr (fun o' _ => hCDL o')
  have hK_sep : K₁ (o₀ 0) (o₀ 1) (o₀ 2) l₀ ≠ K₂ (o₀ 0) (o₀ 1) (o₀ 2) l₀ := by
    have hcsT : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D),
        csQuery M {1, 2, 3} {0} o₀ = M.q {1, 2} o₀ * M.q {3} o₀ := fun M => by
      rw [csQuery_eq_anc M (by decide) o₀,
          show triangleSinkGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 4))) {1, 2, 3} = {1, 2, 3} from by decide,
          Finset.sdiff_self, sumOverSet_empty,
          show ({1, 2, 3} : Finset (Fin 4)) = {1, 2} ∪ {3} from by decide,
          hFac3 M {1, 2} (by decide) o₀]
    rw [hcsT M₁, hcsT M₂, hCD_eq o₀, hK₁_eq o₀, hK₂_eq o₀] at hSep
    intro heq
    exact hSep (by rw [heq])
  -- Choose strictly positive probability vector `b : D.Dom 3 → ℝ` avoiding cancellation at `o₀`
  have hc3_pos : (0 : ℝ) < (Fintype.card (D.Dom 3) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let b₀ : D.Dom 3 → ℝ := fun _ => (Fintype.card (D.Dom 3) : ℝ)⁻¹
  let b₁ : D.Dom 3 → ℝ := fun l =>
    (Fintype.card (D.Dom 3) : ℝ)⁻¹ / 2 + if l = l₀ then (1 : ℝ) / 2 else 0
  have hb₀_pos : ∀ l, 0 < b₀ l := fun _ => inv_pos.mpr hc3_pos
  have hb₀_sum : ∑ l : D.Dom 3, b₀ l = 1 := by
    dsimp only [b₀]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hc3_pos)]
  have hb₁_pos : ∀ l, 0 < b₁ l := fun l => by
    dsimp only [b₁]
    have h1 : 0 < (Fintype.card (D.Dom 3) : ℝ)⁻¹ / 2 := half_pos (inv_pos.mpr hc3_pos)
    have h2 : (0 : ℝ) ≤ if l = l₀ then 1 / 2 else 0 := by split_ifs <;> norm_num
    linarith
  have hb₁_sum : ∑ l : D.Dom 3, b₁ l = 1 := by
    dsimp only [b₁]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : (Fintype.card (D.Dom 3) : ℝ) * ((Fintype.card (D.Dom 3) : ℝ)⁻¹ / 2) = 1 / 2 := by
      have hcne : (Fintype.card (D.Dom 3) : ℝ) ≠ 0 := ne_of_gt hc3_pos
      field_simp [hcne]
    have h2 : ∑ l : D.Dom 3, (if l = l₀ then (1 : ℝ) / 2 else 0) = 1 / 2 := by
      rw [Finset.sum_eq_single l₀]
      · rw [ite_eq_left rfl]
      · intro l _ hne; rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ l₀) h
    rw [h1, h2]; norm_num
  have hb_ne : b₀ l₀ ≠ b₁ l₀ := by
    dsimp only [b₀, b₁]
    rw [ite_eq_left rfl]
    intro heq
    have h2r : (2 : ℝ) ≤ (Fintype.card (D.Dom 3) : ℝ) := by exact_mod_cast h3
    have hinv_le : (Fintype.card (D.Dom 3) : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hc3_pos (by norm_num)]; linarith
    have hinv_eq : (Fintype.card (D.Dom 3) : ℝ)⁻¹ = 1 := by linarith
    linarith
  -- Pick `b ∈ {b₀, b₁}` so that `p₁(h₀) * (K₁(h₀,l₀) - b l₀) ≠ p₂(h₀) * (K₂(h₀,l₀) - b l₀)`
  let h0a := o₀ 0
  let h0c := o₀ 1
  let h0d := o₀ 2
  have hexB : ∃ b : D.Dom 3 → ℝ,
      (∀ l, 0 < b l) ∧ (∑ l : D.Dom 3, b l = 1) ∧
      p₁ h0a h0c h0d * (K₁ h0a h0c h0d l₀ - b l₀) ≠
        p₂ h0a h0c h0d * (K₂ h0a h0c h0d l₀ - b l₀) := by
    by_cases h0eq : p₁ h0a h0c h0d * (K₁ h0a h0c h0d l₀ - b₀ l₀) =
        p₂ h0a h0c h0d * (K₂ h0a h0c h0d l₀ - b₀ l₀)
    · refine ⟨b₁, hb₁_pos, hb₁_sum, ?_⟩
      intro h1eq
      have hdiff : (p₁ h0a h0c h0d - p₂ h0a h0c h0d) * (b₁ l₀ - b₀ l₀) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hpEq | hbEq
      · have hp12 : p₁ h0a h0c h0d = p₂ h0a h0c h0d := by linarith
        rw [hp12] at h0eq
        have hpos2 : 0 < p₂ h0a h0c h0d := M₂.pos {0, 1, 2} _
        have hKeq := mul_left_cancel₀ (ne_of_gt hpos2) h0eq
        exact hK_sep (by linarith)
      · exact hb_ne (by linarith)
    · exact ⟨b₀, hb₀_pos, hb₀_sum, h0eq⟩
  obtain ⟨b, hb_pos, hb_sum, hb_sep⟩ := hexB
  -- Construct strictly positive unit-latent SEMs `N₁, N₂` with uniform roots and `K'_m = b + (1/2) p_m (K_m - b)`
  have hc0 : (0 : ℝ) < (Fintype.card (D.Dom 0) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc1 : (0 : ℝ) < (Fintype.card (D.Dom 1) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc2 : (0 : ℝ) < (Fintype.card (D.Dom 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hK_sum : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D) (a : D.Dom 0) (c : D.Dom 1) (d : D.Dom 2),
      ∑ l : D.Dom 3, M.q {3} (mkObs4T a c d l) = 1 := fun M a c d => by
    have hm := M.ancMarginal (Finset.empty_subset {3}) (by decide) (mkObs4T a c d l₀)
    rw [Finset.sdiff_empty, sumOverSet_singleton_eq, crossScope_q_empty] at hm
    rw [← hm]; apply Finset.sum_congr rfl; intro l _
    apply congrArg (M.q {3}); funext v; fin_cases v
    · exact (Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3) l _).symm
    · exact (Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3) l _).symm
    · exact (Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3) l _).symm
    · exact (Function.update_self (3 : Fin 4) l _).symm
  let mkTriSEM : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D),
      CausalModel triangleSinkGraph D := fun M =>
    { DomU := fun _ => Unit
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨()⟩
      pU := fun _ _ => 1
      pU_nonneg := fun _ _ => by norm_num
      pU_sum_one := fun _ => by simp
      pV := fun v o _ => match v with
        | ⟨0, _⟩ => (Fintype.card (D.Dom 0) : ℝ)⁻¹
        | ⟨1, _⟩ => (Fintype.card (D.Dom 1) : ℝ)⁻¹
        | ⟨2, _⟩ => (Fintype.card (D.Dom 2) : ℝ)⁻¹
        | ⟨3, _⟩ => b (o 3) + ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) *
            (M.q {3} (mkObs4T (o 0) (o 1) (o 2) (o 3)) - b (o 3))
      pV_nonneg := fun v o _ => match v with
        | ⟨0, _⟩ => inv_nonneg.mpr (Nat.cast_nonneg _)
        | ⟨1, _⟩ => inv_nonneg.mpr (Nat.cast_nonneg _)
        | ⟨2, _⟩ => inv_nonneg.mpr (Nat.cast_nonneg _)
        | ⟨3, _⟩ => by
            have hp0 : 0 < M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) := M.pos {0, 1, 2} _
            have hp1 : M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) ≤ 1 := crossScope_q_le_one M {0, 1, 2} _
            have hK0 : 0 < M.q {3} (mkObs4T (o 0) (o 1) (o 2) (o 3)) := M.pos {3} _
            have h1 : 0 < (1 - ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀)) * b (o 3) :=
              mul_pos (by linarith) (hb_pos (o 3))
            have h2 : 0 < ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) *
                M.q {3} (mkObs4T (o 0) (o 1) (o 2) (o 3)) := mul_pos (by linarith) hK0
            linarith
      pV_local := fun v o₁ o₂ _ _ hv hdir _ => match v with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
        | ⟨3, _⟩ => by
            have hv3 : o₁ 3 = o₂ 3 := hv
            have ho0 : o₁ 0 = o₂ 0 := hdir 0 (Or.inl ⟨rfl, rfl⟩)
            have ho1 : o₁ 1 = o₂ 1 := hdir 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
            have ho2 : o₁ 2 = o₂ 2 := hdir 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
            change b (o₁ 3) + _ = b (o₂ 3) + _
            rw [ho0, ho1, ho2, hv3]
      pV_sum_one := fun v o _ => match v with
        | ⟨0, _⟩ => by
            show ∑ _ : D.Dom 0, (Fintype.card (D.Dom 0) : ℝ)⁻¹ = 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hc0)]
        | ⟨1, _⟩ => by
            show ∑ _ : D.Dom 1, (Fintype.card (D.Dom 1) : ℝ)⁻¹ = 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hc1)]
        | ⟨2, _⟩ => by
            show ∑ _ : D.Dom 2, (Fintype.card (D.Dom 2) : ℝ)⁻¹ = 1
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hc2)]
        | ⟨3, _⟩ => by
            show ∑ l : D.Dom 3, (b (Function.update o 3 l 3) +
              ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (Function.update o 3 l 0)
                (Function.update o 3 l 1) (Function.update o 3 l 2) l₀) *
              (M.q {3} (mkObs4T (Function.update o 3 l 0) (Function.update o 3 l 1)
                (Function.update o 3 l 2) (Function.update o 3 l 3)) - b (Function.update o 3 l 3))) = 1
            simp_rw [Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
            rw [Finset.sum_add_distrib, hb_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
                hK_sum M (o 0) (o 1) (o 2), hb_sum, sub_self, mul_zero, add_zero] }
  let N₁ := mkTriSEM M₁
  let N₂ := mkTriSEM M₂
  have hTriPos : ∀ M, (mkTriSEM M).IsPositive := fun M =>
    isPositive_of_pos (fun _ _ => by show (0 : ℝ) < 1; norm_num) (fun v o _ => by
      fin_cases v
      · exact inv_pos.mpr hc0
      · exact inv_pos.mpr hc1
      · exact inv_pos.mpr hc2
      · change 0 < b (o 3) + ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) *
            (M.q {3} (mkObs4T (o 0) (o 1) (o 2) (o 3)) - b (o 3))
        have hp0 : 0 < M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) := M.pos {0, 1, 2} _
        have hp1 : M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) ≤ 1 := crossScope_q_le_one M {0, 1, 2} _
        have hK0 : 0 < M.q {3} (mkObs4T (o 0) (o 1) (o 2) (o 3)) := M.pos {3} _
        have h1 : 0 < (1 - ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀)) * b (o 3) :=
          mul_pos (by linarith) (hb_pos (o 3))
        have h2 : 0 < ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T (o 0) (o 1) (o 2) l₀) *
            M.q {3} (mkObs4T (o 0) (o 1) (o 2) (o 3)) := mul_pos (by linarith) hK0
        linarith)
  -- Helper evaluating `(mkTriSEM M).Q S o` as a direct product (unit latents!)
  have hTriQ : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D) (S : Finset (Fin 4)) (o : ObsAssign D),
      (mkTriSEM M).Q S o = ∏ v ∈ S, (mkTriSEM M).pV v o (fun _ => ()) := by
    intro M S o
    unfold CausalModel.Q
    rw [Finset.sum_eq_single (fun _ : Fin 3 => ())]
    · rw [Finset.prod_const_one, mul_one]
    · intro lat _ hne; exact absurd (funext fun _ => rfl) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Helper relating single-root-summed observational query of `mkTriSEM M` to `csQuery M`!
  have hTriPremEq : ∀ (X : Finset (Fin 4)) (w : Fin 4),
      Disjoint X ∅ →
      triangleSinkGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 4))) X = Finset.univ →
      (Finset.univ : Finset (Fin 4)) \ X = {w} →
      (3 : Fin 4) ∈ X →
      (∀ o, csQuery M₁ X ∅ o = csQuery M₂ X ∅ o) →
      ∀ o, N₁.QXY X ∅ o = N₂.QXY X ∅ o := by
    intro X w hDisj hAnc hSdiff h3X hEqX o
    have hMargX : ∀ o', csQuery M₁ (X.erase 3) ∅ o' = csQuery M₂ (X.erase 3) ∅ o' := fun o' => by
      have h1 := csQuery_marginalize M₁ hDisj (Finset.erase_subset 3 X) o'
      have h2 := csQuery_marginalize M₂ hDisj (Finset.erase_subset 3 X) o'
      rw [← h1, ← h2]
      exact sumOverSet_congr (fun o'' _ => hEqX o'')
    have hEvalN : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D) (hLoc : IsParentLocal M),
        (mkTriSEM M).QXY X ∅ o =
        ((Fintype.card (D.Dom 0) : ℝ)⁻¹ * (Fintype.card (D.Dom 1) : ℝ)⁻¹ * (Fintype.card (D.Dom 2) : ℝ)⁻¹) *
          ((Fintype.card (D.Dom w) : ℝ) * b (o 3) +
            ((1 : ℝ) / 2) * (csQuery M X ∅ o - b (o 3) * csQuery M (X.erase 3) ∅ o)) := by
      intro M hLoc
      rw [(mkTriSEM M).QXY_eq_sumOver_anc hDisj o, hAnc, hSdiff, ← sumOverSet_eq_sumOver,
          sumOverSet_singleton_eq]
      have hw3 : w ≠ 3 := by
        intro heq; subst heq
        have hwMem : (3 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) \ X := by rw [hSdiff]; simp
        exact (Finset.mem_sdiff.mp hwMem).2 h3X
      have hterm : ∀ x : D.Dom w,
          (mkTriSEM M).Q Finset.univ (Function.update o w x) =
          ((Fintype.card (D.Dom 0) : ℝ)⁻¹ * (Fintype.card (D.Dom 1) : ℝ)⁻¹ * (Fintype.card (D.Dom 2) : ℝ)⁻¹) *
            (b (o 3) + ((1 : ℝ) / 2) *
              (M.q Finset.univ (Function.update o w x) -
                b (o 3) * M.q {0, 1, 2} (Function.update o w x))) := by
        intro x
        rw [hTriQ M Finset.univ (Function.update o w x), Fin.prod_univ_four]
        have h3eq : Function.update o w x 3 = o 3 := Function.update_of_ne (Ne.symm hw3) x o
        have hq012 : M.q {0, 1, 2} (mkObs4T (Function.update o w x 0)
            (Function.update o w x 1) (Function.update o w x 2) l₀) =
            M.q {0, 1, 2} (Function.update o w x) :=
          triSink_local_012 hLoc rfl rfl rfl
        have hq3 : M.q {3} (mkObs4T (Function.update o w x 0)
            (Function.update o w x 1) (Function.update o w x 2) (Function.update o w x 3)) =
            M.q {3} (Function.update o w x) := by
          apply congrArg (M.q {3}); funext v; fin_cases v <;> rfl
        have hqAll : M.q Finset.univ (Function.update o w x) =
            M.q {0, 1, 2} (Function.update o w x) * M.q {3} (Function.update o w x) := by
          rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2} ∪ {3} from by decide,
              hFac3 M {0, 1, 2} (by decide)]
        change ((Fintype.card (D.Dom 0) : ℝ)⁻¹ * (Fintype.card (D.Dom 1) : ℝ)⁻¹ *
            (Fintype.card (D.Dom 2) : ℝ)⁻¹) * (b (Function.update o w x 3) + _) = _
        rw [hq012, hq3, h3eq, hqAll]; ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcs1 : ∑ x : D.Dom w, M.q Finset.univ (Function.update o w x) = csQuery M X ∅ o := by
        rw [csQuery_eq_anc M hDisj o, hAnc, hSdiff, sumOverSet_singleton_eq]
      have hcs2 : ∑ x : D.Dom w, M.q {0, 1, 2} (Function.update o w x) = csQuery M (X.erase 3) ∅ o := by
        have hancEr : triangleSinkGraph.ancIn (Finset.univ \ (∅ : Finset (Fin 4))) (X.erase 3) = X.erase 3 := by
          apply Finset.Subset.antisymm _ (triangleSinkGraph.subset_ancIn (by simp))
          intro v hv
          rcases triangleSinkGraph.mem_ancIn_iff.mp hv with ⟨y, hy, _, hp⟩
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨z, hvz, hzy⟩
          · exact (Finset.mem_inter.mp hy).1
          · have hz3 : z = 3 := by
              rcases hvz.2.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
            subst hz3
            rcases Relation.ReflTransGen.cases_head hzy with rfl | ⟨u, h3u, _⟩
            · exact absurd (Finset.mem_inter.mp hy).1 (Finset.notMem_erase 3 X)
            · rcases h3u.2.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
        rw [csQuery_eq_anc M (Disjoint.mono_left (Finset.erase_subset 3 X) hDisj) o, hancEr,
            Finset.sdiff_self, sumOverSet_empty]
        have hsub012 : X.erase 3 ⊆ {0, 1, 2} := fun v hv => by
          have hv3 : v ≠ 3 := (Finset.mem_erase.mp hv).1
          fin_cases v
          · decide
          · decide
          · decide
          · exact absurd rfl hv3
        have hsdiff012 : ({0, 1, 2} : Finset (Fin 4)) \ X.erase 3 = {w} := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          have hvw : v ∈ (Finset.univ : Finset (Fin 4)) \ X ↔ v = w := by
            rw [hSdiff, Finset.mem_singleton]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hvw
          constructor
          · rintro ⟨hv012, hnot⟩
            have hv3 : v ≠ 3 := by
              intro h; subst h; simp at hv012
            have hvX : v ∉ X := fun hx => hnot ⟨hv3, hx⟩
            exact hvw.mp hvX
          · intro hvw'
            subst v
            have hwX : w ∉ X := hvw.mpr rfl
            refine ⟨?_, fun h => hwX h.2⟩
            fin_cases w <;> first | decide | exact absurd rfl hw3
        have hanc012 : triangleSinkGraph.ancIn {0, 1, 2} (X.erase 3) = X.erase 3 := by
          apply Finset.Subset.antisymm _ (triangleSinkGraph.subset_ancIn hsub012)
          intro v hv
          rcases triangleSinkGraph.mem_ancIn_iff.mp hv with ⟨y, hy, _, hp⟩
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨z, hvz, _⟩
          · exact (Finset.mem_inter.mp hy).1
          · have hz3 : z = 3 := by rcases hvz.2.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
            subst hz3; exact absurd hvz.2.1 (by decide)
        have hm := M.ancMarginal hsub012 hanc012 o
        rw [hsdiff012, sumOverSet_singleton_eq] at hm
        exact hm
      rw [hcs1, hcs2]
    rw [hEvalN M₁ hLoc₁, hEvalN M₂ hLoc₂, hEqX o, hMargX o]
  refine ⟨N₁, N₂, hTriPos M₁, hTriPos M₂, ?_, ?_, ?_, ?_⟩
  · exact hTriPremEq {0, 1, 3} 2 (by decide) (by decide) (by decide) (by decide) hACL
  · exact hTriPremEq {1, 2, 3} 0 (by decide) (by decide) (by decide) (by decide) hCDL
  · exact hTriPremEq {2, 0, 3} 1 (by decide) (by decide) (by decide) (by decide) hDAL
  · -- Separation on target `P(C, D, L | do(A))` at `o₀`
    have hTarget : ∀ (M : CrossScopeDistrictModel triangleSinkGraph D),
        (mkTriSEM M).QXY {1, 2, 3} {0} o₀ =
          ((Fintype.card (D.Dom 1) : ℝ)⁻¹ * (Fintype.card (D.Dom 2) : ℝ)⁻¹) *
            (b l₀ + ((1 : ℝ) / 2) * M.q {0, 1, 2} (mkObs4T h0a h0c h0d l₀) *
              (M.q {3} (mkObs4T h0a h0c h0d l₀) - b l₀)) := fun M => by
      rw [(mkTriSEM M).QXY_eq_sumOver_anc (by decide : Disjoint ({1, 2, 3} : Finset (Fin 4)) {0}) o₀,
          show triangleSinkGraph.ancIn (Finset.univ \ ({0} : Finset (Fin 4))) {1, 2, 3} = {1, 2, 3} from by decide,
          Finset.sdiff_self, CausalModel.sumOver_empty, hTriQ M {1, 2, 3} o₀,
          Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
          Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
          Finset.prod_singleton]
      change (Fintype.card (D.Dom 1) : ℝ)⁻¹ * ((Fintype.card (D.Dom 2) : ℝ)⁻¹ * (b l₀ + _)) = _
      ring
    rw [hTarget M₁, hTarget M₂]
    intro heq
    have hpref : 0 < (Fintype.card (D.Dom 1) : ℝ)⁻¹ * (Fintype.card (D.Dom 2) : ℝ)⁻¹ :=
      mul_pos (inv_pos.mpr hc1) (inv_pos.mpr hc2)
    have hinner := mul_left_cancel₀ (ne_of_gt hpref) heq
    exact hb_sep (by dsimp only [p₁, p₂, K₁, K₂]; linarith)

/-- **Gate 3 All-Scope Gap A Corollary (`triangleSink_gapA`):**
On `triangleSinkGraph`, Gap A closes unconditionally for ALL disjoint `(𝒟, X_T, Y_T)`. -/
theorem triangleSink_gapA {X_T Y_T : Finset (Fin 4)} {𝒟 : Finset (Finset (Fin 4) × Finset (Fin 4))}
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T) :
    PGIdentifiable triangleSinkGraph 𝒟 X_T Y_T ↔
      CrossScopeIdentifiable triangleSinkGraph 𝒟 X_T Y_T := by
  apply upstreamHeightOne_gapA (Up := ∅) _ hd ht
  refine ⟨⟨fun _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩,
      fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩, ?_⟩
  intro a b c _ _ _ hab hbc
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [triangleSinkGraph] at hbc

/-! ### 6c. Gate 2 — Protected CHSH Pair + Sink All-Scope Closure -/

/-- Gate 2 graph (`chshSinkGraph`): upstream settings `0 = X, 1 = Z` feeding bidirected CHSH pair
`2 = A ↔ 3 = B` (`0 → 2, 1 → 3`), both feeding a common observed sink `4 = L` (`2 → 4, 3 → 4`). -/
def chshSinkGraph : SemiMarkovianGraph (Fin 5) Unit where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 4) ∨ (x = 3 ∧ y = 4)
  decDir x y := inferInstance
  uChild₁ _ := 2
  uChild₂ _ := 3
  uChild_ne _ := by decide
  acyclic v h := by
    have hlt : ∀ a b : Fin 5,
        Relation.TransGen (fun x y : Fin 5 =>
          (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 4) ∨ (x = 3 ∧ y = 4)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- **Gate 2 All-Scope Gap A Corollary (`chshSink_gapA`):**
On `chshSinkGraph` (`Up = {0, 1}`), Gap A closes unconditionally for ALL disjoint `(𝒟, X_T, Y_T)`. -/
theorem chshSink_gapA {X_T Y_T : Finset (Fin 5)} {𝒟 : Finset (Finset (Fin 5) × Finset (Fin 5))}
    (hd : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (ht : Disjoint X_T Y_T) :
    PGIdentifiable chshSinkGraph 𝒟 X_T Y_T ↔
      CrossScopeIdentifiable chshSinkGraph 𝒟 X_T Y_T := by
  apply upstreamHeightOne_gapA (Up := {0, 1}) _ hd ht
  refine ⟨⟨fun u => by cases u; exact ⟨by decide, by decide⟩, ?_⟩, ?_⟩
  · intro x y hdir hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp [chshSinkGraph] at hdir
  · intro a b c ha _ _ hab hbc
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (by decide : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5))) ha
    · exact absurd (by decide : (1 : Fin 5) ∈ ({0, 1} : Finset (Fin 5))) ha
    · simp [chshSinkGraph] at hbc
    · simp [chshSinkGraph] at hbc

end ProtectedGates

end Causality.TCErasureGapAClosures
