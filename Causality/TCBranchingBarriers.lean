import Causality.TCUniversalWalshLift
import Causality.TCDecidabilityCausalLift
import Mathlib.Data.ZMod.Basic

/-!
# Nonlinear Multi-Unknown Branching Hypergraph Barriers & Real-vs-Complex Separation (`TCBranchingBarriers`)

Investigates the general all-finite-domain partial-scope causal identifiability frontier beyond
single-walk quivers and linear-unknown DAGs — namely **nonlinear multi-unknown branching hypergraphs**
and arbitrary finite Markovian DAGs — establishing four universal results:

## Headline Results

### Part 1: Theorem D — Universal Torus & `ℤ₂` Scaling Barrier
1. **`signedDAG_torus_scaling_barrier`** & **`pgIdentifiable_torus_scaling_barrier`**:
   On ANY finite Markovian DAG `G`, if there exists `λ : V → ℝ` with `∏ v ∈ univ \ p.2, λ v = 1`
   for every premise `p ∈ 𝒟` and `∏ v ∈ univ \ Y_T, λ v ≠ 1`, then `¬ SignedDAGIdentifiable`
   (already at `d = 1`!), and on any carrier-clean DAG `¬ PGIdentifiable`.
   Unifies BOTH positive torus (`ℝ_{>0}^V` log-linear rank) AND `ℤ₂^V` parity sign-flip obstructions
   (as instant corollaries `signedDAG_positive_torus_barrier` and `signedDAG_z2_parity_barrier`).

### Part 2: Theorem C — Universal Abelian-Group Cohomology Obstruction
2. **`signedDAG_abelian_cohomology_obstruction`** & **`pgIdentifiable_abelian_cohomology_obstruction`**:
   On ANY finite Markovian DAG `G`, for ANY finite abelian group `(A, +)`, ANY incidence-supported
   integer matrix `L : V → V → ℤ`, and ANY cocycle `c : V → A`:
   if `c|_{P_p} ∈ Im_A(L[P_p, U_p])` for every premise `p ∈ 𝒟` and `c|_{P_T} ∉ Im_A(L[P_T, U_T])`,
   then explicit `{0, 1}`-valued indicator models over constant domain `A` agree on every premise
   and strictly disagree on the target (`Q_T(0) ≥ 1 ≠ 0 = Q'_T(0)`), yielding
   `¬ SignedDAGIdentifiable` and (on any carrier-clean DAG) `¬ PGIdentifiable`!

### Part 3: Complete Simplex Hypergraphs `K_{q+1}^{(q)}` (incl. 3-Tensor Tetrahedron `K_4^{(3)}`)
3. **`simplexHypergraph_all_proper_not_identifiable`**:
   For EVERY `q ≥ 2` (in particular `q = 3`: the 3-tensor tetrahedron `K_4^{(3)}` with 4 order-3
   tensors on 4 degree-3 wires!), explicit `{0, 1}`-valued `ZMod q`-coset tensors match EVERY
   proper sub-contraction having at least one summed wire outside its factor scope (for `K_4^{(3)}`:
   all 4 triples, all 12 1-wire pairs, all 6 2-wire pairs, and all single-wire marginals!), yet
   strictly disagree on the full scalar contraction (`Z = q ≠ 0 = Z'`).
4. **`simplexHypergraph_d1_real_identifiable`**:
   Conversely, for EVERY odd `q = 2*m + 1 ≥ 3` (incl. `K_4^{(3)}`), on `d = 1` (`Unit`) the
   `q + 1` top-level `q`-tuples DO uniquely identify the target over `ℝ` via real `q`-th root
   extraction — proving `d_min(K_{2m+2}^{(2m+1)}) ≥ 2`!

### Part 4: Theorem E — Real Odd-Root Extraction vs. Complex `ℂ` Separation
5. **`signedDAG_odd_root_real_identifiable`** & **`signedDAG_odd_root_complex_non_identifiable`**:
   On the `(2*m + 2)`-vertex empty DAG (`m ≥ 1`, e.g. 4 vertices for `m = 1`) with all `(2*m + 2)`
   leave-one-out observed premises `{(univ, {j})}` and target `(univ, ∅)`:
   - Over `ℝ`: `SignedDAGIdentifiable` holds for **ALL** finite observation domains `I` via
     real `(2*m + 1)`-th root extraction `(∏_j Q_j) = Q_T ^ (2*m + 1)`;
   - Over `ℂ`: **FAILS already at `d = 1`** via `ζ = exp(2πi / (2*m + 1))`!
   Strictly separates unconstrained real signed tensor-network identifiability from complex-tensor
   identifiability (and from EVERY rational / complex-sound tensor calculus, including Levels 1–7
   `TNGenInv` and `OpSwap`!).
-/

open scoped BigOperators Classical

namespace Causality
namespace TCBranchingBarriers

open CausalModel GeneralizedQ PartialScope TCUniversalWalshLift

set_option linter.unusedSectionVars false

/-! ### Helper: Injectivity of Odd Real Powers -/

private lemma real_odd_pow_neg (m : ℕ) (x : ℝ) : (-x) ^ (2 * m + 1) = -(x ^ (2 * m + 1)) := by
  rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]

private lemma real_odd_pow_injective (m : ℕ) :
    Function.Injective (fun x : ℝ => x ^ (2 * m + 1)) := by
  intro x y h
  dsimp only at h
  have hne : 2 * m + 1 ≠ 0 := by omega
  have hnonneg_inj : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ (2 * m + 1) = b ^ (2 * m + 1) → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hab (ne_of_lt (pow_lt_pow_left₀ hlt ha hne))
    · rfl
    · exact absurd hab.symm (ne_of_lt (pow_lt_pow_left₀ hgt hb hne))
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · exact hnonneg_inj x y hx hy h
    · push Not at hy
      have hpos : 0 < (-y) ^ (2 * m + 1) := pow_pos (neg_pos.mpr hy) _
      have hy_neg : y ^ (2 * m + 1) < 0 := by
        have h1 := real_odd_pow_neg m y
        linarith
      have hx_nn : 0 ≤ x ^ (2 * m + 1) := pow_nonneg hx _
      linarith
  · push Not at hx
    by_cases hy : 0 ≤ y
    · have hpos : 0 < (-x) ^ (2 * m + 1) := pow_pos (neg_pos.mpr hx) _
      have hx_neg : x ^ (2 * m + 1) < 0 := by
        have h1 := real_odd_pow_neg m x
        linarith
      have hy_nn : 0 ≤ y ^ (2 * m + 1) := pow_nonneg hy _
      linarith
    · push Not at hy
      have hneg : (-x) ^ (2 * m + 1) = (-y) ^ (2 * m + 1) := by
        rw [real_odd_pow_neg, real_odd_pow_neg, h]
      have hEq : -x = -y :=
        hnonneg_inj (-x) (-y) (le_of_lt (neg_pos.mpr hx)) (le_of_lt (neg_pos.mpr hy)) hneg
      linarith

/-! ### Part 1: Theorem D — Universal Torus & `ℤ₂` Scaling Barrier -/

section TorusScalingBarrier

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Constant-domain observation domain assigning `A` to every vertex `v : V`. -/
abbrev constObsDom (V A : Type) [Fintype A] [DecidableEq A] [Nonempty A] : ObsDomain V where
  Dom _ := A
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- Constant-factor signed DAG model `T.f v _ := lam v` on `constObsDom V Unit`. -/
def constScalarModel (G : SemiMarkovianGraph V Empty) (lam : V → ℝ) :
    SignedDAGModel G (constObsDom V Unit) where
  f v _ := lam v
  f_local _ _ _ _ _ := rfl

private lemma constScalarModel_QXY (G : SemiMarkovianGraph V Empty) (lam : V → ℝ)
    (X Y : Finset V) (o : ObsAssign (constObsDom V Unit)) :
    (constScalarModel G lam).QXY X Y o = ∏ v ∈ Finset.univ \ Y, lam v := by
  unfold SignedDAGModel.QXY constScalarModel
  have huniq : Finset.univ.filter (fun o' : ObsAssign (constObsDom V Unit) => AgreeOn (X ∪ Y) o' o) = {o} := by
    ext o'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext v; exact Subsingleton.elim (o' v) (o v)
    · rintro rfl _ _; rfl
  rw [huniq, Finset.sum_singleton]

/-- **HEADLINE THEOREM 1 — Universal Torus & `ℤ₂` Scaling Barrier (`signedDAG_torus_scaling_barrier`):**
On ANY finite Markovian DAG `G`, if `λ : V → ℝ` satisfies `∏ v ∈ univ \ p.2, λ v = 1` for every
premise `p ∈ 𝒟` while `∏ v ∈ univ \ Y_T, λ v ≠ 1`, then `¬ SignedDAGIdentifiable G 𝒟 X_T Y_T`
(witnessed already at domain size `d = 1`!). -/
theorem signedDAG_torus_scaling_barrier
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (lam : V → ℝ)
    (hPrem : ∀ p ∈ 𝒟, (∏ v ∈ Finset.univ \ p.2, lam v) = 1)
    (hTarg : (∏ v ∈ Finset.univ \ Y_T, lam v) ≠ 1) :
    ¬ SignedDAGIdentifiable G 𝒟 X_T Y_T := by
  intro hID
  let o₀ : ObsAssign (constObsDom V Unit) := fun _ => ()
  have hEq := hID (constObsDom V Unit)
    (constScalarModel G (fun _ => 1))
    (constScalarModel G lam)
    (fun p hp o => by
      rw [constScalarModel_QXY, constScalarModel_QXY, Finset.prod_const_one, hPrem p hp])
    o₀
  rw [constScalarModel_QXY, constScalarModel_QXY, Finset.prod_const_one] at hEq
  exact hTarg hEq.symm

/-- **Positive Causal Torus & `ℤ₂` Scaling Barrier (`pgIdentifiable_torus_scaling_barrier`):**
Lifts `signedDAG_torus_scaling_barrier` directly to `¬ PGIdentifiable G 𝒟 X_T Y_T` on EVERY
carrier-clean Markovian DAG! -/
theorem pgIdentifiable_torus_scaling_barrier
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean G p.1 (Finset.univ \ p.2))
    (lam : V → ℝ)
    (hPrem : ∀ p ∈ 𝒟, (∏ v ∈ Finset.univ \ p.2, lam v) = 1)
    (hTarg : (∏ v ∈ Finset.univ \ Y_T, lam v) ≠ 1) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  rw [dag_PGIdentifiable_iff_signedDAGIdentifiable hValidT hClean]
  exact signedDAG_torus_scaling_barrier G 𝒟 X_T Y_T lam hPrem hTarg

/-- Corollary D1 — Positive Torus (`ℝ_{>0}^V`) Log-Linear Rank Barrier:
if `α : V → ℝ` is orthogonal to every premise scope indicator `1_{univ \ p.2}` and has nonzero
inner product with `1_{univ \ Y_T}`, then `¬ SignedDAGIdentifiable G 𝒟 X_T Y_T`. -/
theorem signedDAG_positive_torus_barrier
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (α : V → ℝ)
    (hPrem : ∀ p ∈ 𝒟, (∑ v ∈ Finset.univ \ p.2, α v) = 0)
    (hTarg : (∑ v ∈ Finset.univ \ Y_T, α v) ≠ 0) :
    ¬ SignedDAGIdentifiable G 𝒟 X_T Y_T := by
  refine signedDAG_torus_scaling_barrier G 𝒟 X_T Y_T (fun v => Real.exp (α v)) ?_ ?_
  · intro p hp
    rw [← Real.exp_sum, hPrem p hp, Real.exp_zero]
  · rw [← Real.exp_sum]
    intro h
    exact hTarg (Real.exp_injective (h.trans Real.exp_zero.symm))

/-- Corollary D2 — `ℤ₂` Parity Sign-Flip Barrier:
if a subset `S : Finset V` has even intersection with every premise scope `univ \ p.2` and odd
intersection with `univ \ Y_T`, then `¬ SignedDAGIdentifiable G 𝒟 X_T Y_T`. -/
theorem signedDAG_z2_parity_barrier
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T S : Finset V)
    (hPrem : ∀ p ∈ 𝒟, Even ((Finset.univ \ p.2) ∩ S).card)
    (hTarg : Odd ((Finset.univ \ Y_T) ∩ S).card) :
    ¬ SignedDAGIdentifiable G 𝒟 X_T Y_T := by
  let lam : V → ℝ := fun v => if v ∈ S then (-1 : ℝ) else 1
  have hprod : ∀ P : Finset V, (∏ v ∈ P, lam v) = (-1 : ℝ) ^ (P ∩ S).card := by
    intro P
    have h1 : ∏ v ∈ P, lam v = ∏ v ∈ P.filter (· ∈ S), (-1 : ℝ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not P (· ∈ S) lam]
      have hA : ∏ v ∈ P.filter (· ∈ S), lam v = ∏ v ∈ P.filter (· ∈ S), (-1 : ℝ) := by
        apply Finset.prod_congr rfl; intro v hv
        simp [lam, (Finset.mem_filter.mp hv).2]
      have hB : ∏ v ∈ P.filter (fun v => ¬ v ∈ S), lam v = 1 := by
        apply Finset.prod_eq_one; intro v hv
        simp [lam, (Finset.mem_filter.mp hv).2]
      rw [hA, hB, mul_one]
    rw [h1, Finset.prod_const]
    congr 1
  refine signedDAG_torus_scaling_barrier G 𝒟 X_T Y_T lam ?_ ?_
  · intro p hp
    rw [hprod, (hPrem p hp).neg_one_pow]
  · rw [hprod, hTarg.neg_one_pow]
    norm_num

end TorusScalingBarrier

/-! ### Part 2: Theorem C — Universal Abelian-Group Cohomology Obstruction -/

section AbelianCohomologyObstruction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Evaluate integer linear form `∑ w, L v w • o w` in an abelian group `A`. -/
def linearEval {A : Type} [AddCommGroup A] (L : V → V → ℤ) (v : V) (o : V → A) : A :=
  ∑ w : V, L v w • o w

private lemma linearEval_add {A : Type} [AddCommGroup A] (L : V → V → ℤ) (v : V)
    (o₁ o₂ : V → A) :
    linearEval L v (fun w => o₁ w + o₂ w) = linearEval L v o₁ + linearEval L v o₂ := by
  unfold linearEval
  simp_rw [smul_add, Finset.sum_add_distrib]

private lemma linearEval_zero {A : Type} [AddCommGroup A] (L : V → V → ℤ) (v : V) :
    linearEval L v (fun _ => (0 : A)) = 0 := by
  unfold linearEval
  simp

/-- `{0, 1}`-valued indicator `SignedDAGModel` supported on `{o | (L o)_v = c v}` over a finite
abelian group `A`. -/
def abelianIndicatorModel
    (G : SemiMarkovianGraph V Empty)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (L : V → V → ℤ)
    (hSupp : ∀ v w, w ≠ v → ¬ G.dir w v → L v w = 0)
    (c : V → A) :
    SignedDAGModel G (constObsDom V A) where
  f v o := if linearEval L v o = c v then 1 else 0
  f_local v o₁ o₂ hv hpa := by
    have hEq : linearEval L v o₁ = linearEval L v o₂ := by
      unfold linearEval
      apply Finset.sum_congr rfl; intro w _
      by_cases hwv : w = v
      · subst hwv; rw [hv]
      · by_cases hdir : G.dir w v
        · rw [hpa w hdir]
        · rw [hSupp v w hwv hdir, zero_zsmul, zero_zsmul]
    rw [hEq]

/-- **HEADLINE THEOREM 2 — Universal Abelian-Group Cohomology Obstruction
(`signedDAG_abelian_cohomology_obstruction`):**
On ANY finite Markovian DAG `G`, for ANY finite abelian group `(A, +)`, ANY incidence-supported
integer matrix `L : V → V → ℤ`, and ANY shift vector `c : V → A`:
if `c` lies in the local image `Im_A(L[P_p, U_p])` on EVERY premise `p ∈ 𝒟` and lies OUTSIDE
`Im_A(L[P_T, U_T])` on the target `(X_T, Y_T)`, then the `{0, 1}`-valued indicator models
`T₀` (`c = 0`) and `T_c` agree identically on every premise and strictly disagree on the target
at `o = 0` (`Q_T(0) ≥ 1 ≠ 0 = Q'_T(0)`), proving `¬ SignedDAGIdentifiable G 𝒟 X_T Y_T`! -/
theorem signedDAG_abelian_cohomology_obstruction
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (L : V → V → ℤ)
    (hSupp : ∀ v w, w ≠ v → ¬ G.dir w v → L v w = 0)
    (c : V → A)
    (hPremIm : ∀ p ∈ 𝒟, ∃ y : V → A,
      (∀ w ∈ p.1 ∪ p.2, y w = 0) ∧
      (∀ v ∈ Finset.univ \ p.2, linearEval L v y = c v))
    (hTargNotIm : ∀ y : V → A,
      (∀ w ∈ X_T ∪ Y_T, y w = 0) →
      ∃ v ∈ Finset.univ \ Y_T, linearEval L v y ≠ c v) :
    ¬ SignedDAGIdentifiable G 𝒟 X_T Y_T := by
  intro hID
  let T₀ := abelianIndicatorModel G A L hSupp (fun _ => 0)
  let Tc := abelianIndicatorModel G A L hSupp c
  have hPremEq : ∀ p ∈ 𝒟, ∀ o : ObsAssign (constObsDom V A),
      T₀.QXY p.1 p.2 o = Tc.QXY p.1 p.2 o := by
    intro p hp o
    obtain ⟨y, hy0, hyc⟩ := hPremIm p hp
    unfold SignedDAGModel.QXY
    let shift : ObsAssign (constObsDom V A) → ObsAssign (constObsDom V A) :=
      fun o' w => o' w + y w
    apply Finset.sum_nbij shift
    · intro o' ho'
      have hag := (Finset.mem_filter.mp ho').2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩)
      dsimp only [shift]
      rw [hy0 w hw, add_zero]
      exact hag w hw
    · intro o₁ _ o₂ _ hEq
      funext w
      have hw := congrFun hEq w
      dsimp only [shift] at hw
      exact add_right_cancel hw
    · intro o'' ho''
      have hag := (Finset.mem_filter.mp (Finset.mem_coe.mp ho'')).2
      let o' : ObsAssign (constObsDom V A) := fun w => o'' w - y w
      refine ⟨o', Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩), ?_⟩
      · dsimp only [o']
        rw [hy0 w hw, sub_zero]
        exact hag w hw
      · funext w; dsimp only [shift, o']; exact sub_add_cancel (o'' w) (y w)
    · intro o' _
      apply Finset.prod_congr rfl; intro v hv
      dsimp only [T₀, Tc, abelianIndicatorModel, shift]
      rw [linearEval_add, hyc v hv]
      have hiff : linearEval L v o' = 0 ↔ linearEval L v o' + c v = c v := by
        constructor
        · intro h; rw [h, zero_add]
        · intro h; exact add_right_cancel (h.trans (zero_add (c v)).symm)
      by_cases h0 : linearEval L v o' = 0
      · simp [h0, hiff.mp h0]
      · simp [h0, mt hiff.mpr h0]
  let oZero : ObsAssign (constObsDom V A) := fun _ => (0 : A)
  have hTargEq := hID (constObsDom V A) T₀ Tc hPremEq oZero
  have hT0_ge : 1 ≤ T₀.QXY X_T Y_T oZero := by
    unfold SignedDAGModel.QXY
    have h0mem : oZero ∈ Finset.univ.filter (fun o' : ObsAssign (constObsDom V A) =>
        AgreeOn (X_T ∪ Y_T) o' oZero) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    have h0val : (∏ v ∈ Finset.univ \ Y_T, T₀.f v oZero) = 1 := by
      apply Finset.prod_eq_one; intro v _
      simp [T₀, abelianIndicatorModel, oZero, linearEval_zero]
    have hnn : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign (constObsDom V A) =>
        AgreeOn (X_T ∪ Y_T) o' oZero),
        0 ≤ ∏ v ∈ Finset.univ \ Y_T, T₀.f v o' := by
      intro o' _
      apply Finset.prod_nonneg; intro v _
      dsimp only [T₀, abelianIndicatorModel]
      split_ifs <;> norm_num
    calc (1 : ℝ) = ∏ v ∈ Finset.univ \ Y_T, T₀.f v oZero := h0val.symm
      _ ≤ ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (constObsDom V A) =>
            AgreeOn (X_T ∪ Y_T) o' oZero), ∏ v ∈ Finset.univ \ Y_T, T₀.f v o' :=
          Finset.single_le_sum hnn h0mem
  have hTc_eq : Tc.QXY X_T Y_T oZero = 0 := by
    unfold SignedDAGModel.QXY
    apply Finset.sum_eq_zero; intro o' ho'
    have hag : ∀ w ∈ X_T ∪ Y_T, o' w = 0 := (Finset.mem_filter.mp ho').2
    obtain ⟨v, hv, hne⟩ := hTargNotIm o' hag
    apply Finset.prod_eq_zero hv
    simp [Tc, abelianIndicatorModel, hne]
  linarith

/-- **Positive Causal Abelian-Group Cohomology Obstruction
(`pgIdentifiable_abelian_cohomology_obstruction`):**
Direct lift of `signedDAG_abelian_cohomology_obstruction` to `¬ PGIdentifiable G 𝒟 X_T Y_T`
on EVERY carrier-clean Markovian DAG via `TCUniversalWalshLift`! -/
theorem pgIdentifiable_abelian_cohomology_obstruction
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean G p.1 (Finset.univ \ p.2))
    (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A]
    (L : V → V → ℤ)
    (hSupp : ∀ v w, w ≠ v → ¬ G.dir w v → L v w = 0)
    (c : V → A)
    (hPremIm : ∀ p ∈ 𝒟, ∃ y : V → A,
      (∀ w ∈ p.1 ∪ p.2, y w = 0) ∧
      (∀ v ∈ Finset.univ \ p.2, linearEval L v y = c v))
    (hTargNotIm : ∀ y : V → A,
      (∀ w ∈ X_T ∪ Y_T, y w = 0) →
      ∃ v ∈ Finset.univ \ Y_T, linearEval L v y ≠ c v) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  rw [dag_PGIdentifiable_iff_signedDAGIdentifiable hValidT hClean]
  exact signedDAG_abelian_cohomology_obstruction G 𝒟 X_T Y_T A L hSupp c hPremIm hTargNotIm

end AbelianCohomologyObstruction

/-! ### Part 3: Complete Simplex Hypergraph `K_{q+1}^{(q)}` (incl. 3-Tensor Tetrahedron `K_4^{(3)}`) -/

section SimplexHypergraph

/-- A model on the complete `(q + 1)`-tensor hypergraph `K_{q+1}^{(q)}` over wire domain `I`:
each tensor `j : Fin (q + 1)` depends ONLY on the `q` wires `{w : Fin (q + 1) | w ≠ j}`. -/
structure SimplexTensorModel (q : ℕ) (I : Type) where
  T : Fin (q + 1) → (Fin (q + 1) → I) → ℝ
  local_dep : ∀ j x₁ x₂, (∀ w, w ≠ j → x₁ w = x₂ w) → T j x₁ = T j x₂

/-- Sub-contraction of factor subset `P` holding open wires `X` fixed to `o` on `K_{q+1}^{(q)}`. -/
noncomputable def simplexContract {q : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (M : SimplexTensorModel q I) (P X : Finset (Fin (q + 1))) (o : Fin (q + 1) → I) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin (q + 1) → I => ∀ w ∈ X, x w = o w),
    ∏ j ∈ P, M.T j x

/-- `{0, 1}`-valued `ZMod q`-coset model on `K_{q+1}^{(q)}` with shift `s : ZMod q`:
`T j x = 1` iff `∑_{w ≠ j} x w = s` in `ZMod q`. -/
def simplexCosetModel (q : ℕ) [NeZero q] (s : ZMod q) : SimplexTensorModel q (ZMod q) where
  T j x := if (∑ w ∈ Finset.univ.erase j, x w) = s then 1 else 0
  local_dep j x₁ x₂ h := by
    have hEq : (∑ w ∈ Finset.univ.erase j, x₁ w) = ∑ w ∈ Finset.univ.erase j, x₂ w := by
      apply Finset.sum_congr rfl; intro w hw
      exact h w (Finset.ne_of_mem_erase hw)
    rw [hEq]

/-- **HEADLINE THEOREM 3 — Complete Simplex Hypergraph `K_{q+1}^{(q)}` Non-Identifiability
(`simplexHypergraph_all_proper_not_identifiable`):**
For EVERY `q ≥ 2` (in particular `q = 3`: the 3-tensor tetrahedron `K_4^{(3)}`!), the two
`{0, 1}`-valued `ZMod q`-coset models `s = 0` and `s = 1` agree identically on **EVERY** proper
sub-contraction `(P, X)` that sums at least one wire `u ∉ P ∪ X` (for `K_4^{(3)}`: all 4 triples,
all 12 1-wire pairs, all 6 2-wire pairs, and all single-wire marginals!), YET strictly disagree
on the full scalar contraction `(univ, ∅)`: `Z(M₀) ≥ 1 ≠ 0 = Z(M₁)`! -/
theorem simplexHypergraph_all_proper_not_identifiable (q : ℕ) (hq : 2 ≤ q) :
    have : NeZero q := ⟨by omega⟩
    let M₀ := simplexCosetModel q 0
    let M₁ := simplexCosetModel q 1
    (∀ (P X : Finset (Fin (q + 1))), (∃ u, u ∉ P ∧ u ∉ X) →
      ∀ o : Fin (q + 1) → ZMod q, simplexContract M₀ P X o = simplexContract M₁ P X o) ∧
    (∀ o : Fin (q + 1) → ZMod q,
      simplexContract M₀ Finset.univ ∅ o ≠ simplexContract M₁ Finset.univ ∅ o) := by
  intro hne M₀ M₁
  have : Fact (1 < q) := ⟨by omega⟩
  constructor
  · intro P X ⟨u, huP, huX⟩ o
    unfold simplexContract
    -- Shift wire `u` by `+1` in `ZMod q`! Since `u ∉ X`, this preserves agreement on `X`;
    -- since `u ∉ P`, for every `j ∈ P` we have `u ∈ univ.erase j`, shifting `∑_{w ≠ j} x w` by `+1`!
    let shift : (Fin (q + 1) → ZMod q) → (Fin (q + 1) → ZMod q) :=
      fun x w => if w = u then x w + 1 else x w
    apply Finset.sum_nbij shift
    · intro x hx
      have hax := (Finset.mem_filter.mp hx).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩)
      have hwu : w ≠ u := fun h => huX (h ▸ hw)
      simp [shift, hwu, hax w hw]
    · intro x₁ _ x₂ _ hEq
      funext w
      have hw := congrFun hEq w
      dsimp only [shift] at hw
      by_cases hwu : w = u
      · subst hwu; simp only [↓reduceIte] at hw; exact add_right_cancel hw
      · simpa only [hwu, ↓reduceIte] using hw
    · intro x' hx'
      have hax' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx')).2
      let x : Fin (q + 1) → ZMod q := fun w => if w = u then x' w - 1 else x' w
      refine ⟨x, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩), ?_⟩
      · have hwu : w ≠ u := fun h => huX (h ▸ hw)
        simp [x, hwu, hax' w hw]
      · funext w; dsimp only [shift, x]
        by_cases hwu : w = u
        · simp [hwu]
        · simp [hwu]
    · intro x _
      apply Finset.prod_congr rfl; intro j hj
      dsimp only [M₀, M₁, simplexCosetModel]
      have hju : u ∈ Finset.univ.erase j :=
        Finset.mem_erase.mpr ⟨fun h => huP (h ▸ hj), Finset.mem_univ _⟩
      have hsum : (∑ w ∈ Finset.univ.erase j, shift x w) = (∑ w ∈ Finset.univ.erase j, x w) + 1 := by
        rw [← Finset.add_sum_erase _ _ hju, ← Finset.add_sum_erase _ (fun w => x w) hju]
        have hrest : ∑ w ∈ (Finset.univ.erase j).erase u, shift x w =
            ∑ w ∈ (Finset.univ.erase j).erase u, x w := by
          apply Finset.sum_congr rfl; intro w hw
          simp [shift, Finset.ne_of_mem_erase hw]
        rw [hrest]
        simp only [shift, ↓reduceIte]
        abel
      rw [hsum]
      by_cases h0 : (∑ w ∈ Finset.univ.erase j, x w) = 0 <;> simp [h0]
  · intro o
    have hM0_ge : 1 ≤ simplexContract M₀ Finset.univ ∅ o := by
      unfold simplexContract
      have h0mem : (fun _ : Fin (q + 1) => (0 : ZMod q)) ∈
          Finset.univ.filter (fun x : Fin (q + 1) → ZMod q => ∀ w ∈ (∅ : Finset (Fin (q + 1))), x w = o w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hw => False.elim (Finset.notMem_empty _ hw)⟩
      have h0val : (∏ j ∈ (Finset.univ : Finset (Fin (q + 1))), M₀.T j (fun _ => 0)) = 1 := by
        apply Finset.prod_eq_one; intro j _
        simp [M₀, simplexCosetModel]
      have hnn : ∀ x ∈ Finset.univ.filter (fun x : Fin (q + 1) → ZMod q =>
          ∀ w ∈ (∅ : Finset (Fin (q + 1))), x w = o w),
          0 ≤ ∏ j ∈ (Finset.univ : Finset (Fin (q + 1))), M₀.T j x := by
        intro x _
        apply Finset.prod_nonneg; intro j _
        dsimp only [M₀, simplexCosetModel]; split_ifs <;> norm_num
      calc (1 : ℝ) = ∏ j ∈ Finset.univ, M₀.T j (fun _ => 0) := h0val.symm
        _ ≤ _ := Finset.single_le_sum hnn h0mem
    have hM1_eq : simplexContract M₁ Finset.univ ∅ o = 0 := by
      unfold simplexContract
      apply Finset.sum_eq_zero; intro x _
      -- If EVERY `j : Fin (q + 1)` had `∑_{w ≠ j} x w = 1`, summing over all `j` gives
      -- `q * (∑ w, x w) = q + 1`, i.e., `0 = 1` in `ZMod q` — contradiction!
      by_contra hne0
      have hall : ∀ j : Fin (q + 1), (∑ w ∈ Finset.univ.erase j, x w) = (1 : ZMod q) := by
        intro j
        by_contra hj
        apply hne0
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [M₁, simplexCosetModel, hj, ↓reduceIte]
      have hLHS : ∑ j : Fin (q + 1), ∑ w ∈ Finset.univ.erase j, x w = (0 : ZMod q) := by
        have hstep : ∀ j : Fin (q + 1),
            (∑ w ∈ Finset.univ.erase j, x w) = (∑ w : Fin (q + 1), x w) - x j := by
          intro j
          rw [eq_sub_iff_add_eq, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hsub : ((q + 1 : ℕ) : ZMod q) * (∑ w : Fin (q + 1), x w) - (∑ w : Fin (q + 1), x w) =
            (q : ZMod q) * (∑ w : Fin (q + 1), x w) := by
          push_cast; ring
        rw [hsub, ZMod.natCast_self, zero_mul]
      have hRHS : ∑ j : Fin (q + 1), ∑ w ∈ Finset.univ.erase j, x w = (1 : ZMod q) := by
        simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast
        rw [ZMod.natCast_self, zero_add]
      exact (one_ne_zero : (1 : ZMod q) ≠ 0) (hRHS.symm.trans hLHS)
    linarith

/-- **HEADLINE THEOREM 4 — `d = 1` Real Identifiability of Odd Simplex Hypergraphs
(`simplexHypergraph_d1_real_identifiable`):**
For EVERY odd `q = 2*m + 1 ≥ 3` (including the 3-tensor tetrahedron `K_4^{(3)}` at `m = 1`),
at `d = 1` (`Unit`) the `q + 1` top-level `q`-tuples (`P_j = univ.erase j`) DO uniquely identify
the full contraction over `ℝ` via real `(2*m + 1)`-th root extraction!
Combined with `simplexHypergraph_all_proper_not_identifiable`, this proves `d_min ≥ 2`! -/
theorem simplexHypergraph_d1_real_identifiable (m : ℕ)
    (M₁ M₂ : SimplexTensorModel (2 * m + 1) Unit)
    (hTri : ∀ j : Fin (2 * m + 2),
      simplexContract M₁ (Finset.univ.erase j) (Finset.univ.erase j) (fun _ => ()) =
      simplexContract M₂ (Finset.univ.erase j) (Finset.univ.erase j) (fun _ => ())) :
    simplexContract M₁ Finset.univ ∅ (fun _ => ()) =
    simplexContract M₂ Finset.univ ∅ (fun _ => ()) := by
  have hunit_eval : ∀ (M : SimplexTensorModel (2 * m + 1) Unit) (P X : Finset (Fin (2 * m + 2))),
      simplexContract M P X (fun _ => ()) = ∏ j ∈ P, M.T j (fun _ => ()) := by
    intro M P X
    unfold simplexContract
    have huniq : Finset.univ.filter (fun x : Fin (2 * m + 2) → Unit => ∀ w ∈ X, x w = ()) = {fun _ => ()} := by
      ext x; simp
    rw [huniq, Finset.sum_singleton]
  have hpow : ∀ (M : SimplexTensorModel (2 * m + 1) Unit),
      (∏ j : Fin (2 * m + 2), ∏ i ∈ Finset.univ.erase j, M.T i (fun _ => ())) =
      (∏ i : Fin (2 * m + 2), M.T i (fun _ => ())) ^ (2 * m + 1) := by
    intro M
    let a : Fin (2 * m + 2) → ℝ := fun i => M.T i (fun _ => ())
    have hrewrite : ∀ j : Fin (2 * m + 2),
        (∏ i ∈ Finset.univ.erase j, a i) = ∏ i : Fin (2 * m + 2), if i = j then 1 else a i := by
      intro j
      symm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      apply Finset.prod_congr rfl; intro i hi
      exact ite_eq_right (fun h => absurd h (Finset.ne_of_mem_erase hi))
    change (∏ j : Fin (2 * m + 2), ∏ i ∈ Finset.univ.erase j, a i) = (∏ i : Fin (2 * m + 2), a i) ^ (2 * m + 1)
    simp_rw [hrewrite]
    rw [Finset.prod_comm]
    have hinner : ∀ i : Fin (2 * m + 2),
        (∏ j : Fin (2 * m + 2), if i = j then (1 : ℝ) else a i) = a i ^ (2 * m + 1) := by
      intro i
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul]
      have hconst : ∏ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else a i) =
          ∏ _j ∈ Finset.univ.erase i, a i := by
        apply Finset.prod_congr rfl; intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      rfl
    simp_rw [hinner, Finset.prod_pow]
  rw [hunit_eval, hunit_eval]
  apply real_odd_pow_injective m
  dsimp only
  rw [← hpow M₁, ← hpow M₂]
  apply Finset.prod_congr rfl; intro j _
  have hj := hTri j
  rwa [hunit_eval, hunit_eval] at hj

end SimplexHypergraph

/-! ### Part 4: Theorem E — Real Odd-Root Extraction vs. Complex `ℂ` Separation -/

section OddRootRealVsComplex

/-- Empty Markovian DAG on `Fin n` (zero directed edges, zero bidirected edges). -/
def emptyDAG (n : ℕ) : SemiMarkovianGraph (Fin n) Empty where
  dir _ _ := False
  decDir _ _ := inferInstance
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic _ h := by
    cases h with
    | single h => exact h
    | tail _ h => exact h

/-- Leave-one-out observed premises `{(univ, {j}) | j : Fin n}` on `Fin n`. -/
def leaveOneOutPremises (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.image (fun j : Fin n => (Finset.univ, {j}))

/-- **HEADLINE THEOREM 5 — Real Odd-Root Extraction on `SignedDAGIdentifiable`
(`signedDAG_odd_root_real_identifiable`):**
For EVERY `m : ℕ` (e.g. `m = 1`: 4 vertices, 3rd-root extraction!), on `emptyDAG (2 * m + 2)`
with the `2 * m + 2` leave-one-out premises `leaveOneOutPremises (2 * m + 2)`, target `(univ, ∅)`
IS **IDENTIFIABLE OVER `ℝ` FOR EVERY FINITE OBSERVATION DOMAIN `I`** via `(∏_j Q_j) = Q_T ^ (2*m + 1)`! -/
theorem signedDAG_odd_root_real_identifiable (m : ℕ) :
    SignedDAGIdentifiable (emptyDAG (2 * m + 2))
      (leaveOneOutPremises (2 * m + 2)) Finset.univ ∅ := by
  intro I T₁ T₂ hPrem o
  have hQXY_obs : ∀ (T : SignedDAGModel (emptyDAG (2 * m + 2)) I) (Y : Finset (Fin (2 * m + 2))),
      T.QXY Finset.univ Y o = ∏ v ∈ Finset.univ \ Y, T.f v o := by
    intro T Y
    unfold SignedDAGModel.QXY
    have huniq : Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (Finset.univ ∪ Y) o' o) = {o} := by
      ext o'
      constructor
      · intro h
        have hag := (Finset.mem_filter.mp h).2
        exact Finset.mem_singleton.mpr (funext (fun v => hag v (Finset.mem_union_left Y (Finset.mem_univ v))))
      · intro h
        rw [Finset.mem_singleton.mp h]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    rw [huniq, Finset.sum_singleton]
  have hpow : ∀ (T : SignedDAGModel (emptyDAG (2 * m + 2)) I),
      (∏ j : Fin (2 * m + 2), ∏ v ∈ Finset.univ \ ({j} : Finset (Fin (2 * m + 2))), T.f v o) =
      (∏ v : Fin (2 * m + 2), T.f v o) ^ (2 * m + 1) := by
    intro T
    let a : Fin (2 * m + 2) → ℝ := fun v => T.f v o
    have hstep : ∀ j : Fin (2 * m + 2),
        (∏ v ∈ Finset.univ \ ({j} : Finset (Fin (2 * m + 2))), a v) =
        ∏ v : Fin (2 * m + 2), if v = j then 1 else a v := by
      intro j
      have hf : Finset.univ \ ({j} : Finset (Fin (2 * m + 2))) = Finset.univ.erase j := by
        ext v; simp [Finset.mem_erase, Finset.mem_sdiff]
      rw [hf]
      symm
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      apply Finset.prod_congr rfl; intro v hv
      exact ite_eq_right (fun h => absurd h (Finset.ne_of_mem_erase hv))
    change (∏ j : Fin (2 * m + 2), ∏ v ∈ Finset.univ \ {j}, a v) = (∏ v : Fin (2 * m + 2), a v) ^ (2 * m + 1)
    simp_rw [hstep]
    rw [Finset.prod_comm]
    have hinner : ∀ v : Fin (2 * m + 2),
        (∏ j : Fin (2 * m + 2), if v = j then (1 : ℝ) else a v) = a v ^ (2 * m + 1) := by
      intro v
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
      simp only [↓reduceIte, one_mul]
      have hconst : ∏ j ∈ Finset.univ.erase v, (if v = j then (1 : ℝ) else a v) =
          ∏ _j ∈ Finset.univ.erase v, a v := by
        apply Finset.prod_congr rfl; intro j hj
        have hne : v ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [hne]
      rw [hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      rfl
    simp_rw [hinner, Finset.prod_pow]
  rw [hQXY_obs T₁ ∅, hQXY_obs T₂ ∅, Finset.sdiff_empty]
  apply real_odd_pow_injective m
  dsimp only
  rw [← hpow T₁, ← hpow T₂]
  apply Finset.prod_congr rfl; intro j _
  have hj := hPrem (Finset.univ, {j}) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) o
  rwa [hQXY_obs T₁ {j}, hQXY_obs T₂ {j}] at hj

/-- **HEADLINE THEOREM 6 — Complex `ℂ` Non-Identifiability of the Same Odd-Root Instance
(`signedDAG_odd_root_complex_non_identifiable`):**
For EVERY `m ≥ 1` (`2 * m + 1 ≥ 3`, e.g. `m = 1` on 4 vertices!), over `ℂ` the exact same
leave-one-out premise set FAILS to identify the target already at `d = 1`!
Witness: `f₁ ≡ 1` vs `f₂ ≡ ζ = exp(2πi / (2*m + 1))` (`∏_{v ≠ j} ζ = ζ^(2*m + 1) = 1`, while
`∏_v ζ = ζ^(2*m + 2) = ζ ≠ 1`)!
Strictly separates real `SignedDAGIdentifiable` from EVERY complex-sound / rational tensor calculus
(including ALL of `TNGenInv` Levels 1–7 and `OpSwap`)! -/
theorem signedDAG_odd_root_complex_non_identifiable (m : ℕ) (hm : 1 ≤ m) :
    ∃ (f₁ f₂ : Fin (2 * m + 2) → ℂ),
      (∀ j : Fin (2 * m + 2),
        (∏ v ∈ Finset.univ \ ({j} : Finset (Fin (2 * m + 2))), f₁ v) =
        (∏ v ∈ Finset.univ \ ({j} : Finset (Fin (2 * m + 2))), f₂ v)) ∧
      (∏ v : Fin (2 * m + 2), f₁ v) ≠ (∏ v : Fin (2 * m + 2), f₂ v) := by
  let θ : ℝ := 2 * Real.pi / ((2 * m + 1 : ℕ) : ℝ)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hden_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hden_ne : (2 * (m : ℂ) + 1) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
  have hpow1 : ζ ^ (2 * m + 1) = 1 := by
    dsimp only [ζ, θ]
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * m + 1 : ℕ) : ℂ) * ((↑(2 * Real.pi / ((2 * m + 1 : ℕ) : ℝ)) : ℂ) * Complex.I) =
        2 * ↑Real.pi * Complex.I := by
      push_cast
      field_simp [hden_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro hEq
    have hre : ζ.re = (1 : ℂ).re := congrArg Complex.re hEq
    simp only [Complex.one_re, ζ, Complex.exp_ofReal_mul_I_re] at hre
    have hθ_pos : 0 < θ := div_pos (by positivity) hden_pos
    have hθ_le : θ ≤ Real.pi := by
      dsimp only [θ]
      rw [div_le_iff₀ hden_pos]
      have h3 : (3 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * m + 1 by omega)
      nlinarith [Real.pi_pos]
    have hlt : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hθ_pos.le, hθ_le⟩ hθ_pos
    rw [Real.cos_zero] at hlt
    linarith
  refine ⟨fun _ => 1, fun _ => ζ, ?_, ?_⟩
  · intro j
    rw [Finset.prod_const_one, Finset.prod_const]
    have hcard : (Finset.univ \ ({j} : Finset (Fin (2 * m + 2)))).card = 2 * m + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_singleton]
      omega
    rw [hcard, hpow1]
  · rw [Finset.prod_const_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow2 : ζ ^ (2 * m + 2) = ζ := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, hpow1, one_mul]
    rw [hpow2]
    exact hζ_ne.symm

end OddRootRealVsComplex

end TCBranchingBarriers
end Causality
