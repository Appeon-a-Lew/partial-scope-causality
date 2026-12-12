import Causality.SEM
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gauge symmetries of partial-scope atoms

An atom `Q(X, Y) = P_Y(X)` is a tensor contraction of the tables `θ_w`, `w ∈ V \ Y`. A vertex `v`
that is *summed* (`v ∉ X ∪ Y`) is an internal index of the contraction; if at most one child of `v`
is a live table (`∉ Y`), the index is a bond between `θ_v` and that child, and a linear change of
basis `L` on the values of `v` (`1ᵀ L = 1ᵀ`, so normalisation is kept) can be inserted as `L⁻¹ L`.

## Main results
* `sum_filter_eq_of_fibre`: fibre-sum lemma (equal `v`-fibre sums ⇒ equal `v`-blind sums).
* `withPV`, `QXY_withPV_eq_of_slice` (**slice lemma**): replace tables of `v` and of children of `v`;
  if the `v`-fibre sum of the product of the live slice tables is unchanged, every atom summing `v`
  is unchanged.
* `gaugeModel` (the mediator gauge `θ_v ↦ L θ_v`, `θ_c ↦ θ_c L⁻¹` on every child `c`), and
  `gauge_QXY_eq` (**gauge lemma**): every atom with `v` summed and at most one child of `v` in
  `V \ Y` is gauge invariant (`SummedOnce`). Both cases: no live child (uses `1ᵀ L = 1ᵀ`) and one
  live child (contragredient cancellation). `gauge_QXY_eq_of_notReads`: atoms reading neither `θ_v`
  nor a child table. The hypothesis "at most one live child" is sharp: with two live children the
  contraction `∑_x (Lθ_v)(x) (θ_{c₁}L⁻¹)(x) (θ_{c₂}L⁻¹)(x)` changes for non-permutation `L`
  (`research/q5_gauge/check_basic.py`).
* `perturbModel`, `perturb_QXY_eq` (**kernel-perturbation lemma**): a local zero-sum shift `δ` of
  one table `θ_r` with `r` summed, lying in the kernel of the joint table of the live children of
  `r`, leaves the atom unchanged. `reweightModel`, `reweight_QXY_eq_of_kernel` (**root
  reweighting** `P(r) ↦ P(r) + λ`, `λ` in the kernel of the CPT of the one live child).
* `not_PGIdentifiable_of_gauge`, `not_PGIdentifiable_of_perturb`: a gauge (resp. kernel shift) that
  gives a positive model, fixes every input (by the lemmas, or by explicit point-specific
  "moment" equalities) and moves the target refutes `PGIdentifiable`.
  `gauge_target_not_summedOnce`: the target of such a witness never sums `v` with one live child.
Composite gauges (several vertices) are obtained by iterating `gaugeModel`: all statements are for
an arbitrary base model.
-/

open scoped BigOperators

namespace Causality
namespace TCGauge

open CausalModel

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: summing out one coordinate -/

section FibreSum

variable {D : ObsDomain V}

omit [Fintype V] in
lemma piSplit_symm_eq_update (v : V) (y y' : D.Dom v) (r : ∀ j : {j // j ≠ v}, D.Dom j) :
    (Equiv.piSplitAt v D.Dom).symm (y, r) =
      Function.update ((Equiv.piSplitAt v D.Dom).symm (y', r)) v y := by
  funext j
  by_cases h : j = v
  · subst h; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, h]

/-- A filtered sum over assignments, for a filter that ignores `v`, is a sum over the other
coordinates of the full `v`-fibre sums. -/
lemma sum_filter_eq_fibre (v : V) (p : ObsAssign D → Prop) [DecidablePred p]
    (hp : ∀ (o : ObsAssign D) (y : D.Dom v), p (Function.update o v y) ↔ p o)
    (F : ObsAssign D → ℝ) :
    ∑ o ∈ Finset.univ.filter p, F o =
      ∑ r : (∀ j : {j // j ≠ v}, D.Dom j),
        (if p ((Equiv.piSplitAt v D.Dom).symm (Classical.arbitrary _, r)) then
          ∑ y : D.Dom v, F (Function.update
            ((Equiv.piSplitAt v D.Dom).symm (Classical.arbitrary _, r)) v y) else 0) := by
  rw [Finset.sum_filter]
  rw [← (Equiv.piSplitAt v D.Dom).symm.sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  set o₀ := (Equiv.piSplitAt v D.Dom).symm (Classical.arbitrary (D.Dom v), r)
  have hrw : ∀ y : D.Dom v, (Equiv.piSplitAt v D.Dom).symm (y, r) = Function.update o₀ v y :=
    fun y => piSplit_symm_eq_update v y _ r
  simp_rw [hrw, hp]
  split_ifs <;> simp

/-- **Fibre-sum lemma.** If `F` and `F'` have the same `v`-fibre sums everywhere, their sums over
any `v`-blind filter agree. -/
lemma sum_filter_eq_of_fibre (v : V) (p : ObsAssign D → Prop) [DecidablePred p]
    (hp : ∀ (o : ObsAssign D) (y : D.Dom v), p (Function.update o v y) ↔ p o)
    (F F' : ObsAssign D → ℝ)
    (h : ∀ o, ∑ y : D.Dom v, F' (Function.update o v y) = ∑ y : D.Dom v, F (Function.update o v y)) :
    ∑ o ∈ Finset.univ.filter p, F' o = ∑ o ∈ Finset.univ.filter p, F o := by
  rw [sum_filter_eq_fibre v p hp F, sum_filter_eq_fibre v p hp F']
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [h]

end FibreSum


/-! ### Part 2: models with replaced tables, and the slice lemma -/

section Slice

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

lemma not_dir_self (G : SemiMarkovianGraph V U) (v : V) : ¬ G.dir v v :=
  fun h => G.acyclic v (Relation.TransGen.single h)

/-- The model `M` with its observed tables replaced by `p` (same latent part). -/
def withPV (M : CausalModel G D) (p : V → ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (hnn : ∀ v obs lat, 0 ≤ p v obs lat)
    (hloc : ∀ v obs₁ obs₂ lat₁ lat₂, obs₁ v = obs₂ v → (∀ w, G.dir w v → obs₁ w = obs₂ w) →
      (∀ u, G.uHasChild u v → lat₁ u = lat₂ u) → p v obs₁ lat₁ = p v obs₂ lat₂)
    (hsum : ∀ v obs lat, ∑ val : D.Dom v, p v (Function.update obs v val) lat = 1) :
    CausalModel G D where
  DomU := M.DomU
  finU := M.finU
  decU := M.decU
  nonemptyU := M.nonemptyU
  pU := M.pU
  pU_nonneg := M.pU_nonneg
  pU_sum_one := M.pU_sum_one
  pV := p
  pV_nonneg := hnn
  pV_local := hloc
  pV_sum_one := hsum

/-- A table of a vertex `w ≠ v` that is not a child of `v` ignores the value of `v`. -/
lemma pV_update_of_not_child (M : CausalModel G D) {v w : V} (hw : w ≠ v) (hd : ¬ G.dir v w)
    (o : ObsAssign D) (y : D.Dom v) (lat : ∀ u, M.DomU u) :
    M.pV w (Function.update o v y) lat = M.pV w o lat := by
  apply M.pV_local w _ _ lat lat
  · simp [Function.update_of_ne hw]
  · intro u hu
    have : u ≠ v := fun h => hd (h ▸ hu)
    simp [Function.update_of_ne this]
  · intro _ _; rfl

/-- The `v`-fibre sum of a c-factor integrand, with the tables off the `v`-slice
`K = {v} ∪ ch(v)` equal to those of `M`, factorises through the slice. -/
lemma fibre_Q_expand (M : CausalModel G D) (q : V → ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (S : Finset V) (v : V)
    (hq : ∀ w ∈ S, ¬ (w = v ∨ G.dir v w) → q w = M.pV w) (o : ObsAssign D) :
    ∑ y : D.Dom v, ∑ lat : (∀ u, M.DomU u),
        (∏ w ∈ S, q w (Function.update o v y) lat) * ∏ u : U, M.pU u (lat u) =
      ∑ lat : (∀ u, M.DomU u),
        ((∏ w ∈ S.filter (fun w => ¬ (w = v ∨ G.dir v w)), M.pV w o lat) *
          ∏ u : U, M.pU u (lat u)) *
        ∑ y : D.Dom v, ∏ w ∈ S.filter (fun w => w = v ∨ G.dir v w), q w (Function.update o v y) lat := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun lat _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun w => w = v ∨ G.dir v w)]
  have hrest : ∏ w ∈ S.filter (fun w => ¬ (w = v ∨ G.dir v w)), q w (Function.update o v y) lat =
      ∏ w ∈ S.filter (fun w => ¬ (w = v ∨ G.dir v w)), M.pV w o lat := by
    refine Finset.prod_congr rfl (fun w hw => ?_)
    obtain ⟨hwS, hwn⟩ := Finset.mem_filter.mp hw
    rw [hq w hwS hwn]
    exact pV_update_of_not_child M (fun h => hwn (Or.inl h)) (fun h => hwn (Or.inr h)) o y lat
  rw [hrest]; ring

/-- **Slice lemma.** Replace the tables of `M` by `p`, changing (inside `S = V \ Y`) only the tables
of `v` and of children of `v`. If `v` is summed in the atom `Q(X, Y)` (`v ∉ X ∪ Y`) and, at every
context and latent value, the `v`-fibre sum of the product of the slice tables `{v} ∪ ch(v)` in `S`
is unchanged, then the atom is unchanged. -/
theorem QXY_withPV_eq_of_slice (M : CausalModel G D) (p : V → ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (hnn) (hloc) (hsum) (X Y : Finset V) (v : V) (hvX : v ∉ X) (hvY : v ∉ Y)
    (hsame : ∀ w, w ∉ Y → ¬ (w = v ∨ G.dir v w) → p w = M.pV w)
    (hslice : ∀ (o : ObsAssign D) (lat : ∀ u, M.DomU u),
      ∑ y : D.Dom v, ∏ w ∈ (Finset.univ \ Y).filter (fun w => w = v ∨ G.dir v w),
          p w (Function.update o v y) lat =
        ∑ y : D.Dom v, ∏ w ∈ (Finset.univ \ Y).filter (fun w => w = v ∨ G.dir v w),
          M.pV w (Function.update o v y) lat) :
    ∀ obs, (withPV M p hnn hloc hsum).QXY X Y obs = M.QXY X Y obs := by
  intro obs
  unfold CausalModel.QXY
  apply sum_filter_eq_of_fibre v
  · intro o y
    unfold AgreeOn
    constructor
    · intro h w hw
      have hwv : w ≠ v := fun e => by
        subst e; exact (Finset.mem_union.mp hw).elim hvX hvY
      simpa [Function.update_of_ne hwv] using h w hw
    · intro h w hw
      have hwv : w ≠ v := fun e => by
        subst e; exact (Finset.mem_union.mp hw).elim hvX hvY
      simpa [Function.update_of_ne hwv] using h w hw
  · intro o
    have e1 := fibre_Q_expand M p (Finset.univ \ Y) v
      (fun w hw hn => hsame w (Finset.mem_sdiff.mp hw).2 hn) o
    have e2 := fibre_Q_expand M M.pV (Finset.univ \ Y) v (fun _ _ _ => rfl) o
    show ∑ y : D.Dom v, ∑ lat : (∀ u, M.DomU u),
        (∏ w ∈ Finset.univ \ Y, p w (Function.update o v y) lat) * ∏ u : U, M.pU u (lat u) = _
    unfold CausalModel.Q
    rw [e1, e2]
    refine Finset.sum_congr rfl (fun lat _ => ?_)
    rw [hslice o lat]

end Slice

/-! ### Part 3: the mediator gauge -/

section Gauge

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- The gauged tables: `θ_v ↦ L θ_v` on the value axis of `v`, and `θ_c ↦ θ_c L⁻¹` on the `v`-axis
of every child `c` of `v` (`Linv` plays the role of `L⁻¹`); all other tables unchanged. -/
noncomputable def gaugePV (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ) :
    V → ObsAssign D → (∀ u, M.DomU u) → ℝ := fun w obs lat =>
  if w = v then ∑ z : D.Dom v, L (obs v) z * M.pV v (Function.update obs v z) lat
  else if G.dir v w then ∑ x : D.Dom v, M.pV w (Function.update obs v x) lat * Linv x (obs v)
  else M.pV w obs lat

lemma gaugePV_self (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ)
    (obs : ObsAssign D) (lat : ∀ u, M.DomU u) :
    gaugePV M v L Linv v obs lat = ∑ z : D.Dom v, L (obs v) z * M.pV v (Function.update obs v z) lat := by
  simp [gaugePV]

lemma gaugePV_child (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ) {w : V}
    (hw : G.dir v w) (obs : ObsAssign D) (lat : ∀ u, M.DomU u) :
    gaugePV M v L Linv w obs lat =
      ∑ x : D.Dom v, M.pV w (Function.update obs v x) lat * Linv x (obs v) := by
  have hne : w ≠ v := fun h => not_dir_self G v (h ▸ hw)
  simp [gaugePV, hne, hw]

lemma gaugePV_other (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ) {w : V}
    (hw : ¬ (w = v ∨ G.dir v w)) : gaugePV M v L Linv w = M.pV w := by
  funext obs lat
  simp only [not_or] at hw
  simp [gaugePV, hw.1, hw.2]

/-- Column sums of `L⁻¹` are one when those of `L` are. -/
lemma colsum_inv {n : Type} [Fintype n] [DecidableEq n] (L Linv : Matrix n n ℝ)
    (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1) : ∀ z, ∑ x, Linv x z = 1 := by
  have hinv' : L * Linv = 1 := mul_eq_one_comm.mp hinv
  intro z
  have : ∑ x, Linv x z = ∑ x, (∑ y, L y x) * Linv x z := by
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [hL x, one_mul]
  rw [this]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h2 : ∀ y, ∑ x, L y x * Linv x z = (1 : Matrix n n ℝ) y z := by
    intro y; rw [← hinv']; simp [Matrix.mul_apply]
  simp_rw [h2]
  simp [Matrix.one_apply]

lemma gaugePV_local (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ) :
    ∀ w obs₁ obs₂ lat₁ lat₂, obs₁ w = obs₂ w → (∀ u, G.dir u w → obs₁ u = obs₂ u) →
      (∀ u, G.uHasChild u w → lat₁ u = lat₂ u) →
      gaugePV M v L Linv w obs₁ lat₁ = gaugePV M v L Linv w obs₂ lat₂ := by
  intro w obs₁ obs₂ lat₁ lat₂ h0 hpa hlat
  by_cases hwv : w = v
  · subst hwv
    rw [gaugePV_self, gaugePV_self, h0]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    congr 1
    apply M.pV_local w _ _ _ _ (by simp) _ hlat
    intro u hu
    have : u ≠ w := fun h => not_dir_self G w (h ▸ hu)
    simp [Function.update_of_ne this, hpa u hu]
  · by_cases hd : G.dir v w
    · rw [gaugePV_child M v L Linv hd, gaugePV_child M v L Linv hd, hpa v hd]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      apply M.pV_local w _ _ _ _ (by simp [Function.update_of_ne hwv, h0]) _ hlat
      intro u hu
      by_cases huv : u = v
      · subst huv; simp
      · simp [Function.update_of_ne huv, hpa u hu]
    · have ho : ¬ (w = v ∨ G.dir v w) := by simp [hwv, hd]
      rw [gaugePV_other M v L Linv ho]
      exact M.pV_local w _ _ _ _ h0 hpa hlat

lemma gaugePV_sum_one (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ)
    (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1) :
    ∀ w obs lat, ∑ val : D.Dom w, gaugePV M v L Linv w (Function.update obs w val) lat = 1 := by
  intro w obs lat
  by_cases hwv : w = v
  · subst hwv
    simp_rw [gaugePV_self, Function.update_self, Function.update_idem]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hL, one_mul]
    exact M.pV_sum_one w obs lat
  · by_cases hd : G.dir v w
    · simp_rw [gaugePV_child M v L Linv hd]
      have hvw : v ≠ w := fun h => hwv h.symm
      have hupd : ∀ val : D.Dom w, ∑ x : D.Dom v, M.pV w (Function.update
          (Function.update obs w val) v x) lat * Linv x ((Function.update obs w val) v) =
          ∑ x : D.Dom v, M.pV w (Function.update (Function.update obs w val) v x) lat *
            Linv x (obs v) := by
        intro val
        rw [Function.update_of_ne hvw]
      rw [Finset.sum_congr rfl (fun val _ => hupd val)]
      rw [Finset.sum_comm]
      have : ∀ x : D.Dom v, ∑ val : D.Dom w,
          M.pV w (Function.update (Function.update obs w val) v x) lat * Linv x (obs v) =
            Linv x (obs v) := by
        intro x
        have e : ∀ val : D.Dom w, Function.update (Function.update obs w val) v x =
            Function.update (Function.update obs v x) w val :=
          fun val => Function.update_comm hwv val x obs
        simp only [e]
        rw [← Finset.sum_mul, M.pV_sum_one w (Function.update obs v x) lat, one_mul]
      simp_rw [this]
      exact colsum_inv L Linv hL hinv (obs v)
    · have ho : ¬ (w = v ∨ G.dir v w) := by simp [hwv, hd]
      rw [gaugePV_other M v L Linv ho]
      exact M.pV_sum_one w obs lat

/-- **The gauged model.** `L` has unit column sums (`1ᵀ L = 1ᵀ`), `Linv * L = 1`, and the gauged
tables are nonnegative (e.g. near the identity at a positive model). -/
noncomputable def gaugeModel (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ)
    (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1)
    (hnn : ∀ w obs lat, 0 ≤ gaugePV M v L Linv w obs lat) : CausalModel G D :=
  withPV M (gaugePV M v L Linv) hnn (gaugePV_local M v L Linv) (gaugePV_sum_one M v L Linv hL hinv)

/-- `v` is summed in the input `(X, Y)` and at most one child of `v` is not intervened. -/
def SummedOnce (G : SemiMarkovianGraph V U) (v : V) (p : Finset V × Finset V) : Prop :=
  v ∉ p.1 ∧ v ∉ p.2 ∧ ∀ c₁ c₂, G.dir v c₁ → G.dir v c₂ → c₁ ∉ p.2 → c₂ ∉ p.2 → c₁ = c₂

/-- **Gauge lemma.** If `v` is summed in `Q(X, Y)` and at most one child of `v` lies in `V \ Y`,
the gauged model has the same atom. Both cases are covered: no child of `v` in `V \ Y` (this uses
`1ᵀ L = 1ᵀ`), and exactly one child `c` (the contragredient factors cancel, `L⁻¹ L = 1`). -/
theorem gauge_QXY_eq (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ)
    (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1)
    (hnn : ∀ w obs lat, 0 ≤ gaugePV M v L Linv w obs lat) (X Y : Finset V)
    (hS : SummedOnce G v (X, Y)) :
    ∀ obs, (gaugeModel M v L Linv hL hinv hnn).QXY X Y obs = M.QXY X Y obs := by
  obtain ⟨hvX, hvY, hch⟩ := hS
  apply QXY_withPV_eq_of_slice M _ _ _ _ X Y v hvX hvY
  · intro w _ hw; exact gaugePV_other M v L Linv hw
  · intro o lat
    by_cases hc : ∃ c, G.dir v c ∧ c ∉ Y
    · obtain ⟨c, hvc, hcY⟩ := hc
      have hcv : c ≠ v := fun h => not_dir_self G v (h ▸ hvc)
      have hK : (Finset.univ \ Y).filter (fun w => w = v ∨ G.dir v w) = {v, c} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hwY, hw | hw⟩
          · exact Or.inl hw
          · exact Or.inr (hch w c hw hvc hwY hcY)
        · rintro (hw | hw)
          · subst hw; exact ⟨hvY, Or.inl rfl⟩
          · subst hw; exact ⟨hcY, Or.inr hvc⟩
      rw [hK]
      simp only [Finset.prod_pair (Ne.symm hcv)]
      simp_rw [gaugePV_self, gaugePV_child M v L Linv hvc, Function.update_self,
        Function.update_idem]
      -- ∑_y (∑_z L y z P z) (∑_x Q x Linv x y) = ∑_z P z Q z
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_comm]
      have key : ∀ x : D.Dom v, ∑ y : D.Dom v,
          L y z * M.pV v (Function.update o v z) lat *
            (M.pV c (Function.update o v x) lat * Linv x y) =
          M.pV v (Function.update o v z) lat * M.pV c (Function.update o v x) lat *
            (if x = z then 1 else 0) := by
        intro x
        have : (∑ y : D.Dom v, Linv x y * L y z) = (if x = z then 1 else 0) := by
          have h1 := congrFun (congrFun hinv x) z
          simpa [Matrix.mul_apply, Matrix.one_apply] using h1
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_); ring
      simp_rw [key]
      simp
    · push Not at hc
      have hK : (Finset.univ \ Y).filter (fun w => w = v ∨ G.dir v w) = {v} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hwY, hw | hw⟩
          · exact hw
          · exact absurd (hc w hw) hwY
        · rintro rfl; exact ⟨hvY, Or.inl rfl⟩
      rw [hK]
      simp only [Finset.prod_singleton]
      simp_rw [gaugePV_self, Function.update_self, Function.update_idem]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hL, one_mul]

/-- Atoms that read neither `θ_v` nor any child table are trivially gauge invariant. -/
theorem gauge_QXY_eq_of_notReads (M : CausalModel G D) (v : V) (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ)
    (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1)
    (hnn : ∀ w obs lat, 0 ≤ gaugePV M v L Linv w obs lat) (X Y : Finset V)
    (hvY : v ∈ Y) (hchY : ∀ c, G.dir v c → c ∈ Y) :
    ∀ obs, (gaugeModel M v L Linv hL hinv hnn).QXY X Y obs = M.QXY X Y obs := by
  intro obs
  unfold CausalModel.QXY
  refine Finset.sum_congr rfl (fun o _ => ?_)
  show ∑ lat : (∀ u, M.DomU u), (∏ w ∈ Finset.univ \ Y, gaugePV M v L Linv w o lat) * _ = _
  unfold CausalModel.Q
  refine Finset.sum_congr rfl (fun lat _ => ?_)
  congr 1
  refine Finset.prod_congr rfl (fun w hw => ?_)
  have hwY : w ∉ Y := (Finset.mem_sdiff.mp hw).2
  have ho : ¬ (w = v ∨ G.dir v w) := by
    rintro (h | h)
    · exact hwY (h ▸ hvY)
    · exact hwY (hchY w h)
  rw [gaugePV_other M v L Linv ho]

end Gauge

/-! ### Part 4: kernel perturbations and root reweighting -/

section Reweight

variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-- The table of `r` shifted by `δ`; all other tables unchanged. -/
noncomputable def perturbPV (M : CausalModel G D) (r : V) (δ : ObsAssign D → (∀ u, M.DomU u) → ℝ) :
    V → ObsAssign D → (∀ u, M.DomU u) → ℝ := fun w obs lat =>
  if w = r then M.pV r obs lat + δ obs lat else M.pV w obs lat

lemma perturbPV_local (M : CausalModel G D) (r : V) (δ : ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (hδ : ∀ obs₁ obs₂ lat₁ lat₂, obs₁ r = obs₂ r → (∀ u, G.dir u r → obs₁ u = obs₂ u) →
      (∀ u, G.uHasChild u r → lat₁ u = lat₂ u) → δ obs₁ lat₁ = δ obs₂ lat₂) :
    ∀ w obs₁ obs₂ lat₁ lat₂, obs₁ w = obs₂ w → (∀ u, G.dir u w → obs₁ u = obs₂ u) →
      (∀ u, G.uHasChild u w → lat₁ u = lat₂ u) →
      perturbPV M r δ w obs₁ lat₁ = perturbPV M r δ w obs₂ lat₂ := by
  intro w obs₁ obs₂ lat₁ lat₂ h0 hpa hlat
  unfold perturbPV
  by_cases hw : w = r
  · subst hw
    simp only [ite_true]
    rw [M.pV_local w _ _ _ _ h0 hpa hlat, hδ _ _ _ _ h0 hpa hlat]
  · simp only [hw, ite_false]
    exact M.pV_local w _ _ _ _ h0 hpa hlat

lemma perturbPV_sum_one (M : CausalModel G D) (r : V) (δ : ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (hδ : ∀ obs lat, ∑ val : D.Dom r, δ (Function.update obs r val) lat = 0) :
    ∀ w obs lat, ∑ val : D.Dom w, perturbPV M r δ w (Function.update obs w val) lat = 1 := by
  intro w obs lat
  unfold perturbPV
  by_cases hw : w = r
  · subst hw
    simp only [ite_true]
    rw [Finset.sum_add_distrib, M.pV_sum_one, hδ, add_zero]
  · simp only [hw, ite_false]
    exact M.pV_sum_one w obs lat

/-- The model with the table of `r` shifted by a local, zero-sum `δ` (nonnegativity assumed). -/
noncomputable def perturbModel (M : CausalModel G D) (r : V) (δ : ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (hδl : ∀ obs₁ obs₂ lat₁ lat₂, obs₁ r = obs₂ r → (∀ u, G.dir u r → obs₁ u = obs₂ u) →
      (∀ u, G.uHasChild u r → lat₁ u = lat₂ u) → δ obs₁ lat₁ = δ obs₂ lat₂)
    (hδs : ∀ obs lat, ∑ val : D.Dom r, δ (Function.update obs r val) lat = 0)
    (hnn : ∀ w obs lat, 0 ≤ perturbPV M r δ w obs lat) : CausalModel G D :=
  withPV M (perturbPV M r δ) hnn (perturbPV_local M r δ hδl) (perturbPV_sum_one M r δ hδs)

/-- **Kernel-perturbation lemma.** If `r` is summed in `Q(X, Y)` and the shift `δ` of `θ_r` lies,
at every context, in the kernel of the joint table of the children of `r` that lie in `V \ Y`
(`∑_y δ(y) ∏_{c} θ_c(· | y) = 0`), the atom is unchanged. -/
theorem perturb_QXY_eq (M : CausalModel G D) (r : V) (δ : ObsAssign D → (∀ u, M.DomU u) → ℝ)
    (hδl) (hδs) (hnn) (X Y : Finset V) (hrX : r ∉ X) (hrY : r ∉ Y)
    (hker : ∀ (o : ObsAssign D) (lat : ∀ u, M.DomU u),
      ∑ y : D.Dom r, δ (Function.update o r y) lat *
        ∏ c ∈ (Finset.univ \ Y).filter (fun c => G.dir r c), M.pV c (Function.update o r y) lat = 0) :
    ∀ obs, (perturbModel M r δ hδl hδs hnn).QXY X Y obs = M.QXY X Y obs := by
  apply QXY_withPV_eq_of_slice M _ _ _ _ X Y r hrX hrY
  · intro w _ hw
    have : w ≠ r := fun h => hw (Or.inl h)
    funext obs lat; simp [perturbPV, this]
  · intro o lat
    have hnot : r ∉ (Finset.univ \ Y).filter (fun c => G.dir r c) := by
      simp [not_dir_self G r]
    have hK : (Finset.univ \ Y).filter (fun w => w = r ∨ G.dir r w) =
        insert r ((Finset.univ \ Y).filter (fun c => G.dir r c)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hwY, hw | hw⟩
        · exact Or.inl hw
        · exact Or.inr ⟨hwY, hw⟩
      · rintro (hw | ⟨hwY, hw⟩)
        · subst hw; exact ⟨hrY, Or.inl rfl⟩
        · exact ⟨hwY, Or.inr hw⟩
    rw [hK]
    simp only [Finset.prod_insert hnot]
    have hc : ∀ y : D.Dom r, ∏ c ∈ (Finset.univ \ Y).filter (fun c => G.dir r c),
        perturbPV M r δ c (Function.update o r y) lat =
        ∏ c ∈ (Finset.univ \ Y).filter (fun c => G.dir r c), M.pV c (Function.update o r y) lat := by
      intro y
      refine Finset.prod_congr rfl (fun c hc => ?_)
      have : c ≠ r := fun h => hnot (h ▸ hc)
      simp [perturbPV, this]
    simp only [hc]
    simp only [perturbPV, ite_true, add_mul, Finset.sum_add_distrib, hker o lat, add_zero]

/-- **Root reweighting** `P(r) ↦ P(r) + λ` (here for any vertex `r`; the shift depends on the value
of `r` only), `∑ λ = 0`. -/
noncomputable def reweightModel (M : CausalModel G D) (r : V) (lam : D.Dom r → ℝ)
    (hs : ∑ y, lam y = 0)
    (hnn : ∀ w obs lat, 0 ≤ perturbPV M r (fun obs _ => lam (obs r)) w obs lat) : CausalModel G D :=
  perturbModel M r (fun obs _ => lam (obs r)) (fun _ _ _ _ h0 _ _ => by simp [h0])
    (fun obs _ => by simpa using hs) hnn

/-- **Root-reweighting lemma, one child.** If `r` is summed in `Q(X, Y)`, at most the child `c` of
`r` lies in `V \ Y`, and `λ` is in the kernel of the CPT of `c` viewed as a map from the values of
`r` (`∑_y λ(y) θ_c(· | r = y, ·) = 0`), the atom is unchanged. -/
theorem reweight_QXY_eq_of_kernel (M : CausalModel G D) (r : V) (lam : D.Dom r → ℝ)
    (hs : ∑ y, lam y = 0) (hnn) (X Y : Finset V) (hrX : r ∉ X) (hrY : r ∉ Y) (c : V)
    (hch : ∀ w, G.dir r w → w ∉ Y → w = c)
    (hker : ∀ (o : ObsAssign D) (lat : ∀ u, M.DomU u),
      ∑ y : D.Dom r, lam y * M.pV c (Function.update o r y) lat = 0) :
    ∀ obs, (reweightModel M r lam hs hnn).QXY X Y obs = M.QXY X Y obs := by
  apply perturb_QXY_eq M r _ _ _ hnn X Y hrX hrY
  intro o lat
  by_cases hc : G.dir r c ∧ c ∉ Y
  · have hK : (Finset.univ \ Y).filter (fun w => G.dir r w) = {c} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hwY, hw⟩; exact hch w hw hwY
      · rintro rfl; exact ⟨hc.2, hc.1⟩
    rw [hK]
    simpa using hker o lat
  · have hK : (Finset.univ \ Y).filter (fun w => G.dir r w) = ∅ := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hwY hw
      have := hch w hw hwY
      subst this
      exact hc ⟨hw, hwY⟩
    rw [hK]
    simpa using hs

end Reweight

/-! ### Part 5: non-identifiability from a gauge element -/

section NonID

variable {G : SemiMarkovianGraph V U}

/-- **Gauge criterion for non-identifiability.** At a positive model `M`, let a mediator gauge
`(v, L)` give a positive model. Every input is fixed either by the gauge lemma (`v` summed with at most
one live child), or because it reads neither `θ_v` nor a child table, or by an explicit
("moment-matching") equality. If the target moves, it is not identifiable. -/
theorem not_PGIdentifiable_of_gauge (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    {D : ObsDomain V} (M : CausalModel G D) (hM : M.IsPositive) (v : V)
    (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ) (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1)
    (hnn : ∀ w obs lat, 0 ≤ gaugePV M v L Linv w obs lat)
    (hpos : (gaugeModel M v L Linv hL hinv hnn).IsPositive)
    (hin : ∀ p ∈ 𝒟, SummedOnce G v p ∨ (v ∈ p.2 ∧ ∀ c, G.dir v c → c ∈ p.2) ∨
      ∀ obs, (gaugeModel M v L Linv hL hinv hnn).QXY p.1 p.2 obs = M.QXY p.1 p.2 obs)
    (hT : ∃ obs, (gaugeModel M v L Linv hL hinv hnn).QXY X Y obs ≠ M.QXY X Y obs) :
    ¬ PGIdentifiable G 𝒟 X Y := by
  intro hid
  obtain ⟨obs, hne⟩ := hT
  apply hne
  refine hid D _ M hpos hM (fun p hp o => ?_) obs
  rcases hin p hp with h | ⟨h1, h2⟩ | h
  · exact gauge_QXY_eq M v L Linv hL hinv hnn p.1 p.2 h o
  · exact gauge_QXY_eq_of_notReads M v L Linv hL hinv hnn p.1 p.2 h1 h2 o
  · exact h o

/-- The target of a gauge witness is never `SummedOnce` for the gauged vertex. -/
theorem gauge_target_not_summedOnce {D : ObsDomain V} (M : CausalModel G D) (v : V)
    (L Linv : Matrix (D.Dom v) (D.Dom v) ℝ) (hL : ∀ z, ∑ y, L y z = 1) (hinv : Linv * L = 1)
    (hnn : ∀ w obs lat, 0 ≤ gaugePV M v L Linv w obs lat) (X Y : Finset V)
    (hT : ∃ obs, (gaugeModel M v L Linv hL hinv hnn).QXY X Y obs ≠ M.QXY X Y obs) :
    ¬ SummedOnce G v (X, Y) := fun h => by
  obtain ⟨obs, hne⟩ := hT
  exact hne (gauge_QXY_eq M v L Linv hL hinv hnn X Y h obs)

/-- **Reweighting criterion for non-identifiability** (root reweighting, or any local zero-sum
kernel shift of one table). -/
theorem not_PGIdentifiable_of_perturb (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    {D : ObsDomain V} (M : CausalModel G D) (hM : M.IsPositive) (r : V)
    (δ : ObsAssign D → (∀ u, M.DomU u) → ℝ) (hδl) (hδs) (hnn)
    (hpos : (perturbModel M r δ hδl hδs hnn).IsPositive)
    (hin : ∀ p ∈ 𝒟, (r ∉ p.1 ∧ r ∉ p.2 ∧ ∀ (o : ObsAssign D) (lat : ∀ u, M.DomU u),
        ∑ y : D.Dom r, δ (Function.update o r y) lat *
          ∏ c ∈ (Finset.univ \ p.2).filter (fun c => G.dir r c), M.pV c (Function.update o r y) lat = 0) ∨
      ∀ obs, (perturbModel M r δ hδl hδs hnn).QXY p.1 p.2 obs = M.QXY p.1 p.2 obs)
    (hT : ∃ obs, (perturbModel M r δ hδl hδs hnn).QXY X Y obs ≠ M.QXY X Y obs) :
    ¬ PGIdentifiable G 𝒟 X Y := by
  intro hid
  obtain ⟨obs, hne⟩ := hT
  apply hne
  refine hid D _ M hpos hM (fun p hp o => ?_) obs
  rcases hin p hp with ⟨h1, h2, h3⟩ | h
  · exact perturb_QXY_eq M r δ hδl hδs hnn p.1 p.2 h1 h2 h3 o
  · exact h o

end NonID

end TCGauge
end Causality
