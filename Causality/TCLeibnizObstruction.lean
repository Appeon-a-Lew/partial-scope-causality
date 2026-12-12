import Causality.TCSigmaOneDisjunction

/-!
# First-Order Leibniz Tangent Vanishing Obstruction (`TCLeibnizObstruction`)

Proves the general-$n$ **First-Order Leibniz Tangent Vanishing Theorem** for arbitrary Markovian DAGs
and arbitrary finite domains:

Suppose `T = Q(X_T, V \ P_T)` with free (missing) vertices `Miss ⊆ P_T`, and we consider any
first-order tangent perturbation `δ : V → ObsAssign D → ℝ` supported on `Miss` (`δ w = 0` for
`w ∉ Miss`) at any Markovian model `M` on any finite domain `D`.

An input `E = (X_E, P_E)` is **Leibniz-compatible** with `T` (`LeibnizCompat G X_T P_T X_E P_E`) if:
1. `X_E ⊆ P_E`, `P_E ⊆ P_T`,
2. `Disjoint (P_E \ X_E) X_T` (no summed vertex of `E` is fixed in `T`),
3. `∀ u ∈ P_E \ X_E, ∀ w ∈ P_T \ P_E, ¬ G.dir u w` (no summed vertex of `E` feeds `P_T \ P_E`).

## Main results
* `leibniz_compat_sum_zero`: If `LeibnizCompat G X_T P_T X_E P_E` and `dQXY M δ P_E X_E obs' = 0`
  for every `obs'`, then `∑ v ∈ P_E, termV M δ P_T X_T v obs = 0` for every `obs`.
* `leibniz_tangent_vanishing`: If `1_{Miss}` lies in the real linear span of
  `{1_{P_E i ∩ Miss}}` over a finite family of Leibniz-compatible inputs `{E_i}`, then **every**
  tangent vector `δ` annihilating all `dQXY M δ (P_E i) (X_E i)` **identically annihilates `dT`**
  (`dQXY M δ P_T X_T obs = 0`) at EVERY model `M` of EVERY finite domain `D`!

This explains structurally why no first-order / generic Jacobian perturbation can ever witness
non-identifiability on Leibniz-obstructed `σ ≥ 3` triples (such as the 6 Markovian 4-node triples
including `g18 σ=4` and `g19 σ=4`), forcing higher-order / discrete / Walsh-Fourier or `GL(d)`
gauge constructions.
-/

open scoped BigOperators Classical

namespace Causality
namespace TCLeibnizObstruction

open CausalModel GeneralizedQ PartialScope TCSigmaOneDisjunction

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

section Leibniz

variable {G : SemiMarkovianGraph V U}

/-- First-order contribution of vertex `v` to `d Q(X, V \ P)(obs)` at a Markovian model `M`
along a per-vertex CPT tangent `δ : V → ObsAssign D → ℝ`. -/
noncomputable def termV [IsEmpty U] {D : ObsDomain V} (M : CausalModel G D)
    (δ : V → ObsAssign D → ℝ) (X P : Finset V) (v : V) (obs : ObsAssign D) : ℝ :=
  ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ (Finset.univ \ P)) o' obs),
    δ v o' * ∏ w ∈ P.erase v, M.pV w o' (fun u => isEmptyElim u)

/-- Total first-order tangent differential `d Q(X, V \ P)(obs) = ∑ v ∈ P, termV M δ X P v obs`. -/
noncomputable def dQXY [IsEmpty U] {D : ObsDomain V} (M : CausalModel G D)
    (δ : V → ObsAssign D → ℝ) (X P : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ v ∈ P, termV M δ X P v obs

/-- Structural Leibniz compatibility of an input `(X_E, P_E)` with target `(X_T, P_T)`:
`P_E ⊆ P_T`, no summed vertex of `E` is fixed in `T`, and no summed vertex of `E` is a parent
of any vertex in `P_T \ P_E`. -/
def LeibnizCompat (G : SemiMarkovianGraph V U) (X_T P_T X_E P_E : Finset V) : Prop :=
  X_E ⊆ P_E ∧ P_E ⊆ P_T ∧ Disjoint (P_E \ X_E) X_T ∧
  ∀ u ∈ P_E \ X_E, ∀ w ∈ P_T \ P_E, ¬ G.dir u w

/-- **Core Leibniz Contraction Identity (`leibniz_compat_sum_zero`):**
If `LeibnizCompat G X_T P_T X_E P_E` and `dQXY M δ X_E P_E obs' = 0` for all `obs'`,
then `∑ v ∈ P_E, termV M δ X_T P_T v obs = 0` for all `obs`! -/
theorem leibniz_compat_sum_zero [IsEmpty U] {D : ObsDomain V} (M : CausalModel G D)
    (δ : V → ObsAssign D → ℝ) {X_T P_T X_E P_E : Finset V}
    (hcomp : LeibnizCompat G X_T P_T X_E P_E)
    (hE0 : ∀ obs', dQXY M δ X_E P_E obs' = 0) (obs : ObsAssign D) :
    ∑ v ∈ P_E, termV M δ X_T P_T v obs = 0 := by
  obtain ⟨hXE, hPE_PT, hdisj, hno_edge⟩ := hcomp
  set U_T := X_T ∪ (Finset.univ \ P_T)
  set U_E := X_E ∪ (Finset.univ \ P_E)
  set S_in := P_E \ X_E
  set S_out := Finset.univ \ S_in
  -- Note `U_T ⊆ S_out` (since `Disjoint S_in X_T` and `S_in ⊆ P_E ⊆ P_T`)!
  have hUT_sub : U_T ⊆ S_out := by
    intro w hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwIn => ?_⟩
    rcases Finset.mem_union.mp hw with hwXT | hwNotPT
    · exact Finset.disjoint_left.mp hdisj hwIn hwXT
    · exact (Finset.mem_sdiff.mp hwNotPT).2 (hPE_PT (Finset.mem_sdiff.mp hwIn).1)
  -- And `S_out = U_E`!
  have hSout_eq : S_out = U_E := by
    ext w
    simp only [S_out, S_in, U_E, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hwP : w ∈ P_E <;> by_cases hwX : w ∈ X_E <;> simp [hwP, hwX]
  -- Split `ObsAssign D` into `(o_in : S_in → D.Dom) × (o_out : S_out → D.Dom)`!
  let splitD : ObsAssign D ≃ ((∀ w : S_in, D.Dom w.val) × (∀ w : S_out, D.Dom w.val)) :=
    { toFun := fun o => (fun w => o w.val, fun w => o w.val)
      invFun := fun p w =>
        if hw : w ∈ S_in then p.1 ⟨w, hw⟩
        else p.2 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
      left_inv := fun o => by funext w; by_cases hw : w ∈ S_in <;> simp [hw]
      right_inv := fun ⟨p1, p2⟩ => by
        ext w
        · simp [w.2]
        · have hw : w.val ∉ S_in := (Finset.mem_sdiff.mp w.2).2
          simp [hw] }
  -- Rewrite LHS by swapping `∑ v ∈ P_E` inside `∑ o'` and splitting via `splitD`!
  unfold termV
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← Equiv.sum_comp splitD.symm, Fintype.sum_prod_type_right]
  apply Finset.sum_eq_zero; intro o_out _
  -- Build representative `oRep := splitD.symm (fun w => obs w.val, o_out)`!
  let oRep : ObsAssign D := splitD.symm (fun w => obs w.val, o_out)
  have hAgree_UT : ∀ o_in, AgreeOn U_T (splitD.symm (o_in, o_out)) obs ↔ AgreeOn U_T oRep obs := by
    intro o_in; constructor <;> intro h w hw
    · have hwOut : w ∉ S_in := (Finset.mem_sdiff.mp (hUT_sub hw)).2
      simpa [oRep, splitD, hwOut] using h w hw
    · have hwOut : w ∉ S_in := (Finset.mem_sdiff.mp (hUT_sub hw)).2
      simpa [oRep, splitD, hwOut] using h w hw
  by_cases hag : AgreeOn U_T oRep obs
  · -- Outside product `∏ w ∈ P_T \ P_E, M.pV w o' l₀` is INDEPENDENT of `o_in`!
    have hout_indep : ∀ o_in,
        ∏ w ∈ P_T \ P_E, M.pV w (splitD.symm (o_in, o_out)) (fun u => isEmptyElim u) =
        ∏ w ∈ P_T \ P_E, M.pV w oRep (fun u => isEmptyElim u) := by
      intro o_in
      apply Finset.prod_congr rfl; intro w hw
      have hwNotIn : w ∉ S_in := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp h).1
      refine M.pV_local w _ _ _ _ (by simp [oRep, splitD, hwNotIn]) (fun p hpw => ?_) (fun u => isEmptyElim u)
      have hpNotIn : p ∉ S_in := fun hpIn => hno_edge p hpIn w hw hpw
      simp [oRep, splitD, hpNotIn]
    -- Factor out `∏ w ∈ P_T \ P_E, M.pV w oRep`!
    have hpull : ∀ o_in,
        (∑ v ∈ P_E,
          if AgreeOn U_T (splitD.symm (o_in, o_out)) obs then
            δ v (splitD.symm (o_in, o_out)) *
              ∏ w ∈ P_T.erase v, M.pV w (splitD.symm (o_in, o_out)) (fun u => isEmptyElim u)
          else 0) =
        (∏ w ∈ P_T \ P_E, M.pV w oRep (fun u => isEmptyElim u)) *
        (∑ v ∈ P_E,
          δ v (splitD.symm (o_in, o_out)) *
            ∏ w ∈ P_E.erase v, M.pV w (splitD.symm (o_in, o_out)) (fun u => isEmptyElim u)) := by
      intro o_in
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v hv
      rw [if_pos ((hAgree_UT o_in).mpr hag)]
      have hpart : P_T.erase v = (P_T \ P_E) ∪ (P_E.erase v) := by
        ext w; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hwv, hwPT⟩
          by_cases hwPE : w ∈ P_E
          · exact Or.inr ⟨hwv, hwPE⟩
          · exact Or.inl ⟨hwPT, hwPE⟩
        · rintro (⟨hwPT, hwNotPE⟩ | ⟨hwv, hwPE⟩)
          · exact ⟨fun e => hwNotPE (e ▸ hv), hwPT⟩
          · exact ⟨hwv, hPE_PT hwPE⟩
      have hdisj_er : Disjoint (P_T \ P_E) (P_E.erase v) :=
        Finset.disjoint_left.mpr (fun w hw1 hw2 => (Finset.mem_sdiff.mp hw1).2 (Finset.mem_of_mem_erase hw2))
      rw [hpart, Finset.prod_union hdisj_er, hout_indep o_in]; ring
    rw [Finset.sum_congr rfl (fun o_in _ => hpull o_in)]
    rw [← Finset.mul_sum]
    -- Recognize the inner sum as `dQXY M δ X_E P_E oRep = 0`!
    have hinner :
        (∑ o_in : ∀ w : S_in, D.Dom w.val,
          ∑ v ∈ P_E, δ v (splitD.symm (o_in, o_out)) *
            ∏ w ∈ P_E.erase v, M.pV w (splitD.symm (o_in, o_out)) (fun u => isEmptyElim u)) =
        dQXY M δ X_E P_E oRep := by
      symm
      unfold dQXY termV
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, ← Equiv.sum_comp splitD.symm, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single o_out]
      · apply Finset.sum_congr rfl; intro o_in _
        have hagE : AgreeOn U_E (splitD.symm (o_in, o_out)) oRep := by
          intro w hw
          have hwNotIn : w ∉ S_in := (Finset.mem_sdiff.mp (hSout_eq.symm ▸ hw)).2
          simp [oRep, splitD, hwNotIn]
        apply Finset.sum_congr rfl; intro v _; rw [if_pos hagE]
      · intro o_out' _ hne
        apply Finset.sum_eq_zero; intro o_in _
        have hnotAg : ¬ AgreeOn U_E (splitD.symm (o_in, o_out')) oRep := by
          intro h; apply hne; funext w
          have hwU : w.val ∈ U_E := hSout_eq ▸ w.2
          have hwNotIn : w.val ∉ S_in := (Finset.mem_sdiff.mp w.2).2
          have := h w.val hwU
          simpa [oRep, splitD, hwNotIn] using this
        exact Finset.sum_eq_zero (fun v _ => by rw [if_neg hnotAg])
      · intro h; exact absurd (Finset.mem_univ o_out) h
    rw [hinner, hE0 oRep, mul_zero]
  · apply Finset.sum_eq_zero; intro o_in _
    have hnot : ¬ AgreeOn U_T (splitD.symm (o_in, o_out)) obs := fun h => hag ((hAgree_UT o_in).mp h)
    exact Finset.sum_eq_zero (fun v _ => by rw [if_neg hnot])

/-- **First-Order Leibniz Tangent Vanishing Theorem (`leibniz_tangent_vanishing`):**
If `δ` is supported on `Miss ⊆ P_T` (`∀ w ∉ Miss, δ w = 0`), and `1_{Miss}` lies in the real span
of `{1_{P_E i ∩ Miss}}` over a finite family of Leibniz-compatible inputs `{E_i}`, then **every**
tangent `δ` annihilating all `dQXY M δ (X_E i) (P_E i)` **identically annihilates `dT`**
(`dQXY M δ X_T P_T obs = 0`) at EVERY Markovian model `M` on EVERY finite domain `D`! -/
theorem leibniz_tangent_vanishing [IsEmpty U] {ι : Type*} [Fintype ι] {D : ObsDomain V}
    (M : CausalModel G D) (δ : V → ObsAssign D → ℝ)
    {Miss X_T P_T : Finset V} (hMiss_sub : Miss ⊆ P_T)
    (hsupp : ∀ w, w ∉ Miss → ∀ o, δ w o = 0)
    (X_E P_E : ι → Finset V)
    (hcomp : ∀ i, LeibnizCompat G X_T P_T (X_E i) (P_E i))
    (c : ι → ℝ)
    (hspan : ∀ v ∈ Miss, ∑ i : ι, c i * (if v ∈ P_E i then (1 : ℝ) else 0) = 1)
    (hE0 : ∀ i obs', dQXY M δ (X_E i) (P_E i) obs' = 0)
    (obs : ObsAssign D) :
    dQXY M δ X_T P_T obs = 0 := by
  have hterm0 : ∀ v, v ∉ Miss → termV M δ X_T P_T v obs = 0 := by
    intro v hv; unfold termV
    exact Finset.sum_eq_zero (fun o' _ => by rw [hsupp v hv o', zero_mul])
  have hdT_eq : dQXY M δ X_T P_T obs = ∑ v ∈ Miss, termV M δ X_T P_T v obs := by
    unfold dQXY
    rw [← Finset.sum_subset hMiss_sub (fun v _ hv => hterm0 v hv)]
  have hE_eq : ∀ i, ∑ v ∈ Miss, (if v ∈ P_E i then (1 : ℝ) else 0) * termV M δ X_T P_T v obs = 0 := by
    intro i
    have h1 : ∑ v ∈ Miss, (if v ∈ P_E i then (1 : ℝ) else 0) * termV M δ X_T P_T v obs =
        ∑ v ∈ P_E i, termV M δ X_T P_T v obs := by
      simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      have hsub : Miss.filter (fun v => v ∈ P_E i) ⊆ P_E i := fun v hv => (Finset.mem_filter.mp hv).2
      apply Finset.sum_subset hsub
      intro v hv hvNot
      have hvNotM : v ∉ Miss := fun h => hvNot (Finset.mem_filter.mpr ⟨h, hv⟩)
      exact hterm0 v hvNotM
    rw [h1]
    exact leibniz_compat_sum_zero M δ (hcomp i) (hE0 i) obs
  calc dQXY M δ X_T P_T obs
      = ∑ v ∈ Miss, (∑ i : ι, c i * (if v ∈ P_E i then (1 : ℝ) else 0)) * termV M δ X_T P_T v obs := by
        rw [hdT_eq]
        exact Finset.sum_congr rfl (fun v hv => by rw [hspan v hv, one_mul])
    _ = ∑ i : ι, c i * ∑ v ∈ Miss, (if v ∈ P_E i then (1 : ℝ) else 0) * termV M δ X_T P_T v obs := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => by ring))
    _ = 0 := Finset.sum_eq_zero (fun i _ => by rw [hE_eq i, mul_zero])

end Leibniz

end TCLeibnizObstruction
end Causality
