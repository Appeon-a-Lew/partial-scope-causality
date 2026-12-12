import Causality.GenericIdentifiability

/-!
# Track 3: non-identifiability witnesses for the domain-dependent classes on `phaseGraph`

Companion to `Causality.GenericIdentifiability`.  Notation (reduced coordinates, see
`phase_reduced`, `phase_PWS_reduced`): `K(w,t) = P(t | w)`, `P(w)`,
`A(w,t,s) = Q[{W,S}] = P(W = w, S_{T = t} = s)`, target `F(t,s) = ∑_w A(w,t,s) = Q[{S}]`.

## Main results
* `PhaseParams`, `PhaseParams.model`: a realisation lemma.  Any positive tables `P(w)`,
  `K(w,t)`, `p(s | t, u)` (with latent `U := W`, `p(w | u) = [w = u]`) give a positive model on
  `phaseGraph` with `phaseP = P`, `phaseK = K`, `phaseA(w,t,s) = P(w) p(s | t, w)`.
* **Class (2)** `{P(T,S), P(W,S), P_W(S)}` at `(|W|,|T|,|S|) = (2,2,2)`:
  `class2_not_PGIdentifiableOn` — the target `Q[{S}]` is NOT identifiable on ANY domain with
  `|W| = |T| = |S| = 2`, via the two exact rational models of seed 32 (the two roots of the
  class-(2) quadratic), and `class2_not_pinned` (a concrete positive `M₁` at which it is not pinned).
* **Class (3)** `phaseInputs ∪ {P(W,S)}`:
  - `phase_plusWS_not_pinned_of_dir`: general kernel-direction construction (generalises
    `phase_not_pinned_of_ker`): an invisible direction `δX(w,t)` with zero `K`-weighted column and
    row sums, column-sum vector in `ker K` and some nonzero column sum gives non-pinning.
  - `phase_plusWS_not_pinned_of_W2`: for `|W| = 2`, `|T| ≥ 4`, `|S| ≥ 2` the target is NOT pinned at
    ANY positive model whose `K` has no constant column (generic non-identifiability).
  - `phase_plusWS_not_PGIdentifiableOn_W2`: hence non-identifiable on every domain with
    `|W| = 2`, `|T| ≥ 4`, `|S| ≥ 2` (in particular `(2,4)`).
  - `phase_plusWS_not_PGIdentifiableOn_34`: non-identifiable on every domain with `|W| = 3`,
    `|T| = 4`, `|S| ≥ 2` (explicit exact rational witness).
  - `phase_plusWS_W2_boundary`: exact `d_W = 2` boundary — under the genericity hypotheses (no
    constant column, nonzero `2 × 2` minors) the target is pinned iff `|T| ≤ 3`;
    `phase_W2_boundary_hyps_satisfiable` shows these hypotheses are satisfiable at `|T| ∈ {3, 4}`.
-/

open scoped BigOperators

namespace Causality
namespace GenericID

open PartialScope GeneralizedQ

/-! ### Part 5: Realisation of reduced coordinates -/

section Realisation

variable {D : ObsDomain (Fin 3)}

/-- Parameters of a model on `phaseGraph` with latent `U := W`: `p(u) = P(u)`, `p(w | u) = [w = u]`,
`p(t | w) = K(w,t)`, `p(s | t, u) = pS(s,t,u)`. -/
structure PhaseParams (D : ObsDomain (Fin 3)) where
  P : D.Dom 0 → ℝ
  K : D.Dom 0 → D.Dom 1 → ℝ
  pS : D.Dom 2 → D.Dom 1 → D.Dom 0 → ℝ
  P_pos : ∀ w, 0 < P w
  P_sum : ∑ w, P w = 1
  K_pos : ∀ w t, 0 < K w t
  K_sum : ∀ w, ∑ t, K w t = 1
  pS_pos : ∀ s t u, 0 < pS s t u
  pS_sum : ∀ t u, ∑ s, pS s t u = 1

namespace PhaseParams

variable (θ : PhaseParams D)

/-- The model realised by `θ`. -/
noncomputable def model : CausalModel phaseGraph D where
  DomU := fun _ => D.Dom 0
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => inferInstance
  pU := fun _ u => θ.P u
  pU_nonneg := fun _ u => le_of_lt (θ.P_pos u)
  pU_sum_one := fun _ => θ.P_sum
  pV := fun v obs lat =>
    match v with
    | ⟨0, _⟩ => if obs 0 = lat () then 1 else 0
    | ⟨1, _⟩ => θ.K (obs 0) (obs 1)
    | ⟨2, _⟩ => θ.pS (obs 2) (obs 1) (lat ())
  pV_nonneg := fun v obs lat => by
    fin_cases v
    · dsimp only; split_ifs <;> norm_num
    · exact le_of_lt (θ.K_pos _ _)
    · exact le_of_lt (θ.pS_pos _ _ _)
  pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
    fin_cases v
    · have hv' : o₁ 0 = o₂ 0 := hv
      have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
      dsimp only; rw [hv', hu]
    · have hv' : o₁ 1 = o₂ 1 := hv
      have h0 := hdir 0 (by simp [phaseGraph])
      dsimp only; rw [hv', h0]
    · have hv' : o₁ 2 = o₂ 2 := hv
      have h1 := hdir 1 (by simp [phaseGraph])
      have hu := hlat () (by simp [phaseGraph, SemiMarkovianGraph.uHasChild])
      dsimp only; rw [hv', h1, hu]
  pV_sum_one := fun v obs lat => by
    fin_cases v
    · rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl]
      simp only [Function.update_self]
      rw [Finset.sum_ite_eq' Finset.univ (lat ()) (fun _ => (1 : ℝ))]
      simp
    · rw [show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      exact θ.K_sum (obs 0)
    · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      exact θ.pS_sum _ _

lemma sum_lat (f : (∀ u : Unit, θ.model.DomU u) → ℝ) :
    ∑ lat, f lat = ∑ u : D.Dom 0, f (fun _ => u) :=
  Fintype.sum_equiv (Equiv.funUnique Unit (D.Dom 0)) f (fun u => f (fun _ => u))
    (fun g => congr_arg f (funext fun x => by cases x; rfl))

lemma model_Q1 (o : ObsAssign D) : θ.model.Q ({1} : Finset (Fin 3)) o = θ.K (o 0) (o 1) := by
  unfold CausalModel.Q
  rw [sum_lat]
  simp only [Finset.prod_singleton, Fintype.prod_unique, model]
  rw [← Finset.mul_sum, θ.P_sum, mul_one]

lemma model_Q0 (o : ObsAssign D) : θ.model.Q ({0} : Finset (Fin 3)) o = θ.P (o 0) := by
  unfold CausalModel.Q
  rw [sum_lat]
  simp only [Finset.prod_singleton, Fintype.prod_unique, model]
  simp

lemma model_Q02 (o : ObsAssign D) :
    θ.model.Q ({0, 2} : Finset (Fin 3)) o = θ.P (o 0) * θ.pS (o 2) (o 1) (o 0) := by
  unfold CausalModel.Q
  rw [sum_lat]
  simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Fintype.prod_unique, model]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma phaseK_model (w : D.Dom 0) (t : D.Dom 1) : phaseK θ.model w t = θ.K w t := by
  rw [show phaseK θ.model w t = θ.model.Q ({1} : Finset (Fin 3))
    (Function.update (Function.update (phaseBase D) 0 w) 1 t) from rfl, model_Q1,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), Function.update_self, Function.update_self]

lemma phaseP_model (w : D.Dom 0) : phaseP θ.model w = θ.P w := by
  rw [show phaseP θ.model w = θ.model.Q ({0} : Finset (Fin 3))
    (Function.update (phaseBase D) 0 w) from rfl, model_Q0, Function.update_self]

lemma phaseA_model (w : D.Dom 0) (t : D.Dom 1) (s : D.Dom 2) :
    phaseA θ.model w t s = θ.P w * θ.pS s t w := by
  rw [show phaseA θ.model w t s = θ.model.Q ({0, 2} : Finset (Fin 3))
    (Function.update (Function.update (Function.update (phaseBase D) 0 w) 1 t) 2 s) from rfl,
    model_Q02]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]

lemma model_isPositive : θ.model.IsPositive := by
  intro o
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos'
  · intro lat _
    apply mul_nonneg
    · apply Finset.prod_nonneg; intro v _; exact θ.model.pV_nonneg v o lat
    · apply Finset.prod_nonneg; intro u _; exact θ.model.pU_nonneg u (lat u)
  · refine ⟨fun _ => o 0, Finset.mem_univ _, ?_⟩
    apply mul_pos
    · rw [Fin.prod_univ_three]
      simp only [model]
      simp only [Fin.isValue, ite_true]
      exact mul_pos (mul_pos one_pos (θ.K_pos _ _)) (θ.pS_pos _ _ _)
    · rw [Fintype.prod_unique]; exact θ.P_pos _

lemma model_PTS (o : ObsAssign D) :
    θ.model.QXY ({1, 2} : Finset (Fin 3)) ∅ o =
      ∑ w, θ.K w (o 1) * (θ.P w * θ.pS (o 2) (o 1) w) := by
  rw [(phase_reduced θ.model o).2.2.1]; simp only [phaseK_model, phaseA_model]

lemma model_PWS (o : ObsAssign D) :
    θ.model.QXY ({0, 2} : Finset (Fin 3)) ∅ o =
      ∑ t, θ.K (o 0) t * (θ.P (o 0) * θ.pS (o 2) t (o 0)) := by
  rw [phase_PWS_reduced]; simp only [phaseK_model, phaseA_model]

lemma model_PdoWS (o : ObsAssign D) :
    θ.model.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
      ∑ t, θ.K (o 0) t * ∑ w, θ.P w * θ.pS (o 2) t w := by
  rw [(phase_reduced θ.model o).1]; simp only [phaseK_model, phaseA_model]

lemma model_PWT (o : ObsAssign D) :
    θ.model.QXY ({0, 1} : Finset (Fin 3)) ∅ o = θ.P (o 0) * θ.K (o 0) (o 1) := by
  rw [(phase_reduced θ.model o).2.1]; simp only [phaseK_model, phaseP_model]

end PhaseParams

/-- The target `Q[{S}] = Q({S}, {W, T})` in reduced coordinates: `F(t,s) = ∑_w A(w,t,s)`. -/
lemma phase_target_reduced (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o = ∑ w, phaseA M w (o 1) (o 2) := by
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [hcompl, M.QXY_eq_Q_of_compl, (phase_reduced M o).2.2.2]

/-- `P_T(S) = Q({S}, {T})` coincides with the target `Q[{S}] = Q({S}, {W,T})` on `phaseGraph`. -/
lemma phase_PdoTS_eq_target (M : CausalModel phaseGraph D) (o : ObsAssign D) :
    M.QXY ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) o =
      M.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o := by
  have hset : Finset.univ \ (({2} : Finset (Fin 3)) ∪ {1}) = insert 0 ∅ := by decide
  have hcompl1 : Finset.univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
  have hcompl : ({0, 1} : Finset (Fin 3)) = Finset.univ \ ({2} : Finset (Fin 3)) := by decide
  rw [M.QXY_eq_sumOver, hset, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty,
    hcompl1, (phase_equations M o).2.2.2, hcompl, M.QXY_eq_Q_of_compl]

lemma PhaseParams.model_target (θ : PhaseParams D) (o : ObsAssign D) :
    θ.model.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o =
      ∑ w, θ.P w * θ.pS (o 2) (o 1) w := by
  rw [phase_target_reduced]; simp only [PhaseParams.phaseA_model]

/-- Tables on `Fin a × Fin b × Fin c` (to be transported to an arbitrary domain of these sizes). -/
structure FinTables (a b c : ℕ) where
  P : Fin a → ℝ
  K : Fin a → Fin b → ℝ
  pS : Fin c → Fin b → Fin a → ℝ
  P_pos : ∀ i, 0 < P i
  P_sum : ∑ i, P i = 1
  K_pos : ∀ i j, 0 < K i j
  K_sum : ∀ i, ∑ j, K i j = 1
  pS_pos : ∀ k j i, 0 < pS k j i
  pS_sum : ∀ j i, ∑ k, pS k j i = 1

variable {a b c : ℕ}

/-- Transport tables along bijections `D.Dom 0 ≃ Fin a`, `D.Dom 1 ≃ Fin b`, `D.Dom 2 ≃ Fin c`. -/
noncomputable def PhaseParams.ofFin (eW : D.Dom 0 ≃ Fin a) (eT : D.Dom 1 ≃ Fin b)
    (eS : D.Dom 2 ≃ Fin c) (τ : FinTables a b c) : PhaseParams D where
  P w := τ.P (eW w)
  K w t := τ.K (eW w) (eT t)
  pS s t u := τ.pS (eS s) (eT t) (eW u)
  P_pos _ := τ.P_pos _
  P_sum := (eW.sum_comp τ.P).trans τ.P_sum
  K_pos _ _ := τ.K_pos _ _
  K_sum w := (eT.sum_comp (τ.K (eW w))).trans (τ.K_sum _)
  pS_pos _ _ _ := τ.pS_pos _ _ _
  pS_sum t u := (eS.sum_comp (fun k => τ.pS k (eT t) (eW u))).trans (τ.pS_sum _ _)

section OfFin

variable (eW : D.Dom 0 ≃ Fin a) (eT : D.Dom 1 ≃ Fin b) (eS : D.Dom 2 ≃ Fin c) (τ : FinTables a b c)

lemma ofFin_PTS (o : ObsAssign D) :
    (PhaseParams.ofFin eW eT eS τ).model.QXY ({1, 2} : Finset (Fin 3)) ∅ o =
      ∑ i, τ.K i (eT (o 1)) * (τ.P i * τ.pS (eS (o 2)) (eT (o 1)) i) := by
  rw [PhaseParams.model_PTS]
  exact eW.sum_comp (fun i => τ.K i (eT (o 1)) * (τ.P i * τ.pS (eS (o 2)) (eT (o 1)) i))

lemma ofFin_PWS (o : ObsAssign D) :
    (PhaseParams.ofFin eW eT eS τ).model.QXY ({0, 2} : Finset (Fin 3)) ∅ o =
      ∑ j, τ.K (eW (o 0)) j * (τ.P (eW (o 0)) * τ.pS (eS (o 2)) j (eW (o 0))) := by
  rw [PhaseParams.model_PWS]
  exact eT.sum_comp (fun j => τ.K (eW (o 0)) j * (τ.P (eW (o 0)) * τ.pS (eS (o 2)) j (eW (o 0))))

lemma ofFin_PdoWS (o : ObsAssign D) :
    (PhaseParams.ofFin eW eT eS τ).model.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) o =
      ∑ j, τ.K (eW (o 0)) j * ∑ i, τ.P i * τ.pS (eS (o 2)) j i := by
  rw [PhaseParams.model_PdoWS]
  have inner : ∀ t, ∑ w, (PhaseParams.ofFin eW eT eS τ).P w * (PhaseParams.ofFin eW eT eS τ).pS (o 2) t w
      = ∑ i, τ.P i * τ.pS (eS (o 2)) (eT t) i :=
    fun t => eW.sum_comp (fun i => τ.P i * τ.pS (eS (o 2)) (eT t) i)
  simp_rw [inner]
  exact eT.sum_comp (fun j => τ.K (eW (o 0)) j * ∑ i, τ.P i * τ.pS (eS (o 2)) j i)

lemma ofFin_PWT (o : ObsAssign D) :
    (PhaseParams.ofFin eW eT eS τ).model.QXY ({0, 1} : Finset (Fin 3)) ∅ o =
      τ.P (eW (o 0)) * τ.K (eW (o 0)) (eT (o 1)) := by
  rw [PhaseParams.model_PWT]; rfl

lemma ofFin_target (o : ObsAssign D) :
    (PhaseParams.ofFin eW eT eS τ).model.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) o =
      ∑ i, τ.P i * τ.pS (eS (o 2)) (eT (o 1)) i := by
  rw [PhaseParams.model_target]
  exact eW.sum_comp (fun i => τ.P i * τ.pS (eS (o 2)) (eT (o 1)) i)

lemma ofFin_phaseK (w : D.Dom 0) (t : D.Dom 1) :
    phaseK (PhaseParams.ofFin eW eT eS τ).model w t = τ.K (eW w) (eT t) :=
  PhaseParams.phaseK_model _ w t

end OfFin

/-- A point of `ObsAssign D` with prescribed `T`- and `S`-coordinates. -/
noncomputable def phasePtTS (t : D.Dom 1) (s : D.Dom 2) : ObsAssign D :=
  Function.update (Function.update (phaseBase D) 1 t) 2 s

lemma phasePtTS_one (t : D.Dom 1) (s : D.Dom 2) : phasePtTS t s 1 = t := by
  simp only [phasePtTS, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]

lemma phasePtTS_two (t : D.Dom 1) (s : D.Dom 2) : phasePtTS t s 2 = s := by
  simp only [phasePtTS, Function.update_self]

/-- Non-pinning at a positive model refutes fixed-domain identifiability. -/
lemma not_PGIdentifiableOn_of_not_pinned {𝒟 : Finset (Finset (Fin 3) × Finset (Fin 3))}
    {X Y : Finset (Fin 3)} {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (h : ¬ PinnedAt phaseGraph D 𝒟 X Y M₁) : ¬ PGIdentifiableOn phaseGraph D 𝒟 X Y :=
  fun hid => h (fun M₂ hpos₂ heq => hid M₁ M₂ hpos₁ hpos₂ heq)

/-- Pinning is monotone in the input family. -/
lemma PinnedAt.mono {𝒟 𝒟' : Finset (Finset (Fin 3) × Finset (Fin 3))} (hsub : 𝒟 ⊆ 𝒟')
    {X Y : Finset (Fin 3)} {M₁ : CausalModel phaseGraph D}
    (h : PinnedAt phaseGraph D 𝒟 X Y M₁) : PinnedAt phaseGraph D 𝒟' X Y M₁ :=
  fun M₂ hpos₂ heq => h M₂ hpos₂ (fun p hp => heq p (hsub hp))

end Realisation

/-! ### Part 6: Class (2) — `{P(T,S), P(W,S), P_W(S)}` at `(2,2,2)` is NOT identifiable -/

section Class2

variable {D : ObsDomain (Fin 3)}

/-- The class-(2) input family `{P(T,S), P(W,S), P_W(S)}` (no `P(W,T)`). -/
def class2Inputs : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {({1, 2}, ∅), ({0, 2}, ∅), ({2}, {0})}

/-- `P(W) = (1/3, 2/3)` (common to both class-(2) models). -/
noncomputable def c2P : Fin 2 → ℝ := ![1/3, 2/3]
/-- `K₁ = P₁(T | W)` (the smaller root of the class-(2) quadratic, seed 32). -/
noncomputable def c2K₁ : Fin 2 → Fin 2 → ℝ := ![![1/3, 2/3], ![23/52, 29/52]]
/-- `q₁(u, t) = p₁(S = 0 | T = t, U = u)`. -/
noncomputable def c2q₁ : Fin 2 → Fin 2 → ℝ := ![![1/3, 1/25], ![1/3, 11/28]]
/-- `K₂ = P₂(T | W)` (the other, feasible root). -/
noncomputable def c2K₂ : Fin 2 → Fin 2 → ℝ :=
  ![![625/3042, 2417/3042], ![770/1521, 751/1521]]
/-- `q₂(u, t) = p₂(S = 0 | T = t, U = u)`. -/
noncomputable def c2q₂ : Fin 2 → Fin 2 → ℝ :=
  ![![1189469/5352750, 124123/1070550], ![853415/2398032, 905129/2398032]]

/-- Binary `p(s | t, u)` from `q(u,t) = p(S = 0 | t, u)`. -/
noncomputable def binS (q : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun s t u => if s = 0 then q u t else 1 - q u t

lemma c2P_pos : ∀ i, 0 < c2P i := by intro i; fin_cases i <;> norm_num [c2P]
lemma c2P_sum : ∑ i, c2P i = 1 := by simp [Fin.sum_univ_two, c2P]; norm_num

lemma binS_sum (q : Fin 2 → Fin 2 → ℝ) : ∀ j i, ∑ k, binS q k j i = 1 := by
  intro j i; simp [Fin.sum_univ_two, binS]

lemma binS_pos {q : Fin 2 → Fin 2 → ℝ} (h0 : ∀ i j, 0 < q i j) (h1 : ∀ i j, q i j < 1) :
    ∀ k j i, 0 < binS q k j i := by
  intro k j i; unfold binS; split_ifs
  · exact h0 i j
  · linarith [h1 i j]

/-- Tables of the first class-(2) model. -/
noncomputable def c2τ₁ : FinTables 2 2 2 where
  P := c2P
  K := c2K₁
  pS := binS c2q₁
  P_pos := c2P_pos
  P_sum := c2P_sum
  K_pos := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c2K₁]
  K_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_two, c2K₁] <;> norm_num
  pS_pos := binS_pos (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c2q₁])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c2q₁])
  pS_sum := binS_sum _

/-- Tables of the second class-(2) model. -/
noncomputable def c2τ₂ : FinTables 2 2 2 where
  P := c2P
  K := c2K₂
  pS := binS c2q₂
  P_pos := c2P_pos
  P_sum := c2P_sum
  K_pos := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c2K₂]
  K_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_two, c2K₂] <;> norm_num
  pS_pos := binS_pos (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c2q₂])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c2q₂])
  pS_sum := binS_sum _

/-- Exact agreement of `P(T,S)` (reduced: `∑_w K(w,t) A(w,t,s)`). -/
lemma c2_PTS_eq : ∀ t s : Fin 2,
    ∑ i, c2τ₁.K i t * (c2τ₁.P i * c2τ₁.pS s t i) = ∑ i, c2τ₂.K i t * (c2τ₂.P i * c2τ₂.pS s t i) := by
  intro t s
  fin_cases t <;> fin_cases s <;>
    simp [c2τ₁, c2τ₂, Fin.sum_univ_two, c2P, c2K₁, c2K₂, binS, c2q₁, c2q₂] <;> norm_num

/-- Exact agreement of `P(W,S)` (reduced: `∑_t K(w,t) A(w,t,s)`). -/
lemma c2_PWS_eq : ∀ w s : Fin 2,
    ∑ j, c2τ₁.K w j * (c2τ₁.P w * c2τ₁.pS s j w) = ∑ j, c2τ₂.K w j * (c2τ₂.P w * c2τ₂.pS s j w) := by
  intro w s
  fin_cases w <;> fin_cases s <;>
    simp [c2τ₁, c2τ₂, Fin.sum_univ_two, c2P, c2K₁, c2K₂, binS, c2q₁, c2q₂] <;> norm_num

/-- Exact agreement of `P_W(S)` (reduced: `∑_t K(w,t) F(t,s)`). -/
lemma c2_PdoWS_eq : ∀ w s : Fin 2,
    ∑ j, c2τ₁.K w j * ∑ i, c2τ₁.P i * c2τ₁.pS s j i =
      ∑ j, c2τ₂.K w j * ∑ i, c2τ₂.P i * c2τ₂.pS s j i := by
  intro w s
  fin_cases w <;> fin_cases s <;>
    simp [c2τ₁, c2τ₂, Fin.sum_univ_two, c2P, c2K₁, c2K₂, binS, c2q₁, c2q₂] <;> norm_num

/-- The targets differ: `F₁(0,0) = 1/3`, `F₂(0,0) = 764929/2457000`. -/
lemma c2_target_ne :
    ∑ i, c2τ₁.P i * c2τ₁.pS 0 0 i ≠ ∑ i, c2τ₂.P i * c2τ₂.pS 0 0 i := by
  simp [c2τ₁, c2τ₂, Fin.sum_univ_two, c2P, binS, c2q₁, c2q₂]; norm_num

/-- **Class (2) witness pair.** On every domain with `|W| = |T| = |S| = 2` there are two positive
models (latent `U := W`, `p(w | u) = [w = u]`; exact rationals from the two roots of the class-(2)
quadratic, seed 32) that agree on `P(T,S)`, `P(W,S)` and `P_W(S)` but have different
`Q[{S}] = P_T(S)` (and different `P(T | W)`). -/
theorem class2_witness (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 2) :
    ∃ M₁ M₂ : CausalModel phaseGraph D, M₁.IsPositive ∧ M₂.IsPositive ∧
      (∀ p ∈ class2Inputs, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) ∧
      ∃ obs, M₁.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs ≠
        M₂.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFinOfCardEq hS
  let θ₁ := PhaseParams.ofFin eW eT eS c2τ₁
  let θ₂ := PhaseParams.ofFin eW eT eS c2τ₂
  refine ⟨θ₁.model, θ₂.model, θ₁.model_isPositive, θ₂.model_isPositive, ?_, ?_⟩
  · intro pr hpr obs
    simp only [class2Inputs, Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl | rfl
    · rw [ofFin_PTS, ofFin_PTS]; exact c2_PTS_eq _ _
    · rw [ofFin_PWS, ofFin_PWS]; exact c2_PWS_eq _ _
    · rw [ofFin_PdoWS, ofFin_PdoWS]; exact c2_PdoWS_eq _ _
  · refine ⟨phasePtTS (eT.symm 0) (eS.symm 0), ?_⟩
    rw [ofFin_target, ofFin_target, phasePtTS_one, phasePtTS_two, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact c2_target_ne

/-- **Class (2) is not identifiable at `(2,2,2)` (`class2_not_PGIdentifiableOn`).**
On every domain with `|W| = |T| = |S| = 2`, the target `Q[{S}] = Q({S}, {W,T})` is NOT
identifiable from `{P(T,S), P(W,S), P_W(S)}`, although it is generically *locally* identifiable
there (Jacobian oracle): the fibre has two feasible points. -/
theorem class2_not_PGIdentifiableOn (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 2) :
    ¬ PGIdentifiableOn phaseGraph D class2Inputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  obtain ⟨M₁, M₂, h₁, h₂, heq, obs, hne⟩ := class2_witness D hW hT hS
  exact fun hid => hne (hid M₁ M₂ h₁ h₂ heq obs)

/-- Pointwise form: there is a positive model at which the class-(2) target is not pinned. -/
theorem class2_not_pinned (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 2) :
    ∃ M₁ : CausalModel phaseGraph D, M₁.IsPositive ∧
      ¬ PinnedAt phaseGraph D class2Inputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  obtain ⟨M₁, M₂, h₁, h₂, heq, obs, hne⟩ := class2_witness D hW hT hS
  exact ⟨M₁, h₁, fun hpin => hne (hpin M₂ h₂ heq obs)⟩

/-- The same with the target written as `P_T(S) = Q({S}, {T})`. -/
theorem class2_not_PGIdentifiableOn_PdoT (D : ObsDomain (Fin 3)) (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 2) (hS : Fintype.card (D.Dom 2) = 2) :
    ¬ PGIdentifiableOn phaseGraph D class2Inputs ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) := by
  obtain ⟨M₁, M₂, h₁, h₂, heq, obs, hne⟩ := class2_witness D hW hT hS
  intro hid
  have := hid M₁ M₂ h₁ h₂ heq obs
  rw [phase_PdoTS_eq_target, phase_PdoTS_eq_target] at this
  exact hne this

/-- Concrete instance on the binary domain `uniformFinDom (Fin 3) 1` (`Dom v = Fin 2`). -/
theorem class2_not_PGIdentifiableOn_binary :
    ¬ PGIdentifiableOn phaseGraph (uniformFinDom (Fin 3) 1) class2Inputs
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  class2_not_PGIdentifiableOn _ (by simp) (by simp) (by simp)

end Class2

/-! ### Part 7: Class (3) — `phaseInputs ∪ {P(W,S)}`: non-identifiability at `(2,≥4)` and `(3,4)` -/

section Class3

variable {D : ObsDomain (Fin 3)}

/-- The class-(3) input family `phaseInputs ∪ {P(W,S)}` (as in `phase_plusWS_pinned_of_minors`). -/
abbrev phasePlusWS : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  insert (({0, 2} : Finset (Fin 3)), (∅ : Finset (Fin 3))) phaseInputs

/-- **Kernel-direction non-identifiability for class (3) (`phase_plusWS_not_pinned_of_dir`).**
Let `M₁` be positive, `|S| ≥ 2`, and let `δX(w,t)` be an *invisible direction* of the joint linear
system: zero `K`-weighted column sums (`P(T,S)`), zero `K`-weighted row sums (`P(W,S)`), and
column-sum vector `δF(t) = ∑_w δX(w,t)` in `ker K` (`P_W(S)`).  If some `δF(t) ≠ 0`, the target
`Q[{S}]` is NOT pinned at `M₁` by `phaseInputs ∪ {P(W,S)}`.
Witness: `A₂ = A₁ + ε c(s) δX` with latent `U := W` (generalises `phase_not_pinned_of_ker`). -/
theorem phase_plusWS_not_pinned_of_dir {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) (δX : D.Dom 0 → D.Dom 1 → ℝ)
    (hTS : ∀ t, ∑ w, phaseK M₁ w t * δX w t = 0)
    (hWS : ∀ w, ∑ t, phaseK M₁ w t * δX w t = 0)
    (hdo : ∀ w, ∑ t, phaseK M₁ w t * ∑ w', δX w' t = 0)
    (hne : ∃ t, ∑ w, δX w t ≠ 0) :
    ¬ PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  intro hpin
  set K := phaseK M₁ with hKdef
  set A := phaseA M₁ with hAdef
  set P := phaseP M₁ with hPdef
  have hPpos : ∀ w, 0 < P w := fun w => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hApos : ∀ w t s, 0 < A w t s := fun w t s => M₁.Q_pos_of_isPositive hpos₁ _ _
  have hKpos : ∀ w t, 0 < K w t := fun w t => M₁.Q_pos_of_isPositive hpos₁ _ _
  obtain ⟨tstar, htstar⟩ := hne
  obtain ⟨s₀, s₁, hs01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (D.Dom 2))
  let c : D.Dom 2 → ℝ := fun s => if s = s₀ then 1 else if s = s₁ then -1 else 0
  have hc_sum : ∑ s, c s = 0 := by
    have := sum_mul_ite_two hs01 (1 : ℝ) (-1) (fun _ => (1 : ℝ))
    simp only [one_mul] at this; simp only [c]; rw [this]; ring
  have hc_abs : ∀ s, |c s| ≤ 1 := by
    intro s; simp only [c]; split_ifs <;> norm_num
  obtain ⟨ε, hε, hεlt⟩ := exists_pos_mul_abs_lt
    (fun x : D.Dom 0 × D.Dom 1 × D.Dom 2 => A x.1 x.2.1 x.2.2)
    (fun x => δX x.1 x.2.1) (fun x => hApos _ _ _)
  have hA₂pos : ∀ u t s, 0 < A u t s + ε * c s * δX u t := by
    intro u t s
    have h1 := hεlt (u, t, s)
    have h2 : |ε * c s * δX u t| ≤ ε * |δX u t| := by
      rw [abs_mul, abs_mul, abs_of_pos hε]
      have hx : 0 ≤ ε * |δX u t| := mul_nonneg hε.le (abs_nonneg _)
      have hre : ε * |c s| * |δX u t| = |c s| * (ε * |δX u t|) := by ring
      rw [hre]
      calc |c s| * (ε * |δX u t|) ≤ 1 * (ε * |δX u t|) := mul_le_mul_of_nonneg_right (hc_abs s) hx
        _ = ε * |δX u t| := one_mul _
    have h3 := neg_abs_le (ε * c s * δX u t)
    simp only at h1
    linarith
  have hnum : ∀ u t, ∑ s, (A u t s + ε * c s * δX u t) = P u := by
    intro u t
    rw [Finset.sum_add_distrib, phase_sum_A]
    have : ∑ s, ε * c s * δX u t = (∑ s, c s) * (ε * δX u t) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro s _; ring
    rw [this, hc_sum, zero_mul, add_zero]
  let θ : PhaseParams D :=
    { P := P
      K := fun w t => K w t
      pS := fun s t u => (A u t s + ε * c s * δX u t) / P u
      P_pos := hPpos
      P_sum := phase_sum_P M₁
      K_pos := hKpos
      K_sum := phase_sum_K M₁
      pS_pos := fun s t u => div_pos (hA₂pos u t s) (hPpos u)
      pS_sum := fun t u => by
        rw [← Finset.sum_div, hnum, div_self (ne_of_gt (hPpos _))] }
  have hK₂ : ∀ w t, phaseK θ.model w t = K w t := θ.phaseK_model
  have hP₂ : ∀ w, phaseP θ.model w = P w := θ.phaseP_model
  have hA₂ : ∀ w t s, phaseA θ.model w t s = A w t s + ε * c s * δX w t := by
    intro w t s
    rw [θ.phaseA_model]
    show P w * ((A w t s + ε * c s * δX w t) / P w) = _
    field_simp [ne_of_gt (hPpos w)]
  have hagree : ∀ pr ∈ phasePlusWS, ∀ obs, M₁.QXY pr.1 pr.2 obs = θ.model.QXY pr.1 pr.2 obs := by
    intro pr hpr obs
    simp only [phasePlusWS, phaseInputs, Finset.mem_insert, Finset.mem_singleton] at hpr
    rcases hpr with rfl | rfl | rfl | rfl
    · rw [phase_PWS_reduced, phase_PWS_reduced]
      simp_rw [hK₂, hA₂, mul_add, Finset.sum_add_distrib]
      have : ∑ t, K (obs 0) t * (ε * c (obs 2) * δX (obs 0) t) =
          ε * c (obs 2) * ∑ t, K (obs 0) t * δX (obs 0) t := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      rw [this, hWS, mul_zero, add_zero]
    · rw [(phase_reduced M₁ obs).2.2.1, (phase_reduced θ.model obs).2.2.1]
      simp_rw [hK₂, hA₂, mul_add, Finset.sum_add_distrib]
      have : ∑ w, K w (obs 1) * (ε * c (obs 2) * δX w (obs 1)) =
          ε * c (obs 2) * ∑ w, K w (obs 1) * δX w (obs 1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
      rw [this, hTS, mul_zero, add_zero]
    · rw [(phase_reduced M₁ obs).2.1, (phase_reduced θ.model obs).2.1, hK₂, hP₂]
    · rw [(phase_reduced M₁ obs).1, (phase_reduced θ.model obs).1]
      simp_rw [hK₂, hA₂, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      have : ∑ t, K (obs 0) t * ∑ w, ε * c (obs 2) * δX w t =
          ε * c (obs 2) * ∑ t, K (obs 0) t * ∑ w, δX w t := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _
        rw [← Finset.mul_sum]; ring
      rw [this, hdo, mul_zero, add_zero]
  have hdiff := hpin θ.model θ.model_isPositive hagree (phasePtTS tstar s₀)
  rw [phase_target_reduced, phase_target_reduced, phasePtTS_one, phasePtTS_two] at hdiff
  simp_rw [hA₂, Finset.sum_add_distrib] at hdiff
  have h3 : ∑ w, ε * c s₀ * δX w tstar = ε * ∑ w, δX w tstar := by
    rw [← Finset.mul_sum]; simp [c]
  rw [h3] at hdiff
  have : ε * ∑ w, δX w tstar = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt hε)
  · exact htstar h

/-- **Generic non-identifiability of class (3) at `|W| = 2`, `|T| ≥ 4`
(`phase_plusWS_not_pinned_of_W2`).**  For every positive `M₁` with `|S| ≥ 2` whose transition
matrix `K = P(T | W)` has no constant column, the target `Q[{S}]` is NOT pinned by
`phaseInputs ∪ {P(W,S)}`.

Direction: with `a = K(w₀,·)`, `b = K(w₁,·)`, put `δX(w₀,t) = u_t / a_t`, `δX(w₁,t) = -u_t / b_t`;
the constraints reduce to `∑ u = ∑ (a/b) u = ∑ (b/a) u = 0` (3 equations, `|T| ≥ 4` unknowns), and
`δF_t = u_t (1/a_t - 1/b_t) ≠ 0` wherever `u_t ≠ 0`. -/
theorem phase_plusWS_not_pinned_of_W2 {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hW : Fintype.card (D.Dom 0) = 2) (hT : 4 ≤ Fintype.card (D.Dom 1))
    (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) :
    ¬ PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ := by
  obtain ⟨w₀, w₁, hw, huniv⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_univ]; exact hW : (Finset.univ : Finset (D.Dom 0)).card = 2)
  have hmem : ∀ w, w = w₀ ∨ w = w₁ := by
    intro w
    have : w ∈ ({w₀, w₁} : Finset (D.Dom 0)) := huniv ▸ Finset.mem_univ w
    simpa using this
  have hsumW : ∀ f : D.Dom 0 → ℝ, ∑ w, f w = f w₀ + f w₁ := by
    intro f; rw [huniv, Finset.sum_pair hw]
  set K := phaseK M₁ with hKdef
  have hKpos : ∀ w t, 0 < K w t := fun w t => M₁.Q_pos_of_isPositive hpos₁ _ _
  have ha : ∀ t, K w₀ t ≠ 0 := fun t => ne_of_gt (hKpos _ _)
  have hb : ∀ t, K w₁ t ≠ 0 := fun t => ne_of_gt (hKpos _ _)
  have hab : ∀ t, K w₀ t ≠ K w₁ t := by
    intro t heq
    obtain ⟨w, w', hne⟩ := hcol t
    rcases hmem w with rfl | rfl <;> rcases hmem w' with rfl | rfl <;> simp_all
  obtain ⟨u, hu0, hu⟩ := exists_ne_zero_kernel
    (fun (i : Fin 3) (t : D.Dom 1) => ![(1 : ℝ), K w₀ t / K w₁ t, K w₁ t / K w₀ t] i)
    (by rw [Fintype.card_fin]; omega)
  have e0 : ∑ t, u t = 0 := by simpa using hu 0
  have e1 : ∑ t, K w₀ t / K w₁ t * u t = 0 := by simpa using hu 1
  have e2 : ∑ t, K w₁ t / K w₀ t * u t = 0 := by simpa using hu 2
  let δX : D.Dom 0 → D.Dom 1 → ℝ := fun w t => if w = w₀ then u t / K w₀ t else -(u t / K w₁ t)
  have hX0 : ∀ t, δX w₀ t = u t / K w₀ t := fun t => by simp [δX]
  have hX1 : ∀ t, δX w₁ t = -(u t / K w₁ t) := fun t => by simp [δX, Ne.symm hw]
  apply phase_plusWS_not_pinned_of_dir hpos₁ hS δX <;> try rw [← hKdef]
  · intro t
    rw [hsumW, hX0, hX1]; field_simp [ha t, hb t]; ring
  · intro w
    rcases hmem w with h | h <;> rw [h]
    · simp_rw [hX0]
      rw [← e0]; apply Finset.sum_congr rfl; intro t _; field_simp [ha t]
    · simp_rw [hX1]
      have : ∀ t, K w₁ t * -(u t / K w₁ t) = -u t := fun t => by field_simp [hb t]
      simp_rw [this]; rw [Finset.sum_neg_distrib, e0, neg_zero]
  · intro w
    simp_rw [hsumW, hX0, hX1]
    rcases hmem w with h | h <;> rw [h]
    · have : ∀ t, K w₀ t * (u t / K w₀ t + -(u t / K w₁ t)) = u t - K w₀ t / K w₁ t * u t :=
        fun t => by field_simp [ha t, hb t]; ring
      simp_rw [this]; rw [Finset.sum_sub_distrib, e0, e1, sub_zero]
    · have : ∀ t, K w₁ t * (u t / K w₀ t + -(u t / K w₁ t)) = K w₁ t / K w₀ t * u t - u t :=
        fun t => by field_simp [ha t, hb t]; ring
      simp_rw [this]; rw [Finset.sum_sub_distrib, e0, e2, sub_zero]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp hu0
    refine ⟨t, ?_⟩
    rw [hsumW, hX0, hX1]
    have : u t / K w₀ t + -(u t / K w₁ t) = u t * (K w₁ t - K w₀ t) / (K w₀ t * K w₁ t) := by
      field_simp [ha t, hb t]; ring
    rw [this]
    exact div_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr (hab t).symm)) (mul_ne_zero (ha t) (hb t))

/-- **Class (3) is not identifiable on any domain with `|W| = 2`, `|T| ≥ 4`, `|S| ≥ 2`**
(`phase_plusWS_not_PGIdentifiableOn_W2`; in particular at `(d_W, d_T) = (2, 4)`).  Witness `M₁`:
`P(W)` uniform, `K(w₀,·) = 1/|T|`, `K(w₁,t) = (1 + [t = t₀]) / (|T| + 1)` (no constant column),
`p(s | t, u) = 1/|S|`; then apply `phase_plusWS_not_pinned_of_W2`. -/
theorem phase_plusWS_not_PGIdentifiableOn_W2 (D : ObsDomain (Fin 3))
    (hW : Fintype.card (D.Dom 0) = 2) (hT : 4 ≤ Fintype.card (D.Dom 1))
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ¬ PGIdentifiableOn phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  obtain ⟨w₀, w₁, hw, huniv⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_univ]; exact hW : (Finset.univ : Finset (D.Dom 0)).card = 2)
  have hsumW : ∀ f : D.Dom 0 → ℝ, ∑ w, f w = f w₀ + f w₁ := by
    intro f; rw [huniv, Finset.sum_pair hw]
  let t₀ : D.Dom 1 := Classical.arbitrary _
  set n : ℕ := Fintype.card (D.Dom 1) with hn
  set m : ℕ := Fintype.card (D.Dom 2) with hm
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hT
  have hmR : (0 : ℝ) < (m : ℝ) :=
    lt_of_lt_of_le (by norm_num) (by exact_mod_cast hS : (2 : ℝ) ≤ (m : ℝ))
  let θ : PhaseParams D :=
    { P := fun _ => 1 / 2
      K := fun w t => if w = w₀ then 1 / (n : ℝ) else (1 + if t = t₀ then 1 else 0) / ((n : ℝ) + 1)
      pS := fun _ _ _ => 1 / (m : ℝ)
      P_pos := fun _ => by norm_num
      P_sum := by rw [hsumW]; norm_num
      K_pos := fun w t => by
        split_ifs
        · exact div_pos one_pos (by linarith)
        · exact div_pos (by norm_num) (by linarith)
        · exact div_pos (by norm_num) (by linarith)
      K_sum := fun w => by
        split_ifs with hw0
        · rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul]
          field_simp
        · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t₀,
            Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul]
          simp only [Finset.mem_univ, ite_true, mul_one]
          field_simp
      pS_pos := fun _ _ _ => div_pos one_pos hmR
      pS_sum := fun _ _ => by
        rw [Finset.sum_const, Finset.card_univ, ← hm, nsmul_eq_mul]
        field_simp }
  apply not_PGIdentifiableOn_of_not_pinned θ.model_isPositive
  apply phase_plusWS_not_pinned_of_W2 θ.model_isPositive hW hT hS
  intro t
  refine ⟨w₀, w₁, ?_⟩
  rw [θ.phaseK_model, θ.phaseK_model]
  show (if w₀ = w₀ then 1 / (n : ℝ) else _) ≠
    (if w₁ = w₀ then 1 / (n : ℝ) else (1 + if t = t₀ then 1 else 0) / ((n : ℝ) + 1))
  simp only [↓reduceIte, Ne.symm hw]
  intro h
  rw [div_eq_div_iff (by linarith) (by linarith)] at h
  split_ifs at h <;> linarith

/-- `K` for the `(3,4)` witness (rows sum to 1). -/
noncomputable def c34K : Fin 3 → Fin 4 → ℝ :=
  ![![1/10, 2/10, 3/10, 4/10], ![4/10, 3/10, 2/10, 1/10], ![2/10, 2/10, 3/10, 3/10]]
/-- The invisible direction `δX` for the `(3,4)` witness; column sums `(3, -3, -3, 3) ∈ ker K`. -/
noncomputable def c34δ : Fin 3 → Fin 4 → ℝ :=
  ![![4, -9, 6, -1], ![-1, 6, -9, 4], ![0, 0, 0, 0]]

lemma c34_TS : ∀ j : Fin 4, ∑ i, c34K i j * c34δ i j = 0 := by
  intro j; fin_cases j <;> simp [Fin.sum_univ_succ, c34K, c34δ] <;> norm_num
lemma c34_WS : ∀ i : Fin 3, ∑ j, c34K i j * c34δ i j = 0 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c34K, c34δ] <;> norm_num
lemma c34_do : ∀ i : Fin 3, ∑ j, c34K i j * ∑ i', c34δ i' j = 0 := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c34K, c34δ] <;> norm_num
lemma c34_ne : ∑ i, c34δ i 0 ≠ 0 := by norm_num [Fin.sum_univ_succ, c34δ]

/-- Tables of the `(3,4)` witness: `P(W)` uniform, `K = c34K`, `p(s | t, u) = 1/c`. -/
noncomputable def c34τ (c : ℕ) (hc : 0 < c) : FinTables 3 4 c where
  P := fun _ => 1 / 3
  K := c34K
  pS := fun _ _ _ => 1 / (c : ℝ)
  P_pos := fun _ => by norm_num
  P_sum := by simp
  K_pos := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c34K]
  K_sum := by intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c34K] <;> norm_num
  pS_pos := fun _ _ _ => div_pos one_pos (by exact_mod_cast hc)
  pS_sum := fun _ _ => by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [Finset.sum_const, Finset.card_univ]; field_simp

/-- **Class (3) is not identifiable at `(d_W, d_T) = (3, 4)`
(`phase_plusWS_not_PGIdentifiableOn_34`).**  On every domain with `|W| = 3`, `|T| = 4`,
`|S| ≥ 2`: for `d_W ≥ 3` the `P(W,S)` rows no longer constrain the column sums, so the kernel
vector `(1,-1,-1,1)` of `K` is realised by an invisible direction (`c34δ`). -/
theorem phase_plusWS_not_PGIdentifiableOn_34 (D : ObsDomain (Fin 3))
    (hW : Fintype.card (D.Dom 0) = 3) (hT : Fintype.card (D.Dom 1) = 4)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ¬ PGIdentifiableOn phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
  let eW := Fintype.equivFinOfCardEq hW
  let eT := Fintype.equivFinOfCardEq hT
  let eS := Fintype.equivFin (D.Dom 2)
  let θ := PhaseParams.ofFin eW eT eS (c34τ (Fintype.card (D.Dom 2)) (by omega))
  apply not_PGIdentifiableOn_of_not_pinned θ.model_isPositive
  apply phase_plusWS_not_pinned_of_dir θ.model_isPositive hS (fun w t => c34δ (eW w) (eT t))
  · intro t
    simp only [θ, ofFin_phaseK]
    exact (eW.sum_comp (fun i => c34K i (eT t) * c34δ i (eT t))).trans (c34_TS _)
  · intro w
    simp only [θ, ofFin_phaseK]
    exact (eT.sum_comp (fun j => c34K (eW w) j * c34δ (eW w) j)).trans (c34_WS _)
  · intro w
    simp only [θ, ofFin_phaseK]
    have inner : ∀ t, ∑ w', c34δ (eW w') (eT t) = ∑ i, c34δ i (eT t) :=
      fun t => eW.sum_comp (fun i => c34δ i (eT t))
    simp_rw [inner]
    exact (eT.sum_comp (fun j => c34K (eW w) j * ∑ i, c34δ i j)).trans (c34_do _)
  · refine ⟨eT.symm 0, ?_⟩
    simp only [Equiv.apply_symm_apply]
    rw [show (∑ w, c34δ (eW w) 0) = ∑ i, c34δ i 0 from eW.sum_comp (fun i => c34δ i 0)]
    exact c34_ne

/-- Any left inverse of `K` pins the target also for the larger family `phaseInputs ∪ {P(W,S)}`
(the identifiable side for `d_T ≤ d_W`). -/
theorem phase_plusWS_pinned_of_left_inv {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (L : Matrix (D.Dom 1) (D.Dom 0) ℝ) (hL : L * phaseK M₁ = 1) :
    PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ :=
  PinnedAt.mono (Finset.subset_insert _ _) (phase_pinned_of_left_inv hpos₁ L hL)

/-- **Exact `d_W = 2` boundary for class (3) (`phase_plusWS_W2_boundary`).**
Let `|W| = 2`, `|S| ≥ 2`, and let `M₁` be positive and generic in the sense that `K = P(T | W)`
has no constant column and all `2 × 2` minors nonzero.  Then the target `Q[{S}]` is pinned by
`phaseInputs ∪ {P(W,S)}` **iff** `|T| ≤ 3`  (i.e. `d_T ≤ d_W + [d_W = 2]` at `d_W = 2`). -/
theorem phase_plusWS_W2_boundary {M₁ : CausalModel phaseGraph D} (hpos₁ : M₁.IsPositive)
    (hW : Fintype.card (D.Dom 0) = 2) (hS : 2 ≤ Fintype.card (D.Dom 2))
    (hcol : ∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t)
    (hminor : ∀ (w w' : D.Dom 0) (t t' : D.Dom 1), w ≠ w' → t ≠ t' →
      phaseK M₁ w t * phaseK M₁ w' t' - phaseK M₁ w t' * phaseK M₁ w' t ≠ 0) :
    PinnedAt phaseGraph D phasePlusWS ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) M₁ ↔
      Fintype.card (D.Dom 1) ≤ 3 := by
  obtain ⟨w₀, w₁, hw, huniv⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_univ]; exact hW : (Finset.univ : Finset (D.Dom 0)).card = 2)
  have hmemW : ∀ w, w = w₀ ∨ w = w₁ := by
    intro w
    have : w ∈ ({w₀, w₁} : Finset (D.Dom 0)) := huniv ▸ Finset.mem_univ w
    simpa using this
  constructor
  · intro hpin
    by_contra hT
    exact phase_plusWS_not_pinned_of_W2 hpos₁ hW (by omega) hS hcol hpin
  · intro hT
    have hTpos : 0 < Fintype.card (D.Dom 1) := Fintype.card_pos
    rcases (by omega : Fintype.card (D.Dom 1) = 1 ∨ Fintype.card (D.Dom 1) = 2 ∨
        Fintype.card (D.Dom 1) = 3) with h1 | h2 | h3
    · -- `|T| = 1`: the only column is constant (`K = 1`), contradicting `hcol`
      exfalso
      obtain ⟨t, ht⟩ := Fintype.card_eq_one_iff.mp h1
      have hK1 : ∀ w, phaseK M₁ w t = 1 := by
        intro w
        have := phase_sum_K M₁ w
        rwa [Fintype.sum_eq_single t (fun t' h => absurd (ht t') h)] at this
      obtain ⟨w, w', hne⟩ := hcol t
      exact hne (by rw [hK1, hK1])
    · -- `|T| = 2`: `K` is a nonsingular `2 × 2` matrix, hence left invertible
      obtain ⟨t₀, t₁, ht, hunivT⟩ := Finset.card_eq_two.mp
        (by rw [Finset.card_univ]; exact h2 : (Finset.univ : Finset (D.Dom 1)).card = 2)
      have hmemT : ∀ t, t = t₀ ∨ t = t₁ := by
        intro t
        have : t ∈ ({t₀, t₁} : Finset (D.Dom 1)) := hunivT ▸ Finset.mem_univ t
        simpa using this
      obtain ⟨L, hL⟩ := exists_left_inv_of_ker_trivial (phaseK M₁) (by
        intro x hx
        have e : ∀ w, phaseK M₁ w t₀ * x t₀ + phaseK M₁ w t₁ * x t₁ = 0 := by
          intro w
          have := congrFun hx w
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
          rwa [hunivT, Finset.sum_pair ht] at this
        have hd := hminor w₀ w₁ t₀ t₁ hw ht
        have hx0 : (phaseK M₁ w₀ t₀ * phaseK M₁ w₁ t₁ - phaseK M₁ w₀ t₁ * phaseK M₁ w₁ t₀) * x t₀ = 0 := by
          linear_combination (phaseK M₁ w₁ t₁) * e w₀ - (phaseK M₁ w₀ t₁) * e w₁
        have hx1 : (phaseK M₁ w₀ t₀ * phaseK M₁ w₁ t₁ - phaseK M₁ w₀ t₁ * phaseK M₁ w₁ t₀) * x t₁ = 0 := by
          linear_combination (phaseK M₁ w₀ t₀) * e w₁ - (phaseK M₁ w₁ t₀) * e w₀
        funext t
        rcases hmemT t with rfl | rfl
        · exact (mul_eq_zero.mp hx0).resolve_left hd
        · exact (mul_eq_zero.mp hx1).resolve_left hd)
      exact phase_plusWS_pinned_of_left_inv hpos₁ L hL
    · -- `|T| = 3`: the joint linear system (`phase_plusWS_pinned_of_minors`)
      obtain ⟨t₀, t₁, t₂, h01, h02, h12, hunivT⟩ := Finset.card_eq_three.mp
        (by rw [Finset.card_univ]; exact h3 : (Finset.univ : Finset (D.Dom 1)).card = 3)
      have hmemT : ∀ t, t = t₀ ∨ t = t₁ ∨ t = t₂ := by
        intro t
        have : t ∈ ({t₀, t₁, t₂} : Finset (D.Dom 1)) := hunivT ▸ Finset.mem_univ t
        simpa using this
      exact phase_plusWS_pinned_of_minors hmemW hw hmemT h01 h02 h12 hpos₁
        (hminor _ _ _ _ hw h01) (hminor _ _ _ _ hw h02) (hminor _ _ _ _ hw h12)

/-- `K` rows `(1,2,3)/6`, `(3,1,2)/6`: no constant column, all `2 × 2` minors nonzero. -/
noncomputable def c23K : Fin 2 → Fin 3 → ℝ := ![![1/6, 2/6, 3/6], ![3/6, 1/6, 2/6]]
/-- `K` rows `(1,2,3,4)/10`, `(4,3,2,1)/10`: no constant column, all `2 × 2` minors nonzero. -/
noncomputable def c24K : Fin 2 → Fin 4 → ℝ := ![![1/10, 2/10, 3/10, 4/10], ![4/10, 3/10, 2/10, 1/10]]

/-- Tables with `|W| = 2`, `P(W)` uniform, `p(s | t, u) = 1/c`, and a given positive stochastic `K`. -/
noncomputable def w2τ {b : ℕ} (K : Fin 2 → Fin b → ℝ) (hK : ∀ i j, 0 < K i j)
    (hKs : ∀ i, ∑ j, K i j = 1) (c : ℕ) (hc : 0 < c) : FinTables 2 b c where
  P := fun _ => 1 / 2
  K := K
  pS := fun _ _ _ => 1 / (c : ℝ)
  P_pos := fun _ => by norm_num
  P_sum := by simp
  K_pos := hK
  K_sum := hKs
  pS_pos := fun _ _ _ => div_pos one_pos (by exact_mod_cast hc)
  pS_sum := fun _ _ => by
    have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp [Finset.sum_const, Finset.card_univ]; field_simp

/-- Transport of the genericity hypotheses of `phase_plusWS_W2_boundary` from tables. -/
lemma w2_generic_of_tables {b c : ℕ} (eW : D.Dom 0 ≃ Fin 2) (eT : D.Dom 1 ≃ Fin b)
    (eS : D.Dom 2 ≃ Fin c) (τ : FinTables 2 b c) (hcolτ : ∀ j, τ.K 0 j ≠ τ.K 1 j)
    (hminτ : ∀ (i i' : Fin 2) (j j' : Fin b), i ≠ i' → j ≠ j' →
      τ.K i j * τ.K i' j' - τ.K i j' * τ.K i' j ≠ 0) :
    (∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK (PhaseParams.ofFin eW eT eS τ).model w t ≠
        phaseK (PhaseParams.ofFin eW eT eS τ).model w' t) ∧
    (∀ (w w' : D.Dom 0) (t t' : D.Dom 1), w ≠ w' → t ≠ t' →
      phaseK (PhaseParams.ofFin eW eT eS τ).model w t * phaseK (PhaseParams.ofFin eW eT eS τ).model w' t' -
        phaseK (PhaseParams.ofFin eW eT eS τ).model w t' * phaseK (PhaseParams.ofFin eW eT eS τ).model w' t
          ≠ 0) := by
  refine ⟨fun t => ⟨eW.symm 0, eW.symm 1, ?_⟩, fun w w' t t' hw ht => ?_⟩
  · simp only [ofFin_phaseK, Equiv.apply_symm_apply]; exact hcolτ _
  · simp only [ofFin_phaseK]
    exact hminτ _ _ _ _ (eW.injective.ne hw) (eT.injective.ne ht)

/-- **Non-vacuity of `phase_plusWS_W2_boundary`.** On every domain with `|W| = 2`, `|T| ∈ {3, 4}`,
`|S| ≥ 2` there is a positive model satisfying all its genericity hypotheses (no constant column,
all `2 × 2` minors nonzero); so both sides of the boundary (`pinned` at `|T| = 3`, `not pinned`
at `|T| = 4`) are attained. -/
theorem phase_W2_boundary_hyps_satisfiable (D : ObsDomain (Fin 3))
    (hW : Fintype.card (D.Dom 0) = 2)
    (hT : Fintype.card (D.Dom 1) = 3 ∨ Fintype.card (D.Dom 1) = 4)
    (hS : 2 ≤ Fintype.card (D.Dom 2)) :
    ∃ M₁ : CausalModel phaseGraph D, M₁.IsPositive ∧
      (∀ t : D.Dom 1, ∃ w w' : D.Dom 0, phaseK M₁ w t ≠ phaseK M₁ w' t) ∧
      (∀ (w w' : D.Dom 0) (t t' : D.Dom 1), w ≠ w' → t ≠ t' →
        phaseK M₁ w t * phaseK M₁ w' t' - phaseK M₁ w t' * phaseK M₁ w' t ≠ 0) := by
  let eW := Fintype.equivFinOfCardEq hW
  let eS := Fintype.equivFin (D.Dom 2)
  have hc : 0 < Fintype.card (D.Dom 2) := by omega
  rcases hT with h3 | h4
  · let τ := w2τ c23K (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c23K])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c23K] <;> norm_num) _ hc
    obtain ⟨h1, h2⟩ := w2_generic_of_tables eW (Fintype.equivFinOfCardEq h3) eS τ
      (by intro j; fin_cases j <;> norm_num [τ, w2τ, c23K])
      (by intro i i' j j' hi hj
          fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
            simp_all [τ, w2τ, c23K] <;> norm_num)
    exact ⟨_, PhaseParams.model_isPositive _, h1, h2⟩
  · let τ := w2τ c24K (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [c24K])
      (by intro i; fin_cases i <;> simp [Fin.sum_univ_succ, c24K] <;> norm_num) _ hc
    obtain ⟨h1, h2⟩ := w2_generic_of_tables eW (Fintype.equivFinOfCardEq h4) eS τ
      (by intro j; fin_cases j <;> norm_num [τ, w2τ, c24K])
      (by intro i i' j j' hi hj
          fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
            simp_all [τ, w2τ, c24K] <;> norm_num)
    exact ⟨_, PhaseParams.model_isPositive _, h1, h2⟩

end Class3

/-! ### Part 8: Concrete domains (non-vacuity of the cardinality hypotheses) -/

/-- The domain `|W| = a + 1`, `|T| = b + 1`, `|S| = c + 1`. -/
abbrev phaseFinDom (a b c : ℕ) : ObsDomain (Fin 3) where
  Dom v := Fin (![a, b, c] v + 1)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨0⟩

lemma phaseFinDom_card (a b c : ℕ) :
    Fintype.card ((phaseFinDom a b c).Dom 0) = a + 1 ∧
    Fintype.card ((phaseFinDom a b c).Dom 1) = b + 1 ∧
    Fintype.card ((phaseFinDom a b c).Dom 2) = c + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact Fintype.card_fin _

/-- Class (3) is not identifiable on the concrete domain `(|W|,|T|,|S|) = (2,4,2)`. -/
theorem phase_plusWS_not_PGIdentifiableOn_242 :
    ¬ PGIdentifiableOn phaseGraph (phaseFinDom 1 3 1) phasePlusWS
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  phase_plusWS_not_PGIdentifiableOn_W2 _ (phaseFinDom_card 1 3 1).1
    (by rw [(phaseFinDom_card 1 3 1).2.1]) (by rw [(phaseFinDom_card 1 3 1).2.2])

/-- Class (3) is not identifiable on the concrete domain `(|W|,|T|,|S|) = (3,4,2)`. -/
theorem phase_plusWS_not_PGIdentifiableOn_342 :
    ¬ PGIdentifiableOn phaseGraph (phaseFinDom 2 3 1) phasePlusWS
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  phase_plusWS_not_PGIdentifiableOn_34 _ (phaseFinDom_card 2 3 1).1 (phaseFinDom_card 2 3 1).2.1
    (by rw [(phaseFinDom_card 2 3 1).2.2])

/-- Class (2) on the concrete domain `phaseFinDom 1 1 1` (`= (2,2,2)`). -/
theorem class2_not_PGIdentifiableOn_222 :
    ¬ PGIdentifiableOn phaseGraph (phaseFinDom 1 1 1) class2Inputs
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) :=
  class2_not_PGIdentifiableOn _ (phaseFinDom_card 1 1 1).1 (phaseFinDom_card 1 1 1).2.1
    (phaseFinDom_card 1 1 1).2.2

end GenericID
end Causality
