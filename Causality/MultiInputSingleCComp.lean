import Causality.SingleInputLatProj

/-!
# Multi-Input Single C-Component Completeness in Case 4 (Conjecture 6.4)

This file proves the completeness (`⇒`) direction of Conjecture 6.4 of
`partial_scope_identifiability.tex` via a **product-block Walsh–Hadamard construction**,
and assembles the full characterization (`⇐` is `LatProj_ID_Single_sound` + monotonicity).

Pen-and-paper proof: `research/track2_conj64_proof.md`.

## Architecture

1. `Block G S`: an abstract *signed block* — slot domains, strictly positive local normalized
   base kernels `base`, and local signed `S`-kernels `delta` dominated by `base`.
2. `combModel B γ ε`: the combined model on the product domain `∏_b Dom_b`, with kernels
   `p_v = ∏_b base_b(v) + [v ∈ S] ε γ_v ∏_b delta_b(v)`.
3. `QXY_comb_expand` (**block factorization of the perturbation**, sorry-free):
   `Q^{M_γ}(X,Y) = Σ_{T ⊆ V\Y} (∏_{v∈T} [v∈S] ε γ_v) · ∏_b Φ_b(T; X, Y)`.
4. `not_PGIdentifiable_of_blocks` (**glue**, sorry-free): if every input and every proper
   target term `T ∋ s₀` is killed by some block and all blocks are nonzero on `Q[S]`, then
   `Q[S]` is not p-g-identifiable.
5. `parityBlock` (**parity block**, sorry-free): kills every `∅ ≠ T ⊊ S` for every input,
   kills `T = S` for every class-1 input, and is nonzero on the target.
6. Hedge block (sorry-free): `WalshNet` (generic binary-slot blocks, `WalshNet.Phi_flat`
   reduces their functionals to `flatSumL`), `HedgeNet.net` (relay-routed signed
   Walsh–Hadamard c-forest on `latProjGraph`, routes from `hbRouteData`, a copy of the private
   `mkRouteData`), `HedgeNet.hodd_input` / `heven_input` / `hedge_kill` (vanishing on its input
   via `flatL_kill`), `HedgeNet.hodd_target` / `hedge_target_ne` (nonvanishing on `Q[S]` via
   `flatL_target`), `HedgeNet.exists_good_d` (the compensating coefficient `d_{s₀}`), and
   `exists_hedge_block`.
7. `PGIdentifiable_multi_complete` / `PGIdentifiable_multi_iff` (Conjecture 6.4).
-/

open scoped BigOperators

namespace Causality
namespace MultiInputSingleCComp

open PartialScope SingleInputLatProj

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 1. Abstract signed blocks -/

/-- A signed block on `G` relative to the target `S`. -/
structure Block (G : SemiMarkovianGraph V U) (S : Finset V) where
  Dom : V → Type
  fin : ∀ v, Fintype (Dom v)
  dec : ∀ v, DecidableEq (Dom v)
  ne : ∀ v, Nonempty (Dom v)
  DomU : U → Type
  finU : ∀ u, Fintype (DomU u)
  decU : ∀ u, DecidableEq (DomU u)
  neU : ∀ u, Nonempty (DomU u)
  pU : ∀ u, DomU u → ℝ
  pU_pos : ∀ u x, 0 < pU u x
  pU_sum : ∀ u, ∑ x, pU u x = 1
  base : V → (∀ v, Dom v) → (∀ u, DomU u) → ℝ
  base_pos : ∀ v o l, 0 < base v o l
  base_local : ∀ v (o₁ o₂ : ∀ v, Dom v) (l₁ l₂ : ∀ u, DomU u), o₁ v = o₂ v →
    (∀ w, G.dir w v → o₁ w = o₂ w) → (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
    base v o₁ l₁ = base v o₂ l₂
  base_sum : ∀ v (o : ∀ v, Dom v) l, ∑ x : Dom v, base v (Function.update o v x) l = 1
  delta : V → (∀ v, Dom v) → (∀ u, DomU u) → ℝ
  delta_local : ∀ v (o₁ o₂ : ∀ v, Dom v) (l₁ l₂ : ∀ u, DomU u), o₁ v = o₂ v →
    (∀ w, G.dir w v → o₁ w = o₂ w) → (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
    delta v o₁ l₁ = delta v o₂ l₂
  delta_le : ∀ s ∈ S, ∀ o l, |delta s o l| ≤ base s o l

attribute [instance] Block.fin Block.dec Block.ne Block.finU Block.decU Block.neU

namespace Block

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- Kernel of block `b` at `v` for perturbation set `T`: `delta` on `T`, `base` elsewhere. -/
noncomputable def kern (b : Block G S) (T : Finset V) (v : V) (o : ∀ v, b.Dom v)
    (l : ∀ u, b.DomU u) : ℝ :=
  if v ∈ T then b.delta v o l else b.base v o l

/-- Block functional `Φ_b(T; X, Y)`: the partial-scope `Q(X,Y)` computed with kernels `kern T`. -/
noncomputable def Phi (b : Block G S) (T X Y : Finset V) (o : ∀ v, b.Dom v) : ℝ :=
  ∑ o' : (∀ v, b.Dom v), (if ∀ v ∈ X ∪ Y, o' v = o v then (1 : ℝ) else 0) *
    ∑ l : (∀ u, b.DomU u), (∏ v ∈ Finset.univ \ Y, b.kern T v o' l) * ∏ u, b.pU u (l u)

end Block

/-! ### 2. Generic finite-sum lemmas -/

/-- Fubini over a product of blocks. -/
lemma sum_prod_pi {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
    {α : ι → K → Type} [∀ i k, Fintype (α i k)] [∀ i k, DecidableEq (α i k)]
    (f : ∀ i, (∀ k, α i k) → ℝ) :
    ∑ o : (∀ k, ∀ i, α i k), ∏ i, f i (fun k => o k i) = ∏ i, ∑ o : (∀ k, α i k), f i o := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm (fun k i => α i k)) _ _ (fun o => rfl)

/-- A sum vanishes if an involution-like bijection negates the summand. -/
lemma sum_eq_zero_of_equiv_neg {α : Type} [Fintype α] (e : α ≃ α) (f : α → ℝ)
    (h : ∀ x, f (e x) = - f x) : ∑ x, f x = 0 := by
  have h1 : ∑ x, f (e x) = ∑ x, f x := Fintype.sum_equiv e _ _ (fun x => rfl)
  simp only [h, Finset.sum_neg_distrib] at h1
  linarith

/-- Pulling a sign pattern with exactly one `-1` out of a product. -/
lemma prod_sign_mul {s : Finset V} {p : V → Prop} [DecidablePred p] {a : V}
    (hs : s.filter p = {a}) (f : V → ℝ) :
    ∏ v ∈ s, ((if p v then (-1 : ℝ) else 1) * f v) = - ∏ v ∈ s, f v := by
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, hs]
  simp

/-! ### 3. The combined model and block factorization -/

section Combined

variable {G : SemiMarkovianGraph V U} {S : Finset V}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Block G S)

/-- Product observed domain of a family of blocks. -/
def combDom : ObsDomain V where
  Dom v := ∀ i, (B i).Dom v
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := inferInstance

/-- Projection of a combined observed assignment onto block `i`. -/
def projO (i : ι) (o : ObsAssign (combDom B)) : ∀ v, (B i).Dom v := fun v => o v i

/-- Projection of a combined latent assignment onto block `i`. -/
def projL (i : ι) (l : ∀ u, ∀ i, (B i).DomU u) : ∀ u, (B i).DomU u := fun u => l u i

/-- Product of base kernels. -/
noncomputable def baseProd (v : V) (o : ObsAssign (combDom B)) (l : ∀ u, ∀ i, (B i).DomU u) : ℝ :=
  ∏ i, (B i).base v (projO B i o) (projL B i l)

/-- Product of signed kernels. -/
noncomputable def deltaProd (v : V) (o : ObsAssign (combDom B)) (l : ∀ u, ∀ i, (B i).DomU u) : ℝ :=
  ∏ i, (B i).delta v (projO B i o) (projL B i l)

lemma baseProd_pos (v : V) (o l) : 0 < baseProd B v o l :=
  Finset.prod_pos (fun i _ => (B i).base_pos _ _ _)

lemma abs_deltaProd_le {v : V} (hv : v ∈ S) (o l) : |deltaProd B v o l| ≤ baseProd B v o l := by
  unfold deltaProd baseProd
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => (B i).delta_le v hv _ _)

lemma projO_update (i : ι) (o : ObsAssign (combDom B)) (v : V) (x : (combDom B).Dom v) :
    projO B i (Function.update o v x) = Function.update (projO B i o) v (x i) := by
  funext w
  exact Function.apply_update (fun w (y : (combDom B).Dom w) => y i) o v x w

/-- The combined kernel. -/
noncomputable def combPV (γ : V → ℝ) (ε : ℝ) (v : V) (o : ObsAssign (combDom B))
    (l : ∀ u, ∀ i, (B i).DomU u) : ℝ :=
  baseProd B v o l + (if v ∈ S then ε * γ v * deltaProd B v o l else 0)

lemma combPV_pos (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2) (v : V) (o l) :
    0 < combPV B γ ε v o l := by
  unfold combPV
  have hb := baseProd_pos B v o l
  split_ifs with hv
  · have hd := abs_deltaProd_le B hv o l
    have h1 : |ε * γ v * deltaProd B v o l| ≤ 1 / 2 * baseProd B v o l := by
      rw [abs_mul]
      exact mul_le_mul (hγ v) hd (abs_nonneg _) (by norm_num)
    have h2 := neg_abs_le (ε * γ v * deltaProd B v o l)
    linarith
  · linarith

/-- **Combined model** `M_γ` of a family of blocks. -/
noncomputable def combModel (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2)
    (hnorm : ∃ i₀, ∀ s ∈ S, ∀ (o : ∀ v, (B i₀).Dom v) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0) :
    CausalModel G (combDom B) where
  DomU u := ∀ i, (B i).DomU u
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := inferInstance
  pU u x := ∏ i, (B i).pU u (x i)
  pU_nonneg u x := (Finset.prod_pos (fun i _ => (B i).pU_pos u (x i))).le
  pU_sum_one u :=
    (Fintype.prod_sum (fun i x => (B i).pU u x)).symm.trans
      (Finset.prod_eq_one (fun i _ => (B i).pU_sum u))
  pV v o l := combPV B γ ε v o l
  pV_nonneg v o l := (combPV_pos B γ ε hγ v o l).le
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    unfold combPV baseProd deltaProd
    have hb : ∀ i, (B i).base v (projO B i o₁) (projL B i l₁) =
        (B i).base v (projO B i o₂) (projL B i l₂) := fun i =>
      (B i).base_local v _ _ _ _ (congrFun hv i) (fun w hw => congrFun (hdir w hw) i)
        (fun u hu => congrFun (hlat u hu) i)
    have hd : ∀ i, (B i).delta v (projO B i o₁) (projL B i l₁) =
        (B i).delta v (projO B i o₂) (projL B i l₂) := fun i =>
      (B i).delta_local v _ _ _ _ (congrFun hv i) (fun w hw => congrFun (hdir w hw) i)
        (fun u hu => congrFun (hlat u hu) i)
    simp only [hb, hd]
  pV_sum_one v o l := by
    obtain ⟨i₀, hi₀⟩ := hnorm
    unfold combPV baseProd deltaProd
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x : (combDom B).Dom v,
        ∏ i, (B i).base v (projO B i (Function.update o v x)) (projL B i l) = 1 := by
      simp only [projO_update]
      exact (Fintype.prod_sum (fun i (y : (B i).Dom v) =>
        (B i).base v (Function.update (projO B i o) v y) (projL B i l))).symm.trans
        (Finset.prod_eq_one (fun i _ => (B i).base_sum v _ _))
    have h2 : ∑ x : (combDom B).Dom v,
        (if v ∈ S then ε * γ v *
          ∏ i, (B i).delta v (projO B i (Function.update o v x)) (projL B i l) else 0) = 0 := by
      split_ifs with hv
      · rw [← Finset.mul_sum]
        simp only [projO_update]
        rw [show (∑ x : (combDom B).Dom v, ∏ i,
            (B i).delta v (Function.update (projO B i o) v (x i)) (projL B i l)) =
            ∏ i, ∑ y : (B i).Dom v, (B i).delta v (Function.update (projO B i o) v y) (projL B i l)
          from (Fintype.prod_sum (fun i (y : (B i).Dom v) =>
            (B i).delta v (Function.update (projO B i o) v y) (projL B i l))).symm]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀ v hv _ _), mul_zero]
      · simp
    rw [h1, h2, add_zero]

lemma combModel_pos (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2) (hnorm) :
    (combModel B γ ε hγ hnorm).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro lat _
  apply mul_pos
  · exact Finset.prod_pos (fun v _ => combPV_pos B γ ε hγ v obs lat)
  · exact Finset.prod_pos (fun u _ => Finset.prod_pos (fun i _ => (B i).pU_pos u _))

/-- Product over `univ \ Y` of the combined kernels, expanded over perturbation sets `T`. -/
lemma prod_combPV_expand (γ : V → ℝ) (ε : ℝ) (Y : Finset V) (o : ObsAssign (combDom B))
    (l : ∀ u, ∀ i, (B i).DomU u) :
    ∏ v ∈ Finset.univ \ Y, combPV B γ ε v o l =
    ∑ T ∈ (Finset.univ \ Y).powerset, (∏ v ∈ T, if v ∈ S then ε * γ v else 0) *
      ∏ i, ∏ v ∈ Finset.univ \ Y, (B i).kern T v (projO B i o) (projL B i l) := by
  have hsplit : ∀ v, combPV B γ ε v o l =
      (if v ∈ S then ε * γ v else 0) * deltaProd B v o l + baseProd B v o l := by
    intro v; unfold combPV; split_ifs <;> ring
  simp only [hsplit]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powerset] at hT
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 1
  rw [Finset.prod_comm]
  have hk : ∀ v, ∏ i, (B i).kern T v (projO B i o) (projL B i l) =
      if v ∈ T then deltaProd B v o l else baseProd B v o l := by
    intro v; unfold Block.kern deltaProd baseProd; split_ifs <;> rfl
  simp only [hk]
  rw [Finset.prod_ite]
  have hf1 : (Finset.univ \ Y).filter (fun v => v ∈ T) = T := by
    rw [Finset.filter_mem_eq_inter]; exact Finset.inter_eq_right.mpr hT
  have hf2 : (Finset.univ \ Y).filter (fun v => v ∉ T) = (Finset.univ \ Y) \ T :=
    (Finset.sdiff_eq_filter _ _).symm
  rw [hf1, hf2]

/-- **Block factorization of the perturbation** (Lemma 1 of the proof). -/
theorem QXY_comb_expand (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2) (hnorm)
    (X Y : Finset V) (obs : ObsAssign (combDom B)) :
    (combModel B γ ε hγ hnorm).QXY X Y obs =
    ∑ T ∈ (Finset.univ \ Y).powerset, (∏ v ∈ T, if v ∈ S then ε * γ v else 0) *
      ∏ i, (B i).Phi T X Y (projO B i obs) := by
  unfold CausalModel.QXY CausalModel.Q
  show ∑ obs' ∈ Finset.univ.filter (fun obs' => AgreeOn (X ∪ Y) obs' obs),
      ∑ lat : (∀ u, ∀ i, (B i).DomU u),
        (∏ v ∈ Finset.univ \ Y, combPV B γ ε v obs' lat) * ∏ u, ∏ i, (B i).pU u (lat u i) = _
  rw [Finset.sum_filter]
  -- Step 1: expand every summand over `T`.
  have hstep : ∀ obs' : ObsAssign (combDom B),
      (if AgreeOn (X ∪ Y) obs' obs then
        ∑ lat : (∀ u, ∀ i, (B i).DomU u),
          (∏ v ∈ Finset.univ \ Y, combPV B γ ε v obs' lat) * ∏ u, ∏ i, (B i).pU u (lat u i)
       else 0) =
      ∑ T ∈ (Finset.univ \ Y).powerset, (∏ v ∈ T, if v ∈ S then ε * γ v else 0) *
        ((∏ i, (if ∀ v ∈ X ∪ Y, projO B i obs' v = projO B i obs v then (1 : ℝ) else 0)) *
          ∑ lat : (∀ u, ∀ i, (B i).DomU u), ∏ i,
            ((∏ v ∈ Finset.univ \ Y, (B i).kern T v (projO B i obs') (projL B i lat)) *
              ∏ u, (B i).pU u (projL B i lat u))) := by
    intro obs'
    have hind : (∏ i, (if ∀ v ∈ X ∪ Y, projO B i obs' v = projO B i obs v then (1 : ℝ) else 0)) =
        if AgreeOn (X ∪ Y) obs' obs then 1 else 0 := by
      rw [Finset.prod_boole]
      congr 1
      apply propext
      constructor
      · intro h v hv; funext i; exact h i (Finset.mem_univ _) v hv
      · intro h i _ v hv; simp only [projO]; rw [h v hv]
    rw [hind]
    split_ifs with hag
    · simp only [one_mul]
      simp only [prod_combPV_expand, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro lat _
      rw [Finset.prod_mul_distrib, mul_assoc]
      congr 2
      exact Finset.prod_comm
    · simp
  simp only [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.mul_sum]
  congr 1
  -- Step 2: Fubini over blocks (latents, then observations).
  have hlat : ∀ obs' : ObsAssign (combDom B),
      ∑ lat : (∀ u, ∀ i, (B i).DomU u), ∏ i,
        ((∏ v ∈ Finset.univ \ Y, (B i).kern T v (projO B i obs') (projL B i lat)) *
          ∏ u, (B i).pU u (projL B i lat u)) =
      ∏ i, ∑ l : (∀ u, (B i).DomU u),
        (∏ v ∈ Finset.univ \ Y, (B i).kern T v (projO B i obs') l) * ∏ u, (B i).pU u (l u) := by
    intro obs'
    exact sum_prod_pi (α := fun i u => (B i).DomU u)
      (fun i l => (∏ v ∈ Finset.univ \ Y, (B i).kern T v (projO B i obs') l) *
        ∏ u, (B i).pU u (l u))
  simp only [hlat, ← Finset.prod_mul_distrib]
  exact sum_prod_pi (α := fun i v => (B i).Dom v)
    (fun i o' => (if ∀ v ∈ X ∪ Y, o' v = projO B i obs v then (1 : ℝ) else 0) *
      ∑ l : (∀ u, (B i).DomU u),
        (∏ v ∈ Finset.univ \ Y, (B i).kern T v o' l) * ∏ u, (B i).pU u (l u))

end Combined

/-! ### 4. Glue: killing blocks imply non-identifiability -/

section Glue

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- **Glue theorem.** -/
theorem not_PGIdentifiable_of_blocks {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Block G S)
    {𝒟 : Finset (Finset V × Finset V)} {s₀ : V} (hs₀ : s₀ ∈ S) (i₀ : ι)
    (hnorm : ∀ s ∈ S, ∀ (o : ∀ v, (B i₀).Dom v) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0)
    (hK1 : ∀ p ∈ 𝒟, ∀ T ⊆ Finset.univ \ p.2, T ⊆ S → s₀ ∈ T →
      ∃ i, ∀ o, (B i).Phi T p.1 p.2 o = 0)
    (hK2 : ∀ T ⊆ S, s₀ ∈ T → T ≠ S → ∃ i, ∀ o, (B i).Phi T S (Finset.univ \ S) o = 0)
    (hN : ∀ i, ∃ o, (B i).Phi S S (Finset.univ \ S) o ≠ 0) :
    ¬ PGIdentifiable G 𝒟 S (Finset.univ \ S) := by
  intro hid
  let γp : V → ℝ := fun _ => 1
  let γm : V → ℝ := fun v => if v = s₀ then -1 else 1
  have hγp : ∀ v, |(1 / 2 : ℝ) * γp v| ≤ 1 / 2 := fun v => by norm_num [γp]
  have hγm : ∀ v, |(1 / 2 : ℝ) * γm v| ≤ 1 / 2 := fun v => by
    simp only [γm]; split_ifs <;> norm_num
  have hn : ∃ i₀, ∀ s ∈ S, ∀ (o : ∀ v, (B i₀).Dom v) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0 := ⟨i₀, hnorm⟩
  let Mp := combModel B γp (1 / 2) hγp hn
  let Mm := combModel B γm (1 / 2) hγm hn
  have hcoef : ∀ T : Finset V, s₀ ∉ T →
      (∏ v ∈ T, if v ∈ S then (1 / 2 : ℝ) * γp v else 0) =
      ∏ v ∈ T, if v ∈ S then (1 / 2 : ℝ) * γm v else 0 := by
    intro T hT
    apply Finset.prod_congr rfl
    intro v hv
    have : v ≠ s₀ := fun h => hT (h ▸ hv)
    simp [γp, γm, this]
  have hagree : ∀ p ∈ 𝒟, ∀ obs, Mp.QXY p.1 p.2 obs = Mm.QXY p.1 p.2 obs := by
    intro p hp obs
    simp only [Mp, Mm, QXY_comb_expand]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.mem_powerset] at hT
    by_cases hTS : T ⊆ S
    · by_cases hs0 : s₀ ∈ T
      · obtain ⟨i, hi⟩ := hK1 p hp T hT hTS hs0
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi _)]
        simp
      · rw [hcoef T hs0]
    · obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.mp hTS
      rw [Finset.prod_eq_zero hvT (by simp [hvS]), Finset.prod_eq_zero hvT (by simp [hvS])]
  let obs : ObsAssign (combDom B) := fun v i => (hN i).choose v
  have hdiff := hid (combDom B) Mp Mm (combModel_pos B _ _ hγp hn) (combModel_pos B _ _ hγm hn)
    hagree obs
  simp only [Mp, Mm, QXY_comb_expand] at hdiff
  have hSS : Finset.univ \ (Finset.univ \ S) = S :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  rw [hSS] at hdiff
  have hPhi : ∏ i, (B i).Phi S S (Finset.univ \ S) (projO B i obs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hN i).choose_spec)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hdiff
  rw [Finset.sum_eq_single S] at hdiff
  · -- the `T = S` term is nonzero
    rw [← sub_mul] at hdiff
    rcases mul_eq_zero.mp hdiff with h | h
    · rw [← Finset.mul_prod_erase S _ hs₀, ← Finset.mul_prod_erase S _ hs₀] at h
      have herase := hcoef (S.erase s₀) (Finset.notMem_erase s₀ S)
      rw [herase] at h
      have hpos : 0 < ∏ v ∈ S.erase s₀, (if v ∈ S then (1 / 2 : ℝ) * γm v else 0) := by
        apply Finset.prod_pos
        intro v hv
        have hvS : v ∈ S := Finset.mem_of_mem_erase hv
        have hne : v ≠ s₀ := Finset.ne_of_mem_erase hv
        simp [γm, hvS, hne]
      simp only [γp, γm, hs₀, if_true] at h
      nlinarith
    · exact hPhi h
  · intro T hT hTne
    rw [Finset.mem_powerset] at hT
    by_cases hs0 : s₀ ∈ T
    · obtain ⟨i, hi⟩ := hK2 T hT hs0 hTne
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi _)]
      simp
    · rw [hcoef T hs0]; simp
  · intro h; exact absurd (Finset.mem_powerset_self S) h

end Glue

/-! ### 5. The parity block -/

section Parity

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- Walsh character `χ(b) = (-1)^b`. -/
def chi (b : Bool) : ℝ := if b then -1 else 1

lemma chi_not (b : Bool) : chi (!b) = - chi b := by cases b <;> simp [chi]

lemma chi_mul_self (b : Bool) : chi b * chi b = 1 := by cases b <;> simp [chi]

lemma abs_prod_chi {α : Type} (s : Finset α) (f : α → Bool) : |∏ a ∈ s, chi (f a)| = 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro a _
  cases f a <;> simp [chi]

/-- Flipping one Boolean coordinate. -/
def flipAt {α : Type} [DecidableEq α] (a : α) : (α → Bool) ≃ (α → Bool) where
  toFun f := Function.update f a (!f a)
  invFun f := Function.update f a (!f a)
  left_inv f := by
    funext x; by_cases h : x = a
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv f := by
    funext x; by_cases h : x = a
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma prod_chi_flipAt {α : Type} [DecidableEq α] (s : Finset α) (f : α → Bool) (a : α) :
    ∏ x ∈ s, chi (flipAt a f x) = (if a ∈ s then -1 else 1) * ∏ x ∈ s, chi (f x) := by
  by_cases ha : a ∈ s
  · rw [if_pos ha, ← Finset.mul_prod_erase s _ ha, ← Finset.mul_prod_erase s _ ha]
    have hrest : ∏ x ∈ s.erase a, chi (flipAt a f x) = ∏ x ∈ s.erase a, chi (f x) := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [flipAt, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hrest]
    simp [flipAt, chi_not]
  · rw [if_neg ha, one_mul]
    apply Finset.prod_congr rfl
    intro x hx
    have : x ≠ a := fun h => ha (h ▸ hx)
    simp [flipAt, Function.update_of_ne this]

/-- Chosen child in `S` of an outside parent. -/
noncomputable def childOf (G : SemiMarkovianGraph V U) (S : Finset V) (p : V) : V :=
  if h : ∃ s ∈ S, G.dir p s then h.choose else p

lemma childOf_spec {p : V} (hp : p ∈ paOut G S) :
    childOf G S p ∈ S ∧ G.dir p (childOf G S p) := by
  have h : ∃ s ∈ S, G.dir p s := (Finset.mem_filter.mp hp).2.2
  unfold childOf
  rw [dif_pos h]
  exact h.choose_spec

/-- Owner in `S` of a vertex of `S ∪ paOut S`. -/
noncomputable def owner (G : SemiMarkovianGraph V U) (S : Finset V) (v : V) : V :=
  if v ∈ S then v else childOf G S v

lemma owner_mem {v : V} (hv : v ∈ S ∪ paOut G S) : owner G S v ∈ S := by
  unfold owner
  split_ifs with h
  · exact h
  · rcases Finset.mem_union.mp hv with h' | h'
    · exact absurd h' h
    · exact (childOf_spec h').1

/-- Observed coordinates read by `δ_P(s)`. -/
noncomputable def parSet (G : SemiMarkovianGraph V U) (S : Finset V) (s : V) : Finset V :=
  (S ∪ paOut G S).filter (fun v => owner G S v = s)

/-- Latent coordinates read by `δ_P(s)`. -/
def latSet (G : SemiMarkovianGraph V U) (S : Finset V) (s : V) : Finset U :=
  (G.uIn S).filter (fun u => G.uHasChild u s)

lemma mem_parSet_dir {s w : V} (hw : w ∈ parSet G S s) (hws : w ≠ s) : G.dir w s := by
  rcases Finset.mem_filter.mp hw with ⟨hwU, hown⟩
  unfold owner at hown
  split_ifs at hown with hwS
  · exact absurd hown hws
  · rcases Finset.mem_union.mp hwU with h | h
    · exact absurd h hwS
    · exact hown ▸ (childOf_spec h).2

/-- **The parity block `P`.** -/
noncomputable def parityBlock (G : SemiMarkovianGraph V U) (S : Finset V) : Block G S where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  ne _ := ⟨false⟩
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  neU _ := ⟨false⟩
  pU _ _ := 1 / 2
  pU_pos _ _ := by norm_num
  pU_sum _ := by
    show ∑ _x : Bool, (1 / 2 : ℝ) = 1
    rw [Fintype.sum_bool]; norm_num
  base _ _ _ := 1 / 2
  base_pos _ _ _ := by norm_num
  base_local _ _ _ _ _ _ _ _ := rfl
  base_sum _ _ _ := by
    show ∑ _x : Bool, (1 / 2 : ℝ) = 1
    rw [Fintype.sum_bool]; norm_num
  delta s o l := 1 / 2 * (∏ v ∈ parSet G S s, chi (o v)) * ∏ u ∈ latSet G S s, chi (l u)
  delta_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    have h1 : ∏ w ∈ parSet G S v, chi (o₁ w) = ∏ w ∈ parSet G S v, chi (o₂ w) := by
      apply Finset.prod_congr rfl
      intro w hw
      by_cases hwv : w = v
      · rw [hwv, hv]
      · rw [hdir w (mem_parSet_dir hw hwv)]
    have h2 : ∏ u ∈ latSet G S v, chi (l₁ u) = ∏ u ∈ latSet G S v, chi (l₂ u) := by
      apply Finset.prod_congr rfl
      intro u hu
      rw [hlat u (Finset.mem_filter.mp hu).2]
    rw [h1, h2]
  delta_le s _ o l := by
    rw [abs_mul, abs_mul, abs_prod_chi, abs_prod_chi]
    norm_num

lemma parity_delta (s : V) (o : V → Bool) (l : U → Bool) :
    (parityBlock G S).delta s o l =
      1 / 2 * (∏ v ∈ parSet G S s, chi (o v)) * ∏ u ∈ latSet G S s, chi (l u) := rfl

lemma parity_base (v : V) (o : V → Bool) (l : U → Bool) :
    (parityBlock G S).base v o l = 1 / 2 := rfl

lemma parity_norm_aux (s : V) (hs : s ∈ S) (o : V → Bool) (l : U → Bool) :
    ∑ x : Bool, 1 / 2 * (∏ v ∈ parSet G S s, chi (Function.update o s x v)) *
      ∏ u ∈ latSet G S s, chi (l u) = 0 := by
  have hsP : s ∈ parSet G S s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hs, ?_⟩
    simp [owner, hs]
  have key : ∀ x : Bool, 1 / 2 * (∏ v ∈ parSet G S s, chi (Function.update o s x v)) *
      ∏ u ∈ latSet G S s, chi (l u) =
      chi x * (1 / 2 * (∏ v ∈ (parSet G S s).erase s, chi (o v)) *
        ∏ u ∈ latSet G S s, chi (l u)) := by
    intro x
    rw [← Finset.mul_prod_erase _ _ hsP]
    have hrest : ∏ v ∈ (parSet G S s).erase s, chi (Function.update o s x v) =
        ∏ v ∈ (parSet G S s).erase s, chi (o v) := by
      apply Finset.prod_congr rfl
      intro v hv
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [hrest, Function.update_self]
    ring
  rw [Fintype.sum_bool, key, key]
  simp [chi]

/-- Normalization of the parity block's signed kernels. -/
lemma parity_norm : ∀ s ∈ S, ∀ (o : ∀ v, (parityBlock G S).Dom v) l,
    ∑ x : (parityBlock G S).Dom s, (parityBlock G S).delta s (Function.update o s x) l = 0 :=
  fun s hs o l => parity_norm_aux s hs o l

/-- Connectivity: a nonempty proper subset `T ⊊ S` is crossed by some `u ∈ uIn S`. -/
lemma exists_crossing (hS : G.IsSingleCComp S) {T : Finset V} (hTS : T ⊆ S)
    (hTne : T.Nonempty) (hT : T ≠ S) :
    ∃ u ∈ G.uIn S, ∃ a ∈ T, ∃ b ∉ T,
      (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a) := by
  rcases hTne with ⟨x, hxT⟩
  have hSK : (S \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hT (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp h))
  rcases hSK with ⟨y, hy⟩
  have hyS := (Finset.mem_sdiff.mp hy).1
  have hyT := (Finset.mem_sdiff.mp hy).2
  have hpath := (G.mem_ccompOf_iff.mp (hS.2 x (hTS hxT) y hyS)).2
  have key : ∀ z, Relation.ReflTransGen (G.biAdjIn S) x z → z ∉ T →
      ∃ u ∈ G.uIn S, ∃ a ∈ T, ∃ b ∉ T,
        (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a) := by
    intro z hp
    induction hp with
    | refl => intro h; exact absurd hxT h
    | @tail c d _ hcd ih =>
      intro hdT
      by_cases hcT : c ∈ T
      · rcases hcd with ⟨hcS, hdS, u, hu⟩
        have huS : u ∈ G.uIn S := by
          simp only [SemiMarkovianGraph.uIn, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hcS, h2 ▸ hdS⟩
          · exact ⟨h1 ▸ hdS, h2 ▸ hcS⟩
        exact ⟨u, huS, c, hcT, d, hdT, hu⟩
      · exact ih hcT
  exact key y hpath hyT

/-- **Parity block, (a)**: every nonempty proper `T ⊊ S` is killed, for every input. -/
theorem parity_kill_proper (hS : G.IsSingleCComp S) {T X Y : Finset V} (hTS : T ⊆ S)
    (hTY : T ⊆ Finset.univ \ Y) (hTne : T.Nonempty) (hT : T ≠ S) (o : V → Bool) :
    (parityBlock G S).Phi T X Y o = 0 := by
  obtain ⟨u, huS, a, haT, b, hbT, hab⟩ := exists_crossing hS hTS hTne hT
  unfold Block.Phi
  apply Finset.sum_eq_zero
  intro o' _
  apply mul_eq_zero_of_right
  show ∑ l : U → Bool, (∏ v ∈ Finset.univ \ Y, (parityBlock G S).kern T v o' l) *
      ∏ u, (parityBlock G S).pU u (l u) = 0
  apply sum_eq_zero_of_equiv_neg (flipAt u)
  intro l
  beta_reduce
  have hk : ∀ v, (parityBlock G S).kern T v o' (flipAt u l) =
      (if v ∈ T ∧ G.uHasChild u v then (-1 : ℝ) else 1) * (parityBlock G S).kern T v o' l := by
    intro v
    unfold Block.kern
    by_cases hvT : v ∈ T
    · rw [if_pos hvT, if_pos hvT]
      show 1 / 2 * (∏ w ∈ parSet G S v, chi (o' w)) * ∏ x ∈ latSet G S v, chi (flipAt u l x) =
        (if v ∈ T ∧ G.uHasChild u v then (-1 : ℝ) else 1) *
          (1 / 2 * (∏ w ∈ parSet G S v, chi (o' w)) * ∏ x ∈ latSet G S v, chi (l x))
      rw [prod_chi_flipAt]
      have hmem : u ∈ latSet G S v ↔ G.uHasChild u v := by
        simp [latSet, huS]
      by_cases hc : G.uHasChild u v
      · rw [if_pos (hmem.mpr hc), if_pos ⟨hvT, hc⟩]; ring
      · rw [if_neg (fun h => hc (hmem.mp h)), if_neg (fun h => hc h.2)]; ring
    · rw [if_neg hvT, if_neg hvT, if_neg (fun h => hvT h.1), one_mul]
      rfl
  have hfilt : (Finset.univ \ Y).filter (fun v => v ∈ T ∧ G.uHasChild u v) = {a} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      (Finset.mem_sdiff.mp (hTY haT)).2⟩, haT, ?_⟩, ?_⟩
    · rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · intro v hv
      obtain ⟨_, hvT, h⟩ := Finset.mem_filter.mp hv
      unfold SemiMarkovianGraph.uHasChild at h
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h
      · exact h.symm.trans h1
      · exact absurd (by rw [← h2, h]; exact hvT) hbT
      · exact absurd (by rw [← h1, h]; exact hvT) hbT
      · exact h.symm.trans h2
  have hpU : ∀ l' : U → Bool, ∏ u, (parityBlock G S).pU u (l' u) = ∏ _u : U, (1 / 2 : ℝ) :=
    fun _ => rfl
  rw [hpU, hpU]
  simp only [hk]
  rw [prod_sign_mul hfilt]
  ring

/-- **Parity block, (b)**: `T = S` is killed whenever some `z ∈ S ∪ paOut S` is marginalized. -/
theorem parity_kill_marg {X Y : Finset V} (hSY : S ⊆ Finset.univ \ Y) {z : V}
    (hz : z ∈ S ∪ paOut G S) (hzXY : z ∉ X ∪ Y) (o : V → Bool) :
    (parityBlock G S).Phi S X Y o = 0 := by
  unfold Block.Phi
  show ∑ o' : V → Bool, (if ∀ v ∈ X ∪ Y, o' v = o v then (1 : ℝ) else 0) *
    ∑ l : U → Bool, (∏ v ∈ Finset.univ \ Y, (parityBlock G S).kern S v o' l) *
      ∏ _u : U, (1 / 2 : ℝ) = 0
  apply sum_eq_zero_of_equiv_neg (flipAt z)
  intro o'
  have hind : (∀ v ∈ X ∪ Y, flipAt z o' v = o v) ↔ (∀ v ∈ X ∪ Y, o' v = o v) := by
    constructor <;> intro h v hv
    · have hvz : v ≠ z := fun h' => hzXY (h' ▸ hv)
      have := h v hv
      simpa [flipAt, Function.update_of_ne hvz] using this
    · have hvz : v ≠ z := fun h' => hzXY (h' ▸ hv)
      simpa [flipAt, Function.update_of_ne hvz] using h v hv
  have hk : ∀ v (l : U → Bool), (parityBlock G S).kern S v (flipAt z o') l =
      (if v ∈ S ∧ owner G S z = v then (-1 : ℝ) else 1) * (parityBlock G S).kern S v o' l := by
    intro v l
    unfold Block.kern
    by_cases hvS : v ∈ S
    · rw [if_pos hvS, if_pos hvS]
      show 1 / 2 * (∏ w ∈ parSet G S v, chi (flipAt z o' w)) * ∏ x ∈ latSet G S v, chi (l x) =
        (if v ∈ S ∧ owner G S z = v then (-1 : ℝ) else 1) *
          (1 / 2 * (∏ w ∈ parSet G S v, chi (o' w)) * ∏ x ∈ latSet G S v, chi (l x))
      rw [prod_chi_flipAt]
      have hmem : z ∈ parSet G S v ↔ owner G S z = v := by
        unfold parSet
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
      by_cases hc : owner G S z = v
      · rw [if_pos (hmem.mpr hc), if_pos ⟨hvS, hc⟩]; ring
      · rw [if_neg (fun h => hc (hmem.mp h)), if_neg (fun h => hc h.2)]; ring
    · rw [if_neg hvS, if_neg hvS, if_neg (fun h => hvS h.1), one_mul]
      rfl
  have hfilt : (Finset.univ \ Y).filter (fun v => v ∈ S ∧ owner G S z = v) = {owner G S z} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨hSY (owner_mem hz), owner_mem hz, rfl⟩, ?_⟩
    intro v hv
    exact ((Finset.mem_filter.mp hv).2.2).symm
  by_cases hc : ∀ v ∈ X ∪ Y, o' v = o v
  · rw [if_pos (hind.mpr hc), if_pos hc, one_mul, one_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [hk]
    rw [prod_sign_mul hfilt]
    ring
  · rw [if_neg (fun h => hc (hind.mp h)), if_neg hc]
    simp

/-- `∏_{s∈S} ∏_{u ∈ latSet s} χ(l_u) = 1`: each `u ∈ uIn S` appears exactly twice. -/
lemma prod_latSet_chi (l : U → Bool) :
    ∏ v ∈ S, ∏ u ∈ latSet G S v, chi (l u) = 1 := by
  have h1 : ∀ v, ∏ u ∈ latSet G S v, chi (l u) =
      ∏ u ∈ G.uIn S, (if G.uHasChild u v then chi (l u) else 1) := by
    intro v; unfold latSet; rw [Finset.prod_filter]
  simp only [h1]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro u hu
  rw [← Finset.prod_filter]
  have hu' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := by
    simpa [SemiMarkovianGraph.uIn] using hu
  have hfilt : S.filter (fun v => G.uHasChild u v) = {G.uChild₁ u, G.uChild₂ u} := by
    apply Finset.Subset.antisymm
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with h | h
      · exact Finset.mem_insert.mpr (Or.inl h.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h.symm))
    · intro v hv
      rcases Finset.mem_insert.mp hv with h | h
      · exact Finset.mem_filter.mpr ⟨h ▸ hu'.1, Or.inl h.symm⟩
      · have h' := Finset.mem_singleton.mp h
        exact Finset.mem_filter.mpr ⟨h' ▸ hu'.2, Or.inr h'.symm⟩
  rw [hfilt, Finset.prod_insert (by simpa using G.uChild_ne u), Finset.prod_singleton]
  exact chi_mul_self _

/-- **Parity block, (c)**: nonvanishing on the target `Q[S]`. -/
theorem parity_target_ne :
    ∃ o, (parityBlock G S).Phi S S (Finset.univ \ S) o ≠ 0 := by
  refine ⟨(fun _ => false : V → Bool), ?_⟩
  unfold Block.Phi
  have hSS : Finset.univ \ (Finset.univ \ S) = S :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
  show ∑ o' : V → Bool, (if ∀ v ∈ S ∪ (Finset.univ \ S), o' v = false then (1 : ℝ) else 0) *
    ∑ l : U → Bool, (∏ v ∈ Finset.univ \ (Finset.univ \ S), (parityBlock G S).kern S v o' l) *
      ∏ _u : U, (1 / 2 : ℝ) ≠ 0
  rw [Finset.sum_eq_single (fun _ => false : V → Bool)]
  · rw [if_pos (fun _ _ => rfl), one_mul, hSS]
    apply ne_of_gt
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro l _
    have hk : ∀ v ∈ S, (parityBlock G S).kern S v (fun _ => false) l =
        1 / 2 * ∏ u ∈ latSet G S v, chi (l u) := by
      intro v hv
      unfold Block.kern
      rw [if_pos hv]
      show 1 / 2 * (∏ w ∈ parSet G S v, chi false) * ∏ x ∈ latSet G S v, chi (l x) = _
      simp [chi]
    rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, prod_latSet_chi]
    positivity
  · intro o' _ hne
    rw [if_neg]
    · simp
    · intro h
      apply hne
      funext v
      exact h v (by simp)
  · intro h; exact absurd (Finset.mem_univ _) h

end Parity

/-! ### 6a. Flat Walsh–Hadamard hedge algebra (graph-free core of the hedge block)

After pulling out constant factors, the integrand of a hedge block's functional is a product of
two-option nodes `a_n χ_{R_n}(x) + b_n χ_{Q_n}(x)` over a flat bit vector `x : K → Bool`, summed
over the bits in `M` (marginalized vertices and latents) with the remaining bits fixed to `o`.
Relay bits, root bits and `R_u` bits each occur in exactly two nodes, so every choice set
`∅ ≠ A ≠ N` is killed by an odd summed bit, and the two survivors cancel. -/

section Flat

variable {K N : Type} [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]

/-- Walsh character of a bit set. -/
def chiSet (F : Finset K) (x : K → Bool) : ℝ := ∏ m ∈ F, chi (x m)

lemma chiSet_flip (F : Finset K) (x : K → Bool) (m : K) :
    chiSet F (flipAt m x) = (if m ∈ F then -1 else 1) * chiSet F x :=
  prod_chi_flipAt F x m

/-- The flat hedge sum. -/
noncomputable def flatSum (R Q : N → Finset K) (a b : N → ℝ) (M : Finset K) (o : K → Bool) : ℝ :=
  ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) *
    ∏ n, (a n * chiSet (R n) x + b n * chiSet (Q n) x)

/-- Occurrence count of bit `m` in the options chosen by `A` (X-option on `A`, other option off `A`). -/
def cnt (R Q : N → Finset K) (A : Finset N) (m : K) : ℕ :=
  (A.filter (fun n => m ∈ R n)).card + ((Finset.univ \ A).filter (fun n => m ∈ Q n)).card

lemma prod_sign_flip (A : Finset N) (c : N → ℝ) (F : N → Finset K) (x : K → Bool) (m : K) :
    ∏ n ∈ A, c n * chiSet (F n) (flipAt m x) =
      (-1) ^ (A.filter (fun n => m ∈ F n)).card * ∏ n ∈ A, c n * chiSet (F n) x := by
  simp only [chiSet_flip]
  rw [show ∏ n ∈ A, c n * ((if m ∈ F n then -1 else 1) * chiSet (F n) x) =
      (∏ n ∈ A, (if m ∈ F n then (-1 : ℝ) else 1)) * ∏ n ∈ A, c n * chiSet (F n) x by
    rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro n _; ring]
  rw [← Finset.prod_filter, Finset.prod_const]

/-- A choice set with an odd summed bit contributes zero. -/
lemma flat_term_zero (R Q : N → Finset K) (a b : N → ℝ) (M : Finset K) (o : K → Bool)
    (A : Finset N) {m : K} (hm : m ∈ M) (hodd : Odd (cnt R Q A m)) :
    ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) *
      ((∏ n ∈ A, a n * chiSet (R n) x) * ∏ n ∈ Finset.univ \ A, b n * chiSet (Q n) x) = 0 := by
  apply sum_eq_zero_of_equiv_neg (flipAt m)
  intro x
  have hfix : ∀ m' ∉ M, flipAt m x m' = x m' := fun m' hm' => by
    have : m' ≠ m := fun h => hm' (h ▸ hm)
    simp [flipAt, Function.update_of_ne this]
  have hind : (∀ m' ∉ M, flipAt m x m' = o m') ↔ (∀ m' ∉ M, x m' = o m') := by
    constructor
    · intro h m' hm'; rw [← hfix m' hm']; exact h m' hm'
    · intro h m' hm'; rw [hfix m' hm']; exact h m' hm'
  rw [prod_sign_flip, prod_sign_flip]
  have hsign : ((-1 : ℝ) ^ (A.filter (fun n => m ∈ R n)).card) *
      (-1) ^ ((Finset.univ \ A).filter (fun n => m ∈ Q n)).card = -1 := by
    rw [← pow_add]; exact hodd.neg_one_pow
  by_cases hc : ∀ m' ∉ M, x m' = o m'
  · rw [if_pos (hind.mpr hc), if_pos hc, one_mul, one_mul]
    rw [show ((-1 : ℝ) ^ (A.filter (fun n => m ∈ R n)).card * ∏ n ∈ A, a n * chiSet (R n) x) *
        ((-1) ^ ((Finset.univ \ A).filter (fun n => m ∈ Q n)).card *
          ∏ n ∈ Finset.univ \ A, b n * chiSet (Q n) x) =
        ((-1 : ℝ) ^ (A.filter (fun n => m ∈ R n)).card *
          (-1) ^ ((Finset.univ \ A).filter (fun n => m ∈ Q n)).card) *
        ((∏ n ∈ A, a n * chiSet (R n) x) * ∏ n ∈ Finset.univ \ A, b n * chiSet (Q n) x) by ring,
      hsign]
    ring
  · rw [if_neg (fun h => hc (hind.mp h)), if_neg hc]; ring

lemma flatSum_expand (R Q : N → Finset K) (a b : N → ℝ) (M : Finset K) (o : K → Bool) :
    flatSum R Q a b M o = ∑ A ∈ (Finset.univ : Finset N).powerset,
      ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) *
        ((∏ n ∈ A, a n * chiSet (R n) x) * ∏ n ∈ Finset.univ \ A, b n * chiSet (Q n) x) := by
  unfold flatSum
  simp only [Finset.prod_add, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Flat hedge killing.** If every proper nonempty choice set has an odd summed bit, the two
surviving characters agree pointwise, and `∏ a + ∏ b = 0`, the flat hedge sum vanishes. -/
theorem flat_kill (R Q : N → Finset K) (a b : N → ℝ) (M : Finset K) (o : K → Bool)
    (hodd : ∀ A : Finset N, A.Nonempty → A ≠ Finset.univ → ∃ m ∈ M, Odd (cnt R Q A m))
    (heven : ∀ x : K → Bool, ∏ n, chiSet (R n) x = ∏ n, chiSet (Q n) x)
    (hab : ∏ n, a n + ∏ n, b n = 0) :
    flatSum R Q a b M o = 0 := by
  have hne : (∅ : Finset N) ≠ Finset.univ := by
    intro h
    have hu : (Finset.univ : Finset N) = ∅ := h.symm
    rw [hu, Finset.prod_empty, Finset.prod_empty] at hab
    norm_num at hab
  rw [flatSum_expand]
  have hsub : ({∅, Finset.univ} : Finset (Finset N)) ⊆ (Finset.univ : Finset N).powerset := by
    intro A hA
    rcases Finset.mem_insert.mp hA with h | h
    · rw [h]; exact Finset.empty_mem_powerset _
    · rw [Finset.mem_singleton.mp h]; exact Finset.mem_powerset_self _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.sdiff_self, one_mul, mul_one,
      Finset.prod_mul_distrib, heven x]
    rw [← mul_add, ← add_mul, show (∏ n, b n) + ∏ n, a n = 0 by linarith [hab]]
    ring
  · intro A _ hA
    have hA1 : A ≠ ∅ := fun h => hA (by rw [h]; exact Finset.mem_insert_self _ _)
    have hA2 : A ≠ Finset.univ := fun h => hA (by rw [h]; simp)
    obtain ⟨m, hm, hodd'⟩ := hodd A (Finset.nonempty_iff_ne_empty.mpr hA1) hA2
    exact flat_term_zero R Q a b M o A hm hodd'

/-- **Flat hedge target value.** If every nonempty choice set has an odd summed bit, only the
all-`b` term survives. -/
theorem flat_target (R Q : N → Finset K) (a b : N → ℝ) (M : Finset K) (o : K → Bool)
    (hodd : ∀ A : Finset N, A.Nonempty → ∃ m ∈ M, Odd (cnt R Q A m)) :
    flatSum R Q a b M o = (∏ n, b n) *
      ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) * ∏ n, chiSet (Q n) x := by
  rw [flatSum_expand]
  have hsub : ({∅} : Finset (Finset N)) ⊆ (Finset.univ : Finset N).powerset := by
    intro A hA; rw [Finset.mem_singleton.mp hA]; exact Finset.empty_mem_powerset _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_singleton, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul, Finset.prod_mul_distrib]
    ring
  · intro A _ hA
    have hA1 : A ≠ ∅ := fun h => hA (by rw [h]; exact Finset.mem_singleton_self _)
    obtain ⟨m, hm, hodd'⟩ := hodd A (Finset.nonempty_iff_ne_empty.mpr hA1)
    exact flat_term_zero R Q a b M o A hm hodd'

end Flat

/-! ### 6a'. Flat algebra over a node finset `L` (nodes and bits share the type `K`) -/

section FlatL

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Flat hedge sum over a finset `L` of two-option nodes. -/
noncomputable def flatSumL (L : Finset K) (Ra Rb : K → Finset K) (a b : K → ℝ) (M : Finset K)
    (o : K → Bool) : ℝ :=
  ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) *
    ∏ n ∈ L, (a n * chiSet (Ra n) x + b n * chiSet (Rb n) x)

/-- Occurrence count of bit `m` for the choice set `A ⊆ L`. -/
def cntL (L : Finset K) (Ra Rb : K → Finset K) (A : Finset K) (m : K) : ℕ :=
  (A.filter (fun n => m ∈ Ra n)).card + ((L \ A).filter (fun n => m ∈ Rb n)).card

lemma flatL_term_zero (L : Finset K) (Ra Rb : K → Finset K) (a b : K → ℝ) (M : Finset K)
    (o : K → Bool) (A : Finset K) {m : K} (hm : m ∈ M) (hodd : Odd (cntL L Ra Rb A m)) :
    ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) *
      ((∏ n ∈ A, a n * chiSet (Ra n) x) * ∏ n ∈ L \ A, b n * chiSet (Rb n) x) = 0 := by
  apply sum_eq_zero_of_equiv_neg (flipAt m)
  intro x
  have hfix : ∀ m' ∉ M, flipAt m x m' = x m' := fun m' hm' => by
    have : m' ≠ m := fun h => hm' (h ▸ hm)
    simp [flipAt, Function.update_of_ne this]
  have hind : (∀ m' ∉ M, flipAt m x m' = o m') ↔ (∀ m' ∉ M, x m' = o m') := by
    constructor
    · intro h m' hm'; rw [← hfix m' hm']; exact h m' hm'
    · intro h m' hm'; rw [hfix m' hm']; exact h m' hm'
  rw [prod_sign_flip, prod_sign_flip]
  have hsign : ((-1 : ℝ) ^ (A.filter (fun n => m ∈ Ra n)).card) *
      (-1) ^ ((L \ A).filter (fun n => m ∈ Rb n)).card = -1 := by
    rw [← pow_add]; exact hodd.neg_one_pow
  by_cases hc : ∀ m' ∉ M, x m' = o m'
  · rw [if_pos (hind.mpr hc), if_pos hc, one_mul, one_mul]
    rw [show ((-1 : ℝ) ^ (A.filter (fun n => m ∈ Ra n)).card * ∏ n ∈ A, a n * chiSet (Ra n) x) *
        ((-1) ^ ((L \ A).filter (fun n => m ∈ Rb n)).card *
          ∏ n ∈ L \ A, b n * chiSet (Rb n) x) =
        ((-1 : ℝ) ^ (A.filter (fun n => m ∈ Ra n)).card *
          (-1) ^ ((L \ A).filter (fun n => m ∈ Rb n)).card) *
        ((∏ n ∈ A, a n * chiSet (Ra n) x) * ∏ n ∈ L \ A, b n * chiSet (Rb n) x) by ring,
      hsign]
    ring
  · rw [if_neg (fun h => hc (hind.mp h)), if_neg hc]; ring

lemma flatSumL_expand (L : Finset K) (Ra Rb : K → Finset K) (a b : K → ℝ) (M : Finset K)
    (o : K → Bool) :
    flatSumL L Ra Rb a b M o = ∑ A ∈ L.powerset,
      ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) *
        ((∏ n ∈ A, a n * chiSet (Ra n) x) * ∏ n ∈ L \ A, b n * chiSet (Rb n) x) := by
  unfold flatSumL
  simp only [Finset.prod_add, Finset.mul_sum]
  exact Finset.sum_comm

theorem flatL_kill (L : Finset K) (Ra Rb : K → Finset K) (a b : K → ℝ) (M : Finset K)
    (o : K → Bool)
    (hodd : ∀ A ⊆ L, A.Nonempty → A ≠ L → ∃ m ∈ M, Odd (cntL L Ra Rb A m))
    (heven : ∀ x : K → Bool, ∏ n ∈ L, chiSet (Ra n) x = ∏ n ∈ L, chiSet (Rb n) x)
    (hab : ∏ n ∈ L, a n + ∏ n ∈ L, b n = 0) :
    flatSumL L Ra Rb a b M o = 0 := by
  have hne : (∅ : Finset K) ≠ L := by
    intro h
    rw [← h, Finset.prod_empty, Finset.prod_empty] at hab
    norm_num at hab
  rw [flatSumL_expand]
  have hsub : ({∅, L} : Finset (Finset K)) ⊆ L.powerset := by
    intro A hA
    rcases Finset.mem_insert.mp hA with h | h
    · rw [h]; exact Finset.empty_mem_powerset _
    · rw [Finset.mem_singleton.mp h]; exact Finset.mem_powerset_self _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hne, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.sdiff_self, one_mul, mul_one,
      Finset.prod_mul_distrib, heven x]
    rw [← mul_add, ← add_mul, show (∏ n ∈ L, b n) + ∏ n ∈ L, a n = 0 by linarith [hab]]
    ring
  · intro A hAL hA
    have hA1 : A ≠ ∅ := fun h => hA (by rw [h]; exact Finset.mem_insert_self _ _)
    have hA2 : A ≠ L := fun h => hA (by rw [h]; simp)
    obtain ⟨m, hm, hodd'⟩ := hodd A (Finset.mem_powerset.mp hAL)
      (Finset.nonempty_iff_ne_empty.mpr hA1) hA2
    exact flatL_term_zero L Ra Rb a b M o A hm hodd'

theorem flatL_target (L : Finset K) (Ra Rb : K → Finset K) (a b : K → ℝ) (M : Finset K)
    (o : K → Bool) (hodd : ∀ A ⊆ L, A.Nonempty → ∃ m ∈ M, Odd (cntL L Ra Rb A m)) :
    flatSumL L Ra Rb a b M o = (∏ n ∈ L, b n) *
      ∑ x : K → Bool, (if ∀ m ∉ M, x m = o m then (1 : ℝ) else 0) * ∏ n ∈ L, chiSet (Rb n) x := by
  rw [flatSumL_expand]
  have hsub : ({∅} : Finset (Finset K)) ⊆ L.powerset := by
    intro A hA; rw [Finset.mem_singleton.mp hA]; exact Finset.empty_mem_powerset _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_singleton, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul, Finset.prod_mul_distrib]
    ring
  · intro A hAL hA
    have hA1 : A ≠ ∅ := fun h => hA (by rw [h]; exact Finset.mem_singleton_self _)
    obtain ⟨m, hm, hodd'⟩ := hodd A (Finset.mem_powerset.mp hAL)
      (Finset.nonempty_iff_ne_empty.mpr hA1)
    exact flatL_term_zero L Ra Rb a b M o A hm hodd'

/-- Multiplicity form of a product of characters. -/
lemma prod_chiSet_eq_pow (L : Finset K) (F : K → Finset K) (x : K → Bool) :
    ∏ n ∈ L, chiSet (F n) x = ∏ m, chi (x m) ^ (L.filter (fun n => m ∈ F n)).card := by
  unfold chiSet
  have h1 : ∀ n, ∏ m ∈ F n, chi (x m) = ∏ m, (if m ∈ F n then chi (x m) else 1) := by
    intro n; rw [Finset.prod_ite_mem_eq]
  simp only [h1]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro m _
  rw [← Finset.prod_filter, Finset.prod_const]

lemma chi_pow_eq_of_even (b : Bool) {p q : ℕ} (h : Even (p + q)) : chi b ^ p = chi b ^ q := by
  cases b
  · simp [chi]
  · simp only [chi]
    simp only [Bool.true_eq_false, if_true]
    rcases Nat.even_or_odd p with hp | hp
    · have hq : Even q := (Nat.even_add.mp h).mp hp
      rw [hp.neg_one_pow, hq.neg_one_pow]
    · have hq : Odd q := Nat.not_even_iff_odd.mp
        (fun hq => (Nat.not_even_iff_odd.mpr hp) ((Nat.even_add.mp h).mpr hq))
      rw [hp.neg_one_pow, hq.neg_one_pow]

end FlatL

/-! ### 6a''. Walsh networks: blocks whose slots carry binary Walsh characters

A `WalshNet` is a finite set of binary slots, each owned by one observed vertex or latent.
Slot `m` is *consumed* by the slots in `cons m`, which must be owned by children of the owner
of `m`. The base kernel of a vertex is `∏_{k owned} ½(1 + coef k · χ(k) · χ(rd k))`, where
`rd k = {m | k ∈ cons m}`. The signed kernel of `s ∈ S` replaces the factor of its slot `sk s`
by `½(aS·χ(sk s)χ(rd (sk s)) + bS·χ(sk s)χ(rdY s))`. -/

section Net

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- `ℓ` is a parent location (observed parent or latent parent) of `v`. -/
def ParLoc (G : SemiMarkovianGraph V U) (v : V) : V ⊕ U → Prop
  | Sum.inl p => G.dir p v
  | Sum.inr u => G.uHasChild u v

lemma ParLoc_ne {v : V} {ℓ : V ⊕ U} (h : ParLoc G v ℓ) : ℓ ≠ Sum.inl v := by
  rintro rfl
  exact G.acyclic v (Relation.TransGen.single h)

structure WalshNet (G : SemiMarkovianGraph V U) (S : Finset V) where
  Sl : Type
  [fin : Fintype Sl]
  [dec : DecidableEq Sl]
  owner : Sl → V ⊕ U
  coef : Sl → ℝ
  cons : Sl → Finset Sl
  coef_le : ∀ k, |coef k| ≤ 1 / 2
  cons_loc : ∀ m k, k ∈ cons m → ∀ v, owner k = Sum.inl v → ParLoc G v (owner m)
  sk : V → Sl
  sk_owner : ∀ s ∈ S, owner (sk s) = Sum.inl s
  sk_coef : ∀ s ∈ S, coef (sk s) = 0
  aS : V → ℝ
  bS : V → ℝ
  abS_le : ∀ s ∈ S, |aS s| + |bS s| ≤ 1
  rdY : V → Finset Sl
  rdY_loc : ∀ s ∈ S, ∀ m ∈ rdY s, ParLoc G s (owner m)

attribute [instance] WalshNet.fin WalshNet.dec

namespace WalshNet

variable (N : WalshNet G S)

/-- Slots read by `k`. -/
def rd (k : N.Sl) : Finset N.Sl := Finset.univ.filter (fun m => k ∈ N.cons m)

lemma mem_rd {k m : N.Sl} : m ∈ N.rd k ↔ k ∈ N.cons m := by simp [rd]

/-- Observed domain of `v`: the bits of the slots owned by `v`. -/
abbrev NDom (v : V) : Type := {k : N.Sl // N.owner k = Sum.inl v} → Bool
/-- Latent domain of `u`. -/
abbrev NDomU (u : U) : Type := {k : N.Sl // N.owner k = Sum.inr u} → Bool

/-- Global bit vector of an (observed, latent) configuration. -/
def bitO (o : ∀ v, N.NDom v) (l : ∀ u, N.NDomU u) (k : N.Sl) : Bool :=
  match h : N.owner k with
  | Sum.inl v => o v ⟨k, h⟩
  | Sum.inr u => l u ⟨k, h⟩

lemma bitO_inl (o : ∀ v, N.NDom v) (l : ∀ u, N.NDomU u) {k : N.Sl} {v : V}
    (h : N.owner k = Sum.inl v) : N.bitO o l k = o v ⟨k, h⟩ := by
  unfold bitO
  split
  · rename_i v' h'
    have : v' = v := Sum.inl_injective (h'.symm.trans h)
    subst this; rfl
  · rename_i u' h'
    exact absurd (h'.symm.trans h) (by simp)

lemma bitO_inr (o : ∀ v, N.NDom v) (l : ∀ u, N.NDomU u) {k : N.Sl} {u : U}
    (h : N.owner k = Sum.inr u) : N.bitO o l k = l u ⟨k, h⟩ := by
  unfold bitO
  split
  · rename_i v' h'
    exact absurd (h'.symm.trans h) (by simp)
  · rename_i u' h'
    have : u' = u := Sum.inr_injective (h'.symm.trans h)
    subst this; rfl

/-- Bits at parent locations agree when the configurations agree on parents. -/
lemma bitO_par {v : V} {o₁ o₂ : ∀ v, N.NDom v} {l₁ l₂ : ∀ u, N.NDomU u}
    (hdir : ∀ w, G.dir w v → o₁ w = o₂ w) (hlat : ∀ u, G.uHasChild u v → l₁ u = l₂ u)
    {m : N.Sl} (hm : ParLoc G v (N.owner m)) : N.bitO o₁ l₁ m = N.bitO o₂ l₂ m := by
  rcases h : N.owner m with p | u
  · rw [h] at hm
    rw [N.bitO_inl o₁ l₁ h, N.bitO_inl o₂ l₂ h, hdir p hm]
  · rw [h] at hm
    rw [N.bitO_inr o₁ l₁ h, N.bitO_inr o₂ l₂ h, hlat u hm]

/-- Base factor of slot `k`. -/
noncomputable def phi (k : N.Sl) (y : N.Sl → Bool) : ℝ :=
  1 / 2 * (1 + N.coef k * chi (y k) * chiSet (N.rd k) y)

/-- Signed factor of `s ∈ S`. -/
noncomputable def dfac (s : V) (y : N.Sl → Bool) : ℝ :=
  1 / 2 * (N.aS s * chi (y (N.sk s)) * chiSet (N.rd (N.sk s)) y +
    N.bS s * chi (y (N.sk s)) * chiSet (N.rdY s) y)

lemma abs_chi (b : Bool) : |chi b| = 1 := by cases b <;> simp [chi]

lemma abs_chiSet {K : Type} [DecidableEq K] (F : Finset K) (y : K → Bool) : |chiSet F y| = 1 :=
  abs_prod_chi F y

lemma phi_pos (k : N.Sl) (y : N.Sl → Bool) : 0 < N.phi k y := by
  unfold phi
  have h1 : |N.coef k * chi (y k) * chiSet (N.rd k) y| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_chi, abs_chiSet, mul_one, mul_one]; exact N.coef_le k
  have h2 := neg_abs_le (N.coef k * chi (y k) * chiSet (N.rd k) y)
  linarith

lemma phi_congr (k : N.Sl) {y₁ y₂ : N.Sl → Bool} (hk : y₁ k = y₂ k)
    (hr : ∀ m ∈ N.rd k, y₁ m = y₂ m) : N.phi k y₁ = N.phi k y₂ := by
  unfold phi chiSet
  rw [hk, Finset.prod_congr rfl (fun m hm => by rw [hr m hm])]

lemma chiSet_congr {K : Type} [DecidableEq K] (F : Finset K) {y₁ y₂ : K → Bool}
    (h : ∀ m ∈ F, y₁ m = y₂ m) : chiSet F y₁ = chiSet F y₂ := by
  unfold chiSet; exact Finset.prod_congr rfl (fun m hm => by rw [h m hm])

/-- The block of a Walsh network. -/
@[reducible] noncomputable def block : Block G S where
  Dom := N.NDom
  fin _ := inferInstance
  dec _ := inferInstance
  ne _ := inferInstance
  DomU := N.NDomU
  finU _ := inferInstance
  decU _ := inferInstance
  neU _ := inferInstance
  pU u _ := (1 / 2 : ℝ) ^ Fintype.card {k : N.Sl // N.owner k = Sum.inr u}
  pU_pos _ _ := by positivity
  pU_sum u := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  base v o l := ∏ k : {k : N.Sl // N.owner k = Sum.inl v}, N.phi k.1 (N.bitO o l)
  base_pos v o l := Finset.prod_pos (fun k _ => N.phi_pos _ _)
  base_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    apply Finset.prod_congr rfl
    intro k _
    apply N.phi_congr
    · rw [N.bitO_inl o₁ l₁ k.2, N.bitO_inl o₂ l₂ k.2, hv]
    · intro m hm
      exact N.bitO_par hdir hlat (N.cons_loc m k.1 ((N.mem_rd).mp hm) v k.2)
  base_sum v o l := by
    have key : ∀ (x : N.NDom v) (k : {k : N.Sl // N.owner k = Sum.inl v}),
        N.phi k.1 (N.bitO (Function.update o v x) l) =
        1 / 2 * (1 + N.coef k.1 * chi (x k) * chiSet (N.rd k.1) (N.bitO o l)) := by
      intro x k
      unfold phi
      rw [N.bitO_inl _ l k.2, Function.update_self]
      congr 3
      apply chiSet_congr
      intro m hm
      have hpar := N.cons_loc m k.1 ((N.mem_rd).mp hm) v k.2
      rcases h : N.owner m with p | u
      · rw [N.bitO_inl _ l h, N.bitO_inl o l h]
        have hpv : p ≠ v := fun hpv => ParLoc_ne hpar (by rw [h, hpv])
        rw [Function.update_of_ne hpv]
      · rw [N.bitO_inr _ l h, N.bitO_inr o l h]
    simp only [key]
    refine (Fintype.prod_sum (fun (k : {k : N.Sl // N.owner k = Sum.inl v}) (b : Bool) =>
      1 / 2 * (1 + N.coef k.1 * chi b * chiSet (N.rd k.1) (N.bitO o l)))).symm.trans ?_
    apply Finset.prod_eq_one
    intro k _
    rw [Fintype.sum_bool]; simp only [chi]; simp; ring
  delta v o l := ∏ k : {k : N.Sl // N.owner k = Sum.inl v},
    (if k.1 = N.sk v ∧ v ∈ S then N.dfac v (N.bitO o l) else N.phi k.1 (N.bitO o l))
  delta_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    apply Finset.prod_congr rfl
    intro k _
    have hk : N.bitO o₁ l₁ k.1 = N.bitO o₂ l₂ k.1 := by
      rw [N.bitO_inl o₁ l₁ k.2, N.bitO_inl o₂ l₂ k.2, hv]
    have hr : ∀ m ∈ N.rd k.1, N.bitO o₁ l₁ m = N.bitO o₂ l₂ m := fun m hm =>
      N.bitO_par hdir hlat (N.cons_loc m k.1 ((N.mem_rd).mp hm) v k.2)
    split_ifs with hks
    · unfold dfac
      rw [← hks.1, hk, chiSet_congr _ hr,
        chiSet_congr (N.rdY v) (fun m hm => N.bitO_par hdir hlat (N.rdY_loc v hks.2 m hm))]
    · exact N.phi_congr _ hk hr
  delta_le s hs o l := by
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod₀ (fun k _ => abs_nonneg _)
    intro k _
    split_ifs with hks
    · have hphi : N.phi k.1 (N.bitO o l) = 1 / 2 := by
        unfold phi; rw [hks.1, N.sk_coef s hs]; ring
      rw [hphi]
      unfold dfac
      have := N.abS_le s hs
      rw [abs_mul]
      calc |(1 / 2 : ℝ)| * |N.aS s * chi (N.bitO o l (N.sk s)) * chiSet (N.rd (N.sk s)) (N.bitO o l) +
            N.bS s * chi (N.bitO o l (N.sk s)) * chiSet (N.rdY s) (N.bitO o l)|
          ≤ 1 / 2 * (|N.aS s| + |N.bS s|) := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_chi, abs_chiSet, abs_chiSet]
            simp
        _ ≤ 1 / 2 := by linarith
    · exact le_of_eq (abs_of_pos (N.phi_pos _ _))

/-- Slots owned by present (non-intervened) vertices. -/
noncomputable def Pres (Y : Finset V) : Finset N.Sl :=
  Finset.univ.filter (fun k => ∃ v ∈ Finset.univ \ Y, N.owner k = Sum.inl v)

lemma Pres_eq (Y : Finset V) : N.Pres Y =
    Finset.univ.filter (fun k => ∃ v ∈ Finset.univ \ Y, N.owner k = Sum.inl v) := by
  ext k; simp [Pres]

lemma mem_Pres {Y : Finset V} {k : N.Sl} :
    k ∈ N.Pres Y ↔ ∃ v ∈ Finset.univ \ Y, N.owner k = Sum.inl v := by
  simp [Pres]

/-- Summed slots: owned by latents or by vertices outside `X ∪ Y`. -/
noncomputable def Msum (X Y : Finset V) : Finset N.Sl :=
  Finset.univ.filter (fun k => ∀ v, N.owner k = Sum.inl v → v ∉ X ∪ Y)

/-- Two-option node data for perturbation set `T`. -/
noncomputable def aN (T : Finset V) (k : N.Sl) : ℝ :=
  match N.owner k with
  | Sum.inl v => if v ∈ T ∧ k = N.sk v then 1 / 2 * N.aS v else 1 / 2 * N.coef k
  | Sum.inr _ => 1 / 2 * N.coef k

noncomputable def bN (T : Finset V) (k : N.Sl) : ℝ :=
  match N.owner k with
  | Sum.inl v => if v ∈ T ∧ k = N.sk v then 1 / 2 * N.bS v else 1 / 2
  | Sum.inr _ => 1 / 2

noncomputable def RbN (T : Finset V) (k : N.Sl) : Finset N.Sl :=
  match N.owner k with
  | Sum.inl v => if v ∈ T ∧ k = N.sk v then insert k (N.rdY v) else ∅
  | Sum.inr _ => ∅

def RaN (k : N.Sl) : Finset N.Sl := insert k (N.rd k)

lemma chiSet_insert {K : Type} [DecidableEq K] {F : Finset K} {k : K} (hk : k ∉ F)
    (y : K → Bool) : chiSet (insert k F) y = chi (y k) * chiSet F y := by
  unfold chiSet; rw [Finset.prod_insert hk]

lemma not_mem_rd_self {k : N.Sl} {v : V} (h : N.owner k = Sum.inl v) : k ∉ N.rd k := by
  intro hk
  have := N.cons_loc k k ((N.mem_rd).mp hk) v h
  exact ParLoc_ne this h

lemma node_eq {T : Finset V} (hT : T ⊆ S) {k : N.Sl} {v : V} (h : N.owner k = Sum.inl v)
    (y : N.Sl → Bool) :
    (if k = N.sk v ∧ v ∈ T then N.dfac v y else N.phi k y) =
      N.aN T k * chiSet (N.RaN k) y + N.bN T k * chiSet (N.RbN T k) y := by
  unfold aN bN RbN RaN
  simp only [h]
  by_cases hc : v ∈ T ∧ k = N.sk v
  · rw [if_pos ⟨hc.2, hc.1⟩, if_pos hc, if_pos hc, if_pos hc]
    have hk1 : k ∉ N.rd k := N.not_mem_rd_self h
    have hk2 : k ∉ N.rdY v := fun hk => ParLoc_ne (N.rdY_loc v (hT hc.1) k hk) h
    rw [chiSet_insert hk1, chiSet_insert hk2]
    unfold dfac
    rw [← hc.2]
    ring
  · rw [if_neg (fun h' => hc ⟨h'.2, h'.1⟩), if_neg hc, if_neg hc, if_neg hc,
      chiSet_insert (N.not_mem_rd_self h)]
    unfold phi chiSet
    simp
    ring

/-- Products over owned slots, regrouped. -/
lemma prod_owned (A : Finset V) (f : N.Sl → ℝ) :
    ∏ v ∈ A, ∏ k : {k : N.Sl // N.owner k = Sum.inl v}, f k.1 =
      ∏ k ∈ Finset.univ.filter (fun k => ∃ v ∈ A, N.owner k = Sum.inl v), f k := by
  have h1 : ∀ v, ∏ k : {k : N.Sl // N.owner k = Sum.inl v}, f k.1 =
      ∏ k ∈ Finset.univ.filter (fun k => N.owner k = Sum.inl v), f k := by
    intro v
    exact (Finset.prod_subtype (Finset.univ.filter (fun k => N.owner k = Sum.inl v))
      (p := fun k => N.owner k = Sum.inl v) (fun k => by simp) f).symm
  simp only [h1]
  rw [← Finset.prod_biUnion]
  · congr 1
    ext k
    simp
  · intro v _ v' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    exact hne (Sum.inl_injective (h1.symm.trans h2))

lemma prod_owned_pres (Y : Finset V) (f : N.Sl → ℝ) :
    ∏ v ∈ Finset.univ \ Y, ∏ k : {k : N.Sl // N.owner k = Sum.inl v}, f k.1 =
      ∏ k ∈ N.Pres Y, f k := by
  rw [N.prod_owned]
  congr 1
  ext k; simp [Pres]

/-- Encoding of configurations as global bit vectors. -/
def bitEquiv : (∀ v, N.NDom v) × (∀ u, N.NDomU u) ≃ (N.Sl → Bool) where
  toFun p := N.bitO p.1 p.2
  invFun y := (fun v k => y k.1, fun u k => y k.1)
  left_inv p := by
    rcases p with ⟨o, l⟩
    ext v k
    · exact N.bitO_inl o l k.2
    · exact N.bitO_inr o l k.2
  right_inv y := by
    funext k
    rcases h : N.owner k with v | u
    · exact N.bitO_inl _ _ h
    · exact N.bitO_inr _ _ h

/-- **Flat representation** of a Walsh-network block functional. -/
theorem Phi_flat {T : Finset V} (hT : T ⊆ S) (X Y : Finset V) (o : ∀ v, N.NDom v) :
    N.block.Phi T X Y o =
      (∏ u, (1 / 2 : ℝ) ^ Fintype.card {k : N.Sl // N.owner k = Sum.inr u}) *
      ∑ y : N.Sl → Bool, (if ∀ m ∉ N.Msum X Y, y m = N.bitO o (fun _ _ => false) m
          then (1 : ℝ) else 0) *
        ∏ k ∈ N.Pres Y, (N.aN T k * chiSet (N.RaN k) y + N.bN T k * chiSet (N.RbN T k) y) := by
  unfold Block.Phi
  -- the kernel of every present vertex, in node form
  have hkern : ∀ v (o' : ∀ v, N.NDom v) (l : ∀ u, N.NDomU u), N.block.kern T v o' l =
      ∏ k : {k : N.Sl // N.owner k = Sum.inl v},
        (N.aN T k.1 * chiSet (N.RaN k.1) (N.bitO o' l) +
          N.bN T k.1 * chiSet (N.RbN T k.1) (N.bitO o' l)) := by
    intro v o' l
    unfold Block.kern
    apply Eq.trans _ (Finset.prod_congr rfl (fun k _ => N.node_eq hT k.2 (N.bitO o' l)))
    by_cases hv : v ∈ T
    · rw [if_pos hv]
      show ∏ k : {k : N.Sl // N.owner k = Sum.inl v},
        (if k.1 = N.sk v ∧ v ∈ S then N.dfac v (N.bitO o' l) else N.phi k.1 (N.bitO o' l)) = _
      apply Finset.prod_congr rfl
      intro k _
      simp only [hv, hT hv, and_true]
    · rw [if_neg hv]
      show ∏ k : {k : N.Sl // N.owner k = Sum.inl v}, N.phi k.1 (N.bitO o' l) = _
      apply Finset.prod_congr rfl
      intro k _
      simp [hv]
  have hind : ∀ (o' : ∀ v, N.NDom v) (l : ∀ u, N.NDomU u),
      (∀ v ∈ X ∪ Y, o' v = o v) ↔
        (∀ m ∉ N.Msum X Y, N.bitO o' l m = N.bitO o (fun _ _ => false) m) := by
    intro o' l
    constructor
    · intro H m hm
      simp only [Msum, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hm
      obtain ⟨v, hv, hvXY⟩ := hm
      rw [N.bitO_inl _ _ hv, N.bitO_inl _ _ hv, H v (not_not.mp hvXY)]
    · intro H v hv
      funext k
      have hk : k.1 ∉ N.Msum X Y := by
        simp only [Msum, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
        exact ⟨v, k.2, not_not.mpr hv⟩
      have := H k.1 hk
      rw [N.bitO_inl _ _ k.2, N.bitO_inl _ _ k.2] at this
      exact this
  let Hf : (N.Sl → Bool) → ℝ := fun y =>
    (if ∀ m ∉ N.Msum X Y, y m = N.bitO o (fun _ _ => false) m then (1 : ℝ) else 0) *
      ∏ k ∈ N.Pres Y, (N.aN T k * chiSet (N.RaN k) y + N.bN T k * chiSet (N.RbN T k) y)
  have hstep : ∀ (o' : ∀ v, N.NDom v),
      (if ∀ v ∈ X ∪ Y, o' v = o v then (1 : ℝ) else 0) *
        ∑ l : (∀ u, N.NDomU u), (∏ v ∈ Finset.univ \ Y, N.block.kern T v o' l) *
          ∏ u, N.block.pU u (l u) =
      (∏ u, (1 / 2 : ℝ) ^ Fintype.card {k : N.Sl // N.owner k = Sum.inr u}) *
        ∑ l : (∀ u, N.NDomU u), Hf (N.bitO o' l) := by
    intro o'
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [hkern]
    rw [N.prod_owned_pres Y (fun k =>
      N.aN T k * chiSet (N.RaN k) (N.bitO o' l) + N.bN T k * chiSet (N.RbN T k) (N.bitO o' l))]
    simp only [Hf]
    by_cases hc : ∀ v ∈ X ∪ Y, o' v = o v
    · rw [if_pos hc, if_pos ((hind o' l).mp hc)]
      have hpU : ∏ u, N.block.pU u (l u) =
          ∏ u, (1 / 2 : ℝ) ^ Fintype.card {k : N.Sl // N.owner k = Sum.inr u} := rfl
      rw [hpU]
      ring
    · rw [if_neg hc, if_neg (fun h => hc ((hind o' l).mpr h))]
      ring
  refine (Finset.sum_congr rfl (fun o' _ => hstep o')).trans
    ((Finset.mul_sum _ _ _).symm.trans ?_)
  congr 1
  refine Eq.trans ?_ (Fintype.sum_equiv N.bitEquiv _ Hf (fun p => rfl))
  exact (Fintype.sum_prod_type' (fun o' l => Hf (N.bitO o' l))).symm

/-- Inactive slots contribute the constant `½`. -/
lemma prod_split {T Y : Finset V} {L : Finset N.Sl} (hL : L ⊆ N.Pres Y)
    (hinact : ∀ k ∈ N.Pres Y, k ∉ L →
      N.coef k = 0 ∧ ∀ v, N.owner k = Sum.inl v → ¬ (v ∈ T ∧ k = N.sk v))
    (y : N.Sl → Bool) :
    ∏ k ∈ N.Pres Y, (N.aN T k * chiSet (N.RaN k) y + N.bN T k * chiSet (N.RbN T k) y) =
      (1 / 2 : ℝ) ^ (N.Pres Y \ L).card *
        ∏ k ∈ L, (N.aN T k * chiSet (N.RaN k) y + N.bN T k * chiSet (N.RbN T k) y) := by
  rw [← Finset.prod_sdiff hL]
  congr 1
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro k hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨hc, hs⟩ := hinact k hk1 hk2
  unfold aN bN RbN
  rcases h : N.owner k with v | u
  · simp only [h]
    rw [if_neg (hs v h), if_neg (hs v h), if_neg (hs v h), hc]
    simp [chiSet]
  · simp only [h]
    rw [hc]
    simp [chiSet]

end WalshNet

end Net

/-! ### 6b. Route data (copied from the private `mkRouteData` of `SingleInputLatProj`) -/

section Routes
variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Extract a `Nodup` list of intermediate `W`-vertices from `reachVia G W c b` (when `b ∉ W`). -/
lemma hb_exists_reachVia_list {G : SemiMarkovianGraph V U} {W : Finset V} {c b : V}
    (hb : b ∉ W) (h : reachVia G W c b) :
    ∃ ws : List V,
      ws.Nodup ∧
      (∀ w ∈ ws, w ∈ W) ∧
      (ws = [] → c = b) ∧
      (∀ hne : ws ≠ [], ws.head hne = c ∧ G.dir (ws.getLast hne) b) ∧
      (∀ i (hi : i + 1 < ws.length), G.dir ws[i] ws[i + 1]) := by
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], List.nodup_nil, by simp, fun _ => rfl, fun h => absurd rfl h, fun _ hi => by simp at hi⟩
  · intro x y ⟨hxW, hxy⟩ _ ih
    rcases ih with ⟨ws, hnodup, hmemW, hnil, hne, hchain⟩
    have hx_not_mem : x ∉ ws := by
      intro hxws
      have hreach_y : ∀ k (hk : k < ws.length), Relation.ReflTransGen G.dir y ws[k] := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hne_ws : ws ≠ [] := List.ne_nil_of_length_pos hk
          have h0 : ws[0] = ws.head hne_ws := (List.head_eq_getElem_zero hne_ws).symm
          rw [h0, (hne hne_ws).1]
        | succ k ihk =>
          intro hk
          exact Relation.ReflTransGen.tail (ihk (by omega)) (hchain k hk)
      rcases List.mem_iff_getElem.mp hxws with ⟨k, hk, hkx⟩
      have hyx : Relation.ReflTransGen G.dir y x := hkx ▸ hreach_y k hk
      exact G.acyclic x (Relation.TransGen.head' hxy hyx)
    refine ⟨x :: ws, List.nodup_cons.mpr ⟨hx_not_mem, hnodup⟩, ?_,
      fun h => absurd h (List.cons_ne_nil _ _), ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hwws
      · exact hxW
      · exact hmemW w hwws
    · intro _
      refine ⟨rfl, ?_⟩
      cases ws with
      | nil => simpa [hnil rfl] using hxy
      | cons z zs => simpa [List.getLast_cons (List.cons_ne_nil z zs)] using (hne (List.cons_ne_nil z zs)).2
    · intro i hi
      cases i with
      | zero =>
        cases ws with
        | nil => simp at hi
        | cons z zs =>
          have hzy : z = y := (hne (List.cons_ne_nil z zs)).1
          simpa [hzy] using hxy
      | succ j => exact hchain j (by simp at hi; omega)

/-- Existence of a canonical `RouteData` for any `G, X₁, Y₁`. -/
noncomputable def hbRouteData (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    RouteData G X₁ Y₁ := by
  classical
  let W₁ := G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
  have hX_notW : ∀ x : Vlp X₁, x.val ∉ W₁ := fun x hx => (Finset.mem_sdiff.mp hx).2 x.2
  -- Directed edge wires
  have hdir_ex : ∀ e : DirEdgeLp G X₁ Y₁,
      ∃ ws : List V, ws.Nodup ∧ (∀ w ∈ ws, w ∈ W₁) ∧
        (ws = [] → G.dir e.1.1.val e.1.2.val) ∧
        (∀ hne : ws ≠ [], G.dir e.1.1.val (ws.head hne) ∧ G.dir (ws.getLast hne) e.1.2.val) ∧
        (∀ i (hi : i + 1 < ws.length), G.dir ws[i] ws[i + 1]) := by
    intro e
    rcases e.2 with ⟨_, c, hac, hcb⟩
    rcases hb_exists_reachVia_list (hX_notW e.1.2) hcb with ⟨ws, hnd, hm, hnil, hne, hst⟩
    exact ⟨ws, hnd, hm, fun h => hnil h ▸ hac,
      fun h => ⟨(hne h).1 ▸ hac, (hne h).2⟩, hst⟩
  -- Bidirected edge treks
  have hbi_ex : ∀ p : Ulp G X₁ Y₁,
      ∃ (rt : V ⊕ U) (ws1 ws2 : List V),
        (∀ w₀, rt = Sum.inl w₀ → w₀ ∈ W₁) ∧
        ws1.Nodup ∧ (∀ w ∈ ws1, w ∈ W₁) ∧
        (∀ i (hi : i + 1 < ws1.length), G.dir ws1[i] ws1[i + 1]) ∧
        (∀ hne : ws1 ≠ [], G.dir (ws1.getLast hne) p.1.1.val) ∧
        ws2.Nodup ∧ (∀ w ∈ ws2, w ∈ W₁) ∧
        (∀ i (hi : i + 1 < ws2.length), G.dir ws2[i] ws2[i + 1]) ∧
        (∀ hne : ws2 ≠ [], G.dir (ws2.getLast hne) p.1.2.val) ∧
        (∀ w₀, rt = Sum.inl w₀ →
          (ws1 = [] → G.dir w₀ p.1.1.val) ∧ (∀ hne, G.dir w₀ (ws1.head hne)) ∧
          (ws2 = [] → G.dir w₀ p.1.2.val) ∧ (∀ hne, G.dir w₀ (ws2.head hne))) ∧
        (∀ u, rt = Sum.inr u →
          (ws1 = [] → G.uHasChild u p.1.1.val) ∧ (∀ hne, G.uHasChild u (ws1.head hne)) ∧
          (ws2 = [] → G.uHasChild u p.1.2.val) ∧ (∀ hne, G.uHasChild u (ws2.head hne))) := by
    intro p
    rcases p.2.2 with ⟨w₀, hw₀W, hwa, hwb⟩ | ⟨u, h12⟩
    · have hwa_step : ∃ c1, G.dir w₀ c1 ∧ reachVia G W₁ c1 p.1.1.val := by
        rcases Relation.ReflTransGen.cases_head hwa with heq | ⟨c1, ⟨_, hdir⟩, hrest⟩
        · exact absurd (heq ▸ hw₀W) (hX_notW p.1.1)
        · exact ⟨c1, hdir, hrest⟩
      have hwb_step : ∃ c2, G.dir w₀ c2 ∧ reachVia G W₁ c2 p.1.2.val := by
        rcases Relation.ReflTransGen.cases_head hwb with heq | ⟨c2, ⟨_, hdir⟩, hrest⟩
        · exact absurd (heq ▸ hw₀W) (hX_notW p.1.2)
        · exact ⟨c2, hdir, hrest⟩
      rcases hwa_step with ⟨c1, h1d, h1r⟩
      rcases hwb_step with ⟨c2, h2d, h2r⟩
      rcases hb_exists_reachVia_list (hX_notW p.1.1) h1r with ⟨ws1, hnd1, hm1, hnil1, hne1, hst1⟩
      rcases hb_exists_reachVia_list (hX_notW p.1.2) h2r with ⟨ws2, hnd2, hm2, hnil2, hne2, hst2⟩
      refine ⟨Sum.inl w₀, ws1, ws2, ?_, hnd1, hm1, hst1, fun h => (hne1 h).2,
        hnd2, hm2, hst2, fun h => (hne2 h).2, ?_, ?_⟩
      · intro w' hw'; cases hw'; exact hw₀W
      · intro w' hw'; cases hw'
        exact ⟨fun h => hnil1 h ▸ h1d, fun h => (hne1 h).1 ▸ h1d,
               fun h => hnil2 h ▸ h2d, fun h => (hne2 h).1 ▸ h2d⟩
      · intro u hu; cases hu
    · have hlegs : ∃ c1 c2, G.uHasChild u c1 ∧ G.uHasChild u c2 ∧
          reachVia G W₁ c1 p.1.1.val ∧ reachVia G W₁ c2 p.1.2.val := by
        rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨G.uChild₁ u, G.uChild₂ u, Or.inl rfl, Or.inr rfl, h1, h2⟩
        · exact ⟨G.uChild₂ u, G.uChild₁ u, Or.inr rfl, Or.inl rfl, h1, h2⟩
      rcases hlegs with ⟨c1, c2, hc1, hc2, h1r, h2r⟩
      rcases hb_exists_reachVia_list (hX_notW p.1.1) h1r with ⟨ws1, hnd1, hm1, hnil1, hne1, hst1⟩
      rcases hb_exists_reachVia_list (hX_notW p.1.2) h2r with ⟨ws2, hnd2, hm2, hnil2, hne2, hst2⟩
      refine ⟨Sum.inr u, ws1, ws2, ?_, hnd1, hm1, hst1, fun h => (hne1 h).2,
        hnd2, hm2, hst2, fun h => (hne2 h).2, ?_, ?_⟩
      · intro w' hw'; cases hw'
      · intro w' hw'; cases hw'
      · intro u' hu'; cases hu'
        exact ⟨fun h => hnil1 h ▸ hc1, fun h => (hne1 h).1 ▸ hc1,
               fun h => hnil2 h ▸ hc2, fun h => (hne2 h).1 ▸ hc2⟩
  exact
    { biRoot := fun p => (hbi_ex p).choose
      biRoot_fork_mem := fun p w₀ h => (hbi_ex p).choose_spec.choose_spec.choose_spec.1 w₀ h
      nodes := fun ω => match ω with
        | Sum.inl e => (hdir_ex e).choose
        | Sum.inr (p, false) => (hbi_ex p).choose_spec.choose
        | Sum.inr (p, true) => (hbi_ex p).choose_spec.choose_spec.choose
      nodes_nodup := fun ω => by
        rcases ω with e | ⟨p, side⟩
        · exact (hdir_ex e).choose_spec.1
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.1
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      nodes_mem := fun ω => by
        rcases ω with e | ⟨p, side⟩
        · exact (hdir_ex e).choose_spec.2.1
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.1
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      nodes_step := fun ω => by
        rcases ω with e | ⟨p, side⟩
        · exact (hdir_ex e).choose_spec.2.2.2.2
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.1
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
      nodes_last := fun ω hne => by
        rcases ω with e | ⟨p, side⟩
        · exact ((hdir_ex e).choose_spec.2.2.2.1 hne).2
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.1 hne
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1 hne
      dir_nil := fun e h => (hdir_ex e).choose_spec.2.2.1 h
      dir_head := fun e hne => ((hdir_ex e).choose_spec.2.2.2.1 hne).1
      fork_nil := fun p side w₀ hrt hnil => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 w₀ hrt
        cases side
        · exact h.1 hnil
        · exact h.2.2.1 hnil
      fork_head := fun p side w₀ hrt hne => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 w₀ hrt
        cases side
        · exact h.2.1 hne
        · exact h.2.2.2 hne
      conf_nil := fun p side u hrt hnil => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 u hrt
        cases side
        · exact h.1 hnil
        · exact h.2.2.1 hnil
      conf_head := fun p side u hrt hne => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 u hrt
        cases side
        · exact h.2.1 hne
        · exact h.2.2.2 hne }

end Routes

/-! ### 6c. Successor in a list -/

section SuccIn

variable {α : Type} [DecidableEq α]

/-- Successor of the first occurrence of `w` in a list. -/
def succIn : List α → α → Option α
  | [], _ => none
  | a :: t, w => if a = w then t.head? else succIn t w

lemma succIn_some {l : List α} {w w' : α} (h : succIn l w = some w') :
    ∃ i, ∃ hi : i + 1 < l.length, l[i] = w ∧ l[i + 1] = w' := by
  induction l with
  | nil => simp [succIn] at h
  | cons a t ih =>
    unfold succIn at h
    split_ifs at h with haw
    · cases t with
      | nil => simp at h
      | cons b t' =>
        simp at h
        exact ⟨0, by simp, haw, by simpa using h⟩
    · obtain ⟨i, hi, h1, h2⟩ := ih h
      exact ⟨i + 1, by simp; omega, by simpa using h1, by simpa using h2⟩

lemma succIn_none {l : List α} {w : α} (h : succIn l w = none) (hw : w ∈ l) :
    ∃ hne : l ≠ [], l.getLast hne = w := by
  induction l with
  | nil => simp at hw
  | cons a t ih =>
    unfold succIn at h
    split_ifs at h with haw
    · cases t with
      | nil => exact ⟨by simp, by simpa using haw⟩
      | cons b t' => simp at h
    · have hwt : w ∈ t := by
        rcases List.mem_cons.mp hw with h' | h'
        · exact absurd h'.symm haw
        · exact h'
      obtain ⟨hne, hlast⟩ := ih h hwt
      exact ⟨by simp, by rw [List.getLast_cons hne]; exact hlast⟩

lemma succIn_cons_ne {a w : α} {t : List α} (h : a ≠ w) : succIn (a :: t) w = succIn t w := by
  simp [succIn, h]

/-- Propagation of a membership equivalence along a nodup chain. -/
lemma chain_iff {β : Type} {l : List α} (hnd : l.Nodup) (P : β → Prop) (f : α → β) (d : β)
    (hstep : ∀ w ∈ l, (P (f w) ↔ P (match succIn l w with
      | some w' => f w'
      | none => d))) :
    ∀ w ∈ l, (P (f w) ↔ P d) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hat : a ∉ t := (List.nodup_cons.mp hnd).1
    have ih' := ih (List.nodup_cons.mp hnd).2 (fun w hw => by
      have hne : a ≠ w := fun h => hat (h ▸ hw)
      have := hstep w (List.mem_cons_of_mem a hw)
      rwa [succIn_cons_ne hne] at this)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hwt
    · have := hstep w (List.mem_cons_self)
      simp only [succIn, if_pos rfl] at this
      cases t with
      | nil => simpa using this
      | cons b t' =>
        simp only [List.head?_cons] at this
        exact this.trans (ih' b List.mem_cons_self)
    · exact ih' w hwt

end SuccIn

/-! ### 6d. The hedge Walsh network of a class-2 input -/

namespace HedgeNet

variable {G : SemiMarkovianGraph V U} {S X Y : Finset V}

/-- Slots: own bits, relay bits `(wire, relay vertex)`, root bits of projected confounders, and
the `R_u` bits of latents. -/
abbrev HSl (G : SemiMarkovianGraph V U) (X Y : Finset V) : Type :=
  V ⊕ (WireIdx G X Y × V) ⊕ Ulp G X Y ⊕ U

noncomputable instance instDecEqHSl : DecidableEq (HSl G X Y) := Classical.decEq _
noncomputable instance instFintypeHSl : Fintype (HSl G X Y) := by
  unfold HSl; infer_instance

def own (v : V) : HSl G X Y := Sum.inl v
def rel (ω : WireIdx G X Y) (w : V) : HSl G X Y := Sum.inr (Sum.inl (ω, w))
def rt (p : Ulp G X Y) : HSl G X Y := Sum.inr (Sum.inr (Sum.inl p))
def rr (u : U) : HSl G X Y := Sum.inr (Sum.inr (Sum.inr u))

variable (R : RouteData G X Y) (F : (latProjGraph G X Y).CForest (S.subtype (· ∈ X)))

/-- Active wires: forest edges and both legs of forest confounders. -/
def actW : WireIdx G X Y → Prop
  | Sum.inl e => F.dirEdge e.1.1 e.1.2
  | Sum.inr q => q.1 ∈ F.latEdges

instance : DecidablePred (actW F) := fun ω => by
  cases ω with
  | inl e => unfold actW; infer_instance
  | inr q => unfold actW; infer_instance

def dstV (ω : WireIdx G X Y) : V := (wireDst ω).val

def firstSl (ω : WireIdx G X Y) : HSl G X Y :=
  match R.nodes ω with
  | [] => own (dstV ω)
  | a :: _ => rel ω a

def nextSl (ω : WireIdx G X Y) (w : V) : HSl G X Y :=
  match succIn (R.nodes ω) w with
  | some w' => rel ω w'
  | none => own (dstV ω)

/-- The forest vertices, as vertices of `G`. -/
def Bset : Finset V := F.verts.map (Function.Embedding.subtype _)

/-- The forest wire leaving a non-root forest vertex. -/
noncomputable def fwd (v : V) : Option (WireIdx G X Y) :=
  if h : ∃ hx : v ∈ X, (⟨v, hx⟩ : Vlp X) ∈ F.verts \ S.subtype (· ∈ X) then
    some (Sum.inl ⟨(⟨v, h.1⟩, (F.nonroot_unique_child _ h.2).exists.choose),
      (F.dir_sub _ _ (F.nonroot_unique_child _ h.2).exists.choose_spec).2.2⟩)
  else none

def validRel (ω : WireIdx G X Y) (w : V) : Prop := actW F ω ∧ w ∈ R.nodes ω

instance (ω : WireIdx G X Y) (w : V) : Decidable (validRel R F ω w) := by
  unfold validRel; infer_instance

noncomputable def hcons : HSl G X Y → Finset (HSl G X Y)
  | Sum.inl v => match fwd F v with
    | some ω => {firstSl R ω}
    | none => ∅
  | Sum.inr (Sum.inl (ω, w)) => if validRel R F ω w then {nextSl R ω w} else ∅
  | Sum.inr (Sum.inr (Sum.inl p)) => if p ∈ F.latEdges then
      {firstSl R (Sum.inr (p, false)), firstSl R (Sum.inr (p, true))} else ∅
  | Sum.inr (Sum.inr (Sum.inr _)) => ∅

def howner : HSl G X Y → V ⊕ U
  | Sum.inl v => Sum.inl v
  | Sum.inr (Sum.inl (_, w)) => Sum.inl w
  | Sum.inr (Sum.inr (Sum.inl p)) => R.biRoot p
  | Sum.inr (Sum.inr (Sum.inr u)) => Sum.inr u

noncomputable def hcoef : HSl G X Y → ℝ
  | Sum.inl v => if v ∈ Bset F ∧ v ∉ S then 1 / 4 else 0
  | Sum.inr (Sum.inl (ω, w)) => if validRel R F ω w then 1 / 2 else 0
  | Sum.inr (Sum.inr _) => 0

noncomputable def hrdY (S : Finset V) (s : V) : Finset (HSl G X Y) :=
  ((G.uIn S).filter (fun u => G.uHasChild u s)).image rr

lemma firstSl_loc (ω : WireIdx G X Y) (ℓ : V ⊕ U)
    (h0 : R.nodes ω = [] → ParLoc G (dstV ω) ℓ)
    (h1 : ∀ hne : R.nodes ω ≠ [], ParLoc G ((R.nodes ω).head hne) ℓ) :
    ∀ v, howner R (firstSl R ω) = Sum.inl v → ParLoc G v ℓ := by
  intro v hv
  unfold firstSl at hv
  cases hn : R.nodes ω with
  | nil =>
    simp only [hn, own, howner, Sum.inl.injEq] at hv
    subst hv; exact h0 hn
  | cons a t =>
    simp only [hn, rel, howner, Sum.inl.injEq] at hv
    subst hv
    have := h1 (by simp [hn])
    simpa [hn] using this

lemma cons_loc (m k : HSl G X Y) (hk : k ∈ hcons R F m) (v : V)
    (hv : howner R k = Sum.inl v) : ParLoc G v (howner R m) := by
  rcases m with v' | ⟨ω, w⟩ | p | u
  · simp only [hcons] at hk
    cases hf : fwd F v' with
    | none => simp [hf] at hk
    | some ω =>
      simp only [hf, Finset.mem_singleton] at hk
      subst hk
      unfold fwd at hf
      split_ifs at hf with h
      simp only [Option.some.injEq] at hf
      subst hf
      refine firstSl_loc R _ _ (fun hn => ?_) (fun hne => ?_) v hv
      · exact R.dir_nil _ hn
      · exact R.dir_head _ hne
  · simp only [hcons] at hk
    split_ifs at hk with hval
    · simp only [Finset.mem_singleton] at hk
      subst hk
      unfold nextSl at hv
      cases hs : succIn (R.nodes ω) w with
      | some w' =>
        simp only [hs, rel, howner, Sum.inl.injEq] at hv
        subst hv
        obtain ⟨i, hi, h1, h2⟩ := succIn_some hs
        have := R.nodes_step ω i hi
        rw [h1, h2] at this
        exact this
      | none =>
        simp only [hs, own, howner, Sum.inl.injEq] at hv
        subst hv
        obtain ⟨hne, hlast⟩ := succIn_none hs hval.2
        have := R.nodes_last ω hne
        rw [hlast] at this
        exact this
    · simp at hk
  · simp only [hcons] at hk
    split_ifs at hk with hp
    · have hside : ∀ side : Bool, k = firstSl R (Sum.inr (p, side)) →
          ParLoc G v (howner R (Sum.inr (Sum.inr (Sum.inl p)))) := by
        intro side hks
        subst hks
        simp only [howner]
        refine firstSl_loc R _ _ (fun hn => ?_) (fun hne => ?_) v hv
        · rcases hb : R.biRoot p with w₀ | u₀
          · exact R.fork_nil p side w₀ hb hn
          · exact R.conf_nil p side u₀ hb hn
        · rcases hb : R.biRoot p with w₀ | u₀
          · exact R.fork_head p side w₀ hb hne
          · exact R.conf_head p side u₀ hb hne
      rcases Finset.mem_insert.mp hk with h | h
      · exact hside false h
      · exact hside true (Finset.mem_singleton.mp h)
    · simp at hk
  · simp [hcons] at hk

/-- The hedge Walsh network with Y-coefficients `d`. -/
@[reducible] noncomputable def net (R' : RouteData G X Y)
    (F' : (latProjGraph G X Y).CForest (S.subtype (· ∈ X)))
    (d : V → ℝ) (hd : ∀ s ∈ S, |d s| ≤ 3 / 4) : WalshNet G S where
  Sl := HSl G X Y
  owner := howner R'
  coef := hcoef R' F'
  cons := hcons R' F'
  coef_le k := by
    rcases k with v | ⟨ω, w⟩ | p | u <;> simp only [hcoef] <;> (try split_ifs) <;> norm_num
  cons_loc := cons_loc R' F'
  sk := own
  sk_owner _ _ := rfl
  sk_coef s hs := by simp [hcoef, own, hs]
  aS _ := 1 / 4
  bS := d
  abS_le s hs := by
    have := hd s hs
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
  rdY := hrdY S
  rdY_loc s _ m hm := by
    simp only [hrdY, Finset.mem_image, Finset.mem_filter] at hm
    obtain ⟨u, ⟨_, hu⟩, rfl⟩ := hm
    exact hu

/-- Relay slots that carry a live channel. -/
def isRelSl : HSl G X Y → Prop
  | Sum.inr (Sum.inl (ω, w)) => validRel R F ω w
  | _ => False

instance : DecidablePred (isRelSl R F) := fun k => by
  rcases k with v | ⟨ω, w⟩ | p | u <;> (unfold isRelSl; infer_instance)

/-- Active nodes of the input functional: own bits of the forest and live relays. -/
noncomputable def Lset (R' : RouteData G X Y)
    (F' : (latProjGraph G X Y).CForest (S.subtype (· ∈ X))) : Finset (HSl G X Y) :=
  Finset.univ.filter (fun k => (∃ v ∈ Bset F', k = own v) ∨ isRelSl R' F' k)

lemma mem_Bset {v : V} : v ∈ Bset F ↔ ∃ hx : v ∈ X, (⟨v, hx⟩ : Vlp X) ∈ F.verts := by
  simp [Bset]

lemma Bset_sub_X {v : V} (h : v ∈ Bset F) : v ∈ X := ((mem_Bset F).mp h).1

lemma S_sub_Bset (hSX : S ⊆ X) {s : V} (hs : s ∈ S) : s ∈ Bset F :=
  (mem_Bset F).mpr ⟨hSX hs, F.R_sub (Finset.mem_subtype.mpr hs)⟩

lemma nodes_W {ω : WireIdx G X Y} {w : V} (h : w ∈ R.nodes ω) :
    w ∈ G.ancIn (Finset.univ \ Y) X \ X := R.nodes_mem ω w h

lemma W_notY {w : V} (h : w ∈ G.ancIn (Finset.univ \ Y) X \ X) : w ∉ Y := by
  have := G.ancIn_subset (Finset.univ \ Y) X (Finset.mem_sdiff.mp h).1
  exact (Finset.mem_sdiff.mp this).2

lemma W_notX {w : V} (h : w ∈ G.ancIn (Finset.univ \ Y) X \ X) : w ∉ X :=
  (Finset.mem_sdiff.mp h).2

lemma mem_Lset {k : HSl G X Y} :
    k ∈ Lset R F ↔ (∃ v ∈ Bset F, k = own v) ∨ isRelSl R F k := by
  unfold Lset
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

variable (d : V → ℝ) (hd : ∀ s ∈ S, |d s| ≤ 3 / 4)

lemma net_mem_RaN {n m : HSl G X Y} :
    m ∈ (net R F d hd).RaN n ↔ m = n ∨ n ∈ hcons R F m := by
  unfold WalshNet.RaN
  rw [Finset.mem_insert, WalshNet.mem_rd]

lemma net_mem_RbN {T : Finset V} {n m : HSl G X Y} (h : m ∈ (net R F d hd).RbN T n) :
    (∃ v, m = own v) ∨ (∃ u, m = rr u) := by
  unfold WalshNet.RbN at h
  revert h
  split
  · rename_i v hv
    split_ifs with hc
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · left; exact ⟨v, h.trans hc.2⟩
      · right
        simp only [net, hrdY, Finset.mem_image] at h
        obtain ⟨u, _, rfl⟩ := h
        exact ⟨u, rfl⟩
    · simp
  · simp

/-- Occurrence count of a bit that no Y-term reads. -/
lemma cntL_eq {T : Finset V} (L A : Finset (HSl G X Y)) (m : HSl G X Y)
    (hmRb : ∀ n, m ∉ (net R F d hd).RbN T n) (hmc : m ∉ hcons R F m) :
    cntL L (net R F d hd).RaN ((net R F d hd).RbN T) A m =
      (if m ∈ A then 1 else 0) + (A.filter (fun n => n ∈ hcons R F m)).card := by
  unfold cntL
  have h2 : (L \ A).filter (fun n => m ∈ (net R F d hd).RbN T n) = ∅ :=
    Finset.filter_false_of_mem (fun n _ => hmRb n)
  rw [h2, Finset.card_empty, add_zero]
  have h1 : A.filter (fun n => m ∈ (net R F d hd).RaN n) =
      A.filter (fun n => n = m) ∪ A.filter (fun n => n ∈ hcons R F m) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr (fun n _ => by rw [net_mem_RaN, eq_comm])
  rw [h1, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_eq']
    split_ifs <;> simp
  · rw [Finset.disjoint_filter]
    rintro n _ rfl
    exact hmc

lemma card_filter_single (A : Finset (HSl G X Y)) (x : HSl G X Y) :
    (A.filter (fun n => n ∈ ({x} : Finset (HSl G X Y)))).card = if x ∈ A then 1 else 0 := by
  have : A.filter (fun n => n ∈ ({x} : Finset (HSl G X Y))) = A.filter (fun n => x = n) :=
    Finset.filter_congr (fun n _ => by rw [Finset.mem_singleton, eq_comm])
  rw [this, Finset.filter_eq]
  split_ifs <;> simp

lemma card_filter_pair (A : Finset (HSl G X Y)) {x y : HSl G X Y} (hxy : x ≠ y) :
    (A.filter (fun n => n ∈ ({x, y} : Finset (HSl G X Y)))).card =
      (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) := by
  have : A.filter (fun n => n ∈ ({x, y} : Finset (HSl G X Y))) =
      A.filter (fun n => x = n) ∪ A.filter (fun n => y = n) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr (fun n _ => by
      rw [Finset.mem_insert, Finset.mem_singleton, eq_comm, @eq_comm _ n y])
  rw [this, Finset.card_union_of_disjoint, Finset.filter_eq, Finset.filter_eq]
  · split_ifs <;> simp
  · rw [Finset.disjoint_filter]
    rintro n _ rfl rfl
    exact hxy rfl

lemma iff_of_not_odd {a b : Prop} [Decidable a] [Decidable b]
    (h : ¬ Odd ((if a then 1 else 0) + (if b then 1 else 0))) : (a ↔ b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

lemma firstSl_nil {ω : WireIdx G X Y} (hn : R.nodes ω = []) : firstSl R ω = own (dstV ω) := by
  unfold firstSl; rw [hn]

lemma firstSl_cons {ω : WireIdx G X Y} {a : V} {t : List V} (hn : R.nodes ω = a :: t) :
    firstSl R ω = rel ω a := by
  unfold firstSl; rw [hn]

lemma firstSl_inl (ω : WireIdx G X Y) : ∃ v, howner R (firstSl R ω) = Sum.inl v := by
  cases hn : R.nodes ω with
  | nil => rw [firstSl_nil R hn]; exact ⟨_, rfl⟩
  | cons a t => rw [firstSl_cons R hn]; exact ⟨_, rfl⟩

lemma nextSl_inl (ω : WireIdx G X Y) (w : V) : ∃ v, howner R (nextSl R ω w) = Sum.inl v := by
  unfold nextSl
  cases succIn (R.nodes ω) w with
  | none => exact ⟨_, rfl⟩
  | some w' => exact ⟨_, rfl⟩

lemma hcons_owner_inl {m k : HSl G X Y} (hk : k ∈ hcons R F m) :
    ∃ v, howner R k = Sum.inl v := by
  rcases m with v' | ⟨ω, w⟩ | p | u
  · simp only [hcons] at hk
    cases hf : fwd F v' with
    | none => simp [hf] at hk
    | some ω =>
      simp only [hf, Finset.mem_singleton] at hk
      subst hk; exact firstSl_inl R ω
  · simp only [hcons] at hk
    split_ifs at hk
    · simp only [Finset.mem_singleton] at hk; subst hk; exact nextSl_inl R ω w
    · simp at hk
  · simp only [hcons] at hk
    split_ifs at hk
    · rcases Finset.mem_insert.mp hk with h | h
      · subst h; exact firstSl_inl R _
      · rw [Finset.mem_singleton.mp h]; exact firstSl_inl R _
    · simp at hk
  · simp [hcons] at hk

lemma not_mem_hcons_self (m : HSl G X Y) : m ∉ hcons R F m := by
  intro hm
  obtain ⟨v, hv⟩ := hcons_owner_inl R F hm
  exact ParLoc_ne (cons_loc R F m m hm v hv) hv

lemma W_of_fork {p : Ulp G X Y} {w₀ : V} (h : R.biRoot p = Sum.inl w₀) :
    w₀ ∉ X ∪ Y := by
  have hw := R.biRoot_fork_mem p w₀ h
  simp only [Finset.mem_union, not_or]
  exact ⟨W_notX hw, W_notY hw⟩

lemma rel_mem_Msum {ω : WireIdx G X Y} {w : V} (hv : validRel R F ω w) :
    rel ω w ∈ (net R F d hd).Msum X Y := by
  simp only [WalshNet.Msum, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v hov
  have : w = v := Sum.inl_injective hov
  subst this
  have hw := nodes_W R hv.2
  simp only [Finset.mem_union, not_or]
  exact ⟨W_notX hw, W_notY hw⟩

lemma rt_mem_Msum (p : Ulp G X Y) : rt p ∈ (net R F d hd).Msum X Y := by
  simp only [WalshNet.Msum, Finset.mem_filter, Finset.mem_univ, true_and]
  intro v hov
  exact W_of_fork R hov

lemma rel_not_RbN {T : Finset V} (ω : WireIdx G X Y) (w : V) (n : HSl G X Y) :
    rel ω w ∉ (net R F d hd).RbN T n := by
  intro h
  rcases net_mem_RbN R F d hd h with ⟨v, hv⟩ | ⟨u, hu⟩
  · cases hv
  · cases hu

lemma rt_not_RbN {T : Finset V} (p : Ulp G X Y) (n : HSl G X Y) :
    rt p ∉ (net R F d hd).RbN T n := by
  intro h
  rcases net_mem_RbN R F d hd h with ⟨v, hv⟩ | ⟨u, hu⟩
  · cases hv
  · cases hu

lemma firstSl_ne (p : Ulp G X Y) :
    firstSl R (Sum.inr (p, false)) ≠ firstSl R (Sum.inr (p, true)) := by
  have hne : p.1.1.val ≠ p.1.2.val := p.2.1
  intro h
  cases h0 : R.nodes (Sum.inr (p, false)) with
  | nil =>
    cases h1 : R.nodes (Sum.inr (p, true)) with
    | nil =>
      rw [firstSl_nil R h0, firstSl_nil R h1] at h
      exact hne (Sum.inl_injective h)
    | cons b t => rw [firstSl_nil R h0, firstSl_cons R h1] at h; cases h
  | cons a t =>
    cases h1 : R.nodes (Sum.inr (p, true)) with
    | nil => rw [firstSl_cons R h0, firstSl_nil R h1] at h; cases h
    | cons b t' =>
      rw [firstSl_cons R h0, firstSl_cons R h1] at h
      simp [rel] at h

lemma dst_mem_verts {ω : WireIdx G X Y} (hω : actW F ω) : wireDst ω ∈ F.verts := by
  rcases ω with e | ⟨p, side⟩
  · exact (F.dir_sub _ _ hω).2.1
  · have := F.lat_sub p hω
    cases side
    · exact this.1
    · exact this.2

/-- **Hedge odd-bit property under its own input.** -/
theorem hodd_input (hSX : S ⊆ X) {s₀ : V} (hs₀ : s₀ ∈ S) :
    ∀ A ⊆ Lset R F, A.Nonempty → A ≠ Lset R F →
      ∃ m ∈ (net R F d hd).Msum X Y,
        Odd (cntL (Lset R F) (net R F d hd).RaN ((net R F d hd).RbN S) A m) := by
  intro A hAL hne hneq
  by_contra hcon
  push_neg at hcon
  have hrel : ∀ ω w, validRel R F ω w → (rel ω w ∈ A ↔ nextSl R ω w ∈ A) := by
    intro ω w hv
    have h := hcon (rel ω w) (rel_mem_Msum R F d hd hv)
    rw [cntL_eq R F d hd _ A _ (rel_not_RbN R F d hd ω w) (not_mem_hcons_self R F _)] at h
    have hc : hcons R F (rel ω w) = {nextSl R ω w} := by
      simp only [hcons, rel]; rw [if_pos hv]
    rw [hc, card_filter_single] at h
    exact iff_of_not_odd (Nat.not_odd_iff_even.mpr h)
  have hroot : ∀ p ∈ F.latEdges,
      (firstSl R (Sum.inr (p, false)) ∈ A ↔ firstSl R (Sum.inr (p, true)) ∈ A) := by
    intro p hp
    have h := hcon (rt p) (rt_mem_Msum R F d hd p)
    rw [cntL_eq R F d hd _ A _ (rt_not_RbN R F d hd p) (not_mem_hcons_self R F _)] at h
    have hc : hcons R F (rt p) =
        {firstSl R (Sum.inr (p, false)), firstSl R (Sum.inr (p, true))} := by
      simp only [hcons, rt]; rw [if_pos hp]
    rw [hc, card_filter_pair _ (firstSl_ne R p)] at h
    have hrtA : rt p ∉ A := by
      intro h'
      rcases (mem_Lset R F).mp (hAL h') with ⟨v, _, hv⟩ | hr
      · cases hv
      · exact hr
    rw [if_neg hrtA, zero_add] at h
    exact iff_of_not_odd (Nat.not_odd_iff_even.mpr h)
  have hchain : ∀ ω, actW F ω → ∀ w ∈ R.nodes ω, (rel ω w ∈ A ↔ own (dstV ω) ∈ A) :=
    fun ω hω => chain_iff (R.nodes_nodup ω) (fun k => k ∈ A) (rel ω) (own (dstV ω))
      (fun w hw => hrel ω w ⟨hω, hw⟩)
  have hwire : ∀ ω, actW F ω → (firstSl R ω ∈ A ↔ own (dstV ω) ∈ A) := by
    intro ω hω
    cases hn : R.nodes ω with
    | nil => rw [firstSl_nil R hn]
    | cons a t =>
      rw [firstSl_cons R hn]
      exact hchain ω hω a (by rw [hn]; exact List.mem_cons_self)
  have hedge : ∀ p ∈ F.latEdges, (own p.1.1.val ∈ A ↔ own p.1.2.val ∈ A) := by
    intro p hp
    have h1 := hwire (Sum.inr (p, false)) hp
    have h2 := hwire (Sum.inr (p, true)) hp
    exact h1.symm.trans ((hroot p hp).trans h2)
  have hs0v : (⟨s₀, hSX hs₀⟩ : Vlp X) ∈ F.verts := F.R_sub (Finset.mem_subtype.mpr hs₀)
  have hconn : ∀ x ∈ F.verts, (own x.val ∈ A ↔ own s₀ ∈ A) := by
    intro x hx
    have hpath := F.bi_connected x hx _ hs0v
    have key : ∀ z, Relation.ReflTransGen (fun a b => a ∈ F.verts ∧ b ∈ F.verts ∧
        ∃ u ∈ F.latEdges, ((latProjGraph G X Y).uChild₁ u = a ∧
          (latProjGraph G X Y).uChild₂ u = b) ∨
          ((latProjGraph G X Y).uChild₁ u = b ∧ (latProjGraph G X Y).uChild₂ u = a)) x z →
        (own x.val ∈ A ↔ own z.val ∈ A) := by
      intro z hz
      induction hz with
      | refl => exact Iff.rfl
      | @tail b c _ hbc ih =>
        obtain ⟨_, _, u, hu, h⟩ := hbc
        have he := hedge u hu
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 : u.1.1 = b := h1
          have e2 : u.1.2 = c := h2
          rw [e1, e2] at he; exact ih.trans he
        · have e1 : u.1.1 = c := h1
          have e2 : u.1.2 = b := h2
          rw [e1, e2] at he; exact ih.trans he.symm
    exact key _ hpath
  have hall : ∀ k ∈ Lset R F, (k ∈ A ↔ own s₀ ∈ A) := by
    intro k hk
    rcases (mem_Lset R F).mp hk with ⟨v, hvB, rfl⟩ | hr
    · obtain ⟨hx, hvv⟩ := (mem_Bset F).mp hvB
      exact hconn ⟨v, hx⟩ hvv
    · rcases k with v | ⟨ω, w⟩ | p | u
      · exact absurd hr (by simp [isRelSl])
      · have hv : validRel R F ω w := hr
        exact (hchain ω hv.1 w hv.2).trans (hconn _ (dst_mem_verts F hv.1))
      · exact absurd hr (by simp [isRelSl])
      · exact absurd hr (by simp [isRelSl])
  by_cases h0 : own s₀ ∈ A
  · apply hneq
    apply Finset.Subset.antisymm hAL
    intro k hk
    exact (hall k hk).mpr h0
  · apply Finset.not_nonempty_iff_eq_empty.mpr _ hne
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    exact h0 ((hall k (hAL hk)).mp hk)

lemma card_filter_RaN (L : Finset (HSl G X Y)) (m : HSl G X Y) :
    (L.filter (fun n => m ∈ (net R F d hd).RaN n)).card =
      (if m ∈ L then 1 else 0) + (L.filter (fun n => n ∈ hcons R F m)).card := by
  have h1 : L.filter (fun n => m ∈ (net R F d hd).RaN n) =
      L.filter (fun n => n = m) ∪ L.filter (fun n => n ∈ hcons R F m) := by
    rw [← Finset.filter_or]
    exact Finset.filter_congr (fun n _ => by rw [net_mem_RaN, eq_comm])
  rw [h1, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_eq']
    split_ifs <;> simp
  · rw [Finset.disjoint_filter]
    rintro n _ rfl
    exact not_mem_hcons_self R F n

lemma mem_RbN_iff {n m : HSl G X Y} :
    m ∈ (net R F d hd).RbN S n ↔ ∃ s ∈ S, n = own s ∧ (m = own s ∨ m ∈ hrdY S s) := by
  unfold WalshNet.RbN
  rcases n with v | ⟨ω, w⟩ | p | u
  · show m ∈ (if v ∈ S ∧ own v = own v then insert (own v) (hrdY S v) else ∅) ↔ _
    by_cases hv : v ∈ S
    · rw [if_pos ⟨hv, rfl⟩, Finset.mem_insert]
      constructor
      · intro h; exact ⟨v, hv, rfl, h⟩
      · rintro ⟨s, _, hs, h⟩
        have : v = s := Sum.inl_injective hs
        subst this; exact h
    · rw [if_neg (fun h => hv h.1)]
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro s hs h
      exfalso
      have := Sum.inl_injective h
      subst this
      exact hv hs
  · show m ∈ (if w ∈ S ∧ rel ω w = own w then insert (rel ω w) (hrdY S w) else ∅) ↔ _
    rw [if_neg (fun h => by cases h.2)]
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro s _ h; cases h
  · show m ∈ (match R.biRoot p with
      | Sum.inl v => if v ∈ S ∧ rt p = own v then insert (rt p) (hrdY S v) else ∅
      | Sum.inr _ => ∅) ↔ _
    rcases R.biRoot p with v | u
    · show m ∈ (if v ∈ S ∧ rt p = own v then insert (rt p) (hrdY S v) else ∅) ↔ _
      rw [if_neg (fun h => by cases h.2)]
      simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro s _ h; cases h
    · simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
      intro s _ h; cases h
  · show m ∈ (∅ : Finset (HSl G X Y)) ↔ _
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro s _ h; cases h

lemma own_mem_Lset {v : V} : own v ∈ Lset R F ↔ v ∈ Bset F := by
  rw [mem_Lset]
  constructor
  · rintro (⟨v', hv', h⟩ | h)
    · rw [Sum.inl_injective h]; exact hv'
    · exact absurd h (by simp [isRelSl, own])
  · intro h; exact Or.inl ⟨v, h, rfl⟩

lemma firstSl_mem_L {ω : WireIdx G X Y} (hω : actW F ω) : firstSl R ω ∈ Lset R F := by
  cases hn : R.nodes ω with
  | nil =>
    rw [firstSl_nil R hn, own_mem_Lset, mem_Bset]
    exact ⟨_, dst_mem_verts F hω⟩
  | cons a t =>
    rw [firstSl_cons R hn, mem_Lset]
    right
    show validRel R F ω a
    exact ⟨hω, by rw [hn]; exact List.mem_cons_self⟩

lemma nextSl_mem_L {ω : WireIdx G X Y} {w : V} (hv : validRel R F ω w) :
    nextSl R ω w ∈ Lset R F := by
  unfold nextSl
  cases hs : succIn (R.nodes ω) w with
  | none =>
    rw [own_mem_Lset, mem_Bset]
    exact ⟨_, dst_mem_verts F hv.1⟩
  | some w' =>
    rw [mem_Lset]
    right
    show validRel R F ω w'
    obtain ⟨i, hi, _, h2⟩ := succIn_some hs
    exact ⟨hv.1, by rw [← h2]; exact List.getElem_mem _⟩

lemma fwd_some {v : V} {ω : WireIdx G X Y} (h : fwd F v = some ω) : actW F ω := by
  unfold fwd at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact (F.nonroot_unique_child _ hc.2).exists.choose_spec

lemma fwd_isSome {v : V} : (fwd F v).isSome ↔ (v ∈ Bset F ∧ v ∉ S) := by
  unfold fwd
  rw [mem_Bset]
  split_ifs with hc
  · simp only [Option.isSome_some, true_iff]
    obtain ⟨hx, hv⟩ := hc
    rw [Finset.mem_sdiff, Finset.mem_subtype] at hv
    exact ⟨⟨hx, hv.1⟩, hv.2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and, not_not]
    rintro ⟨hx, hv⟩
    by_contra hs
    exact hc ⟨hx, Finset.mem_sdiff.mpr ⟨hv, by rw [Finset.mem_subtype]; exact hs⟩⟩

lemma hcons_own_card (v : V) :
    ((Lset R F).filter (fun n => n ∈ hcons R F (own v))).card =
      if v ∈ Bset F ∧ v ∉ S then 1 else 0 := by
  show ((Lset R F).filter (fun n => n ∈ (match fwd F v with
      | some ω => ({firstSl R ω} : Finset (HSl G X Y))
      | none => ∅))).card = _
  cases hf : fwd F v with
  | none =>
    have : ¬ (v ∈ Bset F ∧ v ∉ S) := by
      rw [← fwd_isSome F, hf]; simp
    rw [if_neg this]
    simp
  | some ω =>
    have : v ∈ Bset F ∧ v ∉ S := by
      rw [← fwd_isSome F, hf]; simp
    rw [if_pos this, card_filter_single, if_pos (firstSl_mem_L R F (fwd_some F hf))]

lemma cB_own (hSX : S ⊆ X) (v : V) :
    ((Lset R F).filter (fun n => own v ∈ (net R F d hd).RbN S n)).card =
      if v ∈ S then 1 else 0 := by
  have : (Lset R F).filter (fun n => own v ∈ (net R F d hd).RbN S n) =
      (Lset R F).filter (fun n => own v = n ∧ v ∈ S) := by
    apply Finset.filter_congr
    intro n _
    rw [mem_RbN_iff]
    constructor
    · rintro ⟨s, hs, rfl, h | h⟩
      · have : v = s := Sum.inl_injective h
        subst this; exact ⟨rfl, hs⟩
      · simp only [hrdY, Finset.mem_image] at h
        obtain ⟨u, _, hu⟩ := h; cases hu
    · rintro ⟨rfl, hv⟩
      exact ⟨v, hv, rfl, Or.inl rfl⟩
  rw [this]
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    have h2 : (Lset R F).filter (fun n => own v = n ∧ v ∈ S) =
        (Lset R F).filter (fun n => own v = n) :=
      Finset.filter_congr (fun n _ => by simp [hv])
    rw [h2, Finset.filter_eq, if_pos ((own_mem_Lset R F).mpr (S_sub_Bset F hSX hv))]
    simp
  · rw [if_neg hv]
    simp [hv]

lemma cB_rr (hSX : S ⊆ X) (u : U) :
    ((Lset R F).filter (fun n => rr u ∈ (net R F d hd).RbN S n)).card =
      if u ∈ G.uIn S then 2 else 0 := by
  have : (Lset R F).filter (fun n => rr u ∈ (net R F d hd).RbN S n) =
      (Lset R F).filter (fun n => u ∈ G.uIn S ∧
        n ∈ ({own (G.uChild₁ u), own (G.uChild₂ u)} : Finset (HSl G X Y))) := by
    apply Finset.filter_congr
    intro n _
    rw [mem_RbN_iff]
    constructor
    · rintro ⟨s, hs, rfl, h | h⟩
      · cases h
      · simp only [hrdY, Finset.mem_image, Finset.mem_filter] at h
        obtain ⟨u', ⟨hu', hch⟩, hu⟩ := h
        have : u' = u := by simpa [rr] using hu
        subst this
        refine ⟨hu', ?_⟩
        rcases hch with h1 | h1
        · rw [← h1]; exact Finset.mem_insert_self _ _
        · rw [← h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rintro ⟨hu, hn⟩
      have hu' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := by
        simpa [SemiMarkovianGraph.uIn] using hu
      rcases Finset.mem_insert.mp hn with h | h
      · refine ⟨_, hu'.1, h, Or.inr ?_⟩
        simp only [hrdY, Finset.mem_image, Finset.mem_filter]
        exact ⟨u, ⟨hu, Or.inl rfl⟩, rfl⟩
      · refine ⟨_, hu'.2, Finset.mem_singleton.mp h, Or.inr ?_⟩
        simp only [hrdY, Finset.mem_image, Finset.mem_filter]
        exact ⟨u, ⟨hu, Or.inr rfl⟩, rfl⟩
  rw [this]
  by_cases hu : u ∈ G.uIn S
  · have h2 : (Lset R F).filter (fun n => u ∈ G.uIn S ∧
        n ∈ ({own (G.uChild₁ u), own (G.uChild₂ u)} : Finset (HSl G X Y))) =
        (Lset R F).filter (fun n =>
          n ∈ ({own (G.uChild₁ u), own (G.uChild₂ u)} : Finset (HSl G X Y))) :=
      Finset.filter_congr (fun n _ => by simp [hu])
    have hne : own (G.uChild₁ u) ≠ (own (G.uChild₂ u) : HSl G X Y) :=
      fun h => G.uChild_ne u (Sum.inl_injective h)
    have hu' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := by
      simpa [SemiMarkovianGraph.uIn] using hu
    rw [h2, card_filter_pair _ hne, if_pos ((own_mem_Lset R F).mpr (S_sub_Bset F hSX hu'.1)),
      if_pos ((own_mem_Lset R F).mpr (S_sub_Bset F hSX hu'.2)), if_pos hu]
  · rw [if_neg hu]
    simp [hu]

lemma slot_cases (m : HSl G X Y) : (∃ v, m = own v) ∨ (∃ ω w, m = rel ω w) ∨
    (∃ p, m = rt p) ∨ ∃ u, m = rr u := by
  rcases m with v | ⟨ω, w⟩ | p | u
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr (Or.inl ⟨ω, w, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, rfl⟩))

lemma rel_mem_Lset {ω : WireIdx G X Y} {w : V} : rel ω w ∈ Lset R F ↔ validRel R F ω w := by
  rw [mem_Lset]
  constructor
  · rintro (⟨v, _, h⟩ | h)
    · cases h
    · exact h
  · intro h; exact Or.inr h

lemma rt_not_mem_Lset (p : Ulp G X Y) : rt p ∉ Lset R F := by
  rw [mem_Lset]
  rintro (⟨v, _, h⟩ | h)
  · cases h
  · exact h

lemma rr_not_mem_Lset (u : U) : rr u ∉ Lset R F := by
  rw [mem_Lset]
  rintro (⟨v, _, h⟩ | h)
  · cases h
  · exact h

/-- **Hedge survivor characters agree pointwise.** -/
theorem heven_input (hSX : S ⊆ X) (y : HSl G X Y → Bool) :
    ∏ n ∈ Lset R F, chiSet ((net R F d hd).RaN n) y =
      ∏ n ∈ Lset R F, chiSet ((net R F d hd).RbN S n) y := by
  rw [prod_chiSet_eq_pow, prod_chiSet_eq_pow]
  apply Finset.prod_congr rfl
  intro m _
  apply chi_pow_eq_of_even
  rw [card_filter_RaN]
  rcases slot_cases m with ⟨v, rfl⟩ | ⟨ω, w, rfl⟩ | ⟨p, rfl⟩ | ⟨u, rfl⟩
  · rw [cB_own R F d hd hSX v, hcons_own_card]
    by_cases hS' : v ∈ S
    · have hB := S_sub_Bset F hSX hS'
      rw [if_pos ((own_mem_Lset R F).mpr hB), if_neg (fun h => h.2 hS'), if_pos hS']
      decide
    · rw [if_neg hS']
      by_cases hB : v ∈ Bset F
      · rw [if_pos ((own_mem_Lset R F).mpr hB), if_pos ⟨hB, hS'⟩]; decide
      · rw [if_neg (fun h => hB ((own_mem_Lset R F).mp h)), if_neg (fun h => hB h.1)]; decide
  · have hb : ((Lset R F).filter (fun n => rel ω w ∈ (net R F d hd).RbN S n)).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.filter_false_of_mem (fun n _ => rel_not_RbN R F d hd ω w n)
    rw [hb]
    by_cases hv : validRel R F ω w
    · have hc : hcons R F (rel ω w) = {nextSl R ω w} := by
        simp only [hcons, rel]; rw [if_pos hv]
      rw [hc, card_filter_single, if_pos ((rel_mem_Lset R F).mpr hv),
        if_pos (nextSl_mem_L R F hv)]
      decide
    · have hc : hcons R F (rel ω w) = ∅ := by
        simp only [hcons, rel]; rw [if_neg hv]
      rw [hc, if_neg (fun h => hv ((rel_mem_Lset R F).mp h))]
      simp
  · have hb : ((Lset R F).filter (fun n => rt p ∈ (net R F d hd).RbN S n)).card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.filter_false_of_mem (fun n _ => rt_not_RbN R F d hd p n)
    rw [hb, if_neg (rt_not_mem_Lset R F p)]
    by_cases hp : p ∈ F.latEdges
    · have hc : hcons R F (rt p) =
          {firstSl R (Sum.inr (p, false)), firstSl R (Sum.inr (p, true))} := by
        simp only [hcons, rt]; rw [if_pos hp]
      rw [hc, card_filter_pair _ (firstSl_ne R p),
        if_pos (firstSl_mem_L R F (ω := Sum.inr (p, false)) hp),
        if_pos (firstSl_mem_L R F (ω := Sum.inr (p, true)) hp)]
      decide
    · have hc : hcons R F (rt p) = ∅ := by
        simp only [hcons, rt]; rw [if_neg hp]
      rw [hc]; simp
  · rw [cB_rr R F d hd hSX u, if_neg (rr_not_mem_Lset R F u)]
    have hc : hcons R F (rr u) = ∅ := by simp [hcons, rr]
    rw [hc]
    split_ifs <;> simp

lemma Lset_sub_Pres (hDisj : Disjoint X Y) : Lset R F ⊆ (net R F d hd).Pres Y := by
  intro k hk
  rw [WalshNet.mem_Pres]
  rcases (mem_Lset R F).mp hk with ⟨v, hvB, rfl⟩ | hr
  · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hDisj (Bset_sub_X F hvB)⟩, rfl⟩
  · rcases slot_cases k with ⟨v, rfl⟩ | ⟨ω, w, rfl⟩ | ⟨p, rfl⟩ | ⟨u, rfl⟩
    · exact absurd hr (by simp [isRelSl, own])
    · have hv : validRel R F ω w := hr
      exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, W_notY (nodes_W R hv.2)⟩, rfl⟩
    · exact absurd hr (by simp [isRelSl, rt])
    · exact absurd hr (by simp [isRelSl, rr])

lemma hinact_L (hSX : S ⊆ X) {T : Finset V} (hT : T ⊆ S) (Y' : Finset V) :
    ∀ k ∈ (net R F d hd).Pres Y', k ∉ Lset R F →
      (net R F d hd).coef k = 0 ∧
        ∀ v, (net R F d hd).owner k = Sum.inl v → ¬ (v ∈ T ∧ k = (net R F d hd).sk v) := by
  intro k _ hkL
  refine ⟨?_, ?_⟩
  · rcases slot_cases k with ⟨v, rfl⟩ | ⟨ω, w, rfl⟩ | ⟨p, rfl⟩ | ⟨u, rfl⟩
    · show hcoef R F (own v) = 0
      simp only [hcoef, own]
      rw [if_neg (fun h => hkL ((own_mem_Lset R F).mpr h.1))]
    · show hcoef R F (rel ω w) = 0
      simp only [hcoef, rel]
      rw [if_neg (fun h => hkL ((rel_mem_Lset R F).mpr h))]
    · rfl
    · rfl
  · rintro v _ ⟨hvT, hk⟩
    apply hkL
    rw [hk]
    exact (own_mem_Lset R F).mpr (S_sub_Bset F hSX (hT hvT))

/-- **Hedge killing**: the hedge block's `T = S` functional vanishes under its own input. -/
theorem hedge_kill (hDisj : Disjoint X Y) (hSX : S ⊆ X) {s₀ : V} (hs₀ : s₀ ∈ S)
    (hab : ∏ n ∈ Lset R F, (net R F d hd).aN S n + ∏ n ∈ Lset R F, (net R F d hd).bN S n = 0)
    (o : ∀ v, (net R F d hd).NDom v) :
    (net R F d hd).block.Phi S X Y o = 0 := by
  rw [WalshNet.Phi_flat _ (subset_refl S)]
  apply mul_eq_zero_of_right
  have hsplit := fun y => (net R F d hd).prod_split (T := S) (Lset_sub_Pres R F d hd hDisj)
    (hinact_L R F d hd hSX (subset_refl S) Y) y
  simp only [hsplit]
  have hflat := flatL_kill (Lset R F) (net R F d hd).RaN ((net R F d hd).RbN S)
    ((net R F d hd).aN S) ((net R F d hd).bN S) ((net R F d hd).Msum X Y)
    ((net R F d hd).bitO o (fun _ _ => false))
    (hodd_input R F d hd hSX hs₀) (heven_input R F d hd hSX) hab
  refine Eq.trans (b := (1 / 2 : ℝ) ^ ((net R F d hd).Pres Y \ Lset R F).card *
    flatSumL (Lset R F) (net R F d hd).RaN ((net R F d hd).RbN S)
      ((net R F d hd).aN S) ((net R F d hd).bN S) ((net R F d hd).Msum X Y)
      ((net R F d hd).bitO o (fun _ _ => false))) ?_ (by rw [hflat, mul_zero])
  unfold flatSumL
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- No relay enters `S`: every leg or forest wire ending in `S` is a direct edge. -/
lemma leg_nodes_nil (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y) {ω : WireIdx G X Y}
    (hdst : dstV ω ∈ S) : R.nodes ω = [] := by
  by_contra hne
  have hlast := R.nodes_last ω hne
  have hw := nodes_W R (List.getLast_mem hne)
  have hpo : (R.nodes ω).getLast hne ∈ paOut G S := by
    unfold paOut
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => W_notX hw (hSX h), ?_⟩
    exact ⟨dstV ω, hdst, hlast⟩
  rcases Finset.mem_union.mp (hpa hpo) with h | h
  · exact W_notX hw h
  · exact W_notY hw h

lemma root_latent (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y) {p : Ulp G X Y} {side : Bool}
    (hdst : dstV (Sum.inr (p, side) : WireIdx G X Y) ∈ S) : ∃ u, R.biRoot p = Sum.inr u := by
  rcases h : R.biRoot p with w₀ | u
  · exfalso
    have hdir := R.fork_nil p side w₀ h (leg_nodes_nil R hSX hpa hdst)
    have hw := R.biRoot_fork_mem p w₀ h
    have hpo : w₀ ∈ paOut G S := by
      unfold paOut
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h' => W_notX hw (hSX h'),
        ⟨_, hdst, hdir⟩⟩
    rcases Finset.mem_union.mp (hpa hpo) with h' | h'
    · exact W_notX hw h'
    · exact W_notY hw h'
  · exact ⟨u, rfl⟩

lemma exists_cross_edge (hSX : S ⊆ X) {s₀ : V} (hs₀ : s₀ ∈ S)
    (hsub : S.subtype (· ∈ X) ⊂ F.verts) :
    ∃ p ∈ F.latEdges, ∃ side : Bool, dstV (Sum.inr (p, side) : WireIdx G X Y) ∈ S ∧
      dstV (Sum.inr (p, !side) : WireIdx G X Y) ∉ S := by
  obtain ⟨b, hb, hbS⟩ := Finset.exists_of_ssubset hsub
  obtain ⟨a, ha⟩ : (S.subtype (· ∈ X)).Nonempty :=
    ⟨⟨s₀, hSX hs₀⟩, Finset.mem_subtype.mpr hs₀⟩
  have haS : a.val ∈ S := Finset.mem_subtype.mp ha
  have hpath := F.bi_connected a (hsub.subset ha) b hb
  have key : ∀ z, Relation.ReflTransGen (fun a b => a ∈ F.verts ∧ b ∈ F.verts ∧
      ∃ u ∈ F.latEdges, ((latProjGraph G X Y).uChild₁ u = a ∧
        (latProjGraph G X Y).uChild₂ u = b) ∨
        ((latProjGraph G X Y).uChild₁ u = b ∧ (latProjGraph G X Y).uChild₂ u = a)) a z →
      z.val ∉ S → ∃ p ∈ F.latEdges, ∃ side : Bool,
        dstV (Sum.inr (p, side) : WireIdx G X Y) ∈ S ∧
        dstV (Sum.inr (p, !side) : WireIdx G X Y) ∉ S := by
    intro z hz
    induction hz with
    | refl => intro h; exact absurd haS h
    | @tail c e _ hce ih =>
      intro heS
      by_cases hcS : c.val ∈ S
      · obtain ⟨_, _, u, hu, h⟩ := hce
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨u, hu, false, ?_, ?_⟩
          · have : u.1.1 = c := h1
            show u.1.1.val ∈ S; rw [this]; exact hcS
          · have : u.1.2 = e := h2
            show u.1.2.val ∉ S; rw [this]; exact heS
        · refine ⟨u, hu, true, ?_, ?_⟩
          · have : u.1.2 = c := h2
            show u.1.2.val ∈ S; rw [this]; exact hcS
          · have : u.1.1 = e := h1
            show u.1.1.val ∉ S; rw [this]; exact heS
      · exact ih hcS
  exact key b hpath (fun h => hbS (Finset.mem_subtype.mpr h))

/-- Nodes of the target functional: the own bits of `S`. -/
noncomputable def Lt (S : Finset V) : Finset (HSl G X Y) := S.image own

lemma own_injective : Function.Injective (own : V → HSl G X Y) :=
  fun _ _ h => Sum.inl_injective h

lemma mem_Lt {k : HSl G X Y} : k ∈ Lt S ↔ ∃ s ∈ S, k = own s := by
  unfold Lt
  rw [Finset.mem_image]
  exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩, fun ⟨s, hs, h⟩ => ⟨s, hs, h.symm⟩⟩

lemma Lt_sub_Pres : Lt S ⊆ (net R F d hd).Pres (Finset.univ \ S) := by
  intro k hk
  obtain ⟨s, hs, rfl⟩ := (mem_Lt).mp hk
  rw [WalshNet.mem_Pres]
  exact ⟨s, by simp [hs], rfl⟩

lemma hinact_Lt (hSX : S ⊆ X) :
    ∀ k ∈ (net R F d hd).Pres (Finset.univ \ S), k ∉ Lt S →
      (net R F d hd).coef k = 0 ∧
        ∀ v, (net R F d hd).owner k = Sum.inl v → ¬ (v ∈ S ∧ k = (net R F d hd).sk v) := by
  intro k hk hkL
  obtain ⟨v, hv, hov⟩ := (WalshNet.mem_Pres _).mp hk
  have hvS : v ∈ S := by simpa using hv
  refine ⟨?_, ?_⟩
  · rcases slot_cases k with ⟨v', rfl⟩ | ⟨ω, w, rfl⟩ | ⟨p, rfl⟩ | ⟨u, rfl⟩
    · exfalso
      have : v' = v := Sum.inl_injective hov
      subst this
      exact hkL ((mem_Lt).mpr ⟨v', hvS, rfl⟩)
    · show hcoef R F (rel ω w) = 0
      simp only [hcoef, rel]
      rw [if_neg]
      intro hval
      have : w = v := Sum.inl_injective hov
      subst this
      exact W_notX (nodes_W R hval.2) (hSX hvS)
    · rfl
    · rfl
  · rintro v' _ ⟨hv'S, hk'⟩
    exact hkL ((mem_Lt).mpr ⟨v', hv'S, hk'⟩)

/-- **Hedge odd-bit property on the target `Q[S]`.** -/
theorem hodd_target (hS : G.IsSingleCComp S) (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y)
    {s₀ : V} (hs₀ : s₀ ∈ S) (hsub : S.subtype (· ∈ X) ⊂ F.verts) :
    ∀ A ⊆ Lt S, A.Nonempty →
      ∃ m ∈ (net R F d hd).Msum S (Finset.univ \ S),
        Odd (cntL (Lt S) (net R F d hd).RaN ((net R F d hd).RbN S) A m) := by
  intro A hAL hne
  by_cases hAeq : A = Lt S
  · obtain ⟨p, hp, side, hin, hout⟩ := exists_cross_edge F hSX hs₀ hsub
    obtain ⟨u, hu⟩ := root_latent R hSX hpa hin
    refine ⟨rt p, ?_, ?_⟩
    · simp only [WalshNet.Msum, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv
      have : howner R (rt p) = R.biRoot p := rfl
      rw [this, hu] at hv
      cases hv
    · rw [cntL_eq R F d hd _ A _ (rt_not_RbN R F d hd p) (not_mem_hcons_self R F _)]
      have hc : hcons R F (rt p) =
          {firstSl R (Sum.inr (p, false)), firstSl R (Sum.inr (p, true))} := by
        simp only [hcons, rt]; rw [if_pos hp]
      rw [hc, card_filter_pair _ (firstSl_ne R p)]
      have hrtA : rt p ∉ A := by
        intro h; obtain ⟨s, _, hs⟩ := (mem_Lt).mp (hAL h); cases hs
      have hinA : firstSl R (Sum.inr (p, side)) ∈ A := by
        rw [firstSl_nil R (leg_nodes_nil R hSX hpa hin), hAeq]
        exact (mem_Lt).mpr ⟨_, hin, rfl⟩
      have houtA : firstSl R (Sum.inr (p, !side)) ∉ A := by
        intro h
        rw [hAeq] at h
        obtain ⟨s, hs, hks⟩ := (mem_Lt).mp h
        cases hn : R.nodes (Sum.inr (p, !side)) with
        | nil =>
          rw [firstSl_nil R hn] at hks
          have : dstV (Sum.inr (p, !side) : WireIdx G X Y) = s := Sum.inl_injective hks
          exact hout (this ▸ hs)
        | cons a t => rw [firstSl_cons R hn] at hks; cases hks
      rw [if_neg hrtA, zero_add]
      cases side
      · simp only [Bool.not_false] at houtA
        rw [if_pos hinA, if_neg houtA]; decide
      · simp only [Bool.not_true] at houtA
        rw [if_neg houtA, if_pos hinA]; decide
  · let T := S.filter (fun s => own s ∈ A)
    have hTS : T ⊆ S := Finset.filter_subset _ _
    have hTne : T.Nonempty := by
      obtain ⟨k, hk⟩ := hne
      obtain ⟨s, hs, rfl⟩ := (mem_Lt).mp (hAL hk)
      exact ⟨s, Finset.mem_filter.mpr ⟨hs, hk⟩⟩
    have hTneq : T ≠ S := by
      intro hT
      apply hAeq
      apply Finset.Subset.antisymm hAL
      intro k hk
      obtain ⟨s, hs, rfl⟩ := (mem_Lt).mp hk
      rw [← hT] at hs
      exact (Finset.mem_filter.mp hs).2
    obtain ⟨u, huS, a, haT, b, hbT, hab⟩ := exists_crossing hS hTS hTne hTneq
    have hbS : b ∈ S := by
      have hu' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := by
        simpa [SemiMarkovianGraph.uIn] using huS
      rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 ▸ hu'.2
      · exact h1 ▸ hu'.1
    have hbA : own b ∉ A := fun h => hbT (Finset.mem_filter.mpr ⟨hbS, h⟩)
    refine ⟨rr u, ?_, ?_⟩
    · simp only [WalshNet.Msum, Finset.mem_filter, Finset.mem_univ, true_and]
      intro v hv; cases hv
    · unfold cntL
      have h1 : (A.filter (fun n => rr u ∈ (net R F d hd).RaN n)).card = 0 := by
        rw [card_filter_RaN]
        have hc : hcons R F (rr u) = ∅ := by simp [hcons, rr]
        rw [hc]
        have : rr u ∉ A := by
          intro h; obtain ⟨s, _, hs⟩ := (mem_Lt).mp (hAL h); cases hs
        rw [if_neg this]
        simp
      have h2 : (Lt S \ A).filter (fun n => rr u ∈ (net R F d hd).RbN S n) = {own b} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        constructor
        · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(mem_Lt).mpr ⟨b, hbS, rfl⟩, hbA⟩, ?_⟩
          rw [mem_RbN_iff]
          refine ⟨b, hbS, rfl, Or.inr ?_⟩
          simp only [hrdY, Finset.mem_image, Finset.mem_filter]
          refine ⟨u, ⟨huS, ?_⟩, rfl⟩
          rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Or.inr h2
          · exact Or.inl h1
        · intro n hn
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
          obtain ⟨hnL, hnA⟩ := Finset.mem_sdiff.mp hn1
          obtain ⟨s, hs, hns, h⟩ := (mem_RbN_iff R F d hd).mp hn2
          rcases h with h | h
          · cases h
          · simp only [hrdY, Finset.mem_image, Finset.mem_filter] at h
            obtain ⟨u', ⟨_, hch⟩, hu'⟩ := h
            have : u' = u := by simpa [rr] using hu'
            subst this
            subst hns
            have hsA : own s ∉ A := hnA
            have hsa : s ≠ a := fun h => hsA (h ▸ (Finset.mem_filter.mp haT).2)
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hch with h | h
            · exact absurd (h1.symm.trans h).symm hsa
            · rw [← h, h2]
            · rw [← h, h1]
            · exact absurd (h2.symm.trans h).symm hsa
      rw [h1, h2, Finset.card_singleton]
      decide

lemma RbN_own {s : V} (hs : s ∈ S) :
    (net R F d hd).RbN S (own s) = insert (own s) (hrdY S s) := by
  show (if s ∈ S ∧ own s = own s then insert (own s) (hrdY S s) else ∅) = _
  rw [if_pos ⟨hs, rfl⟩]

lemma bN_own {s : V} (hs : s ∈ S) : (net R F d hd).bN S (own s) = 1 / 2 * d s := by
  show (if s ∈ S ∧ own s = own s then 1 / 2 * d s else 1 / 2) = _
  rw [if_pos ⟨hs, rfl⟩]

/-- **Hedge target nonvanishing.** -/
theorem hedge_target_ne (hS : G.IsSingleCComp S) (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y)
    {s₀ : V} (hs₀ : s₀ ∈ S) (hsub : S.subtype (· ∈ X) ⊂ F.verts) (hd0 : ∀ s ∈ S, d s ≠ 0) :
    ∃ o, (net R F d hd).block.Phi S S (Finset.univ \ S) o ≠ 0 := by
  let o : ∀ v, (net R F d hd).NDom v := fun _ _ => false
  refine ⟨o, ?_⟩
  rw [WalshNet.Phi_flat _ (subset_refl S)]
  apply mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun u _ => by positivity))
  have hsplit := fun y => (net R F d hd).prod_split (T := S) (Lt_sub_Pres R F d hd)
    (hinact_Lt R F d hd hSX) y
  simp only [hsplit]
  have htarget := flatL_target (Lt S) (net R F d hd).RaN ((net R F d hd).RbN S)
    ((net R F d hd).aN S) ((net R F d hd).bN S) ((net R F d hd).Msum S (Finset.univ \ S))
    ((net R F d hd).bitO o (fun _ _ => false)) (hodd_target R F d hd hS hSX hpa hs₀ hsub)
  suffices h : (1 / 2 : ℝ) ^ ((net R F d hd).Pres (Finset.univ \ S) \ Lt S).card *
      flatSumL (Lt S) (net R F d hd).RaN ((net R F d hd).RbN S)
        ((net R F d hd).aN S) ((net R F d hd).bN S) ((net R F d hd).Msum S (Finset.univ \ S))
        ((net R F d hd).bitO o (fun _ _ => false)) ≠ 0 by
    convert h using 1
    unfold flatSumL
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [htarget]
  apply mul_ne_zero (by positivity)
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro n hn
    obtain ⟨s, hs, rfl⟩ := (mem_Lt).mp hn
    rw [bN_own R F d hd hs]
    exact mul_ne_zero (by norm_num) (hd0 s hs)
  · apply ne_of_gt
    -- every agreeing configuration has trivial Y-character
    have hone : ∀ y : HSl G X Y → Bool,
        (∀ m ∉ (net R F d hd).Msum S (Finset.univ \ S),
          y m = (net R F d hd).bitO o (fun _ _ => false) m) →
        ∏ n ∈ Lt S, chiSet ((net R F d hd).RbN S n) y = 1 := by
      intro y hy
      unfold Lt
      rw [Finset.prod_image (fun a _ b _ h => own_injective h)]
      have h1 : ∀ s ∈ S, chiSet ((net R F d hd).RbN S (own s)) y =
          ∏ u ∈ latSet G S s, chi (y (rr u)) := by
        intro s hs
        rw [RbN_own R F d hd hs, WalshNet.chiSet_insert]
        · have hown : y (own s) = false := by
            have hm : own s ∉ (net R F d hd).Msum S (Finset.univ \ S) := by
              simp only [WalshNet.Msum, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall]
              exact ⟨s, rfl, by simp [hs]⟩
            rw [hy _ hm]
            exact (net R F d hd).bitO_inl o _ (rfl : (net R F d hd).owner (own s) = Sum.inl s)
          rw [hown]
          unfold chiSet hrdY
          rw [Finset.prod_image (fun a _ b _ h => by simpa [rr] using h)]
          simp [chi, latSet]
        · simp [hrdY, rr, own]
      rw [Finset.prod_congr rfl h1]
      exact prod_latSet_chi (fun u => y (rr u))
    apply Finset.sum_pos'
    · intro y _
      by_cases hy : ∀ m ∉ (net R F d hd).Msum S (Finset.univ \ S),
          y m = (net R F d hd).bitO o (fun _ _ => false) m
      · rw [if_pos hy, hone y hy]; norm_num
      · rw [if_neg hy]; norm_num
    · refine ⟨(net R F d hd).bitO o (fun _ _ => false), Finset.mem_univ _, ?_⟩
      rw [if_pos (fun _ _ => rfl), hone _ (fun _ _ => rfl)]
      norm_num

lemma aN_own {v : V} (hv : v ∈ Bset F) : (net R F d hd).aN S (own v) = 1 / 8 := by
  show (if v ∈ S ∧ own v = own v then 1 / 2 * (1 / 4 : ℝ) else 1 / 2 * hcoef R F (own v)) = _
  by_cases hS' : v ∈ S
  · rw [if_pos ⟨hS', rfl⟩]; norm_num
  · rw [if_neg (fun h => hS' h.1)]
    simp only [hcoef, own]
    rw [if_pos ⟨hv, hS'⟩]; norm_num

lemma aN_rel {ω : WireIdx G X Y} {w : V} (hval : validRel R F ω w) :
    (net R F d hd).aN S (rel ω w) = 1 / 4 := by
  show (if w ∈ S ∧ rel ω w = own w then 1 / 2 * (1 / 4 : ℝ) else
    1 / 2 * hcoef R F (rel ω w)) = _
  rw [if_neg (fun h => by cases h.2)]
  simp only [hcoef, rel]
  rw [if_pos hval]; norm_num

lemma bN_rel (ω : WireIdx G X Y) (w : V) : (net R F d hd).bN S (rel ω w) = 1 / 2 := by
  show (if w ∈ S ∧ rel ω w = own w then 1 / 2 * d w else 1 / 2) = _
  rw [if_neg (fun h => by cases h.2)]

lemma bN_own_notS {v : V} (hv : v ∉ S) : (net R F d hd).bN S (own v) = 1 / 2 := by
  show (if v ∈ S ∧ own v = own v then 1 / 2 * d v else 1 / 2) = _
  rw [if_neg (fun h => hv h.1)]

/-- Node bounds for the reference coefficients `d ≡ ½`. -/
lemma node_bounds (hd' : ∀ s ∈ S, d s = 1 / 2) {n : HSl G X Y} (hn : n ∈ Lset R F) :
    0 < (net R F d hd).aN S n ∧ (net R F d hd).aN S n ≤ (net R F d hd).bN S n ∧
      0 < (net R F d hd).bN S n := by
  rcases (mem_Lset R F).mp hn with ⟨v, hvB, rfl⟩ | hr
  · rw [aN_own R F d hd hvB]
    by_cases hS' : v ∈ S
    · rw [bN_own R F d hd hS', hd' v hS']; norm_num
    · rw [bN_own_notS R F d hd hS']; norm_num
  · rcases slot_cases n with ⟨v, rfl⟩ | ⟨ω, w, rfl⟩ | ⟨p, rfl⟩ | ⟨u, rfl⟩
    · exact absurd hr (by simp [isRelSl, own])
    · rw [aN_rel R F d hd hr, bN_rel]; norm_num
    · exact absurd hr (by simp [isRelSl, rt])
    · exact absurd hr (by simp [isRelSl, rr])

omit d hd in
/-- **Choice of the compensating coefficient** `d_{s₀}`. -/
theorem exists_good_d (hSX : S ⊆ X) {s₀ : V} (hs₀ : s₀ ∈ S) :
    ∃ (d : V → ℝ) (hd : ∀ s ∈ S, |d s| ≤ 3 / 4), (∀ s ∈ S, d s ≠ 0) ∧
      ∏ n ∈ Lset R F, (net R F d hd).aN S n + ∏ n ∈ Lset R F, (net R F d hd).bN S n = 0 := by
  let d₁ : V → ℝ := fun _ => 1 / 2
  have hd₁ : ∀ s ∈ S, |d₁ s| ≤ 3 / 4 := by intro s _; norm_num [d₁]
  have hd₁' : ∀ s ∈ S, d₁ s = 1 / 2 := fun _ _ => rfl
  let Pa := ∏ n ∈ Lset R F, (net R F d₁ hd₁).aN S n
  let Qb := ∏ n ∈ (Lset R F).erase (own s₀), (net R F d₁ hd₁).bN S n
  have hs0L : own s₀ ∈ Lset R F := (own_mem_Lset R F).mpr (S_sub_Bset F hSX hs₀)
  have hQpos : 0 < Qb := Finset.prod_pos (fun n hn =>
    (node_bounds R F d₁ hd₁ hd₁' (Finset.mem_of_mem_erase hn)).2.2)
  have hPpos : 0 < Pa := Finset.prod_pos (fun n hn => (node_bounds R F d₁ hd₁ hd₁' hn).1)
  have hPle : Pa ≤ 1 / 8 * Qb := by
    have h1 : Pa = (net R F d₁ hd₁).aN S (own s₀) *
        ∏ n ∈ (Lset R F).erase (own s₀), (net R F d₁ hd₁).aN S n :=
      (Finset.mul_prod_erase _ _ hs0L).symm
    rw [h1, aN_own R F d₁ hd₁ (S_sub_Bset F hSX hs₀)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.prod_le_prod₀
    · intro n hn; exact (node_bounds R F d₁ hd₁ hd₁' (Finset.mem_of_mem_erase hn)).1.le
    · intro n hn; exact (node_bounds R F d₁ hd₁ hd₁' (Finset.mem_of_mem_erase hn)).2.1
  let t : ℝ := -2 * Pa / Qb
  have ht1 : 0 < 2 * Pa / Qb := by positivity
  have ht2 : 2 * Pa / Qb ≤ 1 / 4 := by
    rw [div_le_iff₀ hQpos]; linarith
  have htabs : |t| ≤ 1 / 4 := by
    have : t = -(2 * Pa / Qb) := by simp only [t]; ring
    rw [this, abs_neg, abs_of_pos ht1]; exact ht2
  have ht0 : t ≠ 0 := by
    have : t = -(2 * Pa / Qb) := by simp only [t]; ring
    rw [this]; exact neg_ne_zero.mpr ht1.ne'
  let d : V → ℝ := Function.update d₁ s₀ t
  have hd : ∀ s ∈ S, |d s| ≤ 3 / 4 := by
    intro s _
    by_cases h : s = s₀
    · subst h; simp only [d, Function.update_self]; linarith
    · simp only [d, Function.update_of_ne h, d₁]; norm_num
  refine ⟨d, hd, ?_, ?_⟩
  · intro s _
    by_cases h : s = s₀
    · subst h; simp only [d, Function.update_self]; exact ht0
    · simp only [d, Function.update_of_ne h, d₁]; norm_num
  · have haeq : ∀ n, (net R F d hd).aN S n = (net R F d₁ hd₁).aN S n := fun n => rfl
    have hbeq : ∀ n ∈ (Lset R F).erase (own s₀),
        (net R F d hd).bN S n = (net R F d₁ hd₁).bN S n := by
      intro n hn
      have hne : n ≠ own s₀ := Finset.ne_of_mem_erase hn
      rcases slot_cases n with ⟨v, rfl⟩ | ⟨ω, w, rfl⟩ | ⟨p, rfl⟩ | ⟨u, rfl⟩
      · by_cases hvS : v ∈ S
        · rw [bN_own R F d hd hvS, bN_own R F d₁ hd₁ hvS]
          have hv0 : v ≠ s₀ := fun h => hne (h ▸ rfl)
          simp only [d, Function.update_of_ne hv0]
        · rw [bN_own_notS R F d hd hvS, bN_own_notS R F d₁ hd₁ hvS]
      · rw [bN_rel, bN_rel]
      · exact absurd (Finset.mem_of_mem_erase hn) (rt_not_mem_Lset R F p)
      · exact absurd (Finset.mem_of_mem_erase hn) (rr_not_mem_Lset R F u)
    rw [Finset.prod_congr rfl (fun n _ => haeq n),
      ← Finset.mul_prod_erase (Lset R F) (fun n => (net R F d hd).bN S n) hs0L,
      Finset.prod_congr rfl hbeq, bN_own R F d hd hs₀]
    simp only [d, Function.update_self]
    show Pa + 1 / 2 * t * Qb = 0
    simp only [t]
    field_simp
    ring

end HedgeNet

/-! ### 6. Hedge blocks (one per class-2 input) -/

section Hedge

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- **Hedge block existence** (§3 of `research/track2_conj64_proof.md`): for a class-2 input
`(X, Y)` there is a signed block whose `T = S` functional vanishes identically under `(X, Y)` and
is nonzero on the target `Q[S]`. -/
theorem exists_hedge_block (hS : G.IsSingleCComp S) {X Y : Finset V} (hDisj : Disjoint X Y)
    (hSX : S ⊆ X) (hpa : paOut G S ⊆ X ∪ Y)
    (hfalse : ID_Single (latProjGraph G X Y) (S.subtype (· ∈ X)) = false) :
    ∃ b : Block G S, (∀ o, b.Phi S X Y o = 0) ∧ (∃ o, b.Phi S S (Finset.univ \ S) o ≠ 0) := by
  obtain ⟨s₀, hs₀⟩ := hS.1
  have hS_lp := isSingleCComp_latProj (Y₁ := Y) hS hSX
  obtain ⟨F, hsub, _⟩ :=
    exists_cforest_of_ID_Single_In_false (Finset.subset_univ _) hS_lp hfalse
  let R := hbRouteData G X Y
  obtain ⟨d, hd, hd0, hab⟩ := HedgeNet.exists_good_d R F hSX hs₀
  exact ⟨(HedgeNet.net R F d hd).block,
    fun o => HedgeNet.hedge_kill R F d hd hDisj hSX hs₀ hab o,
    HedgeNet.hedge_target_ne R F d hd hS hSX hpa hs₀ hsub hd0⟩

end Hedge

/-! ### 7. Conjecture 6.4 -/

section Main

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- The single-input criterion of Conjecture 6.4. -/
def GoodInput (G : SemiMarkovianGraph V U) (S : Finset V) (p : Finset V × Finset V) : Prop :=
  S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2 ∧
    ID_Single (latProjGraph G p.1 p.2) (S.subtype (· ∈ p.1)) = true

/-- **Conjecture 6.4, completeness (`⇒`)**: if `Q[S]` is p-g-identifiable from a family of
disjoint partial-scope inputs on unrestricted finite domains, then some single input satisfies
the latent-projected single-input criterion. -/
theorem PGIdentifiable_multi_complete (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hid : PGIdentifiable G 𝒟 S (Finset.univ \ S)) :
    ∃ p ∈ 𝒟, GoodInput G S p := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨s₀, hs₀⟩ := hS.1
  -- index type: `none` = parity block, `some p` = hedge block of class-2 input `p`
  let C2 : Finset V × Finset V → Prop := fun p =>
    p ∈ 𝒟 ∧ S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2 ∧
      ID_Single (latProjGraph G p.1 p.2) (S.subtype (· ∈ p.1)) = false
  let ι := Option {p : Finset V × Finset V // C2 p}
  let hedge : {p : Finset V × Finset V // C2 p} → Block G S := fun q =>
    (exists_hedge_block hS (hDisj q.1 q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2).choose
  have hedge_spec := fun q : {p : Finset V × Finset V // C2 p} =>
    (exists_hedge_block hS (hDisj q.1 q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2).choose_spec
  let B : ι → Block G S := fun i => match i with
    | none => parityBlock G S
    | some q => hedge q
  refine not_PGIdentifiable_of_blocks (ι := ι) B hs₀ none parity_norm ?_ ?_ ?_ hid
  · -- (K1) every input
    intro p hp T hTY hTS hs0T
    by_cases hTeq : T = S
    · rw [hTeq] at hTY ⊢
      by_cases hcov : S ⊆ p.1 ∧ paOut G S ⊆ p.1 ∪ p.2
      · -- class 2
        have hfalse : ID_Single (latProjGraph G p.1 p.2) (S.subtype (· ∈ p.1)) = false := by
          have := hno p hp
          unfold GoodInput at this
          simpa [hcov.1, hcov.2] using this
        exact ⟨some ⟨p, hp, hcov.1, hcov.2, hfalse⟩, (hedge_spec ⟨p, hp, hcov.1, hcov.2, hfalse⟩).1⟩
      · -- class 1
        refine ⟨none, fun o => ?_⟩
        have hz : ∃ z ∈ S ∪ paOut G S, z ∉ p.1 ∪ p.2 := by
          by_contra hz
          push_neg at hz
          apply hcov
          constructor
          · intro s hs
            have h1 := hz s (Finset.mem_union_left _ hs)
            rcases Finset.mem_union.mp h1 with h | h
            · exact h
            · exact absurd h (Finset.mem_sdiff.mp (hTY hs)).2
          · intro q hq; exact hz q (Finset.mem_union_right _ hq)
        obtain ⟨z, hz1, hz2⟩ := hz
        exact parity_kill_marg hTY hz1 hz2 o
    · exact ⟨none, fun o => parity_kill_proper hS hTS hTY ⟨s₀, hs0T⟩ hTeq o⟩
  · -- (K2) proper target terms
    intro T hTS hs0T hTne
    refine ⟨none, fun o => parity_kill_proper hS hTS ?_ ⟨s₀, hs0T⟩ hTne o⟩
    intro v hv
    simp [hTS hv]
  · -- (N) nonvanishing on the target
    intro i
    match i with
    | none => exact parity_target_ne
    | some q => exact (hedge_spec q).2

/-- Monotonicity of p-g-identifiability in the input family. -/
lemma PGIdentifiable_mono {𝒟 𝒟' : Finset (Finset V × Finset V)} (h : 𝒟 ⊆ 𝒟')
    {X Y : Finset V} (hid : PGIdentifiable G 𝒟 X Y) : PGIdentifiable G 𝒟' X Y :=
  fun D M₁ M₂ h₁ h₂ heq obs => hid D M₁ M₂ h₁ h₂ (fun p hp => heq p (h hp)) obs

/-- **Conjecture 6.4 (Multi-Input Single C-Component Completeness in Case 4)**. -/
theorem PGIdentifiable_multi_iff (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G 𝒟 S (Finset.univ \ S) ↔ ∃ p ∈ 𝒟, GoodInput G S p := by
  constructor
  · exact PGIdentifiable_multi_complete hS hDisj
  · rintro ⟨p, hp, hSX, hpa, hid⟩
    have h1 := LatProj_ID_Single_sound hS (hDisj p hp) hSX hpa hid
    exact PGIdentifiable_mono (Finset.singleton_subset_iff.mpr (by simpa using hp)) h1

end Main

end MultiInputSingleCComp
end Causality
