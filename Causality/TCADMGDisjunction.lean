import Causality.TCSigmaTwoImpossible
import Causality.MultiInputSingleCComp

/-!
# Exact ADMG `σ_c = 1` Single-Input Disjunction (Semantic & Syntactic)

Let `G` be **any** semi-Markovian ADMG on `(V, U)`, `S` a **full c-component** of `G`
(`G.IsSingleCComp S` and `NoCrossLatent G S (Finset.univ \ S)`), and
`outsideCfactors S := {(A, V \ A) : ∅ ≠ A ⊆ V \ S}` (all outside c-factors).

For **any** target `(X_T, P_T)` with `X_T ⊆ P_T` and **`S ⊆ G.ancIn P_T X_T`**
(so `S` lies inside the target's canonical scope `D_T := G.ancIn P_T X_T`), and **any** finite
input family `𝒟` deriving every outside c-factor `Q[A]` (`A ⊆ V \ S`), BOTH semantic
identifiability and syntactic TC-derivability satisfy exact **single-input disjunction**:

1. **`admg_sigma_one_disjunction_semantic`**:
   `PGIdentifiable G 𝒟 X_T (V \ P_T) ↔ ∃ p ∈ 𝒟, S ⊆ V \ p.2 ∧ PGIdentifiable G (insert p (outsideCfactors S)) X_T (V \ P_T)`.
2. **`admg_sigma_one_disjunction_TC`**:
   `TCDerivable G 𝒟 X_T P_T ↔ ∃ p ∈ 𝒟, TCDerivable G (insert p (outsideCfactors S)) X_T P_T`.
-/

open scoped BigOperators

namespace Causality
namespace TCADMGDisjunction

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport MultiInputSingleCComp TCSigmaOneDisjunction TCSigmaTwoImpossible

private lemma real_prod_le_prod {α : Type*} [DecidableEq α] {s : Finset α} {f g : α → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha1 hs1 hs0 (ha0.trans ha1)

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- All non-empty c-factors outside `S`: `{(A, V \ A) : ∅ ≠ A ⊆ V \ S}`. -/
def outsideCfactors (S : Finset V) : Finset (Finset V × Finset V) :=
  ((Finset.univ \ S).powerset.filter (fun A => A.Nonempty)).image (fun A => (A, Finset.univ \ A))

lemma mem_outsideCfactors {S A : Finset V} (hA : A ⊆ Finset.univ \ S) (hne : A.Nonempty) :
    (A, Finset.univ \ A) ∈ outsideCfactors S :=
  Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hne⟩, rfl⟩

/-! ### Part 1: WeakBlock (general-target ADMG product-block glue without pointwise `pV > 0`) -/

section WeakGlue

/-- A block for `combModel` whose base model is positive on observed assignments (`base_Pobs_pos`),
without requiring pointwise `base v o l > 0` or `pU u x > 0`. -/
structure WeakBlock (G : SemiMarkovianGraph V U) (S : Finset V) where
  Dom : V → Type
  [fin : ∀ v, Fintype (Dom v)]
  [dec : ∀ v, DecidableEq (Dom v)]
  [ne : ∀ v, Nonempty (Dom v)]
  DomU : U → Type
  [finU : ∀ u, Fintype (DomU u)]
  [decU : ∀ u, DecidableEq (DomU u)]
  [neU : ∀ u, Nonempty (DomU u)]
  pU : ∀ u, DomU u → ℝ
  pU_nonneg : ∀ u x, 0 ≤ pU u x
  pU_sum : ∀ u, ∑ x : DomU u, pU u x = 1
  base : ∀ v, (∀ w, Dom w) → (∀ u, DomU u) → ℝ
  base_nonneg : ∀ v o l, 0 ≤ base v o l
  base_local : ∀ v o₁ o₂ l₁ l₂, o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) →
    (∀ u, G.uHasChild u v → l₁ u = l₂ u) → base v o₁ l₁ = base v o₂ l₂
  base_sum : ∀ v o l, ∑ x : Dom v, base v (Function.update o v x) l = 1
  base_Pobs_pos : ∀ o : ∀ w, Dom w,
    0 < ∑ l : ∀ u, DomU u, (∏ v : V, base v o l) * ∏ u : U, pU u (l u)
  delta : ∀ v, (∀ w, Dom w) → (∀ u, DomU u) → ℝ
  delta_local : ∀ v o₁ o₂ l₁ l₂, o₁ v = o₂ v → (∀ w, G.dir w v → o₁ w = o₂ w) →
    (∀ u, G.uHasChild u v → l₁ u = l₂ u) → delta v o₁ l₁ = delta v o₂ l₂
  delta_le : ∀ v ∈ S, ∀ o l, |delta v o l| ≤ base v o l

attribute [instance] WeakBlock.fin WeakBlock.dec WeakBlock.ne
  WeakBlock.finU WeakBlock.decU WeakBlock.neU

namespace WeakBlock

variable {G : SemiMarkovianGraph V U} {S : Finset V}

def kern (B : WeakBlock G S) (T : Finset V) (v : V) (o : ∀ w, B.Dom w) (l : ∀ u, B.DomU u) : ℝ :=
  if v ∈ T then B.delta v o l else B.base v o l

noncomputable def Phi (B : WeakBlock G S) (T X Y : Finset V) (o : ∀ w, B.Dom w) : ℝ :=
  ∑ o' : ∀ w, B.Dom w, (if ∀ v ∈ X ∪ Y, o' v = o v then (1 : ℝ) else 0) *
    ∑ l : ∀ u, B.DomU u, (∏ v ∈ Finset.univ \ Y, B.kern T v o' l) * ∏ u, B.pU u (l u)

end WeakBlock

variable {G : SemiMarkovianGraph V U} {S : Finset V}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → WeakBlock G S)

def wCombDom : ObsDomain V where
  Dom v := ∀ i, (B i).Dom v
  fin v := inferInstance
  dec v := inferInstance
  nonempty v := ⟨fun i => Classical.arbitrary _⟩

def wProjO (i : ι) (o : ObsAssign (wCombDom B)) : ∀ v, (B i).Dom v := fun v => o v i
def wProjL (i : ι) (l : ∀ u, ∀ j, (B j).DomU u) : ∀ u, (B i).DomU u := fun u => l u i

lemma wProjO_update (i : ι) (o : ObsAssign (wCombDom B)) (v : V) (x : (wCombDom B).Dom v) :
    wProjO B i (Function.update o v x) = Function.update (wProjO B i o) v (x i) := by
  funext w; by_cases h : w = v
  · subst h; simp [wProjO]
  · simp [wProjO, Function.update_of_ne h]

noncomputable def wBaseProd (v : V) (o : ObsAssign (wCombDom B))
    (l : ∀ u, ∀ i, (B i).DomU u) : ℝ :=
  ∏ i, (B i).base v (wProjO B i o) (wProjL B i l)

noncomputable def wDeltaProd (v : V) (o : ObsAssign (wCombDom B))
    (l : ∀ u, ∀ i, (B i).DomU u) : ℝ :=
  ∏ i, (B i).delta v (wProjO B i o) (wProjL B i l)

noncomputable def wCombPV (γ : V → ℝ) (ε : ℝ) (v : V) (o : ObsAssign (wCombDom B))
    (l : ∀ u, ∀ i, (B i).DomU u) : ℝ :=
  wBaseProd B v o l + if v ∈ S then ε * γ v * wDeltaProd B v o l else 0

lemma wCombPV_ge_half_base (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2)
    (v : V) (o : ObsAssign (wCombDom B)) (l : ∀ u, ∀ i, (B i).DomU u) :
    (1 / 2 : ℝ) * wBaseProd B v o l ≤ wCombPV B γ ε v o l := by
  unfold wCombPV
  have hb : 0 ≤ wBaseProd B v o l := Finset.prod_nonneg (fun i _ => (B i).base_nonneg v _ _)
  split_ifs with hv
  · have hle : |wDeltaProd B v o l| ≤ wBaseProd B v o l := by
      unfold wDeltaProd wBaseProd
      rw [Finset.abs_prod]
      exact real_prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (B i).delta_le v hv _ _)
    have hmul : |ε * γ v * wDeltaProd B v o l| ≤ (1 / 2 : ℝ) * wBaseProd B v o l := by
      rw [abs_mul]
      exact mul_le_mul (hγ v) hle (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp hmul).1]
  · linarith

lemma wCombPV_nonneg (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2)
    (v : V) (o : ObsAssign (wCombDom B)) (l : ∀ u, ∀ i, (B i).DomU u) :
    0 ≤ wCombPV B γ ε v o l := by
  have hb : 0 ≤ wBaseProd B v o l := Finset.prod_nonneg (fun i _ => (B i).base_nonneg v _ _)
  linarith [wCombPV_ge_half_base B γ ε hγ v o l]

noncomputable def wCombModel (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2)
    (hnorm : ∃ i₀, ∀ s ∈ S, ∀ (o : ∀ v, (B i₀).Dom v) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0) :
    CausalModel G (wCombDom B) where
  DomU u := ∀ i, (B i).DomU u
  finU u := inferInstance
  decU u := inferInstance
  nonemptyU u := ⟨fun i => Classical.arbitrary _⟩
  pU u l := ∏ i, (B i).pU u (l i)
  pU_nonneg u l := Finset.prod_nonneg (fun i _ => (B i).pU_nonneg u (l i))
  pU_sum_one u :=
    (Fintype.prod_sum (fun i (x : (B i).DomU u) => (B i).pU u x)).symm.trans
      (Finset.prod_eq_one (fun i _ => (B i).pU_sum u))
  pV := wCombPV B γ ε
  pV_nonneg := wCombPV_nonneg B γ ε hγ
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    have hbp : wBaseProd B v o₁ l₁ = wBaseProd B v o₂ l₂ := by
      apply Finset.prod_congr rfl; intro i _
      exact (B i).base_local v _ _ _ _ (congrFun hv i)
        (fun w hw => congrFun (hdir w hw) i) (fun u hu => congrFun (hlat u hu) i)
    have hdp : wDeltaProd B v o₁ l₁ = wDeltaProd B v o₂ l₂ := by
      apply Finset.prod_congr rfl; intro i _
      exact (B i).delta_local v _ _ _ _ (congrFun hv i)
        (fun w hw => congrFun (hdir w hw) i) (fun u hu => congrFun (hlat u hu) i)
    unfold wCombPV; rw [hbp, hdp]
  pV_sum_one v o l := by
    obtain ⟨i₀, hi₀⟩ := hnorm
    unfold wCombPV wBaseProd wDeltaProd
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x : (wCombDom B).Dom v,
        ∏ i, (B i).base v (wProjO B i (Function.update o v x)) (wProjL B i l) = 1 := by
      simp only [wProjO_update]
      exact (Fintype.prod_sum (fun i (y : (B i).Dom v) =>
        (B i).base v (Function.update (wProjO B i o) v y) (wProjL B i l))).symm.trans
        (Finset.prod_eq_one (fun i _ => (B i).base_sum v _ _))
    have h2 : ∑ x : (wCombDom B).Dom v,
        (if v ∈ S then ε * γ v *
          ∏ i, (B i).delta v (wProjO B i (Function.update o v x)) (wProjL B i l) else 0) = 0 := by
      split_ifs with hv
      · rw [← Finset.mul_sum]
        simp only [wProjO_update]
        rw [show (∑ x : (wCombDom B).Dom v, ∏ i,
            (B i).delta v (Function.update (wProjO B i o) v (x i)) (wProjL B i l)) =
            ∏ i, ∑ y : (B i).Dom v, (B i).delta v (Function.update (wProjO B i o) v y) (wProjL B i l)
          from (Fintype.prod_sum (fun i (y : (B i).Dom v) =>
            (B i).delta v (Function.update (wProjO B i o) v y) (wProjL B i l))).symm]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (hi₀ v hv _ _), mul_zero]
      · simp
    rw [h1, h2, add_zero]

lemma wCombModel_pos (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2) (hnorm) :
    (wCombModel B γ ε hγ hnorm).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  show 0 < ∑ lat : (∀ u, ∀ i, (B i).DomU u),
      (∏ v : V, wCombPV B γ ε v obs lat) * ∏ u : U, ∏ i : ι, (B i).pU u (lat u i)
  have hge : ((1 / 2 : ℝ) ^ Fintype.card V) *
      ∏ i : ι, (∑ l : ∀ u, (B i).DomU u, (∏ v : V, (B i).base v (wProjO B i obs) l) *
        ∏ u : U, (B i).pU u (l u)) ≤
      ∑ lat : (∀ u, ∀ i, (B i).DomU u),
        (∏ v : V, wCombPV B γ ε v obs lat) * ∏ u : U, ∏ i : ι, (B i).pU u (lat u i) := by
    have hprod_eq : ∏ i : ι, (∑ l : ∀ u, (B i).DomU u, (∏ v : V, (B i).base v (wProjO B i obs) l) *
        ∏ u : U, (B i).pU u (l u)) =
        ∑ lat : (∀ u, ∀ i, (B i).DomU u),
          (∏ v : V, wBaseProd B v obs lat) * ∏ u : U, ∏ i : ι, (B i).pU u (lat u i) := by
      rw [← sum_prod_pi (α := fun i u => (B i).DomU u)
        (fun i l => (∏ v : V, (B i).base v (wProjO B i obs) l) * ∏ u : U, (B i).pU u (l u))]
      apply Finset.sum_congr rfl; intro lat _
      rw [Finset.prod_mul_distrib]
      congr 1
      · exact Finset.prod_comm
      · exact Finset.prod_comm
    rw [hprod_eq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro lat _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun u _ =>
      Finset.prod_nonneg (fun i _ => (B i).pU_nonneg u _)))
    have hhalf : (1 / 2 : ℝ) ^ Fintype.card V * ∏ v : V, wBaseProd B v obs lat =
        ∏ v : V, ((1 / 2 : ℝ) * wBaseProd B v obs lat) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [hhalf]
    exact real_prod_le_prod (fun v _ => mul_nonneg (by norm_num)
        (Finset.prod_nonneg (fun i _ => (B i).base_nonneg v _ _)))
      (fun v _ => wCombPV_ge_half_base B γ ε hγ v obs lat)
  have hpos : 0 < ((1 / 2 : ℝ) ^ Fintype.card V) *
      ∏ i : ι, (∑ l : ∀ u, (B i).DomU u, (∏ v : V, (B i).base v (wProjO B i obs) l) *
        ∏ u : U, (B i).pU u (l u)) :=
    mul_pos (by positivity) (Finset.prod_pos (fun i _ => (B i).base_Pobs_pos (wProjO B i obs)))
  linarith

lemma prod_wCombPV_expand (γ : V → ℝ) (ε : ℝ) (Y : Finset V) (o : ObsAssign (wCombDom B))
    (l : ∀ u, ∀ i, (B i).DomU u) :
    ∏ v ∈ Finset.univ \ Y, wCombPV B γ ε v o l =
    ∑ T ∈ (Finset.univ \ Y).powerset, (∏ v ∈ T, if v ∈ S then ε * γ v else 0) *
      ∏ i, ∏ v ∈ Finset.univ \ Y, (B i).kern T v (wProjO B i o) (wProjL B i l) := by
  have hsplit : ∀ v, wCombPV B γ ε v o l =
      (if v ∈ S then ε * γ v else 0) * wDeltaProd B v o l + wBaseProd B v o l := by
    intro v; unfold wCombPV; split_ifs <;> ring
  simp only [hsplit]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl; intro T hT
  rw [Finset.mem_powerset] at hT
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 1
  rw [Finset.prod_comm]
  have hk : ∀ v, ∏ i, (B i).kern T v (wProjO B i o) (wProjL B i l) =
      if v ∈ T then wDeltaProd B v o l else wBaseProd B v o l := by
    intro v; unfold WeakBlock.kern wDeltaProd wBaseProd; split_ifs <;> rfl
  simp only [hk]
  rw [Finset.prod_ite]
  have hf1 : (Finset.univ \ Y).filter (fun v => v ∈ T) = T := by
    rw [Finset.filter_mem_eq_inter]; exact Finset.inter_eq_right.mpr hT
  have hf2 : (Finset.univ \ Y).filter (fun v => v ∉ T) = (Finset.univ \ Y) \ T :=
    (Finset.sdiff_eq_filter _ _).symm
  rw [hf1, hf2]

theorem QXY_wComb_expand (γ : V → ℝ) (ε : ℝ) (hγ : ∀ v, |ε * γ v| ≤ 1 / 2) (hnorm)
    (X Y : Finset V) (obs : ObsAssign (wCombDom B)) :
    (wCombModel B γ ε hγ hnorm).QXY X Y obs =
    ∑ T ∈ (Finset.univ \ Y).powerset, (∏ v ∈ T, if v ∈ S then ε * γ v else 0) *
      ∏ i, (B i).Phi T X Y (wProjO B i obs) := by
  unfold CausalModel.QXY CausalModel.Q
  show ∑ obs' ∈ Finset.univ.filter (fun obs' => AgreeOn (X ∪ Y) obs' obs),
      ∑ lat : (∀ u, ∀ i, (B i).DomU u),
        (∏ v ∈ Finset.univ \ Y, wCombPV B γ ε v obs' lat) * ∏ u, ∏ i, (B i).pU u (lat u i) = _
  rw [Finset.sum_filter]
  have hstep : ∀ obs' : ObsAssign (wCombDom B),
      (if AgreeOn (X ∪ Y) obs' obs then
        ∑ lat : (∀ u, ∀ i, (B i).DomU u),
          (∏ v ∈ Finset.univ \ Y, wCombPV B γ ε v obs' lat) * ∏ u, ∏ i, (B i).pU u (lat u i)
       else 0) =
      ∑ T ∈ (Finset.univ \ Y).powerset, (∏ v ∈ T, if v ∈ S then ε * γ v else 0) *
        ((∏ i, (if ∀ v ∈ X ∪ Y, wProjO B i obs' v = wProjO B i obs v then (1 : ℝ) else 0)) *
          ∑ lat : (∀ u, ∀ i, (B i).DomU u), ∏ i,
            ((∏ v ∈ Finset.univ \ Y, (B i).kern T v (wProjO B i obs') (wProjL B i lat)) *
              ∏ u, (B i).pU u (wProjL B i lat u))) := by
    intro obs'
    have hind : (∏ i, (if ∀ v ∈ X ∪ Y, wProjO B i obs' v = wProjO B i obs v then (1 : ℝ) else 0)) =
        if AgreeOn (X ∪ Y) obs' obs then 1 else 0 := by
      rw [Finset.prod_boole]; congr 1; apply propext; constructor
      · intro h v hv; funext i; exact h i (Finset.mem_univ _) v hv
      · intro h i _ v hv; simp only [wProjO]; rw [h v hv]
    rw [hind]
    split_ifs with hag
    · simp only [one_mul, prod_wCombPV_expand, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro T _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lat _
      rw [Finset.prod_mul_distrib, mul_assoc]
      congr 2; exact Finset.prod_comm
    · simp
  simp only [hstep]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro T _
  rw [← Finset.mul_sum]; congr 1
  have hlat : ∀ obs' : ObsAssign (wCombDom B),
      ∑ lat : (∀ u, ∀ i, (B i).DomU u), ∏ i,
        ((∏ v ∈ Finset.univ \ Y, (B i).kern T v (wProjO B i obs') (wProjL B i lat)) *
          ∏ u, (B i).pU u (wProjL B i lat u)) =
      ∏ i, ∑ l : (∀ u, (B i).DomU u),
        (∏ v ∈ Finset.univ \ Y, (B i).kern T v (wProjO B i obs') l) * ∏ u, (B i).pU u (l u) := by
    intro obs'
    exact sum_prod_pi (α := fun i u => (B i).DomU u)
      (fun i l => (∏ v ∈ Finset.univ \ Y, (B i).kern T v (wProjO B i obs') l) *
        ∏ u, (B i).pU u (l u))
  simp only [hlat, ← Finset.prod_mul_distrib]
  exact sum_prod_pi (α := fun i v => (B i).Dom v)
    (fun i o' => (if ∀ v ∈ X ∪ Y, o' v = wProjO B i obs v then (1 : ℝ) else 0) *
      ∑ l : (∀ u, (B i).DomU u),
        (∏ v ∈ Finset.univ \ Y, (B i).kern T v o' l) * ∏ u, (B i).pU u (l u))

/-- **General-target ADMG product-block glue.** -/
theorem not_PGIdentifiable_of_weakBlocks {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    {s₀ : V} (hs₀ : s₀ ∈ S) (hSY : S ⊆ Finset.univ \ Y) (i₀ : ι)
    (hnorm : ∀ s ∈ S, ∀ (o : ∀ v, (B i₀).Dom v) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0)
    (hK1 : ∀ p ∈ 𝒟, ∀ T ⊆ Finset.univ \ p.2, T ⊆ S → s₀ ∈ T →
      ∃ i, ∀ o, (B i).Phi T p.1 p.2 o = 0)
    (hK2 : ∀ T ⊆ S, s₀ ∈ T → T ≠ S → ∃ i, ∀ o, (B i).Phi T X Y o = 0)
    (hN : ∀ i, ∃ o, (B i).Phi S X Y o ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X Y := by
  intro hid
  let γp : V → ℝ := fun _ => 1
  let γm : V → ℝ := fun v => if v = s₀ then -1 else 1
  have hγp : ∀ v, |(1 / 2 : ℝ) * γp v| ≤ 1 / 2 := fun _ => by norm_num [γp]
  have hγm : ∀ v, |(1 / 2 : ℝ) * γm v| ≤ 1 / 2 := fun v => by simp only [γm]; split_ifs <;> norm_num
  have hn : ∃ i₀, ∀ s ∈ S, ∀ (o : ∀ v, (B i₀).Dom v) l,
      ∑ x : (B i₀).Dom s, (B i₀).delta s (Function.update o s x) l = 0 := ⟨i₀, hnorm⟩
  let Mp := wCombModel B γp (1 / 2) hγp hn
  let Mm := wCombModel B γm (1 / 2) hγm hn
  have hcoef : ∀ T : Finset V, s₀ ∉ T →
      (∏ v ∈ T, if v ∈ S then (1 / 2 : ℝ) * γp v else 0) =
      ∏ v ∈ T, if v ∈ S then (1 / 2 : ℝ) * γm v else 0 := by
    intro T hT; apply Finset.prod_congr rfl; intro v hv
    have : v ≠ s₀ := fun h => hT (h ▸ hv)
    simp [γp, γm, this]
  have hagree : ∀ p ∈ 𝒟, ∀ obs, Mp.QXY p.1 p.2 obs = Mm.QXY p.1 p.2 obs := by
    intro p hp obs
    simp only [Mp, Mm, QXY_wComb_expand]
    apply Finset.sum_congr rfl; intro T hT
    rw [Finset.mem_powerset] at hT
    by_cases hTS : T ⊆ S
    · by_cases hs0 : s₀ ∈ T
      · obtain ⟨i, hi⟩ := hK1 p hp T hT hTS hs0
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi _)]; simp
      · rw [hcoef T hs0]
    · obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.mp hTS
      rw [Finset.prod_eq_zero hvT (by simp [hvS]), Finset.prod_eq_zero hvT (by simp [hvS])]
  let obs : ObsAssign (wCombDom B) := fun v i => (hN i).choose v
  have hdiff := hid (wCombDom B) Mp Mm (wCombModel_pos B _ _ hγp hn) (wCombModel_pos B _ _ hγm hn)
    hagree obs
  simp only [Mp, Mm, QXY_wComb_expand] at hdiff
  have hPhi : ∏ i, (B i).Phi S X Y (wProjO B i obs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => (hN i).choose_spec)
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hdiff
  rw [Finset.sum_eq_single S] at hdiff
  · rw [← sub_mul] at hdiff
    rcases mul_eq_zero.mp hdiff with h | h
    · rw [← Finset.mul_prod_erase S _ hs₀, ← Finset.mul_prod_erase S _ hs₀] at h
      rw [hcoef (S.erase s₀) (Finset.notMem_erase s₀ S)] at h
      have hpos : 0 < ∏ v ∈ S.erase s₀, (if v ∈ S then (1 / 2 : ℝ) * γm v else 0) := by
        apply Finset.prod_pos; intro v hv
        simp [γm, Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv]
      simp only [γp, γm, hs₀, if_true] at h
      nlinarith
    · exact hPhi h
  · intro T hT hTne
    rw [Finset.mem_powerset] at hT
    by_cases hTS : T ⊆ S
    · by_cases hs0 : s₀ ∈ T
      · obtain ⟨i, hi⟩ := hK2 T hTS hs0 hTne
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi _)]; simp
      · rw [hcoef T hs0]; simp
    · obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.mp hTS
      rw [Finset.prod_eq_zero hvT (by simp [hvS]), Finset.prod_eq_zero hvT (by simp [hvS]), sub_self]
  · intro h; exact absurd (Finset.mem_powerset.mpr hSY) h

end WeakGlue

/-! ### Part 2: Difference Block `diffBlock` from a Separating Pair `(M₁, M₂)` -/

section DiffBlock

variable {G : SemiMarkovianGraph V U} {S : Finset V}

lemma mem_uIn_of_uHasChild (hfull : NoCrossLatent G S (Finset.univ \ S)) {u : U} {s : V}
    (hs : s ∈ S) (hu : G.uHasChild u s) : u ∈ G.uIn S := by
  simp only [SemiMarkovianGraph.uIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · by_contra h1
    exact hfull u ⟨⟨s, hs, hu⟩, ⟨G.uChild₁ u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, Or.inl rfl⟩⟩
  · by_contra h2
    exact hfull u ⟨⟨s, hs, hu⟩, ⟨G.uChild₂ u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, Or.inr rfl⟩⟩

lemma not_uHasChild_of_mem_uIn {u : U} (hu : u ∈ G.uIn S) {w : V} (hw : w ∉ S) :
    ¬ G.uHasChild u w := by
  have h' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := by simpa [SemiMarkovianGraph.uIn] using hu
  rintro (rfl | rfl)
  · exact hw h'.1
  · exact hw h'.2

/-- Combined latent type for `diffBlock`: `(l₁, l₂, b)` on `u ∈ uIn S`, just `l₁` outside `uIn S`. -/
def diffDomU {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V) (u : U) : Type :=
  if u ∈ G.uIn S then M₁.DomU u × M₂.DomU u × Bool else M₁.DomU u

instance {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V) (u : U) :
    Fintype (diffDomU M₁ M₂ S u) := by unfold diffDomU; split_ifs <;> infer_instance

instance {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V) (u : U) :
    DecidableEq (diffDomU M₁ M₂ S u) := by unfold diffDomU; split_ifs <;> infer_instance

instance {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V) (u : U) :
    Nonempty (diffDomU M₁ M₂ S u) := by unfold diffDomU; split_ifs <;> infer_instance

def diffL1 {D : ObsDomain V} {M₁ M₂ : CausalModel G D} (l : ∀ u, diffDomU M₁ M₂ S u) (u : U) :
    M₁.DomU u :=
  if hu : u ∈ G.uIn S then
    (cast (by simp [diffDomU, hu]) (l u) : M₁.DomU u × M₂.DomU u × Bool).1
  else (cast (by simp [diffDomU, hu]) (l u) : M₁.DomU u)

noncomputable def diffL2 {D : ObsDomain V} {M₁ M₂ : CausalModel G D}
    (l : ∀ u, diffDomU M₁ M₂ S u) (u : U) : M₂.DomU u :=
  if hu : u ∈ G.uIn S then
    (cast (by simp [diffDomU, hu]) (l u) : M₁.DomU u × M₂.DomU u × Bool).2.1
  else Classical.arbitrary _

def diffBit {D : ObsDomain V} {M₁ M₂ : CausalModel G D} (l : ∀ u, diffDomU M₁ M₂ S u) (u : U) :
    Bool :=
  if hu : u ∈ G.uIn S then
    (cast (by simp [diffDomU, hu]) (l u) : M₁.DomU u × M₂.DomU u × Bool).2.2
  else false

noncomputable def diffPU {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V) (u : U)
    (x : diffDomU M₁ M₂ S u) : ℝ :=
  if hu : u ∈ G.uIn S then
    let t : M₁.DomU u × M₂.DomU u × Bool := cast (by simp [diffDomU, hu]) x
    M₁.pU u t.1 * M₂.pU u t.2.1 * (1 / 2)
  else
    M₁.pU u (cast (by simp [diffDomU, hu]) x)

/-- Equivalence splitting `∀ u, diffDomU M₁ M₂ S u` into
`(l₁ : ∀ u, M₁.DomU u) × (l₂_in : ∀ u : uIn S, M₂.DomU u) × (b_in : ∀ u : uIn S, Bool)`. -/
def diffEquiv {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V) :
    (∀ u, diffDomU M₁ M₂ S u) ≃
      ((∀ u : U, M₁.DomU u) × (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val) ×
        (∀ _u : {u // u ∈ G.uIn S}, Bool)) where
  toFun l := (diffL1 l,
    fun u => (cast (by simp [diffDomU, u.2]) (l u.val) : M₁.DomU u.val × M₂.DomU u.val × Bool).2.1,
    fun u => (cast (by simp [diffDomU, u.2]) (l u.val) : M₁.DomU u.val × M₂.DomU u.val × Bool).2.2)
  invFun p u :=
    if hu : u ∈ G.uIn S then cast (by simp [diffDomU, hu]) (p.1 u, p.2.1 ⟨u, hu⟩, p.2.2 ⟨u, hu⟩)
    else cast (by simp [diffDomU, hu]) (p.1 u)
  left_inv l := by
    have hcast : ∀ {α β : Type} (h : α = β) (x : α), cast h.symm (cast h x) = x := by
      rintro α _ rfl x; rfl
    funext u; by_cases hu : u ∈ G.uIn S
    · simp only [hu, ↓reduceDIte, diffL1]
      exact hcast (by simp [diffDomU, hu]) (l u)
    · simp only [hu, ↓reduceDIte, diffL1]
      exact hcast (by simp [diffDomU, hu]) (l u)
  right_inv p := by
    rcases p with ⟨l1, l2, b⟩
    ext u
    · by_cases hu : u ∈ G.uIn S <;> simp [diffL1, hu]
    · simp [u.2]
    · simp [u.2]

lemma prod_diffPU_eq {D : ObsDomain V} (M₁ M₂ : CausalModel G D) (S : Finset V)
    (l1 : ∀ u, M₁.DomU u) (l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val)
    (b : ∀ _u : {u // u ∈ G.uIn S}, Bool) :
    (∏ u : U, diffPU M₁ M₂ S u ((diffEquiv M₁ M₂ S).symm (l1, l2, b) u)) =
      (∏ u : U, M₁.pU u (l1 u)) *
      (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U => u ∈ G.uIn S)]
  have h1 : (∏ u ∈ Finset.univ.filter (fun u : U => u ∈ G.uIn S),
      diffPU M₁ M₂ S u ((diffEquiv M₁ M₂ S).symm (l1, l2, b) u)) =
      (∏ u ∈ Finset.univ.filter (fun u : U => u ∈ G.uIn S), M₁.pU u (l1 u)) *
      (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2)) := by
    let g2 : U → ℝ := fun u => if hu : u ∈ G.uIn S then M₂.pU u (l2 ⟨u, hu⟩) * (1 / 2) else 1
    have hcongr : ∏ u ∈ Finset.univ.filter (fun u : U => u ∈ G.uIn S),
        diffPU M₁ M₂ S u ((diffEquiv M₁ M₂ S).symm (l1, l2, b) u) =
        ∏ u ∈ Finset.univ.filter (fun u : U => u ∈ G.uIn S), M₁.pU u (l1 u) * g2 u := by
      apply Finset.prod_congr rfl; intro u hu
      have huS := (Finset.mem_filter.mp hu).2
      simp only [diffPU, diffEquiv, Equiv.coe_fn_symm_mk, huS, ↓reduceDIte, cast_cast, cast_eq, g2]
      rw [mul_assoc]
    rw [hcongr, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
      (fun u hu => by simp [g2, (Finset.mem_filter.mp hu).2])
  have h2 : (∏ u ∈ Finset.univ.filter (fun u : U => ¬ u ∈ G.uIn S),
      diffPU M₁ M₂ S u ((diffEquiv M₁ M₂ S).symm (l1, l2, b) u)) =
      ∏ u ∈ Finset.univ.filter (fun u : U => ¬ u ∈ G.uIn S), M₁.pU u (l1 u) := by
    apply Finset.prod_congr rfl; intro u hu
    have huS := (Finset.mem_filter.mp hu).2
    simp only [diffPU, diffEquiv, Equiv.coe_fn_symm_mk, huS, ↓reduceDIte, cast_cast, cast_eq]
  rw [h1, h2]
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U => u ∈ G.uIn S)
    (fun u => M₁.pU u (l1 u))
  rw [← hsplit]; ring

/-- **Difference block `diffBlock`** built directly from two positive models `M₁, M₂` on `D`
(no outside hybridization needed!). -/
noncomputable def diffBlock {D : ObsDomain V} (hfull : NoCrossLatent G S (Finset.univ \ S))
    (s₀ : V) (M₁ M₂ : CausalModel G D) (hpos₁ : M₁.IsPositive) :
    WeakBlock G S where
  Dom := D.Dom
  fin := D.fin
  dec := D.dec
  ne := D.nonempty
  DomU := diffDomU M₁ M₂ S
  finU _ := inferInstance
  decU _ := inferInstance
  neU _ := inferInstance
  pU := diffPU M₁ M₂ S
  pU_nonneg u x := by
    unfold diffPU; split_ifs
    · exact mul_nonneg (mul_nonneg (M₁.pU_nonneg u _) (M₂.pU_nonneg u _)) (by norm_num)
    · exact M₁.pU_nonneg u _
  pU_sum u := by
    unfold diffPU; split_ifs with hu
    · let e : diffDomU M₁ M₂ S u ≃ M₁.DomU u × M₂.DomU u × Bool :=
        { toFun := fun x => cast (by simp [diffDomU, hu]) x
          invFun := fun x => cast (by simp [diffDomU, hu]) x
          left_inv := fun _ => by simp
          right_inv := fun _ => by simp }
      refine (Fintype.sum_equiv e _ (fun t => M₁.pU u t.1 * M₂.pU u t.2.1 * (1 / 2))
        (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have : ∀ (a : M₁.DomU u) (b : M₂.DomU u),
          M₁.pU u a * M₂.pU u b * (1 / 2) + M₁.pU u a * M₂.pU u b * (1 / 2) =
          M₁.pU u a * M₂.pU u b := fun a b => by ring
      simp_rw [this, ← Finset.mul_sum, M₂.pU_sum_one u, mul_one, M₁.pU_sum_one u]
    · let e : diffDomU M₁ M₂ S u ≃ M₁.DomU u :=
        { toFun := fun x => cast (by simp [diffDomU, hu]) x
          invFun := fun x => cast (by simp [diffDomU, hu]) x
          left_inv := fun _ => by simp
          right_inv := fun _ => by simp }
      refine (Fintype.sum_equiv e _ (fun x => M₁.pU u x) (fun _ => rfl)).trans (M₁.pU_sum_one u)
  base w o l :=
    if w ∈ S then (M₁.pV w o (diffL1 l) + M₂.pV w o (diffL2 l)) / 2
    else M₁.pV w o (diffL1 l)
  base_nonneg w o l := by
    split_ifs
    · linarith [M₁.pV_nonneg w o (diffL1 l), M₂.pV_nonneg w o (diffL2 l)]
    · exact M₁.pV_nonneg w o (diffL1 l)
  base_local w o₁ o₂ l₁ l₂ hw hdir hlat := by
    have hl1 : ∀ u, G.uHasChild u w → diffL1 l₁ u = diffL1 l₂ u := by
      intro u hu; unfold diffL1; simp only [hlat u hu]
    split_ifs with hwS
    · have hl2 : ∀ u, G.uHasChild u w → diffL2 l₁ u = diffL2 l₂ u := by
        intro u hu; unfold diffL2; simp only [hlat u hu]
      rw [M₁.pV_local w o₁ o₂ _ _ hw hdir hl1, M₂.pV_local w o₁ o₂ _ _ hw hdir hl2]
    · exact M₁.pV_local w o₁ o₂ _ _ hw hdir hl1
  base_sum w o l := by
    split_ifs
    · simp_rw [add_div]; rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
        M₁.pV_sum_one, M₂.pV_sum_one]; norm_num
    · exact M₁.pV_sum_one w o (diffL1 l)
  base_Pobs_pos o := by
    have hge : (1 / 2 : ℝ) ^ S.card * M₁.Pobs o ≤
        ∑ l : ∀ u, diffDomU M₁ M₂ S u,
          (∏ v : V, if v ∈ S then (M₁.pV v o (diffL1 l) + M₂.pV v o (diffL2 l)) / 2
            else M₁.pV v o (diffL1 l)) * ∏ u : U, diffPU M₁ M₂ S u (l u) := by
      have hterm : ∀ l : ∀ u, diffDomU M₁ M₂ S u,
          (1 / 2 : ℝ) ^ S.card * (∏ v : V, M₁.pV v o (diffL1 l)) ≤
          ∏ v : V, if v ∈ S then (M₁.pV v o (diffL1 l) + M₂.pV v o (diffL2 l)) / 2
            else M₁.pV v o (diffL1 l) := by
        intro l
        have hc : (1 / 2 : ℝ) ^ S.card = ∏ v : V, if v ∈ S then (1 / 2 : ℝ) else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          congr 1; simp
        rw [hc, ← Finset.prod_mul_distrib]
        apply real_prod_le_prod
        · intro v _
          split_ifs <;> [exact mul_nonneg (by norm_num) (M₁.pV_nonneg v _ _);
            exact mul_nonneg zero_le_one (M₁.pV_nonneg v _ _)]
        · intro v _
          split_ifs
          · linarith [M₂.pV_nonneg v o (diffL2 l)]
          · simp
      have hsum_eq : ∑ l : ∀ u, diffDomU M₁ M₂ S u,
          (∏ v : V, M₁.pV v o (diffL1 l)) * ∏ u : U, diffPU M₁ M₂ S u (l u) = M₁.Pobs o := by
        rw [← Equiv.sum_comp (diffEquiv M₁ M₂ S).symm, Fintype.sum_prod_type]
        unfold CausalModel.Pobs CausalModel.Q
        apply Finset.sum_congr rfl; intro l1 _
        rw [Fintype.sum_prod_type]
        have hl1_eq : ∀ (l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val)
            (b : ∀ _u : {u // u ∈ G.uIn S}, Bool),
            diffL1 ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) = l1 := by
          intro l2 b; funext u; by_cases hu : u ∈ G.uIn S <;> simp [diffL1, diffEquiv, hu]
        simp_rw [hl1_eq, prod_diffPU_eq, ← mul_assoc, ← Finset.mul_sum]
        have hsum_b : ∀ l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val,
            ∑ _b : (∀ _u : {u // u ∈ G.uIn S}, Bool),
              ∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2) =
            ∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) := by
          intro l2
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ]
          have hcard : Fintype.card (∀ _u : {u // u ∈ G.uIn S}, Bool) =
              2 ^ Fintype.card {u // u ∈ G.uIn S} := by simp
          rw [hcard, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
          have hpow : (2 : ℝ) ^ Fintype.card {u // u ∈ G.uIn S} *
              (1 / 2 : ℝ) ^ Fintype.card {u // u ∈ G.uIn S} = 1 := by
            rw [← mul_pow]; norm_num
          rw [mul_right_comm, hpow, one_mul]
        simp_rw [hsum_b]
        have hsum_l2 : ∑ l2 : (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val),
            ∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) = 1 :=
          (Fintype.prod_sum (fun u : {u // u ∈ G.uIn S} => fun x : M₂.DomU u.val => M₂.pU u.val x)).symm.trans
            (Finset.prod_eq_one (fun u _ => M₂.pU_sum_one u.val))
        rw [hsum_l2, mul_one]
      rw [← hsum_eq, Finset.mul_sum]
      apply Finset.sum_le_sum; intro l _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hterm l) (Finset.prod_nonneg (fun u _ => by
        unfold diffPU; split_ifs
        · exact mul_nonneg (mul_nonneg (M₁.pU_nonneg u _) (M₂.pU_nonneg u _)) (by norm_num)
        · exact M₁.pU_nonneg u _))
    have hpos : 0 < (1 / 2 : ℝ) ^ S.card * M₁.Pobs o := mul_pos (by positivity) (hpos₁ o)
    linarith
  delta w o l :=
    if w ∈ S then
      (M₁.pV w o (diffL1 l) +
        (if w = s₀ then (-1 : ℝ) else 1) * M₂.pV w o (diffL2 l) *
          ∏ u ∈ latSet G S w, chi (diffBit l u)) / 2
    else M₁.pV w o (diffL1 l)
  delta_local w o₁ o₂ l₁ l₂ hw hdir hlat := by
    have hl1 : ∀ u, G.uHasChild u w → diffL1 l₁ u = diffL1 l₂ u := by
      intro u hu; unfold diffL1; simp only [hlat u hu]
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte]
      have hl2 : ∀ u, G.uHasChild u w → diffL2 l₁ u = diffL2 l₂ u := by
        intro u hu; unfold diffL2; simp only [hlat u hu]
      have hbit : ∏ u ∈ latSet G S w, chi (diffBit l₁ u) =
          ∏ u ∈ latSet G S w, chi (diffBit l₂ u) := by
        apply Finset.prod_congr rfl; intro u hu
        have hch := (Finset.mem_filter.mp hu).2
        unfold diffBit; simp only [hlat u hch]
      rw [M₁.pV_local w o₁ o₂ _ _ hw hdir hl1, M₂.pV_local w o₁ o₂ _ _ hw hdir hl2, hbit]
    · simp only [hwS, ↓reduceIte]
      exact M₁.pV_local w o₁ o₂ _ _ hw hdir hl1
  delta_le w hw o l := by
    simp only [hw, ↓reduceIte]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc |M₁.pV w o (diffL1 l) + (if w = s₀ then (-1 : ℝ) else 1) * M₂.pV w o (diffL2 l) *
            ∏ u ∈ latSet G S w, chi (diffBit l u)|
        ≤ |M₁.pV w o (diffL1 l)| + |(if w = s₀ then (-1 : ℝ) else 1) * M₂.pV w o (diffL2 l) *
            ∏ u ∈ latSet G S w, chi (diffBit l u)| := abs_add_le _ _
      _ = M₁.pV w o (diffL1 l) + M₂.pV w o (diffL2 l) := by
          rw [abs_of_nonneg (M₁.pV_nonneg w _ _), abs_mul, abs_mul, abs_prod_chi, mul_one,
            abs_of_nonneg (M₂.pV_nonneg w _ _)]
          split_ifs <;> norm_num

/-- **Exact Difference Identity:** If `M₁, M₂` agree on `outsideCfactors S`, then for EVERY
`(X, Y)` with `S ⊆ univ \ Y`, `(diffBlock ...).Phi S X Y o = (1/2)^|S| * (M₁.QXY X Y o - M₂.QXY X Y o)`. -/
theorem diffBlock_Phi_eq {D : ObsDomain V} (hS : G.IsSingleCComp S)
    (hfull : NoCrossLatent G S (Finset.univ \ S)) {s₀ : V} (hs₀ : s₀ ∈ S)
    {M₁ M₂ : CausalModel G D} (hpos₁ : M₁.IsPositive)
    (hout : ∀ q ∈ outsideCfactors S, ∀ o, M₁.QXY q.1 q.2 o = M₂.QXY q.1 q.2 o)
    {X Y : Finset V} (hSY : S ⊆ Finset.univ \ Y) (o : ObsAssign D) :
    (diffBlock hfull s₀ M₁ M₂ hpos₁).Phi S X Y o =
      (1 / 2 : ℝ) ^ S.card * (M₁.QXY X Y o - M₂.QXY X Y o) := by
  classical
  unfold WeakBlock.Phi CausalModel.QXY
  let eObs : ObsAssign D ≃ ((w : V) → (diffBlock hfull s₀ M₁ M₂ hpos₁).Dom w) :=
    { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp eObs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro o' _
  by_cases hag : AgreeOn (X ∪ Y) o' o
  · have h1 : ∀ v ∈ X ∪ Y, eObs o' v = o v := hag
    suffices hcore :
        ∑ l, (∏ v ∈ Finset.univ \ Y, (diffBlock hfull s₀ M₁ M₂ hpos₁).kern S v (eObs o') l) *
          ∏ u, (diffBlock hfull s₀ M₁ M₂ hpos₁).pU u (l u) =
        (1 / 2 : ℝ) ^ S.card * (M₁.Q (Finset.univ \ Y) o' - M₂.Q (Finset.univ \ Y) o') by
      rw [if_pos h1, if_pos hag, if_pos hag, one_mul]
      exact hcore
    -- Show the latent sum equals `(1/2)^|S| * (M₁.Q (univ \ Y) o' - M₂.Q (univ \ Y) o')`!
    set P := Finset.univ \ Y
    have hsplitP : P = (P \ S) ∪ S := (Finset.sdiff_union_of_subset hSY).symm
    have hdisjP : Disjoint (P \ S) S := Finset.sdiff_disjoint
    -- Rewrite via `diffEquiv M₁ M₂ S`
    refine (Equiv.sum_comp (diffEquiv M₁ M₂ S).symm (fun l =>
      (∏ v ∈ P, (diffBlock hfull s₀ M₁ M₂ hpos₁).kern S v (eObs o') l) *
        ∏ u, (diffBlock hfull s₀ M₁ M₂ hpos₁).pU u (l u))).symm.trans ?_
    -- Expand `∏_{v ∈ P} kern S v` into `(∏_{w ∈ P \ S} M₁.pV w) * (∏_{s ∈ S} delta s)`
    have hprod_split : ∀ (p : (∀ u, M₁.DomU u) × (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val) ×
        (∀ _u : {u // u ∈ G.uIn S}, Bool)),
        (∏ v ∈ P, (diffBlock hfull s₀ M₁ M₂ hpos₁).kern S v (eObs o') ((diffEquiv M₁ M₂ S).symm p)) =
        (1 / 2 : ℝ) ^ S.card *
          (∏ w ∈ P \ S, M₁.pV w o' p.1) *
          ∑ A ∈ S.powerset,
            (∏ s ∈ S \ A, M₁.pV s o' p.1) *
            (∏ s ∈ A, (if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then p.2.1 ⟨u, hu⟩ else Classical.arbitrary _) *
              ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then p.2.2 ⟨u, hu⟩ else false)) := by
      rintro ⟨l1, l2, b⟩
      conv_lhs => rw [hsplitP]
      rw [Finset.prod_union hdisjP]
      have hOut : ∏ w ∈ P \ S, (diffBlock hfull s₀ M₁ M₂ hpos₁).kern S w (eObs o')
          ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) = ∏ w ∈ P \ S, M₁.pV w o' l1 := by
        apply Finset.prod_congr rfl; intro w hw
        have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        simp only [WeakBlock.kern, diffBlock, hwS, ↓reduceIte]
        have hl1 : diffL1 ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) = l1 := by
          funext u; by_cases hu : u ∈ G.uIn S <;> simp [diffL1, diffEquiv, hu]
        rw [hl1]; rfl
      have hIn : ∏ s ∈ S, (diffBlock hfull s₀ M₁ M₂ hpos₁).kern S s (eObs o')
          ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) =
          (1 / 2 : ℝ) ^ S.card *
          ∑ A ∈ S.powerset,
            (∏ s ∈ S \ A, M₁.pV s o' l1) *
            (∏ s ∈ A, (if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _) *
              ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then b ⟨u, hu⟩ else false)) := by
        have hker : ∀ s ∈ S, (diffBlock hfull s₀ M₁ M₂ hpos₁).kern S s (eObs o')
            ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) =
            (1 / 2 : ℝ) *
              (((if s = s₀ then (-1 : ℝ) else 1) *
                M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _) *
                ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then b ⟨u, hu⟩ else false)) +
              M₁.pV s o' l1) := by
          intro s hs
          simp only [WeakBlock.kern, diffBlock, hs, ↓reduceIte]
          have hl1 : diffL1 ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) = l1 := by
            funext u; by_cases hu : u ∈ G.uIn S <;> simp [diffL1, diffEquiv, hu]
          have hl2 : diffL2 ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) =
              (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _) := by
            funext u; by_cases hu : u ∈ G.uIn S <;> simp [diffL2, diffEquiv, hu]
          have hbit : diffBit ((diffEquiv M₁ M₂ S).symm (l1, l2, b)) =
              (fun u => if hu : u ∈ G.uIn S then b ⟨u, hu⟩ else false) := by
            funext u; by_cases hu : u ∈ G.uIn S <;> simp [diffBit, diffEquiv, hu]
          rw [hl1, hl2, hbit]
          change (M₁.pV s o' l1 + ((if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _) *
              ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then b ⟨u, hu⟩ else false))) / 2 = _
          ring
        rw [Finset.prod_congr rfl hker, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_add]
        congr 1; apply Finset.sum_congr rfl; intro A _; ring
      rw [hOut, hIn]; ring
    simp_rw [hprod_split]
    -- Pull `(1/2)^|S|` out and swap `∑_p` with `∑_{A ⊆ S}`
    have hpull : ∀ p : (∀ u, M₁.DomU u) × (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val) ×
        (∀ _u : {u // u ∈ G.uIn S}, Bool),
        ((1 / 2 : ℝ) ^ S.card * (∏ w ∈ P \ S, M₁.pV w o' p.1) *
          ∑ A ∈ S.powerset,
            (∏ s ∈ S \ A, M₁.pV s o' p.1) *
            (∏ s ∈ A, (if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then p.2.1 ⟨u, hu⟩ else Classical.arbitrary _) *
              ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then p.2.2 ⟨u, hu⟩ else false))) *
          (∏ u : U, (diffBlock hfull s₀ M₁ M₂ hpos₁).pU u ((diffEquiv M₁ M₂ S).symm p u)) =
        (1 / 2 : ℝ) ^ S.card * ∑ A ∈ S.powerset,
          ((∏ w ∈ P \ S, M₁.pV w o' p.1) * (∏ s ∈ S \ A, M₁.pV s o' p.1) *
            (∏ s ∈ A, (if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then p.2.1 ⟨u, hu⟩ else Classical.arbitrary _)) *
            (∏ u : U, M₁.pU u (p.1 u)) *
            (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (p.2.1 u) * (1 / 2))) *
          (∏ s ∈ A, ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then p.2.2 ⟨u, hu⟩ else false)) := by
      rintro ⟨l1, l2, b⟩
      have hpU : ∏ u : U, (diffBlock hfull s₀ M₁ M₂ hpos₁).pU u
          ((diffEquiv M₁ M₂ S).symm (l1, l2, b) u) =
          (∏ u : U, M₁.pU u (l1 u)) *
          (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2)) :=
        prod_diffPU_eq M₁ M₂ S l1 l2 b
      rw [hpU, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro A _
      rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    -- Show every nonempty proper `A ⊊ S` vanishes when summed over `b`!
    have hkill_proper : ∀ A ∈ S.powerset, A ≠ ∅ → A ≠ S →
        ∑ p : (∀ u, M₁.DomU u) × (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val) ×
            (∀ _u : {u // u ∈ G.uIn S}, Bool),
          ((∏ w ∈ P \ S, M₁.pV w o' p.1) * (∏ s ∈ S \ A, M₁.pV s o' p.1) *
            (∏ s ∈ A, (if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then p.2.1 ⟨u, hu⟩ else Classical.arbitrary _)) *
            (∏ u : U, M₁.pU u (p.1 u)) *
            (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (p.2.1 u) * (1 / 2))) *
          (∏ s ∈ A, ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then p.2.2 ⟨u, hu⟩ else false)) = 0 := by
      intro A hA hAne hAnS
      rw [Finset.mem_powerset] at hA
      obtain ⟨u₀, hu₀S, a, haA, b₀, hb₀A, hab⟩ :=
        exists_crossing hS hA (Finset.nonempty_iff_ne_empty.mpr hAne) hAnS
      let u0Sub : {u // u ∈ G.uIn S} := ⟨u₀, hu₀S⟩
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro l1 _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_eq_zero; intro l2 _
      dsimp only []
      rw [← Finset.mul_sum]
      apply mul_eq_zero_of_right
      apply sum_eq_zero_of_equiv_neg (flipAt u0Sub)
      intro bf
      have hterm : ∀ s ∈ A,
          (∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then flipAt u0Sub bf ⟨u, hu⟩ else false)) =
          (if G.uHasChild u₀ s then (-1 : ℝ) else 1) *
            ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then bf ⟨u, hu⟩ else false) := by
        intro s _
        have hch_eq : ∀ b' : (∀ _u : {u // u ∈ G.uIn S}, Bool),
            ∏ u ∈ latSet G S s, chi (if hu : u ∈ G.uIn S then b' ⟨u, hu⟩ else false) =
            ∏ u ∈ (latSet G S s).attach, chi (b' ⟨u.val, (Finset.mem_filter.mp u.2).1⟩) := by
          intro b'
          rw [← Finset.prod_attach (latSet G S s)]
          apply Finset.prod_congr rfl; intro u _
          simp [(Finset.mem_filter.mp u.2).1]
        -- Even simpler: extend `bf` to `U → Bool` and use `prod_chi_flipAt`!
        let ext : (∀ _u : {u // u ∈ G.uIn S}, Bool) → U → Bool :=
          fun f u => if hu : u ∈ G.uIn S then f ⟨u, hu⟩ else false
        have hext : ext (flipAt u0Sub bf) = flipAt u₀ (ext bf) := by
          funext u; by_cases hu : u = u₀
          · subst hu; simp [ext, flipAt, u0Sub, hu₀S]
          · by_cases huS : u ∈ G.uIn S
            · have hne : (⟨u, huS⟩ : {u // u ∈ G.uIn S}) ≠ u0Sub := fun h => hu (congrArg Subtype.val h)
              simp [ext, flipAt, huS, hu, hne]
            · simp [ext, flipAt, huS, hu]
        change ∏ u ∈ latSet G S s, chi (ext (flipAt u0Sub bf) u) =
          (if G.uHasChild u₀ s then (-1 : ℝ) else 1) * ∏ u ∈ latSet G S s, chi (ext bf u)
        rw [hext, prod_chi_flipAt]
        have hmem : u₀ ∈ latSet G S s ↔ G.uHasChild u₀ s := by simp [latSet, hu₀S]
        simp [hmem]
      rw [Finset.prod_congr rfl hterm]
      have hfilt : A.filter (fun s => G.uHasChild u₀ s) = {a} := by
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨Finset.mem_filter.mpr ⟨haA, hab.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩, ?_⟩
        intro s hs
        obtain ⟨hsA, hch⟩ := Finset.mem_filter.mp hs
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hch with h | h
        · exact h.symm.trans h1
        · exact absurd (by rw [← h2, h]; exact hsA) hb₀A
        · exact absurd (by rw [← h1, h]; exact hsA) hb₀A
        · exact h.symm.trans h2
      rw [prod_sign_mul hfilt]
    -- Keep ONLY `A = ∅` and `A = S`!
    have hkeep : ∀ f : Finset V → ℝ,
        (∀ A ∈ S.powerset, A ≠ ∅ → A ≠ S → f A = 0) →
        ∑ A ∈ S.powerset, f A = f ∅ + f S := by
      intro f hf
      have hne : (∅ : Finset V) ≠ S := (Finset.nonempty_iff_ne_empty.mp hS.1).symm
      rw [Finset.sum_eq_add ∅ S]
      · exact hne
      · intro A hA h1; exact hf A hA h1.1 h1.2
      · intro h; exact absurd (Finset.empty_mem_powerset S) h
      · intro h; exact absurd (Finset.mem_powerset_self S) h
    rw [hkeep _ hkill_proper]
    -- Evaluate `A = ∅`: gives `M₁.Q P o'`!
    have hEmpty : ∑ p : (∀ u, M₁.DomU u) × (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val) ×
          (∀ _u : {u // u ∈ G.uIn S}, Bool),
        ((∏ w ∈ P \ S, M₁.pV w o' p.1) * (∏ s ∈ S \ ∅, M₁.pV s o' p.1) *
          (∏ s ∈ (∅ : Finset V), (if s = s₀ then (-1 : ℝ) else 1) *
            M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then p.2.1 ⟨u, hu⟩ else Classical.arbitrary _)) *
          (∏ u : U, M₁.pU u (p.1 u)) *
          (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (p.2.1 u) * (1 / 2))) *
        (∏ s ∈ (∅ : Finset V), ∏ u ∈ latSet G S s,
          chi (if hu : u ∈ G.uIn S then p.2.2 ⟨u, hu⟩ else false)) = M₁.Q P o' := by
      rw [Fintype.sum_prod_type]
      unfold CausalModel.Q
      apply Finset.sum_congr rfl; intro l1 _
      simp only [Finset.sdiff_empty, Finset.prod_empty, mul_one]
      have hP_prod : (∏ w ∈ P \ S, M₁.pV w o' l1) * (∏ s ∈ S, M₁.pV s o' l1) =
          ∏ v ∈ P, M₁.pV v o' l1 := by rw [← Finset.prod_union hdisjP, ← hsplitP]
      simp_rw [hP_prod, Fintype.sum_prod_type, ← Finset.mul_sum]
      have hsum_b : ∀ l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val,
          ∑ _b : (∀ _u : {u // u ∈ G.uIn S}, Bool),
            ∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2) =
          ∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) := by
        intro l2
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ]
        have hcard : Fintype.card (∀ _u : {u // u ∈ G.uIn S}, Bool) =
            2 ^ Fintype.card {u // u ∈ G.uIn S} := by simp
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ Fintype.card {u // u ∈ G.uIn S} *
            (1 / 2 : ℝ) ^ Fintype.card {u // u ∈ G.uIn S} = 1 := by
          rw [← mul_pow]; norm_num
        rw [mul_comm (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u)), ← mul_assoc, hpow, one_mul]
      simp_rw [hsum_b]
      have hsum_l2 : ∑ l2 : (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val),
          ∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) = 1 :=
        (Fintype.prod_sum (fun u : {u // u ∈ G.uIn S} => fun x : M₂.DomU u.val => M₂.pU u.val x)).symm.trans
          (Finset.prod_eq_one (fun u _ => M₂.pU_sum_one u.val))
      rw [hsum_l2, mul_one]
    -- Evaluate `A = S`: gives `- M₂.Q P o'`!
    have hFull : ∑ p : (∀ u, M₁.DomU u) × (∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val) ×
          (∀ _u : {u // u ∈ G.uIn S}, Bool),
        ((∏ w ∈ P \ S, M₁.pV w o' p.1) * (∏ s ∈ S \ S, M₁.pV s o' p.1) *
          (∏ s ∈ S, (if s = s₀ then (-1 : ℝ) else 1) *
            M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then p.2.1 ⟨u, hu⟩ else Classical.arbitrary _)) *
          (∏ u : U, M₁.pU u (p.1 u)) *
          (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (p.2.1 u) * (1 / 2))) *
        (∏ s ∈ S, ∏ u ∈ latSet G S s,
          chi (if hu : u ∈ G.uIn S then p.2.2 ⟨u, hu⟩ else false)) = - M₂.Q P o' := by
      have hsign : ∏ s ∈ S, (if s = s₀ then (-1 : ℝ) else 1) = -1 := by
        rw [← Finset.mul_prod_erase S _ hs₀, if_pos rfl]
        have h1 : ∏ s ∈ S.erase s₀, (if s = s₀ then (-1 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one (fun s hs => if_neg (Finset.ne_of_mem_erase hs))
        rw [h1, mul_one]
      have hfactor : ∀ (l1 : ∀ u, M₁.DomU u) (l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val)
          (b : ∀ _u : {u // u ∈ G.uIn S}, Bool),
          ((∏ w ∈ P \ S, M₁.pV w o' l1) * (∏ s ∈ S \ S, M₁.pV s o' l1) *
            (∏ s ∈ S, (if s = s₀ then (-1 : ℝ) else 1) *
              M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
            (∏ u : U, M₁.pU u (l1 u)) *
            (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2))) *
          (∏ s ∈ S, ∏ u ∈ latSet G S s,
            chi (if hu : u ∈ G.uIn S then b ⟨u, hu⟩ else false)) =
          -((∏ w ∈ P \ S, M₁.pV w o' l1) * (∏ u : U, M₁.pU u (l1 u))) *
            ((∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
             (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2))) := by
        intro l1 l2 b
        rw [Finset.sdiff_self, Finset.prod_empty, mul_one,
          prod_latSet_chi (fun u => if hu : u ∈ G.uIn S then b ⟨u, hu⟩ else false), mul_one,
          Finset.prod_mul_distrib, hsign]
        ring
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hfactor]
      have hsum_b : ∀ l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val,
          ∑ _b : (∀ _u : {u // u ∈ G.uIn S}, Bool),
            (∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
            (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2)) =
          (∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
            (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u)) := by
        intro l2
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ]
        have hcard : Fintype.card (∀ _u : {u // u ∈ G.uIn S}, Bool) =
            2 ^ Fintype.card {u // u ∈ G.uIn S} := by simp
        rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ Fintype.card {u // u ∈ G.uIn S} *
            (1 / 2 : ℝ) ^ Fintype.card {u // u ∈ G.uIn S} = 1 := by
          rw [← mul_pow]; norm_num
        rw [mul_comm (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u)), ← mul_assoc, hpow, one_mul]
      have hsimp1 : ∑ l1 : ∀ u, M₁.DomU u,
          ∑ l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val,
          ∑ _b : (∀ _u : {u // u ∈ G.uIn S}, Bool),
            -((∏ w ∈ P \ S, M₁.pV w o' l1) * (∏ u : U, M₁.pU u (l1 u))) *
              ((∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
               (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u) * (1 / 2))) =
          (∑ l1 : ∀ u, M₁.DomU u, -((∏ w ∈ P \ S, M₁.pV w o' l1) * (∏ u : U, M₁.pU u (l1 u)))) *
          (∑ l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val,
            (∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
            (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u))) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro l1 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l2 _
        rw [← Finset.mul_sum, hsum_b l2]
      rw [hsimp1]
      -- Now recognize `∑ l1, ... = M₁.Q (P \ S) o'` and `∑ l2, ... = M₂.Q S o'`!
      have hL1 : ∑ l1 : ∀ u, M₁.DomU u,
          -((∏ w ∈ P \ S, M₁.pV w o' l1) * ∏ u : U, M₁.pU u (l1 u)) = - M₁.Q (P \ S) o' := by
        rw [Finset.sum_neg_distrib]; rfl
      have hL2 : ∑ l2 : ∀ u : {u // u ∈ G.uIn S}, M₂.DomU u.val,
          (∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _)) *
          (∏ u : {u // u ∈ G.uIn S}, M₂.pU u.val (l2 u)) = M₂.Q S o' := by
        let Uin := {u : U // u ∈ G.uIn S}
        let Uout := {u : U // u ∉ G.uIn S}
        let eM2 : (∀ u, M₂.DomU u) ≃ ((∀ u : Uin, M₂.DomU u.val) × (∀ u : Uout, M₂.DomU u.val)) :=
          { toFun := fun l => (fun u => l u.val, fun u => l u.val)
            invFun := fun p u => if hu : u ∈ G.uIn S then p.1 ⟨u, hu⟩ else p.2 ⟨u, hu⟩
            left_inv := fun l => by funext u; dsimp only; split_ifs <;> rfl
            right_inv := fun ⟨p1, p2⟩ => by ext ⟨u, hu⟩ <;> simp [hu] }
        symm; unfold CausalModel.Q
        rw [← Equiv.sum_comp eM2.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro l2 _
        have hpV : ∀ l3 : ∀ u : Uout, M₂.DomU u.val,
            ∏ s ∈ S, M₂.pV s o' (eM2.symm (l2, l3)) =
            ∏ s ∈ S, M₂.pV s o' (fun u => if hu : u ∈ G.uIn S then l2 ⟨u, hu⟩ else Classical.arbitrary _) := by
          intro l3; apply Finset.prod_congr rfl; intro s hs
          refine M₂.pV_local s o' o' _ _ rfl (fun _ _ => rfl) (fun u hu => ?_)
          have huS := mem_uIn_of_uHasChild hfull hs hu
          simp [eM2, huS]
        have hpU : ∀ l3 : ∀ u : Uout, M₂.DomU u.val,
            ∏ u : U, M₂.pU u (eM2.symm (l2, l3) u) =
            (∏ u : Uin, M₂.pU u.val (l2 u)) * (∏ u : Uout, M₂.pU u.val (l3 u)) := by
          intro l3
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U => u ∈ G.uIn S)]
          congr 1
          · refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
              (fun u hu => by simp [eM2, (Finset.mem_filter.mp hu).2])
          · refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
              (fun u hu => by simp [eM2, (Finset.mem_filter.mp hu).2])
        simp_rw [hpV, hpU, ← mul_assoc, ← Finset.mul_sum]
        have hsum3 : ∑ l3 : ∀ u : Uout, M₂.DomU u.val, ∏ u : Uout, M₂.pU u.val (l3 u) = 1 :=
          (Fintype.prod_sum (fun u : Uout => fun x : M₂.DomU u.val => M₂.pU u.val x)).symm.trans
            (Finset.prod_eq_one (fun u _ => M₂.pU_sum_one u.val))
        rw [hsum3, mul_one]
      rw [hL1, hL2]
      have hOutEq : M₁.Q (P \ S) o' = M₂.Q (P \ S) o' := by
        by_cases hemp : (P \ S).Nonempty
        · have hq := hout _ (mem_outsideCfactors (fun w hw =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hw).2⟩) hemp) o'
          rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at hq
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, M₁.Q_empty, M₂.Q_empty]
      rw [hOutEq]
      have hno : ∀ u : U, ¬ ((∃ a ∈ P \ S, G.uHasChild u a) ∧ (∃ b ∈ S, G.uHasChild u b)) := by
        rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
        exact hfull u ⟨⟨b, hb, hub⟩,
          ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ha).2⟩, hua⟩⟩
      rw [neg_mul, ← M₂.Q_union_of_no_cross_confounder hdisjP hno, ← hsplitP]
    rw [hEmpty, hFull]; ring
  · have h1 : ¬ (∀ v ∈ X ∪ Y, eObs o' v = o v) := hag
    simp only [h1, hag, ↓reduceIte, zero_mul, sub_self, mul_zero]

end DiffBlock

/-! ### Part 3: Target-Relayed Parity Block `relayParityBlock` -/

section RelayParity

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- Pick a directed child `nxt v ∈ D_T` for every `v ∈ D_T \ X_T` where `D_T := G.ancIn P_T X_T`. -/
noncomputable def relayNxt (G : SemiMarkovianGraph V U) (X_T P_T : Finset V) (v : V) : V :=
  if h : ∃ w ∈ G.ancIn P_T X_T, G.dir v w then h.choose else v

lemma relayNxt_spec {X_T P_T : Finset V} {v : V} (hv : v ∈ G.ancIn P_T X_T) (hvX : v ∉ X_T) :
    relayNxt G X_T P_T v ∈ G.ancIn P_T X_T ∧ G.dir v (relayNxt G X_T P_T v) := by
  have hex : ∃ w ∈ G.ancIn P_T X_T, G.dir v w := by
    rcases G.mem_ancIn_iff.mp hv with ⟨x, hx, _, hpath⟩
    rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨w, hvw, hwx⟩
    · exact absurd (Finset.mem_inter.mp hx).1 hvX
    · exact ⟨w, G.mem_ancIn_iff.mpr ⟨x, hx, hvw.2.1, hwx⟩, hvw.2.2⟩
  unfold relayNxt
  rw [dif_pos hex]
  exact hex.choose_spec

/-- Parents of `w` in the relay forest inside `D_T := G.ancIn P_T X_T`. -/
noncomputable def relayIn (G : SemiMarkovianGraph V U) (X_T P_T : Finset V) (w : V) : Finset V :=
  (G.ancIn P_T X_T \ X_T).filter (fun v => relayNxt G X_T P_T v = w)

lemma mem_relayIn_dir {X_T P_T : Finset V} {v w : V} (hv : v ∈ relayIn G X_T P_T w) : G.dir v w := by
  obtain ⟨hvD, hnxt⟩ := Finset.mem_filter.mp hv
  obtain ⟨hvA, hvX⟩ := Finset.mem_sdiff.mp hvD
  exact hnxt ▸ (relayNxt_spec hvA hvX).2

lemma not_mem_relayIn_self {X_T P_T : Finset V} (w : V) : w ∉ relayIn G X_T P_T w :=
  fun h => G.acyclic w (Relation.TransGen.single (mem_relayIn_dir h))

/-- **Target-relayed parity block `relayParityBlock`:**
Relays Walsh characters along the directed forest `relayNxt` from `S ⊆ D_T` to `X_T`:
- satisfies `hnorm` (`∑_{o_s} delta s = 0`),
- kills every nonempty proper `T' ⊊ S` identically for EVERY query `(X, Y)`,
- is strictly positive at `o ≡ false` on the target `(X_T, V \ P_T)`! -/
noncomputable def relayParityBlock (G : SemiMarkovianGraph V U) (S X_T P_T : Finset V) :
    WeakBlock G S where
  Dom _ := Bool
  fin _ := inferInstance
  dec _ := inferInstance
  ne _ := ⟨false⟩
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  neU _ := ⟨false⟩
  pU _ _ := 1 / 2
  pU_nonneg _ _ := by norm_num
  pU_sum _ := by show ∑ _x : Bool, (1 / 2 : ℝ) = 1; rw [Fintype.sum_bool]; norm_num
  base w o _ :=
    if w ∈ G.ancIn P_T X_T \ S then
      1 / 2 + (1 / 4 : ℝ) * chi (o w) * ∏ v ∈ relayIn G X_T P_T w, chi (o v)
    else 1 / 2
  base_nonneg w o _ := by
    split_ifs
    · have h1 : |(1 / 4 : ℝ) * chi (o w) * ∏ v ∈ relayIn G X_T P_T w, chi (o v)| = 1 / 4 := by
        rw [abs_mul, abs_mul, abs_prod_chi, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        cases o w <;> simp [chi]
      linarith [(abs_le.mp (le_of_eq h1)).1]
    · norm_num
  base_local w o₁ o₂ _ _ hw hdir _ := by
    split_ifs
    · have hprod : ∏ v ∈ relayIn G X_T P_T w, chi (o₁ v) =
          ∏ v ∈ relayIn G X_T P_T w, chi (o₂ v) := by
        apply Finset.prod_congr rfl; intro v hv
        rw [hdir v (mem_relayIn_dir hv)]
      rw [hw, hprod]
    · rfl
  base_sum w o _ := by
    split_ifs
    · have hrest : ∀ x : Bool,
          ∏ v ∈ relayIn G X_T P_T w, chi (Function.update o w x v) =
          ∏ v ∈ relayIn G X_T P_T w, chi (o v) := by
        intro x; apply Finset.prod_congr rfl; intro v hv
        have hvw : v ≠ w := fun e => not_mem_relayIn_self w (e ▸ hv)
        rw [Function.update_of_ne hvw]
      show ∑ x : Bool, (1 / 2 + (1 / 4 : ℝ) * chi (Function.update o w x w) *
          ∏ v ∈ relayIn G X_T P_T w, chi (Function.update o w x v)) = 1
      simp_rw [Function.update_self, hrest]
      rw [Fintype.sum_bool]; simp [chi]; ring
    · show ∑ _x : Bool, (1 / 2 : ℝ) = 1; rw [Fintype.sum_bool]; norm_num
  base_Pobs_pos o := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro l _
    apply mul_pos
    · apply Finset.prod_pos; intro w _
      split_ifs
      · have h1 : |(1 / 4 : ℝ) * chi (o w) * ∏ v ∈ relayIn G X_T P_T w, chi (o v)| = 1 / 4 := by
          rw [abs_mul, abs_mul, abs_prod_chi, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
          cases o w <;> simp [chi]
        linarith [(abs_le.mp (le_of_eq h1)).1]
      · norm_num
    · exact Finset.prod_pos (fun _ _ => by norm_num)
  delta s o l :=
    1 / 2 * chi (o s) * (∏ v ∈ relayIn G X_T P_T s, chi (o v)) *
      ∏ u ∈ latSet G S s, chi (l u)
  delta_local s o₁ o₂ l₁ l₂ hs hdir hlat := by
    have h1 : ∏ v ∈ relayIn G X_T P_T s, chi (o₁ v) = ∏ v ∈ relayIn G X_T P_T s, chi (o₂ v) := by
      apply Finset.prod_congr rfl; intro v hv
      rw [hdir v (mem_relayIn_dir hv)]
    have h2 : ∏ u ∈ latSet G S s, chi (l₁ u) = ∏ u ∈ latSet G S s, chi (l₂ u) := by
      apply Finset.prod_congr rfl; intro u hu
      rw [hlat u (Finset.mem_filter.mp hu).2]
    rw [hs, h1, h2]
  delta_le s hs o l := by
    have hnot : s ∉ G.ancIn P_T X_T \ S := fun h => (Finset.mem_sdiff.mp h).2 hs
    simp only [hnot, ↓reduceIte]
    rw [abs_mul, abs_mul, abs_mul, abs_prod_chi, abs_prod_chi, mul_one, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    cases o s <;> simp [chi]

lemma relayParity_norm (X_T P_T : Finset V) :
    ∀ s ∈ S, ∀ (o : ∀ v, (relayParityBlock G S X_T P_T).Dom v) l,
      ∑ x : (relayParityBlock G S X_T P_T).Dom s,
        (relayParityBlock G S X_T P_T).delta s (Function.update o s x) l = 0 := by
  intro s _ o l
  let o' : V → Bool := o
  show ∑ x : Bool, 1 / 2 * chi (Function.update o' s x s) *
      (∏ v ∈ relayIn G X_T P_T s, chi (Function.update o' s x v)) *
      ∏ u ∈ latSet G S s, chi (l u) = 0
  have hrest : ∀ x : Bool,
      ∏ v ∈ relayIn G X_T P_T s, chi (Function.update o' s x v) =
      ∏ v ∈ relayIn G X_T P_T s, chi (o' v) := by
    intro x; apply Finset.prod_congr rfl; intro v hv
    have hvs : v ≠ s := fun e => not_mem_relayIn_self s (e ▸ hv)
    rw [Function.update_of_ne hvs]
  simp_rw [Function.update_self, hrest]
  rw [Fintype.sum_bool]; simp [chi]

/-- **Relay parity kills every nonempty proper `T' ⊊ S` identically for EVERY query `(X, Y)`.** -/
theorem relayParity_kill_proper (hS : G.IsSingleCComp S) (X_T P_T : Finset V)
    {T X Y : Finset V} (hTS : T ⊆ S) (hTY : T ⊆ Finset.univ \ Y)
    (hTne : T.Nonempty) (hT : T ≠ S) (o : V → Bool) :
    (relayParityBlock G S X_T P_T).Phi T X Y o = 0 := by
  obtain ⟨u, huS, a, haT, b, hbT, hab⟩ := exists_crossing hS hTS hTne hT
  unfold WeakBlock.Phi
  apply Finset.sum_eq_zero; intro o' _
  apply mul_eq_zero_of_right
  show ∑ l : U → Bool, (∏ v ∈ Finset.univ \ Y, (relayParityBlock G S X_T P_T).kern T v o' l) *
      ∏ _u : U, (1 / 2 : ℝ) = 0
  apply sum_eq_zero_of_equiv_neg (flipAt u)
  intro l; beta_reduce
  have hk : ∀ v, (relayParityBlock G S X_T P_T).kern T v o' (flipAt u l) =
      (if v ∈ T ∧ G.uHasChild u v then (-1 : ℝ) else 1) *
        (relayParityBlock G S X_T P_T).kern T v o' l := by
    intro v; unfold WeakBlock.kern
    by_cases hvT : v ∈ T
    · rw [if_pos hvT, if_pos hvT]
      show 1 / 2 * chi (o' v) * (∏ w ∈ relayIn G X_T P_T v, chi (o' w)) *
          ∏ x ∈ latSet G S v, chi (flipAt u l x) =
        (if v ∈ T ∧ G.uHasChild u v then (-1 : ℝ) else 1) *
          (1 / 2 * chi (o' v) * (∏ w ∈ relayIn G X_T P_T v, chi (o' w)) *
            ∏ x ∈ latSet G S v, chi (l x))
      rw [prod_chi_flipAt]
      have hmem : u ∈ latSet G S v ↔ G.uHasChild u v := by simp [latSet, huS]
      by_cases hc : G.uHasChild u v
      · rw [if_pos (hmem.mpr hc), if_pos ⟨hvT, hc⟩]; ring
      · rw [if_neg (fun h => hc (hmem.mp h)), if_neg (fun h => hc h.2)]; ring
    · rw [if_neg hvT, if_neg hvT, if_neg (fun h => hvT h.1), one_mul]; rfl
  have hfilt : (Finset.univ \ Y).filter (fun v => v ∈ T ∧ G.uHasChild u v) = {a} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Finset.mem_filter.mpr ⟨hTY haT, haT,
      hab.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩, ?_⟩
    intro v hv
    obtain ⟨_, hvT, h⟩ := Finset.mem_filter.mp hv
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h
    · exact h.symm.trans h1
    · exact absurd (by rw [← h2, h]; exact hvT) hbT
    · exact absurd (by rw [← h1, h]; exact hvT) hbT
    · exact h.symm.trans h2
  simp only [hk]
  rw [prod_sign_mul hfilt]; ring

/-- **Relay parity is strictly positive on `(X_T, V \ P_T)` at `o ≡ false` whenever `S ⊆ G.ancIn P_T X_T`!** -/
theorem relayParity_target_ne {X_T P_T : Finset V} (hXP : X_T ⊆ P_T) (hSD : S ⊆ G.ancIn P_T X_T) :
    ∃ o, (relayParityBlock G S X_T P_T).Phi S X_T (Finset.univ \ P_T) o ≠ 0 := by
  classical
  refine ⟨(fun _ => false : V → Bool), ne_of_gt ?_⟩
  unfold WeakBlock.Phi
  set D_T := G.ancIn P_T X_T
  have hD_sub : D_T ⊆ P_T := G.ancIn_subset _ _
  have hS_sub : S ⊆ P_T := hSD.trans hD_sub
  have hPP : Finset.univ \ (Finset.univ \ P_T) = P_T := compl_compl' P_T
  rw [hPP]
  -- Simplify the latent sum using `prod_latSet_chi`
  have hlat : ∀ o' : V → Bool,
      ∑ l : U → Bool, (∏ v ∈ P_T, (relayParityBlock G S X_T P_T).kern S v o' l) *
        ∏ _u : U, (1 / 2 : ℝ) =
      (1 / 2 : ℝ) ^ (P_T \ D_T).card * (1 / 2 : ℝ) ^ S.card *
      (∏ s ∈ S, chi (o' s) * ∏ v ∈ relayIn G X_T P_T s, chi (o' v)) *
      (∏ w ∈ D_T \ S, (1 / 2 + (1 / 4 : ℝ) * (chi (o' w) * ∏ v ∈ relayIn G X_T P_T w, chi (o' v)))) := by
    intro o'
    have hprod_indep : ∀ l : U → Bool,
        ∏ v ∈ P_T, (relayParityBlock G S X_T P_T).kern S v o' l =
        (1 / 2 : ℝ) ^ (P_T \ D_T).card * (1 / 2 : ℝ) ^ S.card *
        (∏ s ∈ S, chi (o' s) * ∏ v ∈ relayIn G X_T P_T s, chi (o' v)) *
        (∏ w ∈ D_T \ S, (1 / 2 + (1 / 4 : ℝ) * (chi (o' w) * ∏ v ∈ relayIn G X_T P_T w, chi (o' v)))) := by
      intro l
      have hP1 : P_T = (P_T \ D_T) ∪ D_T := (Finset.sdiff_union_of_subset hD_sub).symm
      have hD1 : D_T = (D_T \ S) ∪ S := (Finset.sdiff_union_of_subset hSD).symm
      let kf : V → ℝ := fun v => (relayParityBlock G S X_T P_T).kern S v o' l
      have hsplit1 : ∏ v ∈ P_T, kf v =
          (∏ v ∈ P_T \ D_T, kf v) * (∏ v ∈ D_T \ S, kf v) * (∏ v ∈ S, kf v) := by
        rw [mul_assoc, ← Finset.prod_union Finset.sdiff_disjoint, ← hD1,
          ← Finset.prod_union Finset.sdiff_disjoint, ← hP1]
      change ∏ v ∈ P_T, kf v = _
      rw [hsplit1]
      dsimp only [kf]
      have h1 : ∏ w ∈ P_T \ D_T, (relayParityBlock G S X_T P_T).kern S w o' l =
          (1 / 2 : ℝ) ^ (P_T \ D_T).card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl; intro w hw
        have hwD : w ∉ D_T := (Finset.mem_sdiff.mp hw).2
        have hwS : w ∉ S := fun h => hwD (hSD h)
        have hwDS : w ∉ D_T \ S := fun h => hwD (Finset.mem_sdiff.mp h).1
        simp only [WeakBlock.kern, relayParityBlock, hwS, hwDS, ↓reduceIte, D_T]
      have h2 : ∏ w ∈ D_T \ S, (relayParityBlock G S X_T P_T).kern S w o' l =
          ∏ w ∈ D_T \ S, (1 / 2 + (1 / 4 : ℝ) * (chi (o' w) * ∏ v ∈ relayIn G X_T P_T w, chi (o' v))) := by
        apply Finset.prod_congr rfl; intro w hw
        have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        simp only [WeakBlock.kern, relayParityBlock, hwS, hw, ↓reduceIte, D_T, mul_assoc]
      have h3 : ∏ s ∈ S, (relayParityBlock G S X_T P_T).kern S s o' l =
          (1 / 2 : ℝ) ^ S.card * (∏ s ∈ S, chi (o' s) * ∏ v ∈ relayIn G X_T P_T s, chi (o' v)) := by
        have h3' : ∀ s ∈ S, (relayParityBlock G S X_T P_T).kern S s o' l =
            ((1 / 2 : ℝ) * (chi (o' s) * ∏ v ∈ relayIn G X_T P_T s, chi (o' v))) *
              ∏ u ∈ latSet G S s, chi (l u) := by
          intro s hs; simp only [WeakBlock.kern, relayParityBlock, hs, ↓reduceIte]; ring
        rw [Finset.prod_congr rfl h3', Finset.prod_mul_distrib, prod_latSet_chi l, mul_one,
          Finset.prod_mul_distrib, Finset.prod_const]
      rw [h1, h2, h3]; ring
    simp_rw [hprod_indep, ← Finset.mul_sum]
    have hsum_l : ∑ _l : U → Bool, ∏ _u : U, (1 / 2 : ℝ) = 1 :=
      (Fintype.prod_sum (fun _u : U => fun _x : Bool => (1 / 2 : ℝ))).symm.trans
        (Finset.prod_eq_one (fun _ _ => by rw [Fintype.sum_bool]; norm_num))
    rw [hsum_l, mul_one]
  show 0 < ∑ o' : V → Bool, (if ∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false then (1 : ℝ) else 0) *
      ∑ l : U → Bool, (∏ v ∈ P_T, (relayParityBlock G S X_T P_T).kern S v o' l) *
        ∏ _u : U, (1 / 2 : ℝ)
  simp_rw [hlat]
  -- Expand `∏_{w ∈ D_T \ S} (1/2 + (1/4) * term w)` over `B ∈ (D_T \ S).powerset`!
  let term : (V → Bool) → V → ℝ := fun o' w => chi (o' w) * ∏ v ∈ relayIn G X_T P_T w, chi (o' v)
  have hexp : ∀ o' : V → Bool,
      ∏ w ∈ D_T \ S, (1 / 2 + (1 / 4 : ℝ) * term o' w) =
      ∑ B ∈ (D_T \ S).powerset, (1 / 4 : ℝ) ^ B.card * (1 / 2 : ℝ) ^ ((D_T \ S) \ B).card *
        ∏ w ∈ B, term o' w := by
    intro o'
    have hadd : ∏ w ∈ D_T \ S, (1 / 2 + (1 / 4 : ℝ) * term o' w) =
        ∏ w ∈ D_T \ S, ((1 / 4 : ℝ) * term o' w + 1 / 2) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [hadd, Finset.prod_add]
    apply Finset.sum_congr rfl; intro B _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]; ring
  have hrew : ∀ o' : V → Bool,
      (if ∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false then (1 : ℝ) else 0) *
        ((1 / 2 : ℝ) ^ (P_T \ D_T).card * (1 / 2 : ℝ) ^ S.card *
          (∏ s ∈ S, term o' s) * ∏ w ∈ D_T \ S, (1 / 2 + (1 / 4 : ℝ) * term o' w)) =
      ∑ B ∈ (D_T \ S).powerset,
        ((1 / 2 : ℝ) ^ (P_T \ D_T).card * (1 / 2 : ℝ) ^ S.card *
          (1 / 4 : ℝ) ^ B.card * (1 / 2 : ℝ) ^ ((D_T \ S) \ B).card) *
        ((if ∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false then (1 : ℝ) else 0) *
          ∏ w ∈ S ∪ B, term o' w) := by
    intro o'
    rw [hexp o', Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro B hB
    have hdisjSB : Disjoint S B :=
      Disjoint.mono_right (Finset.mem_powerset.mp hB) Finset.disjoint_sdiff
    rw [Finset.prod_union hdisjSB]; ring
  rw [Finset.sum_congr rfl (fun o' _ => hrew o')]
  rw [Finset.sum_comm]
  -- Now EVERY `B ∈ (D_T \ S).powerset` has `∑ o', ind(o') * ∏_{w ∈ S ∪ B} term o' w ≥ 0`,
  -- AND `B = D_T \ S` (`S ∪ B = D_T`) is STRICTLY POSITIVE!
  have hchar_sum : ∀ B ∈ (D_T \ S).powerset,
      0 ≤ ∑ o' : V → Bool,
        (if ∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false then (1 : ℝ) else 0) *
        ∏ w ∈ S ∪ B, term o' w := by
    intro B hB
    set A := S ∪ B
    -- Check if there is some `z ∈ P_T \ X_T` that appears an ODD number of times in `∏_{w ∈ A} term o' w`!
    -- Each `z ∈ P_T \ X_T` appears in `term o' w` for `w = z` (iff `z ∈ A`) and for `w = relayNxt z` (iff `z ∈ D_T \ X_T ∧ relayNxt z ∈ A`).
    by_cases hodd : ∃ z ∈ P_T \ X_T,
        (z ∈ A) ≠ (z ∈ D_T \ X_T ∧ relayNxt G X_T P_T z ∈ A)
    · obtain ⟨z, hz, hne⟩ := hodd
      have hzero : ∑ o' : V → Bool,
          (if ∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false then (1 : ℝ) else 0) *
          ∏ w ∈ A, term o' w = 0 := by
        apply sum_eq_zero_of_equiv_neg (flipAt z)
        intro o'
        have hzNot : z ∉ X_T ∪ (Finset.univ \ P_T) := by
          obtain ⟨hzP, hzX⟩ := Finset.mem_sdiff.mp hz; simp [hzX, hzP]
        have hind : (∀ v ∈ X_T ∪ (Finset.univ \ P_T), flipAt z o' v = false) ↔
            (∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false) := by
          constructor <;> intro h v hv
          · have hvz : v ≠ z := fun e => hzNot (e ▸ hv)
            simpa [flipAt, Function.update_of_ne hvz] using h v hv
          · have hvz : v ≠ z := fun e => hzNot (e ▸ hv)
            simpa [flipAt, Function.update_of_ne hvz] using h v hv
        have hterm_flip : ∀ w ∈ A, term (flipAt z o') w =
            (if w = z then (-1 : ℝ) else 1) *
            (if z ∈ relayIn G X_T P_T w then (-1 : ℝ) else 1) * term o' w := by
          intro w _
          unfold term
          rw [prod_chi_flipAt]
          by_cases hwz : w = z
          · subst hwz; simp [flipAt, chi_not]
          · simp [flipAt, Function.update_of_ne hwz, hwz]
        rw [Finset.prod_congr rfl hterm_flip, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        have h1 : ∏ w ∈ A, (if w = z then (-1 : ℝ) else 1) = if z ∈ A then -1 else 1 := by
          by_cases hzA : z ∈ A
          · rw [if_pos hzA, ← Finset.mul_prod_erase A _ hzA, if_pos rfl,
              Finset.prod_eq_one (fun w hw => if_neg (Finset.ne_of_mem_erase hw)), mul_one]
          · rw [if_neg hzA, Finset.prod_eq_one (fun w hw => if_neg (fun (e : w = z) => hzA (e ▸ hw)))]
        have h2 : ∏ w ∈ A, (if z ∈ relayIn G X_T P_T w then (-1 : ℝ) else 1) =
            if z ∈ D_T \ X_T ∧ relayNxt G X_T P_T z ∈ A then -1 else 1 := by
          by_cases hcond : z ∈ D_T \ X_T ∧ relayNxt G X_T P_T z ∈ A
          · rw [if_pos hcond, ← Finset.mul_prod_erase A _ hcond.2]
            have hmem : z ∈ relayIn G X_T P_T (relayNxt G X_T P_T z) :=
              Finset.mem_filter.mpr ⟨hcond.1, rfl⟩
            rw [if_pos hmem]
            have hrest : ∏ w ∈ A.erase (relayNxt G X_T P_T z),
                (if z ∈ relayIn G X_T P_T w then (-1 : ℝ) else 1) = 1 :=
              Finset.prod_eq_one (fun w hw => if_neg (fun h =>
                Finset.ne_of_mem_erase hw (Finset.mem_filter.mp h).2.symm))
            rw [hrest, mul_one]
          · rw [if_neg hcond]
            apply Finset.prod_eq_one; intro w hw
            rw [if_neg]; intro h
            obtain ⟨hzDX, hnxt⟩ := Finset.mem_filter.mp h
            exact hcond ⟨hzDX, hnxt.symm ▸ hw⟩
        rw [h1, h2]
        have hneg : (if z ∈ A then (-1 : ℝ) else 1) *
            (if z ∈ D_T \ X_T ∧ relayNxt G X_T P_T z ∈ A then (-1 : ℝ) else 1) = -1 := by
          by_cases h1' : z ∈ A <;> by_cases h2' : z ∈ D_T \ X_T ∧ relayNxt G X_T P_T z ∈ A
          · exact absurd (eq_iff_iff.mpr ⟨fun _ => h2', fun _ => h1'⟩) hne
          · rw [if_pos h1', if_neg h2']; ring
          · rw [if_neg h1', if_pos h2']; ring
          · exact absurd (eq_iff_iff.mpr ⟨fun h => absurd h h1', fun h => absurd h h2'⟩) hne
        rw [hneg]
        by_cases hc : ∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false
        · rw [if_pos (hind.mpr hc), if_pos hc]; ring
        · rw [if_neg (fun h => hc (hind.mp h)), if_neg hc]; simp
      rw [hzero]
    · -- No odd `z ∈ P_T \ X_T`: EVERY `o'` matching `false` on `X_T ∪ (univ \ P_T)` gives `∏_{w ∈ A} term o' w = 1`!
      push Not at hodd
      apply Finset.sum_nonneg; intro o' _
      split_ifs with hc
      · rw [one_mul]
        have hpos1 : ∏ w ∈ A, term o' w = 1 := by
          -- Count every variable's exponent: for `v ∈ X_T ∪ (univ \ P_T)`, `chi(o' v) = chi(false) = 1`!
          -- For `v ∈ P_T \ X_T`, `v ∈ A ↔ (v ∈ D_T \ X_T ∧ relayNxt v ∈ A)` so exponent is 0 or 2!
          have hA_sub : A ⊆ D_T := Finset.union_subset hSD
            ((Finset.mem_powerset.mp hB).trans Finset.sdiff_subset)
          have hrew_prod : ∏ w ∈ A, term o' w =
              (∏ w ∈ A, chi (o' w)) * (∏ w ∈ A, ∏ v ∈ relayIn G X_T P_T w, chi (o' v)) :=
            Finset.prod_mul_distrib
          rw [hrew_prod]
          have hpart : ∏ w ∈ A, ∏ v ∈ relayIn G X_T P_T w, chi (o' v) =
              ∏ v ∈ (D_T \ X_T).filter (fun v => relayNxt G X_T P_T v ∈ A), chi (o' v) := by
            rw [← Finset.prod_biUnion]
            · congr 1; ext v
              simp only [Finset.mem_biUnion, relayIn, Finset.mem_filter]
              exact ⟨fun ⟨w, hwA, hvDX, hnxt⟩ => ⟨hvDX, hnxt ▸ hwA⟩,
                fun ⟨hvDX, hnxtA⟩ => ⟨relayNxt G X_T P_T v, hnxtA, hvDX, rfl⟩⟩
            · intro w₁ _ w₂ _ hne
              rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          rw [hpart]
          have hA_split : ∏ w ∈ A, chi (o' w) = ∏ w ∈ A \ X_T, chi (o' w) := by
            rw [← Finset.prod_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := X_T))]
            have hX : ∏ w ∈ A ∩ X_T, chi (o' w) = 1 :=
              Finset.prod_eq_one (fun w hw => by
                rw [hc w (Finset.mem_union_left _ (Finset.mem_inter.mp hw).2)]; rfl)
            have hsd : A \ (A ∩ X_T) = A \ X_T := by ext w; simp
            rw [hX, mul_one, hsd]
          rw [hA_split]
          have hset_eq : A \ X_T = (D_T \ X_T).filter (fun v => relayNxt G X_T P_T v ∈ A) := by
            ext z
            simp only [Finset.mem_sdiff, Finset.mem_filter]
            constructor
            · rintro ⟨hzA, hzX⟩
              have hzP : z ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hD_sub (hA_sub hzA), hzX⟩
              have heq := hodd z hzP
              have hcond : z ∈ D_T \ X_T ∧ relayNxt G X_T P_T z ∈ A := by rwa [← heq]
              exact ⟨Finset.mem_sdiff.mp hcond.1, hcond.2⟩
            · rintro ⟨⟨hzD, hzX⟩, hnxt⟩
              have hzP : z ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hD_sub hzD, hzX⟩
              have heq := hodd z hzP
              refine ⟨?_, hzX⟩
              rw [heq]; exact ⟨Finset.mem_sdiff.mpr ⟨hzD, hzX⟩, hnxt⟩
          rw [hset_eq, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one (fun v _ => chi_mul_self _)
        rw [hpos1]; norm_num
      · simp
  -- Pull constant factor outside the `o'`-sum and apply `Finset.sum_pos'` using `B = D_T \ S`!
  simp_rw [← Finset.mul_sum]
  refine Finset.sum_pos' (fun B hB => mul_nonneg (by positivity) (hchar_sum B hB))
    ⟨D_T \ S, Finset.mem_powerset_self _, mul_pos (by positivity) ?_⟩
  -- For `B = D_T \ S`, `S ∪ B = D_T`, and every `o'` matching `false` on `X_T ∪ (univ \ P_T)` gives `+1`!
  have hSD_union : S ∪ (D_T \ S) = D_T := Finset.union_sdiff_of_subset hSD
  rw [hSD_union]
  have hval_one : ∀ o' : V → Bool, (∀ v ∈ X_T ∪ (Finset.univ \ P_T), o' v = false) →
      ∏ w ∈ D_T, term o' w = 1 := by
    intro o' hc
    rw [Finset.prod_mul_distrib]
    have hpart : ∏ w ∈ D_T, ∏ v ∈ relayIn G X_T P_T w, chi (o' v) =
        ∏ v ∈ D_T \ X_T, chi (o' v) := by
      rw [← Finset.prod_biUnion]
      · congr 1; ext v
        simp only [Finset.mem_biUnion, relayIn, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hvDX, _⟩ => hvDX,
          fun hvDX => ⟨relayNxt G X_T P_T v,
            (relayNxt_spec (Finset.mem_sdiff.mp hvDX).1 (Finset.mem_sdiff.mp hvDX).2).1, hvDX, rfl⟩⟩
      · intro w₁ _ w₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro v h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    have hD_split : ∏ w ∈ D_T, chi (o' w) = ∏ w ∈ D_T \ X_T, chi (o' w) := by
      have hXD : X_T ⊆ D_T := G.subset_ancIn hXP
      rw [← Finset.prod_sdiff hXD]
      have hX : ∏ w ∈ X_T, chi (o' w) = 1 :=
        Finset.prod_eq_one (fun w hw => by rw [hc w (Finset.mem_union_left _ hw)]; rfl)
      rw [hX, mul_one]
    rw [hD_split, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun v _ => chi_mul_self _)
  refine Finset.sum_pos' (fun o' _ => ?_) ⟨fun _ => false, Finset.mem_univ _, ?_⟩
  · split_ifs with hc
    · rw [one_mul, hval_one o' hc]; norm_num
    · simp
  · simp only [forall_const, ↓reduceIte, one_mul, hval_one (fun _ => false) (fun _ _ => rfl)]
    norm_num

end RelayParity

/-! ### Part 4: Semantic and Syntactic ADMG `σ_c = 1` Single-Input Disjunction -/

section MainTheorems

variable {G : SemiMarkovianGraph V U} {S : Finset V}

/-- **Breakthrough Theorem A (Semantic ADMG `σ_c = 1` Single-Input Disjunction):**
On **any** semi-Markovian ADMG `G`, let `S` be a full c-component (`G.IsSingleCComp S`,
`NoCrossLatent G S (univ \ S)`) and `(X_T, P_T)` any target with `X_T ⊆ P_T` and
`S ⊆ G.ancIn P_T X_T`. If every outside c-factor `Q[A]` (`∅ ≠ A ⊆ V \ S`) is identifiable from
`𝒟` (in particular, if TC-derivable from `𝒟`), then:
`PGIdentifiable G 𝒟 X_T (V \ P_T) ↔ ∃ p ∈ 𝒟, S ⊆ V \ p.2 ∧ PGIdentifiable G (insert p (outsideCfactors S)) X_T (V \ P_T)`. -/
theorem admg_sigma_one_disjunction_semantic (hS : G.IsSingleCComp S)
    (hfull : NoCrossLatent G S (Finset.univ \ S))
    {𝒟 : Finset (Finset V × Finset V)}
    (hout : ∀ q ∈ outsideCfactors S, PGIdentifiable G 𝒟 q.1 q.2)
    {X_T P_T : Finset V} (hXP : X_T ⊆ P_T) (hSD : S ⊆ G.ancIn P_T X_T) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔
      ∃ p ∈ 𝒟, S ⊆ Finset.univ \ p.2 ∧
        PGIdentifiable G (insert p (outsideCfactors S)) X_T (Finset.univ \ P_T) := by
  classical
  constructor
  · intro hid
    by_contra hno
    push Not at hno
    -- Index set: `Option {p // p ∈ 𝒟 ∧ S ⊆ Finset.univ \ p.2}`
    -- `none` = `relayParityBlock`, `some ⟨p, hp⟩` = `diffBlock` from witnessing pair for `p`!
    let GoodIn := {p : Finset V × Finset V // p ∈ 𝒟 ∧ S ⊆ Finset.univ \ p.2}
    have hwit : ∀ p : GoodIn, ∃ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
        M₁.IsPositive ∧ M₂.IsPositive ∧
        (∀ q ∈ insert p.val (outsideCfactors S), ∀ o, M₁.QXY q.1 q.2 o = M₂.QXY q.1 q.2 o) ∧
        ∃ o, M₁.QXY X_T (Finset.univ \ P_T) o ≠ M₂.QXY X_T (Finset.univ \ P_T) o := by
      intro p
      have hnot := hno p.val p.2.1 p.2.2
      unfold PGIdentifiable at hnot
      push Not at hnot
      obtain ⟨D, M₁, M₂, h₁, h₂, heq, o, hne⟩ := hnot
      exact ⟨D, M₁, M₂, h₁, h₂, heq, o, hne⟩
    obtain ⟨s₀, hs₀⟩ := hS.1
    let B : Option GoodIn → WeakBlock G S
      | none => relayParityBlock G S X_T P_T
      | some p =>
        let D := (hwit p).choose
        let M₁ := (hwit p).choose_spec.choose
        let M₂ := (hwit p).choose_spec.choose_spec.choose
        let hpos₁ := (hwit p).choose_spec.choose_spec.choose_spec.1
        diffBlock hfull s₀ M₁ M₂ hpos₁
    have hSY : S ⊆ Finset.univ \ (Finset.univ \ P_T) := by
      rw [compl_compl']; exact hSD.trans (G.ancIn_subset _ _)
    apply not_PGIdentifiable_of_weakBlocks B hs₀ hSY none (relayParity_norm X_T P_T) _ _ _ hid
    · -- `hK1`: every `p ∈ 𝒟` and `T ⊆ univ \ p.2`, `T ⊆ S`, `s₀ ∈ T` is killed by some block!
      intro p hp T hTp hTS hs₀T
      by_cases hT : T = S
      · subst hT
        refine ⟨some ⟨p, hp, hTp⟩, fun o => ?_⟩
        -- Use `diffBlock_Phi_eq`!
        let spec := (hwit ⟨p, hp, hTp⟩).choose_spec.choose_spec.choose_spec
        have hphi := diffBlock_Phi_eq hS hfull hs₀ spec.1
          (fun q hq => spec.2.2.1 q (Finset.mem_insert_of_mem hq)) (X := p.1) hTp o
        have hp_eq := spec.2.2.1 p (Finset.mem_insert_self p _) o
        change (diffBlock hfull s₀ _ _ spec.1).Phi T p.1 p.2 o = 0
        rw [hphi, hp_eq, sub_self, mul_zero]
      · exact ⟨none, fun o => relayParity_kill_proper hS X_T P_T hTS hTp ⟨s₀, hs₀T⟩ hT o⟩
    · -- `hK2`: every proper `T ⊊ S` with `s₀ ∈ T` is killed on the target by `none`!
      intro T hTS hs₀T hTne
      exact ⟨none, fun o => relayParity_kill_proper hS X_T P_T hTS (hTS.trans hSY) ⟨s₀, hs₀T⟩ hTne o⟩
    · -- `hN`: every block is nonzero on `(X_T, univ \ P_T)`!
      intro i
      cases i with
      | none => exact relayParity_target_ne hXP hSD
      | some p =>
        let spec := (hwit p).choose_spec.choose_spec.choose_spec
        obtain ⟨o, hne⟩ := spec.2.2.2
        refine ⟨o, ?_⟩
        have hphi := diffBlock_Phi_eq hS hfull hs₀ spec.1
          (fun q hq => spec.2.2.1 q (Finset.mem_insert_of_mem hq)) (X := X_T) hSY o
        change (diffBlock hfull s₀ _ _ spec.1).Phi S X_T (Finset.univ \ P_T) o ≠ 0
        rw [hphi]
        exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
  · rintro ⟨p, hp, _, hpid⟩ D M₁ M₂ h₁ h₂ heq obs
    refine hpid D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact heq q hp o
    · exact hout q hq D M₁ M₂ h₁ h₂ heq o

/-- Helper: if `S ⊆ P` and `BlockPartition G blk` with `univ.biUnion blk = P`, then `S` lies
entirely inside a single block `blk i₀` (because `G.IsSingleCComp S`). -/
lemma singleCComp_subset_one_block {ι : Type} [Fintype ι] {blk : ι → Finset V}
    (hS : G.IsSingleCComp S) (hP : BlockPartition G blk) (hSub : S ⊆ Finset.univ.biUnion blk) :
    ∃ i₀ : ι, S ⊆ blk i₀ := by
  obtain ⟨s₀, hs₀⟩ := hS.1
  obtain ⟨i₀, _, hs₀i⟩ := Finset.mem_biUnion.mp (hSub hs₀)
  refine ⟨i₀, fun s hs => ?_⟩
  have hpath := (G.mem_ccompOf_iff.mp (hS.2 s₀ hs₀ s hs)).2
  have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn S) s₀ z → z ∈ blk i₀ := by
    intro z hp
    induction hp with
    | refl => exact hs₀i
    | @tail a b _ hab ih =>
      rcases hab with ⟨_, hbS, u, hu⟩
      obtain ⟨j, _, hbj⟩ := Finset.mem_biUnion.mp (hSub hbS)
      by_cases hij : i₀ = j
      · exact hij ▸ hbj
      · exfalso
        have hua : G.uHasChild u a := hu.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
        have hub : G.uHasChild u b := hu.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
        exact hP.noLat i₀ j hij u ⟨⟨a, ih, hua⟩, ⟨b, hbj, hub⟩⟩
  exact hlift s hpath

/-- Helper: any atom `(X, P)` with `Disjoint P S` is derivable from `outsideCfactors S`! -/
lemma tcDerivable_of_disjoint_S {𝒟 : Finset (Finset V × Finset V)}
    (hout : ∀ q ∈ outsideCfactors S, TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X P : Finset V} (hdisj : Disjoint P S) : TCDerivable G 𝒟 (X ∩ P) P := by
  by_cases hemp : P.Nonempty
  · have hPsub : P ⊆ Finset.univ \ S := fun w hw =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hw⟩
    have hQ : TCDerivable G 𝒟 P P := by
      have h0 := hout (P, Finset.univ \ P) (mem_outsideCfactors hPsub hemp)
      simpa [compl_compl'] using h0
    exact TCDerivable.r1 Finset.Subset.rfl Finset.inter_subset_right hQ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inter_empty]
    exact TCDerivable.empty ∅

/-- Helper: if `S ⊆ T₀ ⊆ P`, `NoCrossLatent G T₀ (P \ T₀)`, and `[T₀]` is derivable in `𝒟`
(which also derives `outsideCfactors S`), then `(X, P)` is derivable in `𝒟` via a 2-block `r3`! -/
lemma tcDerivable_of_block_with_S {𝒟 : Finset (Finset V × Finset V)}
    (hout : ∀ q ∈ outsideCfactors S, TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X P T₀ : Finset V} (hT₀P : T₀ ⊆ P) (hST₀ : S ⊆ T₀)
    (hlat : NoCrossLatent G T₀ (P \ T₀))
    (hT₀ : TCDerivable G 𝒟 (openIdx G X P T₀) T₀) :
    TCDerivable G 𝒟 X P := by
  have h1 : T₀ ∪ ∅ ∪ (P \ T₀) = P := by
    rw [Finset.union_empty, Finset.union_sdiff_of_subset hT₀P]
  have hdisj : Disjoint T₀ (P \ T₀) := Finset.disjoint_sdiff
  have hdisjS : Disjoint (P \ T₀) S := by
    rw [Finset.disjoint_left]; intro w hw hwS
    exact (Finset.mem_sdiff.mp hw).2 (hST₀ hwS)
  have hrest : TCDerivable G 𝒟 (openIdx G X P (P \ T₀)) (P \ T₀) := by
    have h := tcDerivable_of_disjoint_S hout (X := openIdx G X P (P \ T₀)) hdisjS
    rwa [Finset.inter_eq_left.mpr (openIdx_subset X P (P \ T₀))] at h
  have h0 : TCDerivable G 𝒟 (openIdx G X P ∅) ∅ := by
    have : openIdx G X P ∅ = ∅ := by simp [openIdx]
    rw [this]; exact TCDerivable.empty ∅
  rw [← h1]
  refine TCDerivable.r3 (Finset.disjoint_empty_right T₀) hdisj (Finset.disjoint_empty_left _)
    (fun _ ⟨_, ⟨_, h, _⟩⟩ => absurd h (Finset.notMem_empty _)) hlat
    (fun _ ⟨⟨_, h, _⟩, _⟩ => absurd h (Finset.notMem_empty _)) ?_ ?_ ?_
  · rw [h1, Finset.union_empty]; exact hT₀
  · rw [h1, Finset.empty_union]; exact hrest
  · rw [h1]; exact h0

/-- Core induction for Syntactic ADMG `σ_c = 1` Disjunction. -/
lemma admg_disjunction_TC_core (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (hd : TCDerivable G (𝒟 ∪ outsideCfactors S) X P) :
    S ⊆ G.ancIn P (X ∩ P) →
      ∃ p ∈ 𝒟, TCDerivable G (insert p (outsideCfactors S)) X P := by
  classical
  have hout1 : ∀ p, ∀ q ∈ outsideCfactors S,
      TCDerivable G (insert p (outsideCfactors S)) q.1 (Finset.univ \ q.2) := by
    intro p q hq
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
    exact TCDerivable.input (Finset.mem_insert_of_mem hq) Finset.disjoint_sdiff
  induction hd with
  | @input q hq hdisj =>
    intro hSD
    rcases Finset.mem_union.mp hq with hqD | hqO
    · exact ⟨q, hqD, TCDerivable.input (Finset.mem_insert_self _ _) hdisj⟩
    · exfalso
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hqO
      have hAsub : A ⊆ Finset.univ \ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      obtain ⟨s₀, hs₀⟩ := hS.1
      have hs₀A : s₀ ∈ A := by
        have := G.ancIn_subset (Finset.univ \ (Finset.univ \ A)) _ (hSD hs₀)
        simpa [compl_compl'] using this
      exact (Finset.mem_sdiff.mp (hAsub hs₀A)).2 hs₀
  | empty P =>
    intro hSD
    exfalso
    obtain ⟨s₀, hs₀⟩ := hS.1
    rcases G.mem_ancIn_iff.mp (hSD hs₀) with ⟨y, hy, _, _⟩
    simp at hy
  | canon_down hXP _ ih =>
    intro hSD
    rw [Finset.inter_eq_left.mpr (G.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn] at hSD
    rw [Finset.inter_eq_left.mpr hXP] at ih
    obtain ⟨p, hp, hder⟩ := ih hSD
    exact ⟨p, hp, TCDerivable.canon_down hXP hder⟩
  | canon_up hXP _ ih =>
    intro hSD
    rw [Finset.inter_eq_left.mpr hXP] at hSD
    rw [Finset.inter_eq_left.mpr (G.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn] at ih
    obtain ⟨p, hp, hder⟩ := ih hSD
    exact ⟨p, hp, TCDerivable.canon_up hXP hder⟩
  | r1 hXP hX'X _ ih =>
    intro hSD
    rw [Finset.inter_eq_left.mpr (hX'X.trans hXP)] at hSD
    rw [Finset.inter_eq_left.mpr hXP] at ih
    obtain ⟨p, hp, hder⟩ := ih (hSD.trans (G.ancIn_mono_right _ hX'X))
    exact ⟨p, hp, TCDerivable.r1 hXP hX'X hder⟩
  | @r2 X P C hXP hanc _ ih =>
    intro hSD
    set W := P \ X
    set K := PGIDHorizon.latProjCCompOfSet G W X C
    set B := PartialScope.latProjBlock G W K
    have hK_sub_X : K ⊆ X := by
      have hstep : ∀ A, A ⊆ X → PGIDHorizon.latProjCCompStep G W X A ⊆ X := by
        intro A hA y hy
        simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
        rcases hy with hyA | ⟨hyX, _⟩
        · exact hA hyA
        · exact hyX
      have hiter : ∀ k, (PGIDHorizon.latProjCCompStep G W X)^[k] (C ∩ X) ⊆ X := by
        intro k; induction k with
        | zero => exact Finset.inter_subset_right
        | succ k ihk => rw [Function.iterate_succ_apply']; exact hstep _ ihk
      exact hiter (Fintype.card V)
    have hB_sub_P : B ⊆ P := by
      intro z hz
      simp only [B, PartialScope.latProjBlock, Finset.mem_union, Finset.mem_filter] at hz
      rcases hz with hzK | ⟨hzW, _⟩
      · exact hXP (hK_sub_X hzK)
      · exact (Finset.mem_sdiff.mp hzW).1
    rw [Finset.inter_eq_left.mpr (PGIDHorizon.subset_latProjBlock G W K),
      PGIDHorizon.ancIn_latProjBlock_eq_self] at hSD
    rw [Finset.inter_eq_left.mpr hXP, hanc] at ih
    obtain ⟨p, hp, hder⟩ := ih (hSD.trans hB_sub_P)
    exact ⟨p, hp, TCDerivable.r2 C hXP hanc hder⟩
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihP _ =>
    intro hSD
    have hX2_eq : openIdx G X (S₁ ∪ S₂) S₂ = X ∩ S₂ := openIdx_eq_inter_of_pure_split hdisj h12
    rw [Finset.inter_eq_left.mpr (openIdx_subset X (S₁ ∪ S₂) S₂)] at hSD
    have h1 : G.ancIn S₂ (openIdx G X (S₁ ∪ S₂) S₂) ⊆ G.ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂)) := by
      refine (ancIn_mono_left Finset.subset_union_right).trans (G.ancIn_mono_right _ ?_)
      rw [hX2_eq]; intro z hz
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp hz).2⟩
    obtain ⟨p, hp, hderP⟩ := ihP (hSD.trans h1)
    exact ⟨p, hp, r4_redundant hdisj hlat h12 h21 hderP⟩
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    intro hSD
    set P := A ∪ Mid ∪ L
    have hSP : S ⊆ P := hSD.trans (G.ancIn_subset _ _)
    -- Partition `P` into 3 blocks `A`, `Mid`, `L`: `S` lies entirely in ONE of them!
    let blk3 : Fin 3 → Finset V
      | ⟨0, _⟩ => A
      | ⟨1, _⟩ => Mid
      | ⟨2, _⟩ => L
    have hBP3 : BlockPartition G blk3 :=
      { disj := fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp_all [blk3, Disjoint.symm]
        noLat := fun i j hij u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩ => by
          fin_cases i <;> fin_cases j <;> simp_all [blk3]
          · exact lAM u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
          · exact lAL u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
          · exact lAM u ⟨⟨b, hb, hub⟩, ⟨a, ha, hua⟩⟩
          · exact lML u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
          · exact lAL u ⟨⟨b, hb, hub⟩, ⟨a, ha, hua⟩⟩
          · exact lML u ⟨⟨b, hb, hub⟩, ⟨a, ha, hua⟩⟩ }
    have hu3 : Finset.univ.biUnion blk3 = P := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, Finset.mem_union]
      constructor
      · rintro ⟨i, hi⟩; fin_cases i <;> simp_all [blk3]
      · rintro ((h | h) | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
    -- Helper: if `S ⊆ T₀ ⊆ P`, then `S ⊆ G.ancIn T₀ (openIdx G X P T₀ ∩ T₀)`!
    have hsub_anc : ∀ T₀ ⊆ P, S ⊆ T₀ → S ⊆ G.ancIn T₀ (openIdx G X P T₀ ∩ T₀) := by
      intro T₀ hT0 hST0 s hs
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P T₀)]
      rcases G.mem_ancIn_iff.mp (hSD hs) with ⟨x, hx, _, hpath⟩
      have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
      have hreach : ∀ z, Relation.ReflTransGen (G.dirIn P) z x → z ∈ T₀ →
          z ∈ G.ancIn T₀ (openIdx G X P T₀) := by
        intro z hp
        refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
        · intro hxT0
          exact G.subset_ancIn (openIdx_subset X P T₀)
            (Finset.mem_inter.mpr ⟨hxT0, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩)
        · intro p' q' hpq _ ihz hp'T0
          by_cases hq'T0 : q' ∈ T₀
          · exact G.ancIn_closed hp'T0 (ihz hq'T0) hpq.2.2
          · refine G.subset_ancIn (openIdx_subset X P T₀)
              (Finset.mem_inter.mpr ⟨hp'T0, Finset.mem_union_right _ ?_⟩)
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
      exact hreach s hpath (hST0 hs)
    obtain ⟨i₀, hi₀⟩ := singleCComp_subset_one_block hS hBP3 (hu3.symm ▸ hSP)
    fin_cases i₀
    · -- `S ⊆ A`: `S ⊆ A ∪ Mid`, `Mid ∪ L` and `Mid` are disjoint from `S`!
      have hSAM : S ⊆ A ∪ Mid := hi₀.trans Finset.subset_union_left
      obtain ⟨p, hp, hder1⟩ := ih1 (hsub_anc (A ∪ Mid) Finset.subset_union_left hSAM)
      have hdisjML : Disjoint (Mid ∪ L) S :=
        Disjoint.mono_right hi₀ (Finset.disjoint_union_left.mpr ⟨hAM.symm, hAL.symm⟩)
      have hdisjM : Disjoint Mid S := Disjoint.mono_right hi₀ hAM.symm
      have h2 := tcDerivable_of_disjoint_S (hout1 p) (X := openIdx G X P (Mid ∪ L)) hdisjML
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P (Mid ∪ L))] at h2
      have h3 := tcDerivable_of_disjoint_S (hout1 p) (X := openIdx G X P Mid) hdisjM
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P Mid)] at h3
      exact ⟨p, hp, TCDerivable.r3 hAM hAL hML lAM lAL lML hder1 h2 h3⟩
    · -- `S ⊆ Mid`: use `tcDerivable_of_block_with_S`!
      have hMP : Mid ⊆ P := fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _ hz)
      obtain ⟨p, hp, hder3⟩ := ih3 (hsub_anc Mid hMP hi₀)
      have hlatM : NoCrossLatent G Mid (P \ Mid) := by
        rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
        obtain ⟨hbP, hbM⟩ := Finset.mem_sdiff.mp hb
        rcases Finset.mem_union.mp hbP with hbAM | hbL
        · rcases Finset.mem_union.mp hbAM with hbA | hbM'
          · exact lAM u ⟨⟨b, hbA, hub⟩, ⟨a, ha, hua⟩⟩
          · exact hbM hbM'
        · exact lML u ⟨⟨a, ha, hua⟩, ⟨b, hbL, hub⟩⟩
      exact ⟨p, hp, tcDerivable_of_block_with_S (hout1 p) hMP hi₀ hlatM hder3⟩
    · -- `S ⊆ L`: `S ⊆ Mid ∪ L`, `A ∪ Mid` and `Mid` are disjoint from `S`!
      have hSML : S ⊆ Mid ∪ L := hi₀.trans Finset.subset_union_right
      have hMLP : Mid ∪ L ⊆ P := fun z hz => by
        rcases Finset.mem_union.mp hz with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
        · exact Finset.mem_union_right _ h
      obtain ⟨p, hp, hder2⟩ := ih2 (hsub_anc (Mid ∪ L) hMLP hSML)
      have hdisjAM : Disjoint (A ∪ Mid) S :=
        Disjoint.mono_right hi₀ (Finset.disjoint_union_left.mpr ⟨hAL, hML⟩)
      have hdisjM : Disjoint Mid S := Disjoint.mono_right hi₀ hML
      have h1 := tcDerivable_of_disjoint_S (hout1 p) (X := openIdx G X P (A ∪ Mid)) hdisjAM
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P (A ∪ Mid))] at h1
      have h3 := tcDerivable_of_disjoint_S (hout1 p) (X := openIdx G X P Mid) hdisjM
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P Mid)] at h3
      exact ⟨p, hp, TCDerivable.r3 hAM hAL hML lAM lAL lML h1 hder2 h3⟩
  | @hg ι _ _ blk X 𝒥 hP _ hpath ih =>
    intro hSD
    set P := Finset.univ.biUnion blk
    have hSP : S ⊆ P := hSD.trans (G.ancIn_subset _ _)
    obtain ⟨i₀, hi₀⟩ := singleCComp_subset_one_block hS hP hSP
    obtain ⟨J₀, hJ₀, hi₀J₀⟩ := exists_move_mem_of_flip_path hpath (i₀ := i₀) (by decide)
    set T₀ := J₀.biUnion blk
    have hT₀P : T₀ ⊆ P := Finset.biUnion_subset_biUnion_of_subset_left blk (Finset.subset_univ J₀)
    have hST₀ : S ⊆ T₀ := hi₀.trans (Finset.subset_biUnion_of_mem blk hi₀J₀)
    have hSanc : S ⊆ G.ancIn T₀ (openIdx G X P T₀ ∩ T₀) := by
      intro s hs
      rw [Finset.inter_eq_left.mpr (openIdx_subset X P T₀)]
      rcases G.mem_ancIn_iff.mp (hSD hs) with ⟨x, hx, _, hpath'⟩
      have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
      have hreach : ∀ z, Relation.ReflTransGen (G.dirIn P) z x → z ∈ T₀ →
          z ∈ G.ancIn T₀ (openIdx G X P T₀) := by
        intro z hp
        refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
        · intro hxT0
          exact G.subset_ancIn (openIdx_subset X P T₀)
            (Finset.mem_inter.mpr ⟨hxT0, Finset.mem_union_left _ (Finset.mem_inter.mp hxXP).1⟩)
        · intro p' q' hpq _ ihz hp'T0
          by_cases hq'T0 : q' ∈ T₀
          · exact G.ancIn_closed hp'T0 (ihz hq'T0) hpq.2.2
          · refine G.subset_ancIn (openIdx_subset X P T₀)
              (Finset.mem_inter.mpr ⟨hp'T0, Finset.mem_union_right _ ?_⟩)
            simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨q', ⟨hpq.2.1, hq'T0⟩, hpq.2.2⟩
      exact hreach s hpath' (hST₀ hs)
    obtain ⟨p, hp, hderT₀⟩ := ih J₀ hJ₀ hSanc
    have hlatT₀ : NoCrossLatent G T₀ (P \ T₀) := by
      rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      obtain ⟨i, hiJ, hai⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨hbP, hbNot⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨j, _, hbj⟩ := Finset.mem_biUnion.mp hbP
      have hij : i ≠ j := fun e => hbNot (Finset.mem_biUnion.mpr ⟨j, e ▸ hiJ, hbj⟩)
      exact hP.noLat i j hij u ⟨⟨a, hai, hua⟩, ⟨b, hbj, hub⟩⟩
    exact ⟨p, hp, tcDerivable_of_block_with_S (hout1 p) hT₀P hST₀ hlatT₀ hderT₀⟩

/-- **Breakthrough Theorem A (Syntactic ADMG `σ_c = 1` Single-Input Disjunction):** -/
theorem admg_sigma_one_disjunction_TC (hS : G.IsSingleCComp S)
    {𝒟 : Finset (Finset V × Finset V)}
    (hout : ∀ q ∈ outsideCfactors S, TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X_T P_T : Finset V} (hXP : X_T ⊆ P_T) (hSD : S ⊆ G.ancIn P_T X_T) :
    TCDerivable G 𝒟 X_T P_T ↔
      ∃ p ∈ 𝒟, TCDerivable G (insert p (outsideCfactors S)) X_T P_T := by
  constructor
  · intro hd
    have hSD' : S ⊆ G.ancIn P_T (X_T ∩ P_T) := by rwa [Finset.inter_eq_left.mpr hXP]
    exact admg_disjunction_TC_core hS (TCDerivable.mono Finset.subset_union_left hd) hSD'
  · rintro ⟨p, hp, h⟩
    refine TCDerivable.cut (fun q hq hdisj => ?_) h
    rcases Finset.mem_insert.mp hq with rfl | hqO
    · exact TCDerivable.input hp hdisj
    · exact hout q hqO

end MainTheorems

end TCADMGDisjunction
end Causality
