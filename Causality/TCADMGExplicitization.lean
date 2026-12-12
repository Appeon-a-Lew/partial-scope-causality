import Causality.TCSigmaOneCompleteAllDAGs
import Causality.TCADMGDisjunction

/-!
# External-Latent Explicitization (`G ↦ G_ex ↦ G_ex_DAG`) for ADMG `σ_c = 1` Completeness

Let `G` be **any** semi-Markovian ADMG on `(V, U)` and `S ⊆ V` a full c-component
(`NoCrossLatent G S (Finset.univ \ S)`). Partition `U` into internal latents `UIn G S` (both
children in `S`) and external latents `UOut G S` (both children in `V \ S`).

Explicitizing every `u ∈ UOut G S` as an observed root vertex `Sum.inr u` with directed edges
`Sum.inr u → Sum.inl (G.uChild₁ u)` and `Sum.inr u → Sum.inl (G.uChild₂ u)` produces:
- `G_ex G S` on `(VStar G S, UIn G S)` (Markovian outside `liftX G S S`!),
- `G_ex_DAG G S` on `(VStar G S, Empty)` (purely Markovian skeleton).

## Main results
1. **`PGIdentifiable_G_ex_of_G`**: Single-input `PGIdentifiable` on `G` with `outsideCfactors S`
   implies single-input `PGIdentifiable` on `G_ex G S` with `cptInputs (liftX G S S)`.
2. **`SingleDerivesSet_G_ex_DAG_to_TCDerivable_G`**: Any set-seeded `SingleDerivesSet` derivation
   on the Markovian DAG `G_ex_DAG G S` projects back to a valid `TCDerivable` proof on `G`
   (automatically verifying `NoCrossLatent` at every R4 and final R3 step!).
3. **`admg_sigma_one_complete_singleton_S`**: Immediate corollary — **full `σ_c = 1` completeness
   on ALL semi-Markovian ADMGs with a singleton free c-component `S = {v}` and arbitrary external
   bidirected edges** (reducing directly to `TCSigmaOneCompleteAllDAGs.singleInput_sigmaOne_complete`)!
-/

open scoped BigOperators

namespace Causality
namespace TCADMGExplicitization

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCSigmaOneCompleteAllDAGs
open TCADMGDisjunction

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: External-Latent Explicitization `G_ex` and `G_ex_DAG` -/

section ExplicitGraph

/-- Internal bidirected edges (both children in `S`). -/
abbrev UIn (G : SemiMarkovianGraph V U) (S : Finset V) :=
  {u : U // G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S}

/-- External bidirected edges (both children outside `S`). -/
abbrev UOut (G : SemiMarkovianGraph V U) (S : Finset V) :=
  {u : U // G.uChild₁ u ∉ S ∧ G.uChild₂ u ∉ S}

/-- Extended vertex set `V ⊕ UOut G S`. -/
abbrev VStar (G : SemiMarkovianGraph V U) (S : Finset V) := V ⊕ UOut G S

lemma u_in_or_out {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S)) (u : U) :
    (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S) ∨ (G.uChild₁ u ∉ S ∧ G.uChild₂ u ∉ S) := by
  by_cases h1 : G.uChild₁ u ∈ S <;> by_cases h2 : G.uChild₂ u ∈ S
  · exact Or.inl ⟨h1, h2⟩
  · exfalso; exact hNoLat u ⟨⟨G.uChild₁ u, h1, Or.inl rfl⟩,
      ⟨G.uChild₂ u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩, Or.inr rfl⟩⟩
  · exfalso; exact hNoLat u ⟨⟨G.uChild₂ u, h2, Or.inr rfl⟩,
      ⟨G.uChild₁ u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, Or.inl rfl⟩⟩
  · exact Or.inr ⟨h1, h2⟩

/-- Directed edge relation on `VStar G S`: original `G.dir` on `V`, plus `inr u → inl (uChild_i u)`. -/
def dirEx (G : SemiMarkovianGraph V U) (S : Finset V) : VStar G S → VStar G S → Prop
  | Sum.inl a, Sum.inl b => G.dir a b
  | Sum.inr u, Sum.inl b => G.uHasChild u.val b
  | _, Sum.inr _ => False

instance decDirEx (G : SemiMarkovianGraph V U) (S : Finset V) : DecidableRel (dirEx G S) := by
  intro x y
  cases x <;> cases y <;> unfold dirEx <;> infer_instance

private lemma transGen_dirEx_inl {G : SemiMarkovianGraph V U} {S : Finset V}
    {a : V} {y : VStar G S} (hp : Relation.TransGen (dirEx G S) (Sum.inl a) y) :
    ∃ b : V, y = Sum.inl b ∧ Relation.TransGen G.dir a b := by
  induction hp with
  | @single z h =>
    cases z with
    | inl b => exact ⟨b, rfl, Relation.TransGen.single h⟩
    | inr u => cases h
  | @tail b c _ hbc ih =>
    rcases ih with ⟨b', rfl, hab⟩
    cases c with
    | inl c' => exact ⟨c', rfl, Relation.TransGen.tail hab hbc⟩
    | inr u => cases hbc

private lemma dirEx_acyclic (G : SemiMarkovianGraph V U) (S : Finset V) :
    ∀ x : VStar G S, ¬ Relation.TransGen (dirEx G S) x x := by
  intro x hp
  cases x with
  | inl a =>
    obtain ⟨b, hb, hab⟩ := transGen_dirEx_inl hp
    cases hb
    exact G.acyclic a hab
  | inr u =>
    cases hp with
    | single h => exact h
    | @tail c _ _ h => cases c <;> exact h

/-- Explicitized ADMG `G_ex G S`: external latents `UOut` become observed root vertices;
internal latents `UIn` remain bidirected edges inside `liftX S`. -/
def G_ex (G : SemiMarkovianGraph V U) (S : Finset V) : SemiMarkovianGraph (VStar G S) (UIn G S) where
  dir := dirEx G S
  decDir := decDirEx G S
  uChild₁ u := Sum.inl (G.uChild₁ u.val)
  uChild₂ u := Sum.inl (G.uChild₂ u.val)
  uChild_ne u h := G.uChild_ne u.val (Sum.inl.inj h)
  acyclic := dirEx_acyclic G S

/-- Purely Markovian DAG skeleton `G_ex_DAG G S` (forgetting internal latents `UIn`). -/
def G_ex_DAG (G : SemiMarkovianGraph V U) (S : Finset V) : SemiMarkovianGraph (VStar G S) Empty where
  dir := dirEx G S
  decDir := decDirEx G S
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u
  acyclic := dirEx_acyclic G S

/-- Lift an observed set `X ⊆ V` into `VStar G S`. -/
def liftX (G : SemiMarkovianGraph V U) (S : Finset V) (X : Finset V) : Finset (VStar G S) :=
  X.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Lift a scope `P ⊆ V` into `VStar G S` by adjoining all external latents touching `P`. -/
def liftP (G : SemiMarkovianGraph V U) (S : Finset V) (P : Finset V) : Finset (VStar G S) :=
  liftX G S P ∪
  (Finset.univ.filter (fun u : UOut G S => G.uChild₁ u.val ∈ P ∨ G.uChild₂ u.val ∈ P)).map
    ⟨Sum.inr, Sum.inr_injective⟩

lemma mem_liftX_inl {G : SemiMarkovianGraph V U} {S X : Finset V} {v : V} :
    Sum.inl v ∈ liftX G S X ↔ v ∈ X := by
  simp [liftX]

lemma not_mem_liftX_inr {G : SemiMarkovianGraph V U} {S X : Finset V} {u : UOut G S} :
    Sum.inr u ∉ liftX G S X := by
  simp [liftX]

lemma mem_liftP_inl {G : SemiMarkovianGraph V U} {S P : Finset V} {v : V} :
    Sum.inl v ∈ liftP G S P ↔ v ∈ P := by
  simp [liftP, liftX]

lemma mem_liftP_inr {G : SemiMarkovianGraph V U} {S P : Finset V} {u : UOut G S} :
    Sum.inr u ∈ liftP G S P ↔ G.uChild₁ u.val ∈ P ∨ G.uChild₂ u.val ∈ P := by
  simp [liftP, liftX]

lemma liftX_subset_liftP {G : SemiMarkovianGraph V U} {S X P : Finset V} (h : X ⊆ P) :
    liftX G S X ⊆ liftP G S P := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨v, hv, rfl⟩
  exact mem_liftP_inl.mpr (h hv)

lemma liftP_univ (G : SemiMarkovianGraph V U) (S : Finset V) :
    liftP G S Finset.univ = Finset.univ := by
  ext x; cases x with
  | inl v => simp [mem_liftP_inl]
  | inr u => simp [mem_liftP_inr]

end ExplicitGraph

/-! ### Part 2: Semantic Projection `CausalModel (G_ex G S) D → CausalModel G (projDom D)` -/

section SemanticBridge

/-- Observed domain on `V` obtained by restricting `D : ObsDomain (VStar G S)` to `Sum.inl`. -/
def projDom {G : SemiMarkovianGraph V U} {S : Finset V} (D : ObsDomain (VStar G S)) :
    ObsDomain V where
  Dom v := D.Dom (Sum.inl v)
  fin v := D.fin (Sum.inl v)
  dec v := D.dec (Sum.inl v)
  nonempty v := D.nonempty (Sum.inl v)

/-- Latent domain on `U` obtained from `M : CausalModel (G_ex G S) D`:
`M.DomU ⟨u, h⟩` for `u ∈ UIn G S`, and `D.Dom (Sum.inr ⟨u, h'⟩)` for `u ∈ UOut G S`. -/
def projDomU {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D) (u : U) : Type :=
  if h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then M.DomU ⟨u, h⟩
  else D.Dom (Sum.inr ⟨u, (u_in_or_out hNoLat u).resolve_left h⟩)

private instance projDomU_fintype {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D) (u : U) :
    Fintype (projDomU hNoLat M u) := by
  unfold projDomU; split_ifs <;> infer_instance

private instance projDomU_decEq {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D) (u : U) :
    DecidableEq (projDomU hNoLat M u) := by
  unfold projDomU; split_ifs <;> infer_instance

/-- Combine `(o : ObsAssign (projDom D))` and `(l : ∀ u, projDomU hNoLat M u)` into `ObsAssign D`. -/
def combObsEx {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} {M : CausalModel (G_ex G S) D}
    (o : ObsAssign (projDom D)) (l : ∀ u : U, projDomU hNoLat M u) : ObsAssign D
  | Sum.inl v => o v
  | Sum.inr u =>
    have hnot : ¬ (G.uChild₁ u.val ∈ S ∧ G.uChild₂ u.val ∈ S) := fun h => u.2.1 h.1
    cast (by simp [projDomU, hnot]) (l u.val)

/-- Restrict `(l : ∀ u, projDomU hNoLat M u)` to internal latents `UIn G S`. -/
def combLatEx {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} {M : CausalModel (G_ex G S) D}
    (l : ∀ u : U, projDomU hNoLat M u) : ∀ u : UIn G S, M.DomU u :=
  fun u => cast (by simp [projDomU, u.2]) (l u.val)

/-- Default observation on `VStar G S` used when evaluating root CPT `M.pV (Sum.inr u)`. -/
private noncomputable def arbObs {G : SemiMarkovianGraph V U} {S : Finset V}
    (D : ObsDomain (VStar G S)) : ObsAssign D :=
  fun x => Classical.arbitrary (D.Dom x)

private noncomputable def arbLat {G : SemiMarkovianGraph V U} {S : Finset V}
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D) :
    ∀ u : UIn G S, M.DomU u :=
  fun u => Classical.arbitrary (M.DomU u)

private lemma pV_inr_eq {G : SemiMarkovianGraph V U} {S : Finset V}
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D)
    (u : UOut G S) (o₁ o₂ : ObsAssign D) (l₁ l₂ : ∀ w : UIn G S, M.DomU w)
    (h : o₁ (Sum.inr u) = o₂ (Sum.inr u)) :
    M.pV (Sum.inr u) o₁ l₁ = M.pV (Sum.inr u) o₂ l₂ := by
  refine M.pV_local (Sum.inr u) o₁ o₂ l₁ l₂ h ?_ ?_
  · intro w hw; cases w <;> cases hw
  · intro w hw
    rcases hw with hw | hw <;> cases hw

/-- Project any `CausalModel (G_ex G S) D` to `CausalModel G (projDom D)`. -/
noncomputable def projModel {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D) :
    CausalModel G (projDom D) where
  DomU := projDomU hNoLat M
  finU u := projDomU_fintype hNoLat M u
  decU u := projDomU_decEq hNoLat M u
  nonemptyU u := by
    unfold projDomU; split_ifs with h
    · exact M.nonemptyU ⟨u, h⟩
    · exact D.nonempty _
  pU u l :=
    if h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then
      M.pU ⟨u, h⟩ (cast (by simp [projDomU, h]) l)
    else
      let uOut : UOut G S := ⟨u, (u_in_or_out hNoLat u).resolve_left h⟩
      M.pV (Sum.inr uOut)
        (Function.update (arbObs D) (Sum.inr uOut) (cast (by simp [projDomU, h, uOut]) l))
        (arbLat M)
  pU_nonneg u l := by
    by_cases h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S
    · simp only [h, ↓reduceDIte]; exact M.pU_nonneg ⟨u, h⟩ _
    · simp only [h, ↓reduceDIte]; exact M.pV_nonneg _ _ _
  pU_sum_one u := by
    by_cases h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S
    · let e : projDomU hNoLat M u ≃ M.DomU ⟨u, h⟩ := Equiv.cast (by simp [projDomU, h])
      have hterm : ∀ l : projDomU hNoLat M u,
          (if h' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then M.pU ⟨u, h'⟩ (cast (by simp [projDomU, h']) l)
           else M.pV (Sum.inr ⟨u, (u_in_or_out hNoLat u).resolve_left h'⟩)
             (Function.update (arbObs D) (Sum.inr ⟨u, (u_in_or_out hNoLat u).resolve_left h'⟩)
               (cast (by simp [projDomU, h']) l)) (arbLat M)) = M.pU ⟨u, h⟩ (e l) := fun l => by
        simp [h, e]
      simp_rw [hterm]
      rw [Equiv.sum_comp e (M.pU ⟨u, h⟩)]
      exact M.pU_sum_one ⟨u, h⟩
    · let uOut : UOut G S := ⟨u, (u_in_or_out hNoLat u).resolve_left h⟩
      let e : projDomU hNoLat M u ≃ D.Dom (Sum.inr uOut) := Equiv.cast (by simp [projDomU, h, uOut])
      have hterm : ∀ l : projDomU hNoLat M u,
          (if h' : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then M.pU ⟨u, h'⟩ (cast (by simp [projDomU, h']) l)
           else M.pV (Sum.inr ⟨u, (u_in_or_out hNoLat u).resolve_left h'⟩)
             (Function.update (arbObs D) (Sum.inr ⟨u, (u_in_or_out hNoLat u).resolve_left h'⟩)
               (cast (by simp [projDomU, h']) l)) (arbLat M)) =
          M.pV (Sum.inr uOut) (Function.update (arbObs D) (Sum.inr uOut) (e l)) (arbLat M) := fun l => by
        simp [h, e, uOut]
      simp_rw [hterm]
      rw [Equiv.sum_comp e (fun x => M.pV (Sum.inr uOut) (Function.update (arbObs D) (Sum.inr uOut) x) (arbLat M))]
      exact M.pV_sum_one (Sum.inr uOut) (arbObs D) (arbLat M)
  pV v o l := M.pV (Sum.inl v) (combObsEx hNoLat o l) (combLatEx hNoLat l)
  pV_nonneg v o l := M.pV_nonneg _ _ _
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    refine M.pV_local (Sum.inl v) _ _ _ _ hv ?_ ?_
    · intro w hw
      cases w with
      | inl p => exact hdir p hw
      | inr u =>
        dsimp only [combObsEx]
        exact congrArg (cast _) (hlat u.val hw)
    · intro u hu
      dsimp only [combLatEx]
      have hu' : G.uHasChild u.val v := by
        rcases hu with hu | hu
        · exact Or.inl (Sum.inl.inj hu)
        · exact Or.inr (Sum.inl.inj hu)
      exact congrArg (cast _) (hlat u.val hu')
  pV_sum_one v o l := by
    have hupd : ∀ x : (projDom D).Dom v,
        combObsEx hNoLat (Function.update o v x) l =
        Function.update (combObsEx hNoLat o l) (Sum.inl v) x := by
      intro x; funext w; cases w with
      | inl w' =>
        by_cases hw : w' = v
        · subst hw; simp [combObsEx, Function.update]; rfl
        · have hne : (Sum.inl w' : VStar G S) ≠ Sum.inl v := fun h => hw (Sum.inl.inj h)
          simp [combObsEx, Function.update, hw, hne]; rfl
      | inr u => simp [combObsEx, Function.update]
    simp_rw [hupd]
    exact M.pV_sum_one (Sum.inl v) (combObsEx hNoLat o l) (combLatEx hNoLat l)

/-- Split `∀ u : U, projDomU hNoLat M u` into `(∀ u : UIn G S, M.DomU u) × (∀ u : UOut G S, D.Dom (Sum.inr u))`. -/
private def splitProjLat {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D) :
    (∀ u : U, projDomU hNoLat M u) ≃
      (∀ u : UIn G S, M.DomU u) × (∀ u : UOut G S, D.Dom (Sum.inr u)) where
  toFun l :=
    (combLatEx hNoLat l,
     fun u =>
       have hnot : ¬ (G.uChild₁ u.val ∈ S ∧ G.uChild₂ u.val ∈ S) := fun h => u.2.1 h.1
       cast (by simp [projDomU, hnot]) (l u.val))
  invFun p u :=
    if h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S then
      cast (by simp [projDomU, h]) (p.1 ⟨u, h⟩)
    else
      cast (by simp [projDomU, h]) (p.2 ⟨u, (u_in_or_out hNoLat u).resolve_left h⟩)
  left_inv l := by
    funext u; by_cases h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S
    · simp [h, combLatEx, cast_cast]
    · simp [h, cast_cast]
  right_inv p := by
    rcases p with ⟨lIn, lOut⟩
    refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
    · simp [combLatEx, u.2, cast_cast]
    · have hnot : ¬ (G.uChild₁ u.val ∈ S ∧ G.uChild₂ u.val ∈ S) := fun h => u.2.1 h.1
      simp [hnot, cast_cast]

/-- Exact query equivalence between `projModel hNoLat M` on `G` and `M` on `G_ex G S`! -/
theorem projModel_QXY {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} (M : CausalModel (G_ex G S) D)
    {X P : Finset V} (hXP : X ⊆ P) (obs : ObsAssign D) :
    (projModel hNoLat M).QXY X (Finset.univ \ P) (fun v => obs (Sum.inl v)) =
      M.QXY (liftX G S X) (Finset.univ \ liftP G S P) obs := by
  -- Partition `UOut G S` into `U_P` (touching `P`) and `U_notP` (not touching `P`).
  let U_P : Finset (UOut G S) := Finset.univ.filter (fun u => G.uChild₁ u.val ∈ P ∨ G.uChild₂ u.val ∈ P)
  let U_notP : Finset (UOut G S) := Finset.univ \ U_P
  -- First rewrite LHS using `splitProjLat`, factoring out `∏ u ∈ U_notP, pV (inr u)` (which sums to 1)!
  have hPU_split : ∀ l : ∀ u : U, projDomU hNoLat M u,
      (∏ u : U, (projModel hNoLat M).pU u (l u)) =
      (∏ u : UIn G S, M.pU u ((splitProjLat hNoLat M l).1 u)) *
      (∏ u : UOut G S, M.pV (Sum.inr u)
        (combObsEx hNoLat (fun v => obs (Sum.inl v)) l) (arbLat M)) := by
    intro l
    let U_inF : Finset U := Finset.univ.filter (fun u => G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    rw [← Finset.prod_sdiff (Finset.subset_univ U_inF), mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, rfl⟩)
        (fun u hu => ?_)
      have h : G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S := (Finset.mem_filter.mp hu).2
      simp only [projModel, h, ↓reduceDIte, splitProjLat, Equiv.coe_fn_mk, combLatEx]; rfl
    · refine Finset.prod_bij
        (fun u hu => ⟨u, (u_in_or_out hNoLat u).resolve_left (fun h =>
          (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun u _ => ⟨u.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          u.2.1 (Finset.mem_filter.mp h).2.1⟩, rfl⟩)
        (fun u hu => ?_)
      have hnot : ¬ (G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S) := fun h =>
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [projModel, hnot, ↓reduceDIte]
      refine pV_inr_eq M _ _ _ _ _ ?_
      simp [combObsEx]
  -- Split `o_out : ∀ u : UOut G S, D.Dom (Sum.inr u)` into `o_P` on `U_P` and `o_notP` on `U_notP`!
  let splitOut : (∀ u : UOut G S, D.Dom (Sum.inr u)) ≃
      (∀ u : U_P, D.Dom (Sum.inr u.val)) × (∀ u : U_notP, D.Dom (Sum.inr u.val)) :=
    { toFun := fun f => (fun u => f u.val, fun u => f u.val)
      invFun := fun p u =>
        if h : u ∈ U_P then p.1 ⟨u, h⟩
        else p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun f => by funext u; by_cases h : u ∈ U_P <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
        · simp [u.2]
        · have hnot : u.val ∉ U_P := (Finset.mem_sdiff.mp u.2).2
          simp [hnot] }
  -- Helper: assemble `ObsAssign D` from `oV : ObsAssign (projDom D)` and `oP : ∀ u : U_P, D.Dom (Sum.inr u.val)`
  -- (fixing `U_notP` to `obs`).
  let mkObsP : ObsAssign (projDom D) → (∀ u : U_P, D.Dom (Sum.inr u.val)) → ObsAssign D :=
    fun oV oP x => match x with
      | Sum.inl v => oV v
      | Sum.inr u => if h : u ∈ U_P then oP ⟨u, h⟩ else obs (Sum.inr u)
  -- Check agreement predicate for RHS!
  have hAg_iff : ∀ o' : ObsAssign D,
      AgreeOn (liftX G S X ∪ (Finset.univ \ liftP G S P)) o' obs ↔
        AgreeOn (D := projDom D) (X ∪ (Finset.univ \ P)) (fun v => o' (Sum.inl v))
          (fun v => obs (Sum.inl v)) ∧
        ∀ u ∈ U_notP, o' (Sum.inr u) = obs (Sum.inr u) := by
    intro o'; constructor
    · intro h
      refine ⟨fun v hv => ?_, fun u hu => ?_⟩
      · apply h (Sum.inl v)
        rcases Finset.mem_union.mp hv with hvX | hvNotP
        · exact Finset.mem_union_left _ (mem_liftX_inl.mpr hvX)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hp => (Finset.mem_sdiff.mp hvNotP).2 (mem_liftP_inl.mp hp)⟩)
      · apply h (Sum.inr u)
        refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => ?_⟩)
        exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_liftP_inr.mp hp⟩)
    · rintro ⟨hV, hU⟩ x hx
      cases x with
      | inl v =>
        apply hV v
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ (mem_liftX_inl.mp h1)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            fun hp => (Finset.mem_sdiff.mp h2).2 (mem_liftP_inl.mpr hp)⟩)
      | inr u =>
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact absurd h1 not_mem_liftX_inr
        · apply hU u
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huP => ?_⟩
          exact (Finset.mem_sdiff.mp h2).2 (mem_liftP_inr.mpr (Finset.mem_filter.mp huP).2)
  -- Product on `liftP G S P` splits into `∏ v ∈ P, pV (inl v)` times `∏ u ∈ U_P, pV (inr u)`!
  have hprod_liftP : ∀ (o' : ObsAssign D) (lIn : ∀ u : UIn G S, M.DomU u),
      ∏ x ∈ liftP G S P, M.pV x o' lIn =
      (∏ v ∈ P, M.pV (Sum.inl v) o' lIn) * (∏ u ∈ U_P, M.pV (Sum.inr u) o' lIn) := by
    intro o' lIn
    unfold liftP
    have hdisj : Disjoint (liftX G S P) (U_P.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨v, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨u, _, hu⟩
      cases hu
    rw [Finset.prod_union hdisj, liftX, Finset.prod_map, Finset.prod_map]; rfl
  letI : DecidablePred (fun oV : ObsAssign (projDom D) =>
      AgreeOn (X ∪ (Finset.univ \ P)) oV (fun v => obs (Sum.inl v))) :=
    fun oV => instDecidableAgreeOn (D := projDom D) _ _ _
  -- Now evaluate LHS and RHS to the EXACT same triple sum over `(oV, oP, lIn)`!
  have hLHS : (projModel hNoLat M).QXY X (Finset.univ \ P) (fun v => obs (Sum.inl v)) =
      ∑ oV ∈ Finset.univ.filter (fun oV => AgreeOn (X ∪ (Finset.univ \ P)) oV (fun v => obs (Sum.inl v))),
        ∑ oP : ∀ u : U_P, D.Dom (Sum.inr u.val),
          ∑ lIn : ∀ u : UIn G S, M.DomU u,
            ((∏ v ∈ P, M.pV (Sum.inl v) (mkObsP oV oP) lIn) *
             (∏ u ∈ U_P, M.pV (Sum.inr u) (mkObsP oV oP) lIn)) *
            (∏ u : UIn G S, M.pU u (lIn u)) := by
    unfold CausalModel.QXY CausalModel.Q
    rw [compl_compl'']
    apply Finset.sum_congr rfl; intro oV _
    change ∑ l : ∀ u : U, projDomU hNoLat M u,
      (∏ v ∈ P, (projModel hNoLat M).pV v oV l) * (∏ u : U, (projModel hNoLat M).pU u (l u)) = _
    simp_rw [hPU_split]
    rw [← Equiv.sum_comp (splitProjLat hNoLat M).symm, Fintype.sum_prod_type_right]
    rw [← Equiv.sum_comp splitOut.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro oP _
    -- Inside `∑ oNotP`, `pV (inl v)` and `pV (inr u)` for `u ∈ U_P` DO NOT depend on `oNotP`!
    have hterm_split : ∀ (oNotP : ∀ u : U_notP, D.Dom (Sum.inr u.val)) (lIn : ∀ u : UIn G S, M.DomU u),
        let l := (splitProjLat hNoLat M).symm (lIn, splitOut.symm (oP, oNotP))
        (∏ v ∈ P, (projModel hNoLat M).pV v oV l) *
          ((∏ u : UIn G S, M.pU u ((splitProjLat hNoLat M l).1 u)) *
           (∏ u : UOut G S, M.pV (Sum.inr u) (combObsEx hNoLat (fun v => obs (Sum.inl v)) l) (arbLat M))) =
        (((∏ v ∈ P, M.pV (Sum.inl v) (mkObsP oV oP) lIn) *
          (∏ u ∈ U_P, M.pV (Sum.inr u) (mkObsP oV oP) lIn)) *
          (∏ u : UIn G S, M.pU u (lIn u))) *
        (∏ u : U_notP, M.pV (Sum.inr u.val) (Function.update (arbObs D) (Sum.inr u.val) (oNotP u)) (arbLat M)) := by
      intro oNotP lIn l
      have hlat_eq : (splitProjLat hNoLat M l).1 = lIn := by
        simp [l, Equiv.apply_symm_apply]
      have hcombL : combLatEx hNoLat l = lIn := hlat_eq
      have hcombO_inr : ∀ u : UOut G S,
          combObsEx hNoLat oV l (Sum.inr u) = splitOut.symm (oP, oNotP) u := by
        intro u
        have h2 := congrFun (congrArg Prod.snd ((splitProjLat hNoLat M).apply_symm_apply (lIn, splitOut.symm (oP, oNotP)))) u
        simpa [splitProjLat, combObsEx, l] using h2
      have hcombO_obs_inr : ∀ u : UOut G S,
          combObsEx hNoLat (fun v => obs (Sum.inl v)) l (Sum.inr u) = splitOut.symm (oP, oNotP) u := by
        intro u
        have h2 := congrFun (congrArg Prod.snd ((splitProjLat hNoLat M).apply_symm_apply (lIn, splitOut.symm (oP, oNotP)))) u
        simpa [splitProjLat, combObsEx, l] using h2
      have hPV_eq : ∏ v ∈ P, (projModel hNoLat M).pV v oV l =
          ∏ v ∈ P, M.pV (Sum.inl v) (mkObsP oV oP) lIn := by
        apply Finset.prod_congr rfl; intro v hv
        dsimp only [projModel]
        rw [hcombL]
        refine M.pV_local (Sum.inl v) _ _ lIn lIn rfl ?_ (fun _ _ => rfl)
        intro w hw
        cases w with
        | inl p => rfl
        | inr u =>
          have huP : u ∈ U_P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases hw with h1 | h2
            · exact Or.inl (h1 ▸ hv)
            · exact Or.inr (h2 ▸ hv)⟩
          rw [hcombO_inr u]
          simp [splitOut, mkObsP, huP]
      have hUOut_split : ∏ u : UOut G S, M.pV (Sum.inr u) (combObsEx hNoLat (fun v => obs (Sum.inl v)) l) (arbLat M) =
          (∏ u ∈ U_P, M.pV (Sum.inr u) (mkObsP oV oP) lIn) *
          (∏ u : U_notP, M.pV (Sum.inr u.val) (Function.update (arbObs D) (Sum.inr u.val) (oNotP u)) (arbLat M)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ U_P), mul_comm]
        refine congrArg₂ (· * ·) ?_ ?_
        · apply Finset.prod_congr rfl; intro u huP
          refine pV_inr_eq M u _ _ _ _ ?_
          rw [hcombO_obs_inr u]; simp [splitOut, mkObsP, huP]
        · rw [← Finset.prod_coe_sort U_notP]
          apply Finset.prod_congr rfl; intro u _
          have huNotP : u.val ∉ U_P := (Finset.mem_sdiff.mp u.2).2
          refine pV_inr_eq M u.val _ _ _ _ ?_
          rw [hcombO_obs_inr u.val]; simp [splitOut, huNotP]
      rw [hPV_eq, hlat_eq, hUOut_split]; ring
    simp_rw [hterm_split, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsumNotP : ∑ oNotP : ∀ u : U_notP, D.Dom (Sum.inr u.val),
        ∏ u : U_notP, M.pV (Sum.inr u.val) (Function.update (arbObs D) (Sum.inr u.val) (oNotP u)) (arbLat M) = 1 := by
      rw [← Fintype.prod_sum (fun (u : U_notP) (x : D.Dom (Sum.inr u.val)) =>
        M.pV (Sum.inr u.val) (Function.update (arbObs D) (Sum.inr u.val) x) (arbLat M))]
      exact Finset.prod_eq_one (fun u _ => M.pV_sum_one (Sum.inr u.val) (arbObs D) (arbLat M))
    rw [hsumNotP, mul_one]
  -- Evaluate RHS to the EXACT same triple sum via `mkObsP` bijection!
  have hRHS : M.QXY (liftX G S X) (Finset.univ \ liftP G S P) obs =
      ∑ oV ∈ Finset.univ.filter (fun oV : ObsAssign (projDom D) =>
          AgreeOn (X ∪ (Finset.univ \ P)) oV (fun v => obs (Sum.inl v))),
        ∑ oP : ∀ u : U_P, D.Dom (Sum.inr u.val),
          ∑ lIn : ∀ u : UIn G S, M.DomU u,
            ((∏ v ∈ P, M.pV (Sum.inl v) (mkObsP oV oP) lIn) *
             (∏ u ∈ U_P, M.pV (Sum.inr u) (mkObsP oV oP) lIn)) *
            (∏ u : UIn G S, M.pU u (lIn u)) := by
    unfold CausalModel.QXY CausalModel.Q
    rw [compl_compl'']
    simp_rw [hprod_liftP]
    symm
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => mkObsP p.1 p.2)
      (fun p hp => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAg_iff _).mpr ⟨?_, ?_⟩⟩
        · exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        · intro u hu; have huNotP : u ∉ U_P := (Finset.mem_sdiff.mp hu).2
          simp [mkObsP, huNotP])
      (fun p₁ _ p₂ _ heq => by
        refine Prod.ext (funext fun v => ?_) (funext fun u => ?_)
        · exact congrFun heq (Sum.inl v)
        · simpa [mkObsP, u.2] using congrFun heq (Sum.inr u.val))
      (fun o' ho' => by
        obtain ⟨hV, hU⟩ := (hAg_iff o').mp (Finset.mem_filter.mp ho').2
        refine ⟨(fun v => o' (Sum.inl v), fun u => o' (Sum.inr u.val)),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩, Finset.mem_univ _⟩, ?_⟩
        funext x; cases x with
        | inl v => rfl
        | inr u =>
          by_cases hu : u ∈ U_P
          · simp [mkObsP, hu]
          · simp [mkObsP, hu, hU u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)])
      (fun _ _ => rfl)
  rw [hLHS, hRHS]

lemma projModel_pos {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} {M : CausalModel (G_ex G S) D} (hpos : M.IsPositive) :
    (projModel hNoLat M).IsPositive := by
  intro oV
  let obs : ObsAssign D := fun x => match x with
    | Sum.inl v => oV v
    | Sum.inr u => Classical.arbitrary (D.Dom (Sum.inr u))
  have h1 : (projModel hNoLat M).Pobs oV =
      M.QXY (liftX G S Finset.univ) (Finset.univ \ liftP G S Finset.univ) obs := by
    have hq := projModel_QXY hNoLat M (Finset.Subset.refl Finset.univ) obs
    have hL : (projModel hNoLat M).QXY Finset.univ (Finset.univ \ Finset.univ) oV =
        (projModel hNoLat M).Pobs oV := by
      unfold CausalModel.QXY CausalModel.Pobs
      rw [Finset.sdiff_self, Finset.union_empty, Finset.sdiff_empty]
      rw [Finset.sum_eq_single oV]
      · intro o' ho' hne
        exfalso; apply hne; funext v
        exact (Finset.mem_filter.mp ho').2 v (Finset.mem_univ v)
      · intro h; exfalso; apply h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    have hoV_eq : (fun v => obs (Sum.inl v) : ObsAssign (projDom D)) = oV := rfl
    rw [hoV_eq] at hq
    rw [← hL, hq]
  rw [h1]
  simp only [liftP_univ, Finset.sdiff_self, CausalModel.QXY, Finset.union_empty, Finset.sdiff_empty]
  apply Finset.sum_pos'
  · intro o' _; exact le_of_lt (hpos o')
  · exact ⟨obs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩, hpos obs⟩

/-- In `G_ex G S`, any two positive models agreeing on `cptInputs (liftX G S S)` have projections
agreeing on every `q ∈ outsideCfactors S`! -/
lemma projModel_eq_outsideCfactors {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {D : ObsDomain (VStar G S)} {M₁ M₂ : CausalModel (G_ex G S) D}
    (heq : ∀ q ∈ cptInputs (liftX G S S), ∀ o, M₁.QXY q.1 q.2 o = M₂.QXY q.1 q.2 o) :
    ∀ q ∈ outsideCfactors S, ∀ o,
      (projModel hNoLat M₁).QXY q.1 q.2 o = (projModel hNoLat M₂).QXY q.1 q.2 o := by
  intro q hq oV
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hq
  have hAsub : A ⊆ Finset.univ \ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  let obs : ObsAssign D := fun x => match x with
    | Sum.inl v => oV v
    | Sum.inr u => Classical.arbitrary (D.Dom (Sum.inr u))
  have hoV_eq : (fun v => obs (Sum.inl v)) = oV := rfl
  rw [← hoV_eq, projModel_QXY hNoLat M₁ (Finset.Subset.refl A) obs,
    projModel_QXY hNoLat M₂ (Finset.Subset.refl A) obs]
  -- Every `w ∈ liftP G S A` lies outside `liftX G S S`, so NO latent in `UIn G S` touches `w`!
  have hdisj : ∀ w ∈ liftP G S A, w ∉ liftX G S S := by
    intro w hw hwS
    cases w with
    | inl v => exact (Finset.mem_sdiff.mp (hAsub (mem_liftP_inl.mp hw))).2 (mem_liftX_inl.mp hwS)
    | inr u => exact not_mem_liftX_inr hwS
  have hnoLatW : ∀ w ∈ liftP G S A, ∀ u : UIn G S, ¬ (G_ex G S).uHasChild u w := by
    intro w hw u hu
    cases w with
    | inl v =>
      have hvS : v ∈ S := by
        rcases hu with h1 | h2
        · exact Sum.inl.inj h1 ▸ u.2.1
        · exact Sum.inl.inj h2 ▸ u.2.2
      exact hdisj (Sum.inl v) hw (mem_liftX_inl.mpr hvS)
    | inr u' =>
      rcases hu with h1 | h2
      · cases h1
      · cases h2
  -- For any `w ∈ liftP G S A`, `M.pV w o' l = M.QXY {w} (univ \ {w}) o'`!
  have hpV_eq_Q : ∀ (M : CausalModel (G_ex G S) D) (w : VStar G S), w ∈ liftP G S A →
      ∀ o' l, M.pV w o' l = M.QXY {w} (Finset.univ \ {w}) o' := by
    intro M w hw o' l
    unfold CausalModel.QXY CausalModel.Q
    rw [compl_compl'']
    have hunion : {w} ∪ (Finset.univ \ {w}) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [hunion, Finset.sum_eq_single o']
    · simp only [Finset.prod_singleton]
      have hl_indep : ∀ l' : ∀ u : UIn G S, M.DomU u, M.pV w o' l' = M.pV w o' l := fun l' =>
        M.pV_local w o' o' l' l rfl (fun _ _ => rfl) (fun u hu => absurd hu (hnoLatW w hw u))
      simp_rw [hl_indep, ← Finset.mul_sum]
      have hsumU : ∑ l' : ∀ u : UIn G S, M.DomU u, ∏ u : UIn G S, M.pU u (l' u) = 1 := by
        rw [← Fintype.prod_sum (fun u x => M.pU u x)]
        exact Finset.prod_eq_one (fun u _ => M.pU_sum_one u)
      rw [hsumU, mul_one]
    · intro o'' ho'' hne
      exfalso; apply hne; funext z
      exact (Finset.mem_filter.mp ho'').2 z (Finset.mem_univ z)
    · intro h; exfalso; apply h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  have hQ_eq : ∀ (M : CausalModel (G_ex G S) D) (o' : ObsAssign D),
      M.Q (liftP G S A) o' = ∏ w ∈ liftP G S A, M.QXY {w} (Finset.univ \ {w}) o' := by
    intro M o'
    unfold CausalModel.Q
    have hprod : ∀ l : ∀ u : UIn G S, M.DomU u,
        ∏ w ∈ liftP G S A, M.pV w o' l = ∏ w ∈ liftP G S A, M.QXY {w} (Finset.univ \ {w}) o' :=
      fun l => Finset.prod_congr rfl (fun w hw => hpV_eq_Q M w hw o' l)
    simp_rw [hprod, ← Finset.mul_sum]
    have hsumU : ∑ l : ∀ u : UIn G S, M.DomU u, ∏ u : UIn G S, M.pU u (l u) = 1 := by
      rw [← Fintype.prod_sum (fun u x => M.pU u x)]
      exact Finset.prod_eq_one (fun u _ => M.pU_sum_one u)
    rw [hsumU, mul_one]
  unfold CausalModel.QXY
  rw [compl_compl'']
  apply Finset.sum_congr rfl; intro o' _
  rw [hQ_eq M₁ o', hQ_eq M₂ o']
  apply Finset.prod_congr rfl; intro w hw
  exact heq ({w}, Finset.univ \ {w}) (mem_cptInputs (hdisj w hw)) o'

/-- **Theorem 1 (`PGIdentifiable_G_ex_of_G`):**
Single-input `PGIdentifiable` on `G` with `outsideCfactors S` lifts to single-input `PGIdentifiable`
on the explicitized graph `G_ex G S` with `cptInputs (liftX G S S)`! -/
theorem PGIdentifiable_G_ex_of_G {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) X_T (Finset.univ \ P_T)) :
    PGIdentifiable (G_ex G S)
      (insert (liftX G S X_E, Finset.univ \ liftP G S P_E) (cptInputs (liftX G S S)))
      (liftX G S X_T) (Finset.univ \ liftP G S P_T) := by
  intro D M₁ M₂ h₁ h₂ heq obs
  rw [← projModel_QXY hNoLat M₁ hXT obs, ← projModel_QXY hNoLat M₂ hXT obs]
  refine hid (projDom D) (projModel hNoLat M₁) (projModel hNoLat M₂)
    (projModel_pos hNoLat h₁) (projModel_pos hNoLat h₂) ?_ (fun v => obs (Sum.inl v))
  intro q hq oV
  rcases Finset.mem_insert.mp hq with rfl | hqO
  · let o' : ObsAssign D := fun x => match x with
      | Sum.inl v => oV v
      | Sum.inr u => Classical.arbitrary (D.Dom (Sum.inr u))
    have ho' : (fun v => o' (Sum.inl v)) = oV := rfl
    rw [← ho', projModel_QXY hNoLat M₁ hXE o', projModel_QXY hNoLat M₂ hXE o']
    exact heq _ (Finset.mem_insert_self _ _) o'
  · exact projModel_eq_outsideCfactors hNoLat
      (fun q' hq' o => heq q' (Finset.mem_insert_of_mem hq') o) q hqO oV

end SemanticBridge

/-! ### Part 3: Syntactic Bridge (`SingleDerivesSet` on `G_ex_DAG` → `TCDerivable` on `G`) -/

section SyntacticBridge

/-- Set-seeded `R4`-component: vertices of `P` reachable from some `s ∈ S_star` via `r4Adj G X P`. -/
noncomputable def r4CompSet (G : SemiMarkovianGraph V U) (X P S_star : Finset V) : Finset V := by
  classical
  exact P.filter (fun w => ∃ s ∈ S_star, Relation.ReflTransGen (r4Adj G X P) s w)

lemma mem_r4CompSet_iff {G : SemiMarkovianGraph V U} {X P S_star : Finset V} {w : V} :
    w ∈ r4CompSet G X P S_star ↔ w ∈ P ∧ ∃ s ∈ S_star, Relation.ReflTransGen (r4Adj G X P) s w := by
  classical
  simp [r4CompSet]

lemma subset_r4CompSet {G : SemiMarkovianGraph V U} {X P S_star : Finset V} (hSP : S_star ⊆ P) :
    S_star ⊆ r4CompSet G X P S_star :=
  fun s hs => mem_r4CompSet_iff.mpr ⟨hSP hs, s, hs, Relation.ReflTransGen.refl⟩

lemma r4CompSet_subset {G : SemiMarkovianGraph V U} {X P S_star : Finset V} :
    r4CompSet G X P S_star ⊆ P :=
  fun _ hw => (mem_r4CompSet_iff.mp hw).1

lemma r4CompSet_singleton (G : SemiMarkovianGraph V U) (X P : Finset V) (v : V) :
    r4CompSet G X P {v} = r4Comp G X P v := by
  ext w; simp [mem_r4CompSet_iff, mem_r4Comp_iff]

/-- Set-seeded `(R1 + canon + R4)*` reachability on a Markovian DAG. -/
inductive SingleReachSet (G : SemiMarkovianGraph V U) (S_star X_E P_E : Finset V) :
    Finset V → Finset V → Prop
  | base : SingleReachSet G S_star X_E P_E X_E P_E
  | r1_canon {X P X' : Finset V} :
      SingleReachSet G S_star X_E P_E X P →
      X' ⊆ X →
      S_star ⊆ G.ancIn P X' →
      SingleReachSet G S_star X_E P_E X' (G.ancIn P X')
  | r4_step {X P : Finset V} :
      SingleReachSet G S_star X_E P_E X P →
      SingleReachSet G S_star X_E P_E (X ∩ r4CompSet G X P S_star) (r4CompSet G X P S_star)

/-- Set-seeded single-input derivability: some `(X, P) ∈ SingleReachSet` satisfies
`P ⊆ P_T` and `openIdx G X_T P_T P ⊆ X`. -/
def SingleDerivesSet (G : SemiMarkovianGraph V U) (S_star X_E P_E X_T P_T : Finset V) : Prop :=
  ∃ X P, SingleReachSet G S_star X_E P_E X P ∧ P ⊆ P_T ∧ openIdx G X_T P_T P ⊆ X

lemma singleReach_iff_singleReachSet (G : SemiMarkovianGraph V U) (v : V) {X_E P_E : Finset V}
    (hXE : X_E ⊆ P_E) (hvE : v ∈ P_E) (X P : Finset V) :
    SingleReach G v X_E P_E X P ↔ SingleReachSet G {v} X_E P_E X P := by
  constructor
  · intro h; induction h with
    | start => exact SingleReachSet.base
    | r1_canon _ hX' hv ih => exact SingleReachSet.r1_canon ih hX' (by simpa using hv)
    | r4_step _ ih =>
      rw [← r4CompSet_singleton]; exact SingleReachSet.r4_step ih
  · intro h; induction h with
    | base => exact SingleReach.start hXE hvE
    | r1_canon _ hX' hv ih => exact SingleReach.r1_canon ih hX' (by simpa using hv)
    | r4_step _ ih =>
      rw [r4CompSet_singleton]; exact SingleReach.r4_step ih

lemma singleDerives_iff_singleDerivesSet (G : SemiMarkovianGraph V U) (v : V) {X_E P_E : Finset V}
    (hXE : X_E ⊆ P_E) (hvE : v ∈ P_E) (X_T P_T : Finset V) :
    SingleDerives G v X_E P_E X_T P_T ↔ SingleDerivesSet G {v} X_E P_E X_T P_T := by
  unfold SingleDerives SingleDerivesSet
  simp only [singleReach_iff_singleReachSet G v hXE hvE]

/-- Restrict a vertex set `A ⊆ VStar G S` to its `V`-part. -/
def downV (G : SemiMarkovianGraph V U) (S : Finset V) (A : Finset (VStar G S)) : Finset V :=
  Finset.univ.filter (fun v : V => Sum.inl v ∈ A)

lemma mem_downV {G : SemiMarkovianGraph V U} {S : Finset V} {A : Finset (VStar G S)} {v : V} :
    v ∈ downV G S A ↔ Sum.inl v ∈ A := by
  simp [downV]

lemma downV_liftX (G : SemiMarkovianGraph V U) (S X : Finset V) :
    downV G S (liftX G S X) = X := by
  ext v; simp [downV, liftX]

lemma downV_liftP (G : SemiMarkovianGraph V U) (S P : Finset V) :
    downV G S (liftP G S P) = P := by
  ext v; simp [downV, mem_liftP_inl]

/-- Ancestors in `G_ex_DAG G S` commute with `liftP` / `liftX`! -/
lemma ancIn_G_ex_DAG_lift {G : SemiMarkovianGraph V U} {S X P : Finset V} (hXP : X ⊆ P) :
    (G_ex_DAG G S).ancIn (liftP G S P) (liftX G S X) = liftP G S (G.ancIn P X) := by
  -- Helper: any `dirIn (liftP P)` path from `Sum.inl a` to `Sum.inl x` stays in `Sum.inl P`!
  have hpath_inl : ∀ {a x : V},
      Relation.ReflTransGen ((G_ex_DAG G S).dirIn (liftP G S P)) (Sum.inl a) (Sum.inl x) ↔
      Relation.ReflTransGen (G.dirIn P) a x := by
    intro a x; constructor
    · intro hp
      have hgen : ∀ y : VStar G S,
          Relation.ReflTransGen ((G_ex_DAG G S).dirIn (liftP G S P)) (Sum.inl a) y →
          ∃ b : V, y = Sum.inl b ∧ Relation.ReflTransGen (G.dirIn P) a b := by
        intro y hy; induction hy with
        | refl => exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
        | @tail c d _ hcd ih =>
          rcases ih with ⟨b, rfl, hab⟩
          cases d with
          | inl d' =>
            exact ⟨d', rfl, Relation.ReflTransGen.tail hab
              ⟨mem_liftP_inl.mp hcd.1, mem_liftP_inl.mp hcd.2.1, hcd.2.2⟩⟩
          | inr u => cases hcd.2.2
      obtain ⟨b, hb, hab⟩ := hgen (Sum.inl x) hp
      cases Sum.inl.inj hb; exact hab
    · intro hp; induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.tail ih
          ⟨mem_liftP_inl.mpr hbc.1, mem_liftP_inl.mpr hbc.2.1, hbc.2.2⟩
  ext z; cases z with
  | inl v =>
    rw [mem_liftP_inl, (G_ex_DAG G S).mem_ancIn_iff, G.mem_ancIn_iff]
    constructor
    · rintro ⟨y, hy, hvP, hp⟩
      have hyX : y ∈ liftX G S X := (Finset.mem_inter.mp hy).1
      rcases Finset.mem_map.mp hyX with ⟨x, hxX, rfl⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hxX, hXP hxX⟩, mem_liftP_inl.mp hvP, hpath_inl.mp hp⟩
    · rintro ⟨x, hx, hvP, hp⟩
      exact ⟨Sum.inl x, Finset.mem_inter.mpr ⟨mem_liftX_inl.mpr (Finset.mem_inter.mp hx).1,
        mem_liftP_inl.mpr (Finset.mem_inter.mp hx).2⟩, mem_liftP_inl.mpr hvP, hpath_inl.mpr hp⟩
  | inr u =>
    rw [mem_liftP_inr, (G_ex_DAG G S).mem_ancIn_iff]
    constructor
    · rintro ⟨y, hy, huP, hp⟩
      have hyX : y ∈ liftX G S X := (Finset.mem_inter.mp hy).1
      rcases Finset.mem_map.mp hyX with ⟨x, hxX, rfl⟩
      cases hp using Relation.ReflTransGen.head_induction_on with
      | @head c d hcd hdx _ =>
        cases d with
        | inl b =>
          have hbAnc : b ∈ G.ancIn P X := G.mem_ancIn_iff.mpr
            ⟨x, Finset.mem_inter.mpr ⟨hxX, hXP hxX⟩, mem_liftP_inl.mp hcd.2.1, hpath_inl.mp hdx⟩
          rcases hcd.2.2 with h1 | h2
          · exact Or.inl (h1 ▸ hbAnc)
          · exact Or.inr (h2 ▸ hbAnc)
        | inr u' => cases hcd.2.2
    · rintro (h1 | h2)
      · obtain ⟨x, hx, hcP, hp⟩ := G.mem_ancIn_iff.mp h1
        refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨mem_liftX_inl.mpr (Finset.mem_inter.mp hx).1,
          mem_liftP_inl.mpr (Finset.mem_inter.mp hx).2⟩, mem_liftP_inr.mpr (Or.inl hcP), ?_⟩
        exact Relation.ReflTransGen.head
          ⟨mem_liftP_inr.mpr (Or.inl hcP), mem_liftP_inl.mpr hcP, Or.inl rfl⟩ (hpath_inl.mpr hp)
      · obtain ⟨x, hx, hcP, hp⟩ := G.mem_ancIn_iff.mp h2
        refine ⟨Sum.inl x, Finset.mem_inter.mpr ⟨mem_liftX_inl.mpr (Finset.mem_inter.mp hx).1,
          mem_liftP_inl.mpr (Finset.mem_inter.mp hx).2⟩, mem_liftP_inr.mpr (Or.inr hcP), ?_⟩
        exact Relation.ReflTransGen.head
          ⟨mem_liftP_inr.mpr (Or.inr hcP), mem_liftP_inl.mpr hcP, Or.inr rfl⟩ (hpath_inl.mpr hp)

/-- **Core Syntactic Projection (`singleReachSet_G_ex_DAG_to_TCDerivable`):**
Every `(X', P') ∈ SingleReachSet (G_ex_DAG G S) (liftX S) (liftX X_E) (liftP P_E)` is of the form
`(liftX X_V, liftP P_V)` with `X_V ⊆ P_V`, `S ⊆ P_V`, and `TCDerivable G (insert E (outsideCfactors S)) X_V P_V`! -/
lemma singleReachSet_G_ex_DAG_to_TCDerivable {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E : Finset V}
    (hXE : X_E ⊆ P_E) (hSE : S ⊆ P_E)
    {X_star P_star : Finset (VStar G S)}
    (hreach : SingleReachSet (G_ex_DAG G S) (liftX G S S) (liftX G S X_E) (liftP G S P_E) X_star P_star) :
    let X_V := downV G S X_star
    let P_V := downV G S P_star
    X_star = liftX G S X_V ∧ P_star = liftP G S P_V ∧ X_V ⊆ P_V ∧ S ⊆ P_V ∧
    TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) X_V P_V := by
  have hout : ∀ q ∈ outsideCfactors S,
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) q.1 (Finset.univ \ q.2) := by
    intro q hq
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hq
    exact TCDerivable.input (Finset.mem_insert_of_mem hq) Finset.disjoint_sdiff
  induction hreach with
  | base =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [downV_liftX]
    · rw [downV_liftP]
    · rw [downV_liftX, downV_liftP]; exact hXE
    · rw [downV_liftP]; exact hSE
    · rw [downV_liftX, downV_liftP]
      have hdisj : Disjoint X_E (Finset.univ \ P_E) :=
        Finset.disjoint_right.mpr (fun w hw hwX => (Finset.mem_sdiff.mp hw).2 (hXE hwX))
      have h0 := TCDerivable.input (G := G)
        (𝒟 := insert (X_E, Finset.univ \ P_E) (outsideCfactors S))
        (Finset.mem_insert_self _ _) hdisj
      simpa [compl_compl''] using h0
  | @r1_canon X₁ P₁ X₂ _ hX₂X₁ hSanc ih =>
    rcases ih with ⟨hX1_eq, hP1_eq, hX1P1, hSP1, hder1⟩
    set X1V := downV G S X₁
    set P1V := downV G S P₁
    set X2V := downV G S X₂
    have hX2_eq : X₂ = liftX G S X2V := by
      ext z; cases z with
      | inl v => simp [X2V, mem_downV, mem_liftX_inl]
      | inr u =>
        simp only [not_mem_liftX_inr, iff_false]
        intro h; exact not_mem_liftX_inr (hX1_eq ▸ hX₂X₁ h)
    have hX2X1V : X2V ⊆ X1V := fun v hv => mem_downV.mpr (hX₂X₁ (mem_downV.mp hv))
    have hX2P1V : X2V ⊆ P1V := hX2X1V.trans hX1P1
    have hP2_eq : (G_ex_DAG G S).ancIn P₁ X₂ = liftP G S (G.ancIn P1V X2V) := by
      rw [hP1_eq, hX2_eq]; exact ancIn_G_ex_DAG_lift hX2P1V
    have hP2V_eq : downV G S ((G_ex_DAG G S).ancIn P₁ X₂) = G.ancIn P1V X2V := by
      rw [hP2_eq, downV_liftP]
    refine ⟨hX2_eq, ?_, ?_, ?_, ?_⟩
    · rw [hP2V_eq, hP2_eq]
    · rw [hP2V_eq]; exact G.subset_ancIn hX2P1V
    · rw [hP2V_eq]; intro s hs
      exact mem_liftP_inl.mp (hP2_eq ▸ hSanc (mem_liftX_inl.mpr hs))
    · rw [hP2V_eq]
      exact TCDerivable.canon_down hX2P1V (TCDerivable.r1 hX1P1 hX2X1V hder1)
  | @r4_step X₁ P₁ _ ih =>
    rcases ih with ⟨hX1_eq, hP1_eq, hX1P1, hSP1, hder1⟩
    set X1V := downV G S X₁
    set P1V := downV G S P₁
    set B_star := r4CompSet (G_ex_DAG G S) X₁ P₁ (liftX G S S)
    set BV := downV G S B_star
    have hBV_sub : BV ⊆ P1V := fun v hv =>
      mem_downV.mpr (r4CompSet_subset (mem_downV.mp hv))
    have hS_sub_BV : S ⊆ BV := fun s hs =>
      mem_downV.mpr (subset_r4CompSet (fun x hx => by
        rcases Finset.mem_map.mp hx with ⟨t, ht, rfl⟩
        exact hP1_eq.symm ▸ mem_liftP_inl.mpr (hSP1 ht)) (mem_liftX_inl.mpr hs))
    -- Key: `B_star = liftP G S BV` AND `NoCrossLatent G (P1V \ BV) BV`!
    have hB_eq : B_star = liftP G S BV := by
      ext z; cases z with
      | inl v => simp [BV, mem_downV, mem_liftP_inl]
      | inr u =>
        rw [mem_liftP_inr]
        have huNotX1 : Sum.inr u ∉ X₁ := by rw [hX1_eq]; exact not_mem_liftX_inr
        constructor
        · intro huB
          obtain ⟨huP1, s, hsS, hpath⟩ := mem_r4CompSet_iff.mp huB
          -- `s ∈ liftX S` is `inl`, `z = inr u` is `inr`, so the last step of `hpath` crosses from `inl c` to `inr u`!
          rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨c, hsc, hcu⟩
          · rcases Finset.mem_map.mp hsS with ⟨t, _, ht⟩
            rw [← ht] at h; cases h
          · have hcB : c ∈ B_star := mem_r4CompSet_iff.mpr ⟨by
              rcases hcu with h1 | h2; exact h1.1; exact h2.2.1, s, hsS, hsc⟩
            rcases hcu with ⟨_, _, _, hdir⟩ | ⟨_, _, _, hdir⟩
            · cases c <;> cases hdir
            · cases c with
              | inr _ => cases hdir
              | inl c' =>
                have hcBV : c' ∈ BV := mem_downV.mpr hcB
                rcases hdir with h1 | h2
                · exact Or.inl (h1 ▸ hcBV)
                · exact Or.inr (h2 ▸ hcBV)
        · rintro (h1 | h2)
          · have hcB : Sum.inl (G.uChild₁ u.val) ∈ B_star := mem_downV.mp h1
            obtain ⟨hcP1, s, hsS, hsc⟩ := mem_r4CompSet_iff.mp hcB
            have huP1 : Sum.inr u ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inr.mpr (Or.inl (hBV_sub h1))
            exact mem_r4CompSet_iff.mpr ⟨huP1, s, hsS,
              Relation.ReflTransGen.tail hsc (Or.inr ⟨huP1, hcP1, huNotX1, Or.inl rfl⟩)⟩
          · have hcB : Sum.inl (G.uChild₂ u.val) ∈ B_star := mem_downV.mp h2
            obtain ⟨hcP1, s, hsS, hsc⟩ := mem_r4CompSet_iff.mp hcB
            have huP1 : Sum.inr u ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inr.mpr (Or.inr (hBV_sub h2))
            exact mem_r4CompSet_iff.mpr ⟨huP1, s, hsS,
              Relation.ReflTransGen.tail hsc (Or.inr ⟨huP1, hcP1, huNotX1, Or.inr rfl⟩)⟩
    have hX2_eq : X₁ ∩ B_star = liftX G S (downV G S (X₁ ∩ B_star)) := by
      ext z; cases z with
      | inl v => simp [mem_downV, mem_liftX_inl]
      | inr u => simp [not_mem_liftX_inr, hX1_eq]
    have hX2V_eq : downV G S (X₁ ∩ B_star) = X1V ∩ BV := by
      ext v; simp [mem_downV, X1V, BV]
    -- Crossing directed edges between `P1V \ BV` and `BV` have tails in `X1V`!
    have hcross :
        (∀ a ∈ P1V \ BV, ∀ b ∈ BV, G.dir b a → b ∈ X1V) ∧
        (∀ a ∈ BV, ∀ b ∈ P1V \ BV, G.dir b a → b ∈ X1V) := by
      constructor
      · intro a ha b hb hdir
        by_contra hbNotX
        have haP : Sum.inl a ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inl.mpr (Finset.mem_sdiff.mp ha).1
        have hbB : Sum.inl b ∈ B_star := mem_downV.mp hb
        obtain ⟨hbP, s, hsS, hsb⟩ := mem_r4CompSet_iff.mp hbB
        have hbNotX' : Sum.inl b ∉ X₁ := fun h => hbNotX (mem_downV.mpr h)
        have haB : Sum.inl a ∈ B_star := mem_r4CompSet_iff.mpr ⟨haP, s, hsS,
          Relation.ReflTransGen.tail hsb (Or.inl ⟨hbP, haP, hbNotX', hdir⟩)⟩
        exact (Finset.mem_sdiff.mp ha).2 (mem_downV.mpr haB)
      · intro a ha b hb hdir
        by_contra hbNotX
        have hbP : Sum.inl b ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inl.mpr (Finset.mem_sdiff.mp hb).1
        have haB : Sum.inl a ∈ B_star := mem_downV.mp ha
        obtain ⟨haP, s, hsS, hsa⟩ := mem_r4CompSet_iff.mp haB
        have hbNotX' : Sum.inl b ∉ X₁ := fun h => hbNotX (mem_downV.mpr h)
        have hbB : Sum.inl b ∈ B_star := mem_r4CompSet_iff.mpr ⟨hbP, s, hsS,
          Relation.ReflTransGen.tail hsa (Or.inr ⟨hbP, haP, hbNotX', hdir⟩)⟩
        exact (Finset.mem_sdiff.mp hb).2 (mem_downV.mpr hbB)
    -- No latent edge of `G` crosses between `P1V \ BV` and `BV`!
    have hlat : NoCrossLatent G (P1V \ BV) BV := by
      rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
      rcases u_in_or_out hNoLat u with hin | houtU
      · -- `u ∈ UIn G S`: both children are in `S ⊆ BV`, contradicting `a ∉ BV`!
        have haS : a ∈ S := by rcases hua with h1 | h2; exact h1 ▸ hin.1; exact h2 ▸ hin.2
        exact (Finset.mem_sdiff.mp ha).2 (hS_sub_BV haS)
      · -- `u ∈ UOut G S`: `Sum.inr ⟨u, houtU⟩ ∈ B_star` since `b ∈ BV`, so its other child `a` is ALSO in `B_star`!
        let uOut : UOut G S := ⟨u, houtU⟩
        have huB : Sum.inr uOut ∈ B_star := hB_eq.symm ▸ mem_liftP_inr.mpr (by
          rcases hub with h1 | h2; exact Or.inl (h1 ▸ hb); exact Or.inr (h2 ▸ hb))
        obtain ⟨huP1, s, hsS, hsu⟩ := mem_r4CompSet_iff.mp huB
        have haP1 : Sum.inl a ∈ P₁ := hP1_eq.symm ▸ mem_liftP_inl.mpr (Finset.mem_sdiff.mp ha).1
        have huNotX1 : Sum.inr uOut ∉ X₁ := hX1_eq.symm ▸ not_mem_liftX_inr
        have haB : Sum.inl a ∈ B_star := mem_r4CompSet_iff.mpr ⟨haP1, s, hsS,
          Relation.ReflTransGen.tail hsu (Or.inl ⟨huP1, haP1, huNotX1, hua⟩)⟩
        exact (Finset.mem_sdiff.mp ha).2 (mem_downV.mpr haB)
    -- Apply `TCDerivable.r4` on `G`!
    have hderB : TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) (X1V ∩ BV) BV := by
      set S₁ := P1V \ BV
      have hU : S₁ ∪ BV = P1V := Finset.sdiff_union_of_subset hBV_sub
      have hdisj : Disjoint S₁ BV := Finset.sdiff_disjoint
      have hdisjS : Disjoint S₁ S :=
        Finset.disjoint_left.mpr (fun w hw hwS => (Finset.mem_sdiff.mp hw).2 (hS_sub_BV hwS))
      have hS1 : TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S))
          (openIdx G X1V (S₁ ∪ BV) S₁) S₁ := by
        have h := tcDerivable_of_disjoint_S hout (X := openIdx G X1V (S₁ ∪ BV) S₁) hdisjS
        have hsub_open : openIdx G X1V (S₁ ∪ BV) S₁ ⊆ S₁ := Finset.inter_subset_left
        rwa [Finset.inter_eq_left.mpr hsub_open] at h
      rw [← hU] at hder1
      have h4 := TCDerivable.r4 hdisj hlat hcross.1 hcross.2 hder1 hS1
      have ho2 : openIdx G X1V (S₁ ∪ BV) BV = X1V ∩ BV := by
        rw [hU]; ext w
        simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨hwB, hwX | ⟨y, ⟨hyP, hyB⟩, hdir⟩⟩
          · exact ⟨hwX, hwB⟩
          · exact ⟨hcross.1 y (Finset.mem_sdiff.mpr ⟨hyP, hyB⟩) w hwB hdir, hwB⟩
        · rintro ⟨hwX, hwB⟩; exact ⟨hwB, Or.inl hwX⟩
      rwa [ho2] at h4
    refine ⟨hX2_eq, hB_eq, ?_, hS_sub_BV, ?_⟩
    · rw [hX2V_eq]; exact Finset.inter_subset_right
    · rw [hX2V_eq]; exact hderB

/-- **Theorem 2 (`SingleDerivesSet_G_ex_DAG_to_TCDerivable_G`):**
Any `SingleDerivesSet` derivation on the Markovian DAG `G_ex_DAG G S` projects back to
`TCDerivable G (insert (X_E, univ \ P_E) (outsideCfactors S)) X_T P_T`! -/
theorem SingleDerivesSet_G_ex_DAG_to_TCDerivable_G {G : SemiMarkovianGraph V U} {S : Finset V}
    (hNoLat : NoCrossLatent G S (Finset.univ \ S))
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hSE : S ⊆ P_E)
    (hder : SingleDerivesSet (G_ex_DAG G S) (liftX G S S)
      (liftX G S X_E) (liftP G S P_E) (liftX G S X_T) (liftP G S P_T)) :
    TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) X_T P_T := by
  have hout : ∀ q ∈ outsideCfactors S,
      TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S)) q.1 (Finset.univ \ q.2) := by
    intro q hq
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hq
    exact TCDerivable.input (Finset.mem_insert_of_mem hq) Finset.disjoint_sdiff
  obtain ⟨X_star, P_star, hreach, hP_sub, hopen_sub⟩ := hder
  obtain ⟨hX_eq, hP_eq, hXVP, hSPV, hderV⟩ :=
    singleReachSet_G_ex_DAG_to_TCDerivable hNoLat hXE hSE hreach
  set XV := downV G S X_star
  set PV := downV G S P_star
  have hPV_sub_PT : PV ⊆ P_T := fun v hv =>
    mem_liftP_inl.mp (hP_sub (hP_eq.symm ▸ mem_liftP_inl.mpr hv))
  -- `openIdx G X_T P_T PV ⊆ XV`!
  have hopenV : openIdx G X_T P_T PV ⊆ XV := by
    intro v hv
    obtain ⟨hvPV, hvU⟩ := Finset.mem_inter.mp hv
    rcases Finset.mem_union.mp hvU with hvX | hvPa
    · have hv_open : Sum.inl v ∈ openIdx (G_ex_DAG G S) (liftX G S X_T) (liftP G S P_T) P_star :=
        Finset.mem_inter.mpr ⟨hP_eq.symm ▸ mem_liftP_inl.mpr hvPV,
          Finset.mem_union_left _ (mem_liftX_inl.mpr hvX)⟩
      exact mem_downV.mpr (hopen_sub hv_open)
    · obtain ⟨y, hySdiff, hvy⟩ := (Finset.mem_filter.mp hvPa).2
      obtain ⟨hyPT, hyNotPV⟩ := Finset.mem_sdiff.mp hySdiff
      have hyNotP : Sum.inl y ∉ P_star := fun h => hyNotPV (mem_downV.mpr h)
      have hv_open : Sum.inl v ∈ openIdx (G_ex_DAG G S) (liftX G S X_T) (liftP G S P_T) P_star := by
        refine Finset.mem_inter.mpr ⟨hP_eq.symm ▸ mem_liftP_inl.mpr hvPV, Finset.mem_union_right _ ?_⟩
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨Sum.inl y, ⟨mem_liftP_inl.mpr hyPT, hyNotP⟩, hvy⟩
      exact mem_downV.mpr (hopen_sub hv_open)
  -- `NoCrossLatent G PV (P_T \ PV)` holds AUTOMATICALLY (else `Sum.inr u ∈ openIdx ⊆ X_star ⊆ liftX V`, contradiction)!
  have hlat : NoCrossLatent G PV (P_T \ PV) := by
    rintro u ⟨⟨a, ha, hua⟩, ⟨b, hb, hub⟩⟩
    rcases u_in_or_out hNoLat u with hin | houtU
    · have hbS : b ∈ S := by rcases hub with h1 | h2; exact h1 ▸ hin.1; exact h2 ▸ hin.2
      exact (Finset.mem_sdiff.mp hb).2 (hSPV hbS)
    · let uOut : UOut G S := ⟨u, houtU⟩
      have huP : Sum.inr uOut ∈ P_star := hP_eq.symm ▸ mem_liftP_inr.mpr (by
        rcases hua with h1 | h2; exact Or.inl (h1 ▸ ha); exact Or.inr (h2 ▸ ha))
      have hbPT : Sum.inl b ∈ liftP G S P_T := mem_liftP_inl.mpr (Finset.mem_sdiff.mp hb).1
      have hbNotP : Sum.inl b ∉ P_star := fun h => (Finset.mem_sdiff.mp hb).2 (mem_downV.mpr h)
      have hu_open : Sum.inr uOut ∈ openIdx (G_ex_DAG G S) (liftX G S X_T) (liftP G S P_T) P_star := by
        refine Finset.mem_inter.mpr ⟨huP, Finset.mem_union_right _ ?_⟩
        simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨Sum.inl b, ⟨hbPT, hbNotP⟩, hub⟩
      exact not_mem_liftX_inr (hX_eq ▸ hopen_sub hu_open)
  -- Apply R1 to shrink `XV` to `openIdx G X_T P_T PV`, then `tcDerivable_of_block_with_S`!
  have hder_open : TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors S))
      (openIdx G X_T P_T PV) PV :=
    TCDerivable.r1 hXVP hopenV hderV
  exact tcDerivable_of_block_with_S hout hPV_sub_PT hSPV hlat hder_open

end SyntacticBridge

/-! ### Part 4: Immediate Headline Corollary — Full `σ_c = 1` Completeness for ALL ADMGs with `|S| = 1` -/

section SingletonS

/-- For `S = {v}`, `UIn G {v}` is empty (since `G.uChild₁ u ≠ G.uChild₂ u`). -/
instance isEmpty_UIn_singleton (G : SemiMarkovianGraph V U) (v : V) : IsEmpty (UIn G {v}) where
  false u := G.uChild_ne u.val (by
    have h1 : G.uChild₁ u.val = v := Finset.mem_singleton.mp u.2.1
    have h2 : G.uChild₂ u.val = v := Finset.mem_singleton.mp u.2.2
    rw [h1, h2])

private lemma ancIn_r4Comp_eq' {G : SemiMarkovianGraph V U} {X P : Finset V} {v : V}
    (hcan : G.ancIn P X = P) :
    G.ancIn (r4Comp G X P v) (X ∩ r4Comp G X P v) = r4Comp G X P v := by
  set R := r4Comp G X P v
  have hRP : R ⊆ P := r4Comp_subset G X P v
  apply Finset.Subset.antisymm (G.ancIn_subset _ _)
  intro w hwR
  have hwAnc : w ∈ G.ancIn P X := hcan.symm ▸ hRP hwR
  rcases G.mem_ancIn_iff.mp hwAnc with ⟨x, hx, _, hpath⟩
  have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
  have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P) a x → a ∈ R → a ∈ G.ancIn R (X ∩ R) := by
    intro a hp
    refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
    · intro hxR
      exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hxX, hxR⟩)
    · intro p q hpq _ ih hpR
      by_cases hpX : p ∈ X
      · exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hpX, hpR⟩)
      · have hvp := ((mem_r4Comp_iff G).mp hpR).2
        have hvq : Relation.ReflTransGen (r4Adj G X P) v q :=
          Relation.ReflTransGen.tail hvp (Or.inl ⟨hpq.1, hpq.2.1, hpX, hpq.2.2⟩)
        have hqR : q ∈ R := (mem_r4Comp_iff G).mpr ⟨hpq.2.1, hvq⟩
        exact G.ancIn_closed hpR (ih hqR) hpq.2.2
  exact hreach w hpath hwR

private lemma r4Comp_idem' {G : SemiMarkovianGraph V U} {X P : Finset V} {v : V} :
    r4Comp G (X ∩ r4Comp G X P v) (r4Comp G X P v) v = r4Comp G X P v := by
  set R := r4Comp G X P v
  apply Finset.Subset.antisymm (r4Comp_subset G _ _ _)
  intro w hwR
  refine (mem_r4Comp_iff G).mpr ⟨hwR, ?_⟩
  have hvw := ((mem_r4Comp_iff G).mp hwR).2
  have hlift : ∀ a, Relation.ReflTransGen (r4Adj G X P) v a → a ∈ R →
      Relation.ReflTransGen (r4Adj G (X ∩ R) R) v a := by
    intro a hp; induction hp with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail c d hvc hcd ih =>
      intro hdR
      have hcR : c ∈ R := (mem_r4Comp_iff G).mpr ⟨by rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
      have hstep : r4Adj G (X ∩ R) R c d := by
        rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
        · exact Or.inl ⟨hcR, hdR, fun h => hcNot (Finset.mem_inter.mp h).1, hdir⟩
        · exact Or.inr ⟨hdR, hcR, fun h => hdNot (Finset.mem_inter.mp h).1, hdir⟩
      exact Relation.ReflTransGen.tail (ih hcR) hstep
  exact hlift w hvw hwR

/-- **Single-Input `σ_c = 1` Completeness on ALL Semi-Markovian ADMGs with Singleton Free C-Component `S = {v}`**
(with ARBITRARY bidirected edges anywhere outside `{v}`!). -/
theorem admg_singleInput_sigmaOne_complete_singleton_S (G : SemiMarkovianGraph V U) (v : V)
    (hNoLat : NoCrossLatent G {v} (Finset.univ \ {v}))
    {X_E P_E X_T P_T : Finset V} (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hvAT : v ∈ G.ancIn P_T X_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors {v})) X_T (Finset.univ \ P_T)) :
    TCDerivable G (insert (X_E, Finset.univ \ P_E) (outsideCfactors {v})) X_T P_T := by
  have hid_ex := PGIdentifiable_G_ex_of_G hNoLat hXE hXT hid
  have hlift_v : liftX G {v} {v} = {Sum.inl v} := by simp [liftX]
  rw [hlift_v] at hid_ex
  set G1 := G_ex G {v}
  set v1 : VStar G {v} := Sum.inl v
  set XE1 := liftX G {v} X_E
  set PE1 := liftP G {v} P_E
  set XT1 := liftX G {v} X_T
  set PT1 := liftP G {v} P_T
  have hXE1 : XE1 ⊆ PE1 := liftX_subset_liftP hXE
  have hXT1 : XT1 ⊆ PT1 := liftX_subset_liftP hXT
  have hvAT1 : v1 ∈ G1.ancIn PT1 XT1 := by
    have h1 : G1.ancIn PT1 XT1 = (G_ex_DAG G {v}).ancIn PT1 XT1 := rfl
    rw [h1, ancIn_G_ex_DAG_lift hXT]; exact mem_liftP_inl.mpr hvAT
  by_cases hvAE : v ∈ G.ancIn P_E X_E
  · have hvAE1 : v1 ∈ G1.ancIn PE1 XE1 := by
      have h1 : G1.ancIn PE1 XE1 = (G_ex_DAG G {v}).ancIn PE1 XE1 := rfl
      rw [h1, ancIn_G_ex_DAG_lift hXE]; exact mem_liftP_inl.mpr hvAE
    have hvPE : v ∈ P_E := G.ancIn_subset P_E X_E hvAE
    -- Canonicalize & R4-reduce on the Markovian DAG `G1`, then deduce `SingleDerives G1 v1 XE_r PE_r XT_r PT_r`!
    set PE_c := G1.ancIn PE1 XE1
    set PT_c := G1.ancIn PT1 XT1
    have hXEc : XE1 ⊆ PE_c := G1.subset_ancIn hXE1
    have hXTc : XT1 ⊆ PT_c := G1.subset_ancIn hXT1
    have hcanE1 : G1.ancIn PE_c XE1 = PE_c := PGIDHorizon.ancIn_ancIn G1 PE1 XE1
    have hcanT1 : G1.ancIn PT_c XT1 = PT_c := PGIDHorizon.ancIn_ancIn G1 PT1 XT1
    have hid1 : PGIdentifiable G1 (insert (XE1, Finset.univ \ PE_c) (cptInputs ({v1} : Finset (VStar G {v}))))
        XT1 (Finset.univ \ PT_c) := by
      intro D M₁ M₂ h₁ h₂ heq obs
      have hE0 : ∀ o, M₁.QXY XE1 (Finset.univ \ PE1) o = M₂.QXY XE1 (Finset.univ \ PE1) o := by
        intro o
        rw [TCCompleteness.QXY_canon M₁ hXE1 o, TCCompleteness.QXY_canon M₂ hXE1 o]
        exact heq (XE1, Finset.univ \ PE_c) (Finset.mem_insert_self _ _) o
      have hT0 := hid_ex D M₁ M₂ h₁ h₂ (fun q hq o => by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hE0 o
        · exact heq q (Finset.mem_insert_of_mem hq) o) obs
      rwa [TCCompleteness.QXY_canon M₁ hXT1 obs, TCCompleteness.QXY_canon M₂ hXT1 obs] at hT0
    set PE_r := r4Comp G1 XE1 PE_c v1
    set XE_r := XE1 ∩ PE_r
    set PT_r := r4Comp G1 XT1 PT_c v1
    set XT_r := XT1 ∩ PT_r
    have hvE2 : v1 ∈ PE_r := self_mem_r4Comp G1 hvAE1
    have hvT2 : v1 ∈ PT_r := self_mem_r4Comp G1 hvAT1
    have hXE2 : XE_r ⊆ PE_r := Finset.inter_subset_right
    have hXT2 : XT_r ⊆ PT_r := Finset.inter_subset_right
    have hcanE2 : G1.ancIn PE_r XE_r = PE_r := ancIn_r4Comp_eq' hcanE1
    have hcanT2 : G1.ancIn PT_r XT_r = PT_r := ancIn_r4Comp_eq' hcanT1
    have hr4E2 : r4Comp G1 XE_r PE_r v1 = PE_r := r4Comp_idem'
    have hid2 : PGIdentifiable G1 (insert (XE_r, Finset.univ \ PE_r) (cptInputs ({v1} : Finset (VStar G {v}))))
        XT_r (Finset.univ \ PT_r) :=
      (PGIdentifiable_single_iff_r4Comp_target hvAT1).mp
        ((PGIdentifiable_single_iff_r4Comp_input hvAE1).mp hid1)
    have hSD_r : SingleDerives G1 v1 XE_r PE_r XT_r PT_r := by
      by_contra hnotSD
      rcases TCBoundaryTheorem.boundary_obstruction_dichotomy_orig G1 hXE2 hXT2 hvE2 hvT2
          hcanE2 hcanT2 hr4E2 hnotSD with hO1 | hO2 | hO3 | hO4
      · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inl hO1) hid2
      · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inr hO2) hid2
      · set B2 := r4Comp G1 (XE_r ∩ PT_r) (PE_r ∩ PT_r) v1
        by_cases h1 : ∃ w ∈ B2 \ XE_r, w ∈ XT_r
        · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inl h1) hid2
        · by_cases h2 : ∃ w ∈ B2 \ XE_r, ∃ u ∈ PT_r \ PE_r, G1.dir w u
          · exact refute_O1_or_O2 hvE2 hvT2 hcanT2 (Or.inr h2) hid2
          · push Not at h1 h2
            obtain ⟨q, hq, b, hbB, hqb⟩ := hO3
            obtain ⟨hqWE, hqPT⟩ := Finset.mem_sdiff.mp hq
            obtain ⟨hqPE, hqXE⟩ := Finset.mem_sdiff.mp hqWE
            exact refute_O3 hXT2 hvE2 hvT2 hcanT2 h1 h2 hqPE hqXE hqPT hbB hqb hid2
      · obtain ⟨X', P', hX'P', hP'PE, hX'eq, hBP', _, _, hcanB, _, hWB_sub_WT, _, hno_WE_to_B,
          _, hA_ne, hdisj_PT_A, hchild_out, hconn_A⟩ := hO4
        exact refute_O4 hvE2 hvT2 hcanT2 hX'P' hP'PE hX'eq hBP' hcanB hWB_sub_WT hno_WE_to_B
          hA_ne hdisj_PT_A hchild_out hconn_A hid2
    -- Lift `SingleDerives G1 v1 XE_r PE_r XT_r PT_r` to `SingleDerivesSet (G_ex_DAG) {v1} XE1 PE1 XT1 PT_c`!
    obtain ⟨X', P', hreach_r, hP'sub, hopen_r⟩ := hSD_r
    have hreach_full : SingleReach G1 v1 XE1 PE1 X' P' := by
      have hvPE1 : v1 ∈ PE1 := mem_liftP_inl.mpr hvPE
      have hbase_r : SingleReach G1 v1 XE1 PE1 XE_r PE_r :=
        SingleReach.r4_step (SingleReach.r1_canon (SingleReach.start hXE1 hvPE1) Finset.Subset.rfl hvAE1)
      have htrans : ∀ A B, SingleReach G1 v1 XE_r PE_r A B → SingleReach G1 v1 XE1 PE1 A B := by
        intro A B hr; induction hr with
        | start => exact hbase_r
        | r1_canon _ hsub hv ih => exact SingleReach.r1_canon ih hsub hv
        | r4_step _ ih => exact SingleReach.r4_step ih
      exact htrans X' P' hreach_r
    have hP'PTc : P' ⊆ PT_c := hP'sub.trans (r4Comp_subset G1 _ _ _)
    have hopen_c : openIdx G1 XT1 PT_c P' ⊆ X' := by
      intro w hw
      obtain ⟨hwP', hwU⟩ := Finset.mem_inter.mp hw
      rcases Finset.mem_union.mp hwU with hwX | hvPa
      · exact hopen_r (Finset.mem_inter.mpr ⟨hwP', Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hwX, hP'sub hwP'⟩)⟩)
      · obtain ⟨y, hySdiff, hwy⟩ := (Finset.mem_filter.mp hvPa).2
        obtain ⟨hyPTc, hyNotP'⟩ := Finset.mem_sdiff.mp hySdiff
        by_cases hyPTr : y ∈ PT_r
        · refine hopen_r (Finset.mem_inter.mpr ⟨hwP', Finset.mem_union_right _ ?_⟩)
          simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨y, ⟨hyPTr, hyNotP'⟩, hwy⟩
        · have hwXT1 : w ∈ XT1 := (r4Comp_cross_open G1).1 y
            (Finset.mem_sdiff.mpr ⟨hyPTc, hyPTr⟩) w (hP'sub hwP') hwy
          exact hopen_r (Finset.mem_inter.mpr ⟨hwP', Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hwXT1, hP'sub hwP'⟩)⟩)
    -- Transfer `SingleDerives` from `G1` to `G_ex_DAG G {v}` (identical `dir`!), project back to `G`, and `canon_up`!
    have hreach_dag : SingleReach (G_ex_DAG G {v}) v1 XE1 PE1 X' P' := by
      have hvPE1 : v1 ∈ PE1 := mem_liftP_inl.mpr hvPE
      have htr : ∀ A B, SingleReach G1 v1 XE1 PE1 A B → SingleReach (G_ex_DAG G {v}) v1 XE1 PE1 A B := by
        intro A B hr; induction hr with
        | start => exact SingleReach.start hXE1 hvPE1
        | r1_canon _ hsub hv ih => exact SingleReach.r1_canon ih hsub hv
        | r4_step _ ih => exact SingleReach.r4_step ih
      exact htr X' P' hreach_full
    have hPTc_eq : PT_c = liftP G {v} (G.ancIn P_T X_T) := by
      have h1 : PT_c = (G_ex_DAG G {v}).ancIn PT1 XT1 := rfl
      rw [h1, ancIn_G_ex_DAG_lift hXT]
    have hSD_dag : SingleDerivesSet (G_ex_DAG G {v}) (liftX G {v} {v})
        XE1 PE1 XT1 (liftP G {v} (G.ancIn P_T X_T)) := by
      rw [hlift_v, ← singleDerives_iff_singleDerivesSet (G_ex_DAG G {v}) v1 hXE1 (mem_liftP_inl.mpr hvPE),
        ← hPTc_eq]
      exact ⟨X', P', hreach_dag, hP'PTc, hopen_c⟩
    have hder_c := SingleDerivesSet_G_ex_DAG_to_TCDerivable_G hNoLat hXE
      (Finset.singleton_subset_iff.mpr hvPE) hSD_dag
    exact TCDerivable.canon_up hXT hder_c
  · -- `v ∉ G.ancIn P_E X_E`: input `E*` is derivable from `cptInputs {v1}` alone, contradicting `hid_ex`!
    exfalso
    have hvAE1 : v1 ∉ G1.ancIn PE1 XE1 := by
      intro h
      have h1 : G1.ancIn PE1 XE1 = (G_ex_DAG G {v}).ancIn PE1 XE1 := rfl
      rw [h1, ancIn_G_ex_DAG_lift hXE] at h
      exact hvAE (mem_liftP_inl.mp h)
    have hcpt0 : ∀ w, w ≠ v1 → TCDerivable G1 (cptInputs ({v1} : Finset (VStar G {v}))) {w} {w} := by
      intro w hw
      have h0 := TCDerivable.input (G := G1) (𝒟 := cptInputs ({v1} : Finset (VStar G {v})))
        (p := ({w}, Finset.univ \ {w})) (mem_cptInputs (by simp [hw])) (by simp)
      simpa [compl_compl''] using h0
    have hE_der0 : TCDerivable G1 (cptInputs ({v1} : Finset (VStar G {v}))) XE1 PE1 :=
      TCIdentity.tcDerivable_of_not_reads v1 hcpt0 hXE1 hvAE1
    have hid0 : PGIdentifiable G1 (cptInputs ({v1} : Finset (VStar G {v}))) XT1 (Finset.univ \ PT1) := by
      intro D M₁ M₂ h₁ h₂ heq obs
      refine hid_ex D M₁ M₂ h₁ h₂ (fun q hq o => ?_) obs
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact TCDerivable.sound hE_der0 D M₁ M₂ h₁ h₂ heq o
      · exact heq q hq o
    -- `zero_input_sigma_one_not_PGIdentifiable` gives `¬ PGIdentifiable` since `v1 ∈ G1.ancIn PT1 XT1`!
    have hnot0 : ¬ TCDerivable G1 (cptInputs ({v1} : Finset (VStar G {v}))) XT1 PT1 := by
      intro hd
      have hS1 : G1.IsSingleCComp {v1} := ⟨⟨v1, Finset.mem_singleton_self _⟩,
        fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact G1.mem_ccompOf_iff.mpr ⟨Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩⟩
      have hsub_out : cptInputs ({v1} : Finset (VStar G {v})) ⊆ ∅ ∪ outsideCfactors ({v1} : Finset (VStar G {v})) := by
        intro q hq
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_union_right _ (mem_outsideCfactors (Finset.singleton_subset_iff.mpr hw) ⟨w, Finset.mem_singleton_self w⟩)
      have hSD : ({v1} : Finset (VStar G {v})) ⊆ G1.ancIn PT1 (XT1 ∩ PT1) := by
        rw [Finset.inter_eq_left.mpr hXT1, Finset.singleton_subset_iff]; exact hvAT1
      obtain ⟨p, hp, _⟩ := admg_disjunction_TC_core hS1 (TCDerivable.mono hsub_out hd) hSD
      exact Finset.notMem_empty p hp
    exact zero_input_sigma_one_not_PGIdentifiable (G := G1) v1 hXT1 hnot0 hid0

/-- **HEADLINE BREAKTHROUGH — Full Multi-Input `σ_c = 1` Completeness on ALL Semi-Markovian ADMGs
with Singleton Free C-Component `S = {v}` (Arbitrary External Bidirected Edges!):** -/
theorem admg_sigma_one_complete_singleton_S (G : SemiMarkovianGraph V U) (v : V)
    (hNoLat : NoCrossLatent G {v} (Finset.univ \ {v}))
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hout : ∀ q ∈ outsideCfactors {v}, TCDerivable G 𝒟 q.1 (Finset.univ \ q.2))
    {X_T P_T : Finset V} (hXT : X_T ⊆ P_T) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) ↔ TCDerivable G 𝒟 X_T P_T := by
  constructor
  · intro hid
    by_cases hvAT : v ∈ G.ancIn P_T X_T
    · have hS : G.IsSingleCComp {v} := ⟨⟨v, Finset.mem_singleton_self _⟩,
        fun a ha b hb => by
          rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
          exact G.mem_ccompOf_iff.mpr ⟨Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩⟩
      have hSD : ({v} : Finset V) ⊆ G.ancIn P_T X_T := Finset.singleton_subset_iff.mpr hvAT
      have hout_sem : ∀ q ∈ outsideCfactors {v}, PGIdentifiable G 𝒟 q.1 q.2 := by
        intro q hq
        have h := TCDerivable.sound (hout q hq)
        simpa [compl_compl''] using h
      obtain ⟨p, hp, _, hid_p⟩ := (admg_sigma_one_disjunction_semantic hS hNoLat hout_sem hXT hSD).mp hid
      rcases p with ⟨X_E, Y_E⟩
      have hXE : X_E ⊆ Finset.univ \ Y_E := fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp (hDisj _ hp) hw⟩
      have hYE : Y_E = Finset.univ \ (Finset.univ \ Y_E) := (compl_compl'' Y_E).symm
      rw [hYE] at hid_p
      have hder_p := admg_singleInput_sigmaOne_complete_singleton_S G v hNoLat hXE hXT hvAT hid_p
      rw [← hYE] at hder_p
      exact (admg_sigma_one_disjunction_TC hS hout hXT hSD).mpr ⟨(X_E, Y_E), hp, hder_p⟩
    · -- `v ∉ G.ancIn P_T X_T`: derivable directly from `outsideCfactors {v}` + `canon_up`!
      have hdisjS : Disjoint (G.ancIn P_T X_T) {v} :=
        Finset.disjoint_singleton_right.mpr hvAT
      have hder_c := tcDerivable_of_disjoint_S hout (X := X_T) hdisjS
      rw [Finset.inter_eq_left.mpr (G.subset_ancIn hXT)] at hder_c
      exact TCDerivable.canon_up hXT hder_c
  · intro hd; exact TCDerivable.sound hd

end SingletonS

end TCADMGExplicitization
end Causality
