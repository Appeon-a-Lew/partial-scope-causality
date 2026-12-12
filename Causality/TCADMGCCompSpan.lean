import Causality.TCADMGExplicitization

/-!
# Multi-Term Walsh C-Component Span Lemma & Direct `O3_in_S` Refutation (`TCADMGCCompSpan`)

Let `G` be any semi-Markovian ADMG on `(V, U)` whose bidirected edges are all internal to a single
c-component `S` (`hS : G.IsSingleCComp S`, `hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S`) —
in particular, the explicitized graph `G_ex G₀ S₀` of `TCADMGExplicitization`.

## Main results
1. **`evalNet_span_of_PGIdentifiable_ccomp`**:
   For ANY domain sizes `sz ≥ 2`, ANY purely Markovian strictly positive `fBase : StochTable G (finDom sz hsz)`,
   and ANY single-input `PGIdentifiable G (insert (X_E, V \ P_E) (cptInputs S)) X_T (V \ P_T)` with
   `S ⊆ P_E` and `S ⊆ P_T`, there exist fixed row weights `α : RowE → ℝ` such that for **EVERY**
   family of local zero-sum tables `δ : V → ObsAssign (finDom sz hsz) → ℝ` (`∀ s ∈ S, TLoc G s (δ s)`):
   `evalNet P_T U_T (fBase[S ↦ δ]) obsZero = ∑ r, α r * evalNet P_E U_E (fBase[S ↦ δ]) (extRow obsZero r)`.
   (Proved via `DomU u := Fin M → Bool` on all `u : U` — no spanning tree required, using only
   connectedness `G.IsSingleCComp S` and `TCTreeClamping.exists_row_comb_of_ker_subset`!)
2. **`refute_O3_in_S`**:
   Direct binary (`sz ≡ 2`) refutation of `(O3)` when `q ∈ (P_E \ X_E) \ P_T` has a child `b ∈ S`,
   using `evalNet_span_of_PGIdentifiable_ccomp` + `evalNet_pos_of_zero_barrier`.
-/

open scoped BigOperators

namespace Causality
namespace TCADMGCCompSpan

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne TCTreeClamping TCWalkEngine
open TCSigmaOneCompleteAllDAGs GenericID GenericID.Criterion GenericID.Realisability

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

section CCompSpan

private lemma chiB_mul_self (b : Bool) : chiB b * chiB b = 1 := by
  cases b <;> simp [chiB]

/-- If `f : S → α` takes the same value at both endpoints of every `u : U` (with `G.IsSingleCComp S`),
then `f` is constant on `S`! -/
private lemma const_of_eq_on_biEdges {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : G.IsSingleCComp S) {α : Type*} (f : S → α)
    (heq : ∀ (u : U) (h1 : G.uChild₁ u ∈ S) (h2 : G.uChild₂ u ∈ S),
      f ⟨G.uChild₁ u, h1⟩ = f ⟨G.uChild₂ u, h2⟩) :
    ∀ (a b : S), f a = f b := by
  intro a b
  have hpath := (G.mem_ccompOf_iff.mp (hS.2 a.val a.2 b.val b.2)).2
  have hlift : ∀ z, Relation.ReflTransGen (G.biAdjIn S) a.val z → ∀ hz : z ∈ S, f a = f ⟨z, hz⟩ := by
    intro z hp; induction hp with
    | refl => intro _; rfl
    | @tail c d _ hcd ih =>
      intro hdS
      rcases hcd with ⟨hcS, _, u, hu⟩
      rw [ih hcS]
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; exact heq u hcS hdS
      · subst h1; subst h2; exact (heq u hdS hcS).symm
  exact hlift b.val hpath b.2

/-- Strictly positive multi-term Walsh c-component model with `DomU u := Fin M → Bool`. -/
private noncomputable def ccompModel {G : SemiMarkovianGraph V U} {S : Finset V}
    (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {D : ObsDomain V} (fBase : StochTable G D)
    {M : ℕ} (δ : Fin M → V → ObsAssign D → ℝ)
    (hloc : ∀ m, ∀ s ∈ S, TLoc G s (δ m s))
    (s₀ : V) (ε : ℝ) (hε_pos : 0 < ε)
    (hε_bd : ∀ s ∈ S, ∀ o, ε * ∑ m : Fin M, |δ m s o| ≤ (1 / 2 : ℝ) * fBase.val s o)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    CausalModel G D where
  DomU _ := Fin M → Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨fun _ => false⟩
  pU _ _ := (1 / 2 : ℝ) ^ M
  pU_nonneg _ _ := by positivity
  pU_sum_one _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  pV w o l :=
    if w ∈ S then
      fBase.val w o +
        (if w = s₀ then sgn * ε else ε) *
          ∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o
    else fBase.val w o
  pV_nonneg w o l := by
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte]
      have hcoef : |if w = s₀ then sgn * ε else ε| = ε := by
        split_ifs
        · rw [abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
        · exact abs_of_pos hε_pos
      have hsum_le : |∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o| ≤
          ∑ m : Fin M, |δ m w o| := by
        calc |∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o|
            ≤ ∑ m : Fin M, |(∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ m : Fin M, |δ m w o| := by
              apply Finset.sum_congr rfl; intro m _
              rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun u _ => abs_chiB _), one_mul]
      have hprod_le : |(if w = s₀ then sgn * ε else ε) *
          ∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o| ≤
          (1 / 2 : ℝ) * fBase.val w o := by
        rw [abs_mul, hcoef]
        exact (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hε_pos)).trans (hε_bd w hw o)
      have hge := (abs_le.mp hprod_le).1
      linarith [fBase.pos w o]
    · simp only [hw, ↓reduceIte]; exact le_of_lt (fBase.pos w o)
  pV_local w o₁ o₂ l₁ l₂ hw hdir hlat := by
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte]
      rw [fBase.local_eq w o₁ o₂ hw hdir]
      congr 1; congr 1
      apply Finset.sum_congr rfl; intro m _
      refine congrArg₂ (· * ·) ?_ ?_
      · apply Finset.prod_congr rfl; intro u hu
        rw [hlat u (Finset.mem_filter.mp hu).2]
      · exact (hloc m w hwS).1 o₁ o₂ hw hdir
    · simp only [hwS, ↓reduceIte]; exact fBase.local_eq w o₁ o₂ hw hdir
  pV_sum_one w o l := by
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte, Finset.sum_add_distrib, fBase.sum_one w o, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have h0 : ∀ m : Fin M,
          ∑ x : D.Dom w, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) *
            δ m w (Function.update o w x) = 0 := by
        intro m
        rw [← Finset.mul_sum, (hloc m w hwS).2 o, mul_zero]
      simp [h0]
    · simp only [hwS, ↓reduceIte]; exact fBase.sum_one w o

private lemma ccompModel_pos {G : SemiMarkovianGraph V U} {S : Finset V}
    (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {D : ObsDomain V} (fBase : StochTable G D)
    {M : ℕ} (δ : Fin M → V → ObsAssign D → ℝ)
    (hloc : ∀ m, ∀ s ∈ S, TLoc G s (δ m s))
    (s₀ : V) (ε : ℝ) (hε_pos : 0 < ε)
    (hε_bd : ∀ s ∈ S, ∀ o, ε * ∑ m : Fin M, |δ m s o| ≤ (1 / 2 : ℝ) * fBase.val s o)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    (ccompModel hU_in fBase δ hloc s₀ ε hε_pos hε_bd sgn hsgn).IsPositive := by
  intro o
  unfold CausalModel.Pobs CausalModel.Q
  apply Finset.sum_pos
  · intro l _
    refine mul_pos (Finset.prod_pos fun w _ => ?_) (Finset.prod_pos fun u _ => by dsimp only [ccompModel]; positivity)
    dsimp only [ccompModel]
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte]
      have hcoef : |if w = s₀ then sgn * ε else ε| = ε := by
        split_ifs
        · rw [abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
        · exact abs_of_pos hε_pos
      have hsum_le : |∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o| ≤
          ∑ m : Fin M, |δ m w o| := by
        calc |∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o|
            ≤ ∑ m : Fin M, |(∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ m : Fin M, |δ m w o| := by
              apply Finset.sum_congr rfl; intro m _
              rw [abs_mul, Finset.abs_prod, Finset.prod_eq_one (fun u _ => abs_chiB _), one_mul]
      have hprod_le : |(if w = s₀ then sgn * ε else ε) *
          ∑ m : Fin M, (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u w), chiB (l u m)) * δ m w o| ≤
          (1 / 2 : ℝ) * fBase.val w o := by
        rw [abs_mul, hcoef]
        exact (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hε_pos)).trans (hε_bd w hw o)
      have hge := (abs_le.mp hprod_le).1
      linarith [fBase.pos w o]
    · simp only [hw, ↓reduceIte]; exact fBase.pos w o
  · exact Finset.univ_nonempty

/-- Exact formula for `(ccompModel ... sgn).Q P o` when `S ⊆ P`! -/
private lemma ccompModel_Q_eq {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {D : ObsDomain V} (fBase : StochTable G D)
    {M : ℕ} (δ : Fin M → V → ObsAssign D → ℝ)
    (hloc : ∀ m, ∀ s ∈ S, TLoc G s (δ m s))
    {s₀ : V} (hs₀ : s₀ ∈ S) (ε : ℝ) (hε_pos : 0 < ε)
    (hε_bd : ∀ s ∈ S, ∀ o, ε * ∑ m : Fin M, |δ m s o| ≤ (1 / 2 : ℝ) * fBase.val s o)
    (sgn : ℝ) (hsgn : |sgn| = 1)
    {P : Finset V} (hSP : S ⊆ P) (o : ObsAssign D) :
    (ccompModel hU_in fBase δ hloc s₀ ε hε_pos hε_bd sgn hsgn).Q P o =
      (∏ w ∈ P, fBase.val w o) +
      sgn * ε ^ S.card * (∑ m : Fin M, ∏ s ∈ S, δ m s o) * (∏ w ∈ P \ S, fBase.val w o) := by
  let Mod := ccompModel hU_in fBase δ hloc s₀ ε hε_pos hε_bd sgn hsgn
  let term : S → Option (Fin M) → (U → Fin M → Bool) → ℝ := fun s opt l =>
    match opt with
    | none => fBase.val s.val o
    | some m =>
      (if s.val = s₀ then sgn * ε else ε) *
        (∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u s.val), chiB (l u m)) * δ m s.val o
  have hpV_S : ∀ (s : S) (l : U → Fin M → Bool), Mod.pV s.val o l = ∑ opt : Option (Fin M), term s opt l := by
    intro s l
    rw [Fintype.sum_option]
    dsimp only [Mod, ccompModel, term]
    rw [if_pos s.2, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro m _; ring
  have hPU_const : ∀ l : U → Fin M → Bool,
      ∏ u : U, Mod.pU u (l u) = (1 / 2 : ℝ) ^ (Fintype.card U * M) := by
    intro l
    change ∏ _u : U, (1 / 2 : ℝ) ^ M = _
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  have hPV_split : ∀ l : U → Fin M → Bool,
      ∏ w ∈ P, Mod.pV w o l =
      (∏ w ∈ P \ S, fBase.val w o) * ∑ f : S → Option (Fin M), ∏ s : S, term s (f s) l := by
    intro l
    rw [← Finset.prod_sdiff hSP]
    refine congrArg₂ (· * ·) ?_ ?_
    · apply Finset.prod_congr rfl; intro w hw
      dsimp only [Mod, ccompModel]; rw [if_neg (Finset.mem_sdiff.mp hw).2]
    · rw [← Finset.prod_coe_sort S]
      have h1 : ∏ s : S, Mod.pV s.val o l = ∏ s : S, ∑ opt : Option (Fin M), term s opt l :=
        Finset.prod_congr rfl (fun s _ => hpV_S s l)
      rw [h1, Fintype.prod_sum]
  have hQ_swap : Mod.Q P o =
      (∏ w ∈ P \ S, fBase.val w o) * (1 / 2 : ℝ) ^ (Fintype.card U * M) *
      ∑ f : S → Option (Fin M), ∑ l : U → Fin M → Bool, ∏ s : S, term s (f s) l := by
    unfold CausalModel.Q
    change ∑ l : U → Fin M → Bool, (∏ w ∈ P, Mod.pV w o l) * (∏ u : U, Mod.pU u (l u)) = _
    simp_rw [hPV_split, hPU_const]
    rw [Finset.mul_sum]
    trans (∑ l : U → Fin M → Bool, ∑ f : S → Option (Fin M),
      (∏ w ∈ P \ S, fBase.val w o) * (1 / 2 : ℝ) ^ (Fintype.card U * M) * ∏ s : S, term s (f s) l)
    · apply Finset.sum_congr rfl; intro l _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro f _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f _
      rw [Finset.mul_sum]
  -- Case 1: Any non-constant `f : S → Option (Fin M)` averages to `0` over `l`!
  have hnonconst_zero : ∀ f : S → Option (Fin M),
      (¬ ∃ opt : Option (Fin M), f = fun _ => opt) →
      ∑ l : U → Fin M → Bool, ∏ s : S, term s (f s) l = 0 := by
    intro f hnc
    have hex_edge : ∃ u₀ : U, f ⟨G.uChild₁ u₀, (hU_in u₀).1⟩ ≠ f ⟨G.uChild₂ u₀, (hU_in u₀).2⟩ := by
      by_contra hall
      push Not at hall
      apply hnc
      refine ⟨f ⟨s₀, hs₀⟩, funext fun s => ?_⟩
      exact (const_of_eq_on_biEdges hS f (fun u _ _ => hall u) ⟨s₀, hs₀⟩ s).symm
    obtain ⟨u₀, hu₀_ne⟩ := hex_edge
    let c1 : S := ⟨G.uChild₁ u₀, (hU_in u₀).1⟩
    let c2 : S := ⟨G.uChild₂ u₀, (hU_in u₀).2⟩
    have hc12 : c1 ≠ c2 := fun e => G.uChild_ne u₀ (congrArg Subtype.val e)
    -- At least one of `f c1`, `f c2` is `some m₀` while the other is `≠ some m₀`!
    have hex_m : ∃ m₀ : Fin M, (f c1 = some m₀ ∧ f c2 ≠ some m₀) ∨ (f c2 = some m₀ ∧ f c1 ≠ some m₀) := by
      cases h1 : f c1 with
      | none =>
        cases h2 : f c2 with
        | none => exact absurd (h1.trans h2.symm) hu₀_ne
        | some m => exact ⟨m, Or.inr ⟨rfl, by simp [h1]⟩⟩
      | some m =>
        exact ⟨m, Or.inl ⟨rfl, fun h2 => hu₀_ne (h1.trans h2.symm)⟩⟩
    obtain ⟨m₀, hm₀⟩ := hex_m
    -- Pick the unique endpoint `s_flip ∈ {c1, c2}` with `f s_flip = some m₀`!
    let s_flip : S := if f c1 = some m₀ then c1 else c2
    have hs_flip_eq : f s_flip = some m₀ := by
      rcases hm₀ with ⟨h1, _⟩ | ⟨h2, h1⟩
      · simp [s_flip, h1]
      · simp [s_flip, h1, h2]
    have hs_flip_child : G.uHasChild u₀ s_flip.val := by
      dsimp only [s_flip]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hother_ne : ∀ s : S, s ≠ s_flip → G.uHasChild u₀ s.val → f s ≠ some m₀ := by
      intro s hne hch
      have hs_cases : s = c1 ∨ s = c2 := by
        rcases hch with h1 | h2
        · exact Or.inl (Subtype.ext h1.symm)
        · exact Or.inr (Subtype.ext h2.symm)
      rcases hm₀ with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · have hsf : s_flip = c1 := by simp [s_flip, h1]
        rcases hs_cases with rfl | rfl
        · exact absurd hsf.symm hne
        · exact h2
      · have hsf : s_flip = c2 := by simp [s_flip, h1]
        rcases hs_cases with rfl | rfl
        · exact h1
        · exact absurd hsf.symm hne
    -- Involution flipping the single latent bit `l u₀ m₀`!
    let flipL : (U → Fin M → Bool) ≃ (U → Fin M → Bool) :=
      { toFun := fun l u m => if u = u₀ ∧ m = m₀ then !(l u m) else l u m
        invFun := fun l u m => if u = u₀ ∧ m = m₀ then !(l u m) else l u m
        left_inv := fun l => by funext u m; by_cases h : u = u₀ ∧ m = m₀ <;> simp [h]
        right_inv := fun l => by funext u m; by_cases h : u = u₀ ∧ m = m₀ <;> simp [h] }
    apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flipL
    intro l
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s_flip),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s_flip)]
    have hflip_s : term s_flip (f s_flip) (flipL l) = -term s_flip (f s_flip) l := by
      rw [hs_flip_eq]; dsimp only [term]
      have hu0_mem : u₀ ∈ Finset.univ.filter (fun u : U => G.uHasChild u s_flip.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_flip_child⟩
      rw [← Finset.mul_prod_erase _ _ hu0_mem, ← Finset.mul_prod_erase _ _ hu0_mem]
      have h1 : chiB (flipL l u₀ m₀) = -chiB (l u₀ m₀) := by simp [flipL, chiB_not]
      have h2 : ∏ u ∈ (Finset.univ.filter (fun u : U => G.uHasChild u s_flip.val)).erase u₀, chiB (flipL l u m₀) =
          ∏ u ∈ (Finset.univ.filter (fun u : U => G.uHasChild u s_flip.val)).erase u₀, chiB (l u m₀) :=
        Finset.prod_congr rfl (fun u hu => by simp [flipL, Finset.ne_of_mem_erase hu])
      rw [h1, h2]; ring
    have hrest_eq : ∏ s ∈ Finset.univ.erase s_flip, term s (f s) (flipL l) =
        ∏ s ∈ Finset.univ.erase s_flip, term s (f s) l := by
      apply Finset.prod_congr rfl; intro s hs
      have hne : s ≠ s_flip := Finset.ne_of_mem_erase hs
      cases hfs : f s with
      | none => rfl
      | some m =>
        dsimp only [term]
        congr 1; congr 1
        apply Finset.prod_congr rfl; intro u hu
        have hch : G.uHasChild u s.val := (Finset.mem_filter.mp hu).2
        by_cases hcond : u = u₀ ∧ m = m₀
        · exfalso; exact hother_ne s hne (hcond.1 ▸ hch) (hfs.trans (congrArg some hcond.2))
        · simp [flipL, hcond]
    rw [hflip_s, hrest_eq]; ring
  -- Case 2: Constant `none`!
  have hconst_none : ∑ l : U → Fin M → Bool, ∏ s : S, term s none l =
      (2 : ℝ) ^ (Fintype.card U * M) * ∏ s ∈ S, fBase.val s o := by
    simp only [term, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [mul_comm M (Fintype.card U)]
    congr 1
    exact Finset.prod_coe_sort S (fun s => fBase.val s o)
  -- Case 3: Constant `some m`!
  have hconst_some : ∀ m : Fin M, ∑ l : U → Fin M → Bool, ∏ s : S, term s (some m) l =
      (2 : ℝ) ^ (Fintype.card U * M) * (sgn * ε ^ S.card * ∏ s ∈ S, δ m s o) := by
    intro m
    have hprod_l : ∀ l : U → Fin M → Bool,
        ∏ s : S, term s (some m) l = sgn * ε ^ S.card * ∏ s ∈ S, δ m s o := by
      intro l
      dsimp only [term]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hchi_one : ∏ s : S, ∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u s.val), chiB (l u m) = 1 := by
        have hrew : ∏ s : S, ∏ u ∈ Finset.univ.filter (fun u : U => G.uHasChild u s.val), chiB (l u m) =
            ∏ s : S, ∏ u : U, if G.uHasChild u s.val then chiB (l u m) else 1 :=
          Finset.prod_congr rfl (fun s _ => Finset.prod_filter _ _)
        rw [hrew, Finset.prod_comm]
        apply Finset.prod_eq_one; intro u _
        let c1 : S := ⟨G.uChild₁ u, (hU_in u).1⟩
        let c2 : S := ⟨G.uChild₂ u, (hU_in u).2⟩
        have hc12 : c1 ≠ c2 := fun e => G.uChild_ne u (congrArg Subtype.val e)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c1),
          ← Finset.mul_prod_erase (Finset.univ.erase c1) _ (Finset.mem_erase.mpr ⟨hc12.symm, Finset.mem_univ c2⟩)]
        have h1 : (if G.uHasChild u c1.val then chiB (l u m) else 1) = chiB (l u m) := if_pos (Or.inl rfl)
        have h2 : (if G.uHasChild u c2.val then chiB (l u m) else 1) = chiB (l u m) := if_pos (Or.inr rfl)
        have hrest : ∏ s ∈ (Finset.univ.erase c1).erase c2,
            (if G.uHasChild u s.val then chiB (l u m) else (1 : ℝ)) = 1 := by
          apply Finset.prod_eq_one; intro s hs
          have hne2 : s ≠ c2 := Finset.ne_of_mem_erase hs
          have hne1 : s ≠ c1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
          have hnot : ¬ G.uHasChild u s.val := by
            rintro (h | h)
            · exact hne1 (Subtype.ext h.symm)
            · exact hne2 (Subtype.ext h.symm)
          exact if_neg hnot
        rw [h1, h2, hrest, mul_one, chiB_mul_self]
      have hcoef : ∏ s : S, (if s.val = s₀ then sgn * ε else ε) = sgn * ε ^ S.card := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨s₀, hs₀⟩ : S))]
        have h1 : (if (⟨s₀, hs₀⟩ : S).val = s₀ then sgn * ε else ε) = sgn * ε := if_pos rfl
        have h2 : ∏ s ∈ Finset.univ.erase (⟨s₀, hs₀⟩ : S), (if s.val = s₀ then sgn * ε else ε) =
            ε ^ (S.card - 1) := by
          have heq : ∏ s ∈ Finset.univ.erase (⟨s₀, hs₀⟩ : S), (if s.val = s₀ then sgn * ε else ε) =
              ∏ _s ∈ Finset.univ.erase (⟨s₀, hs₀⟩ : S), ε :=
            Finset.prod_congr rfl (fun s hs => if_neg (fun e => Finset.ne_of_mem_erase hs (Subtype.ext e)))
          rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
        rw [h1, h2]
        have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨s₀, hs₀⟩
        have hpow : ε * ε ^ (S.card - 1) = ε ^ S.card := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [mul_assoc, hpow]
      rw [hchi_one, mul_one, hcoef]
      congr 1
      exact Finset.prod_coe_sort S (fun s => δ m s o)
    simp_rw [hprod_l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    rw [mul_comm M (Fintype.card U)]
  -- Sum over `f : S → Option (Fin M)`: restrict to constant functions!
  let constSet : Finset (S → Option (Fin M)) := Finset.univ.image (fun opt : Option (Fin M) => fun _ : S => opt)
  have hsum_f : ∑ f : S → Option (Fin M), ∑ l : U → Fin M → Bool, ∏ s : S, term s (f s) l =
      (2 : ℝ) ^ (Fintype.card U * M) *
      ((∏ s ∈ S, fBase.val s o) + sgn * ε ^ S.card * ∑ m : Fin M, ∏ s ∈ S, δ m s o) := by
    rw [← Finset.sum_subset (Finset.subset_univ constSet)]
    · rw [Finset.sum_image (fun a _ b _ hab => congrFun hab ⟨s₀, hs₀⟩)]
      rw [Fintype.sum_option, hconst_none]
      simp_rw [hconst_some, ← Finset.mul_sum, ← mul_add]
    · intro f _ hf
      apply hnonconst_zero f
      rintro ⟨opt, rfl⟩
      exact hf (Finset.mem_image.mpr ⟨opt, Finset.mem_univ _, rfl⟩)
  rw [hQ_swap, hsum_f]
  have hcancel : (1 / 2 : ℝ) ^ (Fintype.card U * M) * (2 : ℝ) ^ (Fintype.card U * M) = 1 := by
    rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
  have hP_prod : (∏ w ∈ P \ S, fBase.val w o) * (∏ s ∈ S, fBase.val s o) = ∏ w ∈ P, fBase.val w o :=
    Finset.prod_sdiff hSP
  calc (∏ w ∈ P \ S, fBase.val w o) * (1 / 2 : ℝ) ^ (Fintype.card U * M) *
        ((2 : ℝ) ^ (Fintype.card U * M) *
          ((∏ s ∈ S, fBase.val s o) + sgn * ε ^ S.card * ∑ m : Fin M, ∏ s ∈ S, δ m s o))
      = (∏ w ∈ P \ S, fBase.val w o) * ((1 / 2 : ℝ) ^ (Fintype.card U * M) * (2 : ℝ) ^ (Fintype.card U * M)) *
        ((∏ s ∈ S, fBase.val s o) + sgn * ε ^ S.card * ∑ m : Fin M, ∏ s ∈ S, δ m s o) := by ring
    _ = (∏ w ∈ P \ S, fBase.val w o) * (∏ s ∈ S, fBase.val s o) +
        sgn * ε ^ S.card * (∑ m : Fin M, ∏ s ∈ S, δ m s o) * (∏ w ∈ P \ S, fBase.val w o) := by
        rw [hcancel, mul_one]; ring
    _ = _ := by rw [hP_prod]

/-- **Theorem 1 (`evalNet_span_of_PGIdentifiable_ccomp`):**
Multi-term Walsh c-component span lemma: for ANY ADMG `G` whose latents are all inside a single
c-component `S`, `PGIdentifiable G (insert (X_E, V \ P_E) (cptInputs S)) X_T (V \ P_T)` implies
a fixed `ℝ`-linear row-span equation for ALL local zero-sum tables `(δ_s)_{s ∈ S}`! -/
theorem evalNet_span_of_PGIdentifiable_ccomp {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {sz : V → ℕ} (hsz : ∀ w, 2 ≤ sz w)
    (fBase : StochTable G (finDom sz hsz))
    {X_E P_E X_T P_T : Finset V} (hSE : S ⊆ P_E) (hST : S ⊆ P_T)
    (hid : PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S)) X_T (Finset.univ \ P_T)) :
    ∃ α : RowAssign (finDom sz hsz) (X_E ∪ (Finset.univ \ P_E)) → ℝ,
      ∀ (δ : V → ObsAssign (finDom sz hsz) → ℝ), (∀ s ∈ S, TLoc G s (δ s)) →
        evalNet P_T (X_T ∪ (Finset.univ \ P_T))
          (fun w o => if w ∈ S then δ w o else fBase.val w o) (obsZero hsz) =
        ∑ r, α r * evalNet P_E (X_E ∪ (Finset.univ \ P_E))
          (fun w o => if w ∈ S then δ w o else fBase.val w o) (extRow (obsZero hsz) r) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS.1
  let D := finDom sz hsz
  -- Generator set `Gen` of `W_S`: products `∏_{s ∈ S} δ s o` over local zero-sum `δ`!
  let Gen : Set (ObsAssign D → ℝ) :=
    { g | ∃ δ : V → ObsAssign D → ℝ, (∀ s ∈ S, TLoc G s (δ s)) ∧ g = fun o => ∏ s ∈ S, δ s o }
  let W_S : Submodule ℝ (ObsAssign D → ℝ) := Submodule.span ℝ Gen
  -- Linear functional `L X P xFix` on `W_S`!
  let L : Finset V → Finset V → ObsAssign D → (W_S →ₗ[ℝ] ℝ) := fun X P xFix =>
    { toFun := fun g =>
        ∑ o : ObsAssign D, (if AgreeOn (X ∪ (Finset.univ \ P)) o xFix then (1 : ℝ) else 0) *
          (g.val o * ∏ w ∈ P \ S, fBase.val w o)
      map_add' := fun g₁ g₂ => by
        simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro o _; ring
      map_smul' := fun c g => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o _; ring }
  -- Kernel inclusion: if `∀ r, L X_E P_E (extRow obsZero r) g = 0`, then `L X_T P_T obsZero g = 0`!
  have hker : ∀ g : W_S,
      (∀ r : RowAssign D (X_E ∪ (Finset.univ \ P_E)), L X_E P_E (extRow (obsZero hsz) r) g = 0) →
      L X_T P_T (obsZero hsz) g = 0 := by
    intro g hgE
    -- Represent `g.val = ∑ m : Fin M, ∏ s ∈ S, δ m s`!
    obtain ⟨c, suppF, hsuppGen, _, hcg⟩ := Submodule.mem_span_iff_exists_finset_subset.mp g.2
    let M : ℕ := Fintype.card suppF
    let eM : Fin M ≃ suppF := (Fintype.equivFin suppF).symm
    have heq_gen : ∀ m : Fin M, ∃ δm : V → ObsAssign D → ℝ,
        (∀ s ∈ S, TLoc G s (δm s)) ∧ (eM m).val = fun o => ∏ s ∈ S, δm s o :=
      fun m => hsuppGen (eM m).2
    -- Absorb scalar `c (eM m)` into `s₀` so `g.val o = ∑ m : Fin M, ∏ s ∈ S, δ m s o`!
    let δ : Fin M → V → ObsAssign D → ℝ := fun m w o =>
      if w = s₀ then c (eM m).val * (heq_gen m).choose w o else (heq_gen m).choose w o
    have hloc : ∀ m, ∀ s ∈ S, TLoc G s (δ m s) := by
      intro m s hs
      have h0 := (heq_gen m).choose_spec.1 s hs
      by_cases hss0 : s = s₀
      · subst hss0
        refine ⟨fun o₁ o₂ hw hdir => by simp only [δ, ↓reduceIte]; rw [h0.1 o₁ o₂ hw hdir],
          fun o => by simp only [δ, ↓reduceIte, ← Finset.mul_sum, h0.2 o, mul_zero]⟩
      · refine ⟨fun o₁ o₂ hw hdir => by simp only [δ, hss0, ↓reduceIte]; exact h0.1 o₁ o₂ hw hdir,
          fun o => by simp only [δ, hss0, ↓reduceIte]; exact h0.2 o⟩
    have hg_eq : ∀ o : ObsAssign D, g.val o = ∑ m : Fin M, ∏ s ∈ S, δ m s o := by
      intro o
      have h1 := congrFun hcg.symm o
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, ← Finset.sum_coe_sort suppF (fun a => c a * a o), ← Equiv.sum_comp eM]
      apply Finset.sum_congr rfl; intro m _
      have hgen_m := congrFun (heq_gen m).choose_spec.2 o
      rw [hgen_m, ← Finset.mul_prod_erase S _ hs₀, ← Finset.mul_prod_erase S _ hs₀]
      have h1' : δ m s₀ o = c (eM m).val * (heq_gen m).choose s₀ o := if_pos rfl
      have h2' : ∏ s ∈ S.erase s₀, δ m s o = ∏ s ∈ S.erase s₀, (heq_gen m).choose s o :=
        Finset.prod_congr rfl (fun s hs => if_neg (Finset.ne_of_mem_erase hs))
      rw [h1', h2']; ring
    -- Choose tiny `ε > 0`!
    haveI : Nonempty (S × ObsAssign D) := ⟨(⟨s₀, hs₀⟩, obsZero hsz)⟩
    let B_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun p : S × ObsAssign D => ∑ m : Fin M, |δ m p.1.val p.2|) + 1
    have hB_pos : 0 < B_max := by
      have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun p : S × ObsAssign D => ∑ m : Fin M, |δ m p.1.val p.2|) := by
        have h1 : (0 : ℝ) ≤ ∑ m : Fin M, |δ m s₀ (obsZero hsz)| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        exact h1.trans (Finset.le_sup' (f := fun p : S × ObsAssign D => ∑ m : Fin M, |δ m p.1.val p.2|)
          (Finset.mem_univ (⟨s₀, hs₀⟩, obsZero hsz)))
      linarith
    let fMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × ObsAssign D => fBase.val p.1.val p.2)
    have hfMin_pos : 0 < fMin := by
      rw [Finset.lt_inf'_iff]; intro p _; exact fBase.pos p.1.val p.2
    let ε : ℝ := fMin / (2 * B_max)
    have hε_pos : 0 < ε := by positivity
    have hε_bd : ∀ s ∈ S, ∀ o, ε * ∑ m : Fin M, |δ m s o| ≤ (1 / 2 : ℝ) * fBase.val s o := by
      intro s hs o
      have hsum_le : ∑ m : Fin M, |δ m s o| ≤ B_max := by
        have h1 := Finset.le_sup' (f := fun p : S × ObsAssign D => ∑ m : Fin M, |δ m p.1.val p.2|)
          (Finset.mem_univ (⟨s, hs⟩, o))
        linarith
      have hf_ge : fMin ≤ fBase.val s o :=
        Finset.inf'_le (f := fun p : S × ObsAssign D => fBase.val p.1.val p.2) (Finset.mem_univ (⟨s, hs⟩, o))
      calc ε * ∑ m : Fin M, |δ m s o|
          ≤ (fMin / (2 * B_max)) * B_max := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hε_pos)
        _ = (1 / 2 : ℝ) * fMin := by field_simp
        _ ≤ (1 / 2 : ℝ) * fBase.val s o := by linarith
    let M_pos := ccompModel hU_in fBase δ hloc s₀ ε hε_pos hε_bd 1 (by norm_num)
    let M_neg := ccompModel hU_in fBase δ hloc s₀ ε hε_pos hε_bd (-1) (by norm_num)
    -- Difference of `QXY` equals `2 * ε^|S| * L X P xFix g`!
    have hQXY_diff : ∀ {X P : Finset V}, S ⊆ P → ∀ xFix : ObsAssign D,
        M_pos.QXY X (Finset.univ \ P) xFix - M_neg.QXY X (Finset.univ \ P) xFix =
        2 * ε ^ S.card * L X P xFix g := by
      intro X P hSP xFix
      unfold CausalModel.QXY
      rw [compl_compl'', ← Finset.sum_sub_distrib]
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o _
      by_cases hag : AgreeOn (X ∪ (Finset.univ \ P)) o xFix
      · simp only [hag, ↓reduceIte, one_mul]
        rw [ccompModel_Q_eq hS hU_in fBase δ hloc hs₀ ε hε_pos hε_bd 1 (by norm_num) hSP o,
          ccompModel_Q_eq hS hU_in fBase δ hloc hs₀ ε hε_pos hε_bd (-1) (by norm_num) hSP o,
          hg_eq o]
        ring
      · simp [hag]
    -- `M_pos` and `M_neg` agree on `insert (X_E, univ \ P_E) (cptInputs S)`!
    have heq_in : ∀ q ∈ insert (X_E, Finset.univ \ P_E) (cptInputs S), ∀ obs : ObsAssign D,
        M_pos.QXY q.1 q.2 obs = M_neg.QXY q.1 q.2 obs := by
      intro q hq obs
      rcases Finset.mem_insert.mp hq with rfl | hqC
      · -- `(X_E, univ \ P_E)`: project `obs` to `r : RowAssign D U_E`!
        let r : RowAssign D (X_E ∪ (Finset.univ \ P_E)) := fun w => obs w.val
        have hL_eq : L X_E P_E obs g = L X_E P_E (extRow (obsZero hsz) r) g := by
          dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
          apply Finset.sum_congr rfl; intro o _
          have hiff : AgreeOn (X_E ∪ (Finset.univ \ P_E)) o obs ↔
              AgreeOn (X_E ∪ (Finset.univ \ P_E)) o (extRow (obsZero hsz) r) := by
            constructor <;> intro h w hw
            · simpa [extRow, r, hw] using h w hw
            · simpa [extRow, r, hw] using h w hw
          simp only [hiff]
        have hdiff := hQXY_diff (X := X_E) hSE obs
        rw [hL_eq, hgE r, mul_zero] at hdiff
        linarith
      · -- `q ∈ cptInputs S`: `q = ({w}, univ \ {w})` with `w ∉ S`, so `pV w` = `fBase.val w` in BOTH models!
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hqC
        have hwNotS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        unfold CausalModel.QXY CausalModel.Q
        rw [compl_compl'']
        apply Finset.sum_congr rfl; intro o' _
        apply Finset.sum_congr rfl; intro l _
        simp only [Finset.prod_singleton, M_pos, M_neg, ccompModel, hwNotS, ↓reduceIte]
    have hT_eq := hid D M_pos M_neg
      (ccompModel_pos hU_in fBase δ hloc s₀ ε hε_pos hε_bd 1 (by norm_num))
      (ccompModel_pos hU_in fBase δ hloc s₀ ε hε_pos hε_bd (-1) (by norm_num))
      heq_in (obsZero hsz)
    have hdiffT := hQXY_diff (X := X_T) hST (obsZero hsz)
    rw [hT_eq, sub_self] at hdiffT
    have h2e : (2 : ℝ) * ε ^ S.card ≠ 0 := by positivity
    exact (mul_eq_zero.mp hdiffT.symm).resolve_left h2e
  -- Invoke `exists_row_comb_of_ker_subset`!
  obtain ⟨α, hα⟩ := exists_row_comb_of_ker_subset
    (fun r => L X_E P_E (extRow (obsZero hsz) r)) (L X_T P_T (obsZero hsz)) hker
  refine ⟨α, fun δ hδ => ?_⟩
  let g : W_S := ⟨fun o => ∏ s ∈ S, δ s o, Submodule.subset_span ⟨δ, hδ, rfl⟩⟩
  have hL_eval : ∀ (X P : Finset V), S ⊆ P → ∀ xFix : ObsAssign D,
      L X P xFix g = evalNet P (X ∪ (Finset.univ \ P))
        (fun w o => if w ∈ S then δ w o else fBase.val w o) xFix := by
    intro X P hSP xFix
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, g]
    unfold evalNet
    apply Finset.sum_congr rfl; intro o _
    congr 1
    rw [← Finset.prod_sdiff hSP, mul_comm (∏ s ∈ S, δ s o)]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact Finset.prod_congr rfl (fun w hw => (if_neg (Finset.mem_sdiff.mp hw).2).symm)
    · exact Finset.prod_congr rfl (fun s hs => (if_pos hs).symm)
  have hsp := hα g
  rw [hL_eval X_T P_T hST (obsZero hsz)] at hsp
  rw [hsp]
  exact Finset.sum_congr rfl (fun r _ => by rw [hL_eval X_E P_E hSE (extRow (obsZero hsz) r)])

/-- **Theorem 2 (`refute_O3_in_S`):**
Direct binary refutation of `(O3)` when `q ∈ (P_E \ X_E) \ P_T` has a directed child `b ∈ S`! -/
theorem refute_O3_in_S {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : G.IsSingleCComp S) (hU_in : ∀ u : U, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    {X_E P_E X_T P_T : Finset V} {q b : V}
    (hSE : S ⊆ P_E) (hST : S ⊆ P_T) (hcanT : G.ancIn P_T X_T = P_T)
    (hqPE : q ∈ P_E) (hqXE : q ∉ X_E) (hqPT : q ∉ P_T)
    (hbS : b ∈ S) (hqb : G.dir q b) :
    ¬ PGIdentifiable G (insert (X_E, Finset.univ \ P_E) (cptInputs S)) X_T (Finset.univ \ P_T) := by
  intro hid
  let sz : V → ℕ := fun _ => 2
  have hsz : ∀ w, 2 ≤ sz w := fun _ => le_rfl
  let D := finDom sz hsz
  set c_fac : ℝ := 1 / 2
  set c₀ : ℝ := c_fac ^ P_T.card
  have hc₀_pos : 0 < c₀ := by positivity
  set Nobs : ℕ := Fintype.card (ObsAssign D)
  set η : ℝ := min (1 / 8 : ℝ) (c₀ / (2 * (Nobs : ℝ) + 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le18 : η ≤ 1 / 8 := min_le_left _ _
  have hη_lt_c0 : η ≤ c₀ / (2 * (Nobs : ℝ) + 2) := min_le_right _ _
  have hη1 : ∀ w, ((sz w : ℕ) : ℝ) * η < 1 / 2 := fun _ => by dsimp only [sz]; norm_num; linarith
  let fBase := noisyAndStochTable G (hsz := hsz) P_T η hη_pos hη1
  obtain ⟨α, hα⟩ := evalNet_span_of_PGIdentifiable_ccomp hS hU_in hsz fBase hSE hST hid
  -- Build local zero-sum `δ` on `S`: `δ b` multiplies by `±1` on `o q`, all other `s ∈ S` ignore `q`!
  let sgn2 : ∀ w, D.Dom w → ℝ := fun w x => if x = zeroOf hsz w then 1 else -1
  have hsum_sgn2 : ∀ w, ∑ x : D.Dom w, sgn2 w x = 0 := by
    intro w
    change ∑ x : Fin 2, (if x = ⟨0, by omega⟩ then (1 : ℝ) else -1) = 0
    rw [Fin.sum_univ_two]; norm_num
  let δ : V → ObsAssign D → ℝ := fun s o =>
    sgn2 s (o s) *
    (if s = b then sgn2 q (o q) else 1) *
    (if ∀ p ∈ P_T, G.dir p s → o p = zeroOf hsz p then 1 else 0)
  have hloc : ∀ s ∈ S, TLoc G s (δ s) := by
    intro s _
    refine ⟨fun o₁ o₂ hw hdir => ?_, fun o => ?_⟩
    · dsimp only [δ]
      have h1 : sgn2 s (o₁ s) = sgn2 s (o₂ s) := by rw [hw]
      have h2 : (if s = b then sgn2 q (o₁ q) else (1 : ℝ)) =
          (if s = b then sgn2 q (o₂ q) else 1) := by
        by_cases hsb : s = b
        · subst hsb; simp only [↓reduceIte]; rw [hdir q hqb]
        · simp [hsb]
      have h3 : (∀ p ∈ P_T, G.dir p s → o₁ p = zeroOf hsz p) ↔
          (∀ p ∈ P_T, G.dir p s → o₂ p = zeroOf hsz p) := by
        constructor <;> intro h p hp hps
        · rw [← hdir p hps]; exact h p hp hps
        · rw [hdir p hps]; exact h p hp hps
      simp only [h1, h2, h3]
    · have hqb_ne : q ≠ s → ∀ x, Function.update o s x q = o q := fun hne x => Function.update_of_ne hne x o
      have hq_ne_b : q ≠ b := fun e => hqPT (e ▸ hST hbS)
      have hfact : ∀ x : D.Dom s, δ s (Function.update o s x) =
          sgn2 s x * ((if s = b then sgn2 q (o q) else 1) *
            (if ∀ p ∈ P_T, G.dir p s → o p = zeroOf hsz p then 1 else 0)) := by
        intro x; dsimp only [δ]
        rw [Function.update_self]
        have hq_eq : (if s = b then sgn2 q (Function.update o s x q) else (1 : ℝ)) =
            (if s = b then sgn2 q (o q) else 1) := by
          by_cases hsb : s = b
          · subst hsb; simp only [↓reduceIte, Function.update_of_ne hq_ne_b]
          · simp [hsb]
        have hpa_iff : (∀ p ∈ P_T, G.dir p s → Function.update o s x p = zeroOf hsz p) ↔
            (∀ p ∈ P_T, G.dir p s → o p = zeroOf hsz p) := by
          constructor <;> intro h p hp hps
          · have hne : p ≠ s := fun e => G.acyclic s (Relation.TransGen.single (e ▸ hps))
            simpa [Function.update_of_ne hne] using h p hp hps
          · have hne : p ≠ s := fun e => G.acyclic s (Relation.TransGen.single (e ▸ hps))
            simpa [Function.update_of_ne hne] using h p hp hps
        rw [hq_eq]; simp only [hpa_iff]; ring
      simp_rw [hfact, ← Finset.sum_mul, hsum_sgn2 s, zero_mul]
  let fT : V → ObsAssign D → ℝ := fun w o => if w ∈ S then δ w o else fBase.val w o
  -- On `P_E`: `q ∈ P_E \ X_E` is summed over `Fin 2`, and `flipQ` negates ONLY `δ b`!
  have hE0 : ∀ r : RowAssign D (X_E ∪ (Finset.univ \ P_E)),
      evalNet P_E (X_E ∪ (Finset.univ \ P_E)) fT (extRow (obsZero hsz) r) = 0 := by
    intro r
    let swapQ : Fin 2 → Fin 2 := fun x => if x = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hswapQ_inv : ∀ x : Fin 2, swapQ (swapQ x) = x := by
      intro x; fin_cases x <;> decide
    let flipQ : ObsAssign D ≃ ObsAssign D :=
      { toFun := fun o => Function.update o q (swapQ (o q))
        invFun := fun o => Function.update o q (swapQ (o q))
        left_inv := fun o => by
          funext w; by_cases h : w = q
          · subst h; simp [hswapQ_inv]
          · simp [h]
        right_inv := fun o => by
          funext w; by_cases h : w = q
          · subst h; simp [hswapQ_inv]
          · simp [h] }
    have hqNotUE : q ∉ X_E ∪ (Finset.univ \ P_E) := by simp [hqXE, hqPE]
    unfold evalNet
    apply MultiInputSingleCComp.sum_eq_zero_of_equiv_neg flipQ
    intro o
    have hag_iff : AgreeOn (X_E ∪ (Finset.univ \ P_E)) (flipQ o) (extRow (obsZero hsz) r) ↔
        AgreeOn (X_E ∪ (Finset.univ \ P_E)) o (extRow (obsZero hsz) r) := by
      constructor <;> intro h w hw
      · have hwq : w ≠ q := fun e => hqNotUE (e ▸ hw)
        simpa [flipQ, Function.update_of_ne hwq] using h w hw
      · have hwq : w ≠ q := fun e => hqNotUE (e ▸ hw)
        simpa [flipQ, Function.update_of_ne hwq] using h w hw
    rw [← Finset.mul_prod_erase P_E _ (hSE hbS), ← Finset.mul_prod_erase P_E _ (hSE hbS)]
    have hneg_b : fT b (flipQ o) = -fT b o := by
      have hbq : b ≠ q := fun e => hqPT (e ▸ hST hbS)
      simp only [fT, hbS, ↓reduceIte, δ]
      have h1 : flipQ o b = o b := by simp [flipQ, hbq]
      have h2 : sgn2 q (flipQ o q) = -sgn2 q (o q) := by
        simp only [flipQ, sgn2, zeroOf, swapQ]
        have hx : o q = ⟨0, by have := hsz q; omega⟩ ∨ o q = ⟨1, by have := hsz q; omega⟩ := by
          have := (o q).isLt; dsimp only [sz] at this
          rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
          · left; exact Fin.ext (show (o q).val = 0 by omega)
          · right; exact Fin.ext h
        rcases hx with h | h <;> simp [h]
      have h3 : (∀ p ∈ P_T, G.dir p b → flipQ o p = zeroOf hsz p) ↔
          (∀ p ∈ P_T, G.dir p b → o p = zeroOf hsz p) := by
        constructor <;> intro h p hp hpb
        · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
          simpa [flipQ, Function.update_of_ne hpq] using h p hp hpb
        · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
          simpa [flipQ, Function.update_of_ne hpq] using h p hp hpb
      rw [h1, h2]; simp only [h3]; ring
    have hrest : ∏ w ∈ P_E.erase b, fT w (flipQ o) = ∏ w ∈ P_E.erase b, fT w o := by
      apply Finset.prod_congr rfl; intro w hw
      have hwb : w ≠ b := Finset.ne_of_mem_erase hw
      dsimp only [fT]
      by_cases hwS : w ∈ S
      · have hwq : w ≠ q := fun e => hqPT (e ▸ hST hwS)
        simp only [hwS, ↓reduceIte, δ, hwb]
        have h1 : flipQ o w = o w := by simp [flipQ, hwq]
        have h3 : (∀ p ∈ P_T, G.dir p w → flipQ o p = zeroOf hsz p) ↔
            (∀ p ∈ P_T, G.dir p w → o p = zeroOf hsz p) := by
          constructor <;> intro h p hp hpw
          · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
            simpa [flipQ, Function.update_of_ne hpq] using h p hp hpw
          · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
            simpa [flipQ, Function.update_of_ne hpq] using h p hp hpw
        rw [h1]; simp only [h3]
      · simp only [hwS, ↓reduceIte, fBase, noisyAndStochTable]
        by_cases hwP : w ∈ P_T
        · have hwq : w ≠ q := fun e => hqPT (e ▸ hwP)
          have h1 : flipQ o w = o w := by simp [flipQ, hwq]
          have hpa : (∀ p ∈ P_T, G.dir p w → flipQ o p = ⟨0, by have := hsz p; omega⟩) ↔
              (∀ p ∈ P_T, G.dir p w → o p = ⟨0, by have := hsz p; omega⟩) := by
            constructor <;> intro h p hp hpw
            · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
              simpa [flipQ, Function.update_of_ne hpq] using h p hp hpw
            · have hpq : p ≠ q := fun e => hqPT (e ▸ hp)
              simpa [flipQ, Function.update_of_ne hpq] using h p hp hpw
          rw [if_pos hwP, if_pos hwP, h1]; exact if_congr hpa rfl rfl
        · simp [hwP]
    simp only [hag_iff, hneg_b, hrest]; ring
  have hT_zero : evalNet P_T (X_T ∪ (Finset.univ \ P_T)) fT (obsZero hsz) = 0 := by
    rw [hα δ hloc]
    exact Finset.sum_eq_zero (fun r _ => by rw [hE0 r, mul_zero])
  -- On `P_T`: `q ∉ P_T` is fixed to `0` (`sgn2 q (o q) = +1`), so `evalNet_pos_of_zero_barrier` proves `> 0`!
  have hbound : ∀ w ∈ P_T, ∀ o, |fT w o| ≤ 1 := by
    intro w _ o; dsimp only [fT]
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte, δ, sgn2]
      split_ifs <;> norm_num
    · simp only [hwS, ↓reduceIte]; exact noisyAndStochTable_le_one G P_T η hη_pos hη1 w o
  have hobs₀_fac : ∀ w ∈ P_T, c_fac ≤ fT w (obsZero hsz) := by
    intro w hwP; dsimp only [fT]
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte, δ, sgn2]
      have hall : ∀ p ∈ P_T, G.dir p w → obsZero hsz p = zeroOf hsz p := fun _ _ _ => rfl
      have hw0 : obsZero hsz w = zeroOf hsz w := rfl
      have hq0 : obsZero hsz q = zeroOf hsz q := rfl
      rw [if_pos hw0, if_pos hall]
      split_ifs <;> simp [hq0, c_fac] <;> norm_num
    · simp only [hwS, ↓reduceIte, fBase, noisyAndStochTable]
      have hall : ∀ p ∈ P_T, G.dir p w → obsZero hsz p = ⟨0, by have := hsz p; omega⟩ := fun _ _ _ => rfl
      have hw0 : obsZero hsz w = ⟨0, by have := hsz w; omega⟩ := rfl
      rw [if_pos hwP, if_pos hall, if_pos hw0]
      dsimp only [sz, c_fac]; norm_num; linarith
  have hgood_nn : ∀ o, AgreeOn (X_T ∪ (Finset.univ \ P_T)) o (obsZero hsz) →
      (∀ w ∈ P_T, o w = zeroOf hsz w) → 0 ≤ ∏ w ∈ P_T, fT w o := by
    intro o hag hall
    have hoq : o q = zeroOf hsz q :=
      hag q (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hqPT⟩))
    apply Finset.prod_nonneg; intro w hwP; dsimp only [fT]
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte, δ, sgn2, hall w hwP, hoq]
      split_ifs <;> norm_num
    · simp only [hwS, ↓reduceIte]; exact le_of_lt (fBase.pos w o)
  have hbar : ∀ w ∈ P_T, ∀ o, o w = zeroOf hsz w →
      (∃ p ∈ P_T, G.dir p w ∧ o p ≠ zeroOf hsz p) → |fT w o| ≤ η := by
    intro w hwP o how ⟨p, hpP, hpw, hpne⟩; dsimp only [fT]
    by_cases hwS : w ∈ S
    · simp only [hwS, ↓reduceIte, δ]
      have hnot : ¬ ∀ r ∈ P_T, G.dir r w → o r = zeroOf hsz r := fun h => hpne (h p hpP hpw)
      rw [if_neg hnot, mul_zero, abs_zero]; exact le_of_lt hη_pos
    · simp only [hwS, ↓reduceIte, fBase, noisyAndStochTable]
      have hnot : ¬ ∀ r ∈ P_T, G.dir r w → o r = ⟨0, by have := hsz r; omega⟩ := fun h => hpne (h p hpP hpw)
      have how' : o w = ⟨0, by have := hsz w; omega⟩ := how
      rw [if_pos hwP, if_neg hnot, if_pos how', abs_of_pos hη_pos]
  have hpos := evalNet_pos_of_zero_barrier G hcanT (fun w x => x = zeroOf hsz w)
    (obsZero hsz) (fun _ => rfl) fT c₀ η (le_of_lt hη_pos) hbound hgood_nn
    (pow_le_prod P_T _ c_fac (by positivity) hobs₀_fac) hbar
  rw [hT_zero] at hpos
  have hlt_c0 : (Nobs : ℝ) * η < c₀ := by
    have hden : (0 : ℝ) < 2 * (Nobs : ℝ) + 2 := by positivity
    calc (Nobs : ℝ) * η ≤ (Nobs : ℝ) * (c₀ / (2 * (Nobs : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hη_lt_c0 (Nat.cast_nonneg _)
      _ < c₀ := by rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
  linarith

end CCompSpan

end TCADMGCCompSpan
end Causality
