import Causality.TCTNGenInvL11
import Causality.TCBranchingBarriers

/-!
# Grand Unified Semi-Markovian ADMG Obstruction Engine & Arbitrary-`r`-Layer Serial Wire-Stack Collapse (`TCGeneralObstructions`)

This module establishes **two foundational advances** for general all-finite-domain partial-scope
causal identifiability (`PGIdentifiable`):

## Part 1: Universal Semi-Markovian ADMG Obstruction Engine (`ℤ`-Scaling, `GF(2)` Parity, & Markovian Submodel Lifts)
Extends `TCBranchingBarriers` (`pgIdentifiable_torus_scaling_barrier` &
`pgIdentifiable_abelian_cohomology_obstruction`) from Markovian DAGs to **ARBITRARY finite
semi-Markovian ADMGs `G : SemiMarkovianGraph V U`**:

1. **Markovian Submodel Lifting (`admg_not_PGIdentifiable_of_markovian`,
   `admg_pgIdentifiable_torus_scaling_barrier`, `admg_pgIdentifiable_abelian_cohomology_obstruction`):**
   Every Markovian non-identifiability witness on `G.stripLatent` lifts unconditionally to
   `¬ PGIdentifiable G 𝒟 X Y` on ANY semi-Markovian ADMG `G` with the same directed skeleton.
2. **Universal Semi-Markovian ADMG Edge-Bit & Latent-Bit Walsh Carrier (`admgWalshModel`):**
   For ANY `G : SemiMarkovianGraph V U` and ANY subset of active confounders `U_act : Finset U`,
   constructs a strictly positive `CausalModel G (admgDom G)` whose exact query expansion
   (`admgWalshModel_QXY_expand`) sums exclusively over `ADMGCarrierValid G U_act X P` subsets
   (automatically ancestral inside `G.ancIn P X`, closed under directed edges out of `P \ X`,
   and closed under every active bidirected confounder `u ∈ U_act`!).
3. **Universal Semi-Markovian ADMG C-Component Scaling & `GF(2)` Parity Engines:**
   - **`admg_not_PGIdentifiable_of_walsh_scaling`** & **`admg_not_PGIdentifiable_of_walsh_gf2`**:
     General vertex-level `ℤ`-weight and `GF(2)` parity non-identifiability engines for ANY
     `G : SemiMarkovianGraph V U` and ANY active confounder set `U_act : Finset U`.
   - **`admg_not_PGIdentifiable_of_ccomp_scaling`** & **`admg_not_PGIdentifiable_of_ccomp_scaling_clean`**:
     Any c-component-level integer weight `w : Finset V → ℤ` vanishing on all `ADMGCarrierValid`
     subsets of every premise `p ∈ 𝒟` (or simply on `G.ancIn (univ \ p.2) p.1` when premises are
     `ADMGCarrierClean`) with nonzero target weight proves `¬ PGIdentifiable G 𝒟 X_T Y_T` on ANY
     semi-Markovian ADMG `G`!
   - **`admg_not_PGIdentifiable_of_ccomp_gf2`** & **`admg_not_PGIdentifiable_of_ccomp_gf2_clean`**:
     Exact `GF(2)` parity version via multiplicative `±1` Walsh characters on c-components!

## Part 2: Arbitrary-`r`-Layer Serial Wire-Stack Collapse & Finite-State Decidability
Generalizes `TCTNGenInvL11.twoSidedWord_reachable_iff_twoSidedOpSwap_reachable` (`r = 1`: 8 states/wire)
to **arbitrary `r`-layer serial chains** `K -- B^{(0)} -- B^{(1)} -- ⋯ -- B^{(r-1)} -- E`
(`MultiLayerOpState r K`):

4. **`MultiLayerOpState r K`** & **`card_multiLayerOpState`**:
   Exact finite state space of cardinality **`4 * (8 ^ r) ^ Fintype.card K`** for EVERY `r : ℕ`.
5. **`MultiLayerOpSwapStep`** & **`MultiLayerWordStep`** (with left-anchor swaps `𝒢`, interior
   layer-boundary swaps `ℳ : Fin m → Finset (Finset K)`, and right-anchor swaps `ℱ` on `r = m + 1`
   layers):
   - **`multiLayerWord_reachable_iff_multiLayerOpSwap_reachable`**: Arbitrary-depth single-layer
     generalized-inverse word rewriting (`B G B G ... B`) collapses **1-to-1** onto the finite
     state space `MultiLayerOpState (m + 1) K` of size `4 * (8 ^ (m + 1)) ^ |K|`!
   - **`multiLayerOpSwap_reachable_iff_reachN`** & **`multiLayerWord_reachable_iff_reachN`**:
     Exact finite-state decidability (bounded by `< 4 * (8 ^ (m + 1)) ^ |K|` steps) for EVERY
     layer depth `r = m + 1 ≥ 1`!
   - **`multiLayerOpSwap_one_iff_twoSidedOpSwap`**: Exact specialization at `r = 1` recovering
     Level-10 `TwoSidedOpSwapStep`.
   - **`not_multiLayerOpSwap_of_parity`**: Universal `GF(2)` parity obstruction for `r`-layer
     serial operator-swap!
   - **`tensorMultiLayerOpSwap_eq`** & **`tensorMultiLayerWord_eq`**: Unconditional soundness over
     ALL finite dimensions and ALL unconstrained signed real tensors (zero positivity, zero rank,
     zero SVD).
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCGeneralObstructions

open CausalModel GeneralizedQ PartialScope TCWalshMultiChar TCUniversalWalshLift
open TCBranchingBarriers TCSwapProj TCFactorSwapProj TCCyclicLRProj TCTNGenInv
open TCTNGenInvL10 TCBoxShiftGeneral TCTNGenInvL11

set_option linter.unusedSectionVars false

/-! ============================================================================
    PART 1: UNIVERSAL SEMI-MARKOVIAN ADMG OBSTRUCTION ENGINE
    ============================================================================ -/

section ADMGMarkovianLift

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Forget all bidirected edges of a semi-Markovian ADMG `G`, retaining its exact directed DAG. -/
def stripLatent (G : SemiMarkovianGraph V U) : SemiMarkovianGraph V Empty where
  dir := G.dir
  decDir := G.decDir
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic := G.acyclic

/-- Embed any Markovian `CausalModel (stripLatent G) D` canonically into `CausalModel G D`
using trivial (`Unit`) latents. -/
abbrev liftMarkovModel {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel (stripLatent G) D) : CausalModel G D where
  DomU _ := Unit
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨()⟩
  pU _ _ := 1
  pU_nonneg _ _ := zero_le_one
  pU_sum_one _ := by simp
  pV v obs _ := M.pV v obs (fun u => u.elim)
  pV_nonneg v obs _ := M.pV_nonneg v obs (fun u => u.elim)
  pV_local v o₁ o₂ _ _ hv hpa _ :=
    M.pV_local v o₁ o₂ (fun u => u.elim) (fun u => u.elim) hv hpa (fun u => u.elim)
  pV_sum_one v obs _ := M.pV_sum_one v obs (fun u => u.elim)

lemma liftMarkovModel_Q {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel (stripLatent G) D) (S : Finset V) (obs : ObsAssign D) :
    (liftMarkovModel M).Q S obs = M.Q S obs := by
  unfold CausalModel.Q
  have h1 : (∑ _lat : (∀ _u : U, Unit),
      (∏ v ∈ S, M.pV v obs (fun u => u.elim)) * (∏ _u : U, (1 : ℝ))) =
      ∏ v ∈ S, M.pV v obs (fun u => u.elim) := by
    rw [Fintype.sum_unique, Finset.prod_const_one, mul_one]
  have h2 : (∑ lat : (∀ u : Empty, M.DomU u),
      (∏ v ∈ S, M.pV v obs lat) * (∏ u : Empty, M.pU u (lat u))) =
      ∏ v ∈ S, M.pV v obs (fun u => u.elim) := by
    have huniq : (Finset.univ : Finset (∀ u : Empty, M.DomU u)) = {fun u => u.elim} := by
      ext l; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext u; exact u.elim
    rw [huniq, Finset.sum_singleton]
    have hpu : (∏ u : Empty, M.pU u u.elim) = 1 := Finset.prod_eq_one (fun u => u.elim)
    rw [hpu, mul_one]
  exact h1.trans h2.symm

lemma liftMarkovModel_isPositive {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    {M : CausalModel (stripLatent G) D} (hpos : M.IsPositive) :
    (liftMarkovModel M).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [liftMarkovModel_Q]
  exact hpos obs

lemma liftMarkovModel_QXY {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel (stripLatent G) D) (X Y : Finset V) (obs : ObsAssign D) :
    (liftMarkovModel M).QXY X Y obs = M.QXY X Y obs := by
  unfold CausalModel.QXY
  apply Finset.sum_congr rfl; intro o _
  exact liftMarkovModel_Q M _ o

/-- **Markovian Submodel Non-ID Lifting (`admg_not_PGIdentifiable_of_markovian`):**
Any non-identifiability witness on the underlying Markovian DAG `stripLatent G` lifts directly
to `¬ PGIdentifiable G 𝒟 X Y` on ANY semi-Markovian ADMG `G`! -/
theorem admg_not_PGIdentifiable_of_markovian
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V)
    (hNot : ¬ PGIdentifiable (stripLatent G) 𝒟 X Y) :
    ¬ PGIdentifiable G 𝒟 X Y := by
  intro hID
  apply hNot
  intro D M₁ M₂ hpos₁ hpos₂ hPrem obs
  have hEq := hID D (liftMarkovModel M₁) (liftMarkovModel M₂)
    (liftMarkovModel_isPositive hpos₁) (liftMarkovModel_isPositive hpos₂)
    (fun p hp o => by
      rw [liftMarkovModel_QXY, liftMarkovModel_QXY]
      exact hPrem p hp o) obs
  rwa [liftMarkovModel_QXY, liftMarkovModel_QXY] at hEq

/-- **Universal Semi-Markovian ADMG Torus & `ℤ₂` Scaling Barrier
(`admg_pgIdentifiable_torus_scaling_barrier`):**
Lifts `TCBranchingBarriers.pgIdentifiable_torus_scaling_barrier` to ANY semi-Markovian ADMG `G`! -/
theorem admg_pgIdentifiable_torus_scaling_barrier
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (hValidT : CarrierValid (stripLatent G) X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean (stripLatent G) p.1 (Finset.univ \ p.2))
    (lam : V → ℝ)
    (hPrem : ∀ p ∈ 𝒟, (∏ v ∈ Finset.univ \ p.2, lam v) = 1)
    (hTarg : (∏ v ∈ Finset.univ \ Y_T, lam v) ≠ 1) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T :=
  admg_not_PGIdentifiable_of_markovian G 𝒟 X_T Y_T
    (pgIdentifiable_torus_scaling_barrier (stripLatent G) 𝒟 X_T Y_T hValidT hClean lam hPrem hTarg)

/-- **Universal Semi-Markovian ADMG Abelian-Group Cohomology Obstruction
(`admg_pgIdentifiable_abelian_cohomology_obstruction`):**
Lifts `TCBranchingBarriers.pgIdentifiable_abelian_cohomology_obstruction` to ANY semi-Markovian ADMG `G`! -/
theorem admg_pgIdentifiable_abelian_cohomology_obstruction
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T : Finset V)
    (hValidT : CarrierValid (stripLatent G) X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean (stripLatent G) p.1 (Finset.univ \ p.2))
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
    ¬ PGIdentifiable G 𝒟 X_T Y_T :=
  admg_not_PGIdentifiable_of_markovian G 𝒟 X_T Y_T
    (pgIdentifiable_abelian_cohomology_obstruction (stripLatent G) 𝒟 X_T Y_T hValidT hClean
      A L hSupp c hPremIm hTargNotIm)

end ADMGMarkovianLift

/-! ### Part 1B: Universal Semi-Markovian ADMG Edge-Bit & Latent-Bit Walsh Carrier -/

section ADMGWalshCarrier

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Outgoing directed edges from vertex `v` in an arbitrary semi-Markovian ADMG `G`. -/
abbrev ADMGOutEdge (G : SemiMarkovianGraph V U) (v : V) : Type :=
  { c : V // G.dir v c }

/-- Self-normalization bit at vertex `v`, inhabited iff `v` is a sink (`G.ch v = ∅`). -/
abbrev ADMGSelfBit (G : SemiMarkovianGraph V U) (v : V) : Type :=
  { _u : Unit // G.ch v = ∅ }

/-- Carrier bits stored at vertex `v`: one per outgoing directed edge, plus one self-bit if `v` is a sink. -/
abbrev ADMGVertexBit (G : SemiMarkovianGraph V U) (v : V) : Type :=
  Sum (ADMGOutEdge G v) (ADMGSelfBit G v)

lemma admgVertexBit_nonempty (G : SemiMarkovianGraph V U) (v : V) :
    Nonempty (ADMGVertexBit G v) := by
  by_cases h : G.ch v = ∅
  · exact ⟨Sum.inr ⟨(), h⟩⟩
  · obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h
    rw [SemiMarkovianGraph.ch, Finset.mem_filter] at hc
    exact ⟨Sum.inl ⟨c, hc.2⟩⟩

/-- Binary edge-bit observation domain for an arbitrary semi-Markovian ADMG `G`. -/
abbrev admgDom (G : SemiMarkovianGraph V U) : ObsDomain V where
  Dom v := ADMGVertexBit G v → Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨fun _ => false⟩

/-- All-false observation assignment on `admgDom G` (where every `wchi` evaluates to `+1`). -/
def admgObsZero (G : SemiMarkovianGraph V U) : ObsAssign (admgDom G) :=
  fun _ _ => false

/-- Domain cardinality `2 ^ |ADMGVertexBit G v|` as a positive real number. -/
noncomputable def admgCard (G : SemiMarkovianGraph V U) (v : V) : ℝ :=
  (2 : ℝ) ^ Fintype.card (ADMGVertexBit G v)

lemma admgCard_pos (G : SemiMarkovianGraph V U) (v : V) : 0 < admgCard G v := by
  unfold admgCard; positivity

lemma admgCard_eq_card (G : SemiMarkovianGraph V U) (v : V) :
    admgCard G v = (Fintype.card ((admgDom G).Dom v) : ℝ) := by
  unfold admgCard
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

/-- Observed part of the ADMG edge-bit Walsh character at vertex `v`. -/
def admgObsChar (G : SemiMarkovianGraph V U) (v : V) (o : ObsAssign (admgDom G)) : ℝ :=
  (∏ b : ADMGVertexBit G v, wchi (o v b)) *
  (∏ p : { p : V // G.dir p v }, wchi (o p.1 (Sum.inl ⟨v, p.2⟩)))

/-- Latent part of the ADMG Walsh character at vertex `v` for active confounders `U_act ⊆ U`. -/
def admgLatChar (G : SemiMarkovianGraph V U) (U_act : Finset U) (v : V) (l : U → Bool) : ℝ :=
  ∏ u ∈ U_act.filter (fun u => G.uHasChild u v), wchi (l u)

/-- Full semi-Markovian ADMG Walsh character at vertex `v`. -/
def admgChar (G : SemiMarkovianGraph V U) (U_act : Finset U) (v : V)
    (o : ObsAssign (admgDom G)) (l : U → Bool) : ℝ :=
  admgObsChar G v o * admgLatChar G U_act v l

lemma abs_admgObsChar (G : SemiMarkovianGraph V U) (v : V) (o : ObsAssign (admgDom G)) :
    |admgObsChar G v o| = 1 := by
  unfold admgObsChar
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod,
    Finset.prod_eq_one (fun _ _ => abs_wchi _), Finset.prod_eq_one (fun _ _ => abs_wchi _), mul_one]

lemma abs_admgLatChar (G : SemiMarkovianGraph V U) (U_act : Finset U) (v : V) (l : U → Bool) :
    |admgLatChar G U_act v l| = 1 := by
  unfold admgLatChar
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun _ _ => abs_wchi _)

lemma abs_admgChar (G : SemiMarkovianGraph V U) (U_act : Finset U) (v : V)
    (o : ObsAssign (admgDom G)) (l : U → Bool) :
    |admgChar G U_act v o l| = 1 := by
  unfold admgChar
  rw [abs_mul, abs_admgObsChar, abs_admgLatChar, mul_one]

lemma admgObsChar_local (G : SemiMarkovianGraph V U) (v : V)
    {o₁ o₂ : ObsAssign (admgDom G)} (hv : o₁ v = o₂ v) (hpa : ∀ w, G.dir w v → o₁ w = o₂ w) :
    admgObsChar G v o₁ = admgObsChar G v o₂ := by
  unfold admgObsChar
  congr 1
  · rw [hv]
  · apply Finset.prod_congr rfl; intro p _; rw [hpa p.1 p.2]

lemma admgLatChar_local (G : SemiMarkovianGraph V U) (U_act : Finset U) (v : V)
    {l₁ l₂ : U → Bool} (hlat : ∀ u, G.uHasChild u v → l₁ u = l₂ u) :
    admgLatChar G U_act v l₁ = admgLatChar G U_act v l₂ := by
  unfold admgLatChar
  apply Finset.prod_congr rfl; intro u hu
  rw [hlat u (Finset.mem_filter.mp hu).2]

lemma sum_admgObsChar_zero (G : SemiMarkovianGraph V U) (v : V) (o : ObsAssign (admgDom G)) :
    ∑ x : (admgDom G).Dom v, admgObsChar G v (Function.update o v x) = 0 := by
  have hpa : ∀ x : (admgDom G).Dom v,
      admgObsChar G v (Function.update o v x) =
      (∏ b : ADMGVertexBit G v, wchi (x b)) *
      (∏ p : { p : V // G.dir p v }, wchi (o p.1 (Sum.inl ⟨v, p.2⟩))) := by
    intro x
    unfold admgObsChar
    rw [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl; intro p _
    have hne : p.1 ≠ v := fun e => by
      have hp2 : G.dir p.1 v := p.2
      rw [e] at hp2
      exact G.acyclic v (Relation.TransGen.single hp2)
    rw [Function.update_of_ne hne]
  simp_rw [hpa, ← Finset.sum_mul]
  have hbits : ∑ x : ADMGVertexBit G v → Bool, ∏ b : ADMGVertexBit G v, wchi (x b) = 0 := by
    rw [← Fintype.prod_sum (fun (_ : ADMGVertexBit G v) (t : Bool) => wchi t)]
    obtain ⟨b₀⟩ := admgVertexBit_nonempty G v
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) sum_wchi_bool
  rw [hbits, zero_mul]

/-- **Universal Semi-Markovian ADMG Edge-Bit & Latent-Bit Walsh Model (`admgWalshModel`):**
Strictly positive `CausalModel G (admgDom G)` for ANY semi-Markovian ADMG `G`, ANY active
confounder subset `U_act : Finset U`, and ANY coupling vector `ε : V → ℝ` with
`|ε v| < 1 / admgCard G v`! -/
noncomputable abbrev admgWalshModel (G : SemiMarkovianGraph V U) (U_act : Finset U)
    (ε : V → ℝ) (hbound : ∀ v, |ε v| < 1 / admgCard G v) :
    CausalModel G (admgDom G) where
  DomU _ := Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨false⟩
  pU _ _ := (1 / 2 : ℝ)
  pU_nonneg _ _ := by norm_num
  pU_sum_one _ := by rw [Fintype.sum_bool]; norm_num
  pV v o l := 1 / admgCard G v + ε v * admgChar G U_act v o l
  pV_nonneg v o l := by
    have habs : |ε v * admgChar G U_act v o l| < 1 / admgCard G v := by
      rw [abs_mul, abs_admgChar, mul_one]; exact hbound v
    linarith [(abs_lt.mp habs).1]
  pV_local v o₁ o₂ l₁ l₂ hv hpa hlat := by
    unfold admgChar
    rw [admgObsChar_local G v hv hpa, admgLatChar_local G U_act v hlat]
  pV_sum_one v o l := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ _x : (admgDom G).Dom v, (1 / admgCard G v) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← admgCard_eq_card]
      exact mul_one_div_cancel (ne_of_gt (admgCard_pos G v))
    have h2 : ∑ x : (admgDom G).Dom v, ε v * admgChar G U_act v (Function.update o v x) l = 0 := by
      have hfac : ∀ x : (admgDom G).Dom v,
          ε v * admgChar G U_act v (Function.update o v x) l =
          (ε v * admgLatChar G U_act v l) * admgObsChar G v (Function.update o v x) := by
        intro x; unfold admgChar; ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, sum_admgObsChar_zero, mul_zero]
    rw [h1, h2, add_zero]

lemma admgWalshModel_isPositive (G : SemiMarkovianGraph V U) (U_act : Finset U)
    (ε : V → ℝ) (hbound : ∀ v, |ε v| < 1 / admgCard G v) :
    (admgWalshModel G U_act ε hbound).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  refine Finset.sum_pos (fun l _ => mul_pos ?_ ?_) Finset.univ_nonempty
  · apply Finset.prod_pos; intro v _
    show 0 < 1 / admgCard G v + ε v * admgChar G U_act v obs l
    have habs : |ε v * admgChar G U_act v obs l| < 1 / admgCard G v := by
      rw [abs_mul, abs_admgChar, mul_one]; exact hbound v
    linarith [(abs_lt.mp habs).1]
  · apply Finset.prod_pos; intro u _
    show (0 : ℝ) < 1 / 2; norm_num

/-- **Exact Semi-Markovian ADMG Carrier-Validity Predicate (`ADMGCarrierValid`):**
A subset `A ⊆ P` survives exact marginalization of `P \ X` and all active confounders `U_act`
iff:
1. `A ⊆ P`,
2. no sink `w ∈ P \ X` lies in `A`,
3. for every `w ∈ P \ X` and directed edge `w → c`, `w ∈ A ↔ c ∈ A`, and
4. for every active confounder `u ∈ U_act`, `uChild₁ u ∈ A ↔ uChild₂ u ∈ A`. -/
def ADMGCarrierValid (G : SemiMarkovianGraph V U) (U_act : Finset U) (X P A : Finset V) : Prop :=
  A ⊆ P ∧
  (∀ w ∈ P \ X, G.ch w = ∅ → w ∉ A) ∧
  (∀ w ∈ P \ X, ∀ c, G.dir w c → (w ∈ A ↔ c ∈ A)) ∧
  (∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A)

/-- Every `ADMGCarrierValid G U_act X P A` subset is automatically contained in `G.ancIn P X`! -/
lemma admgCarrierValid_subset_ancIn {G : SemiMarkovianGraph V U} {U_act : Finset U}
    {X P A : Finset V} (hV : ADMGCarrierValid G U_act X P A) :
    A ⊆ G.ancIn P X := by
  by_contra hnot
  let B : Finset V := A \ G.ancIn P X
  have hBne : B.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hnot (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  obtain ⟨w, hwB, hwsink⟩ := G.exists_sink_of_nonempty hBne
  have hwA : w ∈ A := (Finset.mem_sdiff.mp hwB).1
  have hwNotAnc : w ∉ G.ancIn P X := (Finset.mem_sdiff.mp hwB).2
  have hwP : w ∈ P := hV.1 hwA
  have hwNotX : w ∉ X := fun hwX =>
    hwNotAnc (G.inter_subset_ancIn P X (Finset.mem_inter.mpr ⟨hwX, hwP⟩))
  have hwPX : w ∈ P \ X := Finset.mem_sdiff.mpr ⟨hwP, hwNotX⟩
  have hch_ne : G.ch w ≠ ∅ := fun hch => hV.2.1 w hwPX hch hwA
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hch_ne
  have hwc : G.dir w c := (Finset.mem_filter.mp hc).2
  have hcA : c ∈ A := (hV.2.2.1 w hwPX c hwc).mp hwA
  have hcNotB : c ∉ B := fun hcB => hwsink c hcB hwc
  have hcAnc : c ∈ G.ancIn P X := by
    by_contra hcNA
    exact hcNotB (Finset.mem_sdiff.mpr ⟨hcA, hcNA⟩)
  exact hwNotAnc (G.ancIn_closed hwP hcAnc hwc)

/-- Per-vertex observed character factor when expanding `∏ v ∈ A, admgObsChar G v o`. -/
def admgVertFactor (G : SemiMarkovianGraph V U) (A : Finset V) (w : V)
    (bw : ADMGVertexBit G w → Bool) : ℝ :=
  ∏ b : ADMGVertexBit G w,
    match b with
    | Sum.inl ⟨c, _⟩ => (if w ∈ A then wchi (bw b) else 1) * (if c ∈ A then wchi (bw b) else 1)
    | Sum.inr _      => if w ∈ A then wchi (bw b) else 1

/-- External (observed-boundary) character factor on `X ∪ Y`. -/
def admgExtChar (G : SemiMarkovianGraph V U) (X Y A : Finset V) (obs : ObsAssign (admgDom G)) : ℝ :=
  ∏ w ∈ X ∪ Y, admgVertFactor G A w (obs w)

lemma admgExtChar_zero (G : SemiMarkovianGraph V U) (X Y A : Finset V) :
    admgExtChar G X Y A (admgObsZero G) = 1 := by
  unfold admgExtChar admgVertFactor admgObsZero
  apply Finset.prod_eq_one; intro w _
  apply Finset.prod_eq_one; intro b _
  cases b with
  | inl c => simp [wchi]
  | inr s => simp [wchi]

private lemma sum_admgLatChar (G : SemiMarkovianGraph V U) (U_act : Finset U) (A : Finset V) :
    (∑ l : U → Bool, (∏ v ∈ A, admgLatChar G U_act v l) * (∏ _u : U, (1 / 2 : ℝ))) =
    if (∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A) then 1 else 0 := by
  have hprod : ∀ l : U → Bool,
      (∏ v ∈ A, admgLatChar G U_act v l) =
      ∏ u : U, if u ∈ U_act then
        (if G.uChild₁ u ∈ A then wchi (l u) else 1) * (if G.uChild₂ u ∈ A then wchi (l u) else 1)
      else 1 := by
    intro l
    have h1 : (∏ v ∈ A, admgLatChar G U_act v l) =
        ∏ v ∈ A, ∏ u : U, if u ∈ U_act ∧ G.uHasChild u v then wchi (l u) else 1 := by
      apply Finset.prod_congr rfl; intro v _
      unfold admgLatChar
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext u; simp [Finset.mem_filter]
    rw [h1, Finset.prod_comm]
    apply Finset.prod_congr rfl; intro u _
    by_cases hu : u ∈ U_act
    · simp only [hu, true_and, ↓reduceIte]
      have hsplit : ∀ v ∈ A,
          (if G.uHasChild u v then wchi (l u) else 1) =
          (if G.uChild₁ u = v then wchi (l u) else 1) *
          (if G.uChild₂ u = v then wchi (l u) else 1) := by
        intro v _
        unfold SemiMarkovianGraph.uHasChild
        by_cases h1 : G.uChild₁ u = v
        · have h2 : G.uChild₂ u ≠ v := fun e => G.uChild_ne u (h1.trans e.symm)
          simp [h1, h2]
        · by_cases h2 : G.uChild₂ u = v
          · simp [h1, h2]
          · simp [h1, h2]
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib,
        Finset.prod_ite_eq A (G.uChild₁ u), Finset.prod_ite_eq A (G.uChild₂ u)]
    · simp only [hu, false_and, ↓reduceIte, Finset.prod_const_one]
  simp_rw [hprod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (u : U) (b : Bool) =>
    (if u ∈ U_act then
      (if G.uChild₁ u ∈ A then wchi b else 1) * (if G.uChild₂ u ∈ A then wchi b else 1)
    else 1) * (1 / 2 : ℝ))]
  have heach : ∀ u : U,
      (∑ b : Bool, (if u ∈ U_act then
        (if G.uChild₁ u ∈ A then wchi b else 1) * (if G.uChild₂ u ∈ A then wchi b else 1)
      else 1) * (1 / 2 : ℝ)) =
      if (u ∈ U_act → (G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A)) then 1 else 0 := by
    intro u
    rw [Fintype.sum_bool]
    by_cases hu : u ∈ U_act
    · by_cases h1 : G.uChild₁ u ∈ A <;> by_cases h2 : G.uChild₂ u ∈ A <;>
        simp [hu, h1, h2, wchi] <;> norm_num
    · simp [hu]; norm_num
  simp_rw [heach]
  by_cases hall : ∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A
  · rw [ite_cond_eq_true _ _ (eq_true hall)]
    exact Finset.prod_eq_one (fun u _ => ite_cond_eq_true _ _ (eq_true (hall u)))
  · rw [ite_cond_eq_false _ _ (eq_false hall)]
    obtain ⟨u, hu⟩ := Classical.not_forall.mp hall
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_cond_eq_false _ _ (eq_false hu))

private lemma prod_admgObsChar_eq_vertFactor (G : SemiMarkovianGraph V U) (A : Finset V)
    (o : ObsAssign (admgDom G)) :
    (∏ v ∈ A, admgObsChar G v o) = ∏ w : V, admgVertFactor G A w (o w) := by
  unfold admgObsChar
  rw [Finset.prod_mul_distrib]
  have h1 : (∏ v ∈ A, ∏ b : ADMGVertexBit G v, wchi (o v b)) =
      ∏ w : V, ∏ b : ADMGVertexBit G w, if w ∈ A then wchi (o w b) else 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
    have hA : (Finset.univ : Finset V).filter (· ∈ A) = A := by ext w; simp
    have hB : ∏ w ∈ (Finset.univ : Finset V).filter (fun w => w ∉ A),
        ∏ b : ADMGVertexBit G w, (if w ∈ A then wchi (o w b) else 1) = 1 := by
      apply Finset.prod_eq_one; intro w hw
      have hwA : w ∉ A := (Finset.mem_filter.mp hw).2
      apply Finset.prod_eq_one; intro b _; simp [hwA]
    rw [hA, hB, mul_one]
    apply Finset.prod_congr rfl; intro w hw
    apply Finset.prod_congr rfl; intro b _; simp [hw]
  have h2 : (∏ v ∈ A, ∏ p : { p : V // G.dir p v }, wchi (o p.1 (Sum.inl ⟨v, p.2⟩))) =
      ∏ w : V, ∏ c : ADMGOutEdge G w, if c.1 ∈ A then wchi (o w (Sum.inl c)) else 1 := by
    have hL : (∏ v ∈ A, ∏ p : { p : V // G.dir p v }, wchi (o p.1 (Sum.inl ⟨v, p.2⟩))) =
        ∏ v : V, ∏ w : V, if h : v ∈ A ∧ G.dir w v then wchi (o w (Sum.inl ⟨v, h.2⟩)) else 1 := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
      have hA : (Finset.univ : Finset V).filter (· ∈ A) = A := by ext v; simp
      have hB : ∏ v ∈ (Finset.univ : Finset V).filter (fun v => v ∉ A),
          ∏ w : V, (if h : v ∈ A ∧ G.dir w v then wchi (o w (Sum.inl ⟨v, h.2⟩)) else 1) = 1 := by
        apply Finset.prod_eq_one; intro v hv
        have hvA : v ∉ A := (Finset.mem_filter.mp hv).2
        apply Finset.prod_eq_one; intro w _; simp [hvA]
      rw [hA, hB, mul_one]
      apply Finset.prod_congr rfl; intro v hv
      have hsub : (∏ p : { p : V // G.dir p v }, wchi (o p.1 (Sum.inl ⟨v, p.2⟩))) =
          ∏ w : V, if h : G.dir w v then wchi (o w (Sum.inl ⟨v, h⟩)) else 1 := by
        symm
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w => G.dir w v)]
        have h1' : ∏ w ∈ (Finset.univ : Finset V).filter (fun w => ¬ G.dir w v),
            (if h : G.dir w v then wchi (o w (Sum.inl ⟨v, h⟩)) else 1) = 1 := by
          apply Finset.prod_eq_one; intro w hw
          have hnd : ¬ G.dir w v := (Finset.mem_filter.mp hw).2
          simp [hnd]
        rw [h1', mul_one]
        refine Finset.prod_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
          (fun w hw => by simp [(Finset.mem_filter.mp hw).2])
      rw [hsub]
      apply Finset.prod_congr rfl; intro w _
      by_cases hdir : G.dir w v <;> simp [hv, hdir]
    have hR : (∏ w : V, ∏ c : ADMGOutEdge G w, if c.1 ∈ A then wchi (o w (Sum.inl c)) else 1) =
        ∏ w : V, ∏ v : V, if h : v ∈ A ∧ G.dir w v then wchi (o w (Sum.inl ⟨v, h.2⟩)) else 1 := by
      apply Finset.prod_congr rfl; intro w _
      symm
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => G.dir w v)]
      have h1' : ∏ v ∈ (Finset.univ : Finset V).filter (fun v => ¬ G.dir w v),
          (if h : v ∈ A ∧ G.dir w v then wchi (o w (Sum.inl ⟨v, h.2⟩)) else 1) = 1 := by
        apply Finset.prod_eq_one; intro v hv
        have hnd : ¬ G.dir w v := (Finset.mem_filter.mp hv).2
        simp [hnd]
      rw [h1', mul_one]
      refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun c _ => ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun v hv => by
          have hdir : G.dir w v := (Finset.mem_filter.mp hv).2
          by_cases hvA : v ∈ A <;> simp [hvA, hdir])
    rw [hL, hR, Finset.prod_comm]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro w _
  unfold admgVertFactor
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  dsimp only
  rw [mul_right_comm, ← Finset.prod_mul_distrib]

private lemma sum_admgVertFactor (G : SemiMarkovianGraph V U) (A : Finset V) (w : V) :
    (∑ bw : ADMGVertexBit G w → Bool, admgVertFactor G A w bw) =
    if (G.ch w = ∅ → w ∉ A) ∧ (∀ c, G.dir w c → (w ∈ A ↔ c ∈ A))
    then admgCard G w else 0 := by
  let f : ADMGVertexBit G w → Bool → ℝ := fun b t =>
    match b with
    | Sum.inl ⟨c, _⟩ => (if w ∈ A then wchi t else 1) * (if c ∈ A then wchi t else 1)
    | Sum.inr _      => if w ∈ A then wchi t else 1
  change (∑ bw : ADMGVertexBit G w → Bool, ∏ b : ADMGVertexBit G w, f b (bw b)) = _
  rw [← Fintype.prod_sum f]
  have hbit : ∀ b : ADMGVertexBit G w,
      (∑ t : Bool, f b t) =
      match b with
      | Sum.inl ⟨c, _⟩ => if (w ∈ A ↔ c ∈ A) then (2 : ℝ) else 0
      | Sum.inr _      => if w ∉ A then (2 : ℝ) else 0 := by
    intro b
    cases b with
    | inl c =>
      dsimp only [f]
      rw [Fintype.sum_bool]
      by_cases hw : w ∈ A <;> by_cases hc : c.1 ∈ A <;> simp [hw, hc, wchi] <;> norm_num
    | inr s =>
      dsimp only [f]
      rw [Fintype.sum_bool]
      by_cases hw : w ∈ A <;> simp [hw, wchi] <;> norm_num
  simp_rw [hbit]
  by_cases hok : (G.ch w = ∅ → w ∉ A) ∧ (∀ c, G.dir w c → (w ∈ A ↔ c ∈ A))
  · rw [ite_cond_eq_true _ _ (eq_true hok)]
    have hall2 : ∀ b : ADMGVertexBit G w,
        (match b with
          | Sum.inl ⟨c, _⟩ => if (w ∈ A ↔ c ∈ A) then (2 : ℝ) else 0
          | Sum.inr _      => if w ∉ A then (2 : ℝ) else 0) = 2 := by
      intro b
      cases b with
      | inl c => exact ite_cond_eq_true _ _ (eq_true (hok.2 c.1 c.2))
      | inr s => exact ite_cond_eq_true _ _ (eq_true (hok.1 s.2))
    simp_rw [hall2, Finset.prod_const, Finset.card_univ]; rfl
  · rw [ite_cond_eq_false _ _ (eq_false hok)]
    by_cases h1 : G.ch w = ∅ → w ∉ A
    · have h2 : ¬ ∀ c, G.dir w c → (w ∈ A ↔ c ∈ A) := fun h => hok ⟨h1, h⟩
      obtain ⟨c, hc⟩ := Classical.not_forall.mp h2
      obtain ⟨hdir, hne⟩ := Classical.not_imp.mp hc
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl ⟨c, hdir⟩))
        (ite_cond_eq_false _ _ (eq_false hne))
    · obtain ⟨hch, hwA⟩ := Classical.not_imp.mp h1
      exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr ⟨(), hch⟩))
        (ite_cond_eq_false _ _ (eq_false hwA))

/-- **HEADLINE THEOREM 1 — Exact Semi-Markovian ADMG Walsh-Carrier Query Expansion
(`admgWalshModel_QXY_expand`):**
For ANY semi-Markovian ADMG `G`, ANY active confounder set `U_act ⊆ U`, ANY coupling vector `ε`,
ANY query `(X, Y)` (`P := univ \ Y`), and ANY observation `obs`:
`QXY X Y obs` expands exclusively over `ADMGCarrierValid G U_act X P` subsets `A ⊆ P`! -/
theorem admgWalshModel_QXY_expand (G : SemiMarkovianGraph V U) (U_act : Finset U)
    (ε : V → ℝ) (hbound : ∀ v, |ε v| < 1 / admgCard G v)
    (X Y : Finset V) (obs : ObsAssign (admgDom G)) :
    let P := Finset.univ \ Y
    (admgWalshModel G U_act ε hbound).QXY X Y obs =
      ∑ A ∈ P.powerset.filter (ADMGCarrierValid G U_act X P),
        (∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ w ∈ P \ X, admgCard G w) *
        admgExtChar G X Y A obs * (∏ v ∈ A, ε v) := by
  intro P
  unfold CausalModel.QXY CausalModel.Q
  have hterm : ∀ (o' : ObsAssign (admgDom G)) (l : U → Bool),
      (∏ v ∈ P, (admgWalshModel G U_act ε hbound).pV v o' l) *
        (∏ u : U, (admgWalshModel G U_act ε hbound).pU u (l u)) =
      ∑ A ∈ P.powerset,
        ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
        (∏ v ∈ A, admgObsChar G v o') *
        ((∏ v ∈ A, admgLatChar G U_act v l) * (∏ _u : U, (1 / 2 : ℝ))) := by
    intro o' l
    have hexp : ∏ v ∈ P, (1 / admgCard G v + ε v * admgChar G U_act v o' l) =
        ∑ A ∈ P.powerset,
          (∏ v ∈ A, ε v * admgChar G U_act v o' l) * (∏ v ∈ P \ A, (1 / admgCard G v)) := by
      have hcomm : ∏ v ∈ P, (1 / admgCard G v + ε v * admgChar G U_act v o' l) =
          ∏ v ∈ P, (ε v * admgChar G U_act v o' l + 1 / admgCard G v) :=
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)
      rw [hcomm, Finset.prod_add]
    change (∏ v ∈ P, (1 / admgCard G v + ε v * admgChar G U_act v o' l)) * (∏ _u : U, (1 / 2 : ℝ)) = _
    rw [hexp, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro A _
    simp only [admgChar, Finset.prod_mul_distrib]
    ring
  have hstep0 :
      (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) obs' obs),
        ∑ lat : U → Bool,
          (∏ v ∈ P, (admgWalshModel G U_act ε hbound).pV v obs' lat) *
            (∏ u : U, (admgWalshModel G U_act ε hbound).pU u (lat u))) =
      ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) o' obs),
        ∑ l : U → Bool,
          ∑ A ∈ P.powerset,
            ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
            (∏ v ∈ A, admgObsChar G v o') *
            ((∏ v ∈ A, admgLatChar G U_act v l) * (∏ _u : U, (1 / 2 : ℝ))) :=
    Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun l _ => hterm o' l
  rw [show (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) obs' obs),
        ∑ lat : (∀ u : U, (admgWalshModel G U_act ε hbound).DomU u),
          (∏ v ∈ Finset.univ \ Y, (admgWalshModel G U_act ε hbound).pV v obs' lat) *
            (∏ u : U, (admgWalshModel G U_act ε hbound).pU u (lat u))) = _ from hstep0]
  -- Swap sums: `∑ o', ∑ l, ∑ A` → `∑ A, ((∏ P\A) * (∏ A ε)) * (∑ o', ∏ obsChar) * (∑ l, ∏ latChar)`
  have hswap1 : ∀ o' : ObsAssign (admgDom G),
      (∑ l : U → Bool, ∑ A ∈ P.powerset,
        ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
        (∏ v ∈ A, admgObsChar G v o') *
        ((∏ v ∈ A, admgLatChar G U_act v l) * (∏ _u : U, (1 / 2 : ℝ)))) =
      ∑ A ∈ P.powerset,
        ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
        (∏ v ∈ A, admgObsChar G v o') *
        (∑ l : U → Bool, (∏ v ∈ A, admgLatChar G U_act v l) * (∏ _u : U, (1 / 2 : ℝ))) := by
    intro o'; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro A _; rw [← Finset.mul_sum]
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  have hobs_sum : ∀ A ∈ P.powerset,
      (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) o' obs),
        ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
        (∏ v ∈ A, admgObsChar G v o') *
        (∑ l : U → Bool, (∏ v ∈ A, admgLatChar G U_act v l) * (∏ _u : U, (1 / 2 : ℝ)))) =
      if ADMGCarrierValid G U_act X P A then
        (∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ w ∈ P \ X, admgCard G w) *
        admgExtChar G X Y A obs * (∏ v ∈ A, ε v)
      else 0 := by
    intro A hA
    have hAP : A ⊆ P := Finset.mem_powerset.mp hA
    rw [sum_admgLatChar]
    have hpull : (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) o' obs),
        ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
        (∏ v ∈ A, admgObsChar G v o') *
        (if ∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A then (1 : ℝ) else 0)) =
        ((∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ v ∈ A, ε v)) *
        (if ∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A then (1 : ℝ) else 0) *
        (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) o' obs),
          ∏ v ∈ A, admgObsChar G v o') := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o' _; ring
    rw [hpull]
    -- Evaluate the observed sum by splitting `V = (P \ X) ⊔ (X ∪ Y)`
    have hcompl : Finset.univ \ (X ∪ Y) = P \ X := by
      ext v; simp [P, Finset.mem_sdiff, Finset.mem_union]; tauto
    let mkO : (∀ w : (P \ X : Finset V), ADMGVertexBit G w.1 → Bool) → ObsAssign (admgDom G) :=
      fun f v => if hv : v ∈ P \ X then f ⟨v, hv⟩ else obs v
    have hsumO : (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) o' obs),
          ∏ v ∈ A, admgObsChar G v o') =
        (if ∀ w ∈ P \ X, (G.ch w = ∅ → w ∉ A) ∧ (∀ c, G.dir w c → (w ∈ A ↔ c ∈ A))
          then ∏ w ∈ P \ X, admgCard G w else 0) * admgExtChar G X Y A obs := by
      have hbij : (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign (admgDom G) => AgreeOn (X ∪ Y) o' obs),
            ∏ v ∈ A, admgObsChar G v o') =
          ∑ f : (∀ w : (P \ X : Finset V), ADMGVertexBit G w.1 → Bool),
            (∏ w : (P \ X : Finset V), admgVertFactor G A w.1 (f w)) * admgExtChar G X Y A obs := by
        refine Finset.sum_bij (fun o' _ w => o' w.1)
          (fun _ _ => Finset.mem_univ _)
          (fun o₁ ho₁ o₂ ho₂ heq => by
            funext v
            by_cases hv : v ∈ P \ X
            · exact congrFun heq ⟨v, hv⟩
            · have hvXY : v ∈ X ∪ Y := by
                have hnot : v ∉ Finset.univ \ (X ∪ Y) := by rwa [hcompl]
                by_contra h
                exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
              exact ((Finset.mem_filter.mp ho₁).2 v hvXY).trans
                ((Finset.mem_filter.mp ho₂).2 v hvXY).symm)
          (fun f _ => ⟨mkO f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
              have hnot : v ∉ P \ X := by rw [← hcompl]; simp [hv]
              dsimp only [mkO]
              exact dif_neg hnot⟩, by funext w; dsimp only [mkO]; exact dif_pos w.2⟩)
          (fun o' ho' => by
            rw [prod_admgObsChar_eq_vertFactor]
            rw [← Finset.prod_sdiff (Finset.subset_univ (X ∪ Y)), hcompl]
            congr 1
            · rw [← Finset.prod_coe_sort (P \ X)]
            · unfold admgExtChar
              apply Finset.prod_congr rfl; intro w hw
              rw [(Finset.mem_filter.mp ho').2 w hw])
      rw [hbij, ← Finset.sum_mul]
      congr 1
      rw [← Fintype.prod_sum (fun (w : (P \ X : Finset V)) (bw : ADMGVertexBit G w.1 → Bool) =>
        admgVertFactor G A w.1 bw)]
      simp_rw [sum_admgVertFactor]
      by_cases hall : ∀ w ∈ P \ X, (G.ch w = ∅ → w ∉ A) ∧ (∀ c, G.dir w c → (w ∈ A ↔ c ∈ A))
      · rw [ite_cond_eq_true _ _ (eq_true hall), ← Finset.prod_coe_sort (P \ X)]
        apply Finset.prod_congr rfl; intro w _
        exact ite_cond_eq_true _ _ (eq_true (hall w.1 w.2))
      · rw [ite_cond_eq_false _ _ (eq_false hall)]
        have hall' : ¬ ∀ w : (P \ X : Finset V),
            (G.ch w.1 = ∅ → w.1 ∉ A) ∧ (∀ c, G.dir w.1 c → (w.1 ∈ A ↔ c ∈ A)) :=
          fun h => hall (fun w hw => h ⟨w, hw⟩)
        obtain ⟨w, hw⟩ := Classical.not_forall.mp hall'
        exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_cond_eq_false _ _ (eq_false hw))
    rw [hsumO]
    by_cases hV : ADMGCarrierValid G U_act X P A
    · have hLat : ∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A := hV.2.2.2
      have hObs : ∀ w ∈ P \ X, (G.ch w = ∅ → w ∉ A) ∧ (∀ c, G.dir w c → (w ∈ A ↔ c ∈ A)) :=
        fun w hw => ⟨hV.2.1 w hw, hV.2.2.1 w hw⟩
      rw [ite_cond_eq_true _ _ (eq_true hV), ite_cond_eq_true _ _ (eq_true hLat),
        ite_cond_eq_true _ _ (eq_true hObs)]; ring
    · rw [ite_cond_eq_false _ _ (eq_false hV)]
      by_cases hLat : ∀ u ∈ U_act, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A
      · have hObs : ¬ ∀ w ∈ P \ X, (G.ch w = ∅ → w ∉ A) ∧ (∀ c, G.dir w c → (w ∈ A ↔ c ∈ A)) := by
          intro h; exact hV ⟨hAP, fun w hw => (h w hw).1, fun w hw => (h w hw).2, hLat⟩
        rw [ite_cond_eq_true _ _ (eq_true hLat), ite_cond_eq_false _ _ (eq_false hObs)]; ring
      · rw [ite_cond_eq_false _ _ (eq_false hLat)]; ring
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl hobs_sum

lemma admgWalshModel_QXY_obsZero (G : SemiMarkovianGraph V U) (U_act : Finset U)
    (ε : V → ℝ) (hbound : ∀ v, |ε v| < 1 / admgCard G v)
    (X Y : Finset V) :
    let P := Finset.univ \ Y
    (admgWalshModel G U_act ε hbound).QXY X Y (admgObsZero G) =
      ∑ A ∈ P.powerset.filter (ADMGCarrierValid G U_act X P),
        (∏ v ∈ P \ A, (1 / admgCard G v)) * (∏ w ∈ P \ X, admgCard G w) * (∏ v ∈ A, ε v) := by
  intro P
  rw [admgWalshModel_QXY_expand]
  apply Finset.sum_congr rfl; intro A _
  rw [admgExtChar_zero, mul_one]

end ADMGWalshCarrier

/-! ### Part 1C: Universal Semi-Markovian ADMG Scaling & `GF(2)` Parity Non-ID Engines -/

section ADMGObstructionEngines

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Helper: a finite positive-coefficient sum `∑ A ∈ S, c A * (t ^ (W A) - 1)` is nonzero at some
`t ∈ (1, t_max)` whenever `1 < t_max`, `∀ A ∈ S, 0 < c A`, and `∃ A* ∈ S, W A* ≠ 0`! -/
private lemma exists_scaling_ne_zero {α : Type*} [DecidableEq α]
    (S : Finset α) (c : α → ℝ) (W : α → ℤ)
    (hc : ∀ a ∈ S, 0 < c a)
    (hWne : ∃ a ∈ S, W a ≠ 0)
    (t_max : ℝ) (ht_max : 1 < t_max) :
    ∃ t : ℝ, 1 < t ∧ t < t_max ∧ ∑ a ∈ S, c a * (t ^ (W a) - 1) ≠ 0 := by
  let M : ℕ := S.sup (fun a => (W a).natAbs)
  have hleM : ∀ a ∈ S, 0 ≤ W a + (M : ℤ) := by
    intro a ha
    have h1 : (W a).natAbs ≤ M := Finset.le_sup (f := fun a => (W a).natAbs) ha
    omega
  -- Construct the real polynomial `P(X) = ∑ a ∈ S, c a * (X ^ (W a + M).toNat - X ^ M)`!
  let P : Polynomial ℝ :=
    ∑ a ∈ S, Polynomial.C (c a) * (Polynomial.X ^ (W a + (M : ℤ)).toNat - Polynomial.X ^ M)
  have hP_eval : ∀ t : ℝ, 0 < t →
      P.eval t = t ^ M * ∑ a ∈ S, c a * (t ^ (W a) - 1) := by
    intro t ht
    have htne : t ≠ 0 := ne_of_gt ht
    change (Polynomial.evalRingHom t) P = _
    dsimp only [P]
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    have hnn := hleM a ha
    have hpow : t ^ (W a + (M : ℤ)).toNat = t ^ (M : ℕ) * t ^ (W a) := by
      rw [← zpow_natCast t (W a + (M : ℤ)).toNat, Int.toNat_of_nonneg hnn,
        zpow_add₀ htne, zpow_natCast, mul_comm]
    change Polynomial.eval t (Polynomial.C (c a) * (Polynomial.X ^ (W a + (M : ℤ)).toNat - Polynomial.X ^ M)) = _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hpow]; ring
  have hP_ne : P ≠ 0 := by
    obtain ⟨a₀, ha₀, hWa₀⟩ := hWne
    let d : ℕ := (W a₀ + (M : ℤ)).toNat
    have hd_ne_M : d ≠ M := by
      have hnn := hleM a₀ ha₀
      omega
    intro hP0
    have hcoeff0 : P.coeff d = 0 := by rw [hP0]; simp
    have hcoeff_eq : P.coeff d =
        ∑ a ∈ S, c a * (if d = (W a + (M : ℤ)).toNat then (1 : ℝ) else 0) := by
      change (Polynomial.lcoeff ℝ d) P = _
      dsimp only [P]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro a _
      change (Polynomial.C (c a) * (Polynomial.X ^ (W a + (M : ℤ)).toNat - Polynomial.X ^ M)).coeff d = _
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hd_ne_M, ↓reduceIte, sub_zero]
    have hcoeff_pos : 0 < ∑ a ∈ S, c a * (if d = (W a + (M : ℤ)).toNat then (1 : ℝ) else 0) := by
      refine Finset.sum_pos' (fun a ha => ?_) ⟨a₀, ha₀, ?_⟩
      · split_ifs
        · linarith [hc a ha]
        · simp
      · simp [d, hc a₀ ha₀]
    linarith
  have hinf : (Set.Ioo (1 : ℝ) t_max).Infinite := Set.Ioo_infinite ht_max
  have hfin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
  obtain ⟨t, htIoo, htNotRoot⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨t, htIoo.1, htIoo.2, ?_⟩
  intro hsum0
  apply htNotRoot
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
  rw [hP_eval t (by linarith [htIoo.1]), hsum0, mul_zero]

/-- **General Semi-Markovian ADMG Vertex-Level `ℤ`-Scaling Engine
(`admg_not_PGIdentifiable_of_walsh_scaling`):**
For ANY semi-Markovian ADMG `G`, ANY active confounder set `U_act ⊆ U`, and ANY vertex weight
`wv : V → ℤ`: if `∑ v ∈ A, wv v = 0` for every `ADMGCarrierValid` subset `A` of every premise
`p ∈ 𝒟`, while SOME `ADMGCarrierValid` subset `A*` of the target has `∑ v ∈ A*, wv v ≠ 0`,
then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem admg_not_PGIdentifiable_of_walsh_scaling
    (G : SemiMarkovianGraph V U) (U_act : Finset U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
    (wv : V → ℤ)
    (hPrem : ∀ p ∈ 𝒟, ∀ A, ADMGCarrierValid G U_act p.1 (Finset.univ \ p.2) A →
      ∑ v ∈ A, wv v = 0)
    (hTarg : ∃ A, ADMGCarrierValid G U_act X_T (Finset.univ \ Y_T) A ∧
      ∑ v ∈ A, wv v ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let maxCard : ℕ := Finset.univ.sup (fun v : V => Fintype.card (ADMGVertexBit G v))
  let δ : ℝ := 1 / (4 * (2 : ℝ) ^ maxCard)
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_bound : ∀ v : V, 2 * δ < 1 / admgCard G v := by
    intro v
    have hle : Fintype.card (ADMGVertexBit G v) ≤ maxCard :=
      Finset.le_sup (f := fun v : V => Fintype.card (ADMGVertexBit G v)) (Finset.mem_univ v)
    have hpow : admgCard G v ≤ (2 : ℝ) ^ maxCard := by
      unfold admgCard
      exact pow_le_pow_right₀ (by norm_num) hle
    have hpos1 : (0 : ℝ) < admgCard G v := admgCard_pos G v
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ maxCard := by positivity
    dsimp only [δ]
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) hpos1]
    nlinarith
  let B : ℕ := Finset.univ.sup (fun v : V => (wv v).natAbs) + 1
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  let t_max : ℝ := Real.exp (Real.log 2 / (B : ℝ))
  have ht_max : 1 < t_max := by
    dsimp only [t_max]
    exact Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos one_lt_two) hB_pos)
  let P_T : Finset V := Finset.univ \ Y_T
  let S_T : Finset (Finset V) := P_T.powerset.filter (ADMGCarrierValid G U_act X_T P_T)
  let coeff : Finset V → ℝ := fun A =>
    (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) * (∏ _v ∈ A, δ)
  have hcoeff_pos : ∀ A ∈ S_T, 0 < coeff A := by
    intro A _
    dsimp only [coeff]
    apply mul_pos (mul_pos _ _) _
    · exact Finset.prod_pos (fun v _ => div_pos one_pos (admgCard_pos G v))
    · exact Finset.prod_pos (fun w _ => admgCard_pos G w)
    · exact Finset.prod_pos (fun _ _ => hδ_pos)
  have hTarg_mem : ∃ A ∈ S_T, (∑ v ∈ A, wv v) ≠ 0 := by
    obtain ⟨A, hAV, hAne⟩ := hTarg
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAV.1, hAV⟩, hAne⟩
  obtain ⟨t, ht1, httmax, hdiff⟩ :=
    exists_scaling_ne_zero S_T coeff (fun A => ∑ v ∈ A, wv v) hcoeff_pos hTarg_mem t_max ht_max
  have ht_pos : 0 < t := by linarith
  have ht_zpow_le : ∀ v : V, t ^ (wv v) ≤ 2 := by
    intro v
    by_cases hnn : 0 ≤ wv v
    · have hk : (wv v).toNat ≤ B := by
        have h1 : (wv v).natAbs ≤ Finset.univ.sup (fun v : V => (wv v).natAbs) :=
          Finset.le_sup (f := fun v : V => (wv v).natAbs) (Finset.mem_univ v)
        omega
      have hpow1 : t ^ (wv v) = t ^ (wv v).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      rw [hpow1]
      calc t ^ (wv v).toNat ≤ t_max ^ (wv v).toNat := pow_le_pow_left₀ ht_pos.le httmax.le _
        _ = Real.exp (((wv v).toNat : ℝ) * (Real.log 2 / (B : ℝ))) := by
            dsimp only [t_max]; rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (Real.log 2) := by
            apply Real.exp_le_exp.mpr
            have hle : ((wv v).toNat : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk
            have hmul : ((wv v).toNat : ℝ) * (Real.log 2 / (B : ℝ)) ≤
                (B : ℝ) * (Real.log 2 / (B : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (div_nonneg (Real.log_pos one_lt_two).le hB_pos.le)
            have hcancel : (B : ℝ) * (Real.log 2 / (B : ℝ)) = Real.log 2 :=
              mul_div_cancel₀ (Real.log 2) (ne_of_gt hB_pos)
            linarith
        _ = 2 := Real.exp_log (by norm_num)
    · push Not at hnn
      have hle1 : t ^ (wv v) ≤ 1 := by
        have hneg : 0 ≤ -wv v := by omega
        have hpos1 : 1 ≤ t ^ (-wv v) := by
          have hpow1 : t ^ (-wv v) = t ^ (-wv v).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hneg]
          rw [hpow1]
          exact one_le_pow₀ ht1.le
        have hinv : t ^ (wv v) = (t ^ (-wv v))⁻¹ := by rw [zpow_neg, inv_inv]
        rw [hinv]
        exact inv_le_one_of_one_le₀ hpos1
      linarith
  let ε₁ : V → ℝ := fun _ => δ
  let ε₂ : V → ℝ := fun v => t ^ (wv v) * δ
  have hb₁ : ∀ v, |ε₁ v| < 1 / admgCard G v := fun v => by
    dsimp only [ε₁]; rw [abs_of_pos hδ_pos]; linarith [hδ_bound v]
  have hb₂ : ∀ v, |ε₂ v| < 1 / admgCard G v := fun v => by
    dsimp only [ε₂]
    have hpos : 0 < t ^ (wv v) * δ := mul_pos (zpow_pos ht_pos _) hδ_pos
    rw [abs_of_pos hpos]
    have hle : t ^ (wv v) * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right (ht_zpow_le v) hδ_pos.le
    linarith [hδ_bound v]
  have hprod_zpow : ∀ A : Finset V, ∏ v ∈ A, t ^ (wv v) = t ^ (∑ v ∈ A, wv v) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (ne_of_gt ht_pos)]
  intro hID
  have hEq := hID (admgDom G)
    (admgWalshModel G U_act ε₁ hb₁) (admgWalshModel G U_act ε₂ hb₂)
    (admgWalshModel_isPositive G U_act ε₁ hb₁) (admgWalshModel_isPositive G U_act ε₂ hb₂)
    (fun p hp obs => by
      rw [admgWalshModel_QXY_expand, admgWalshModel_QXY_expand]
      apply Finset.sum_congr rfl; intro A hA
      have hAV := (Finset.mem_filter.mp hA).2
      dsimp only [ε₁, ε₂]
      rw [Finset.prod_mul_distrib, hprod_zpow A, hPrem p hp A hAV, zpow_zero, one_mul])
    (admgObsZero G)
  rw [admgWalshModel_QXY_obsZero, admgWalshModel_QXY_obsZero] at hEq
  apply hdiff
  have hsub : (∑ A ∈ S_T, coeff A * (t ^ (∑ v ∈ A, wv v) - 1)) =
      (∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) * (∏ v ∈ A, ε₂ v)) -
      (∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) * (∏ v ∈ A, ε₁ v)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro A _
    dsimp only [coeff, ε₁, ε₂]
    rw [Finset.prod_mul_distrib, hprod_zpow A]; ring
  rw [hsub, hEq, sub_self]

/-- **General Semi-Markovian ADMG Vertex-Level `GF(2)` Parity Engine
(`admg_not_PGIdentifiable_of_walsh_gf2`):**
For ANY semi-Markovian ADMG `G`, ANY active confounder set `U_act ⊆ U`, and ANY parity vector
`gv : V → Bool`: if `∏ v ∈ A, wchi (gv v) = 1` (even parity) on every `ADMGCarrierValid` subset `A`
of every premise `p ∈ 𝒟`, while SOME `ADMGCarrierValid` subset `A*` of the target has
`∏ v ∈ A*, wchi (gv v) = -1` (odd parity), then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem admg_not_PGIdentifiable_of_walsh_gf2
    (G : SemiMarkovianGraph V U) (U_act : Finset U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
    (gv : V → Bool)
    (hPrem : ∀ p ∈ 𝒟, ∀ A, ADMGCarrierValid G U_act p.1 (Finset.univ \ p.2) A →
      ∏ v ∈ A, wchi (gv v) = 1)
    (hTarg : ∃ A, ADMGCarrierValid G U_act X_T (Finset.univ \ Y_T) A ∧
      ∏ v ∈ A, wchi (gv v) = -1) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let maxCard : ℕ := Finset.univ.sup (fun v : V => Fintype.card (ADMGVertexBit G v))
  let δ : ℝ := 1 / (2 * (2 : ℝ) ^ maxCard)
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_bound : ∀ v : V, δ < 1 / admgCard G v := by
    intro v
    have hle : Fintype.card (ADMGVertexBit G v) ≤ maxCard :=
      Finset.le_sup (f := fun v : V => Fintype.card (ADMGVertexBit G v)) (Finset.mem_univ v)
    have hpow : admgCard G v ≤ (2 : ℝ) ^ maxCard := by
      unfold admgCard
      exact pow_le_pow_right₀ (by norm_num) hle
    have hpos1 : (0 : ℝ) < admgCard G v := admgCard_pos G v
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ maxCard := by positivity
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) hpos1]
    nlinarith
  let ε₁ : V → ℝ := fun _ => δ
  let ε₂ : V → ℝ := fun v => wchi (gv v) * δ
  have hb₁ : ∀ v, |ε₁ v| < 1 / admgCard G v := fun v => by
    dsimp only [ε₁]; rw [abs_of_pos hδ_pos]; exact hδ_bound v
  have hb₂ : ∀ v, |ε₂ v| < 1 / admgCard G v := fun v => by
    dsimp only [ε₂]; rw [abs_mul, abs_wchi, one_mul, abs_of_pos hδ_pos]; exact hδ_bound v
  intro hID
  have hEq := hID (admgDom G)
    (admgWalshModel G U_act ε₁ hb₁) (admgWalshModel G U_act ε₂ hb₂)
    (admgWalshModel_isPositive G U_act ε₁ hb₁) (admgWalshModel_isPositive G U_act ε₂ hb₂)
    (fun p hp obs => by
      rw [admgWalshModel_QXY_expand, admgWalshModel_QXY_expand]
      apply Finset.sum_congr rfl; intro A hA
      have hAV := (Finset.mem_filter.mp hA).2
      dsimp only [ε₁, ε₂]
      rw [Finset.prod_mul_distrib, hPrem p hp A hAV, one_mul])
    (admgObsZero G)
  rw [admgWalshModel_QXY_obsZero, admgWalshModel_QXY_obsZero] at hEq
  let P_T : Finset V := Finset.univ \ Y_T
  let S_T : Finset (Finset V) := P_T.powerset.filter (ADMGCarrierValid G U_act X_T P_T)
  have hsub : (∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) *
        (∏ _v ∈ A, δ) * (1 - ∏ v ∈ A, wchi (gv v))) = 0 := by
    have h1 : (∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) *
          (∏ _v ∈ A, δ) * (1 - ∏ v ∈ A, wchi (gv v))) =
        (∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) * (∏ v ∈ A, ε₁ v)) -
        (∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) * (∏ v ∈ A, ε₂ v)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro A _
      dsimp only [ε₁, ε₂]; rw [Finset.prod_mul_distrib]; ring
    rw [h1, hEq, sub_self]
  obtain ⟨A₀, hA₀V, hA₀odd⟩ := hTarg
  have hA₀mem : A₀ ∈ S_T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA₀V.1, hA₀V⟩
  have hpos : 0 < ∑ A ∈ S_T, (∏ v ∈ P_T \ A, (1 / admgCard G v)) * (∏ w ∈ P_T \ X_T, admgCard G w) *
      (∏ _v ∈ A, δ) * (1 - ∏ v ∈ A, wchi (gv v)) := by
    refine Finset.sum_pos' (fun A _ => ?_) ⟨A₀, hA₀mem, ?_⟩
    · have habs : |∏ v ∈ A, wchi (gv v)| = 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun _ _ => abs_wchi _)
      have hle1 : ∏ v ∈ A, wchi (gv v) ≤ 1 := (abs_le.mp (le_of_eq habs)).2
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (Finset.prod_nonneg (fun v _ => (div_pos one_pos (admgCard_pos G v)).le))
        (Finset.prod_nonneg (fun w _ => (admgCard_pos G w).le)))
        (Finset.prod_nonneg (fun _ _ => hδ_pos.le))) (by linarith)
    · rw [hA₀odd]
      exact mul_pos (mul_pos (mul_pos
        (Finset.prod_pos (fun v _ => div_pos one_pos (admgCard_pos G v)))
        (Finset.prod_pos (fun w _ => admgCard_pos G w)))
        (Finset.prod_pos (fun _ _ => hδ_pos))) (by norm_num)
  linarith

/-! #### C-Component-Level Specialization (`U_act = Finset.univ`) -/

/-- A subset `A ⊆ V` is c-component-closed in `G` iff every confounder `u : U` has either both or
neither of its children in `A`. -/
def CCompClosed (G : SemiMarkovianGraph V U) (A : Finset V) : Prop :=
  ∀ u : U, G.uChild₁ u ∈ A ↔ G.uChild₂ u ∈ A

/-- All global c-components of `G` contained in `A`. -/
def ccompsIn (G : SemiMarkovianGraph V U) (A : Finset V) : Finset (Finset V) :=
  (G.ccomps Finset.univ).filter (· ⊆ A)

/-- Canonical representative vertex of a global c-component `C ∈ G.ccomps Finset.univ`. -/
noncomputable def ccompRep (_G : SemiMarkovianGraph V U) (C : Finset V) : Option V :=
  if h : C.Nonempty then some (Classical.choose h) else none

lemma ccompRep_mem {G : SemiMarkovianGraph V U} {C : Finset V} (hC : C ∈ G.ccomps Finset.univ) :
    ∃ r ∈ C, ccompRep G C = some r := by
  have hne : C.Nonempty := (G.ccomps_isSingleCComp hC).1
  refine ⟨Classical.choose hne, Classical.choose_spec hne, ?_⟩
  simp [ccompRep, hne]

lemma ccompClosed_mem_ccompOf {G : SemiMarkovianGraph V U} {A : Finset V}
    (hCl : CCompClosed G A) {x y : V} (hx : x ∈ A) (hy : y ∈ G.ccompOf Finset.univ x) :
    y ∈ A := by
  have hpath := (G.mem_ccompOf_iff.mp hy).2
  clear hy
  induction hpath with
  | refl => exact hx
  | @tail b c _ hbc ih =>
    rcases hbc.2.2 with ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hCl u).mp ih
    · exact (hCl u).mpr ih

/-- Lift a c-component-level integer weight `w : Finset V → ℤ` to vertices by concentrating `w C`
on the canonical representative of each global c-component `C`. -/
noncomputable def ccompWeightToVertex (G : SemiMarkovianGraph V U) (w : Finset V → ℤ) (v : V) : ℤ :=
  if ccompRep G (G.ccompOf Finset.univ v) = some v then w (G.ccompOf Finset.univ v) else 0

/-- Lift a c-component-level `GF(2)` bit `g : Finset V → Bool` to vertices by concentrating `g C`
on the canonical representative of each global c-component `C`. -/
noncomputable def ccompBitToVertex (G : SemiMarkovianGraph V U) (g : Finset V → Bool) (v : V) : Bool :=
  if ccompRep G (G.ccompOf Finset.univ v) = some v then g (G.ccompOf Finset.univ v) else false

lemma sum_ccompWeightToVertex_eq {G : SemiMarkovianGraph V U} (w : Finset V → ℤ)
    {A : Finset V} (hCl : CCompClosed G A) :
    ∑ v ∈ A, ccompWeightToVertex G w v = ∑ C ∈ ccompsIn G A, w C := by
  -- Map each `C ∈ ccompsIn G A` to its unique representative `r ∈ C ⊆ A`!
  let repSet : Finset V := A.filter (fun v => ccompRep G (G.ccompOf Finset.univ v) = some v)
  have h1 : ∑ v ∈ A, ccompWeightToVertex G w v = ∑ v ∈ repSet, w (G.ccompOf Finset.univ v) := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun v => ccompRep G (G.ccompOf Finset.univ v) = some v)]
    have hzero : ∑ v ∈ A.filter (fun v => ¬ ccompRep G (G.ccompOf Finset.univ v) = some v),
        ccompWeightToVertex G w v = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      simp [ccompWeightToVertex, (Finset.mem_filter.mp hv).2]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl; intro v hv
    simp [ccompWeightToVertex, (Finset.mem_filter.mp hv).2]
  rw [h1]
  refine Finset.sum_bij (fun v _ => G.ccompOf Finset.univ v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), fun y hy => ?_⟩
    exact ccompClosed_mem_ccompOf hCl hvA hy
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hrep₁ := (Finset.mem_filter.mp hv₁).2
    have hrep₂ := (Finset.mem_filter.mp hv₂).2
    rw [hEq] at hrep₁
    exact Option.some.inj (hrep₁.symm.trans hrep₂)
  · intro C hC
    have hCG : C ∈ G.ccomps Finset.univ := (Finset.mem_filter.mp hC).1
    have hCA : C ⊆ A := (Finset.mem_filter.mp hC).2
    obtain ⟨r, hrC, hrep⟩ := ccompRep_mem hCG
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCG
    have hcEq : G.ccompOf Finset.univ r = G.ccompOf Finset.univ x := G.ccompOf_eq_of_mem hrC
    refine ⟨r, Finset.mem_filter.mpr ⟨hCA hrC, by rw [hcEq]; exact hrep⟩, hcEq⟩

lemma prod_wchi_ccompBitToVertex_eq {G : SemiMarkovianGraph V U} (g : Finset V → Bool)
    {A : Finset V} (hCl : CCompClosed G A) :
    ∏ v ∈ A, wchi (ccompBitToVertex G g v) = ∏ C ∈ ccompsIn G A, wchi (g C) := by
  let repSet : Finset V := A.filter (fun v => ccompRep G (G.ccompOf Finset.univ v) = some v)
  have h1 : ∏ v ∈ A, wchi (ccompBitToVertex G g v) = ∏ v ∈ repSet, wchi (g (G.ccompOf Finset.univ v)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not A (fun v => ccompRep G (G.ccompOf Finset.univ v) = some v)]
    have hone : ∏ v ∈ A.filter (fun v => ¬ ccompRep G (G.ccompOf Finset.univ v) = some v),
        wchi (ccompBitToVertex G g v) = 1 := by
      apply Finset.prod_eq_one; intro v hv
      simp [ccompBitToVertex, (Finset.mem_filter.mp hv).2, wchi]
    rw [hone, mul_one]
    apply Finset.prod_congr rfl; intro v hv
    simp [ccompBitToVertex, (Finset.mem_filter.mp hv).2]
  rw [h1]
  refine Finset.prod_bij (fun v _ => G.ccompOf Finset.univ v) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro v hv
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), fun y hy => ?_⟩
    exact ccompClosed_mem_ccompOf hCl hvA hy
  · intro v₁ hv₁ v₂ hv₂ hEq
    have hrep₁ := (Finset.mem_filter.mp hv₁).2
    have hrep₂ := (Finset.mem_filter.mp hv₂).2
    rw [hEq] at hrep₁
    exact Option.some.inj (hrep₁.symm.trans hrep₂)
  · intro C hC
    have hCG : C ∈ G.ccomps Finset.univ := (Finset.mem_filter.mp hC).1
    have hCA : C ⊆ A := (Finset.mem_filter.mp hC).2
    obtain ⟨r, hrC, hrep⟩ := ccompRep_mem hCG
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCG
    have hcEq : G.ccompOf Finset.univ r = G.ccompOf Finset.univ x := G.ccompOf_eq_of_mem hrC
    refine ⟨r, Finset.mem_filter.mpr ⟨hCA hrC, by rw [hcEq]; exact hrep⟩, hcEq⟩

/-- **HEADLINE THEOREM 2 — Universal Semi-Markovian ADMG C-Component `ℤ`-Scaling Non-ID Engine
(`admg_not_PGIdentifiable_of_ccomp_scaling`):**
On ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U`, if a c-component-level integer
weight `w : Finset V → ℤ` vanishes on every `ADMGCarrierValid` subset of every premise `p ∈ 𝒟`
while having nonzero sum on some `ADMGCarrierValid` subset of the target `(X_T, Y_T)`, then
`¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem admg_not_PGIdentifiable_of_ccomp_scaling
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
    (w : Finset V → ℤ)
    (hPrem : ∀ p ∈ 𝒟, ∀ A, ADMGCarrierValid G Finset.univ p.1 (Finset.univ \ p.2) A →
      ∑ C ∈ ccompsIn G A, w C = 0)
    (hTarg : ∃ A, ADMGCarrierValid G Finset.univ X_T (Finset.univ \ Y_T) A ∧
      ∑ C ∈ ccompsIn G A, w C ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  refine admg_not_PGIdentifiable_of_walsh_scaling G Finset.univ 𝒟 X_T Y_T
    (ccompWeightToVertex G w) ?_ ?_
  · intro p hp A hAV
    have hCl : CCompClosed G A := fun u => hAV.2.2.2 u (Finset.mem_univ u)
    rw [sum_ccompWeightToVertex_eq w hCl]
    exact hPrem p hp A hAV
  · obtain ⟨A, hAV, hne⟩ := hTarg
    have hCl : CCompClosed G A := fun u => hAV.2.2.2 u (Finset.mem_univ u)
    refine ⟨A, hAV, ?_⟩
    rw [sum_ccompWeightToVertex_eq w hCl]
    exact hne

/-- **HEADLINE THEOREM 3 — Universal Semi-Markovian ADMG C-Component `GF(2)` Parity Non-ID Engine
(`admg_not_PGIdentifiable_of_ccomp_gf2`):**
On ANY finite semi-Markovian ADMG `G : SemiMarkovianGraph V U`, if a c-component `GF(2)` bit
assignment `g : Finset V → Bool` has EVEN parity (`∏ C ∈ ccompsIn G A, wchi (g C) = 1`) on every
`ADMGCarrierValid` subset of every premise `p ∈ 𝒟`, while having ODD parity (`= -1`) on some
`ADMGCarrierValid` subset of the target `(X_T, Y_T)`, then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem admg_not_PGIdentifiable_of_ccomp_gf2
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
    (g : Finset V → Bool)
    (hPrem : ∀ p ∈ 𝒟, ∀ A, ADMGCarrierValid G Finset.univ p.1 (Finset.univ \ p.2) A →
      ∏ C ∈ ccompsIn G A, wchi (g C) = 1)
    (hTarg : ∃ A, ADMGCarrierValid G Finset.univ X_T (Finset.univ \ Y_T) A ∧
      ∏ C ∈ ccompsIn G A, wchi (g C) = -1) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  refine admg_not_PGIdentifiable_of_walsh_gf2 G Finset.univ 𝒟 X_T Y_T
    (ccompBitToVertex G g) ?_ ?_
  · intro p hp A hAV
    have hCl : CCompClosed G A := fun u => hAV.2.2.2 u (Finset.mem_univ u)
    rw [prod_wchi_ccompBitToVertex_eq g hCl]
    exact hPrem p hp A hAV
  · obtain ⟨A, hAV, hodd⟩ := hTarg
    have hCl : CCompClosed G A := fun u => hAV.2.2.2 u (Finset.mem_univ u)
    refine ⟨A, hAV, ?_⟩
    rw [prod_wchi_ccompBitToVertex_eq g hCl]
    exact hodd

/-- A query `(X, P)` is **ADMG-carrier-clean** iff its only `ADMGCarrierValid` subsets are `∅`
and its ancestral closure `G.ancIn P X`. -/
def ADMGCarrierClean (G : SemiMarkovianGraph V U) (X P : Finset V) : Prop :=
  ∀ A, ADMGCarrierValid G Finset.univ X P A → A = ∅ ∨ A = G.ancIn P X

/-- Clean-premise specialization of `admg_not_PGIdentifiable_of_ccomp_scaling`:
if every premise `p ∈ 𝒟` is `ADMGCarrierClean` and `w` vanishes on `ccompsIn G (ancIn (univ \ p.2) p.1)`
while having nonzero weight on `ccompsIn G (ancIn (univ \ Y_T) X_T)`, then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem admg_not_PGIdentifiable_of_ccomp_scaling_clean
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
    (hClean : ∀ p ∈ 𝒟, ADMGCarrierClean G p.1 (Finset.univ \ p.2))
    (hValidT : ADMGCarrierValid G Finset.univ X_T (Finset.univ \ Y_T)
      (G.ancIn (Finset.univ \ Y_T) X_T))
    (w : Finset V → ℤ)
    (hPrem : ∀ p ∈ 𝒟, ∑ C ∈ ccompsIn G (G.ancIn (Finset.univ \ p.2) p.1), w C = 0)
    (hTarg : ∑ C ∈ ccompsIn G (G.ancIn (Finset.univ \ Y_T) X_T), w C ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  refine admg_not_PGIdentifiable_of_ccomp_scaling G 𝒟 X_T Y_T w (fun p hp A hAV => ?_)
    ⟨G.ancIn (Finset.univ \ Y_T) X_T, hValidT, hTarg⟩
  rcases hClean p hp A hAV with rfl | rfl
  · have hemp : ccompsIn G ∅ = ∅ := by
      ext C; simp only [ccompsIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hC hsub
      obtain ⟨x, hx⟩ := (G.ccomps_isSingleCComp hC).1
      exact Finset.notMem_empty x (hsub hx)
    rw [hemp, Finset.sum_empty]
  · exact hPrem p hp

/-- Clean-premise `GF(2)` parity specialization of `admg_not_PGIdentifiable_of_ccomp_gf2`
phrased directly via a subset `S_C : Finset (Finset V)` of c-components with even premise
intersections and odd target intersection! -/
theorem admg_not_PGIdentifiable_of_ccomp_gf2_clean
    (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X_T Y_T : Finset V)
    (hClean : ∀ p ∈ 𝒟, ADMGCarrierClean G p.1 (Finset.univ \ p.2))
    (hValidT : ADMGCarrierValid G Finset.univ X_T (Finset.univ \ Y_T)
      (G.ancIn (Finset.univ \ Y_T) X_T))
    (S_C : Finset (Finset V))
    (hPrem : ∀ p ∈ 𝒟, Even (ccompsIn G (G.ancIn (Finset.univ \ p.2) p.1) ∩ S_C).card)
    (hTarg : Odd (ccompsIn G (G.ancIn (Finset.univ \ Y_T) X_T) ∩ S_C).card) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let g : Finset V → Bool := fun C => decide (C ∈ S_C)
  have hprod_eq : ∀ F : Finset (Finset V),
      (∏ C ∈ F, wchi (g C)) = (-1 : ℝ) ^ (F ∩ S_C).card := by
    intro F
    rw [← Finset.prod_filter_mul_prod_filter_not F (· ∈ S_C)]
    have h1 : ∏ C ∈ F.filter (· ∈ S_C), wchi (g C) = (-1 : ℝ) ^ (F ∩ S_C).card := by
      have hcongr : ∏ C ∈ F.filter (· ∈ S_C), wchi (g C) = ∏ _C ∈ F.filter (· ∈ S_C), (-1 : ℝ) :=
        Finset.prod_congr rfl (fun C hC => by simp [g, wchi, (Finset.mem_filter.mp hC).2])
      rw [hcongr, Finset.prod_const]
      congr 1
    have h2 : ∏ C ∈ F.filter (fun C => C ∉ S_C), wchi (g C) = 1 :=
      Finset.prod_eq_one (fun C hC => by simp [g, wchi, (Finset.mem_filter.mp hC).2])
    rw [h1, h2, mul_one]
  refine admg_not_PGIdentifiable_of_ccomp_gf2 G 𝒟 X_T Y_T g (fun p hp A hAV => ?_)
    ⟨G.ancIn (Finset.univ \ Y_T) X_T, hValidT, ?_⟩
  · rcases hClean p hp A hAV with rfl | rfl
    · have hemp : ccompsIn G ∅ = ∅ := by
        ext C; simp only [ccompsIn, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hC hsub
        obtain ⟨x, hx⟩ := (G.ccomps_isSingleCComp hC).1
        exact Finset.notMem_empty x (hsub hx)
      rw [hemp, Finset.prod_empty]
    · rw [hprod_eq, (hPrem p hp).neg_one_pow]
  · rw [hprod_eq, hTarg.neg_one_pow]

end ADMGObstructionEngines

/-! ============================================================================
    PART 2: ARBITRARY-`r`-LAYER SERIAL WIRE-STACK COLLAPSE & DECIDABILITY
    ============================================================================ -/

section MultiLayerWireStackCollapse

/-- State of an `r`-layer serial two-sided operator-swap chain `K -- B^{(0)} -- ⋯ -- B^{(r-1)} -- E`
on wire index type `K`: each wire `i : K` and layer `ℓ : Fin r` carries an 8-state `TwoSidedOpKind`. -/
@[ext]
structure MultiLayerOpState (r : ℕ) (K : Type) where
  sK : Bool
  sE : Bool
  wire : K → Fin r → TwoSidedOpKind

instance {r : ℕ} {K : Type} [Fintype K] [DecidableEq K] : DecidableEq (MultiLayerOpState r K) :=
  fun a b =>
    if h1 : a.sK = b.sK then
      if h2 : a.sE = b.sE then
        if h3 : a.wire = b.wire then isTrue (by cases a; cases b; simp_all)
        else isFalse (fun h => h3 (by cases h; rfl))
      else isFalse (fun h => h2 (by cases h; rfl))
    else isFalse (fun h => h1 (by cases h; rfl))

private def equivMultiLayerOpState (r : ℕ) (K : Type) :
    MultiLayerOpState r K ≃ Bool × Bool × (K → Fin r → TwoSidedOpKind) where
  toFun st := (st.sK, st.sE, st.wire)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeMultiLayerOpState (r : ℕ) (K : Type) [Fintype K] :
    Fintype (MultiLayerOpState r K) :=
  Fintype.ofEquiv _ (equivMultiLayerOpState r K).symm

/-- **Exact State-Space Cardinality (`card_multiLayerOpState`):**
`Fintype.card (MultiLayerOpState r K) = 4 * (8 ^ r) ^ Fintype.card K` for EVERY `r : ℕ`! -/
theorem card_multiLayerOpState (r : ℕ) (K : Type) [Fintype K] :
    Fintype.card (MultiLayerOpState r K) = 4 * (8 ^ r) ^ Fintype.card K := by
  rw [Fintype.card_congr (equivMultiLayerOpState r K), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, card_twoSidedOpKind]
  ring

/-- Arbitrary-depth `r`-layer serial wire-stack state: each `(i, ℓ)` carries an arbitrary-length
alternating generalized-inverse word `B_{b₀} G_{g₁} B_{b₁} ⋯ G_{gₙ} B_{bₙ}`. -/
structure MultiLayerWordState (r : ℕ) (K : Type) where
  sK : Bool
  sE : Bool
  wire : K → Fin r → TwoSidedOpWord

/-- Layer-by-layer exact collapse homomorphism `MultiLayerWordState r K → MultiLayerOpState r K`. -/
def collapseMultiLayerState {r : ℕ} {K : Type} (st : MultiLayerWordState r K) :
    MultiLayerOpState r K :=
  ⟨st.sK, st.sE, fun i ℓ => collapseWord (st.wire i ℓ)⟩

/-- Canonical embedding `MultiLayerOpState r K → MultiLayerWordState r K`. -/
def embedMultiLayerState {r : ℕ} {K : Type} (st : MultiLayerOpState r K) :
    MultiLayerWordState r K :=
  ⟨st.sK, st.sE, fun i ℓ => embedKind (st.wire i ℓ)⟩

@[simp] lemma collapse_embedMultiLayerState {r : ℕ} {K : Type} (st : MultiLayerOpState r K) :
    collapseMultiLayerState (embedMultiLayerState st) = st := by
  cases st; simp [collapseMultiLayerState, embedMultiLayerState]

/-- Single-step relation **`MultiLayerOpSwapStep 𝒢 ℳ ℱ`** on an `(m + 1)`-layer serial chain
(`r = m + 1 ≥ 1`):
- `swapLeft T` (`T ∈ 𝒢`): flips left anchor `sK` and applies `LeftWireStep st₁.sK` on layer `0`
  of every wire `i ∈ T`.
- `swapMid j S c` (`j : Fin m`, `S ∈ ℳ j`, `c : Bool`): interior layer-boundary swap across
  layers `(j.castSucc, j.succ)` on wire subset `S`, applying `RightWireStep c` on layer `j.castSucc`
  and `LeftWireStep c` on layer `j.succ` for every `i ∈ S`.
- `swapRight S` (`S ∈ ℱ`): flips right anchor `sE` and applies `RightWireStep st₁.sE` on layer
  `Fin.last m` of every wire `i ∈ S`. -/
inductive MultiLayerOpSwapStep {m : ℕ} {K : Type} [DecidableEq K]
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K)) :
    MultiLayerOpState (m + 1) K → MultiLayerOpState (m + 1) K → Prop where
  | swapLeft (T : Finset K) (hT : T ∈ 𝒢) (st₁ st₂ : MultiLayerOpState (m + 1) K)
      (hsK : st₂.sK = !st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i ℓ, ¬ (i ∈ T ∧ ℓ = 0) → st₂.wire i ℓ = st₁.wire i ℓ)
      (hin : ∀ i, i ∈ T → LeftWireStep st₁.sK (st₁.wire i 0) (st₂.wire i 0)) :
      MultiLayerOpSwapStep 𝒢 ℳ ℱ st₁ st₂
  | swapMid (j : Fin m) (S : Finset K) (hS : S ∈ ℳ j) (c : Bool)
      (st₁ st₂ : MultiLayerOpState (m + 1) K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i ℓ, ¬ (i ∈ S ∧ (ℓ = j.castSucc ∨ ℓ = j.succ)) → st₂.wire i ℓ = st₁.wire i ℓ)
      (hinL : ∀ i, i ∈ S → RightWireStep c (st₁.wire i j.castSucc) (st₂.wire i j.castSucc))
      (hinR : ∀ i, i ∈ S → LeftWireStep c (st₁.wire i j.succ) (st₂.wire i j.succ)) :
      MultiLayerOpSwapStep 𝒢 ℳ ℱ st₁ st₂
  | swapRight (S : Finset K) (hS : S ∈ ℱ) (st₁ st₂ : MultiLayerOpState (m + 1) K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = !st₁.sE)
      (hout : ∀ i ℓ, ¬ (i ∈ S ∧ ℓ = Fin.last m) → st₂.wire i ℓ = st₁.wire i ℓ)
      (hin : ∀ i, i ∈ S → RightWireStep st₁.sE (st₁.wire i (Fin.last m)) (st₂.wire i (Fin.last m))) :
      MultiLayerOpSwapStep 𝒢 ℳ ℱ st₁ st₂

/-- Arbitrary-depth single-layer generalized-inverse word rewriting relation
**`MultiLayerWordStep 𝒢 ℳ ℱ`** on an `(m + 1)`-layer serial chain. -/
inductive MultiLayerWordStep {m : ℕ} {K : Type} [DecidableEq K]
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K)) :
    MultiLayerWordState (m + 1) K → MultiLayerWordState (m + 1) K → Prop where
  | swapLeft (T : Finset K) (hT : T ∈ 𝒢) (st₁ st₂ : MultiLayerWordState (m + 1) K)
      (hsK : st₂.sK = !st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i ℓ, ¬ (i ∈ T ∧ ℓ = 0) → st₂.wire i ℓ = st₁.wire i ℓ)
      (hin : ∀ i, i ∈ T → LeftWordStep st₁.sK (st₁.wire i 0) (st₂.wire i 0)) :
      MultiLayerWordStep 𝒢 ℳ ℱ st₁ st₂
  | swapMid (j : Fin m) (S : Finset K) (hS : S ∈ ℳ j) (c : Bool)
      (st₁ st₂ : MultiLayerWordState (m + 1) K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i ℓ, ¬ (i ∈ S ∧ (ℓ = j.castSucc ∨ ℓ = j.succ)) → st₂.wire i ℓ = st₁.wire i ℓ)
      (hinL : ∀ i, i ∈ S → RightWordStep c (st₁.wire i j.castSucc) (st₂.wire i j.castSucc))
      (hinR : ∀ i, i ∈ S → LeftWordStep c (st₁.wire i j.succ) (st₂.wire i j.succ)) :
      MultiLayerWordStep 𝒢 ℳ ℱ st₁ st₂
  | swapRight (S : Finset K) (hS : S ∈ ℱ) (st₁ st₂ : MultiLayerWordState (m + 1) K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = !st₁.sE)
      (hout : ∀ i ℓ, ¬ (i ∈ S ∧ ℓ = Fin.last m) → st₂.wire i ℓ = st₁.wire i ℓ)
      (hin : ∀ i, i ∈ S → RightWordStep st₁.sE (st₁.wire i (Fin.last m)) (st₂.wire i (Fin.last m))) :
      MultiLayerWordStep 𝒢 ℳ ℱ st₁ st₂

/-- **HEADLINE THEOREM 4 — Exact Arbitrary-`r`-Layer Serial Wire-Stack Collapse
(`multiLayerWord_reachable_iff_multiLayerOpSwap_reachable`):**
For EVERY layer depth `r = m + 1 ≥ 1`, arbitrary-depth single-layer generalized-inverse word
rewriting (`MultiLayerWordStep 𝒢 ℳ ℱ`) has the **EXACT SAME reachability** as the finite-state
8-states-per-layer calculus (`MultiLayerOpSwapStep 𝒢 ℳ ℱ`) of cardinality `4 * (8 ^ (m + 1)) ^ |K|`! -/
theorem multiLayerWord_reachable_iff_multiLayerOpSwap_reachable {m : ℕ} {K : Type} [DecidableEq K]
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K)) :
    Relation.ReflTransGen (MultiLayerWordStep 𝒢 ℳ ℱ)
      ⟨false, false, fun _ _ => .base false⟩ ⟨true, true, fun _ _ => .base true⟩ ↔
    Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ)
      ⟨false, false, fun _ _ => .f0⟩ ⟨true, true, fun _ _ => .f1⟩ := by
  constructor
  · intro hp
    have hmap : ∀ st₁ st₂, Relation.ReflTransGen (MultiLayerWordStep 𝒢 ℳ ℱ) st₁ st₂ →
        Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ)
          (collapseMultiLayerState st₁) (collapseMultiLayerState st₂) := by
      intro st₁ st₂ h; induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hstep with
        | swapLeft T hT a b hsK hsE hout hin =>
          exact .swapLeft T hT _ _ hsK hsE
            (fun i ℓ h => by simp [collapseMultiLayerState, hout i ℓ h])
            (fun i hi => leftWordStep_collapse (hin i hi))
        | swapMid j S hS c a b hsK hsE hout hinL hinR =>
          exact .swapMid j S hS c _ _ hsK hsE
            (fun i ℓ h => by simp [collapseMultiLayerState, hout i ℓ h])
            (fun i hi => rightWordStep_collapse (hinL i hi))
            (fun i hi => leftWordStep_collapse (hinR i hi))
        | swapRight S hS a b hsK hsE hout hin =>
          exact .swapRight S hS _ _ hsK hsE
            (fun i ℓ h => by simp [collapseMultiLayerState, hout i ℓ h])
            (fun i hi => rightWordStep_collapse (hin i hi))
    exact hmap _ _ hp
  · intro hp
    have hlift : ∀ st₁ st₂, Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ) st₁ st₂ →
        Relation.ReflTransGen (MultiLayerWordStep 𝒢 ℳ ℱ)
          (embedMultiLayerState st₁) (embedMultiLayerState st₂) := by
      intro st₁ st₂ h; induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hstep with
        | swapLeft T hT a b hsK hsE hout hin =>
          exact .swapLeft T hT _ _ hsK hsE
            (fun i ℓ h => by simp [embedMultiLayerState, hout i ℓ h])
            (fun i hi => leftWireStep_to_word (hin i hi))
        | swapMid j S hS c a b hsK hsE hout hinL hinR =>
          exact .swapMid j S hS c _ _ hsK hsE
            (fun i ℓ h => by simp [embedMultiLayerState, hout i ℓ h])
            (fun i hi => rightWireStep_to_word (hinL i hi))
            (fun i hi => leftWireStep_to_word (hinR i hi))
        | swapRight S hS a b hsK hsE hout hin =>
          exact .swapRight S hS _ _ hsK hsE
            (fun i ℓ h => by simp [embedMultiLayerState, hout i ℓ h])
            (fun i hi => rightWireStep_to_word (hin i hi))
    exact hlift _ _ hp

/-- **HEADLINE THEOREM 5 — Exact Finite-State Decidability of `r`-Layer `MultiLayerOpSwap`
(`multiLayerOpSwap_reachable_iff_reachN`):**
For EVERY layer depth `r = m + 1 ≥ 1` and finite wire index type `K`, reachability in
`MultiLayerOpSwapStep 𝒢 ℳ ℱ` is equivalent to bounded reachability in strictly fewer than
`4 * (8 ^ (m + 1)) ^ Fintype.card K` steps! -/
theorem multiLayerOpSwap_reachable_iff_reachN {m : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K))
    (st₁ st₂ : MultiLayerOpState (m + 1) K) :
    Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ) st₁ st₂ ↔
      ∃ n < 4 * (8 ^ (m + 1)) ^ Fintype.card K, ReachN (MultiLayerOpSwapStep 𝒢 ℳ ℱ) n st₁ st₂ := by
  rw [← card_multiLayerOpState (m + 1) K]
  exact reflTransGen_iff_exists_reachN_lt_card (MultiLayerOpSwapStep 𝒢 ℳ ℱ) st₁ st₂

/-- **Finite-State Decidability of Arbitrary-Depth `r`-Layer Wire-Stack Rewriting
(`multiLayerWord_reachable_iff_reachN`):**
Arbitrary-depth `r = m + 1` serial wire-stack reachability is decidable via bounded search
of length `< 4 * (8 ^ (m + 1)) ^ |K|`! -/
theorem multiLayerWord_reachable_iff_reachN {m : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K)) :
    Relation.ReflTransGen (MultiLayerWordStep 𝒢 ℳ ℱ)
      ⟨false, false, fun _ _ => .base false⟩ ⟨true, true, fun _ _ => .base true⟩ ↔
      ∃ n < 4 * (8 ^ (m + 1)) ^ Fintype.card K,
        ReachN (MultiLayerOpSwapStep 𝒢 ℳ ℱ) n
          ⟨false, false, fun _ _ => .f0⟩ ⟨true, true, fun _ _ => .f1⟩ :=
  (multiLayerWord_reachable_iff_multiLayerOpSwap_reachable 𝒢 ℳ ℱ).trans
    (multiLayerOpSwap_reachable_iff_reachN 𝒢 ℳ ℱ _ _)

/-- Exact `r = 1` (`m = 0`) specialization: `MultiLayerOpSwapStep` with 1 layer coincides
identically with Level-10 `TwoSidedOpSwapStep`! -/
theorem multiLayerOpSwap_one_iff_twoSidedOpSwap {K : Type} [DecidableEq K]
    (𝒢 ℱ : Finset (Finset K)) :
    Relation.ReflTransGen (MultiLayerOpSwapStep (m := 0) 𝒢 (fun j => Fin.elim0 j) ℱ)
      ⟨false, false, fun _ _ => .f0⟩ ⟨true, true, fun _ _ => .f1⟩ ↔
    Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ := by
  constructor
  · intro hp
    have hmap : ∀ st₁ st₂,
        Relation.ReflTransGen (MultiLayerOpSwapStep (m := 0) 𝒢 (fun j => Fin.elim0 j) ℱ) st₁ st₂ →
        Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
          ⟨st₁.sK, st₁.sE, fun i => st₁.wire i 0⟩ ⟨st₂.sK, st₂.sE, fun i => st₂.wire i 0⟩ := by
      intro st₁ st₂ h; induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hs with
        | swapLeft T hT a b hsK hsE hout hin =>
          exact .swapY T hT _ _ hsK hsE (fun i hi => hout i 0 (fun h => hi h.1)) hin
        | swapMid j => exact Fin.elim0 j
        | swapRight S hS a b hsK hsE hout hin =>
          exact .swapX S hS _ _ hsK hsE (fun i hi => hout i 0 (fun h => hi h.1)) hin
    exact hmap _ _ hp
  · intro hp
    have hlift : ∀ st₁ st₂, Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ) st₁ st₂ →
        Relation.ReflTransGen (MultiLayerOpSwapStep (m := 0) 𝒢 (fun j => Fin.elim0 j) ℱ)
          ⟨st₁.sK, st₁.sE, fun i _ => st₁.wire i⟩ ⟨st₂.sK, st₂.sE, fun i _ => st₂.wire i⟩ := by
      intro st₁ st₂ h; induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hs with
        | swapY T hT a b hsK hsE hout hin =>
          exact .swapLeft T hT _ _ hsK hsE
            (fun i ℓ h => hout i (fun hi => h ⟨hi, Fin.eq_zero ℓ⟩)) hin
        | swapX S hS a b hsK hsE hout hin =>
          exact .swapRight S hS _ _ hsK hsE
            (fun i ℓ h => hout i (fun hi => h ⟨hi, Fin.eq_zero ℓ⟩)) hin
    exact hlift _ _ hp

/-! #### Universal `GF(2)` Parity Obstruction for `r`-Layer `MultiLayerOpSwap` -/

private lemma sum_nat_mod2_flip_set {α : Type*} [DecidableEq α] (A F : Finset α) (f g : α → Bool)
    (hout : ∀ x, x ∉ F → g x = f x) (hin : ∀ x, x ∈ F → g x = !(f x)) :
    (∑ x ∈ A, (g x).toNat) % 2 = ((∑ x ∈ A, (f x).toNat) + (F ∩ A).card) % 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    by_cases haF : a ∈ F
    · have hcard : (F ∩ insert a s).card = (F ∩ s).card + 1 := by
        have h1 : F ∩ insert a s = insert a (F ∩ s) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxF, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hxF, hxs⟩
          · rintro (rfl | ⟨hxF, hxs⟩); exact ⟨haF, Or.inl rfl⟩; exact ⟨hxF, Or.inr hxs⟩
        rw [h1, Finset.card_insert_of_notMem (fun h => has (Finset.mem_inter.mp h).2)]
      rw [hcard, hin a haF]
      have hga : (!(f a)).toNat % 2 = ((f a).toNat + 1) % 2 := by cases f a <;> rfl
      omega
    · have hcard : (F ∩ insert a s).card = (F ∩ s).card := by
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxF, rfl | hxs⟩; exact False.elim (haF hxF); exact ⟨hxF, hxs⟩
        · rintro ⟨hxF, hxs⟩; exact ⟨hxF, Or.inr hxs⟩
      rw [hcard, hout a haF]
      omega

/-- **HEADLINE THEOREM 6 — Universal `GF(2)` Parity Obstruction for `r`-Layer `MultiLayerOpSwap`
(`not_multiLayerOpSwap_of_parity`):**
If `(cK, cE, A)` (`A ⊆ K × Fin (m + 1)`) annihilates every left premise `T ∈ 𝒢`, every interior
boundary premise `S ∈ ℳ j`, and every right premise `S ∈ ℱ` modulo 2, while having odd goal parity,
then NO `MultiLayerOpSwapStep` (nor `MultiLayerWordStep`) derivation exists! -/
theorem not_multiLayerOpSwap_of_parity {m : ℕ} {K : Type} [DecidableEq K]
    {𝒢 : Finset (Finset K)} {ℳ : Fin m → Finset (Finset K)} {ℱ : Finset (Finset K)}
    (cK cE : Bool) (A : Finset (K × Fin (m + 1)))
    (hG : ∀ T ∈ 𝒢, (cK.toNat + ((T.image (fun i => (i, (0 : Fin (m + 1))))) ∩ A).card) % 2 = 0)
    (hM : ∀ (j : Fin m), ∀ S ∈ ℳ j,
      (((S.image (fun i => (i, j.castSucc)) ∪ S.image (fun i => (i, j.succ))) ∩ A).card) % 2 = 0)
    (hF : ∀ S ∈ ℱ, (cE.toNat + ((S.image (fun i => (i, Fin.last m))) ∩ A).card) % 2 = 0)
    (hodd : (cK.toNat + cE.toNat + A.card) % 2 = 1)
    (hpath : Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ)
      ⟨false, false, fun _ _ => .f0⟩ ⟨true, true, fun _ _ => .f1⟩) : False := by
  let inv (st : MultiLayerOpState (m + 1) K) : ℕ :=
    ((if cK then st.sK.toNat else 0) + (if cE then st.sE.toNat else 0) +
      ∑ p ∈ A, (opTotalXOR (st.wire p.1 p.2)).toNat) % 2
  have hstep : ∀ st₁ st₂, MultiLayerOpSwapStep 𝒢 ℳ ℱ st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hs
    cases hs with
    | swapLeft T hT st₁ st₂ hsK hsE hout hin =>
      let FL : Finset (K × Fin (m + 1)) := T.image (fun i => (i, (0 : Fin (m + 1))))
      have hA := sum_nat_mod2_flip_set A FL
        (fun p => opTotalXOR (st₁.wire p.1 p.2)) (fun p => opTotalXOR (st₂.wire p.1 p.2))
        (fun p hp => by
          have hnot : ¬ (p.1 ∈ T ∧ p.2 = 0) := by
            rintro ⟨h1, h2⟩; apply hp
            exact Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl h2.symm⟩
          rw [hout p.1 p.2 hnot])
        (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, hiT, rfl⟩
          exact opTotalXOR_leftWireStep (hin i hiT))
      have hT0 := hG T hT
      dsimp only [FL] at hA
      dsimp only [inv]; rw [hsK, hsE]
      cases cK <;> cases st₁.sK <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,
        Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hT0 ⊢ <;> omega
    | swapMid j S hS c st₁ st₂ hsK hsE hout hinL hinR =>
      let FM : Finset (K × Fin (m + 1)) :=
        S.image (fun i => (i, j.castSucc)) ∪ S.image (fun i => (i, j.succ))
      have hA := sum_nat_mod2_flip_set A FM
        (fun p => opTotalXOR (st₁.wire p.1 p.2)) (fun p => opTotalXOR (st₂.wire p.1 p.2))
        (fun p hp => by
          have hnot : ¬ (p.1 ∈ S ∧ (p.2 = j.castSucc ∨ p.2 = j.succ)) := by
            rintro ⟨h1, h2 | h2⟩ <;> apply hp
            · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl h2.symm⟩)
            · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl h2.symm⟩)
          rw [hout p.1 p.2 hnot])
        (fun p hp => by
          rcases Finset.mem_union.mp hp with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i, hiS, rfl⟩
            exact opTotalXOR_rightWireStep (hinL i hiS)
          · rcases Finset.mem_image.mp h2 with ⟨i, hiS, rfl⟩
            exact opTotalXOR_leftWireStep (hinR i hiS))
      have hM0 := hM j S hS
      dsimp only [FM] at hA
      dsimp only [inv]; rw [hsK, hsE]; omega
    | swapRight S hS st₁ st₂ hsK hsE hout hin =>
      let FR : Finset (K × Fin (m + 1)) := S.image (fun i => (i, Fin.last m))
      have hA := sum_nat_mod2_flip_set A FR
        (fun p => opTotalXOR (st₁.wire p.1 p.2)) (fun p => opTotalXOR (st₂.wire p.1 p.2))
        (fun p hp => by
          have hnot : ¬ (p.1 ∈ S ∧ p.2 = Fin.last m) := by
            rintro ⟨h1, h2⟩; apply hp
            exact Finset.mem_image.mpr ⟨p.1, h1, Prod.ext rfl h2.symm⟩
          rw [hout p.1 p.2 hnot])
        (fun p hp => by
          rcases Finset.mem_image.mp hp with ⟨i, hiS, rfl⟩
          exact opTotalXOR_rightWireStep (hin i hiS))
      have hS0 := hF S hS
      dsimp only [FR] at hA
      dsimp only [inv]; rw [hsK, hsE]
      cases cE <;> cases st₁.sE <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,
        Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hS0 ⊢ <;> omega
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ) st₁ st₂ →
      inv st₁ = inv st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hpres _ _ hpath
  have h0 : inv ⟨false, false, fun _ _ => .f0⟩ = 0 := by dsimp only [inv]; simp [opTotalXOR]
  have h1 : inv ⟨true, true, fun _ _ => .f1⟩ = 1 := by
    dsimp only [inv]
    have hsum : ∑ _p ∈ A, (opTotalXOR .f1).toNat = A.card := by simp [opTotalXOR]
    rw [hsum]
    cases cK <;> cases cE <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true,
      ↓reduceIte] at hodd ⊢ <;> omega
  omega

/-! #### Unconditional Tensor Soundness Over ALL Finite Dimensions (`tensorMultiLayerOpSwap_eq`) -/

section EvalMultiLayer

variable {m : ℕ} {K : Type} [Fintype K] [DecidableEq K]
variable {I : K → Fin (m + 2) → Type}
variable [∀ i q, Fintype (I i q)] [∀ i q, DecidableEq (I i q)]

private lemma leftWireStep_factor_ml {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (B₁ B₂ : X → Y → ℝ) (G₁ G₂ : Y → X → ℝ)
    (hG₁ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₁ x y' * G₁ y' x' * B₁ x' y) = B₁ x y)
    (hG₂ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₂ x y' * G₂ y' x' * B₂ x' y) = B₂ x y)
    {c : Bool} {op₁ op₂ : TwoSidedOpKind} (h : LeftWireStep c op₁ op₂) :
    ∃ R : Y → Y → ℝ,
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₁ x y = ∑ y' : Y, (if c then B₂ x y' else B₁ x y') * R y' y) ∧
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₂ x y = ∑ y' : Y, (if !c then B₂ x y' else B₁ x y') * R y' y) := by
  have henc : ∀ l g r x y, wireOpMat B₁ B₂ G₁ G₂ (encWireOp l g r) x y =
      ∑ y' : Y, ∑ x' : X, (if l then B₂ x y' else B₁ x y') * (if g then G₂ y' x' else G₁ y' x') *
        (if r then B₂ x' y else B₁ x' y) := fun l g r x y => by
    cases l <;> cases g <;> cases r <;> simp [encWireOp, wireOpMat, hG₁, hG₂]
  cases h with
  | direct0 => refine ⟨fun y' y => if y' = y then 1 else 0, fun x y => by simp [wireOpMat], fun x y => by simp [wireOpMat]⟩
  | direct1 => refine ⟨fun y' y => if y' = y then 1 else 0, fun x y => by simp [wireOpMat], fun x y => by simp [wireOpMat]⟩
  | expand0 =>
    refine ⟨fun y' y => ∑ x' : X, G₁ y' x' * B₁ x' y, fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
      rw [← hG₁ x y]; apply Finset.sum_congr rfl; intro y' _; apply Finset.sum_congr rfl; intro x' _; ring
    · simp only [wireOpMat, Bool.not_false, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y' _; apply Finset.sum_congr rfl; intro x' _; ring
  | expand1 =>
    refine ⟨fun y' y => ∑ x' : X, G₂ y' x' * B₂ x' y, fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, ↓reduceIte, Finset.mul_sum]
      rw [← hG₂ x y]; apply Finset.sum_congr rfl; intro y' _; apply Finset.sum_congr rfl; intro x' _; ring
    · simp only [wireOpMat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y' _; apply Finset.sum_congr rfl; intro x' _; ring
  | flip c g r _ =>
    refine ⟨fun y' y => ∑ x' : X, (if g then G₂ y' x' else G₁ y' x') * (if r then B₂ x' y else B₁ x' y),
      fun x y => ?_, fun x y => ?_⟩
    · rw [henc c g r x y]; apply Finset.sum_congr rfl; intro y' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _; ring
    · rw [henc (!c) g r x y]; apply Finset.sum_congr rfl; intro y' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _; ring

private lemma rightWireStep_factor_ml {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (B₁ B₂ : X → Y → ℝ) (G₁ G₂ : Y → X → ℝ)
    (hG₁ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₁ x y' * G₁ y' x' * B₁ x' y) = B₁ x y)
    (hG₂ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₂ x y' * G₂ y' x' * B₂ x' y) = B₂ x y)
    {c : Bool} {op₁ op₂ : TwoSidedOpKind} (h : RightWireStep c op₁ op₂) :
    ∃ Lf : X → X → ℝ,
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₁ x y = ∑ x' : X, Lf x x' * (if c then B₂ x' y else B₁ x' y)) ∧
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₂ x y = ∑ x' : X, Lf x x' * (if !c then B₂ x' y else B₁ x' y)) := by
  have henc : ∀ l g r x y, wireOpMat B₁ B₂ G₁ G₂ (encWireOp l g r) x y =
      ∑ y' : Y, ∑ x' : X, (if l then B₂ x y' else B₁ x y') * (if g then G₂ y' x' else G₁ y' x') *
        (if r then B₂ x' y else B₁ x' y) := fun l g r x y => by
    cases l <;> cases g <;> cases r <;> simp [encWireOp, wireOpMat, hG₁, hG₂]
  cases h with
  | direct0 => refine ⟨fun x x' => if x = x' then 1 else 0, fun x y => by simp [wireOpMat], fun x y => by simp [wireOpMat]⟩
  | direct1 => refine ⟨fun x x' => if x = x' then 1 else 0, fun x y => by simp [wireOpMat], fun x y => by simp [wireOpMat]⟩
  | expand0 =>
    refine ⟨fun x x' => ∑ y' : Y, B₁ x y' * G₁ y' x', fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, Bool.false_eq_true, ↓reduceIte]
      rw [← hG₁ x y, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
    · simp only [wireOpMat, Bool.not_false, ↓reduceIte]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  | expand1 =>
    refine ⟨fun x x' => ∑ y' : Y, B₂ x y' * G₂ y' x', fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, ↓reduceIte]
      rw [← hG₂ x y, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
    · simp only [wireOpMat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  | flip c l g _ =>
    refine ⟨fun x x' => ∑ y' : Y, (if l then B₂ x y' else B₁ x y') * (if g then G₂ y' x' else G₁ y' x'),
      fun x y => ?_, fun x y => ?_⟩
    · rw [henc l g c x y, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
    · rw [henc l g (!c) x y, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]

private def splitLayer (q₀ : Fin (m + 2)) :
    (∀ (i : K) (q : Fin (m + 2)), I i q) ≃
      (∀ i : K, I i q₀) × (∀ (i : K) (q : {q : Fin (m + 2) // q ≠ q₀}), I i q.1) where
  toFun x := (fun i => x i q₀, fun i q => x i q.1)
  invFun p i q := if h : q = q₀ then h ▸ p.1 i else p.2 i ⟨q, h⟩
  left_inv x := by
    funext i q; dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, b⟩; ext i
    · simp
    · rename_i q; simp [q.2]

/-- Scalar contraction value of an `(m + 1)`-layer serial state `MultiLayerOpState (m + 1) K`. -/
def evalMultiLayerState
    (K₁ K₂ : (∀ i : K, I i 0) → ℝ)
    (B₁ B₂ : ∀ (i : K) (ℓ : Fin (m + 1)), I i ℓ.castSucc → I i ℓ.succ → ℝ)
    (G₁ G₂ : ∀ (i : K) (ℓ : Fin (m + 1)), I i ℓ.succ → I i ℓ.castSucc → ℝ)
    (E₁ E₂ : (∀ i : K, I i (Fin.last (m + 1))) → ℝ)
    (st : MultiLayerOpState (m + 1) K) : ℝ :=
  ∑ x : (∀ (i : K) (q : Fin (m + 2)), I i q),
    (if st.sK then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
    (∏ i : K, ∏ ℓ : Fin (m + 1),
      wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (st.wire i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
    (if st.sE then E₂ (fun i => x i (Fin.last (m + 1))) else E₁ (fun i => x i (Fin.last (m + 1))))

/-- **HEADLINE THEOREM 7 — Unconditional Soundness of Arbitrary-`r`-Layer `MultiLayerOpSwap`
(`tensorMultiLayerOpSwap_eq`):**
For EVERY layer depth `r = m + 1 ≥ 1`, ALL finite dimensions `I i q`, and ALL unconstrained signed
real tensors `(K₁, B₁, E₁)` and `(K₂, B₂, E₂)` matching on left premises `𝒢`, interior boundary
premises `ℳ`, and right premises `ℱ`, any `MultiLayerOpSwapStep` derivation proves exact equality
of the full `(m + 1)`-layer scalar contractions! Zero positivity, zero rank, zero SVD! -/
theorem tensorMultiLayerOpSwap_eq
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K))
    (K₁ K₂ : (∀ i : K, I i 0) → ℝ)
    (B₁ B₂ : ∀ (i : K) (ℓ : Fin (m + 1)), I i ℓ.castSucc → I i ℓ.succ → ℝ)
    (E₁ E₂ : (∀ i : K, I i (Fin.last (m + 1))) → ℝ)
    (hL : ∀ T ∈ 𝒢, ∀ (xR : ∀ i : (Finset.univ \ T : Finset K), I i 0)
        (yT : ∀ i : T, I i (0 : Fin (m + 1)).succ),
      ∑ xT : (∀ i : T, I i 0),
        K₁ (mergeSub (I := fun i => I i 0) T xT xR) * (∏ i : T, B₁ i.val 0 (xT i) (yT i)) =
      ∑ xT : (∀ i : T, I i 0),
        K₂ (mergeSub (I := fun i => I i 0) T xT xR) * (∏ i : T, B₂ i.val 0 (xT i) (yT i)))
    (hM : ∀ (j : Fin m), ∀ S ∈ ℳ j,
        ∀ (uS : ∀ i : S, I i j.castSucc.castSucc) (vS : ∀ i : S, I i j.succ.succ),
      ∏ i : S, (∑ z : I i j.castSucc.succ, B₁ i.val j.castSucc (uS i) z * B₁ i.val j.succ z (vS i)) =
      ∏ i : S, (∑ z : I i j.castSucc.succ, B₂ i.val j.castSucc (uS i) z * B₂ i.val j.succ z (vS i)))
    (hR : ∀ S ∈ ℱ, ∀ (xS : ∀ i : S, I i (Fin.last m).castSucc)
        (yR : ∀ i : (Finset.univ \ S : Finset K), I i (Fin.last (m + 1))),
      ∑ yS : (∀ i : S, I i (Fin.last (m + 1))),
        (∏ i : S, B₁ i.val (Fin.last m) (xS i) (yS i)) *
          E₁ (mergeSub (I := fun i => I i (Fin.last (m + 1))) S yS yR) =
      ∑ yS : (∀ i : S, I i (Fin.last (m + 1))),
        (∏ i : S, B₂ i.val (Fin.last m) (xS i) (yS i)) *
          E₂ (mergeSub (I := fun i => I i (Fin.last (m + 1))) S yS yR))
    (hpath : Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ)
      ⟨false, false, fun _ _ => .f0⟩ ⟨true, true, fun _ _ => .f1⟩) :
    (∑ x : (∀ (i : K) (q : Fin (m + 2)), I i q),
      K₁ (fun i => x i 0) *
      (∏ i : K, ∏ ℓ : Fin (m + 1), B₁ i ℓ (x i ℓ.castSucc) (x i ℓ.succ)) *
      E₁ (fun i => x i (Fin.last (m + 1)))) =
    (∑ x : (∀ (i : K) (q : Fin (m + 2)), I i q),
      K₂ (fun i => x i 0) *
      (∏ i : K, ∏ ℓ : Fin (m + 1), B₂ i ℓ (x i ℓ.castSucc) (x i ℓ.succ)) *
      E₂ (fun i => x i (Fin.last (m + 1)))) := by
  have hG₁_ex : ∀ (i : K) (ℓ : Fin (m + 1)),
      ∃ G : Matrix (I i ℓ.succ) (I i ℓ.castSucc) ℝ,
        Matrix.of (B₁ i ℓ) * G * Matrix.of (B₁ i ℓ) = Matrix.of (B₁ i ℓ) :=
    fun i ℓ => exists_generalized_inverse (Matrix.of (B₁ i ℓ))
  have hG₂_ex : ∀ (i : K) (ℓ : Fin (m + 1)),
      ∃ G : Matrix (I i ℓ.succ) (I i ℓ.castSucc) ℝ,
        Matrix.of (B₂ i ℓ) * G * Matrix.of (B₂ i ℓ) = Matrix.of (B₂ i ℓ) :=
    fun i ℓ => exists_generalized_inverse (Matrix.of (B₂ i ℓ))
  let G₁ : ∀ (i : K) (ℓ : Fin (m + 1)), I i ℓ.succ → I i ℓ.castSucc → ℝ :=
    fun i ℓ => Classical.choose (hG₁_ex i ℓ)
  let G₂ : ∀ (i : K) (ℓ : Fin (m + 1)), I i ℓ.succ → I i ℓ.castSucc → ℝ :=
    fun i ℓ => Classical.choose (hG₂_ex i ℓ)
  have hG₁ : ∀ i ℓ x y,
      (∑ y' : I i ℓ.succ, ∑ x' : I i ℓ.castSucc, B₁ i ℓ x y' * G₁ i ℓ y' x' * B₁ i ℓ x' y) = B₁ i ℓ x y := by
    intro i ℓ x y
    have hm := congrFun (congrFun (Classical.choose_spec (hG₁_ex i ℓ)) x) y
    change (∑ x' : I i ℓ.castSucc, (∑ y' : I i ℓ.succ, B₁ i ℓ x y' * G₁ i ℓ y' x') * B₁ i ℓ x' y) = B₁ i ℓ x y at hm
    rw [← hm, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  have hG₂ : ∀ i ℓ x y,
      (∑ y' : I i ℓ.succ, ∑ x' : I i ℓ.castSucc, B₂ i ℓ x y' * G₂ i ℓ y' x' * B₂ i ℓ x' y) = B₂ i ℓ x y := by
    intro i ℓ x y
    have hm := congrFun (congrFun (Classical.choose_spec (hG₂_ex i ℓ)) x) y
    change (∑ x' : I i ℓ.castSucc, (∑ y' : I i ℓ.succ, B₂ i ℓ x y' * G₂ i ℓ y' x') * B₂ i ℓ x' y) = B₂ i ℓ x y at hm
    rw [← hm, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  have hstep : ∀ st₁ st₂, MultiLayerOpSwapStep 𝒢 ℳ ℱ st₁ st₂ →
      evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₁ =
      evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₂ := by
    intro st₁ st₂ hst
    cases hst with
    | swapLeft T hT st₁ st₂ hsK hsE hout hin =>
      have hlast_ne0 : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      have hsucc_ne0 : ∀ ℓ : Fin (m + 1), ℓ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero
      have hcast_ne0 : ∀ ℓ : Fin (m + 1), ℓ ≠ 0 → ℓ.castSucc ≠ (0 : Fin (m + 2)) := by
        intro ℓ hℓ h; apply hℓ; exact Fin.ext (by simpa using congrArg Fin.val h)
      have hR_ex : ∀ i : T, ∃ R : I i.val (0 : Fin (m + 1)).succ → I i.val (0 : Fin (m + 1)).succ → ℝ,
          (∀ x y, wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₁.wire i.val 0) x y =
            ∑ y' : I i.val (0 : Fin (m + 1)).succ, (if st₁.sK then B₂ i.val 0 x y' else B₁ i.val 0 x y') * R y' y) ∧
          (∀ x y, wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₂.wire i.val 0) x y =
            ∑ y' : I i.val (0 : Fin (m + 1)).succ, (if !st₁.sK then B₂ i.val 0 x y' else B₁ i.val 0 x y') * R y' y) :=
        fun i => leftWireStep_factor_ml (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0)
          (hG₁ i.val 0) (hG₂ i.val 0) (hin i.val i.2)
      let R : ∀ i : T, I i.val (0 : Fin (m + 1)).succ → I i.val (0 : Fin (m + 1)).succ → ℝ :=
        fun i => Classical.choose (hR_ex i)
      have hR₁ : ∀ (i : T) x y, wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₁.wire i.val 0) x y =
          ∑ y' : I i.val (0 : Fin (m + 1)).succ, (if st₁.sK then B₂ i.val 0 x y' else B₁ i.val 0 x y') * R i y' y :=
        fun i => (Classical.choose_spec (hR_ex i)).1
      have hR₂ : ∀ (i : T) x y, wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₂.wire i.val 0) x y =
          ∑ y' : I i.val (0 : Fin (m + 1)).succ, (if !st₁.sK then B₂ i.val 0 x y' else B₁ i.val 0 x y') * R i y' y :=
        fun i => (Classical.choose_spec (hR_ex i)).2
      have hrew : ∀ (c : Bool) (w : K → Fin (m + 1) → TwoSidedOpKind)
          (hw_in : ∀ (i : T) x y, wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (w i.val 0) x y =
            ∑ y' : I i.val (0 : Fin (m + 1)).succ, (if c then B₂ i.val 0 x y' else B₁ i.val 0 x y') * R i y' y)
          (hw_out : ∀ i ℓ, ¬ (i ∈ T ∧ ℓ = 0) → w i ℓ = st₁.wire i ℓ),
          evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨c, st₁.sE, w⟩ =
          ∑ xRest : (∀ (i : K) (q : {q : Fin (m + 2) // q ≠ 0}), I i q.1),
          ∑ xR : (∀ i : (Finset.univ \ T : Finset K), I i 0),
          ∑ yT : (∀ i : T, I i (0 : Fin (m + 1)).succ),
            (∑ xT : (∀ i : T, I i 0),
              (if c then K₂ (mergeSub (I := fun i => I i 0) T xT xR)
                    else K₁ (mergeSub (I := fun i => I i 0) T xT xR)) *
              (∏ i : T, if c then B₂ i.val 0 (xT i) (yT i) else B₁ i.val 0 (xT i) (yT i))) *
            (∏ i : T, R i (yT i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
            (∏ i : (Finset.univ \ T : Finset K),
              wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₁.wire i.val 0)
                (xR i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
            (∏ i : K, ∏ ℓ : (Finset.univ.erase (0 : Fin (m + 1)) : Finset (Fin (m + 1))),
              wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                (xRest i ⟨ℓ.val.castSucc, hcast_ne0 ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                (xRest i ⟨ℓ.val.succ, hsucc_ne0 ℓ.val⟩)) *
            (if st₁.sE then E₂ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩)
                       else E₁ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩)) := by
        intro c w hw_in hw_out
        dsimp only [evalMultiLayerState]
        rw [← Equiv.sum_comp (splitLayer (I := I) 0).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro xRest _
        rw [← Equiv.sum_comp (splitPi (I := fun i => I i 0) T).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro xR _
        have hinner : ∀ xT : (∀ i : T, I i 0),
            let x0 := mergeSub (I := fun i => I i 0) T xT xR
            let x := (splitLayer (I := I) 0).symm (x0, xRest)
            (if c then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
            (∏ i : K, ∏ ℓ : Fin (m + 1),
              wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
            (if st₁.sE then E₂ (fun i => x i (Fin.last (m + 1))) else E₁ (fun i => x i (Fin.last (m + 1)))) =
            ∑ yT : (∀ i : T, I i (0 : Fin (m + 1)).succ),
              ((if c then K₂ x0 else K₁ x0) *
               (∏ i : T, if c then B₂ i.val 0 (xT i) (yT i) else B₁ i.val 0 (xT i) (yT i))) *
              (∏ i : T, R i (yT i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
              (∏ i : (Finset.univ \ T : Finset K),
                wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₁.wire i.val 0)
                  (xR i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
              (∏ i : K, ∏ ℓ : (Finset.univ.erase (0 : Fin (m + 1)) : Finset (Fin (m + 1))),
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_ne0 ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_ne0 ℓ.val⟩)) *
              (if st₁.sE then E₂ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩)
                         else E₁ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩)) := by
          intro xT x0 x
          have hx0 : (fun i => x i 0) = x0 := by funext i; simp [x, splitLayer]
          have hxLast : (fun i => x i (Fin.last (m + 1))) = fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩ := by
            funext i; simp [x, splitLayer, hlast_ne0]
          have hprodL : (∏ i : K, ∏ ℓ : Fin (m + 1),
                wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) =
              (∏ i : K, wireOpMat (B₁ i 0) (B₂ i 0) (G₁ i 0) (G₂ i 0) (w i 0)
                (x0 i) (xRest i ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
              (∏ i : K, ∏ ℓ : (Finset.univ.erase (0 : Fin (m + 1)) : Finset (Fin (m + 1))),
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_ne0 ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_ne0 ℓ.val⟩)) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro i _
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
            refine congrArg₂ (· * ·) ?_ ?_
            · simp [x, splitLayer]
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro ℓ _
              have hℓ0 : ℓ.val ≠ 0 := Finset.ne_of_mem_erase ℓ.2
              rw [hw_out i ℓ.val (fun h => hℓ0 h.2)]
              simp [x, splitLayer, hcast_ne0 ℓ.val hℓ0, hsucc_ne0 ℓ.val]
          have hprod0 : (∏ i : K, wireOpMat (B₁ i 0) (B₂ i 0) (G₁ i 0) (G₂ i 0) (w i 0)
                (x0 i) (xRest i ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) =
              (∏ i : (Finset.univ \ T : Finset K),
                wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₁.wire i.val 0)
                  (xR i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
              (∑ yT : (∀ i : T, I i (0 : Fin (m + 1)).succ),
                (∏ i : T, if c then B₂ i.val 0 (xT i) (yT i) else B₁ i.val 0 (xT i) (yT i)) *
                (∏ i : T, R i (yT i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩))) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ T)]
            congr 1
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro i _
              have hiT : i.val ∉ T := (Finset.mem_sdiff.mp i.2).2
              rw [hw_out i.val 0 (fun h => hiT h.1)]
              simp [x0, mergeSub, hiT]
            · rw [← Finset.prod_coe_sort]
              have hT_eq : (∏ i : T, wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0)
                    (w i.val 0) (x0 i.val) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) =
                  ∏ i : T, ∑ y' : I i.val (0 : Fin (m + 1)).succ,
                    (if c then B₂ i.val 0 (xT i) y' else B₁ i.val 0 (xT i) y') *
                    R i y' (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩) := by
                apply Finset.prod_congr rfl; intro i _
                have hx0i : x0 i.val = xT i := by simp [x0, mergeSub, i.2]
                rw [hx0i]
                exact hw_in i (xT i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)
              rw [hT_eq, Fintype.prod_sum]
              apply Finset.sum_congr rfl; intro yT _
              exact Finset.prod_mul_distrib
          rw [hx0, hxLast, hprodL, hprod0]
          simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro yT _; ring
        have hstep_sum : (∑ xT : (∀ i : T, I i 0),
            let x := (splitLayer (I := I) 0).symm ((splitPi (I := fun i => I i 0) T).symm (xT, xR), xRest)
            (if c then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
            (∏ i : K, ∏ ℓ : Fin (m + 1),
              wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
            (if st₁.sE then E₂ (fun i => x i (Fin.last (m + 1))) else E₁ (fun i => x i (Fin.last (m + 1))))) =
            ∑ xT : (∀ i : T, I i 0), ∑ yT : (∀ i : T, I i (0 : Fin (m + 1)).succ),
              ((if c then K₂ (mergeSub (I := fun i => I i 0) T xT xR)
                     else K₁ (mergeSub (I := fun i => I i 0) T xT xR)) *
               (∏ i : T, if c then B₂ i.val 0 (xT i) (yT i) else B₁ i.val 0 (xT i) (yT i))) *
              (∏ i : T, R i (yT i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
              (∏ i : (Finset.univ \ T : Finset K),
                wireOpMat (B₁ i.val 0) (B₂ i.val 0) (G₁ i.val 0) (G₂ i.val 0) (st₁.wire i.val 0)
                  (xR i) (xRest i.val ⟨(0 : Fin (m + 1)).succ, hsucc_ne0 0⟩)) *
              (∏ i : K, ∏ ℓ : (Finset.univ.erase (0 : Fin (m + 1)) : Finset (Fin (m + 1))),
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_ne0 ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_ne0 ℓ.val⟩)) *
              (if st₁.sE then E₂ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩)
                         else E₁ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne0⟩)) :=
          Finset.sum_congr rfl (fun xT _ => hinner xT)
        rw [hstep_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro yT _
        simp_rw [← Finset.sum_mul]
      have hst₁_eq : st₁ = ⟨st₁.sK, st₁.sE, st₁.wire⟩ := rfl
      have hst₂_eq : st₂ = ⟨!st₁.sK, st₁.sE, st₂.wire⟩ := by
        cases st₂; dsimp only at hsK hsE; subst hsK; subst hsE; rfl
      rw [hst₁_eq, hrew st₁.sK st₁.wire hR₁ (fun _ _ _ => rfl),
        hst₂_eq, hrew (!st₁.sK) st₂.wire hR₂ hout]
      apply Finset.sum_congr rfl; intro xRest _
      apply Finset.sum_congr rfl; intro xR _
      apply Finset.sum_congr rfl; intro yT _
      have hL_sw : (∑ xT : (∀ i : T, I i 0),
            (if st₁.sK then K₂ (mergeSub (I := fun i => I i 0) T xT xR)
                       else K₁ (mergeSub (I := fun i => I i 0) T xT xR)) *
            (∏ i : T, if st₁.sK then B₂ i.val 0 (xT i) (yT i) else B₁ i.val 0 (xT i) (yT i))) =
          ∑ xT : (∀ i : T, I i 0),
            (if !st₁.sK then K₂ (mergeSub (I := fun i => I i 0) T xT xR)
                        else K₁ (mergeSub (I := fun i => I i 0) T xT xR)) *
            (∏ i : T, if !st₁.sK then B₂ i.val 0 (xT i) (yT i) else B₁ i.val 0 (xT i) (yT i)) := by
        cases st₁.sK
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hL T hT xR yT
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hL T hT xR yT).symm
      rw [hL_sw]
    | swapMid j S hS c st₁ st₂ hsK hsE hout hinL hinR =>
      let q₀ : Fin (m + 2) := j.castSucc.succ
      have h0_ne : (0 : Fin (m + 2)) ≠ q₀ := (Fin.succ_ne_zero j.castSucc).symm
      have hlast_ne : Fin.last (m + 1) ≠ q₀ := by
        intro h; have hv := congrArg Fin.val h; simp [q₀] at hv; omega
      have hj_ne : j.castSucc ≠ j.succ := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have hcast_ne : ∀ ℓ : Fin (m + 1), ℓ ≠ j.succ → ℓ.castSucc ≠ q₀ := by
        intro ℓ hℓ h; apply hℓ; exact Fin.ext (by simpa [q₀] using congrArg Fin.val h)
      have hsucc_ne : ∀ ℓ : Fin (m + 1), ℓ ≠ j.castSucc → ℓ.succ ≠ q₀ := by
        intro ℓ hℓ h; apply hℓ
        have hv := congrArg Fin.val h; simp [q₀] at hv; exact Fin.ext hv
      have hL_ex : ∀ i : S, ∃ Lf : I i.val j.castSucc.castSucc → I i.val j.castSucc.castSucc → ℝ,
          (∀ x y, wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
              (st₁.wire i.val j.castSucc) x y =
            ∑ x' : I i.val j.castSucc.castSucc, Lf x x' * (if c then B₂ i.val j.castSucc x' y else B₁ i.val j.castSucc x' y)) ∧
          (∀ x y, wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
              (st₂.wire i.val j.castSucc) x y =
            ∑ x' : I i.val j.castSucc.castSucc, Lf x x' * (if !c then B₂ i.val j.castSucc x' y else B₁ i.val j.castSucc x' y)) :=
        fun i => rightWireStep_factor_ml (B₁ i.val j.castSucc) (B₂ i.val j.castSucc)
          (G₁ i.val j.castSucc) (G₂ i.val j.castSucc) (hG₁ i.val j.castSucc) (hG₂ i.val j.castSucc)
          (hinL i.val i.2)
      have hR_ex : ∀ i : S, ∃ R : I i.val j.succ.succ → I i.val j.succ.succ → ℝ,
          (∀ x y, wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
              (st₁.wire i.val j.succ) x y =
            ∑ y' : I i.val j.succ.succ, (if c then B₂ i.val j.succ x y' else B₁ i.val j.succ x y') * R y' y) ∧
          (∀ x y, wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
              (st₂.wire i.val j.succ) x y =
            ∑ y' : I i.val j.succ.succ, (if !c then B₂ i.val j.succ x y' else B₁ i.val j.succ x y') * R y' y) :=
        fun i => leftWireStep_factor_ml (B₁ i.val j.succ) (B₂ i.val j.succ)
          (G₁ i.val j.succ) (G₂ i.val j.succ) (hG₁ i.val j.succ) (hG₂ i.val j.succ)
          (hinR i.val i.2)
      let Lf : ∀ i : S, I i.val j.castSucc.castSucc → I i.val j.castSucc.castSucc → ℝ :=
        fun i => Classical.choose (hL_ex i)
      let R : ∀ i : S, I i.val j.succ.succ → I i.val j.succ.succ → ℝ :=
        fun i => Classical.choose (hR_ex i)
      have hLf₁ := fun i : S => (Classical.choose_spec (hL_ex i)).1
      have hLf₂ := fun i : S => (Classical.choose_spec (hL_ex i)).2
      have hRf₁ := fun i : S => (Classical.choose_spec (hR_ex i)).1
      have hRf₂ := fun i : S => (Classical.choose_spec (hR_ex i)).2
      let restLayers : Finset (Fin (m + 1)) := (Finset.univ.erase j.castSucc).erase j.succ
      have hrew : ∀ (b : Bool) (w : K → Fin (m + 1) → TwoSidedOpKind)
          (hwL : ∀ (i : S) x y, wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc)
              (G₁ i.val j.castSucc) (G₂ i.val j.castSucc) (w i.val j.castSucc) x y =
            ∑ x' : I i.val j.castSucc.castSucc, Lf i x x' * (if b then B₂ i.val j.castSucc x' y else B₁ i.val j.castSucc x' y))
          (hwR : ∀ (i : S) x y, wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ)
              (G₁ i.val j.succ) (G₂ i.val j.succ) (w i.val j.succ) x y =
            ∑ y' : I i.val j.succ.succ, (if b then B₂ i.val j.succ x y' else B₁ i.val j.succ x y') * R i y' y)
          (hw_out : ∀ i ℓ, ¬ (i ∈ S ∧ (ℓ = j.castSucc ∨ ℓ = j.succ)) → w i ℓ = st₁.wire i ℓ),
          evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨st₁.sK, st₁.sE, w⟩ =
          ∑ xRest : (∀ (i : K) (q : {q : Fin (m + 2) // q ≠ q₀}), I i q.1),
          ∑ zR : (∀ i : (Finset.univ \ S : Finset K), I i q₀),
          ∑ uS : (∀ i : S, I i j.castSucc.castSucc),
          ∑ vS : (∀ i : S, I i j.succ.succ),
            (if st₁.sK then K₂ (fun i => xRest i ⟨0, h0_ne⟩) else K₁ (fun i => xRest i ⟨0, h0_ne⟩)) *
            (∏ i : S, Lf i (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (uS i)) *
            (∏ i : S, ∑ z : I i.val q₀,
              (if b then B₂ i.val j.castSucc (uS i) z else B₁ i.val j.castSucc (uS i) z) *
              (if b then B₂ i.val j.succ z (vS i) else B₁ i.val j.succ z (vS i))) *
            (∏ i : S, R i (vS i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) *
            (∏ i : (Finset.univ \ S : Finset K),
              wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                (st₁.wire i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zR i) *
              wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                (st₁.wire i.val j.succ) (zR i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) *
            (∏ i : K, ∏ ℓ : restLayers,
              wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                (xRest i ⟨ℓ.val.castSucc, hcast_ne ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                (xRest i ⟨ℓ.val.succ, hsucc_ne ℓ.val (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ℓ.2))⟩)) *
            (if st₁.sE then E₂ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩)
                       else E₁ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩)) := by
        intro b w hwL hwR hw_out
        dsimp only [evalMultiLayerState]
        rw [← Equiv.sum_comp (splitLayer (I := I) q₀).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro xRest _
        rw [← Equiv.sum_comp (splitPi (I := fun i => I i q₀) S).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro zR _
        have hpair : ∀ (i : S),
            (∑ z : I i.val q₀,
              wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                (w i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) z *
              wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                (w i.val j.succ) z (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) =
            ∑ u : I i.val j.castSucc.castSucc, ∑ v : I i.val j.succ.succ,
              Lf i (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) u *
              (∑ z : I i.val q₀,
                (if b then B₂ i.val j.castSucc u z else B₁ i.val j.castSucc u z) *
                (if b then B₂ i.val j.succ z v else B₁ i.val j.succ z v)) *
              R i v (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩) := by
          intro i
          simp_rw [hwL i, hwR i]
          have hstep1 : ∀ z : I i.val q₀,
              (∑ u : I i.val j.castSucc.castSucc,
                Lf i (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) u *
                  (if b then B₂ i.val j.castSucc u z else B₁ i.val j.castSucc u z)) *
              (∑ v : I i.val j.succ.succ,
                (if b then B₂ i.val j.succ z v else B₁ i.val j.succ z v) *
                  R i v (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) =
              ∑ u : I i.val j.castSucc.castSucc, ∑ v : I i.val j.succ.succ,
                Lf i (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) u *
                ((if b then B₂ i.val j.castSucc u z else B₁ i.val j.castSucc u z) *
                 (if b then B₂ i.val j.succ z v else B₁ i.val j.succ z v)) *
                R i v (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩) := by
            intro z; rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
          simp_rw [hstep1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro v _
          rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hprod_S :
            (∑ zS : (∀ i : S, I i q₀),
              ∏ i : S,
                wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                  (w i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zS i) *
                wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                  (w i.val j.succ) (zS i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) =
            ∑ uS : (∀ i : S, I i j.castSucc.castSucc), ∑ vS : (∀ i : S, I i j.succ.succ),
              (∏ i : S, Lf i (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (uS i)) *
              (∏ i : S, ∑ z : I i.val q₀,
                (if b then B₂ i.val j.castSucc (uS i) z else B₁ i.val j.castSucc (uS i) z) *
                (if b then B₂ i.val j.succ z (vS i) else B₁ i.val j.succ z (vS i))) *
              (∏ i : S, R i (vS i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) := by
          rw [← Fintype.prod_sum (fun (i : S) (z : I i.val q₀) =>
            wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
              (w i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) z *
            wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
              (w i.val j.succ) z (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩))]
          simp_rw [hpair]
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl; intro uS _
          rw [Fintype.prod_sum]
          apply Finset.sum_congr rfl; intro vS _
          simp_rw [Finset.prod_mul_distrib]
        have houter : ∀ zS : (∀ i : S, I i q₀),
            let zAll := mergeSub (I := fun i => I i q₀) S zS zR
            let x := (splitLayer (I := I) q₀).symm (zAll, xRest)
            (if st₁.sK then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
            (∏ i : K, ∏ ℓ : Fin (m + 1),
              wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
            (if st₁.sE then E₂ (fun i => x i (Fin.last (m + 1))) else E₁ (fun i => x i (Fin.last (m + 1)))) =
            ((if st₁.sK then K₂ (fun i => xRest i ⟨0, h0_ne⟩) else K₁ (fun i => xRest i ⟨0, h0_ne⟩)) *
             (∏ i : (Finset.univ \ S : Finset K),
               wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                 (st₁.wire i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zR i) *
               wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                 (st₁.wire i.val j.succ) (zR i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) *
             (∏ i : K, ∏ ℓ : restLayers,
               wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                 (xRest i ⟨ℓ.val.castSucc, hcast_ne ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                 (xRest i ⟨ℓ.val.succ, hsucc_ne ℓ.val (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ℓ.2))⟩)) *
             (if st₁.sE then E₂ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩)
                        else E₁ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩))) *
            (∏ i : S,
              wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                (w i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zS i) *
              wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                (w i.val j.succ) (zS i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) := by
          intro zS zAll x
          have hx0 : (fun i => x i 0) = fun i => xRest i ⟨0, h0_ne⟩ := by
            funext i; simp [x, splitLayer, h0_ne]
          have hxLast : (fun i => x i (Fin.last (m + 1))) = fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩ := by
            funext i; simp [x, splitLayer, hlast_ne]
          have hprod_layers : (∏ i : K, ∏ ℓ : Fin (m + 1),
                wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) =
              (∏ i : K,
                wireOpMat (B₁ i j.castSucc) (B₂ i j.castSucc) (G₁ i j.castSucc) (G₂ i j.castSucc)
                  (w i j.castSucc) (xRest i ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zAll i) *
                wireOpMat (B₁ i j.succ) (B₂ i j.succ) (G₁ i j.succ) (G₂ i j.succ)
                  (w i j.succ) (zAll i) (xRest i ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) *
              (∏ i : K, ∏ ℓ : restLayers,
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_ne ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_ne ℓ.val (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ℓ.2))⟩)) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro i _
            have hj2_mem : j.succ ∈ Finset.univ.erase j.castSucc :=
              Finset.mem_erase.mpr ⟨hj_ne.symm, Finset.mem_univ _⟩
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j.castSucc),
              ← Finset.mul_prod_erase (Finset.univ.erase j.castSucc) _ hj2_mem, ← mul_assoc]
            refine congrArg₂ (· * ·) ?_ ?_
            · refine congrArg₂ (· * ·) ?_ ?_
              · simp [x, splitLayer, hcast_ne j.castSucc hj_ne, q₀]
              · simp [x, splitLayer, hsucc_ne j.succ hj_ne.symm, q₀]
            · change (∏ ℓ ∈ restLayers, _) = _
              rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro ℓ _
              have hℓ2 : ℓ.val ≠ j.succ := Finset.ne_of_mem_erase ℓ.2
              have hℓ1 : ℓ.val ≠ j.castSucc := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ℓ.2)
              rw [hw_out i ℓ.val (fun h => h.2.elim hℓ1 hℓ2)]
              simp [x, splitLayer, hcast_ne ℓ.val hℓ2, hsucc_ne ℓ.val hℓ1]
          have hprod_split :
              (∏ i : K,
                wireOpMat (B₁ i j.castSucc) (B₂ i j.castSucc) (G₁ i j.castSucc) (G₂ i j.castSucc)
                  (w i j.castSucc) (xRest i ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zAll i) *
                wireOpMat (B₁ i j.succ) (B₂ i j.succ) (G₁ i j.succ) (G₂ i j.succ)
                  (w i j.succ) (zAll i) (xRest i ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) =
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                  (st₁.wire i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zR i) *
                wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                  (st₁.wire i.val j.succ) (zR i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) *
              (∏ i : S,
                wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                  (w i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zS i) *
                wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                  (w i.val j.succ) (zS i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            congr 1
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro i _
              have hiS : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
              rw [hw_out i.val j.castSucc (fun h => hiS h.1), hw_out i.val j.succ (fun h => hiS h.1)]
              simp [zAll, mergeSub, hiS]
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro i _
              simp [zAll, mergeSub, i.2]
          rw [hx0, hxLast, hprod_layers, hprod_split]; ring
        have hsum_zS :
            (∑ zS : (∀ i : S, I i q₀),
              let x := (splitLayer (I := I) q₀).symm ((splitPi (I := fun i => I i q₀) S).symm (zS, zR), xRest)
              (if st₁.sK then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
              (∏ i : K, ∏ ℓ : Fin (m + 1),
                wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
              (if st₁.sE then E₂ (fun i => x i (Fin.last (m + 1))) else E₁ (fun i => x i (Fin.last (m + 1))))) =
            ((if st₁.sK then K₂ (fun i => xRest i ⟨0, h0_ne⟩) else K₁ (fun i => xRest i ⟨0, h0_ne⟩)) *
             (∏ i : (Finset.univ \ S : Finset K),
               wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                 (st₁.wire i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zR i) *
               wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                 (st₁.wire i.val j.succ) (zR i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) *
             (∏ i : K, ∏ ℓ : restLayers,
               wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                 (xRest i ⟨ℓ.val.castSucc, hcast_ne ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)
                 (xRest i ⟨ℓ.val.succ, hsucc_ne ℓ.val (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ℓ.2))⟩)) *
             (if st₁.sE then E₂ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩)
                        else E₁ (fun i => xRest i ⟨Fin.last (m + 1), hlast_ne⟩))) *
            (∑ zS : (∀ i : S, I i q₀),
              ∏ i : S,
                wireOpMat (B₁ i.val j.castSucc) (B₂ i.val j.castSucc) (G₁ i.val j.castSucc) (G₂ i.val j.castSucc)
                  (w i.val j.castSucc) (xRest i.val ⟨j.castSucc.castSucc, hcast_ne j.castSucc hj_ne⟩) (zS i) *
                wireOpMat (B₁ i.val j.succ) (B₂ i.val j.succ) (G₁ i.val j.succ) (G₂ i.val j.succ)
                  (w i.val j.succ) (zS i) (xRest i.val ⟨j.succ.succ, hsucc_ne j.succ hj_ne.symm⟩)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun zS _ => houter zS)
        rw [hsum_zS, hprod_S, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro uS _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro vS _; ring
      have hst₁_eq : st₁ = ⟨st₁.sK, st₁.sE, st₁.wire⟩ := rfl
      have hst₂_eq : st₂ = ⟨st₁.sK, st₁.sE, st₂.wire⟩ := by
        cases st₂; dsimp only at hsK hsE; subst hsK; subst hsE; rfl
      rw [hst₁_eq, hrew c st₁.wire hLf₁ hRf₁ (fun _ _ _ => rfl),
        hst₂_eq, hrew (!c) st₂.wire hLf₂ hRf₂ hout]
      apply Finset.sum_congr rfl; intro xRest _
      apply Finset.sum_congr rfl; intro zR _
      apply Finset.sum_congr rfl; intro uS _
      apply Finset.sum_congr rfl; intro vS _
      have hM_sw : (∏ i : S, ∑ z : I i.val q₀,
            (if c then B₂ i.val j.castSucc (uS i) z else B₁ i.val j.castSucc (uS i) z) *
            (if c then B₂ i.val j.succ z (vS i) else B₁ i.val j.succ z (vS i))) =
          ∏ i : S, ∑ z : I i.val q₀,
            (if !c then B₂ i.val j.castSucc (uS i) z else B₁ i.val j.castSucc (uS i) z) *
            (if !c then B₂ i.val j.succ z (vS i) else B₁ i.val j.succ z (vS i)) := by
        cases c
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hM j S hS uS vS
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hM j S hS uS vS).symm
      rw [hM_sw]
    | swapRight S hS st₁ st₂ hsK hsE hout hin =>
      let qL : Fin (m + 2) := Fin.last (m + 1)
      have h0_neL : (0 : Fin (m + 2)) ≠ qL := by
        intro h; have hv := congrArg Fin.val h; simp [qL] at hv
      have hcast_neL : ∀ ℓ : Fin (m + 1), ℓ.castSucc ≠ qL := by
        intro ℓ h; have hv := congrArg Fin.val h; simp [qL] at hv; omega
      have hsucc_neL : ∀ ℓ : Fin (m + 1), ℓ ≠ Fin.last m → ℓ.succ ≠ qL := by
        intro ℓ hℓ h; apply hℓ
        have hv := congrArg Fin.val h
        simp only [Fin.val_succ, qL, Fin.val_last] at hv
        exact Fin.ext (by simp only [Fin.val_last]; omega)
      have hL_ex : ∀ i : S, ∃ Lf : I i.val (Fin.last m).castSucc → I i.val (Fin.last m).castSucc → ℝ,
          (∀ x y, wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
              (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (st₁.wire i.val (Fin.last m)) x y =
            ∑ x' : I i.val (Fin.last m).castSucc, Lf x x' *
              (if st₁.sE then B₂ i.val (Fin.last m) x' y else B₁ i.val (Fin.last m) x' y)) ∧
          (∀ x y, wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
              (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (st₂.wire i.val (Fin.last m)) x y =
            ∑ x' : I i.val (Fin.last m).castSucc, Lf x x' *
              (if !st₁.sE then B₂ i.val (Fin.last m) x' y else B₁ i.val (Fin.last m) x' y)) :=
        fun i => rightWireStep_factor_ml (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
          (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m))
          (hG₁ i.val (Fin.last m)) (hG₂ i.val (Fin.last m)) (hin i.val i.2)
      let Lf : ∀ i : S, I i.val (Fin.last m).castSucc → I i.val (Fin.last m).castSucc → ℝ :=
        fun i => Classical.choose (hL_ex i)
      have hLf₁ := fun i : S => (Classical.choose_spec (hL_ex i)).1
      have hLf₂ := fun i : S => (Classical.choose_spec (hL_ex i)).2
      have hrew : ∀ (c : Bool) (w : K → Fin (m + 1) → TwoSidedOpKind)
          (hw_in : ∀ (i : S) x y, wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
              (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (w i.val (Fin.last m)) x y =
            ∑ x' : I i.val (Fin.last m).castSucc, Lf i x x' *
              (if c then B₂ i.val (Fin.last m) x' y else B₁ i.val (Fin.last m) x' y))
          (hw_out : ∀ i ℓ, ¬ (i ∈ S ∧ ℓ = Fin.last m) → w i ℓ = st₁.wire i ℓ),
          evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨st₁.sK, c, w⟩ =
          ∑ xRest : (∀ (i : K) (q : {q : Fin (m + 2) // q ≠ qL}), I i q.1),
          ∑ yR : (∀ i : (Finset.univ \ S : Finset K), I i qL),
          ∑ xS : (∀ i : S, I i (Fin.last m).castSucc),
            (if st₁.sK then K₂ (fun i => xRest i ⟨0, h0_neL⟩) else K₁ (fun i => xRest i ⟨0, h0_neL⟩)) *
            (∏ i : S, Lf i (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (xS i)) *
            (∏ i : (Finset.univ \ S : Finset K),
              wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
                (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (st₁.wire i.val (Fin.last m))
                (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yR i)) *
            (∏ i : K, ∏ ℓ : (Finset.univ.erase (Fin.last m) : Finset (Fin (m + 1))),
              wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                (xRest i ⟨ℓ.val.castSucc, hcast_neL ℓ.val⟩)
                (xRest i ⟨ℓ.val.succ, hsucc_neL ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)) *
            (∑ yS : (∀ i : S, I i qL),
              (∏ i : S, if c then B₂ i.val (Fin.last m) (xS i) (yS i) else B₁ i.val (Fin.last m) (xS i) (yS i)) *
              (if c then E₂ (mergeSub (I := fun i => I i qL) S yS yR)
                    else E₁ (mergeSub (I := fun i => I i qL) S yS yR))) := by
        intro c w hw_in hw_out
        dsimp only [evalMultiLayerState]
        rw [← Equiv.sum_comp (splitLayer (I := I) qL).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro xRest _
        rw [← Equiv.sum_comp (splitPi (I := fun i => I i qL) S).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro yR _
        have hinner : ∀ yS : (∀ i : S, I i qL),
            let yAll := mergeSub (I := fun i => I i qL) S yS yR
            let x := (splitLayer (I := I) qL).symm (yAll, xRest)
            (if st₁.sK then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
            (∏ i : K, ∏ ℓ : Fin (m + 1),
              wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
            (if c then E₂ (fun i => x i qL) else E₁ (fun i => x i qL)) =
            ∑ xS : (∀ i : S, I i (Fin.last m).castSucc),
              (if st₁.sK then K₂ (fun i => xRest i ⟨0, h0_neL⟩) else K₁ (fun i => xRest i ⟨0, h0_neL⟩)) *
              (∏ i : S, Lf i (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (xS i)) *
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
                  (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (st₁.wire i.val (Fin.last m))
                  (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yR i)) *
              (∏ i : K, ∏ ℓ : (Finset.univ.erase (Fin.last m) : Finset (Fin (m + 1))),
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_neL ℓ.val⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_neL ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)) *
              ((∏ i : S, if c then B₂ i.val (Fin.last m) (xS i) (yS i) else B₁ i.val (Fin.last m) (xS i) (yS i)) *
               (if c then E₂ yAll else E₁ yAll)) := by
          intro yS yAll x
          have hx0 : (fun i => x i 0) = fun i => xRest i ⟨0, h0_neL⟩ := by
            funext i; simp [x, splitLayer, h0_neL]
          have hxLast : (fun i => x i qL) = yAll := by funext i; simp [x, splitLayer]
          have hprodL : (∏ i : K, ∏ ℓ : Fin (m + 1),
                wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) =
              (∏ i : K, wireOpMat (B₁ i (Fin.last m)) (B₂ i (Fin.last m))
                (G₁ i (Fin.last m)) (G₂ i (Fin.last m)) (w i (Fin.last m))
                (xRest i ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yAll i)) *
              (∏ i : K, ∏ ℓ : (Finset.univ.erase (Fin.last m) : Finset (Fin (m + 1))),
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_neL ℓ.val⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_neL ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)) := by
            rw [← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl; intro i _
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m))]
            refine congrArg₂ (· * ·) ?_ ?_
            · simp [x, splitLayer, hcast_neL (Fin.last m), qL]
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro ℓ _
              have hℓL : ℓ.val ≠ Fin.last m := Finset.ne_of_mem_erase ℓ.2
              rw [hw_out i ℓ.val (fun h => hℓL h.2)]
              simp [x, splitLayer, hcast_neL ℓ.val, hsucc_neL ℓ.val hℓL]
          have hprodLast : (∏ i : K, wireOpMat (B₁ i (Fin.last m)) (B₂ i (Fin.last m))
                (G₁ i (Fin.last m)) (G₂ i (Fin.last m)) (w i (Fin.last m))
                (xRest i ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yAll i)) =
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
                  (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (st₁.wire i.val (Fin.last m))
                  (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yR i)) *
              (∑ xS : (∀ i : S, I i (Fin.last m).castSucc),
                (∏ i : S, Lf i (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (xS i)) *
                (∏ i : S, if c then B₂ i.val (Fin.last m) (xS i) (yS i) else B₁ i.val (Fin.last m) (xS i) (yS i))) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            congr 1
            · rw [← Finset.prod_coe_sort]
              apply Finset.prod_congr rfl; intro i _
              have hiS : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
              rw [hw_out i.val (Fin.last m) (fun h => hiS h.1)]
              simp [yAll, mergeSub, hiS]
            · rw [← Finset.prod_coe_sort]
              have hS_eq : (∏ i : S, wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
                    (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (w i.val (Fin.last m))
                    (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yAll i.val)) =
                  ∏ i : S, ∑ x' : I i.val (Fin.last m).castSucc,
                    Lf i (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) x' *
                    (if c then B₂ i.val (Fin.last m) x' (yS i) else B₁ i.val (Fin.last m) x' (yS i)) := by
                apply Finset.prod_congr rfl; intro i _
                have hyi : yAll i.val = yS i := by simp [yAll, mergeSub, i.2]
                rw [hyi]
                exact hw_in i (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yS i)
              rw [hS_eq, Fintype.prod_sum]
              apply Finset.sum_congr rfl; intro xS _
              exact Finset.prod_mul_distrib
          rw [hx0, hxLast, hprodL, hprodLast]
          simp only [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro xS _; ring
        have hstep_sum :
            (∑ yS : (∀ i : S, I i qL),
              let x := (splitLayer (I := I) qL).symm ((splitPi (I := fun i => I i qL) S).symm (yS, yR), xRest)
              (if st₁.sK then K₂ (fun i => x i 0) else K₁ (fun i => x i 0)) *
              (∏ i : K, ∏ ℓ : Fin (m + 1),
                wireOpMat (B₁ i ℓ) (B₂ i ℓ) (G₁ i ℓ) (G₂ i ℓ) (w i ℓ) (x i ℓ.castSucc) (x i ℓ.succ)) *
              (if c then E₂ (fun i => x i qL) else E₁ (fun i => x i qL))) =
            ∑ yS : (∀ i : S, I i qL), ∑ xS : (∀ i : S, I i (Fin.last m).castSucc),
              (if st₁.sK then K₂ (fun i => xRest i ⟨0, h0_neL⟩) else K₁ (fun i => xRest i ⟨0, h0_neL⟩)) *
              (∏ i : S, Lf i (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (xS i)) *
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val (Fin.last m)) (B₂ i.val (Fin.last m))
                  (G₁ i.val (Fin.last m)) (G₂ i.val (Fin.last m)) (st₁.wire i.val (Fin.last m))
                  (xRest i.val ⟨(Fin.last m).castSucc, hcast_neL (Fin.last m)⟩) (yR i)) *
              (∏ i : K, ∏ ℓ : (Finset.univ.erase (Fin.last m) : Finset (Fin (m + 1))),
                wireOpMat (B₁ i ℓ.val) (B₂ i ℓ.val) (G₁ i ℓ.val) (G₂ i ℓ.val) (st₁.wire i ℓ.val)
                  (xRest i ⟨ℓ.val.castSucc, hcast_neL ℓ.val⟩)
                  (xRest i ⟨ℓ.val.succ, hsucc_neL ℓ.val (Finset.ne_of_mem_erase ℓ.2)⟩)) *
              ((∏ i : S, if c then B₂ i.val (Fin.last m) (xS i) (yS i) else B₁ i.val (Fin.last m) (xS i) (yS i)) *
               (if c then E₂ (mergeSub (I := fun i => I i qL) S yS yR)
                     else E₁ (mergeSub (I := fun i => I i qL) S yS yR))) :=
          Finset.sum_congr rfl (fun yS _ => hinner yS)
        rw [hstep_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro xS _
        rw [← Finset.mul_sum]
      have hst₁_eq : st₁ = ⟨st₁.sK, st₁.sE, st₁.wire⟩ := rfl
      have hst₂_eq : st₂ = ⟨st₁.sK, !st₁.sE, st₂.wire⟩ := by
        cases st₂; dsimp only at hsK hsE; subst hsK; subst hsE; rfl
      rw [hst₁_eq, hrew st₁.sE st₁.wire hLf₁ (fun _ _ _ => rfl),
        hst₂_eq, hrew (!st₁.sE) st₂.wire hLf₂ hout]
      apply Finset.sum_congr rfl; intro xRest _
      apply Finset.sum_congr rfl; intro yR _
      apply Finset.sum_congr rfl; intro xS _
      have hR_sw : (∑ yS : (∀ i : S, I i qL),
            (∏ i : S, if st₁.sE then B₂ i.val (Fin.last m) (xS i) (yS i) else B₁ i.val (Fin.last m) (xS i) (yS i)) *
            (if st₁.sE then E₂ (mergeSub (I := fun i => I i qL) S yS yR)
                       else E₁ (mergeSub (I := fun i => I i qL) S yS yR))) =
          ∑ yS : (∀ i : S, I i qL),
            (∏ i : S, if !st₁.sE then B₂ i.val (Fin.last m) (xS i) (yS i) else B₁ i.val (Fin.last m) (xS i) (yS i)) *
            (if !st₁.sE then E₂ (mergeSub (I := fun i => I i qL) S yS yR)
                        else E₁ (mergeSub (I := fun i => I i qL) S yS yR)) := by
        cases st₁.sE
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hR S hS xS yR
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hR S hS xS yR).symm
      rw [hR_sw]
  have hgen : ∀ st₁ st₂, Relation.ReflTransGen (MultiLayerOpSwapStep 𝒢 ℳ ℱ) st₁ st₂ →
      evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₁ =
      evalMultiLayerState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hgen _ _ hpath
  simpa only [evalMultiLayerState, wireOpMat, Bool.false_eq_true, ↓reduceIte] using heq

/-- **Unconditional Soundness of Arbitrary-Depth `r`-Layer Wire-Stack Rewriting
(`tensorMultiLayerWord_eq`):**
Immediate corollary of `tensorMultiLayerOpSwap_eq` + `multiLayerWord_reachable_iff_multiLayerOpSwap_reachable`! -/
theorem tensorMultiLayerWord_eq
    (𝒢 : Finset (Finset K)) (ℳ : Fin m → Finset (Finset K)) (ℱ : Finset (Finset K))
    (K₁ K₂ : (∀ i : K, I i 0) → ℝ)
    (B₁ B₂ : ∀ (i : K) (ℓ : Fin (m + 1)), I i ℓ.castSucc → I i ℓ.succ → ℝ)
    (E₁ E₂ : (∀ i : K, I i (Fin.last (m + 1))) → ℝ)
    (hL : ∀ T ∈ 𝒢, ∀ (xR : ∀ i : (Finset.univ \ T : Finset K), I i 0)
        (yT : ∀ i : T, I i (0 : Fin (m + 1)).succ),
      ∑ xT : (∀ i : T, I i 0),
        K₁ (mergeSub (I := fun i => I i 0) T xT xR) * (∏ i : T, B₁ i.val 0 (xT i) (yT i)) =
      ∑ xT : (∀ i : T, I i 0),
        K₂ (mergeSub (I := fun i => I i 0) T xT xR) * (∏ i : T, B₂ i.val 0 (xT i) (yT i)))
    (hM : ∀ (j : Fin m), ∀ S ∈ ℳ j,
        ∀ (uS : ∀ i : S, I i j.castSucc.castSucc) (vS : ∀ i : S, I i j.succ.succ),
      ∏ i : S, (∑ z : I i j.castSucc.succ, B₁ i.val j.castSucc (uS i) z * B₁ i.val j.succ z (vS i)) =
      ∏ i : S, (∑ z : I i j.castSucc.succ, B₂ i.val j.castSucc (uS i) z * B₂ i.val j.succ z (vS i)))
    (hR : ∀ S ∈ ℱ, ∀ (xS : ∀ i : S, I i (Fin.last m).castSucc)
        (yR : ∀ i : (Finset.univ \ S : Finset K), I i (Fin.last (m + 1))),
      ∑ yS : (∀ i : S, I i (Fin.last (m + 1))),
        (∏ i : S, B₁ i.val (Fin.last m) (xS i) (yS i)) *
          E₁ (mergeSub (I := fun i => I i (Fin.last (m + 1))) S yS yR) =
      ∑ yS : (∀ i : S, I i (Fin.last (m + 1))),
        (∏ i : S, B₂ i.val (Fin.last m) (xS i) (yS i)) *
          E₂ (mergeSub (I := fun i => I i (Fin.last (m + 1))) S yS yR))
    (hpath : Relation.ReflTransGen (MultiLayerWordStep 𝒢 ℳ ℱ)
      ⟨false, false, fun _ _ => .base false⟩ ⟨true, true, fun _ _ => .base true⟩) :
    (∑ x : (∀ (i : K) (q : Fin (m + 2)), I i q),
      K₁ (fun i => x i 0) *
      (∏ i : K, ∏ ℓ : Fin (m + 1), B₁ i ℓ (x i ℓ.castSucc) (x i ℓ.succ)) *
      E₁ (fun i => x i (Fin.last (m + 1)))) =
    (∑ x : (∀ (i : K) (q : Fin (m + 2)), I i q),
      K₂ (fun i => x i 0) *
      (∏ i : K, ∏ ℓ : Fin (m + 1), B₂ i ℓ (x i ℓ.castSucc) (x i ℓ.succ)) *
      E₂ (fun i => x i (Fin.last (m + 1)))) :=
  tensorMultiLayerOpSwap_eq 𝒢 ℳ ℱ K₁ K₂ B₁ B₂ E₁ E₂ hL hM hR
    ((multiLayerWord_reachable_iff_multiLayerOpSwap_reachable 𝒢 ℳ ℱ).mp hpath)

end EvalMultiLayer

end MultiLayerWireStackCollapse

end TCGeneralObstructions
end Causality
