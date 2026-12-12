import Causality.TCGeneralTNGenInv
import Causality.TCUniversalWalshLift
import Causality.TCDiamondComplete
import Causality.TCInfiniteHierarchy
import Causality.TCGrandSynthesis

/-!
# Completeness–Decidability Dichotomy & Level-13 Linear-Combination Generalized-Inverse Calculus (`TCDichotomyAndLinearGenInv`)

Addresses the completeness vs. undecidability dichotomy for `GeneralTNGenInv` and general
all-finite-domain partial-scope causal identifiability (`PGIdentifiable`) in three parts:

## Part 1: Universal Completeness of `GeneralTNGenInv` on Carrier-Clean Markovian DAGs, All 2-Layer Diamonds, & All `L`-Cycles
1. **`GeneralTNGenInv_complete_carrierClean_markovian`**:
   On EVERY finite Markovian DAG `G : SemiMarkovianGraph V Empty`, EVERY target `(X_T, Y_T)` with
   `Disjoint X_T Y_T` and `CarrierValid G X_T (univ \ Y_T) (univ \ Y_T)`, and EVERY `CarrierClean`
   premise family `𝒟` with target-contained premises (`∀ p ∈ 𝒟, Disjoint p.1 p.2 ∧ (univ \ p.2) ⊆ (univ \ Y_T) ∧ X_T ∩ (univ \ p.2) ⊆ p.1`):
   `GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T`!
2. **`GeneralTNGenInv_complete_all_diamonds`**:
   For EVERY `k ≥ 1` and EVERY arbitrary hypergraph `ℱ : Finset (Finset (Fin k))`:
   `GeneralTNGenInvIdentifies (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅`!
3. **`GeneralTNGenInv_complete_all_cycles`**:
   For EVERY `L ≥ 2` and EVERY arc set `𝒜 ⊆ Fin L × Fin L` (`∀ p ∈ 𝒜, p.1 ≠ p.2`):
   `GeneralTNGenInvIdentifies (cycleDAG L hL) (𝒜.image ...) {cycleSink L} ∅ ↔ PGIdentifiable (cycleDAG L hL) (𝒜.image ...) {cycleSink L} ∅`!

Epistemic note: Part 1 uses `GenInvTNProof.ofSignedAlg` (`HyperTNEntails`), a `Π₁⁰` semantic
constructor rather than a computable r.e. proof checker. Part 2 states Mathlib-computability
results (`Computable`, `Primrec`, `IsDelta01` in the corrected sense of `TCInfiniteHierarchy`),
and Part 3 separates the genuine syntactic core `PureGeneralTNGenInv` and extends it to Level-13
`LinearGenInvTN`.

## Part 2: Restricted Computable `SoundRECalculus`, Dovetailing, and the `{1, m, k}` Diamond Decider
4. **`CompleteOn`**, **`restrictedDovetailDecide`**, **`restricted_complete_implies_delta01`**,
   **`restricted_complete_decider`**: relative to a computable Tarski–Seidenberg procedure
   `T : TSOracle` (existence not proved in Lean), any `SoundRECalculus` complete on a class
   `𝒮 : PGCode → Prop` with `ComputablePred 𝒮` makes `𝒮 c ∧ PGIdentifiableCode c` `IsDelta01`,
   i.e. yields one total Mathlib-`Computable` decider correct on `𝒮` (no subtypes needed: both
   dovetail verifiers are guarded by the `𝒮`-decider). `emptyXCalculus_completeOn` is a
   non-vacuity example.
5. **`Diamond1mkSpec`**, **`diamond1mkDecide_iff`**, **`diamond1mk_computable_decider`**,
   **`diamond1mk_isDelta01`**, **`Diamond1mkSpec.exists_code`**: on the entire infinite
   unbounded-arity `{1, m, k}` diamond family (`∀ k ≥ 3, 2 ≤ m < k`, arbitrary `ℱ`), powered by
   `TCDiamondComplete.diamond_1mk_PGIdentifiable_iff`: the decider is the primitive recursive
   function `diamond1mkDecideNat` of `(k, m)` (unconditional, no oracle), the predicate "some spec
   with parameters `(k, m)` is identifiable" is `IsDelta01` on `ℕ × ℕ`, and every diamond instance
   is the interpretation of a `PGCode`.

**CORRECTION 2026-12-05.** Part 2 previously stated `IsDelta01` on `{I : PGInstance // 𝒮 I}` and
on `Diamond1mkSpec`, with the old classically trivial `IsDelta01` (any Boolean function, no
computability), so `restricted_complete_implies_delta01` and `diamond1mk_isDelta01` were vacuous
as decidability claims. They are restated with Mathlib computability on codes and on `ℕ × ℕ`.
`diamond1mk_dovetail_decides` was removed: it was `dovetailDecide_iff` instantiated with the
trivially complete "calculus" `fun s _ => diamond1mkDecide s` on the non-`Primcodable` type
`Diamond1mkSpec`, so it carried no content beyond `diamond1mkDecide_iff`; its genuine content is
now `diamond1mk_computable_decider`.

## Part 3: Syntactic Core `PureGeneralTNGenInv` vs. Level-13 `LinearGenInvTN` Calculus
6. **`PureGenInvTNProof`** & **`PureGeneralTNGenInvDerivable`**:
   Cleanly isolates the genuine syntactic core of `GeneralTNGenInv` (`TC` + `GenInvTNEq` + `GenInvTNTraceEq`)
   without the semantic oracle `ofSignedAlg`.
7. **`LinearTNExpr`**, **`evalLinearExpr`**, **`LinearGenInvTNEq`**, **`LinearGenInvTNEq.sound`**,
   **`LinearGenInvTNDerivable`**, **`LinearGenInvTNDerivable.sound`**:
   Level-13 extension adding `zero`, `add`, `smul (c : ℝ)` (subtraction & linear combinations) and
   `genInvContr` over arbitrary linear combinations of tensor-network expressions!
8. **`PureGeneralTNGenInvDerivable.toLinearGenInvTN`** & **`LinearGenInvTNDerivable.toGeneralTNGenInv`**:
   Clean hierarchy inclusions `PureGeneralTNGenInv ⊆ LinearGenInvTN ⊆ GeneralTNGenInv ⊆ PGIdentifiable`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCDichotomyAndLinearGenInv

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCWalshMultiChar TCUniversalWalshLift TCGroupGaugeObstruction TCDiamondComplete
open TCFourierObstruction TCSwapProj TCCyclicLRProj TCTNGenInv TCGeneralTNGenInv TCInfiniteHierarchy

/-! ============================================================================
    PART 1: UNIVERSAL COMPLETENESS OF `GeneralTNGenInv` ON CARRIER-CLEAN
            MARKOVIAN DAGS, ALL 2-LAYER DIAMONDS, AND ALL `L`-CYCLES
    ============================================================================ -/

section CarrierCleanCompleteness

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma cast_injective' {α β : Type} (h : α = β) {a₁ a₂ : α}
    (heq : cast h a₁ = cast h a₂) : a₁ = a₂ := by
  subst h; exact heq

/-- **HEADLINE THEOREM 1 — Exact Completeness of `GeneralTNGenInv` on ALL Carrier-Clean Markovian DAGs
with Target-Contained Premises (`GeneralTNGenInv_complete_carrierClean_markovian`):**
Whenever `G` is a finite Markovian DAG (`U = Empty`), every premise `p ∈ 𝒟` is disjoint, `CarrierClean`,
and target-contained (`P_p ⊆ P_T` and `X_T ∩ P_p ⊆ X_p`), and the target satisfies
`CarrierValid G X_T P_T P_T`, `GeneralTNGenInvIdentifies` is **both sound and complete** for
all-finite-domain `PGIdentifiable`! -/
theorem GeneralTNGenInv_complete_carrierClean_markovian
    {G : SemiMarkovianGraph V Empty} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V}
    (hXY : Disjoint X_T Y_T)
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean G p.1 (Finset.univ \ p.2))
    (hDisjP : ∀ p ∈ 𝒟, Disjoint p.1 p.2)
    (hSubP : ∀ p ∈ 𝒟, Finset.univ \ p.2 ⊆ Finset.univ \ Y_T)
    (hSubX : ∀ p ∈ 𝒟, X_T ∩ (Finset.univ \ p.2) ⊆ p.1) :
    GeneralTNGenInvIdentifies G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T := by
  constructor
  · exact GeneralTNGenInvIdentifies.sound
  · intro hPG
    have hSigned : SignedDAGIdentifiable G 𝒟 X_T Y_T :=
      (dag_PGIdentifiable_iff_signedDAGIdentifiable hValidT hClean).mp hPG
    unfold GeneralTNGenInvIdentifies
    set P_T : Finset V := Finset.univ \ Y_T
    have hX_sub : X_T ⊆ P_T := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hXY hv⟩
    let E := { v : V // v ∈ P_T }
    let L := { v : V // v ∈ P_T \ X_T }
    let F : E → Finset V := fun e => {e.val}
    let I : L → Finset V := fun l => {l.val}
    let inc : E → Finset L := fun e =>
      Finset.univ.filter (fun l : L => l.val = e.val ∨ G.dir l.val e.val)
    let Ap : (Finset V × Finset V) → Finset E := fun p =>
      Finset.univ.filter (fun e : E => e.val ∈ Finset.univ \ p.2)
    let Op : (Finset V × Finset V) → Finset L := fun p =>
      Finset.univ.filter (fun l : L => l.val ∉ (Finset.univ \ p.2) \ p.1)
    let Prem : Finset (Finset E × Finset L) := 𝒟.image (fun p => (Ap p, Op p))
    have hFp : Finset.univ.biUnion F = P_T := by
      ext v; simp [F, E]
    have hFdisj : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂) := fun e₁ e₂ hne =>
      Finset.disjoint_singleton.mpr (fun h => hne (Subtype.ext h))
    have hFlat : ∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂) := fun _ _ _ u => u.elim
    have hIp : Finset.univ.biUnion I = P_T \ X_T := by
      ext v; simp [I, L]
    have hIdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂) := fun l₁ l₂ hne =>
      Finset.disjoint_singleton.mpr (fun h => hne (Subtype.ext h))
    have hL_cov : Finset.univ.biUnion inc = Finset.univ := by
      ext l
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, inc, Finset.mem_filter]
      exact ⟨⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩, Or.inl rfl⟩
    have hdep : ∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I := by
      intro e v hv
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      refine Finset.mem_biUnion.mpr ⟨⟨v, h2⟩, ?_, Finset.mem_singleton_self v⟩
      simp only [inc, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp h1 with hF | hPa
      · exact Or.inl (Finset.mem_singleton.mp hF)
      · simp only [paSet, F, Finset.mem_filter, Finset.mem_univ, true_and] at hPa
        rcases hPa with ⟨u, hu, hdir⟩
        rw [Finset.mem_singleton.mp hu] at hdir
        exact Or.inr hdir
    have hAp_F : ∀ p ∈ 𝒟, (Ap p).biUnion F = Finset.univ \ p.2 := by
      intro p hp
      ext v
      simp only [Ap, F, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩; exact he
      · intro hv; exact ⟨⟨v, hSubP p hp hv⟩, hv, rfl⟩
    have hPrem_sum : ∀ p ∈ 𝒟, (((Ap p).biUnion inc) \ Op p).biUnion I = (Finset.univ \ p.2) \ p.1 := by
      intro p hp
      ext v
      simp only [I, Op, inc, Ap, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton, not_not]
      constructor
      · rintro ⟨l, ⟨_, hl⟩, rfl⟩; exact hl
      · intro hv
        have hv2 : v ∈ Finset.univ \ p.2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv.1⟩
        have hvPT : v ∈ P_T := hSubP p hp hv2
        have hvNotXT : v ∉ X_T := fun hx =>
          hv.2 (hSubX p hp (Finset.mem_inter.mpr ⟨hx, hv2⟩))
        have hvL : v ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hvPT, hvNotXT⟩
        refine ⟨⟨v, hvL⟩, ⟨⟨⟨v, hvPT⟩, hv.1, Or.inl rfl⟩, hv⟩, rfl⟩
    have hP_Isub : ∀ q ∈ Prem, (((q.1).biUnion inc) \ q.2).biUnion I ⊆ (q.1).biUnion F := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [hPrem_sum p hp, hAp_F p hp]
      exact Finset.sdiff_subset
    have hP_der : ∀ q ∈ Prem, GeneralTNGenInvDerivable G 𝒟
        ((q.1).biUnion F \ (((q.1).biUnion inc) \ q.2).biUnion I) ((q.1).biUnion F) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [hPrem_sum p hp, hAp_F p hp]
      have hp_sub : p.1 ⊆ Finset.univ \ p.2 := fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp (hDisjP p hp) hv⟩
      rw [Finset.sdiff_sdiff_eq_self hp_sub]
      exact .input hp (hDisjP p hp)
    have hEnt : HyperTNEntails inc Prem := by
      intro Dom _ _ T₁ T₂ hPremEq
      by_cases hne : ∀ l : L, Nonempty (Dom l)
      · let I_dom : ObsDomain V :=
          { Dom := fun v => if h : v ∈ P_T \ X_T then Dom ⟨v, h⟩ else Unit
            fin := fun v => by split_ifs <;> infer_instance
            dec := fun v => by split_ifs <;> infer_instance
            nonempty := fun v => by
              split_ifs with h
              · exact hne ⟨v, h⟩
              · exact ⟨()⟩ }
        let _ : ∀ v : V, Fintype (I_dom.Dom v) := I_dom.fin
        let _ : ∀ v : V, DecidableEq (I_dom.Dom v) := I_dom.dec
        let _ : ∀ v : V, Nonempty (I_dom.Dom v) := I_dom.nonempty
        have hDom_eq : ∀ {v : V} (hv : v ∈ P_T \ X_T), I_dom.Dom v = Dom ⟨v, hv⟩ := fun hv => by
          simp only [I_dom, hv, ↓reduceDIte]
        let toSigned : (∀ e : E, HNTensor Dom (inc e)) → SignedDAGModel G I_dom := fun T =>
          { f := fun v o =>
              if hv : v ∈ P_T then
                T ⟨v, hv⟩ (fun l => cast (hDom_eq l.val.2) (o l.val.val))
              else 1
            f_local := fun v o₁ o₂ hv hpa => by
              split_ifs with hPT
              · apply congrArg (T ⟨v, hPT⟩); funext l
                have hl := (Finset.mem_filter.mp l.2).2
                rcases hl with hlEq | hlDir
                · have ho : o₁ l.val.val = o₂ l.val.val := by rw [hlEq]; exact hv
                  rw [ho]
                · rw [hpa l.val.val hlDir]
              · rfl }
        let S₁ := toSigned T₁
        let S₂ := toSigned T₂
        have hQXY_sub : ∀ (T : ∀ e : E, HNTensor Dom (inc e)) (p : Finset V × Finset V) (hp : p ∈ 𝒟)
            (o : ObsAssign I_dom),
            (toSigned T).QXY p.1 p.2 o =
              evalSubTN inc T (Ap p) (Op p) (fun l => cast (hDom_eq l.val.2) (o l.val.val)) := by
          intro T p hp o
          unfold SignedDAGModel.QXY evalSubTN
          set W_L : Finset L := ((Ap p).biUnion inc) \ Op p
          have hWL_mem : ∀ l : L, l ∈ W_L ↔ l.val ∈ (Finset.univ \ p.2) \ p.1 := by
            intro l
            have h1 := hPrem_sum p hp
            have hiff : l.val ∈ W_L.biUnion I ↔ l.val ∈ (Finset.univ \ p.2) \ p.1 := by rw [h1]
            simp only [I, Finset.mem_biUnion, Finset.mem_singleton] at hiff
            constructor
            · intro hl; exact hiff.mp ⟨l, hl, rfl⟩
            · intro hv
              rcases hiff.mpr hv with ⟨l', hl', heq⟩
              exact Subtype.ext heq.symm ▸ hl'
          have hAgree_iff : ∀ o' : ObsAssign I_dom,
              AgreeOn (p.1 ∪ p.2) o' o ↔
                ∀ v : V, v ∉ (Finset.univ \ p.2) \ p.1 → o' v = o v := by
            intro o'
            constructor
            · intro hag v hv
              apply hag v
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not] at hv
              by_cases hp2 : v ∈ p.2
              · exact Finset.mem_union_right _ hp2
              · exact Finset.mem_union_left _ (hv hp2)
            · intro hag v hv
              apply hag v
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
              intro hp2
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact h1
              · exact absurd h2 hp2
          let mkO : LegAssign Dom W_L → ObsAssign I_dom := fun w v =>
            if h : v ∈ (Finset.univ \ p.2) \ p.1 then
              have hvPT : v ∈ P_T := hSubP p hp (Finset.mem_sdiff.mp h).1
              have hvNotXT : v ∉ X_T := fun hx =>
                (Finset.mem_sdiff.mp h).2 (hSubX p hp (Finset.mem_inter.mpr ⟨hx, (Finset.mem_sdiff.mp h).1⟩))
              have hvL : v ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hvPT, hvNotXT⟩
              cast (hDom_eq hvL).symm (w ⟨⟨v, hvL⟩, (hWL_mem ⟨v, hvL⟩).mpr h⟩)
            else o v
          let toW : { o' : ObsAssign I_dom // AgreeOn (p.1 ∪ p.2) o' o } → LegAssign Dom W_L :=
            fun o' l => cast (hDom_eq l.val.2) (o'.1 l.val.val)
          refine Finset.sum_bij (fun o' ho' => toW ⟨o', (Finset.mem_filter.mp ho').2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun o₁ ho₁ o₂ ho₂ heq => by
              funext v
              by_cases hv : v ∈ (Finset.univ \ p.2) \ p.1
              · have hvPT : v ∈ P_T := hSubP p hp (Finset.mem_sdiff.mp hv).1
                have hvNotXT : v ∉ X_T := fun hx =>
                  (Finset.mem_sdiff.mp hv).2 (hSubX p hp (Finset.mem_inter.mpr ⟨hx, (Finset.mem_sdiff.mp hv).1⟩))
                have hvL : v ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨hvPT, hvNotXT⟩
                have hl := congrFun heq ⟨⟨v, hvL⟩, (hWL_mem ⟨v, hvL⟩).mpr hv⟩
                dsimp only [toW] at hl
                exact cast_injective' (hDom_eq hvL) hl
              · rw [(hAgree_iff o₁).mp (Finset.mem_filter.mp ho₁).2 v hv,
                  (hAgree_iff o₂).mp (Finset.mem_filter.mp ho₂).2 v hv])
            (fun w _ => ⟨mkO w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAgree_iff (mkO w)).mpr fun v hv => by
                simp only [mkO, hv, ↓reduceDIte]⟩, by
              funext l
              dsimp only [toW, mkO]
              have hl : l.val.val ∈ (Finset.univ \ p.2) \ p.1 := (hWL_mem l.val).mp l.2
              simp only [hl, ↓reduceDIte, cast_cast, cast_eq]
              rfl⟩)
            (fun o' ho' => by
              refine Finset.prod_bij (fun v hv => ⟨⟨v, hSubP p hp hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun v₁ _ v₂ _ h => congrArg (fun x : Ap p => x.val.val) h)
                (fun e _ => ⟨e.val.val, (Finset.mem_filter.mp e.2).2, Subtype.ext (Subtype.ext rfl)⟩)
                (fun v hv => by
                  dsimp only [toSigned]
                  simp only [hSubP p hp hv, ↓reduceDIte]
                  apply congrArg (T ⟨v, hSubP p hp hv⟩)
                  funext l
                  by_cases hlOp : l.val ∈ Op p
                  · simp only [hlOp, ↓reduceDIte]
                    have hlNot : l.val.val ∉ (Finset.univ \ p.2) \ p.1 := (Finset.mem_filter.mp hlOp).2
                    have ho'eq := (hAgree_iff o').mp (Finset.mem_filter.mp ho').2 l.val.val hlNot
                    rw [ho'eq]
                  · simp only [hlOp, ↓reduceDIte, toW]))
        have hQXY_full : ∀ (T : ∀ e : E, HNTensor Dom (inc e)) (o₀ : ObsAssign I_dom),
            (toSigned T).QXY X_T Y_T o₀ = evalFullTN inc T ∅ emptyLegAssign := by
          intro T o₀
          unfold SignedDAGModel.QXY evalFullTN evalSubTN
          have hAgree_iff : ∀ o' : ObsAssign I_dom,
              AgreeOn (X_T ∪ Y_T) o' o₀ ↔ ∀ v : V, v ∉ P_T \ X_T → o' v = o₀ v := by
            intro o'
            constructor
            · intro hag v hv
              apply hag v
              simp only [P_T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not] at hv
              by_cases hy : v ∈ Y_T
              · exact Finset.mem_union_right _ hy
              · exact Finset.mem_union_left _ (hv hy)
            · intro hag v hv
              apply hag v
              simp only [P_T, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not]
              intro hy
              rcases Finset.mem_union.mp hv with h1 | h2
              · exact h1
              · exact absurd h2 hy
          have hAll_L : ∀ l : L, l ∈ (Finset.univ.biUnion inc) \ ∅ := fun l => by
            rw [Finset.sdiff_empty, hL_cov]; exact Finset.mem_univ l
          let mkO : LegAssign Dom ((Finset.univ.biUnion inc) \ ∅) → ObsAssign I_dom := fun w v =>
            if h : v ∈ P_T \ X_T then
              cast (hDom_eq h).symm (w ⟨⟨v, h⟩, hAll_L ⟨v, h⟩⟩)
            else o₀ v
          let toW : { o' : ObsAssign I_dom // AgreeOn (X_T ∪ Y_T) o' o₀ } →
              LegAssign Dom ((Finset.univ.biUnion inc) \ ∅) :=
            fun o' l => cast (hDom_eq l.val.2) (o'.1 l.val.val)
          refine Finset.sum_bij (fun o' ho' => toW ⟨o', (Finset.mem_filter.mp ho').2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun o₁ ho₁ o₂ ho₂ heq => by
              funext v
              by_cases hv : v ∈ P_T \ X_T
              · have hl := congrFun heq ⟨⟨v, hv⟩, hAll_L ⟨v, hv⟩⟩
                dsimp only [toW] at hl
                exact cast_injective' (hDom_eq hv) hl
              · rw [(hAgree_iff o₁).mp (Finset.mem_filter.mp ho₁).2 v hv,
                  (hAgree_iff o₂).mp (Finset.mem_filter.mp ho₂).2 v hv])
            (fun w _ => ⟨mkO w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAgree_iff (mkO w)).mpr fun v hv => by
                simp only [mkO, hv, ↓reduceDIte]⟩, by
              funext l
              dsimp only [toW, mkO]
              simp only [l.val.2, ↓reduceDIte, cast_cast, cast_eq]
              rfl⟩)
            (fun o' _ => by
              refine Finset.prod_bij (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun v₁ _ v₂ _ h => congrArg (fun x : (Finset.univ : Finset E) => x.val.val) h)
                (fun e _ => ⟨e.val.val, e.val.2, Subtype.ext (Subtype.ext rfl)⟩)
                (fun v hv => by
                  dsimp only [toSigned]
                  have hvPT : v ∈ P_T := hv
                  simp only [hvPT, ↓reduceDIte]
                  apply congrArg (T ⟨v, hvPT⟩)
                  funext l
                  have hnot : l.val ∉ (∅ : Finset L) := Finset.notMem_empty l.val
                  simp only [hnot, ↓reduceDIte, toW]))
        have hPremSigned : ∀ p ∈ 𝒟, ∀ o : ObsAssign I_dom, S₁.QXY p.1 p.2 o = S₂.QXY p.1 p.2 o := by
          intro p hp o
          dsimp only [S₁, S₂]
          rw [hQXY_sub T₁ p hp o, hQXY_sub T₂ p hp o]
          have hq : (Ap p, Op p) ∈ Prem := Finset.mem_image.mpr ⟨p, hp, rfl⟩
          exact congrFun (hPremEq (Ap p, Op p) hq) _
        let o₀ : ObsAssign I_dom := fun v => Classical.arbitrary (I_dom.Dom v)
        funext x
        have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
        rw [hx, ← hQXY_full T₁ o₀, ← hQXY_full T₂ o₀]
        exact hSigned I_dom S₁ S₂ hPremSigned o₀
      · simp only [not_forall, not_nonempty_iff] at hne
        rcases hne with ⟨l₀, hempty⟩
        have hise : IsEmpty (LegAssign Dom ((Finset.univ.biUnion inc) \ ∅)) :=
          ⟨fun w => hempty.false (w ⟨l₀, by rw [Finset.sdiff_empty, hL_cov]; exact Finset.mem_univ l₀⟩)⟩
        funext x
        unfold evalFullTN evalSubTN
        rw [Fintype.sum_empty, Fintype.sum_empty]
    exact .tnHyperGenInv F I inc Prem hX_sub hFp hFdisj hFlat hIp hIdisj hL_cov hdep
      hP_Isub hP_der (.ofSignedAlg hEnt)

/-- **HEADLINE THEOREM 2 — Exact Completeness of `GeneralTNGenInv` on ALL `k`-Branch 2-Layer Diamonds
(`GeneralTNGenInv_complete_all_diamonds`):**
For EVERY `k ≥ 1` and EVERY arbitrary hypergraph `ℱ : Finset (Finset (Fin k))`,
`GeneralTNGenInvIdentifies` is **both sound and complete** for `PGIdentifiable` on `diamondGraph k`! -/
theorem GeneralTNGenInv_complete_all_diamonds (k : ℕ) (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) :
    GeneralTNGenInvIdentifies (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  have hDirAB : ∀ i : Fin k, (diamondGraph k).dir (vA k) (vB i) := fun i => by
    simp only [diamondGraph, diamondDir, vA, vB, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    exact Or.inl ⟨⟨trivial, by omega⟩, by omega⟩
  have hDirBE : ∀ i : Fin k, (diamondGraph k).dir (vB i) (vE k) := fun i => by
    simp only [diamondGraph, diamondDir, vB, vE, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq]
    exact Or.inr ⟨⟨by omega, by omega⟩, trivial⟩
  have hValidT : CarrierValid (diamondGraph k) {vE k} (Finset.univ \ ∅) (Finset.univ \ ∅) := by
    refine ⟨Finset.Subset.rfl, ?_, fun _ _ _ _ => by simp⟩
    intro w hw hch _
    have hwNotE : w ≠ vE k := by
      have := (Finset.mem_sdiff.mp hw).2
      simpa using this
    by_cases hw0 : w.val = 0
    · have hweq : w = vA k := Fin.ext hw0
      subst hweq
      have hmem : vB (⟨0, hk⟩ : Fin k) ∈ (diamondGraph k).ch (vA k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDirAB ⟨0, hk⟩⟩
      rw [hch] at hmem
      exact Finset.notMem_empty _ hmem
    · have hlt : w.val < k + 1 := by
        have : w.val ≠ k + 1 := fun h => hwNotE (Fin.ext h)
        omega
      let i : Fin k := ⟨w.val - 1, by omega⟩
      have hweq : w = vB i := Fin.ext (by simp [vB, i]; omega)
      rw [hweq] at hch
      have hmem : vE k ∈ (diamondGraph k).ch (vB i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDirBE i⟩
      rw [hch] at hmem
      exact Finset.notMem_empty _ hmem
  have hClean : ∀ p ∈ diamondPremises k ℱ, CarrierClean (diamondGraph k) p.1 (Finset.univ \ p.2) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hS
    · -- `K = (branchSet k, {vE k})`: `P = {vA k} ∪ branchSet k`, `P \ X = {vA k}`
      intro A ⟨hAP, _, hedge⟩
      have hvA_S : vA k ∈ (Finset.univ \ {vE k}) \ branchSet k := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
          branchSet, Finset.mem_image, vA, vE, vB, Fin.ext_iff]
        exact ⟨by omega, fun ⟨i, h⟩ => by omega⟩
      have hall : ∀ v ∈ Finset.univ \ ({vE k} : Finset (Fin (k + 2))), v ∈ A ↔ vA k ∈ A := by
        intro v hv
        have hvNotE : v ≠ vE k := by simpa using (Finset.mem_sdiff.mp hv).2
        by_cases hv0 : v.val = 0
        · have hveq : v = vA k := Fin.ext hv0
          rw [hveq]
        · have hlt : v.val < k + 1 := by
            have : v.val ≠ k + 1 := fun h => hvNotE (Fin.ext h)
            omega
          let i : Fin k := ⟨v.val - 1, by omega⟩
          have hveq : v = vB i := Fin.ext (by simp [vB, i]; omega)
          rw [hveq]
          exact (hedge (vA k) hvA_S (vB i) (hDirAB i)).symm
      by_cases hA0 : vA k ∈ A
      · right; exact Finset.Subset.antisymm hAP (fun v hv => (hall v hv).mpr hA0)
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => hA0 ((hall v (hAP hv)).mp hv))
    · rcases Finset.mem_image.mp hS with ⟨S, _, rfl⟩
      -- `X_S = ({vE k}, univ \ (S.image vB ∪ {vE k}))`: `P = S.image vB ∪ {vE k}`
      have hPP : Finset.univ \ (Finset.univ \ (S.image vB ∪ {vE k})) = S.image vB ∪ {vE k} := by
        ext v; simp
      rw [hPP]
      intro A ⟨hAP, _, hedge⟩
      have hall : ∀ v ∈ S.image vB ∪ {vE k}, v ∈ A ↔ vE k ∈ A := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvB | hvE
        · rcases Finset.mem_image.mp hvB with ⟨i, hiS, rfl⟩
          have hvS : vB i ∈ (S.image vB ∪ {vE k}) \ {vE k} := by
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
              vB, vE, Fin.ext_iff]
            exact ⟨Or.inl ⟨i, hiS, rfl⟩, by omega⟩
          exact hedge (vB i) hvS (vE k) (hDirBE i)
        · rw [Finset.mem_singleton.mp hvE]
      by_cases hAE : vE k ∈ A
      · right; exact Finset.Subset.antisymm hAP (fun v hv => (hall v hv).mpr hAE)
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => hAE ((hall v (hAP hv)).mp hv))
  refine GeneralTNGenInv_complete_carrierClean_markovian
    (Finset.disjoint_empty_right _) hValidT hClean ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hS
    · rw [Finset.disjoint_singleton_right]
      simp [branchSet, vB, vE]; intro i h; omega
    · rcases Finset.mem_image.mp hS with ⟨S, _, rfl⟩
      rw [Finset.disjoint_singleton_left]; simp
  · intro p _; simp
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hS
    · intro v hv; simp at hv
    · rcases Finset.mem_image.mp hS with ⟨S, _, rfl⟩
      intro v hv; exact (Finset.mem_inter.mp hv).1

/-- **HEADLINE THEOREM 3 — Exact Completeness of `GeneralTNGenInv` on ALL `L`-Cycles
(`GeneralTNGenInv_complete_all_cycles`):**
For EVERY `L ≥ 2` and EVERY arc set `𝒜 ⊆ Fin L × Fin L` (`∀ p ∈ 𝒜, p.1 ≠ p.2`),
`GeneralTNGenInvIdentifies` is **both sound and complete** for `PGIdentifiable` on `cycleDAG L`! -/
theorem GeneralTNGenInv_complete_all_cycles (L : ℕ) (hL : 2 ≤ L)
    (𝒜 : Finset (Fin L × Fin L)) (h𝒜 : ∀ p ∈ 𝒜, p.1 ≠ p.2) :
    GeneralTNGenInvIdentifies (cycleDAG L (by omega))
      (𝒜.image (fun p => cycleArcQuery L p.1 p.2)) {cycleSink L} ∅ ↔
    PGIdentifiable (cycleDAG L (by omega))
      (𝒜.image (fun p => cycleArcQuery L p.1 p.2)) {cycleSink L} ∅ := by
  refine GeneralTNGenInv_complete_carrierClean_markovian
    (Finset.disjoint_empty_right _)
    (cycleDAG_target_carrierValid L (by omega))
    (fun q hq => by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact cycleDAG_arc_carrierClean L hL p.1 p.2 (h𝒜 p hp))
    ?_ (fun _ _ => by simp) ?_
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    dsimp only [cycleArcQuery]
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have hvNotP : v ∉ cycleArcP L p.1 p.2 := (Finset.mem_sdiff.mp hvY).2
    apply hvNotP
    have hne : p.1.val ≠ p.2.val := fun h => h𝒜 p hp (Fin.ext h)
    unfold cycleArcX at hvX
    unfold cycleArcP
    split_ifs at hvX ⊢ with h1 h2
    · rw [Finset.mem_singleton.mp hvX]; simp [h1]
    · rw [Finset.mem_singleton.mp hvX]; simp [cycleSink]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvX
      rcases hvX with rfl | rfl
      · simp
      · simp [cycleSink]
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    intro v hv
    have hvE : v = cycleSink L := Finset.mem_singleton.mp (Finset.mem_inter.mp hv).1
    subst hvE
    have hvP : cycleSink L ∈ cycleArcP L p.1 p.2 := by
      have h1 := (Finset.mem_inter.mp hv).2
      dsimp only [cycleArcQuery] at h1
      simpa using h1
    unfold cycleArcP at hvP
    unfold cycleArcQuery cycleArcX
    dsimp only
    split_ifs at hvP ⊢ with h1 h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hvP
      have := p.2.2; omega
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end CarrierCleanCompleteness

/-! ============================================================================
    PART 2: RESTRICTED COMPLETENESS ⇒ `Δ₁⁰` (RELATIVE TO A `TSOracle`) &
            PRIMITIVE RECURSIVE DECIDER FOR THE INFINITE `{1, m, k}` DIAMOND CLASS
    ============================================================================ -/

section RestrictedREDecidability

/-- Completeness of a sound r.e. proof calculus `C` on a class `𝒮 : PGCode → Prop` of codes. -/
def CompleteOn (C : SoundRECalculus) (𝒮 : PGCode → Prop) : Prop :=
  ∀ c : PGCode, 𝒮 c → PGIdentifiableCode c → C.Provable c

/-- `Σ₁⁰` side of the restricted dovetail: `𝒮 c ∧ PGIdentifiableCode c` is witnessed by the
guarded checker `decide (𝒮 c) && C.check c n`. -/
theorem restricted_pos_iff (𝒮 : PGCode → Prop) [DecidablePred 𝒮] (C : SoundRECalculus)
    (hcomp : CompleteOn C 𝒮) (c : PGCode) :
    (𝒮 c ∧ PGIdentifiableCode c) ↔ ∃ n : ℕ, (decide (𝒮 c) && C.check c n) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hs, hpg⟩
    obtain ⟨n, hn⟩ := hcomp c hs hpg
    exact ⟨n, hs, hn⟩
  · rintro ⟨n, hs, hn⟩
    exact ⟨hs, C.sound c n hn⟩

/-- `Π₁⁰` side of the restricted dovetail: `𝒮 c ∧ PGIdentifiableCode c` is refuted by the
guarded checker `decide (𝒮 c) && pgPi01Checker T c n`. -/
theorem restricted_neg_iff (T : TSOracle) (𝒮 : PGCode → Prop) [DecidablePred 𝒮] (c : PGCode) :
    (𝒮 c ∧ PGIdentifiableCode c) ↔ ∀ n : ℕ, (decide (𝒮 c) && pgPi01Checker T c n) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [PGIdentifiableInst_iff_forall_checker T c]
  constructor
  · rintro ⟨hs, h⟩ n
    exact ⟨hs, h n⟩
  · intro h
    exact ⟨(h 0).1, fun n => (h n).2⟩

/-- Dovetailing decider for `𝒮 c ∧ PGIdentifiableCode c`, induced by a `TSOracle` and any
`SoundRECalculus` complete on `𝒮`. Both verifiers are guarded by `decide (𝒮 c)`, so the search
terminates on every code (also outside `𝒮`). -/
def restrictedDovetailDecide (T : TSOracle) (𝒮 : PGCode → Prop) [DecidablePred 𝒮]
    (C : SoundRECalculus) (hcomp : CompleteOn C 𝒮) (c : PGCode) : Bool :=
  dovetailDecide (P := fun c => 𝒮 c ∧ PGIdentifiableCode c)
    (fun c n => decide (𝒮 c) && C.check c n)
    (fun c n => decide (𝒮 c) && pgPi01Checker T c n)
    (restricted_pos_iff 𝒮 C hcomp) (restricted_neg_iff T 𝒮) c

/-- Version of `restricted_complete_implies_delta01` with an explicit decidability instance. -/
theorem restricted_complete_implies_delta01_of_decide (T : TSOracle) (𝒮 : PGCode → Prop)
    [DecidablePred 𝒮] (h𝒮 : Computable fun c => decide (𝒮 c)) (C : SoundRECalculus)
    (hcomp : CompleteOn C 𝒮) :
    IsDelta01 (fun c => 𝒮 c ∧ PGIdentifiableCode c) :=
  ⟨restrictedDovetailDecide T 𝒮 C hcomp,
    dovetailDecide_computable (P := fun c => 𝒮 c ∧ PGIdentifiableCode c)
      (fun c n => decide (𝒮 c) && C.check c n)
      (fun c n => decide (𝒮 c) && pgPi01Checker T c n)
      (Primrec.and.to_comp.comp (h𝒮.comp Computable.fst) C.computable)
      (Primrec.and.to_comp.comp (h𝒮.comp Computable.fst) (pgPi01Checker_computable T))
      (restricted_pos_iff 𝒮 C hcomp) (restricted_neg_iff T 𝒮),
    dovetailDecide_iff (P := fun c => 𝒮 c ∧ PGIdentifiableCode c)
      (fun c n => decide (𝒮 c) && C.check c n)
      (fun c n => decide (𝒮 c) && pgPi01Checker T c n)
      (restricted_pos_iff 𝒮 C hcomp) (restricted_neg_iff T 𝒮)⟩

/-- **HEADLINE THEOREM 4 — Restricted Completeness-Implies-Decidability
(`restricted_complete_implies_delta01`):** relative to a computable Tarski–Seidenberg procedure
`T`, a sound r.e. calculus complete on a **computable** class `𝒮` of codes makes
`𝒮 c ∧ PGIdentifiableCode c` Mathlib-computable (`IsDelta01`). -/
theorem restricted_complete_implies_delta01 (T : TSOracle) (𝒮 : PGCode → Prop)
    (h𝒮 : ComputablePred 𝒮) (C : SoundRECalculus) (hcomp : CompleteOn C 𝒮) :
    IsDelta01 (fun c => 𝒮 c ∧ PGIdentifiableCode c) := by
  obtain ⟨inst, hdec⟩ := h𝒮
  exact @restricted_complete_implies_delta01_of_decide T 𝒮 inst hdec C hcomp

/-- Restricted decider form: a single total `Computable` decider that is correct on `𝒮`. -/
theorem restricted_complete_decider (T : TSOracle) (𝒮 : PGCode → Prop)
    (h𝒮 : ComputablePred 𝒮) (C : SoundRECalculus) (hcomp : CompleteOn C 𝒮) :
    ∃ dec : PGCode → Bool, Computable dec ∧
      ∀ c, 𝒮 c → (PGIdentifiableCode c ↔ dec c = true) := by
  obtain ⟨dec, hdec, h⟩ := restricted_complete_implies_delta01 T 𝒮 h𝒮 C hcomp
  exact ⟨dec, hdec, fun c hs => ⟨fun hp => (h c).mp ⟨hs, hp⟩, fun hd => ((h c).mpr hd).2⟩⟩

/-- Non-vacuity of `CompleteOn`: `emptyXCalculus` is complete on the codes with empty `X`. -/
theorem emptyXCalculus_completeOn :
    CompleteOn emptyXCalculus (fun c => c.2.2.2.2.1 = []) :=
  fun c hs _ => ⟨0, by simp [emptyXCalculus, hs]⟩
/-- Specification of an arbitrary `{1, m, k}` diamond problem instance (`k ≥ 3`, `2 ≤ m < k`,
arbitrary hypergraph `ℱ` containing all singletons, at least one `m`-set, and `univ`, and only
sets of cardinality `1, m, k`). -/
structure Diamond1mkSpec where
  k : ℕ
  m : ℕ
  hk : 3 ≤ k
  hm2 : 2 ≤ m
  hmk : m < k
  ℱ : Finset (Finset (Fin k))
  hSingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ
  hHasM : ∃ A ∈ ℱ, A.card = m
  hUniv : (Finset.univ : Finset (Fin k)) ∈ ℱ
  hOnly : ∀ S ∈ ℱ, S.card = 1 ∨ S.card = m ∨ S.card = k

/-- Convert a `Diamond1mkSpec` into a canonical `PGInstance` (`n = k + 2, m = 0`). -/
def Diamond1mkSpec.toPGInstance (s : Diamond1mkSpec) : PGInstance where
  n := s.k + 2
  m := 0
  G :=
    { dir := (diamondGraph s.k).dir
      decDir := (diamondGraph s.k).decDir
      acyclic := (diamondGraph s.k).acyclic
      uChild₁ := Fin.elim0
      uChild₂ := Fin.elim0
      uChild_ne := fun u => Fin.elim0 u }
  𝒟 := diamondPremises s.k s.ℱ
  X := {vE s.k}
  Y := ∅

private lemma diamondGraph_fin0_iff (k : ℕ) (𝒟 : Finset (Finset (Fin (k + 2)) × Finset (Fin (k + 2))))
    (X Y : Finset (Fin (k + 2))) :
    PGIdentifiable
      ({ dir := (diamondGraph k).dir
         decDir := (diamondGraph k).decDir
         acyclic := (diamondGraph k).acyclic
         uChild₁ := Fin.elim0
         uChild₂ := Fin.elim0
         uChild_ne := fun u => Fin.elim0 u } : SemiMarkovianGraph (Fin (k + 2)) (Fin 0)) 𝒟 X Y ↔
    PGIdentifiable (diamondGraph k) 𝒟 X Y := by
  let G0 : SemiMarkovianGraph (Fin (k + 2)) (Fin 0) :=
    { dir := (diamondGraph k).dir
      decDir := (diamondGraph k).decDir
      acyclic := (diamondGraph k).acyclic
      uChild₁ := Fin.elim0
      uChild₂ := Fin.elim0
      uChild_ne := fun u => Fin.elim0 u }
  let toEmpty : ∀ {D : ObsDomain (Fin (k + 2))}, CausalModel G0 D → CausalModel (diamondGraph k) D :=
    fun M =>
      { DomU := fun u => u.elim
        finU := fun u => u.elim
        decU := fun u => u.elim
        nonemptyU := fun u => u.elim
        pU := fun u => u.elim
        pU_nonneg := fun u => u.elim
        pU_sum_one := fun u => u.elim
        pV := fun v o _ => M.pV v o (fun u => Fin.elim0 u)
        pV_nonneg := fun v o _ => M.pV_nonneg v o (fun u => Fin.elim0 u)
        pV_local := fun v o₁ o₂ _ _ hv hpa _ =>
          M.pV_local v o₁ o₂ (fun u => Fin.elim0 u) (fun u => Fin.elim0 u) hv hpa (fun u => Fin.elim0 u)
        pV_sum_one := fun v o _ => M.pV_sum_one v o (fun u => Fin.elim0 u) }
  let fromEmpty : ∀ {D : ObsDomain (Fin (k + 2))}, CausalModel (diamondGraph k) D → CausalModel G0 D :=
    fun M =>
      { DomU := fun u => Fin.elim0 u
        finU := fun u => Fin.elim0 u
        decU := fun u => Fin.elim0 u
        nonemptyU := fun u => Fin.elim0 u
        pU := fun u => Fin.elim0 u
        pU_nonneg := fun u => Fin.elim0 u
        pU_sum_one := fun u => Fin.elim0 u
        pV := fun v o _ => M.pV v o (fun u => u.elim)
        pV_nonneg := fun v o _ => M.pV_nonneg v o (fun u => u.elim)
        pV_local := fun v o₁ o₂ _ _ hv hpa _ =>
          M.pV_local v o₁ o₂ (fun u => u.elim) (fun u => u.elim) hv hpa (fun u => u.elim)
        pV_sum_one := fun v o _ => M.pV_sum_one v o (fun u => u.elim) }
  have hQ_to : ∀ {D} (M : CausalModel G0 D) S o, (toEmpty M).Q S o = M.Q S o := by
    intro D M S o
    unfold CausalModel.Q
    let _ := (toEmpty M).finU
    let _ := M.finU
    rw [Finset.sum_eq_single (fun u : Empty => u.elim)
        (fun f _ h => absurd (funext fun u => u.elim) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h),
      Finset.sum_eq_single (fun u : Fin 0 => Fin.elim0 u)
        (fun f _ h => absurd (funext fun u => Fin.elim0 u) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h)]
    have hp1 : (∏ u : Empty, (toEmpty M).pU u u.elim) = 1 := Finset.prod_eq_one (fun u _ => u.elim)
    have hp2 : (∏ u : Fin 0, M.pU u (Fin.elim0 u)) = 1 := Finset.prod_eq_one (fun u _ => Fin.elim0 u)
    rw [hp1, hp2]
  have hQ_from : ∀ {D} (M : CausalModel (diamondGraph k) D) S o, (fromEmpty M).Q S o = M.Q S o := by
    intro D M S o
    unfold CausalModel.Q
    let _ := (fromEmpty M).finU
    let _ := M.finU
    rw [Finset.sum_eq_single (fun u : Fin 0 => Fin.elim0 u)
        (fun f _ h => absurd (funext fun u => Fin.elim0 u) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h),
      Finset.sum_eq_single (fun u : Empty => u.elim)
        (fun f _ h => absurd (funext fun u => u.elim) h)
        (fun h => absurd (@Finset.mem_univ _ Pi.instFintype _) h)]
    have hp1 : (∏ u : Fin 0, (fromEmpty M).pU u (Fin.elim0 u)) = 1 := Finset.prod_eq_one (fun u _ => Fin.elim0 u)
    have hp2 : (∏ u : Empty, M.pU u u.elim) = 1 := Finset.prod_eq_one (fun u _ => u.elim)
    rw [hp1, hp2]
  constructor
  · intro hid D M₁ M₂ h1 h2 heq obs
    have h1' : (fromEmpty M₁).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_from]; exact h1 o
    have h2' : (fromEmpty M₂).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_from]; exact h2 o
    have heq' : ∀ p ∈ 𝒟, ∀ o, (fromEmpty M₁).QXY p.1 p.2 o = (fromEmpty M₂).QXY p.1 p.2 o := by
      intro p hp o; unfold CausalModel.QXY; simp_rw [hQ_from]; exact heq p hp o
    have ht := hid D (fromEmpty M₁) (fromEmpty M₂) h1' h2' heq' obs
    unfold CausalModel.QXY at ht ⊢; simp_rw [hQ_from] at ht; exact ht
  · intro hid D M₁ M₂ h1 h2 heq obs
    have h1' : (toEmpty M₁).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_to]; exact h1 o
    have h2' : (toEmpty M₂).IsPositive := fun o => by unfold CausalModel.Pobs; rw [hQ_to]; exact h2 o
    have heq' : ∀ p ∈ 𝒟, ∀ o, (toEmpty M₁).QXY p.1 p.2 o = (toEmpty M₂).QXY p.1 p.2 o := by
      intro p hp o; unfold CausalModel.QXY; simp_rw [hQ_to]; exact heq p hp o
    have ht := hid D (toEmpty M₁) (toEmpty M₂) h1' h2' heq' obs
    unfold CausalModel.QXY at ht ⊢; simp_rw [hQ_to] at ht; exact ht

/-- Exact Boolean decider for ALL `{1, m, k}` diamond instances (`OpSwap` arithmetic criterion);
as a function of `(k, m)` it is primitive recursive (`diamond1mkDecide_eq_nat`,
`diamond1mkDecideNat_primrec`). -/
def diamond1mkDecide (s : Diamond1mkSpec) : Bool :=
  decide ((s.m - 1) ∣ s.k ∨ ((s.m - 1) ∣ (2 * s.k - 1) ∧ 3 * s.m < 2 * s.k + 2))

/-- **Exact decider for the infinite unbounded-arity `{1, m, k}` diamond class
(`diamond1mkDecide_iff`):** `PGIdentifiableInst s.toPGInstance ↔ diamond1mkDecide s = true`. -/
theorem diamond1mkDecide_iff (s : Diamond1mkSpec) :
    PGIdentifiableInst s.toPGInstance ↔ diamond1mkDecide s = true := by
  unfold PGIdentifiableInst Diamond1mkSpec.toPGInstance diamond1mkDecide
  rw [diamondGraph_fin0_iff, decide_eq_true_eq]
  rcases s.hHasM with ⟨A, hA, hAcard⟩
  exact diamond_1mk_PGIdentifiable_iff s.k s.m s.hk s.hm2 s.hmk s.ℱ A hAcard hA
    s.hSingle s.hUniv s.hOnly

/-- The `{1, m, k}` decider as a function of `(k, m) : ℕ × ℕ`, written with `%`, `=`, `<`. -/
def diamond1mkDecideNat (p : ℕ × ℕ) : Bool :=
  decide (p.1 % (p.2 - 1) = 0) ||
    (decide ((2 * p.1 - 1) % (p.2 - 1) = 0) && decide (3 * p.2 < 2 * p.1 + 2))

/-- `diamond1mkDecide` factors through `(k, m)`. -/
theorem diamond1mkDecide_eq_nat (s : Diamond1mkSpec) :
    diamond1mkDecide s = diamond1mkDecideNat (s.k, s.m) := by
  rw [Bool.eq_iff_iff]
  simp [diamond1mkDecide, diamond1mkDecideNat, Nat.dvd_iff_mod_eq_zero]

/-- `diamond1mkDecideNat` is primitive recursive. -/
theorem diamond1mkDecideNat_primrec : Primrec diamond1mkDecideNat := by
  have hm1 : Primrec (fun p : ℕ × ℕ => p.2 - 1) :=
    Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
  have hA : Primrec (fun p : ℕ × ℕ => decide (p.1 % (p.2 - 1) = 0)) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.nat_mod.comp Primrec.fst hm1) (Primrec.const 0)
  have h2k1 : Primrec (fun p : ℕ × ℕ => 2 * p.1 - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) (Primrec.const 1)
  have hB : Primrec (fun p : ℕ × ℕ => decide ((2 * p.1 - 1) % (p.2 - 1) = 0)) :=
    (Primrec.eq (α := ℕ)).decide.comp (Primrec.nat_mod.comp h2k1 hm1) (Primrec.const 0)
  have hC : Primrec (fun p : ℕ × ℕ => decide (3 * p.2 < 2 * p.1 + 2)) :=
    Primrec.nat_lt.decide.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
        (Primrec.const 2))
  exact (Primrec.or.comp hA (Primrec.and.comp hB hC)).of_eq fun p => rfl

/-- **HEADLINE THEOREM 5a — Computable decider for the `{1, m, k}` diamond class
(`diamond1mk_computable_decider`):** the decider `diamond1mkDecideNat : ℕ × ℕ → Bool` is
Mathlib-`Computable` (indeed `Primrec`), and for every spec `s`,
`PGIdentifiableInst s.toPGInstance ↔ diamond1mkDecideNat (s.k, s.m) = true`. -/
theorem diamond1mk_computable_decider :
    Computable diamond1mkDecideNat ∧
      ∀ s : Diamond1mkSpec,
        PGIdentifiableInst s.toPGInstance ↔ diamond1mkDecideNat (s.k, s.m) = true :=
  ⟨diamond1mkDecideNat_primrec.to_comp, fun s => by
    rw [← diamond1mkDecide_eq_nat]; exact diamond1mkDecide_iff s⟩

/-- Validity of the parameters `(k, m)` of a `{1, m, k}` diamond: `3 ≤ k`, `2 ≤ m < k`. -/
def diamond1mkValidNat (p : ℕ × ℕ) : Bool :=
  decide (3 ≤ p.1) && (decide (2 ≤ p.2) && decide (p.2 < p.1))

theorem diamond1mkValidNat_primrec : Primrec diamond1mkValidNat := by
  have h1 : Primrec (fun p : ℕ × ℕ => decide (3 ≤ p.1)) :=
    Primrec.nat_le.decide.comp (Primrec.const 3) Primrec.fst
  have h2 : Primrec (fun p : ℕ × ℕ => decide (2 ≤ p.2)) :=
    Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.snd
  have h3 : Primrec (fun p : ℕ × ℕ => decide (p.2 < p.1)) :=
    Primrec.nat_lt.decide.comp Primrec.snd Primrec.fst
  exact (Primrec.and.comp h1 (Primrec.and.comp h2 h3)).of_eq fun p => rfl

/-- A canonical `{1, m, k}` spec for valid parameters: `ℱ = {univ, [0, m), singletons}`. -/
def diamond1mkCanonicalSpec (k m : ℕ) (hk : 3 ≤ k) (hm2 : 2 ≤ m) (hmk : m < k) :
    Diamond1mkSpec where
  k := k
  m := m
  hk := hk
  hm2 := hm2
  hmk := hmk
  ℱ := insert Finset.univ (insert ((Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmk.le))
    (Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))))
  hSingle i := by simp
  hHasM := ⟨(Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hmk.le), by simp, by simp⟩
  hUniv := by simp
  hOnly S hS := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by simp)

/-- **HEADLINE THEOREM 5b — Genuine `Δ₁⁰` statement on parameters (`diamond1mk_isDelta01`):**
"some `{1, m, k}` diamond spec with parameters `(k, m)` is identifiable" is Mathlib-decidable
as a predicate on `(k, m) : ℕ × ℕ`. (By `diamond1mk_computable_decider`, the answer does not
depend on the hypergraph `ℱ`.) -/
theorem diamond1mk_isDelta01 :
    IsDelta01 (fun p : ℕ × ℕ =>
      ∃ s : Diamond1mkSpec, s.k = p.1 ∧ s.m = p.2 ∧ PGIdentifiableInst s.toPGInstance) := by
  refine ⟨fun p => diamond1mkValidNat p && diamond1mkDecideNat p,
    Primrec.and.to_comp.comp diamond1mkValidNat_primrec.to_comp
      diamond1mkDecideNat_primrec.to_comp, fun p => ?_⟩
  obtain ⟨k, m⟩ := p
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨s, hk, hm, h⟩
    subst hk hm
    refine ⟨?_, (diamond1mk_computable_decider.2 s).mp h⟩
    simp [diamond1mkValidNat, s.hk, s.hm2, s.hmk]
  · rintro ⟨hv, hd⟩
    simp only [diamond1mkValidNat, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hk, hm2, hmk⟩ := hv
    exact ⟨diamond1mkCanonicalSpec k m hk hm2 hmk, rfl, rfl,
      (diamond1mk_computable_decider.2 _).mpr hd⟩

/-- **Diamonds are coded:** every `{1, m, k}` diamond instance is, on the nose, the
interpretation of a `PGCode` (via `TCInfiniteHierarchy.exists_code_of_markovian_topological`). -/
theorem Diamond1mkSpec.exists_code (s : Diamond1mkSpec) :
    ∃ c : PGCode, c.toInstance = s.toPGInstance := by
  refine exists_code_of_markovian_topological _ rfl (fun u v h => ?_)
  change diamondDir s.k u v = true at h
  simp only [diamondDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨h0, h1⟩, _⟩ | ⟨⟨_, h2⟩, hk⟩ <;> omega
end RestrictedREDecidability

/-! ============================================================================
    PART 3: SYNTACTIC CORE `PureGeneralTNGenInv` vs. LEVEL-13 LINEAR-COMBINATION
            GENERALIZED-INVERSE CALCULUS (`LinearGenInvTN`)
    ============================================================================ -/

section Level13LinearGenInvTN

/-! ### 3A. Isolating the Genuine Syntactic Core `PureGeneralTNGenInv` (NO `.ofSignedAlg` Oracle!) -/

/-- Genuine syntactic tensor-network proof object (monomial `GenInvTNEq` + nilpotent spectral trace
`GenInvTNTraceEq`), explicitly excluding the non-r.e. semantic oracle `ofSignedAlg`. -/
inductive PureGenInvTNProof {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop where
  | ofEq : GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) → PureGenInvTNProof inc Prem
  | ofNilpTrace : GenInvTNTraceEq inc Prem → PureGenInvTNProof inc Prem

theorem PureGenInvTNProof.toGenInvTNProof {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)} :
    PureGenInvTNProof inc Prem → GenInvTNProof inc Prem
  | .ofEq h => .ofEq h
  | .ofNilpTrace h => .ofNilpTrace h

/-- Genuine syntactic core `PureGeneralTNGenInvDerivable`: `TC` + `PureGenInvTNProof`
(monomial `GenInvTNEq` and spectral trace, WITHOUT `.ofSignedAlg`). -/
inductive PureGeneralTNGenInvDerivable {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      PureGeneralTNGenInvDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : PureGeneralTNGenInvDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → PureGeneralTNGenInvDerivable G 𝒟 X P →
      PureGeneralTNGenInvDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → PureGeneralTNGenInvDerivable G 𝒟 X (G.ancIn P X) →
      PureGeneralTNGenInvDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → PureGeneralTNGenInvDerivable G 𝒟 X P →
      PureGeneralTNGenInvDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P →
      PureGeneralTNGenInvDerivable G 𝒟 X P →
      PureGeneralTNGenInvDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      PureGeneralTNGenInvDerivable G 𝒟 X (S₁ ∪ S₂) →
      PureGeneralTNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      PureGeneralTNGenInvDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      PureGeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      PureGeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      PureGeneralTNGenInvDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      PureGeneralTNGenInvDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, PureGeneralTNGenInvDerivable G 𝒟
        (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      PureGeneralTNGenInvDerivable G 𝒟 X (Finset.univ.biUnion S)
  | tnPure {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
      {X_T P_T : Finset V}
      (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
      (Prem : Finset (Finset E × Finset L)) :
      X_T ⊆ P_T →
      Finset.univ.biUnion F = P_T →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂)) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂)) →
      Finset.univ.biUnion inc = Finset.univ →
      (∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I) →
      (∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F) →
      (∀ p ∈ Prem, PureGeneralTNGenInvDerivable G 𝒟
        (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F)) →
      PureGenInvTNProof inc Prem →
      PureGeneralTNGenInvDerivable G 𝒟 X_T P_T

/-! ### 3B. Level-13 Linear-Combination Generalized-Inverse Algebra (`LinearTNExpr` & `LinearGenInvTNEq`) -/

/-- **Level-13 Linear-Combination Tensor-Network Expression (`LinearTNExpr`):**
Extends `TNExpr` with real vector-space operations (`zero`, `add`, `smul`) so generalized inverses
`genInvContr` can be applied to arbitrary linear combinations and differences `e₁ - e₂` of
sub-network contractions! -/
inductive LinearTNExpr {E L : Type} [DecidableEq L] (inc : E → Finset L) : Finset L → Type where
  | factor (e : E) (m : Bool) : LinearTNExpr inc (inc e)
  | one : LinearTNExpr inc ∅
  | zero (S : Finset L) : LinearTNExpr inc S
  | cast {S₁ S₂ : Finset L} (h : S₁ = S₂) (e : LinearTNExpr inc S₁) : LinearTNExpr inc S₂
  | add {S : Finset L} (e₁ e₂ : LinearTNExpr inc S) : LinearTNExpr inc S
  | smul {S : Finset L} (c : ℝ) (e : LinearTNExpr inc S) : LinearTNExpr inc S
  | mul {S₁ S₂ : Finset L} (e₁ : LinearTNExpr inc S₁) (e₂ : LinearTNExpr inc S₂) :
      LinearTNExpr inc (S₁ ∪ S₂)
  | sumOut {S : Finset L} (W : Finset L) (e : LinearTNExpr inc S) : LinearTNExpr inc (S \ W)
  | genInvContr {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (e₁ : LinearTNExpr inc (S₁ ∪ C)) (body : LinearTNExpr inc (R ∪ C))
      (e₂ : LinearTNExpr inc (R ∪ S₂)) :
      LinearTNExpr inc (S₁ ∪ S₂)

/-- Subtraction helper `e₁ - e₂ := e₁ + (-1) • e₂` in `LinearTNExpr`. -/
def LinearTNExpr.sub {E L : Type} [DecidableEq L] {inc : E → Finset L} {S : Finset L}
    (e₁ e₂ : LinearTNExpr inc S) : LinearTNExpr inc S :=
  .add e₁ (.smul (-1) e₂)

/-- Canonical embedding of every monomial `TNExpr` into `LinearTNExpr`. -/
def tnToLinear {E L : Type} [DecidableEq L] {inc : E → Finset L} :
    ∀ {S : Finset L}, TNExpr inc S → LinearTNExpr inc S
  | _, .factor e m => .factor e m
  | _, .one => .one
  | _, .cast h e => .cast h (tnToLinear e)
  | _, .mul e₁ e₂ => .mul (tnToLinear e₁) (tnToLinear e₂)
  | _, .sumOut W e => .sumOut W (tnToLinear e)
  | _, .genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂ =>
      .genInvContr hRC hS₁C hRS₂ h12 (tnToLinear e₁) (tnToLinear body) (tnToLinear e₂)

/-- Semantics of `LinearTNExpr` over ALL finite leg domains and ALL unconstrained signed real tensors. -/
noncomputable def evalLinearExpr {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)) :
    ∀ {S : Finset L}, LinearTNExpr inc S → HNTensor Dom S
  | _, .factor e m => if m then T₂ e else T₁ e
  | _, .one => fun _ => 1
  | _, .zero _ => fun _ => 0
  | _, .cast h e => fun x => evalLinearExpr T₁ T₂ e (castLeg h.symm x)
  | _, .add e₁ e₂ => fun x => evalLinearExpr T₁ T₂ e₁ x + evalLinearExpr T₁ T₂ e₂ x
  | _, .smul c e => fun x => c * evalLinearExpr T₁ T₂ e x
  | _, .mul e₁ e₂ => fun x =>
      evalLinearExpr T₁ T₂ e₁ (restrictLeg Finset.subset_union_left x) *
      evalLinearExpr T₁ T₂ e₂ (restrictLeg Finset.subset_union_right x)
  | _, .sumOut (S := S) W e => fun x =>
      ∑ w : LegAssign Dom (S ∩ W),
        evalLinearExpr T₁ T₂ e (fun l =>
          if hlW : l.val ∈ W then w ⟨l.val, Finset.mem_inter.mpr ⟨l.2, hlW⟩⟩
          else x ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, hlW⟩⟩)
  | _, .genInvContr (R := R) (C := C) hRC _ _ _ e₁ body e₂ => fun x =>
      let M := tnToMatrix hRC (evalLinearExpr T₁ T₂ body)
      let G := Classical.choose (exists_generalized_inverse M)
      ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
        evalLinearExpr T₁ T₂ e₁ (mergeLeg (restrictLeg Finset.subset_union_left x) c) *
        G c r *
        evalLinearExpr T₁ T₂ e₂ (mergeLeg r (restrictLeg Finset.subset_union_right x))

lemma evalLinearExpr_toLinear {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)) {S : Finset L} (e : TNExpr inc S) :
    evalLinearExpr T₁ T₂ (tnToLinear e) = evalExpr T₁ T₂ e := by
  induction e with
  | factor _ _ => rfl
  | one => rfl
  | cast h _ ih => funext x; dsimp only [tnToLinear, evalLinearExpr, evalExpr]; rw [ih]
  | mul _ _ ih₁ ih₂ => funext x; dsimp only [tnToLinear, evalLinearExpr, evalExpr]; rw [ih₁, ih₂]
  | sumOut W _ ih => funext x; dsimp only [tnToLinear, evalLinearExpr, evalExpr]; simp_rw [ih]
  | genInvContr hRC hS₁C hRS₂ h12 _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [tnToLinear, evalLinearExpr, evalExpr]
    have hG : ∀ (f₁ f₂ : HNTensor Dom _)
        (p₁ : ∃ G, tnToMatrix hRC f₁ * G * tnToMatrix hRC f₁ = tnToMatrix hRC f₁)
        (p₂ : ∃ G, tnToMatrix hRC f₂ * G * tnToMatrix hRC f₂ = tnToMatrix hRC f₂),
        f₁ = f₂ → Classical.choose p₁ = Classical.choose p₂ := by
      intro f₁ f₂ p₁ p₂ h; subst h; rfl
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro r _
    rw [ih₁, ih₃, hG _ _ _ _ ih₂]

private lemma finset_sdiff_sdiff' {α : Type} [DecidableEq α] (s t u : Finset α) :
    (s \ t) \ u = s \ (t ∪ u) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- **Level-13 Linear-Combination Equational Generalized-Inverse Calculus (`LinearGenInvTNEq`):**
Extends `GenInvTNEq` with real vector-space axioms (`add`, `smul`, `zero`), bilinearity of `mul`,
linearity of `sumOut` and `genInvContr` (in outer legs), scalar cancellation (`c ≠ 0 → c • e₁ = c • e₂ → e₁ = e₂`),
and generalized-inverse insertion/elimination across arbitrary linear combinations! -/
inductive LinearGenInvTNEq {E L : Type} [DecidableEq E] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) :
    ∀ {S : Finset L}, LinearTNExpr inc S → LinearTNExpr inc S → Prop where
  | ofMonomial {S : Finset L} {e₁ e₂ : TNExpr inc S} :
      GenInvTNEq inc Prem e₁ e₂ → LinearGenInvTNEq inc Prem (tnToLinear e₁) (tnToLinear e₂)
  | refl {S : Finset L} (e : LinearTNExpr inc S) : LinearGenInvTNEq inc Prem e e
  | symm {S : Finset L} {e₁ e₂ : LinearTNExpr inc S} :
      LinearGenInvTNEq inc Prem e₁ e₂ → LinearGenInvTNEq inc Prem e₂ e₁
  | trans {S : Finset L} {e₁ e₂ e₃ : LinearTNExpr inc S} :
      LinearGenInvTNEq inc Prem e₁ e₂ → LinearGenInvTNEq inc Prem e₂ e₃ →
      LinearGenInvTNEq inc Prem e₁ e₃
  | cast_congr {S₁ S₂ : Finset L} (h : S₁ = S₂) {e₁ e₂ : LinearTNExpr inc S₁} :
      LinearGenInvTNEq inc Prem e₁ e₂ → LinearGenInvTNEq inc Prem (.cast h e₁) (.cast h e₂)
  | add_congr {S : Finset L} {a₁ a₂ b₁ b₂ : LinearTNExpr inc S} :
      LinearGenInvTNEq inc Prem a₁ a₂ → LinearGenInvTNEq inc Prem b₁ b₂ →
      LinearGenInvTNEq inc Prem (.add a₁ b₁) (.add a₂ b₂)
  | smul_congr {S : Finset L} (c : ℝ) {e₁ e₂ : LinearTNExpr inc S} :
      LinearGenInvTNEq inc Prem e₁ e₂ → LinearGenInvTNEq inc Prem (.smul c e₁) (.smul c e₂)
  | mul_congr {S₁ S₂ : Finset L} {a₁ a₂ : LinearTNExpr inc S₁} {b₁ b₂ : LinearTNExpr inc S₂} :
      LinearGenInvTNEq inc Prem a₁ a₂ → LinearGenInvTNEq inc Prem b₁ b₂ →
      LinearGenInvTNEq inc Prem (.mul a₁ b₁) (.mul a₂ b₂)
  | sumOut_congr {S : Finset L} (W : Finset L) {e₁ e₂ : LinearTNExpr inc S} :
      LinearGenInvTNEq inc Prem e₁ e₂ → LinearGenInvTNEq inc Prem (.sumOut W e₁) (.sumOut W e₂)
  | genInv_congr {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      {a₁ a₂ : LinearTNExpr inc (S₁ ∪ C)} {b₁ b₂ : LinearTNExpr inc (R ∪ C)}
      {c₁ c₂ : LinearTNExpr inc (R ∪ S₂)} :
      LinearGenInvTNEq inc Prem a₁ a₂ → LinearGenInvTNEq inc Prem b₁ b₂ →
      LinearGenInvTNEq inc Prem c₁ c₂ →
      LinearGenInvTNEq inc Prem (.genInvContr hRC hS₁C hRS₂ h12 a₁ b₁ c₁)
                                (.genInvContr hRC hS₁C hRS₂ h12 a₂ b₂ c₂)
  -- Vector-space axioms
  | add_comm {S : Finset L} (a b : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.add a b) (.add b a)
  | add_assoc {S : Finset L} (a b c : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.add (.add a b) c) (.add a (.add b c))
  | add_zero {S : Finset L} (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.add a (.zero S)) a
  | add_neg_cancel {S : Finset L} (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.add a (.smul (-1) a)) (.zero S)
  | smul_add {S : Finset L} (c : ℝ) (a b : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.smul c (.add a b)) (.add (.smul c a) (.smul c b))
  | add_smul {S : Finset L} (c₁ c₂ : ℝ) (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.smul (c₁ + c₂) a) (.add (.smul c₁ a) (.smul c₂ a))
  | mul_smul {S : Finset L} (c₁ c₂ : ℝ) (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.smul (c₁ * c₂) a) (.smul c₁ (.smul c₂ a))
  | one_smul {S : Finset L} (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.smul 1 a) a
  | zero_smul {S : Finset L} (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.smul 0 a) (.zero S)
  | smul_cancel {S : Finset L} (c : ℝ) (hc : c ≠ 0) {a b : LinearTNExpr inc S} :
      LinearGenInvTNEq inc Prem (.smul c a) (.smul c b) → LinearGenInvTNEq inc Prem a b
  -- Bilinearity of `mul`, linearity of `sumOut`, and linearity of `genInvContr`
  | mul_add_left {S₁ S₂ : Finset L} (a₁ a₂ : LinearTNExpr inc S₁) (b : LinearTNExpr inc S₂) :
      LinearGenInvTNEq inc Prem (.mul (.add a₁ a₂) b) (.add (.mul a₁ b) (.mul a₂ b))
  | mul_add_right {S₁ S₂ : Finset L} (a : LinearTNExpr inc S₁) (b₁ b₂ : LinearTNExpr inc S₂) :
      LinearGenInvTNEq inc Prem (.mul a (.add b₁ b₂)) (.add (.mul a b₁) (.mul a b₂))
  | mul_smul_left {S₁ S₂ : Finset L} (c : ℝ) (a : LinearTNExpr inc S₁) (b : LinearTNExpr inc S₂) :
      LinearGenInvTNEq inc Prem (.mul (.smul c a) b) (.smul c (.mul a b))
  | sumOut_add {S : Finset L} (W : Finset L) (a b : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.sumOut W (.add a b)) (.add (.sumOut W a) (.sumOut W b))
  | sumOut_smul {S : Finset L} (W : Finset L) (c : ℝ) (a : LinearTNExpr inc S) :
      LinearGenInvTNEq inc Prem (.sumOut W (.smul c a)) (.smul c (.sumOut W a))
  | genInv_add_left {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (a₁ a₂ : LinearTNExpr inc (S₁ ∪ C)) (body : LinearTNExpr inc (R ∪ C))
      (e₂ : LinearTNExpr inc (R ∪ S₂)) :
      LinearGenInvTNEq inc Prem (.genInvContr hRC hS₁C hRS₂ h12 (.add a₁ a₂) body e₂)
        (.add (.genInvContr hRC hS₁C hRS₂ h12 a₁ body e₂)
              (.genInvContr hRC hS₁C hRS₂ h12 a₂ body e₂))
  | genInv_add_right {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (e₁ : LinearTNExpr inc (S₁ ∪ C)) (body : LinearTNExpr inc (R ∪ C))
      (b₁ b₂ : LinearTNExpr inc (R ∪ S₂)) :
      LinearGenInvTNEq inc Prem (.genInvContr hRC hS₁C hRS₂ h12 e₁ body (.add b₁ b₂))
        (.add (.genInvContr hRC hS₁C hRS₂ h12 e₁ body b₁)
              (.genInvContr hRC hS₁C hRS₂ h12 e₁ body b₂))
  | genInv_smul_left {S₁ S₂ R C : Finset L}
      (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
      (c : ℝ) (e₁ : LinearTNExpr inc (S₁ ∪ C)) (body : LinearTNExpr inc (R ∪ C))
      (e₂ : LinearTNExpr inc (R ∪ S₂)) :
      LinearGenInvTNEq inc Prem (.genInvContr hRC hS₁C hRS₂ h12 (.smul c e₁) body e₂)
        (.smul c (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
  | genInv_self {R C : Finset L} (hRC : Disjoint R C) (body : LinearTNExpr inc (R ∪ C)) :
      LinearGenInvTNEq inc Prem (.genInvContr hRC hRC hRC hRC body body body) body

/-- **HEADLINE THEOREM 6 — Unconditional Soundness of Level-13 `LinearGenInvTNEq` (`LinearGenInvTNEq.sound`):**
Every derivation in the linear-combination generalized-inverse calculus holds over ALL finite
domains `Dom` and ALL unconstrained signed real tensors `T₁, T₂`! -/
theorem LinearGenInvTNEq.sound {E L : Type} [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2)
    {S : Finset L} {e₁ e₂ : LinearTNExpr inc S}
    (h : LinearGenInvTNEq inc Prem e₁ e₂) :
    evalLinearExpr T₁ T₂ e₁ = evalLinearExpr T₁ T₂ e₂ := by
  induction h with
  | ofMonomial hm =>
    rw [evalLinearExpr_toLinear, evalLinearExpr_toLinear]
    exact hm.sound hPrem
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr h _ ih => funext x; dsimp only [evalLinearExpr]; rw [ih]
  | add_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalLinearExpr]; rw [ih₁, ih₂]
  | smul_congr c _ ih => funext x; dsimp only [evalLinearExpr]; rw [ih]
  | mul_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalLinearExpr]; rw [ih₁, ih₂]
  | sumOut_congr W _ ih => funext x; dsimp only [evalLinearExpr]; simp_rw [ih]
  | genInv_congr hRC _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [evalLinearExpr]
    have hG : ∀ (f₁ f₂ : HNTensor Dom _)
        (p₁ : ∃ G, tnToMatrix hRC f₁ * G * tnToMatrix hRC f₁ = tnToMatrix hRC f₁)
        (p₂ : ∃ G, tnToMatrix hRC f₂ * G * tnToMatrix hRC f₂ = tnToMatrix hRC f₂),
        f₁ = f₂ → Classical.choose p₁ = Classical.choose p₂ := by
      intro f₁ f₂ p₁ p₂ h; subst h; rfl
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro r _
    rw [ih₁, ih₃, hG _ _ _ _ ih₂]
  | add_comm _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | add_assoc _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | add_zero _ => funext x; dsimp only [evalLinearExpr]; ring
  | add_neg_cancel _ => funext x; dsimp only [evalLinearExpr]; ring
  | smul_add _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | add_smul _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | mul_smul _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | one_smul _ => funext x; dsimp only [evalLinearExpr]; ring
  | zero_smul _ => funext x; dsimp only [evalLinearExpr]; ring
  | smul_cancel c hc _ ih =>
    funext x
    have hx := congrFun ih x
    dsimp only [evalLinearExpr] at hx
    exact mul_left_cancel₀ hc hx
  | mul_add_left _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | mul_add_right _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | mul_smul_left _ _ _ => funext x; dsimp only [evalLinearExpr]; ring
  | sumOut_add W _ _ =>
    funext x; dsimp only [evalLinearExpr]; rw [Finset.sum_add_distrib]
  | sumOut_smul W c _ =>
    funext x; dsimp only [evalLinearExpr]; rw [Finset.mul_sum]
  | genInv_add_left hRC _ _ _ _ _ _ _ =>
    funext x; dsimp only [evalLinearExpr]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  | genInv_add_right hRC _ _ _ _ _ _ _ =>
    funext x; dsimp only [evalLinearExpr]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  | genInv_smul_left hRC _ _ _ c _ _ _ =>
    funext x; dsimp only [evalLinearExpr]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ic _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro ir _; ring
  | genInv_self hRC body =>
    funext x; dsimp only [evalLinearExpr]
    set M := tnToMatrix hRC (evalLinearExpr T₁ T₂ body)
    set G := Classical.choose (exists_generalized_inverse M)
    have hG : M * G * M = M := Classical.choose_spec (exists_generalized_inverse M)
    have hentry := congrFun (congrFun hG (restrictLeg Finset.subset_union_left x))
      (restrictLeg Finset.subset_union_right x)
    have hrew : (M * G * M) (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x) =
        ∑ c : LegAssign Dom _, ∑ r : LegAssign Dom _,
          evalLinearExpr T₁ T₂ body (mergeLeg (restrictLeg Finset.subset_union_left x) c) * G c r *
          evalLinearExpr T₁ T₂ body (mergeLeg r (restrictLeg Finset.subset_union_right x)) := by
      simp only [Matrix.mul_apply, M, tnToMatrix, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [← hrew, hentry]
    simp [M, tnToMatrix, mergeLeg_restrictLeg]

/-- Level-13 syntactic proof object: `LinearGenInvTNEq` + `GenInvTNTraceEq`. -/
inductive LinearGenInvTNProof {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop where
  | ofLinearEq : LinearGenInvTNEq inc Prem (tnToLinear (fullExpr inc false)) (tnToLinear (fullExpr inc true)) →
      LinearGenInvTNProof inc Prem
  | ofNilpTrace : GenInvTNTraceEq inc Prem → LinearGenInvTNProof inc Prem

theorem LinearGenInvTNProof.sound {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (h : LinearGenInvTNProof inc Prem) : HyperTNEntails inc Prem := by
  cases h with
  | ofLinearEq heq =>
    intro Dom _ _ T₁ T₂ hPrem
    have hs := heq.sound hPrem
    rw [evalLinearExpr_toLinear, evalLinearExpr_toLinear, evalExpr_fullExpr, evalExpr_fullExpr] at hs
    simpa using hs
  | ofNilpTrace htr => exact htr.sound

/-- **Level-13 Linear-Combination Generalized-Inverse Calculus (`LinearGenInvTNDerivable`):** -/
inductive LinearGenInvTNDerivable {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      LinearGenInvTNDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : LinearGenInvTNDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → LinearGenInvTNDerivable G 𝒟 X P →
      LinearGenInvTNDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → LinearGenInvTNDerivable G 𝒟 X (G.ancIn P X) →
      LinearGenInvTNDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → LinearGenInvTNDerivable G 𝒟 X P →
      LinearGenInvTNDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P →
      LinearGenInvTNDerivable G 𝒟 X P →
      LinearGenInvTNDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      LinearGenInvTNDerivable G 𝒟 X (S₁ ∪ S₂) →
      LinearGenInvTNDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      LinearGenInvTNDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      LinearGenInvTNDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      LinearGenInvTNDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      LinearGenInvTNDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      LinearGenInvTNDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, LinearGenInvTNDerivable G 𝒟
        (openIdx G X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      LinearGenInvTNDerivable G 𝒟 X (Finset.univ.biUnion S)
  | tnLinear {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
      {X_T P_T : Finset V}
      (F : E → Finset V) (I : L → Finset V) (inc : E → Finset L)
      (Prem : Finset (Finset E × Finset L)) :
      X_T ⊆ P_T →
      Finset.univ.biUnion F = P_T →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (F e₁) (F e₂)) →
      (∀ e₁ e₂ : E, e₁ ≠ e₂ → NoCrossLatent G (F e₁) (F e₂)) →
      Finset.univ.biUnion I = P_T \ X_T →
      (∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint (I l₁) (I l₂)) →
      Finset.univ.biUnion inc = Finset.univ →
      (∀ e : E, (F e ∪ paSet G (F e)) ∩ (P_T \ X_T) ⊆ (inc e).biUnion I) →
      (∀ p ∈ Prem, ((p.1.biUnion inc) \ p.2).biUnion I ⊆ p.1.biUnion F) →
      (∀ p ∈ Prem, LinearGenInvTNDerivable G 𝒟
        (p.1.biUnion F \ ((p.1.biUnion inc) \ p.2).biUnion I) (p.1.biUnion F)) →
      LinearGenInvTNProof inc Prem →
      LinearGenInvTNDerivable G 𝒟 X_T P_T

def LinearGenInvTNIdentifies {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  LinearGenInvTNDerivable G 𝒟 X (Finset.univ \ Y)

/-- Clean embedding `PureGeneralTNGenInv ⊆ LinearGenInvTN`. -/
theorem PureGeneralTNGenInvDerivable.toLinearGenInvTN {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : PureGeneralTNGenInvDerivable G 𝒟 X P) :
    LinearGenInvTNDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact .input hp hd
  | empty P => exact .empty P
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ih1 ih2 => exact .r4 hd hl h12 h21 ih1 ih2
  | r3 h1 h2 h3 l1 l2 l3 _ _ _ ih1 ih2 ih3 => exact .r3 h1 h2 h3 l1 l2 l3 ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
  | tnPure F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hProof ih =>
    refine .tnLinear F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih ?_
    cases hProof with
    | ofEq heq => exact .ofLinearEq (.ofMonomial heq)
    | ofNilpTrace htr => exact .ofNilpTrace htr

/-- Clean embedding `LinearGenInvTN ⊆ GeneralTNGenInv`. -/
theorem LinearGenInvTNDerivable.toGeneralTNGenInv {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : LinearGenInvTNDerivable G 𝒟 X P) :
    GeneralTNGenInvDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact .input hp hd
  | empty P => exact .empty P
  | canon_down hXP _ ih => exact .canon_down hXP ih
  | canon_up hXP _ ih => exact .canon_up hXP ih
  | r1 hXP hX'X _ ih => exact .r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact .r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ih1 ih2 => exact .r4 hd hl h12 h21 ih1 ih2
  | r3 h1 h2 h3 l1 l2 l3 _ _ _ ih1 ih2 ih3 => exact .r3 h1 h2 h3 l1 l2 l3 ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact .hg X 𝒥 hP ih hr
  | tnLinear F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI _ hProof ih =>
    exact .tnHyperGenInv F I inc Prem hX hFp hFd hFl hIp hId hLc hdep hPI ih
      (.ofSignedAlg hProof.sound)

/-- **HEADLINE THEOREM 7 — Full Soundness of Level-13 `LinearGenInvTN` on ALL Semi-Markovian ADMGs:** -/
theorem LinearGenInvTNDerivable.sound {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : LinearGenInvTNDerivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  h.toGeneralTNGenInv.sound

theorem LinearGenInvTNIdentifies.sound {V U : Type} [Fintype V] [DecidableEq V]
    [Fintype U] [DecidableEq U] {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : LinearGenInvTNIdentifies G 𝒟 X Y) :
    PGIdentifiable G 𝒟 X Y := by
  have hs := h.toGeneralTNGenInv.sound
  rwa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ Y)] at hs

end Level13LinearGenInvTN

end TCDichotomyAndLinearGenInv
end Causality
