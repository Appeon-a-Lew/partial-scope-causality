import Causality.TCUniversalWalshLift
import Causality.TCDecidabilityFrontier

/-!
# Causal Super-Polynomial Dimension Cutoff, Mixed Quiver Trace Decidability, & DAG Zero-Killing Barriers (`TCDecidabilityCausalLift`)

Connects `Causality.TCDecidabilityFrontier` directly to strictly positive `CausalModel`s via
`Causality.TCUniversalWalshLift`, proving THREE headline results:

## Headline Results

### Part 1: Super-Polynomial `PGIdentifiableOn` vs `¬ PGIdentifiable` Separation on `cycleDAG L`
For EVERY `m : ℕ` (`k = m + 1 ≥ 1`) and ANY `k` pairwise coprime integers `p : Fin (m + 1) → ℕ`
(`∀ j, 2 ≤ p j`), on the `(L + 1)`-node Markovian DAG `cycleDAG L` (`L = ∑ j, (p j + 1)`) with
the `(L + 1)`-premise set `coprimeCyclePremises p` (`P(0)` + the `L` arcs of `coprimeArcs p`):
1. **`coprime_cycle_PGIdentifiableOn_below_exp`:** For EVERY observation domain `D` whose cycle
   vertices all have cardinality `≤ d` with **`d < 2 ^ m`**,
   `PGIdentifiableOn (cycleDAG L) D (coprimeCyclePremises p) {cycleSink L} ∅` holds!
2. **`coprime_cycle_not_PGIdentifiable`:** Over all finite domains,
   `¬ PGIdentifiable (cycleDAG L) (coprimeCyclePremises p) {cycleSink L} ∅`!
   Taking `p` to be the first `k` primes gives **`d_min(n) ≥ 2^{Ω(√(n / log n))}`** on strictly
   positive Markovian DAGs — formally ruling out EVERY polynomial domain-size cutoff `D(n) = poly(n)`!

### Part 2: Theorem A — Mixed Matrix + Scalar-Trace Quiver Counterexample Engine
3. **`mixed_quiver_trace_counterexample`:** For ANY `k` component-winding integers `d_a ≥ 2` and
   ANY `s` closed-walk trace-premise exponents `m_b ≥ 2` (`k + s ≥ 1`), constructs explicit
   `SO(2^(k + s))` real orthogonal matrices `C, C'` and involutions `Q_a` with
   `Q_a * C ^ (d_a) * Q_a = (C') ^ (d_a)` (`∀ a`), `(C ^ (m_b)).trace = ((C') ^ (m_b)).trace`
   (`∀ b`), and `C.trace ≠ (C').trace` — proving arbitrary closed-walk trace premises add ZERO
   non-trivial power to `QuiverTraceID` beyond cyclic shifts!

### Part 3: Theorem B — Universal DAG Zero-Killing & Linear-Unknown Decoupling Barriers
4. **`signedDAG_zeroKilling_barrier` & `pgIdentifiable_zeroKilling_barrier`:** On ANY finite
   Markovian DAG `G`, for ANY target `(X_T, Y_T)` and ANY subset `Z ⊆ Y_T` (vertices outside the
   target factor scope `univ \ Y_T`), discarding ALL premises whose factor scope touches `Z`
   leaves `SignedDAGIdentifiable G 𝒟 X_T Y_T` (and hence `PGIdentifiable` on any carrier-clean DAG!)
   **100% INVARIANT**!
5. **`signedDAG_linearUnknown_decoupling`:** When every premise and the target touch at most one
   unknown vertex outside a known vertex set `K`, all unknowns other than the unique target
   unknown `u*` decouple completely (blocking Freese/Herrmann modular 4-subspace lattice encodings).
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCDecidabilityCausalLift

open CausalModel GeneralizedQ PartialScope TCUniversalWalshLift TCDecidabilityFrontier

set_option linter.unusedSectionVars false

/-! ### Part 1: Super-Polynomial `PGIdentifiableOn` vs `¬ PGIdentifiable` Separation on `cycleDAG L` -/

section CycleCausalLift

/-- Uniform-payload observation domain on `cycleDAG L`: cycle vertices `0..L-1` carry `I`,
and the sink `L` carries `Unit`. -/
def sqCycleDom (L : ℕ) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ObsDomain (Fin (L + 1)) where
  Dom v := if v.val < L then I else Unit
  fin v := by split_ifs <;> infer_instance
  dec v := by split_ifs <;> infer_instance
  nonempty v := by split_ifs <;> infer_instance

private lemma sqCycleDom_lt {L : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (r : Fin L) : (sqCycleDom L I).Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩ = I := by
  dsimp [sqCycleDom]; simp [r.2]

private lemma sqCycleDom_sink {L : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] :
    (sqCycleDom L I).Dom (cycleSink L) = Unit := by
  dsimp [sqCycleDom, cycleSink]; simp

/-- Extract payload value at a cycle vertex `r : Fin L` from `o : ObsAssign (sqCycleDom L I)`. -/
def sqGet {L : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (o : ObsAssign (sqCycleDom L I)) (r : Fin L) : I :=
  cast (sqCycleDom_lt r) (o ⟨r.val, Nat.lt_succ_of_lt r.2⟩)

private lemma sqGet_congr {L : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (o : ObsAssign (sqCycleDom L I)) {r₁ r₂ : Fin L} (h : r₁ = r₂) :
    sqGet o r₁ = sqGet o r₂ := by
  cases h; rfl

/-- Embed any `L`-cycle of `I × I` real matrices into `SignedDAGModel (cycleDAG L) (sqCycleDom L I)`. -/
noncomputable def sqCycleToSignedDAG {L : ℕ} (hL : 2 ≤ L)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Fin L → Matrix I I ℝ) :
    SignedDAGModel (cycleDAG L (by omega)) (sqCycleDom L I) where
  f v o :=
    if hv0 : v.val = 0 then 1
    else if hvL : v.val < L then
      M ⟨v.val - 1, by omega⟩ (sqGet o ⟨v.val - 1, by omega⟩) (sqGet o ⟨v.val, hvL⟩)
    else
      M ⟨L - 1, by omega⟩ (sqGet o ⟨L - 1, by omega⟩) (sqGet o ⟨0, by omega⟩)
  f_local v o₁ o₂ hv hpa := by
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceDIte]
    · by_cases hvL : v.val < L
      · simp only [hv0, hvL, ↓reduceDIte]
        have hdir : (cycleDAG L (by omega)).dir ⟨v.val - 1, by omega⟩ v :=
          Or.inl (by dsimp only; omega)
        have hprev := hpa ⟨v.val - 1, by omega⟩ hdir
        have h1 : sqGet o₁ ⟨v.val - 1, by omega⟩ = sqGet o₂ ⟨v.val - 1, by omega⟩ := by
          simp only [sqGet]; exact congrArg (cast _) hprev
        have h2 : sqGet o₁ ⟨v.val, hvL⟩ = sqGet o₂ ⟨v.val, hvL⟩ := by
          simp only [sqGet]; exact congrArg (cast (sqCycleDom_lt ⟨v.val, hvL⟩)) hv
        rw [h1, h2]
      · simp only [hv0, hvL, ↓reduceDIte]
        have hv_eq : v.val = L := by omega
        have hdir1 : (cycleDAG L (by omega)).dir ⟨L - 1, by omega⟩ v :=
          Or.inl (by dsimp only; omega)
        have hdir0 : (cycleDAG L (by omega)).dir ⟨0, by omega⟩ v :=
          Or.inr ⟨rfl, hv_eq⟩
        have h1 : sqGet o₁ ⟨L - 1, by omega⟩ = sqGet o₂ ⟨L - 1, by omega⟩ := by
          simp only [sqGet]; exact congrArg (cast _) (hpa ⟨L - 1, by omega⟩ hdir1)
        have h2 : sqGet o₁ ⟨0, by omega⟩ = sqGet o₂ ⟨0, by omega⟩ := by
          simp only [sqGet]; exact congrArg (cast _) (hpa ⟨0, by omega⟩ hdir0)
        rw [h1, h2]

/-- General chain-contraction identity for any `L`-cycle of `I × I` real matrices:
summing `∏_{t=0}^{steps-1} M(u + t)(x_{u+t}, x_{u+t+1})` over the `steps - 1` interior vertices
yields `(sqCycleProd M u steps) (x_u) (x_{u + steps})`! -/
private lemma sqCycleProd_eq_sum_chain {L : ℕ} (hL : 1 ≤ L)
    {I : Type} [Fintype I] [DecidableEq I]
    (M : Fin L → Matrix I I ℝ) (u : Fin L) :
    ∀ (steps : ℕ) (a b : I), 1 ≤ steps →
      sqCycleProd hL M u steps a b =
        ∑ x : Fin (steps - 1) → I,
          ∏ t : Fin steps,
            let cur : I := if h0 : t.val = 0 then a else x ⟨t.val - 1, by omega⟩
            let nxt : I := if hlast : t.val + 1 = steps then b else x ⟨t.val, by omega⟩
            M ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ cur nxt
  | 0, _, _, h => by omega
  | 1, a, b, _ => by
      simp only [sqCycleProd, Matrix.one_mul, Nat.add_zero, Fin.prod_univ_one]
      have huniq : (Finset.univ : Finset (Fin 0 → I)) = {Fin.elim0} := by
        ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact i.elim0
      rw [huniq, Finset.sum_singleton]
      have hu : (⟨u.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = u :=
        Fin.ext (Nat.mod_eq_of_lt u.2)
      simp [hu]
  | steps + 2, a, b, _ => by
      rw [sqCycleProd, Matrix.mul_apply]
      have ih := fun z : I => sqCycleProd_eq_sum_chain hL M u (steps + 1) a z (Nat.succ_pos steps)
      simp_rw [ih]
      -- Split `Fin (steps + 1) → I` into `(Fin steps → I) × I` via `Fin.snocEquiv`!
      let e : ((Fin steps → I) × I) ≃ (Fin (steps + 1) → I) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last steps))
          left_inv := fun ⟨g, z⟩ => by
            ext i
            · simp [Fin.init, Fin.snoc]
            · simp [Fin.snoc]
          right_inv := fun f => by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc]
            · intro j; simp [Fin.snoc, Fin.init] }
      calc ∑ z : I,
            (∑ x : Fin steps → I,
              ∏ t : Fin (steps + 1),
                M ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
                  (if h0 : t.val = 0 then a else x ⟨t.val - 1, by omega⟩)
                  (if hlast : t.val + 1 = steps + 1 then z else x ⟨t.val, by omega⟩)) *
            M ⟨(u.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩ z b
          = ∑ p : (Fin steps → I) × I,
              (∏ t : Fin (steps + 1),
                M ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
                  (if h0 : t.val = 0 then a else p.1 ⟨t.val - 1, by omega⟩)
                  (if hlast : t.val + 1 = steps + 1 then p.2 else p.1 ⟨t.val, by omega⟩)) *
              M ⟨(u.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩ p.2 b := by
                rw [Fintype.sum_prod_type_right]
                apply Finset.sum_congr rfl; intro z _
                rw [Finset.sum_mul]
        _ = ∑ x : Fin (steps + 1) → I,
              ∏ t : Fin (steps + 2),
                M ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
                  (if h0 : t.val = 0 then a else x ⟨t.val - 1, by omega⟩)
                  (if hlast : t.val + 1 = steps + 2 then b else x ⟨t.val, by omega⟩) := by
                rw [← Equiv.sum_comp e]
                apply Finset.sum_congr rfl; rintro ⟨g, z⟩ _
                conv_rhs => rw [Fin.prod_univ_castSucc]
                congr 1
                · apply Finset.prod_congr rfl; intro t _
                  have ht_ne : t.val + 1 ≠ steps + 2 := by omega
                  simp only [Fin.val_castSucc, ht_ne, ↓reduceDIte]
                  congr 1
                  · by_cases h0 : t.val = 0
                    · simp [h0]
                    · simp only [h0, ↓reduceDIte, e, Equiv.coe_fn_mk]
                      have hlt : t.val - 1 < steps := by omega
                      have hidx : (⟨t.val - 1, by omega⟩ : Fin (steps + 1)) = (⟨t.val - 1, hlt⟩ : Fin steps).castSucc := rfl
                      rw [hidx, Fin.snoc_castSucc]
                  · by_cases hlast : t.val + 1 = steps + 1
                    · simp only [hlast, ↓reduceDIte, e, Equiv.coe_fn_mk]
                      have hidx : (⟨t.val, by omega⟩ : Fin (steps + 1)) = Fin.last steps :=
                        Fin.ext (by simp [Fin.last]; omega)
                      rw [hidx, Fin.snoc_last]
                    · simp only [hlast, ↓reduceDIte, e, Equiv.coe_fn_mk]
                      have hlt : t.val < steps := by omega
                      have hidx : (⟨t.val, by omega⟩ : Fin (steps + 1)) = (⟨t.val, hlt⟩ : Fin steps).castSucc := rfl
                      rw [hidx, Fin.snoc_castSucc]
                · simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, e, Equiv.coe_fn_mk]
                  refine congrArg (fun c => M ⟨(u.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩ c b) ?_
                  have hidx : (⟨steps + 1 - 1, by omega⟩ : Fin (steps + 1)) = Fin.last steps :=
                    Fin.ext (by simp [Fin.last])
                  rw [hidx, Fin.snoc_last]

private lemma cast_eq_of_inj {α β : Type} {P : α → Type} {f : β → α}
    (hf : Function.Injective f) (y : ∀ t, P (f t)) {s t : β} (h : f s = f t) :
    cast (congrArg P h) (y s) = y t := by
  cases hf h
  exact cast_eq _ _

/-- Helper: general `QXY` evaluation of ANY `SignedDAGModel (cycleDAG L)` (uniformly covering
both `sqCycleToSignedDAG` and arbitrary `CausalModel`s padded to `Fin d`!). -/
private lemma cycleModel_QXY_arc_eq_prod {L : ℕ} (hL : 2 ≤ L)
    {D : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) D)
    {I : Type} [Fintype I] [DecidableEq I]
    (emb : ∀ r : Fin L, D.Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩ ↪ I)
    (M : Fin L → Matrix I I ℝ)
    (hM_zero : ∀ r a b, (a ∉ Set.range (emb r) ∨
        b ∉ Set.range (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) → M r a b = 0)
    (xL : D.Dom (cycleSink L))
    (hM_mid : ∀ (r : Fin L) (hr : r.val + 1 < L) (o : ObsAssign D),
      M r (emb r (o ⟨r.val, Nat.lt_succ_of_lt r.2⟩))
          (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
            (o ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
        T.f ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ o)
    (hM_close : ∀ (o : ObsAssign D), o (cycleSink L) = xL →
      M ⟨L - 1, by omega⟩ (emb ⟨L - 1, by omega⟩ (o ⟨L - 1, by omega⟩))
          (emb ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩
            (o ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
        T.f ⟨0, by omega⟩ o * T.f (cycleSink L) o)
    (u v : Fin L) (huv : u ≠ v) (o : ObsAssign D) (hoL : o (cycleSink L) = xL) :
    (if u.val < v.val then
      T.QXY (cycleArcQuery L u v).1 (cycleArcQuery L u v).2 o
    else if v.val = 0 then
      T.f ⟨0, by omega⟩ o * T.QXY (cycleArcQuery L u v).1 (cycleArcQuery L u v).2 o
    else
      T.QXY (cycleArcQuery L u v).1 (cycleArcQuery L u v).2 o) =
    sqCycleProd (by omega : 1 ≤ L) M u (arcLen L u v)
      (emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩))
      (emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩)) := by
  have hsteps_pos : 1 ≤ arcLen L u v := by
    unfold arcLen
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    split_ifs <;> omega
  have hsteps_lt : arcLen L u v < L := by
    unfold arcLen
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    split_ifs <;> omega
  rw [sqCycleProd_eq_sum_chain (by omega : 1 ≤ L) M u (arcLen L u v) _ _ hsteps_pos]
  -- Define the `steps - 1` interior cycle vertices `intV t = (u + t + 1) % L` (`t : Fin (steps - 1)`).
  let steps := arcLen L u v
  let intIdx : Fin (steps - 1) → Fin L := fun t => ⟨(u.val + t.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let intVert : Fin (steps - 1) → Fin (L + 1) := fun t => ⟨(intIdx t).val, Nat.lt_succ_of_lt (intIdx t).2⟩
  have hint_inj : Function.Injective intVert := by
    intro t₁ t₂ hEq
    have hval : (u.val + t₁.val + 1) % L = (u.val + t₂.val + 1) % L := congrArg Fin.val hEq
    have hlt1 : t₁.val < L := by omega
    have hlt2 : t₂.val < L := by omega
    -- Since `|t₁ - t₂| < steps - 1 < L`, equal mod `L` implies `t₁ = t₂`!
    ext
    have hmod : ∀ a b : ℕ, a < L → b < L → (u.val + a + 1) % L = (u.val + b + 1) % L → a = b := by
      intro a b ha hb hm
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have hdiff : (u.val + b + 1) - (u.val + a + 1) = b - a := by omega
        have hdvd : L ∣ (b - a) := by
          have := (Nat.modEq_iff_dvd' (by omega : u.val + a + 1 ≤ u.val + b + 1)).mp hm
          rwa [hdiff] at this
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdiff : (u.val + a + 1) - (u.val + b + 1) = a - b := by omega
        have hdvd : L ∣ (a - b) := by
          have := (Nat.modEq_iff_dvd' (by omega : u.val + b + 1 ≤ u.val + a + 1)).mp hm.symm
          rwa [hdiff] at this
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    exact hmod t₁.val t₂.val hlt1 hlt2 hval
  -- Helper: every `x : Fin (steps - 1) → I` outside the product of `Set.range (emb (intIdx t))` contributes `0`!
  -- Biject the nonzero `x` with `o' ∈ Finset.univ.filter (AgreeOn (X ∪ Y) · o)`!
  let XY : Finset (Fin (L + 1)) := (cycleArcQuery L u v).1 ∪ (cycleArcQuery L u v).2
  have hmem_int : ∀ w : Fin (L + 1), w ∉ XY ↔ ∃ t : Fin (steps - 1), intVert t = w := by
    intro w
    have hnot : w ∉ XY ↔ w ∈ cycleArcP L u v ∧ w ∉ cycleArcX L u v := by
      simp only [XY, cycleArcQuery, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
        not_or, not_not, and_comm]
    rw [hnot]
    by_cases hlt : u.val < v.val
    · have hst : steps = v.val - u.val := by simp [steps, arcLen, hlt]
      simp only [cycleArcP, cycleArcX, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, hne⟩
        have hwv : w.val < v.val := Nat.lt_of_le_of_ne h2 (fun h => hne (Fin.ext h))
        refine ⟨⟨w.val - u.val - 1, by omega⟩, Fin.ext ?_⟩
        dsimp only [intVert, intIdx]
        rw [show u.val + (w.val - u.val - 1) + 1 = w.val by omega, Nat.mod_eq_of_lt (by omega)]
      · rintro ⟨t, rfl⟩
        have hmod : (u.val + t.val + 1) % L = u.val + t.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨⟨by dsimp only [intVert, intIdx]; omega, by dsimp only [intVert, intIdx]; omega⟩,
          fun h => by have hv := congrArg Fin.val h; dsimp only [intVert, intIdx] at hv; omega⟩
    · by_cases hv0 : v.val = 0
      · have hst : steps = L - u.val := by simp [steps, arcLen, hv0]
        simp only [cycleArcP, cycleArcX, hlt, ↓reduceIte]
        simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton, cycleSink]
        constructor
        · rintro ⟨h1, hne⟩
          have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hne (Fin.ext h))
          refine ⟨⟨w.val - u.val - 1, by omega⟩, Fin.ext ?_⟩
          dsimp only [intVert, intIdx]
          rw [show u.val + (w.val - u.val - 1) + 1 = w.val by omega, Nat.mod_eq_of_lt hwL]
        · rintro ⟨t, rfl⟩
          have hmod : (u.val + t.val + 1) % L = u.val + t.val + 1 := Nat.mod_eq_of_lt (by omega)
          refine ⟨by dsimp only [intVert, intIdx]; omega,
            fun h => by have hv := congrArg Fin.val h; dsimp only [intVert, intIdx] at hv; omega⟩
      · have hst : steps = L - u.val + v.val := by simp [steps, arcLen, hlt]
        have hvu : v.val < u.val := by
          have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          omega
        simp only [cycleArcP, cycleArcX, hlt, ↓reduceIte]
        simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, cycleSink, not_or]
        constructor
        · rintro ⟨h1 | h2, hnev, hneL⟩
          · have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hneL (Fin.ext h))
            refine ⟨⟨w.val - u.val - 1, by omega⟩, Fin.ext ?_⟩
            dsimp only [intVert, intIdx]
            rw [show u.val + (w.val - u.val - 1) + 1 = w.val by omega, Nat.mod_eq_of_lt hwL]
          · have hwv : w.val < v.val := Nat.lt_of_le_of_ne h2 (fun h => hnev (Fin.ext h))
            refine ⟨⟨L - u.val + w.val - 1, by omega⟩, Fin.ext ?_⟩
            dsimp only [intVert, intIdx]
            rw [show u.val + (L - u.val + w.val - 1) + 1 = w.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rintro ⟨t, rfl⟩
          by_cases hwrap : u.val + t.val + 1 < L
          · have hmod : (u.val + t.val + 1) % L = u.val + t.val + 1 := Nat.mod_eq_of_lt hwrap
            refine ⟨Or.inl (by dsimp only [intVert, intIdx]; omega),
              fun h => by have hv := congrArg Fin.val h; dsimp only [intVert, intIdx] at hv; omega,
              fun h => by have hv := congrArg Fin.val h; dsimp only [intVert, intIdx] at hv; omega⟩
          · have hmod : (u.val + t.val + 1) % L = u.val + t.val + 1 - L := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            refine ⟨Or.inr (by dsimp only [intVert, intIdx]; omega),
              fun h => by have hv := congrArg Fin.val h; dsimp only [intVert, intIdx] at hv; omega,
              fun h => by have hv := congrArg Fin.val h; dsimp only [intVert, intIdx] at hv; omega⟩
  -- Restrict RHS sum to tuples `x` in the image of `toI : (∀ t, D.Dom (intVert t)) → (Fin (steps - 1) → I)`.
  let domTuple := ∀ t : Fin (steps - 1), D.Dom (intVert t)
  let toI : domTuple → (Fin (steps - 1) → I) := fun y t => emb (intIdx t) (y t)
  have htoI_inj : Function.Injective toI := by
    intro y₁ y₂ hEq
    funext t
    exact (emb (intIdx t)).injective (congrFun hEq t)
  have hrhs_restrict :
      (∑ x : Fin (steps - 1) → I,
        ∏ t : Fin steps,
          M ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
            (if h0 : t.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else x ⟨t.val - 1, by omega⟩)
            (if hlast : t.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else x ⟨t.val, by omega⟩)) =
      ∑ y : domTuple,
        ∏ t : Fin steps,
          M ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
            (if h0 : t.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else toI y ⟨t.val - 1, by omega⟩)
            (if hlast : t.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else toI y ⟨t.val, by omega⟩) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image toI))]
    · rw [Finset.sum_image (fun y₁ _ y₂ _ h => htoI_inj h)]
    · intro x _ hxnot
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hxnot
      have hex : ∃ t₀ : Fin (steps - 1), x t₀ ∉ Set.range (emb (intIdx t₀)) := by
        by_contra hall
        push Not at hall
        let y : domTuple := fun t => Classical.choose (hall t)
        have hy : toI y = x := by
          funext t; exact Classical.choose_spec (hall t)
        exact hxnot y hy
      obtain ⟨t₀, ht₀⟩ := hex
      apply Finset.prod_eq_zero (i := (⟨t₀.val, by omega⟩ : Fin steps)) (Finset.mem_univ _)
      have hnotlast : t₀.val + 1 ≠ steps := by omega
      simp only [hnotlast, ↓reduceDIte]
      apply hM_zero
      right
      have hidx_eq : (⟨((u.val + t₀.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = intIdx t₀ := by
        ext; dsimp only [intIdx]; rw [Nat.mod_add_mod]
      have hrc : ∀ {r₁ r₂ : Fin L}, r₁ = r₂ → Set.range (emb r₁) = Set.range (emb r₂) := by
        rintro r _ rfl; rfl
      rw [hrc hidx_eq]; exact ht₀
  rw [hrhs_restrict]
  -- Biject `y : domTuple` with `o' ∈ Finset.univ.filter (AgreeOn XY · o)`!
  let toAssign : domTuple → ObsAssign D := fun y w =>
    if hw : w ∈ XY then o w
    else
      let t : Fin (steps - 1) := Classical.choose ((hmem_int w).mp hw)
      cast (congrArg D.Dom (Classical.choose_spec ((hmem_int w).mp hw))) (y t)
  have htoAssign_agree : ∀ y, AgreeOn XY (toAssign y) o := by
    intro y w hw; simp [toAssign, hw]
  have htoAssign_int : ∀ y (t : Fin (steps - 1)), toAssign y (intVert t) = y t := by
    intro y t
    have hnot : intVert t ∉ XY := (hmem_int (intVert t)).mpr ⟨t, rfl⟩
    simp only [toAssign, hnot, ↓reduceDIte]
    exact cast_eq_of_inj hint_inj y (Classical.choose_spec ((hmem_int (intVert t)).mp hnot))
  have htoAssign_inj : Function.Injective toAssign := by
    intro y₁ y₂ hEq
    funext t
    have h := congrFun hEq (intVert t)
    rwa [htoAssign_int, htoAssign_int] at h
  have htoAssign_surj : ∀ o' : ObsAssign D, AgreeOn XY o' o → ∃ y : domTuple, toAssign y = o' := by
    intro o' hag
    refine ⟨fun t => o' (intVert t), ?_⟩
    funext w
    by_cases hw : w ∈ XY
    · simp only [toAssign, hw, ↓reduceDIte]; exact (hag w hw).symm
    · obtain ⟨t, rfl⟩ := (hmem_int w).mp hw
      exact htoAssign_int (fun s => o' (intVert s)) t
  -- Dependent transport helpers eliminating all `cast` boilerplate!
  have hemb_congr : ∀ {r₁ r₂ : Fin L} (_ : r₁ = r₂) (o' : ObsAssign D),
      emb r₁ (o' ⟨r₁.val, Nat.lt_succ_of_lt r₁.2⟩) =
      emb r₂ (o' ⟨r₂.val, Nat.lt_succ_of_lt r₂.2⟩) := by
    rintro r _ rfl _; rfl
  have hM_congr : ∀ {r₁ r₂ s₁ s₂ : Fin L} (_ : r₁ = r₂) (_ : s₁ = s₂) (o' : ObsAssign D),
      M r₁ (emb r₁ (o' ⟨r₁.val, Nat.lt_succ_of_lt r₁.2⟩))
           (emb s₁ (o' ⟨s₁.val, Nat.lt_succ_of_lt s₁.2⟩)) =
      M r₂ (emb r₂ (o' ⟨r₂.val, Nat.lt_succ_of_lt r₂.2⟩))
           (emb s₂ (o' ⟨s₂.val, Nat.lt_succ_of_lt s₂.2⟩)) := by
    rintro r _ s _ rfl rfl _; rfl
  -- Unfold `QXY` and match the sums term-by-term over `y : domTuple`!
  have hPP : Finset.univ \ (cycleArcQuery L u v).2 = cycleArcP L u v := by
    simp only [cycleArcQuery]; ext w; simp
  have hLHS_sum : ∀ (c : ℝ),
      c * T.QXY (cycleArcQuery L u v).1 (cycleArcQuery L u v).2 o =
        ∑ y : domTuple, c * ∏ w ∈ cycleArcP L u v, T.f w (toAssign y) := by
    intro c
    unfold SignedDAGModel.QXY
    rw [hPP, Finset.mul_sum]
    symm
    apply Finset.sum_nbij toAssign
    · intro y _; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoAssign_agree y⟩)
    · intro y₁ _ y₂ _ h; exact htoAssign_inj h
    · intro o' ho'
      obtain ⟨y, hy⟩ := htoAssign_surj o' (Finset.mem_filter.mp (Finset.mem_coe.mp ho')).2
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_univ _), hy⟩
    · intro y _; rfl
  -- Helper: evaluate `toAssign y` at vertex `(u + r) % L` for `r ≤ steps`!
  have hval_at : ∀ (y : domTuple) (r : ℕ) (hr : r ≤ steps),
      (if h0 : r = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩)
       else if hlast : r = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩)
       else toI y ⟨r - 1, by omega⟩) =
      emb ⟨(u.val + r) % L, Nat.mod_lt _ (by omega)⟩
        (toAssign y ⟨(u.val + r) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
    intro y r hr
    by_cases h0 : r = 0
    · subst h0; simp only [↓reduceDIte]
      have hu_eq : (⟨(u.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = u :=
        Fin.ext (by simp [Nat.mod_eq_of_lt u.2])
      have hu_XY : (⟨u.val, Nat.lt_succ_of_lt u.2⟩ : Fin (L + 1)) ∈ XY := by
        by_contra hnot
        obtain ⟨t, ht⟩ := (hmem_int _).mp hnot
        have hval : (u.val + t.val + 1) % L = u.val := congrArg Fin.val ht
        have hdvd : L ∣ (t.val + 1) := by
          have := (Nat.modEq_iff_dvd' (by omega : u.val ≤ u.val + t.val + 1)).mp
            ((Nat.mod_eq_of_lt u.2).trans hval.symm)
          rwa [show u.val + t.val + 1 - u.val = t.val + 1 by omega] at this
        have := Nat.le_of_dvd (by omega) hdvd; omega
      rw [← htoAssign_agree y ⟨u.val, Nat.lt_succ_of_lt u.2⟩ hu_XY]
      exact (hemb_congr hu_eq (toAssign y)).symm
    · by_cases hlast : r = steps
      · subst hlast; simp only [h0, ↓reduceDIte]
        have hv_eq : (⟨(u.val + steps) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = v := by
          ext; dsimp only [steps, arcLen]
          split_ifs with hlt
          · rw [Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_eq_of_lt v.2]
          · rw [show u.val + (L - u.val + v.val) = v.val + L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt v.2]
        have hv_XY : (⟨v.val, Nat.lt_succ_of_lt v.2⟩ : Fin (L + 1)) ∈ XY := by
          by_contra hnot
          obtain ⟨t, ht⟩ := (hmem_int _).mp hnot
          have hval : (u.val + t.val + 1) % L = v.val := congrArg Fin.val ht
          have hmod_st : (u.val + steps) % L = v.val := congrArg Fin.val hv_eq
          have hm : (u.val + t.val + 1) % L = (u.val + steps) % L := hval.trans hmod_st.symm
          have hdvd : L ∣ (steps - (t.val + 1)) := by
            have := (Nat.modEq_iff_dvd' (by omega : u.val + t.val + 1 ≤ u.val + steps)).mp hm
            rwa [show u.val + steps - (u.val + t.val + 1) = steps - (t.val + 1) by omega] at this
          have := Nat.le_of_dvd (by omega) hdvd; omega
        rw [← htoAssign_agree y ⟨v.val, Nat.lt_succ_of_lt v.2⟩ hv_XY]
        exact (hemb_congr hv_eq (toAssign y)).symm
      · simp only [h0, hlast, ↓reduceDIte, toI]
        let t : Fin (steps - 1) := ⟨r - 1, by omega⟩
        have hidx : (⟨(u.val + r) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = intIdx t := by
          ext; dsimp only [intIdx, t]; rw [show u.val + (r - 1) + 1 = u.val + r by omega]
        rw [← htoAssign_int y t]
        exact (hemb_congr hidx (toAssign y)).symm
  -- Also `toAssign y (cycleSink L) = xL` always (since `cycleSink L ∈ XY` in all 3 cases!).
  have hsink_XY : cycleSink L ∈ XY := by
    by_contra hnot
    obtain ⟨t, ht⟩ := (hmem_int (cycleSink L)).mp hnot
    have hval := congrArg Fin.val ht
    dsimp only [intVert, cycleSink] at hval
    have := (intIdx t).2; omega
  have hsink_val : ∀ y, toAssign y (cycleSink L) = xL := fun y =>
    (htoAssign_agree y (cycleSink L) hsink_XY).trans hoL
  -- Now compare the product over `cycleArcP L u v` vs the product over `t : Fin steps` in the 3 cases!
  by_cases hlt : u.val < v.val
  · simp only [hlt, ↓reduceIte]
    have h1 := hLHS_sum 1; rw [one_mul] at h1; simp only [one_mul] at h1
    rw [h1]
    apply Finset.sum_congr rfl; intro y _
    have hst : steps = v.val - u.val := by simp [steps, arcLen, hlt]
    let toStep1 : Fin (L + 1) → Fin steps := fun w =>
      if h : w.val - u.val - 1 < steps then ⟨w.val - u.val - 1, h⟩ else ⟨0, by omega⟩
    apply Finset.prod_nbij toStep1
    · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [Finset.mem_coe, cycleArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and] at hw₁ hw₂
      have hv := congrArg Fin.val hEq
      simp only [toStep1, show w₁.val - u.val - 1 < steps by omega,
        show w₂.val - u.val - 1 < steps by omega, ↓reduceDIte] at hv
      ext; omega
    · intro t _
      let w : Fin (L + 1) := ⟨u.val + t.val + 1, by omega⟩
      refine ⟨w, Finset.mem_coe.mpr ?_, Fin.ext ?_⟩
      · simp only [cycleArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, w]
        omega
      · dsimp only [toStep1, w]
        have hltw : u.val + t.val + 1 - u.val - 1 < steps := by omega
        simp only [hltw, ↓reduceDIte]; omega
    · intro w hw
      simp only [cycleArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hltw : w.val - u.val - 1 < steps := by omega
      have hstep_val : (toStep1 w).val = w.val - u.val - 1 := by simp [toStep1, hltw]
      set t : Fin steps := toStep1 w
      have hcur := hval_at y t.val (by omega)
      have hnxt := hval_at y (t.val + 1) (by omega)
      have hcur' : (if h0 : t.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else toI y ⟨t.val - 1, by omega⟩) =
          emb ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
            (toAssign y ⟨(u.val + t.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
        have htne : t.val ≠ steps := by omega
        by_cases h0 : t.val = 0
        · simpa only [h0, ↓reduceDIte] using hcur
        · simpa only [h0, htne, ↓reduceDIte] using hcur
      have hnxt' : (if hlast : t.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else toI y ⟨t.val, by omega⟩) =
          emb ⟨(u.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
            (toAssign y ⟨(u.val + (t.val + 1)) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
        have ht1ne : t.val + 1 ≠ 0 := by omega
        simpa only [ht1ne, ↓reduceDIte, Nat.add_sub_cancel] using hnxt
      rw [hcur', hnxt']
      let r : Fin L := ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      have hrval : r.val = u.val + t.val := Nat.mod_eq_of_lt (by omega)
      have hr1 : r.val + 1 < L := by omega
      have hw_eq : (⟨r.val + 1, Nat.lt_succ_of_lt hr1⟩ : Fin (L + 1)) = w := Fin.ext (by dsimp; omega)
      rw [← hw_eq, ← hM_mid r hr1 (toAssign y)]
      exact hM_congr rfl (Fin.ext (by dsimp only [r]; rw [Nat.mod_add_mod, Nat.add_assoc])) (toAssign y)
  · by_cases hv0 : v.val = 0
    · simp only [hlt, ↓reduceIte]; simp only [hv0, ↓reduceIte]
      have hst : steps = L - u.val := by simp [steps, arcLen, hv0]
      rw [hLHS_sum (T.f ⟨0, by omega⟩ o)]
      apply Finset.sum_congr rfl; intro y _
      -- Note `0 ∈ XY` (since `0 ∉ cycleArcP L u v` in Case 2!), so `T.f 0 o = T.f 0 (toAssign y)`!
      have h0_XY : (⟨0, by omega⟩ : Fin (L + 1)) ∈ XY := by
        by_contra hnot
        have hm := (hmem_int ⟨0, by omega⟩).mp hnot
        rcases hm with ⟨t, ht⟩
        have hv := congrArg Fin.val ht; dsimp only [intVert, intIdx] at hv
        have hsm : u.val + t.val + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hsm] at hv; omega
      have hf0 : T.f ⟨0, by omega⟩ o = T.f ⟨0, by omega⟩ (toAssign y) :=
        T.f_local ⟨0, by omega⟩ o (toAssign y) (htoAssign_agree y _ h0_XY).symm
          (fun w hdir => by dsimp only [cycleDAG] at hdir; rcases hdir with h1 | ⟨_, h2⟩ <;> (dsimp at *; omega))
      rw [hf0]
      -- Split off `cycleSink L` from `cycleArcP L u v` and `⟨steps - 1, _⟩` from `Fin steps`!
      have hsink_mem : cycleSink L ∈ cycleArcP L u v := by
        simp only [cycleArcP, hlt, ↓reduceIte]
        simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink]
        exact u.2
      rw [← Finset.mul_prod_erase _ _ hsink_mem, ← mul_assoc, mul_comm (T.f ⟨0, by omega⟩ (toAssign y)) (T.f (cycleSink L) (toAssign y)),
          mul_comm (T.f (cycleSink L) (toAssign y) * T.f ⟨0, by omega⟩ (toAssign y))]
      have hlast_idx : (⟨steps - 1, by omega⟩ : Fin steps) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ hlast_idx, mul_comm (M _ _ _)]
      congr 1
      · -- Middle factors `u + 1 .. L - 1` match `t = 0 .. steps - 2`!
        let toStep2 : Fin (L + 1) → Fin steps := fun w =>
          if h : w.val - u.val - 1 < steps then ⟨w.val - u.val - 1, h⟩ else ⟨0, by omega⟩
        apply Finset.prod_nbij toStep2
        · intro w hw
          simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte] at hw
          simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hw
          have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hw.1 (Fin.ext h))
          apply Finset.mem_coe.mpr
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hEq; have hv := congrArg Fin.val hEq
          simp only [toStep2, show w.val - u.val - 1 < steps by omega, ↓reduceDIte] at hv
          omega
        · intro w₁ hw₁ w₂ hw₂ hEq
          simp only [Finset.mem_coe, Finset.mem_erase, cycleArcP, hlt, ↓reduceIte] at hw₁ hw₂
          simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hw₁ hw₂
          have hw₁L : w₁.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w₁.2) (fun h => hw₁.1 (Fin.ext h))
          have hw₂L : w₂.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w₂.2) (fun h => hw₂.1 (Fin.ext h))
          have hv := congrArg Fin.val hEq
          simp only [toStep2, show w₁.val - u.val - 1 < steps by omega,
            show w₂.val - u.val - 1 < steps by omega, ↓reduceDIte] at hv
          ext; omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at ht
          have htlt : t.val < steps - 1 := by
            have hne : t.val ≠ steps - 1 := fun h => ht (Fin.ext h)
            omega
          let w : Fin (L + 1) := ⟨u.val + t.val + 1, by omega⟩
          refine ⟨w, Finset.mem_coe.mpr ?_, Fin.ext ?_⟩
          · simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte]
            simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink, w]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
          · dsimp only [toStep2, w]
            have hltw : u.val + t.val + 1 - u.val - 1 < steps := by omega
            simp only [hltw, ↓reduceDIte]; omega
        · intro w hw
          simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte] at hw
          simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hw
          have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hw.1 (Fin.ext h))
          have hltw : w.val - u.val - 1 < steps := by omega
          have hstep_val : (toStep2 w).val = w.val - u.val - 1 := by simp [toStep2, hltw]
          set t : Fin steps := toStep2 w
          have hcur := hval_at y t.val (by omega)
          have hnxt := hval_at y (t.val + 1) (by omega)
          have hcur' : (if h0 : t.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else toI y ⟨t.val - 1, by omega⟩) =
              emb ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
                (toAssign y ⟨(u.val + t.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
            have htne : t.val ≠ steps := by omega
            by_cases h0 : t.val = 0
            · simpa only [h0, ↓reduceDIte] using hcur
            · simpa only [h0, htne, ↓reduceDIte] using hcur
          have hnxt' : (if hlast : t.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else toI y ⟨t.val, by omega⟩) =
              emb ⟨(u.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
                (toAssign y ⟨(u.val + (t.val + 1)) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
            have ht1ne : t.val + 1 ≠ 0 := by omega
            simpa only [ht1ne, ↓reduceDIte, Nat.add_sub_cancel] using hnxt
          rw [hcur', hnxt']
          let r : Fin L := ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
          have hrval : r.val = u.val + t.val := Nat.mod_eq_of_lt (by omega)
          have hr1 : r.val + 1 < L := by omega
          have hw_eq : (⟨r.val + 1, Nat.lt_succ_of_lt hr1⟩ : Fin (L + 1)) = w := Fin.ext (by dsimp; omega)
          rw [← hw_eq, ← hM_mid r hr1 (toAssign y)]
          exact hM_congr rfl (Fin.ext (by dsimp only [r]; rw [Nat.mod_add_mod, Nat.add_assoc])) (toAssign y)
      · -- Closing factor `t = steps - 1` matches `T.f 0 * T.f L`!
        set t : Fin steps := ⟨steps - 1, by omega⟩
        have hcur := hval_at y t.val (by omega)
        have hnxt := hval_at y (t.val + 1) (by omega)
        have hcur' : (if h0 : t.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else toI y ⟨t.val - 1, by omega⟩) =
            emb ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
              (toAssign y ⟨(u.val + t.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
          have htne : t.val ≠ steps := by omega
          by_cases h0 : t.val = 0
          · simpa only [h0, ↓reduceDIte] using hcur
          · simpa only [h0, htne, ↓reduceDIte] using hcur
        have hnxt' : (if hlast : t.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else toI y ⟨t.val, by omega⟩) =
            emb ⟨(u.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
              (toAssign y ⟨(u.val + (t.val + 1)) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
          have ht1ne : t.val + 1 ≠ 0 := by omega
          simpa only [ht1ne, ↓reduceDIte, Nat.add_sub_cancel] using hnxt
        rw [hcur', hnxt', mul_comm, ← hM_close (toAssign y) (hsink_val y)]
        have hr_eq : (⟨L - 1, by omega⟩ : Fin L) = ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp [t]; rw [show u.val + (steps - 1) = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h0_eq : (⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(u.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp [t]; rw [show u.val + (steps - 1 + 1) = L by omega,
            Nat.sub_add_cancel (by omega : 1 ≤ L)]
        exact hM_congr hr_eq h0_eq (toAssign y)
    · -- Case 3: `0 < v < u`, `P = {u+1..L} ∪ {0..v}` (contains BOTH `0` and `L`!).
      simp only [hlt, ↓reduceIte]; simp only [hv0, ↓reduceIte]
      have h1 := hLHS_sum 1; rw [one_mul] at h1; simp only [one_mul] at h1
      rw [h1]
      have hvu : v.val < u.val := by
        have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
        omega
      have hst : steps = L - u.val + v.val := by simp [steps, arcLen, hlt]
      apply Finset.sum_congr rfl; intro y _
      -- Split off `0` and `L` from `cycleArcP L u v`, and `tc = L - 1 - u` from `Fin steps`!
      have h0_mem : (⟨0, by omega⟩ : Fin (L + 1)) ∈ cycleArcP L u v := by
        simp only [cycleArcP, hlt, ↓reduceIte]
        simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Nat.zero_le _)
      have hL_mem : cycleSink L ∈ (cycleArcP L u v).erase ⟨0, by omega⟩ := by
        simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte]
        simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl u.2⟩
      rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ hL_mem, ← mul_assoc]
      let tc : Fin steps := ⟨L - 1 - u.val, by omega⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ tc)]
      congr 1
      · -- Closing factor `tc` matches `T.f 0 * T.f L`!
        have hcur := hval_at y tc.val (by omega)
        have hnxt := hval_at y (tc.val + 1) (by omega)
        have hcur' : (if h0 : tc.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else toI y ⟨tc.val - 1, by omega⟩) =
            emb ⟨(u.val + tc.val) % L, Nat.mod_lt _ (by omega)⟩
              (toAssign y ⟨(u.val + tc.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
          have htne : tc.val ≠ steps := by omega
          by_cases h0 : tc.val = 0
          · simpa only [h0, ↓reduceDIte] using hcur
          · simpa only [h0, htne, ↓reduceDIte] using hcur
        have hnxt' : (if hlast : tc.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else toI y ⟨tc.val, by omega⟩) =
            emb ⟨(u.val + (tc.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
              (toAssign y ⟨(u.val + (tc.val + 1)) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
          have ht1ne : tc.val + 1 ≠ 0 := by omega
          simpa only [ht1ne, ↓reduceDIte, Nat.add_sub_cancel] using hnxt
        rw [hcur', hnxt', ← hM_close (toAssign y) (hsink_val y)]
        have hr_eq : (⟨L - 1, by omega⟩ : Fin L) = ⟨(u.val + tc.val) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp [tc]; rw [show u.val + (L - 1 - u.val) = L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h0_eq : (⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(u.val + (tc.val + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp [tc]; rw [show u.val + (L - 1 - u.val + 1) = L by omega,
            Nat.sub_add_cancel (by omega : 1 ≤ L)]
        exact hM_congr hr_eq h0_eq (toAssign y)
      · -- Remaining vertices `((cycleArcP L u v).erase 0).erase L` biject with `Finset.univ.erase tc`!
        let toStep : Fin (L + 1) → Fin steps := fun w =>
          if hgt : u.val < w.val then
            if h1 : w.val - u.val - 1 < steps then ⟨w.val - u.val - 1, h1⟩ else ⟨0, by omega⟩
          else
            if h2 : L - u.val + w.val - 1 < steps then ⟨L - u.val + w.val - 1, h2⟩ else ⟨0, by omega⟩
        apply Finset.prod_nbij toStep
        · intro w hw
          simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte] at hw
          simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hw
          have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hw.1 (Fin.ext h))
          have hw0 : w.val ≠ 0 := fun h => hw.2.1 (Fin.ext h)
          apply Finset.mem_coe.mpr
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp only [toStep, tc] at hv
          rcases hw.2.2 with hhi | hlo
          · simp only [hhi, show w.val - u.val - 1 < steps by omega, ↓reduceDIte] at hv; omega
          · have hnot : ¬ (u.val < w.val) := by omega
            simp only [hnot, show L - u.val + w.val - 1 < steps by omega, ↓reduceDIte] at hv; omega
        · intro w₁ hw₁ w₂ hw₂ hEq
          simp only [Finset.mem_coe, Finset.mem_erase, cycleArcP, hlt, ↓reduceIte] at hw₁ hw₂
          simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hw₁ hw₂
          have hw₁L : w₁.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w₁.2) (fun h => hw₁.1 (Fin.ext h))
          have hw₂L : w₂.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w₂.2) (fun h => hw₂.1 (Fin.ext h))
          have hw₁0 : w₁.val ≠ 0 := fun h => hw₁.2.1 (Fin.ext h)
          have hw₂0 : w₂.val ≠ 0 := fun h => hw₂.2.1 (Fin.ext h)
          have hv := congrArg Fin.val hEq; dsimp only [toStep] at hv
          ext
          rcases hw₁.2.2 with h1 | h1 <;> rcases hw₂.2.2 with h2 | h2
          · simp only [h1, h2, show w₁.val - u.val - 1 < steps by omega,
              show w₂.val - u.val - 1 < steps by omega, ↓reduceDIte] at hv; omega
          · have hn2 : ¬ (u.val < w₂.val) := by omega
            simp only [h1, hn2, show w₁.val - u.val - 1 < steps by omega,
              show L - u.val + w₂.val - 1 < steps by omega, ↓reduceDIte] at hv; omega
          · have hn1 : ¬ (u.val < w₁.val) := by omega
            simp only [hn1, h2, show L - u.val + w₁.val - 1 < steps by omega,
              show w₂.val - u.val - 1 < steps by omega, ↓reduceDIte] at hv; omega
          · have hn1 : ¬ (u.val < w₁.val) := by omega
            have hn2 : ¬ (u.val < w₂.val) := by omega
            simp only [hn1, hn2, show L - u.val + w₁.val - 1 < steps by omega,
              show L - u.val + w₂.val - 1 < steps by omega, ↓reduceDIte] at hv; omega
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at ht
          have htne : t.val ≠ L - 1 - u.val := fun h => ht (Fin.ext h)
          by_cases hpre : t.val < L - 1 - u.val
          · let w : Fin (L + 1) := ⟨u.val + t.val + 1, by omega⟩
            refine ⟨w, Finset.mem_coe.mpr ?_, Fin.ext ?_⟩
            · simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte]
              simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink, w]
              exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl (by omega)⟩
            · dsimp only [toStep, w]
              simp only [show u.val < u.val + t.val + 1 by omega,
                show u.val + t.val + 1 - u.val - 1 < steps by omega, ↓reduceDIte]; omega
          · let w : Fin (L + 1) := ⟨t.val + 1 - (L - u.val), by omega⟩
            refine ⟨w, Finset.mem_coe.mpr ?_, Fin.ext ?_⟩
            · simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte]
              simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink, w]
              exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (by omega)⟩
            · dsimp only [toStep, w]
              have hnot : ¬ (u.val < t.val + 1 - (L - u.val)) := by omega
              simp only [hnot, show L - u.val + (t.val + 1 - (L - u.val)) - 1 < steps by omega,
                ↓reduceDIte]; omega
        · intro w hw
          simp only [Finset.mem_erase, cycleArcP, hlt, ↓reduceIte] at hw
          simp only [hv0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink] at hw
          have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hw.1 (Fin.ext h))
          have hw0 : w.val ≠ 0 := fun h => hw.2.1 (Fin.ext h)
          set t : Fin steps := toStep w
          have hcur := hval_at y t.val (by omega)
          have hnxt := hval_at y (t.val + 1) (by omega)
          have hcur' : (if h0 : t.val = 0 then emb u (o ⟨u.val, Nat.lt_succ_of_lt u.2⟩) else toI y ⟨t.val - 1, by omega⟩) =
              emb ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
                (toAssign y ⟨(u.val + t.val) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
            have htne : t.val ≠ steps := by omega
            by_cases h0 : t.val = 0
            · simpa only [h0, ↓reduceDIte] using hcur
            · simpa only [h0, htne, ↓reduceDIte] using hcur
          have hnxt' : (if hlast : t.val + 1 = steps then emb v (o ⟨v.val, Nat.lt_succ_of_lt v.2⟩) else toI y ⟨t.val, by omega⟩) =
              emb ⟨(u.val + (t.val + 1)) % L, Nat.mod_lt _ (by omega)⟩
                (toAssign y ⟨(u.val + (t.val + 1)) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) := by
            have ht1ne : t.val + 1 ≠ 0 := by omega
            simpa only [ht1ne, ↓reduceDIte, Nat.add_sub_cancel] using hnxt
          rw [hcur', hnxt']
          let r : Fin L := ⟨(u.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
          have hrval : r.val = w.val - 1 := by
            dsimp only [r, t, toStep]
            rcases hw.2.2 with hhi | hlo
            · simp only [hhi, show w.val - u.val - 1 < steps by omega, ↓reduceDIte]
              rw [show u.val + (w.val - u.val - 1) = w.val - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            · have hnot : ¬ (u.val < w.val) := by omega
              simp only [hnot, show L - u.val + w.val - 1 < steps by omega, ↓reduceDIte]
              rw [show u.val + (L - u.val + w.val - 1) = (w.val - 1) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hr1 : r.val + 1 < L := by omega
          have hw_eq : (⟨r.val + 1, Nat.lt_succ_of_lt hr1⟩ : Fin (L + 1)) = w := Fin.ext (by dsimp; omega)
          rw [← hw_eq, ← hM_mid r hr1 (toAssign y)]
          exact hM_congr rfl (Fin.ext (by dsimp only [r]; rw [Nat.mod_add_mod, Nat.add_assoc])) (toAssign y)

/-- Helper: target `QXY {cycleSink L} ∅ o` equals the full cycle trace `(sqCycleProd M 0 L).trace`! -/
private lemma cycleModel_QXY_target_eq_trace {L : ℕ} (hL : 2 ≤ L)
    {D : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) D)
    {I : Type} [Fintype I] [DecidableEq I]
    (emb : ∀ r : Fin L, D.Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩ ↪ I)
    (M : Fin L → Matrix I I ℝ)
    (hM_zero : ∀ r a b, (a ∉ Set.range (emb r) ∨
        b ∉ Set.range (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) → M r a b = 0)
    (xL : D.Dom (cycleSink L))
    (hM_mid : ∀ (r : Fin L) (hr : r.val + 1 < L) (o : ObsAssign D),
      M r (emb r (o ⟨r.val, Nat.lt_succ_of_lt r.2⟩))
          (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
            (o ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
        T.f ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ o)
    (hM_close : ∀ (o : ObsAssign D), o (cycleSink L) = xL →
      M ⟨L - 1, by omega⟩ (emb ⟨L - 1, by omega⟩ (o ⟨L - 1, by omega⟩))
          (emb ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩
            (o ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
        T.f ⟨0, by omega⟩ o * T.f (cycleSink L) o)
    (o : ObsAssign D) (hoL : o (cycleSink L) = xL) :
    T.QXY {cycleSink L} ∅ o =
      (sqCycleProd (by omega : 1 ≤ L) M ⟨0, by omega⟩ L).trace := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hchain := fun a : I => sqCycleProd_eq_sum_chain (by omega : 1 ≤ L) M ⟨0, by omega⟩ L a a (by omega)
  simp_rw [hchain]
  -- Pair `(a, x)` into `full : Fin L → I` (`full 0 = a`, `full (t + 1) = x t`)!
  let eFull : (I × (Fin (L - 1) → I)) ≃ (Fin L → I) :=
    { toFun := fun p r => if h0 : r.val = 0 then p.1 else p.2 ⟨r.val - 1, by omega⟩
      invFun := fun f => (f ⟨0, by omega⟩, fun t => f ⟨t.val + 1, by omega⟩)
      left_inv := fun ⟨a, x⟩ => by
        ext
        · simp
        · simp
      right_inv := fun f => by
        ext r
        by_cases h0 : r.val = 0
        · simp only [h0, ↓reduceDIte]; congr 1; ext; exact h0.symm
        · simp only [h0, ↓reduceDIte]; congr 1; ext; dsimp; omega }
  have hsum_full :
      (∑ a : I, ∑ x : Fin (L - 1) → I,
        ∏ t : Fin L,
          M ⟨(0 + t.val) % L, Nat.mod_lt _ (by omega)⟩
            (if h0 : t.val = 0 then a else x ⟨t.val - 1, by omega⟩)
            (if hlast : t.val + 1 = L then a else x ⟨t.val, by omega⟩)) =
      ∑ f : Fin L → I,
        ∏ t : Fin L, M t (f t) (f ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eFull]
    apply Finset.sum_congr rfl; rintro ⟨a, x⟩ _
    apply Finset.prod_congr rfl; intro t _
    have ht_mod : (⟨(0 + t.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = t :=
      Fin.ext (by simp [Nat.mod_eq_of_lt t.2])
    rw [ht_mod]
    refine congrArg₂ (M t) ?_ ?_
    · by_cases h0 : t.val = 0 <;> simp [eFull, h0]
    · by_cases hlast : t.val + 1 = L
      · simp [eFull, hlast]
      · have hlt : t.val + 1 < L := by omega
        have hm : (t.val + 1) % L = t.val + 1 := Nat.mod_eq_of_lt hlt
        have hne : (t.val + 1) % L ≠ 0 := by omega
        simp only [hlast, ↓reduceDIte, eFull, Equiv.coe_fn_mk, hne]
        congr 1; ext; dsimp; omega
  rw [hsum_full]
  -- Restrict `f : Fin L → I` to the embedded image of `S := filter (AgreeOn {cycleSink L} · o)`!
  let toF : ObsAssign D → (Fin L → I) := fun o' r => emb r (o' ⟨r.val, Nat.lt_succ_of_lt r.2⟩)
  let S : Finset (ObsAssign D) := Finset.univ.filter (fun o' => AgreeOn {cycleSink L} o' o)
  have htoF_injOn : Set.InjOn toF S := by
    intro o₁ ho₁ o₂ ho₂ hEq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ho₁)).2 (cycleSink L) (Finset.mem_singleton_self _)
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ho₂)).2 (cycleSink L) (Finset.mem_singleton_self _)
    funext w
    by_cases hwL : w.val < L
    · have h := (emb ⟨w.val, hwL⟩).injective (congrFun hEq ⟨w.val, hwL⟩)
      exact h
    · have hw_eq : w = cycleSink L := Fin.ext (by dsimp [cycleSink]; omega)
      subst hw_eq; exact h1.trans h2.symm
  have hS_restrict :
      (∑ f : Fin L → I,
        ∏ t : Fin L, M t (f t) (f ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) =
      ∑ o' ∈ S,
        ∏ t : Fin L, M t (toF o' t) (toF o' ⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
    rw [← Finset.sum_subset (Finset.subset_univ (S.image toF))]
    · rw [Finset.sum_image htoF_injOn]
    · intro f _ hfnot
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists] at hfnot
      have hex : ∃ r₀ : Fin L, f r₀ ∉ Set.range (emb r₀) := by
        by_contra hall
        push Not at hall
        let o' : ObsAssign D := fun w =>
          if hwL : w.val < L then
            Classical.choose (hall ⟨w.val, hwL⟩)
          else
            cast (congrArg D.Dom (Fin.ext (by dsimp [cycleSink]; omega))) (o (cycleSink L))
        have ho'_ag : AgreeOn {cycleSink L} o' o := by
          intro w hw
          have hw_eq : w = cycleSink L := Finset.mem_singleton.mp hw
          subst hw_eq
          simp only [o', cycleSink, lt_irrefl L, ↓reduceDIte]
          exact cast_eq _ _
        have ho'_f : toF o' = f := by
          funext r
          simp only [toF, o', r.2, ↓reduceDIte]
          exact Classical.choose_spec (hall r)
        exact hfnot o' ⟨ho'_ag, ho'_f⟩
      obtain ⟨r₀, hr₀⟩ := hex
      apply Finset.prod_eq_zero (i := r₀) (Finset.mem_univ _)
      exact hM_zero r₀ _ _ (Or.inl hr₀)
  rw [hS_restrict]
  unfold SignedDAGModel.QXY
  simp only [Finset.sdiff_empty, Finset.union_empty]
  apply Finset.sum_congr rfl; intro o' ho'
  have ho'L : o' (cycleSink L) = xL :=
    ((Finset.mem_filter.mp ho').2 (cycleSink L) (Finset.mem_singleton_self _)).trans hoL
  -- Split off `0` and `L` on LHS, and `⟨L - 1, _⟩` on RHS!
  have h0_mem : (⟨0, by omega⟩ : Fin (L + 1)) ∈ Finset.univ := Finset.mem_univ _
  have hL_mem : cycleSink L ∈ (Finset.univ : Finset (Fin (L + 1))).erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [cycleSink] at this; omega, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ hL_mem, ← mul_assoc]
  let rLast : Fin L := ⟨L - 1, by omega⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ rLast)]
  congr 1
  · exact (hM_close o' ho'L).symm
  · let toR : Fin (L + 1) → Fin L := fun w =>
      if h : w.val - 1 < L then ⟨w.val - 1, h⟩ else ⟨0, by omega⟩
    apply Finset.prod_nbij toR
    · intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, cycleSink] at hw
      have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hw.1 (Fin.ext h))
      have hw0 : w.val ≠ 0 := fun h => hw.2 (Fin.ext h)
      apply Finset.mem_coe.mpr
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hEq; have hv := congrArg Fin.val hEq
      simp only [toR, rLast, show w.val - 1 < L by omega, ↓reduceDIte] at hv
      omega
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, cycleSink] at hw₁ hw₂
      have hw₁L : w₁.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w₁.2) (fun h => hw₁.1 (Fin.ext h))
      have hw₂L : w₂.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w₂.2) (fun h => hw₂.1 (Fin.ext h))
      have hw₁0 : w₁.val ≠ 0 := fun h => hw₁.2 (Fin.ext h)
      have hw₂0 : w₂.val ≠ 0 := fun h => hw₂.2 (Fin.ext h)
      have hv := congrArg Fin.val hEq
      simp only [toR, show w₁.val - 1 < L by omega, show w₂.val - 1 < L by omega, ↓reduceDIte] at hv
      ext; omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true] at hr
      have hrlt : r.val + 1 < L := by
        have hne : r.val ≠ L - 1 := fun h => hr (Fin.ext h)
        omega
      refine ⟨⟨r.val + 1, Nat.lt_succ_of_lt hrlt⟩, Finset.mem_coe.mpr ?_, Fin.ext ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true, cycleSink]
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · dsimp only [toR]
        simp only [show r.val + 1 - 1 < L by omega, ↓reduceDIte]; omega
    · intro w hw
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, cycleSink] at hw
      have hwL : w.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.2) (fun h => hw.1 (Fin.ext h))
      have hw0 : w.val ≠ 0 := fun h => hw.2 (Fin.ext h)
      have hrlt : w.val - 1 < L := by omega
      have htoR_val : (toR w).val = w.val - 1 := by simp [toR, hrlt]
      set r : Fin L := toR w
      have hr1 : r.val + 1 < L := by omega
      have hw_eq : (⟨r.val + 1, Nat.lt_succ_of_lt hr1⟩ : Fin (L + 1)) = w := Fin.ext (by dsimp; omega)
      rw [← hw_eq]
      exact (hM_mid r hr1 o').symm

/-- Canonical `(L + 1)`-premise set for the `k`-component coprime-winding cycle `cycleDAG L`:
root marginal `P(0)` plus all `L` cyclic arc queries from `coprimeArcs p`. -/
def coprimeCyclePremises {k : ℕ} (p : Fin k → ℕ) (hL : 1 ≤ ∑ i : Fin k, (p i + 1)) :
    Finset (Finset (Fin ((∑ i : Fin k, (p i + 1)) + 1)) ×
            Finset (Fin ((∑ i : Fin k, (p i + 1)) + 1))) :=
  insert ({⟨0, by omega⟩}, Finset.univ \ {⟨0, by omega⟩})
    ((coprimeArcs p).image (fun e => cycleArcQuery (∑ i : Fin k, (p i + 1)) e.1 e.2))

private lemma coprimeArcs_ne {k : ℕ} (p : Fin k → ℕ) (hp2 : ∀ j, 2 ≤ p j) :
    ∀ e ∈ coprimeArcs p, e.1 ≠ e.2 := by
  intro e he
  unfold coprimeArcs at he
  rw [Finset.mem_biUnion] at he
  obtain ⟨j, _, ht⟩ := he
  rw [Finset.mem_image] at ht
  obtain ⟨t, _, rfl⟩ := ht
  by_cases ht0 : t.val = 0
  · simp only [ht0, ↓reduceDIte]
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp only [blockVert] at hv
    have := hp2 j; omega
  · simp only [ht0, ↓reduceDIte]
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp only [blockVert] at hv
    omega

/-- **HEADLINE THEOREM 1 — Causal Non-Identifiability Over All Finite Domains
(`coprime_cycle_not_PGIdentifiable`):**
For EVERY `m : ℕ` (`k = m + 1 ≥ 1`) and EVERY `p : Fin (m + 1) → ℕ` (`∀ j, 2 ≤ p j`), on the
`(L + 1)`-node Markovian DAG `cycleDAG L` (`L = ∑ j, (p j + 1)`), the `(L + 1)`-premise set
`coprimeCyclePremises p` FAILS to identify `P(cycleSink L)` over strictly positive finite models! -/
theorem coprime_cycle_not_PGIdentifiable
    (m : ℕ) (p : Fin (m + 1) → ℕ) (hp2 : ∀ j, 2 ≤ p j) :
    let L := ∑ i : Fin (m + 1), (p i + 1)
    have hL2 : 2 ≤ L := by
      calc 2 ≤ p 0 + 1 := by have := hp2 0; omega
        _ ≤ L := Finset.single_le_sum (f := fun i : Fin (m + 1) => p i + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
    ¬ PGIdentifiable (cycleDAG L (by omega)) (coprimeCyclePremises p (by omega))
        {cycleSink L} ∅ := by
  intro L hL2
  have hL1 : 1 ≤ L := by omega
  obtain ⟨M, M', hArcs, hTrNe⟩ := coprime_cycle_not_all_dim_id m p hp2
  let I := (Fin m → Bool) × Fin 2
  let T₁ := sqCycleToSignedDAG hL2 M
  let T₂ := sqCycleToSignedDAG hL2 M'
  -- Build canonical identity embeddings `D.Dom ⟨r, _⟩ ↪ I`.
  let emb : ∀ r : Fin L, (sqCycleDom L I).Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩ ↪ I :=
    fun r => ⟨fun x => cast (sqCycleDom_lt r) x, fun a b h => by
      have := congrArg (cast (sqCycleDom_lt r).symm) h
      simpa using this⟩
  have hemb_surj : ∀ r (a : I), a ∈ Set.range (emb r) := by
    intro r a
    refine ⟨cast (sqCycleDom_lt r).symm a, ?_⟩
    dsimp [emb]; exact cast_cast _ _ _
  have hZero : ∀ (N : Fin L → Matrix I I ℝ) r a b,
      (a ∉ Set.range (emb r) ∨
       b ∉ Set.range (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) → N r a b = 0 := by
    intro _ r a b h
    rcases h with h1 | h2
    · exact absurd (hemb_surj r a) h1
    · exact absurd (hemb_surj _ b) h2
  have hMid : ∀ (N : Fin L → Matrix I I ℝ) (r : Fin L) (hr : r.val + 1 < L) (o : ObsAssign (sqCycleDom L I)),
      N r (emb r (o ⟨r.val, Nat.lt_succ_of_lt r.2⟩))
          (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
            (o ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
        (sqCycleToSignedDAG hL2 N).f ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ o := by
    intro N r hr o
    simp only [sqCycleToSignedDAG, show r.val + 1 ≠ 0 by omega, hr, ↓reduceDIte,
      Nat.add_sub_cancel, emb]
    change N r (sqGet o r) (sqGet o ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) =
      N r (sqGet o r) (sqGet o ⟨r.val + 1, hr⟩)
    exact congrArg (N r (sqGet o r)) (sqGet_congr o (Fin.ext (Nat.mod_eq_of_lt hr)))
  let xL : (sqCycleDom L I).Dom (cycleSink L) := cast sqCycleDom_sink.symm ()
  have hClose : ∀ (N : Fin L → Matrix I I ℝ) (o : ObsAssign (sqCycleDom L I)),
      o (cycleSink L) = xL →
      N ⟨L - 1, by omega⟩ (emb ⟨L - 1, by omega⟩ (o ⟨L - 1, by omega⟩))
          (emb ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩
            (o ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
        (sqCycleToSignedDAG hL2 N).f ⟨0, by omega⟩ o *
          (sqCycleToSignedDAG hL2 N).f (cycleSink L) o := by
    intro N o _
    simp only [sqCycleToSignedDAG, cycleSink, ↓reduceDIte,
      show L ≠ 0 by omega, lt_irrefl L, one_mul, emb]
    change N ⟨L - 1, by omega⟩ (sqGet o ⟨L - 1, by omega⟩)
        (sqGet o ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩) =
      N ⟨L - 1, by omega⟩ (sqGet o ⟨L - 1, by omega⟩) (sqGet o ⟨0, by omega⟩)
    exact congrArg (N ⟨L - 1, by omega⟩ (sqGet o ⟨L - 1, by omega⟩))
      (sqGet_congr o (Fin.ext (by dsimp; rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self])))
  have hoL_all : ∀ o : ObsAssign (sqCycleDom L I), o (cycleSink L) = xL := by
    intro o
    have hunit : Subsingleton ((sqCycleDom L I).Dom (cycleSink L)) := by
      rw [sqCycleDom_sink]; infer_instance
    exact Subsingleton.elim _ _
  -- Apply `signed_dag_twin_to_positive`!
  refine signed_dag_twin_to_positive
    (cycleDAG_target_carrierValid L hL1)
    ?_ T₁ T₂ ?_ ?_
  · -- Every premise in `coprimeCyclePremises p` is `CarrierClean`!
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hmem
    · -- Root marginal `({0}, univ \ {0})` has `P = {0}, X = {0}`, so `P \ X = ∅` (trivially `CarrierClean`)!
      have hPP : Finset.univ \ (Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (L + 1)))) = {⟨0, by omega⟩} := by
        ext v; simp
      rw [hPP]
      intro A ⟨hA, _, _⟩
      exact (Finset.subset_singleton_iff.mp hA)
    · rcases Finset.mem_image.mp hmem with ⟨e, he, rfl⟩
      exact cycleDAG_arc_carrierClean L hL2 e.1 e.2 (coprimeArcs_ne p hp2 e he)
  · -- `T₁` and `T₂` agree on EVERY premise in `coprimeCyclePremises p`!
    intro q hq o
    rcases Finset.mem_insert.mp hq with rfl | hmem
    · -- Root marginal `P(0)`: `f 0 = 1` identically in both `T₁` and `T₂`!
      unfold SignedDAGModel.QXY
      apply Finset.sum_congr rfl; intro o' _
      have hPP : Finset.univ \ (Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (L + 1)))) = {⟨0, by omega⟩} := by
        ext v; simp
      rw [hPP, Finset.prod_singleton]
      simp [T₁, T₂, sqCycleToSignedDAG]
    · rcases Finset.mem_image.mp hmem with ⟨e, he, rfl⟩
      have h1 := cycleModel_QXY_arc_eq_prod hL2 T₁ emb M (hZero M) xL (hMid M) (hClose M)
        e.1 e.2 (coprimeArcs_ne p hp2 e he) o (hoL_all o)
      have h2 := cycleModel_QXY_arc_eq_prod hL2 T₂ emb M' (hZero M') xL (hMid M') (hClose M')
        e.1 e.2 (coprimeArcs_ne p hp2 e he) o (hoL_all o)
      have harc := hArcs e he
      have hf0_1 : T₁.f ⟨0, by omega⟩ o = 1 := by simp [T₁, sqCycleToSignedDAG]
      have hf0_2 : T₂.f ⟨0, by omega⟩ o = 1 := by simp [T₂, sqCycleToSignedDAG]
      rw [hf0_1, one_mul] at h1
      rw [hf0_2, one_mul] at h2
      by_cases hlt : e.1.val < e.2.val
      · simp only [hlt, ↓reduceIte] at h1 h2; rw [h1, h2, harc]
      · by_cases hv0 : e.2.val = 0
        · simp only [hlt, ↓reduceIte] at h1 h2; simp only [hv0, ↓reduceIte] at h1 h2; rw [h1, h2, harc]
        · simp only [hlt, ↓reduceIte] at h1 h2; simp only [hv0, ↓reduceIte] at h1 h2; rw [h1, h2, harc]
  · -- Target `QXY {cycleSink L} ∅` strictly disagrees!
    let o₀ : ObsAssign (sqCycleDom L I) := fun v => Classical.arbitrary ((sqCycleDom L I).Dom v)
    refine ⟨o₀, ?_⟩
    rw [cycleModel_QXY_target_eq_trace hL2 T₁ emb M (hZero M) xL (hMid M) (hClose M) o₀ (hoL_all o₀),
        cycleModel_QXY_target_eq_trace hL2 T₂ emb M' (hZero M') xL (hMid M') (hClose M') o₀ (hoL_all o₀)]
    exact hTrNe

/-- **HEADLINE THEOREM 2 — Fixed-Domain Causal Identifiability Below `2 ^ m`
(`coprime_cycle_PGIdentifiableOn_below_exp`):**
For EVERY `m : ℕ` (`k = m + 1 ≥ 1`), EVERY pairwise coprime `p : Fin (m + 1) → ℕ` (`∀ j, 2 ≤ p j`),
and EVERY observation domain `D` on `cycleDAG L` whose cycle vertices all satisfy
`Fintype.card (D.Dom ⟨r, _⟩) ≤ d` with **`d < 2 ^ m`**:
**`PGIdentifiableOn (cycleDAG L) D (coprimeCyclePremises p) {cycleSink L} ∅`**! -/
theorem coprime_cycle_PGIdentifiableOn_below_exp
    (m d : ℕ) (p : Fin (m + 1) → ℕ) (hp2 : ∀ j, 2 ≤ p j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hd : d < 2 ^ m) :
    let L := ∑ i : Fin (m + 1), (p i + 1)
    have hL2 : 2 ≤ L := by
      calc 2 ≤ p 0 + 1 := by have := hp2 0; omega
        _ ≤ L := Finset.single_le_sum (f := fun i : Fin (m + 1) => p i + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (m + 1)))
    ∀ (D : ObsDomain (Fin (L + 1))),
      (∀ r : Fin L, Fintype.card (D.Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩) ≤ d) →
      PGIdentifiableOn (cycleDAG L (by omega)) D (coprimeCyclePremises p (by omega))
        {cycleSink L} ∅ := by
  intro L hL2 D hcard M₁ M₂ _ _ hPrem obs
  have hL1 : 1 ≤ L := by omega
  let T₁ := CausalModel.toSignedDAG M₁
  let T₂ := CausalModel.toSignedDAG M₂
  have hPremT : ∀ q ∈ coprimeCyclePremises p hL1, ∀ o, T₁.QXY q.1 q.2 o = T₂.QXY q.1 q.2 o := by
    intro q hq o
    rw [← CausalModel.QXY_eq_toSignedDAG M₁, ← CausalModel.QXY_eq_toSignedDAG M₂]
    exact hPrem q hq o
  -- Root factor `T₁.f 0 o = T₂.f 0 o` from the root premise `({0}, univ \ {0})`!
  have hf0_eq : ∀ o : ObsAssign D, T₁.f ⟨0, by omega⟩ o = T₂.f ⟨0, by omega⟩ o := by
    intro o
    have hq := hPremT ({⟨0, by omega⟩}, Finset.univ \ {⟨0, by omega⟩})
      (Finset.mem_insert_self _ _) o
    unfold SignedDAGModel.QXY at hq
    have hPP : Finset.univ \ (Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (L + 1)))) = {⟨0, by omega⟩} := by
      ext v; simp
    have hUV : ({⟨0, by omega⟩} : Finset (Fin (L + 1))) ∪ (Finset.univ \ {⟨0, by omega⟩}) = Finset.univ := by
      ext v; by_cases hv : v = ⟨0, by omega⟩ <;> simp [hv]
    have hfilt : Finset.univ.filter (fun o' : ObsAssign D => AgreeOn Finset.univ o' o) = {o} := by
      ext o'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, AgreeOn]
      exact ⟨fun h => funext (fun v => h v True.intro), fun h v _ => h ▸ rfl⟩
    rw [hPP, hUV, hfilt, Finset.sum_singleton, Finset.sum_singleton,
        Finset.prod_singleton, Finset.prod_singleton] at hq
    exact hq
  -- Embed each `D.Dom ⟨r, _⟩` into `Fin d`!
  let emb : ∀ r : Fin L, D.Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩ ↪ Fin d := fun r =>
    (Fintype.equivFin (D.Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩)).toEmbedding.trans
      (Fin.castLEEmb (hcard r))
  have hrange_congr : ∀ {r₁ r₂ : Fin L}, r₁ = r₂ → Set.range (emb r₁) = Set.range (emb r₂) := by
    rintro r _ rfl; rfl
  have hupdate_eq : ∀ (f : ObsAssign D) {w₁ w₂ : Fin (L + 1)} (_ : w₁ = w₂)
      (val : D.Dom w₁) (o' : ObsAssign D),
      val = o' w₁ → Function.update f w₁ val w₂ = o' w₂ := by
    rintro f w _ rfl val o' h; simp [h]
  -- Build padded `d × d` matrices `matOf T` for any `SignedDAGModel (cycleDAG L) D` at `xL := obs (cycleSink L)`.
  let xL : D.Dom (cycleSink L) := obs (cycleSink L)
  let oBase : ObsAssign D := fun v => Classical.arbitrary (D.Dom v)
  let matOf : SignedDAGModel (cycleDAG L (by omega)) D → Fin L → Matrix (Fin d) (Fin d) ℝ :=
    fun T r => Matrix.of fun a b =>
      if ha : a ∈ Set.range (emb r) then
        if hb : b ∈ Set.range (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) then
          let xa := Classical.choose ha
          let xb := Classical.choose hb
          if hr : r.val + 1 < L then
            let o1 := Function.update (Function.update oBase ⟨r.val, Nat.lt_succ_of_lt r.2⟩ xa)
              ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ xb
            T.f ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ o1
          else
            let o1 := Function.update
              (Function.update (Function.update oBase (cycleSink L) xL)
                ⟨r.val, Nat.lt_succ_of_lt r.2⟩ xa)
              ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ xb
            T.f ⟨0, by omega⟩ o1 * T.f (cycleSink L) o1
        else 0
      else 0
  have hZero : ∀ T r a b,
      (a ∉ Set.range (emb r) ∨
       b ∉ Set.range (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      matOf T r a b = 0 := by
    intro T r a b h
    rcases h with h1 | h2
    · simp only [matOf, Matrix.of_apply, h1, ↓reduceDIte]
    · by_cases ha : a ∈ Set.range (emb r) <;> simp only [matOf, Matrix.of_apply, ha, h2, ↓reduceDIte]
  have hMid : ∀ T (r : Fin L) (hr : r.val + 1 < L) (o : ObsAssign D),
      matOf T r (emb r (o ⟨r.val, Nat.lt_succ_of_lt r.2⟩))
        (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
          (o ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
      T.f ⟨r.val + 1, Nat.lt_succ_of_lt hr⟩ o := by
    intro T r hr o
    have ha : emb r (o ⟨r.val, Nat.lt_succ_of_lt r.2⟩) ∈ Set.range (emb r) := ⟨_, rfl⟩
    have hb : emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
        (o ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) ∈
        Set.range (emb ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) := ⟨_, rfl⟩
    simp only [matOf, Matrix.of_apply, ha, hb, hr, ↓reduceDIte]
    have hca : Classical.choose ha = o ⟨r.val, Nat.lt_succ_of_lt r.2⟩ :=
      (emb r).injective (Classical.choose_spec ha)
    have hcb : Classical.choose hb = o ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ :=
      (emb _).injective (Classical.choose_spec hb)
    apply T.f_local
    · exact hupdate_eq _ (Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hr)) _ o hcb
    · intro w hdir
      dsimp only [cycleDAG] at hdir
      have hwr : w = ⟨r.val, Nat.lt_succ_of_lt r.2⟩ := by
        rcases hdir with h1 | ⟨_, h2⟩
        · ext; dsimp at h1 ⊢; omega
        · dsimp at h2; omega
      subst hwr
      have hne : (⟨r.val, Nat.lt_succ_of_lt r.2⟩ : Fin (L + 1)) ≠
          ⟨(r.val + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv
        rw [Nat.mod_eq_of_lt hr] at hv; omega
      simp only [Function.update_of_ne hne, Function.update_self, hca]
  have hClose : ∀ T (o : ObsAssign D), o (cycleSink L) = xL →
      matOf T ⟨L - 1, by omega⟩ (emb ⟨L - 1, by omega⟩ (o ⟨L - 1, by omega⟩))
        (emb ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩
          (o ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩)) =
      T.f ⟨0, by omega⟩ o * T.f (cycleSink L) o := by
    intro T o hoL
    have ha : emb ⟨L - 1, by omega⟩ (o ⟨L - 1, by omega⟩) ∈ Set.range (emb ⟨L - 1, by omega⟩) := ⟨_, rfl⟩
    have hb : emb ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩
        (o ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩) ∈
        Set.range (emb ⟨((L - 1) + 1) % L, Nat.mod_lt _ (by omega)⟩) := ⟨_, rfl⟩
    have hnot : ¬ ((L - 1) + 1 < L) := by omega
    simp only [matOf, Matrix.of_apply, ha, hb, hnot, ↓reduceDIte]
    have hca : Classical.choose ha = o ⟨L - 1, by omega⟩ :=
      (emb _).injective (Classical.choose_spec ha)
    have hcb : Classical.choose hb =
        o ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ :=
      (emb _).injective (Classical.choose_spec hb)
    have hmod0 : ((L - 1) + 1) % L = 0 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
    have h0eq : (⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (L + 1)) =
        ⟨0, by omega⟩ := Fin.ext hmod0
    congr 1
    · apply T.f_local
      · exact hupdate_eq _ h0eq _ o hcb
      · intro w hdir; dsimp only [cycleDAG] at hdir; rcases hdir with h1 | ⟨_, h2⟩ <;> (dsimp at *; omega)
    · apply T.f_local
      · have hne1 : cycleSink L ≠ ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp [cycleSink] at hv; omega
        have hne2 : cycleSink L ≠ ⟨L - 1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp [cycleSink] at hv; omega
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_self, hoL]
      · intro w hdir
        dsimp only [cycleDAG] at hdir
        rcases hdir with h1 | ⟨h0, _⟩
        · have hw : w = ⟨L - 1, by omega⟩ := by ext; dsimp [cycleSink] at h1 ⊢; omega
          rw [hw]
          have hne0 : (⟨L - 1, by omega⟩ : Fin (L + 1)) ≠
              ⟨((L - 1) + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp only [Function.update_of_ne hne0, Function.update_self, hca]
        · have hw : w = ⟨0, by omega⟩ := Fin.ext h0
          rw [hw]
          exact hupdate_eq _ h0eq _ o hcb
  -- Check that `matOf T₁` and `matOf T₂` agree on EVERY arc in `coprimeArcs p`!
  have hArcsEq : ∀ e ∈ coprimeArcs p,
      sqCycleProd hL1 (matOf T₁) e.1 (arcLen L e.1 e.2) =
      sqCycleProd hL1 (matOf T₂) e.1 (arcLen L e.1 e.2) := by
    intro e he
    ext a b
    by_cases ha : a ∈ Set.range (emb e.1)
    · by_cases hb : b ∈ Set.range (emb e.2)
      · obtain ⟨xa, rfl⟩ := ha
        obtain ⟨xb, rfl⟩ := hb
        have hne : e.1 ≠ e.2 := coprimeArcs_ne p hp2 e he
        let oTest : ObsAssign D :=
          Function.update
            (Function.update (Function.update oBase (cycleSink L) xL)
              ⟨e.1.val, Nat.lt_succ_of_lt e.1.2⟩ xa)
            ⟨e.2.val, Nat.lt_succ_of_lt e.2.2⟩ xb
        have ho1 : oTest ⟨e.1.val, Nat.lt_succ_of_lt e.1.2⟩ = xa := by
          have hne' : (⟨e.1.val, Nat.lt_succ_of_lt e.1.2⟩ : Fin (L + 1)) ≠
              ⟨e.2.val, Nat.lt_succ_of_lt e.2.2⟩ := by
            intro h; have hv : e.1.val = e.2.val := congrArg (Fin.val (n := L + 1)) h; exact hne (Fin.ext hv)
          simp only [oTest, Function.update_of_ne hne', Function.update_self]
        have ho2 : oTest ⟨e.2.val, Nat.lt_succ_of_lt e.2.2⟩ = xb := by simp [oTest]
        have hoL : oTest (cycleSink L) = xL := by
          have h1 : cycleSink L ≠ ⟨e.2.val, Nat.lt_succ_of_lt e.2.2⟩ := by
            intro h; have := congrArg Fin.val h; dsimp [cycleSink] at this; omega
          have h2 : cycleSink L ≠ ⟨e.1.val, Nat.lt_succ_of_lt e.1.2⟩ := by
            intro h; have := congrArg Fin.val h; dsimp [cycleSink] at this; omega
          simp [oTest, Function.update_of_ne h1, Function.update_of_ne h2]
        have hq1 := cycleModel_QXY_arc_eq_prod hL2 T₁ emb (matOf T₁) (hZero T₁) xL
          (hMid T₁) (hClose T₁) e.1 e.2 hne oTest hoL
        have hq2 := cycleModel_QXY_arc_eq_prod hL2 T₂ emb (matOf T₂) (hZero T₂) xL
          (hMid T₂) (hClose T₂) e.1 e.2 hne oTest hoL
        rw [ho1, ho2] at hq1 hq2
        have hprem_e := hPremT (cycleArcQuery L e.1 e.2)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ he)) oTest
        rw [← hq1, ← hq2]
        split_ifs
        · exact hprem_e
        · rw [hf0_eq oTest, hprem_e]
        · exact hprem_e
      · -- `b ∉ range (emb e.2)` ⇒ BOTH sides are `0`!
        have hpos : 1 ≤ arcLen L e.1 e.2 := by
          unfold arcLen; have hne : e.1.val ≠ e.2.val := fun h => coprimeArcs_ne p hp2 e he (Fin.ext h)
          split_ifs <;> omega
        have hlast_zero : ∀ T, sqCycleProd hL1 (matOf T) e.1 (arcLen L e.1 e.2) a b = 0 := by
          intro T
          rw [sqCycleProd_eq_sum_chain hL1 (matOf T) e.1 (arcLen L e.1 e.2) a b hpos]
          apply Finset.sum_eq_zero; intro x _
          apply Finset.prod_eq_zero (i := (⟨arcLen L e.1 e.2 - 1, by omega⟩ : Fin (arcLen L e.1 e.2)))
            (Finset.mem_univ _)
          have hlast : (arcLen L e.1 e.2 - 1) + 1 = arcLen L e.1 e.2 := by omega
          simp only [hlast, ↓reduceDIte]
          apply hZero T
          right
          have he2 : (⟨((e.1.val + (arcLen L e.1 e.2 - 1)) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = e.2 := by
            ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc, hlast]
            unfold arcLen
            split_ifs with hlt
            · rw [Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_eq_of_lt e.2.2]
            · rw [show e.1.val + (L - e.1.val + e.2.val) = e.2.val + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt e.2.2]
          rw [hrange_congr he2]; exact hb
        rw [hlast_zero T₁, hlast_zero T₂]
    · -- `a ∉ range (emb e.1)` ⇒ BOTH sides are `0`!
      have hpos : 1 ≤ arcLen L e.1 e.2 := by
        unfold arcLen; have hne : e.1.val ≠ e.2.val := fun h => coprimeArcs_ne p hp2 e he (Fin.ext h)
        split_ifs <;> omega
      have hfirst_zero : ∀ T, sqCycleProd hL1 (matOf T) e.1 (arcLen L e.1 e.2) a b = 0 := by
        intro T
        rw [sqCycleProd_eq_sum_chain hL1 (matOf T) e.1 (arcLen L e.1 e.2) a b hpos]
        apply Finset.sum_eq_zero; intro x _
        apply Finset.prod_eq_zero (i := (⟨0, by omega⟩ : Fin (arcLen L e.1 e.2))) (Finset.mem_univ _)
        simp only [↓reduceDIte]
        apply hZero T
        left
        have he1 : (⟨(e.1.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = e.1 :=
          Fin.ext (Nat.mod_eq_of_lt (show e.1.val < L from e.1.2))
        rw [hrange_congr he1]; exact ha
      rw [hfirst_zero T₁, hfirst_zero T₂]
  -- Apply `coprime_cycle_fixed_dim_id` (since `d < 2 ^ m = 2 ^ ((m + 1) - 1)`)!
  rw [CausalModel.QXY_eq_toSignedDAG M₁, CausalModel.QXY_eq_toSignedDAG M₂]
  rw [cycleModel_QXY_target_eq_trace hL2 T₁ emb (matOf T₁) (hZero T₁) xL (hMid T₁) (hClose T₁) obs rfl,
      cycleModel_QXY_target_eq_trace hL2 T₂ emb (matOf T₂) (hZero T₂) xL (hMid T₂) (hClose T₂) obs rfl]
  exact coprime_cycle_fixed_dim_id (k := m + 1) (Nat.succ_pos m) p hp2 hcop
    (matOf T₁) (matOf T₂) hL1 hArcsEq (by simpa using hd)

end CycleCausalLift

/-! ### Part 2: Theorem A — Mixed Matrix + Scalar-Trace Quiver Counterexample Engine -/

section MixedQuiverTrace

/-- **HEADLINE THEOREM 3 — Theorem A (`mixed_quiver_trace_counterexample`):**
For ANY `k` component-winding integers `d_a ≥ 2` and ANY `s` closed-walk trace-premise exponents
`m_b ≥ 2` with `k + s = n + 1 ≥ 1`, there exist explicit real orthogonal matrices
`C, C' ∈ SO(2^(n + 1))` and involutions `Q_a` such that:
- `Q_a * C ^ (d_a) * Q_a = (C') ^ (d_a)` for EVERY matrix-component `a : Fin k`,
- `(C ^ (m_b)).trace = ((C') ^ (m_b)).trace` for EVERY trace-premise `b : Fin s`, AND
- `C.trace ≠ (C').trace`!
Thus arbitrary closed-walk scalar-trace premises add ZERO non-trivial power beyond cyclic shifts. -/
theorem mixed_quiver_trace_counterexample
    {k s n : ℕ} (hks : k + s = n + 1)
    (dw : Fin k → ℕ) (hdw : ∀ a, 2 ≤ dw a)
    (mt : Fin s → ℕ) (hmt : ∀ b, 2 ≤ mt b) :
    ∃ (C C' : Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℝ)
      (Q : Fin k → Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℝ),
      (∀ a, Q a * Q a = 1) ∧
      (∀ a, Q a * C ^ (dw a) * Q a = C' ^ (dw a)) ∧
      (∀ a r, (C ^ (dw a * r)).trace = (C' ^ (dw a * r)).trace) ∧
      (∀ b, (C ^ (mt b)).trace = (C' ^ (mt b)).trace) ∧
      C.trace ≠ C'.trace := by
  let p : Fin (n + 1) → ℕ := fun i =>
    if hi : i.val < k then dw ⟨i.val, hi⟩ else mt ⟨i.val - k, by omega⟩
  have hp2 : ∀ i, 2 ≤ p i := by
    intro i; dsimp only [p]; split_ifs with hi
    · exact hdw ⟨i.val, hi⟩
    · exact hmt ⟨i.val - k, by omega⟩
  obtain ⟨C, C', Qall, hQQ, hconj, htr, _, hne⟩ := general_coprime_real_counterexample n p hp2
  let Q : Fin k → Matrix ((Fin n → Bool) × Fin 2) ((Fin n → Bool) × Fin 2) ℝ :=
    fun a => Qall ⟨a.val, by omega⟩
  refine ⟨C, C', Q, ?_, ?_, ?_, ?_, hne⟩
  · intro a; exact hQQ ⟨a.val, by omega⟩
  · intro a
    have hp_a : p ⟨a.val, by omega⟩ = dw a := by simp [p, a.2]
    simpa only [Q, hp_a] using hconj ⟨a.val, by omega⟩
  · intro a r
    have hp_a : p ⟨a.val, by omega⟩ = dw a := by simp [p, a.2]
    simpa only [hp_a] using htr ⟨a.val, by omega⟩ r
  · intro b
    have hp_b : p ⟨k + b.val, by omega⟩ = mt b := by
      simp only [p, show ¬ (k + b.val < k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    have h1 := htr ⟨k + b.val, by omega⟩ 1
    simpa only [hp_b, mul_one] using h1

end MixedQuiverTrace

/-! ### Part 3: Theorem B — Universal DAG Zero-Killing & Linear-Unknown Decoupling Barriers -/

section DAGBarriers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Zero out a subset `Z : Finset V` of local factors in a `SignedDAGModel G I`. -/
def zeroOn {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T : SignedDAGModel G I) (Z : Finset V) : SignedDAGModel G I where
  f v o := if v ∈ Z then 0 else T.f v o
  f_local v o₁ o₂ hv hpa := by
    by_cases hvZ : v ∈ Z
    · simp [hvZ]
    · simp only [hvZ, ↓reduceIte]; exact T.f_local v o₁ o₂ hv hpa

private lemma QXY_zeroOn_of_disjoint
    {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T : SignedDAGModel G I) {Z X Y : Finset V}
    (hdisj : Disjoint Z (Finset.univ \ Y)) (o : ObsAssign I) :
    (zeroOn T Z).QXY X Y o = T.QXY X Y o := by
  unfold SignedDAGModel.QXY
  apply Finset.sum_congr rfl; intro o' _
  apply Finset.prod_congr rfl; intro v hv
  have hvZ : v ∉ Z := Finset.disjoint_right.mp hdisj hv
  simp [zeroOn, hvZ]

private lemma QXY_zeroOn_of_not_disjoint
    {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T : SignedDAGModel G I) {Z X Y : Finset V}
    (hnd : ¬ Disjoint Z (Finset.univ \ Y)) (o : ObsAssign I) :
    (zeroOn T Z).QXY X Y o = 0 := by
  rw [Finset.not_disjoint_iff] at hnd
  obtain ⟨v, hvZ, hvY⟩ := hnd
  unfold SignedDAGModel.QXY
  apply Finset.sum_eq_zero; intro o' _
  apply Finset.prod_eq_zero hvY
  simp [zeroOn, hvZ]

/-- **HEADLINE THEOREM 4 — Universal DAG Zero-Killing Barrier (`signedDAG_zeroKilling_barrier`):**
On ANY finite Markovian DAG `G`, for ANY target `(X_T, Y_T)` and ANY subset `Z ⊆ Y_T` (vertices
outside the target factor scope `univ \ Y_T`), discarding ALL premises whose factor scope touches
`Z` leaves `SignedDAGIdentifiable G 𝒟 X_T Y_T` **100% EQUIVALENT**! -/
theorem signedDAG_zeroKilling_barrier
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T Z : Finset V) (hZY : Z ⊆ Y_T) :
    SignedDAGIdentifiable G 𝒟 X_T Y_T ↔
    SignedDAGIdentifiable G (𝒟.filter (fun p => Disjoint Z (Finset.univ \ p.2))) X_T Y_T := by
  have hdisjT : Disjoint Z (Finset.univ \ Y_T) := by
    rw [Finset.disjoint_left]
    intro v hvZ hvT
    exact (Finset.mem_sdiff.mp hvT).2 (hZY hvZ)
  constructor
  · intro hID I T₁ T₂ hPremSurv o
    have hPremAll : ∀ p ∈ 𝒟, ∀ o', (zeroOn T₁ Z).QXY p.1 p.2 o' = (zeroOn T₂ Z).QXY p.1 p.2 o' := by
      intro p hp o'
      by_cases hdp : Disjoint Z (Finset.univ \ p.2)
      · rw [QXY_zeroOn_of_disjoint T₁ hdp, QXY_zeroOn_of_disjoint T₂ hdp]
        exact hPremSurv p (Finset.mem_filter.mpr ⟨hp, hdp⟩) o'
      · rw [QXY_zeroOn_of_not_disjoint T₁ hdp, QXY_zeroOn_of_not_disjoint T₂ hdp]
    have hT := hID I (zeroOn T₁ Z) (zeroOn T₂ Z) hPremAll o
    rwa [QXY_zeroOn_of_disjoint T₁ hdisjT, QXY_zeroOn_of_disjoint T₂ hdisjT] at hT
  · intro hID I T₁ T₂ hPrem o
    exact hID I T₁ T₂ (fun p hp o' => hPrem p (Finset.mem_filter.mp hp).1 o') o

/-- **HEADLINE THEOREM 5 — Positive Causal Zero-Killing Barrier (`pgIdentifiable_zeroKilling_barrier`):**
On ANY carrier-clean Markovian DAG `G`, EVERY premise `(X_i, Y_i) ∈ 𝒟` whose factor scope
`univ \ Y_i` contains ANY intervened target vertex `v ∈ Y_T` is **100% IRRELEVANT** to
`PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem pgIdentifiable_zeroKilling_barrier
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T Z : Finset V) (hZY : Z ⊆ Y_T)
    (hValidT : CarrierValid G X_T (Finset.univ \ Y_T) (Finset.univ \ Y_T))
    (hClean : ∀ p ∈ 𝒟, CarrierClean G p.1 (Finset.univ \ p.2)) :
    PGIdentifiable G 𝒟 X_T Y_T ↔
    PGIdentifiable G (𝒟.filter (fun p => Disjoint Z (Finset.univ \ p.2))) X_T Y_T := by
  have hCleanSurv : ∀ p ∈ 𝒟.filter (fun p => Disjoint Z (Finset.univ \ p.2)),
      CarrierClean G p.1 (Finset.univ \ p.2) :=
    fun p hp => hClean p (Finset.mem_filter.mp hp).1
  rw [dag_PGIdentifiable_iff_signedDAGIdentifiable hValidT hClean,
      dag_PGIdentifiable_iff_signedDAGIdentifiable hValidT hCleanSurv]
  exact signedDAG_zeroKilling_barrier G 𝒟 X_T Y_T Z hZY

/-- Replace all factors of `T₂` outside a single vertex `u*` by those of `T₁`. -/
def patchOutside {G : SemiMarkovianGraph V Empty} {I : ObsDomain V}
    (T₁ T₂ : SignedDAGModel G I) (uStar : V) : SignedDAGModel G I where
  f v o := if v = uStar then T₂.f v o else T₁.f v o
  f_local v o₁ o₂ hv hpa := by
    by_cases h : v = uStar
    · subst h; simp only [↓reduceIte]; exact T₂.f_local v o₁ o₂ hv hpa
    · simp only [h, ↓reduceIte]; exact T₁.f_local v o₁ o₂ hv hpa

/-- **HEADLINE THEOREM 6 — Linear-Unknown Decoupling Barrier (`signedDAG_linearUnknown_decoupling`):**
Suppose `K : Finset V` is a set of KNOWN vertices (`T₁.f v = T₂.f v` for all `v ∈ K`), `uStar ∉ K`
is the unique unknown vertex in the target factor set (`(univ \ Y_T) \ K ⊆ {uStar}`), and every
premise `p ∈ 𝒟` touches AT MOST ONE unknown vertex (`∀ p ∈ 𝒟, ((univ \ p.2) \ K).card ≤ 1`).
Then identifiability with ALL unknown vertices `univ \ K` is **100% EQUIVALENT** to identifiability
restricted to the SINGLE unknown vertex `uStar` (with ALL other vertices `v ≠ uStar` equal in both
models and all premises not containing `uStar` dropped)! -/
theorem signedDAG_linearUnknown_decoupling
    (G : SemiMarkovianGraph V Empty)
    (𝒟 : Finset (Finset V × Finset V))
    (X_T Y_T K : Finset V) (uStar : V)
    (huStar : uStar ∉ K)
    (hTargUnk : (Finset.univ \ Y_T) \ K ⊆ {uStar})
    (hLinPrem : ∀ p ∈ 𝒟, ((Finset.univ \ p.2) \ K).card ≤ 1) :
    (∀ (I : ObsDomain V) (T₁ T₂ : SignedDAGModel G I),
      (∀ v ∈ K, ∀ o, T₁.f v o = T₂.f v o) →
      (∀ p ∈ 𝒟, ∀ o, T₁.QXY p.1 p.2 o = T₂.QXY p.1 p.2 o) →
      ∀ o, T₁.QXY X_T Y_T o = T₂.QXY X_T Y_T o) ↔
    (∀ (I : ObsDomain V) (T₁ T₂ : SignedDAGModel G I),
      (∀ v, v ≠ uStar → ∀ o, T₁.f v o = T₂.f v o) →
      (∀ p ∈ 𝒟.filter (fun p => uStar ∈ Finset.univ \ p.2), ∀ o,
        T₁.QXY p.1 p.2 o = T₂.QXY p.1 p.2 o) →
      ∀ o, T₁.QXY X_T Y_T o = T₂.QXY X_T Y_T o) := by
  constructor
  · intro hAll I T₁ T₂ hEqOut hPremU o
    have hK : ∀ v ∈ K, ∀ o', T₁.f v o' = T₂.f v o' := by
      intro v hvK o'
      exact hEqOut v (fun h => huStar (h ▸ hvK)) o'
    exact hAll I T₁ T₂ hK (fun p hp o' => by
      by_cases hu : uStar ∈ Finset.univ \ p.2
      · exact hPremU p (Finset.mem_filter.mpr ⟨hp, hu⟩) o'
      · unfold SignedDAGModel.QXY
        apply Finset.sum_congr rfl; intro o'' _
        apply Finset.prod_congr rfl; intro v hv
        exact hEqOut v (fun h => hu (h ▸ hv)) o'') o
  · intro hSingle I T₁ T₂ hK hPrem o
    let T₂' := patchOutside T₁ T₂ uStar
    have hEqOut : ∀ v, v ≠ uStar → ∀ o', T₁.f v o' = T₂'.f v o' := by
      intro v hne o'; simp [T₂', patchOutside, hne]
    have hPremU : ∀ p ∈ 𝒟.filter (fun p => uStar ∈ Finset.univ \ p.2), ∀ o',
        T₁.QXY p.1 p.2 o' = T₂'.QXY p.1 p.2 o' := by
      intro p hp o'
      rcases Finset.mem_filter.mp hp with ⟨hpD, huP⟩
      have hcard1 := hLinPrem p hpD
      have hT2_eq : T₂'.QXY p.1 p.2 o' = T₂.QXY p.1 p.2 o' := by
        unfold SignedDAGModel.QXY
        apply Finset.sum_congr rfl; intro o'' _
        apply Finset.prod_congr rfl; intro v hv
        by_cases hvu : v = uStar
        · simp [T₂', patchOutside, hvu]
        · simp only [T₂', patchOutside, hvu, ↓reduceIte]
          have hvK : v ∈ K := by
            by_contra hvnot
            have h1 : v ∈ (Finset.univ \ p.2) \ K := Finset.mem_sdiff.mpr ⟨hv, hvnot⟩
            have h2 : uStar ∈ (Finset.univ \ p.2) \ K := Finset.mem_sdiff.mpr ⟨huP, huStar⟩
            have htwo : 2 ≤ ((Finset.univ \ p.2) \ K).card := by
              have hsub : ({v, uStar} : Finset V) ⊆ (Finset.univ \ p.2) \ K := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact h1
                · rwa [Finset.mem_singleton.mp hx']
              calc 2 = ({v, uStar} : Finset V).card := (Finset.card_pair hvu).symm
                _ ≤ ((Finset.univ \ p.2) \ K).card := Finset.card_le_card hsub
            omega
          exact hK v hvK o''
      rw [hT2_eq]; exact hPrem p hpD o'
    have hTargEq : T₂'.QXY X_T Y_T o = T₂.QXY X_T Y_T o := by
      unfold SignedDAGModel.QXY
      apply Finset.sum_congr rfl; intro o'' _
      apply Finset.prod_congr rfl; intro v hv
      by_cases hvu : v = uStar
      · simp [T₂', patchOutside, hvu]
      · simp only [T₂', patchOutside, hvu, ↓reduceIte]
        have hvK : v ∈ K := by
          by_contra hvnot
          have hmem : v ∈ {uStar} := hTargUnk (Finset.mem_sdiff.mpr ⟨hv, hvnot⟩)
          exact hvu (Finset.mem_singleton.mp hmem)
        exact hK v hvK o''
    rw [← hTargEq]
    exact hSingle I T₁ T₂' hEqOut hPremU o

end DAGBarriers

end TCDecidabilityCausalLift
end Causality
