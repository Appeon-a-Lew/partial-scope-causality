import Causality.PartialScopeCompleteness

/-!
# Multi-Input Completeness Frontier in Case 4 (Unrestricted Finite Domains)

This file resolves **Question 2** (General-Target Horizon Completeness for unrestricted-domain
partial-scope identifiability `PGIdentifiable G 𝒟 X Y`) in the **NEGATIVE**, revealing a new
algebraic mechanism — **Linear-Operator / Bilinear Associativity Transfer** — that identifies
general targets `Q(X, Y)` on **ALL finite domains** (even without positivity and without any
rank/invertibility assumptions!) when **every** proper horizon `H ⊃ X` fails even on binary domains.

## Main Machine-Checked Results

1. **General Soundness of Associativity Transfer Rules (`PGID_chain_bridge_sound`, `PGID_bilinear_transfer_sound`)**:
   Abstract Fubini / associativity transfer theorems establishing unrestricted-domain identifiability
   of a composite marginal `∑_A p_A · (K_AB · K_BC)` from `{p_A · K_AB, K_AB, K_AB · K_BC}` (chain
   bridge) and of a bilinear marginal `∑_{A, B} p_A · p_B · K_{AB}` from `{K_{AB}, ∑_A p_A K_{AB},
   ∑_B p_B K_{AB}}` (bilinear transfer) — without ever identifying the latent weights `p_A, p_B` or
   the right kernel `K_BC`, and without any rank/invertibility or domain-size restriction!

2. **Counterexample 2A — Chain Bridge Associativity on `chain3Graph` (`A → B → C`)**:
   With `𝒟_bridge = {P(B), P_A(B), P_A(C)} = {({1}, ∅), ({1}, {0}), ({2}, {0})}` and target `P(C)`:
   - `chain3_bridge_identifiable`: `PGIdentifiable chain3Graph 𝒟_bridge {2} ∅` holds on **ALL** finite
     domains (and in fact even without positivity!).
   - `chain3_bridge_horizon_fails`: **Every** proper horizon `H ∈ {{1, 2}, {0, 2}, {0, 1, 2}}`
     is **UNIDENTIFIABLE** from `𝒟_bridge` even on binary domains (neither `P(A) = Q[{0}]` nor
     `P_B(C) = Q[{2}]` is identifiable on binary domains!).
   - `chain3_bridge_minimal`: Dropping **any one** of the 3 inputs makes `P(C)` unidentifiable even
     on binary domains (genuine 3-way cooperation!).

3. **Counterexample 2B — Collider Bilinear Associativity on `collider3Graph` (`A → C ← B`)**:
   With `𝒟_coll = {P_{A, B}(C), P_A(C), P_B(C)} = {({2}, {0, 1}), ({2}, {0}), ({2}, {1})}` and target `P(C)`:
   - Remarkably, **NO** input in `𝒟_coll` ever observes `A` or `B` (every input has observed scope `{C}`!).
   - `collider3_bilinear_identifiable`: `PGIdentifiable collider3Graph 𝒟_coll {2} ∅` holds on **ALL**
     finite domains (even without positivity!).
   - `collider3_bilinear_horizon_fails`: **Every** proper horizon `H ∈ {{0, 2}, {1, 2}, {0, 1, 2}}`
     is **UNIDENTIFIABLE** from `𝒟_coll` even on binary domains (neither `P(A)` nor `P(B)` is
     identifiable on binary domains!).
   - `collider3_bilinear_minimal`: Dropping **any one** of the 3 inputs makes `P(C)` unidentifiable
     even on binary domains!

4. **Headline Refutation Theorem (`horizon_incompleteness_case4`)**:
   Packages both minimal 3-node Markovian refutations of General-Target Horizon Completeness in Case 4.
-/

open scoped BigOperators

namespace Causality
namespace MultiInputCase4

open GeneralizedQ PartialScope

/-! ### Part 1: Abstract Linear-Operator & Bilinear Associativity Transfer Lemmas -/

/-- **Abstract Chain-Bridge Associativity Lemma**:
    For ANY finite types `α, β` (of arbitrary finite cardinalities!) and ANY real-valued functions
    `pA₁, pA₂ : α → ℝ`, `K_AB₁, K_AB₂ : α → β → ℝ`, `K_BC₁, K_BC₂ : β → ℝ`:
    If the two models agree on:
    1. the left marginal `∑ a, pA a * K_AB a b` (for all `b : β`),
    2. the middle kernel `K_AB a b` (for all `a : α, b : β`), and
    3. the right composition `∑ b, K_AB a b * K_BC b` (for all `a : α`),
    then they MUST agree on the composite marginal `∑ a, ∑ b, pA a * K_AB a b * K_BC b` —
    with NO rank/invertibility condition on `K_AB`, NO positivity, and NO cardinality restriction! -/
theorem chain_bridge_associativity {α β : Type*} [Fintype α] [Fintype β]
    (pA₁ pA₂ : α → ℝ) (K_AB₁ K_AB₂ : α → β → ℝ) (K_BC₁ K_BC₂ : β → ℝ)
    (h_left : ∀ b, ∑ a, pA₁ a * K_AB₁ a b = ∑ a, pA₂ a * K_AB₂ a b)
    (h_mid : ∀ a b, K_AB₁ a b = K_AB₂ a b)
    (h_right : ∀ a, ∑ b, K_AB₁ a b * K_BC₁ b = ∑ b, K_AB₂ a b * K_BC₂ b) :
    (∑ a, ∑ b, pA₁ a * K_AB₁ a b * K_BC₁ b) = ∑ a, ∑ b, pA₂ a * K_AB₂ a b * K_BC₂ b := by
  calc
    ∑ a, ∑ b, pA₁ a * K_AB₁ a b * K_BC₁ b
        = ∑ a, pA₁ a * (∑ b, K_AB₁ a b * K_BC₁ b) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    _ = ∑ a, pA₁ a * (∑ b, K_AB₂ a b * K_BC₂ b) := by
          apply Finset.sum_congr rfl; intro a _; rw [h_right a]
    _ = ∑ b, (∑ a, pA₁ a * K_AB₂ a b) * K_BC₂ b := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ b, (∑ a, pA₁ a * K_AB₁ a b) * K_BC₂ b := by
          apply Finset.sum_congr rfl; intro b _
          congr 1; apply Finset.sum_congr rfl; intro a _; rw [h_mid a b]
    _ = ∑ b, (∑ a, pA₂ a * K_AB₂ a b) * K_BC₂ b := by
          apply Finset.sum_congr rfl; intro b _; rw [h_left b]
    _ = ∑ a, ∑ b, pA₂ a * K_AB₂ a b * K_BC₂ b := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

/-- **Abstract Bilinear Associativity Lemma**:
    For ANY finite types `α, β` (of arbitrary finite cardinalities!) and ANY real-valued functions
    `pA₁, pA₂ : α → ℝ`, `pB₁, pB₂ : β → ℝ`, `K₁, K₂ : α → β → ℝ`:
    If the two models agree on:
    1. the kernel `K a b` (for all `a : α, b : β`),
    2. the left contraction `∑ a, pA a * K a b` (for all `b : β`), and
    3. the right contraction `∑ b, pB b * K a b` (for all `a : α`),
    then they MUST agree on the bilinear contraction `∑ a, ∑ b, pA a * pB b * K a b` —
    with NO rank/invertibility condition, NO positivity, and NO cardinality restriction! -/
theorem bilinear_associativity {α β : Type*} [Fintype α] [Fintype β]
    (pA₁ pA₂ : α → ℝ) (pB₁ pB₂ : β → ℝ) (K₁ K₂ : α → β → ℝ)
    (hK : ∀ a b, K₁ a b = K₂ a b)
    (hL : ∀ b, ∑ a, pA₁ a * K₁ a b = ∑ a, pA₂ a * K₂ a b)
    (hR : ∀ a, ∑ b, pB₁ b * K₁ a b = ∑ b, pB₂ b * K₂ a b) :
    (∑ a, ∑ b, pA₁ a * pB₁ b * K₁ a b) = ∑ a, ∑ b, pA₂ a * pB₂ b * K₂ a b := by
  calc
    ∑ a, ∑ b, pA₁ a * pB₁ b * K₁ a b
        = ∑ a, pA₁ a * (∑ b, pB₁ b * K₁ a b) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    _ = ∑ a, pA₁ a * (∑ b, pB₂ b * K₂ a b) := by
          apply Finset.sum_congr rfl; intro a _; rw [hR a]
    _ = ∑ b, (∑ a, pA₁ a * K₂ a b) * pB₂ b := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    _ = ∑ b, (∑ a, pA₁ a * K₁ a b) * pB₂ b := by
          apply Finset.sum_congr rfl; intro b _
          congr 1; apply Finset.sum_congr rfl; intro a _; rw [hK a b]
    _ = ∑ b, (∑ a, pA₂ a * K₂ a b) * pB₂ b := by
          apply Finset.sum_congr rfl; intro b _; rw [hL b]
    _ = ∑ a, ∑ b, pA₂ a * pB₂ b * K₂ a b := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; ring

/-! ### Part 2: Counterexample 2A — Chain Bridge on `chain3Graph` (`A → B → C`) -/

/-- The 3-input partial-scope family `{P(B), P_A(B), P_A(C)}` on `chain3Graph` (`0 → 1 → 2`). -/
def bridgeInputs : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {({1}, ∅), ({1}, {0}), ({2}, {0})}

/-- Helper: evaluate `M.Q S obs` on a Markovian (`U = Empty`) graph. -/
private lemma Q_empty_U {V : Type} [Fintype V] [DecidableEq V]
    {G : SemiMarkovianGraph V Empty} {D : ObsDomain V}
    (M : CausalModel G D) (S : Finset V) (obs : ObsAssign D) :
    M.Q S obs = ∏ v ∈ S, M.pV v obs (fun u => u.elim) := by
  unfold CausalModel.Q
  rw [Finset.sum_eq_single (fun u : Empty => u.elim)
    (fun f _ hf => absurd (funext fun u => u.elim) hf)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

/-- Helper: explicit evaluation of `Q({1}, {0})`, `Q({1}, ∅)`, `Q({2}, {0})`, `Q({2}, ∅)` on `chain3Graph`. -/
private lemma chain3_QXY_formulas {D : ObsDomain (Fin 3)}
    (M : CausalModel chain3Graph D) (obs : ObsAssign D) :
    let lat0 : ∀ u : Empty, M.DomU u := fun u => u.elim
    let pA (a : D.Dom 0) : ℝ := M.pV 0 (Function.update obs 0 a) lat0
    let pBA (a : D.Dom 0) (b : D.Dom 1) : ℝ :=
      M.pV 1 (Function.update (Function.update obs 0 a) 1 b) lat0
    let pCB (b : D.Dom 1) (c : D.Dom 2) : ℝ :=
      M.pV 2 (Function.update (Function.update obs 1 b) 2 c) lat0
    M.QXY ({1} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs = pBA (obs 0) (obs 1) ∧
    M.QXY ({1} : Finset (Fin 3)) ∅ obs = ∑ a : D.Dom 0, pA a * pBA a (obs 1) ∧
    M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs =
      ∑ b : D.Dom 1, pBA (obs 0) b * pCB b (obs 2) ∧
    M.QXY ({2} : Finset (Fin 3)) ∅ obs =
      ∑ a : D.Dom 0, ∑ b : D.Dom 1, pA a * pBA a b * pCB b (obs 2) := by
  intro lat0 pA pBA pCB
  -- Locality helpers on chain3Graph
  have hp0 : ∀ o₁ o₂ : ObsAssign D, o₁ 0 = o₂ 0 → M.pV 0 o₁ lat0 = M.pV 0 o₂ lat0 := by
    intro o₁ o₂ h0
    apply M.pV_local 0 o₁ o₂ lat0 lat0 h0
    · intro w hw; simp [chain3Graph] at hw
    · intro u; exact u.elim
  have hp1 : ∀ o₁ o₂ : ObsAssign D, o₁ 0 = o₂ 0 → o₁ 1 = o₂ 1 →
      M.pV 1 o₁ lat0 = M.pV 1 o₂ lat0 := by
    intro o₁ o₂ h0 h1
    apply M.pV_local 1 o₁ o₂ lat0 lat0 h1
    · intro w hw; simp [chain3Graph] at hw; subst hw; exact h0
    · intro u; exact u.elim
  have hp2 : ∀ o₁ o₂ : ObsAssign D, o₁ 1 = o₂ 1 → o₁ 2 = o₂ 2 →
      M.pV 2 o₁ lat0 = M.pV 2 o₂ lat0 := by
    intro o₁ o₂ h1 h2
    apply M.pV_local 2 o₁ o₂ lat0 lat0 h2
    · intro w hw; simp [chain3Graph] at hw; subst hw; exact h1
    · intro u; exact u.elim
  have hsum2 : ∀ o : ObsAssign D, ∑ c : D.Dom 2, M.pV 2 (Function.update o 2 c) lat0 = 1 :=
    fun o => M.pV_sum_one 2 o lat0
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Q({1}, {0}) = pBA (obs 0) (obs 1)
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({1} : Finset (Fin 3)) ∪ {0}) = insert 2 ∅ := by decide
    have hs2 : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hs1, hs2, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    have hterm : ∀ c : D.Dom 2,
        M.Q ({1, 2} : Finset (Fin 3)) (Function.update obs 2 c) =
        pBA (obs 0) (obs 1) * M.pV 2 (Function.update obs 2 c) lat0 := by
      intro c
      rw [Q_empty_U, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
      congr 1
      apply hp1 <;> simp
    simp_rw [hterm, ← Finset.mul_sum, hsum2, mul_one]
  · -- 2. Q({1}, ∅) = ∑ a, pA a * pBA a (obs 1)
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({1} : Finset (Fin 3)) ∪ ∅) = insert 2 (insert 0 ∅) := by decide
    rw [hs1, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
      CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro a _
    have hterm : ∀ c : D.Dom 2,
        M.Q Finset.univ (Function.update (Function.update obs 0 a) 2 c) =
        (pA a * pBA a (obs 1)) * M.pV 2 (Function.update (Function.update obs 0 a) 2 c) lat0 := by
      intro c
      rw [Q_empty_U, Fin.prod_univ_three]
      have h0 : M.pV 0 (Function.update (Function.update obs 0 a) 2 c) lat0 = pA a :=
        hp0 _ _ (by simp)
      have h1 : M.pV 1 (Function.update (Function.update obs 0 a) 2 c) lat0 = pBA a (obs 1) :=
        hp1 _ _ (by simp) (by simp)
      rw [h0, h1]
    simp_rw [hterm, ← Finset.mul_sum, hsum2, mul_one]
  · -- 3. Q({2}, {0}) = ∑ b, pBA (obs 0) b * pCB b (obs 2)
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({2} : Finset (Fin 3)) ∪ {0}) = insert 1 ∅ := by decide
    have hs2 : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hs1, hs2, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro b _
    rw [Q_empty_U, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h1 : M.pV 1 (Function.update obs 1 b) lat0 = pBA (obs 0) b :=
      hp1 _ _ (by simp) (by simp)
    have h2 : M.pV 2 (Function.update obs 1 b) lat0 = pCB b (obs 2) :=
      hp2 _ _ (by simp) (by simp)
    rw [h1, h2]
  · -- 4. Q({2}, ∅) = ∑ a, ∑ b, pA a * pBA a b * pCB b (obs 2)
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({2} : Finset (Fin 3)) ∪ ∅) = insert 1 (insert 0 ∅) := by decide
    rw [hs1, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
      CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Q_empty_U, Fin.prod_univ_three]
    have h0 : M.pV 0 (Function.update (Function.update obs 0 a) 1 b) lat0 = pA a :=
      hp0 _ _ (by simp)
    have h1 : M.pV 1 (Function.update (Function.update obs 0 a) 1 b) lat0 = pBA a b :=
      hp1 _ _ (by simp) (by simp)
    have h2 : M.pV 2 (Function.update (Function.update obs 0 a) 1 b) lat0 = pCB b (obs 2) :=
      hp2 _ _ (by simp) (by simp)
    rw [h0, h1, h2]

/-- **Theorem (Chain-Bridge Identifiability on ALL Finite Domains — Even Without Positivity!)**:
    On `chain3Graph` (`A → B → C`), the 3-input family `bridgeInputs = {P(B), P_A(B), P_A(C)}`
    identifies `P(C) = Q({2}, ∅)` across **ALL** finite domains `Dom : ObsDomain (Fin 3)` and
    **ALL** compatible causal models (no positivity, no rank condition, no domain-size bound!). -/
theorem chain3_bridge_identifiable :
    PGIdentifiable chain3Graph bridgeInputs ({2} : Finset (Fin 3)) ∅ := by
  intro D M₁ M₂ _ _ heq obs
  have hf1 := chain3_QXY_formulas M₁ obs
  have hf2 := chain3_QXY_formulas M₂ obs
  rw [hf1.2.2.2, hf2.2.2.2]
  apply chain_bridge_associativity
  · -- Agreement on left marginal P(B) = Q({1}, ∅)
    intro b
    have h1 := (chain3_QXY_formulas M₁ (Function.update obs 1 b)).2.1
    have h2 := (chain3_QXY_formulas M₂ (Function.update obs 1 b)).2.1
    have hb := heq ({1}, ∅) (by simp [bridgeInputs]) (Function.update obs 1 b)
    rw [h1, h2] at hb
    simp only [Function.update_self] at hb
    convert hb using 2 with a _
    · congr 1
      · apply M₁.pV_local 0 _ _ _ _ (by simp) (fun w hw => by simp [chain3Graph] at hw) (fun u => u.elim)
      · apply M₁.pV_local 1 _ _ _ _ (by simp) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp) (fun u => u.elim)
    · congr 1
      · apply M₂.pV_local 0 _ _ _ _ (by simp) (fun w hw => by simp [chain3Graph] at hw) (fun u => u.elim)
      · apply M₂.pV_local 1 _ _ _ _ (by simp) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp) (fun u => u.elim)
  · -- Agreement on middle kernel P_A(B) = Q({1}, {0})
    intro a b
    let obs' := Function.update (Function.update obs 0 a) 1 b
    have h1 := (chain3_QXY_formulas M₁ obs').1
    have h2 := (chain3_QXY_formulas M₂ obs').1
    have hab := heq ({1}, {0}) (by simp [bridgeInputs]) obs'
    rw [h1, h2] at hab
    dsimp only at hab
    have h1eq : M₁.pV 1 (Function.update (Function.update obs' 0 (obs' 0)) 1 (obs' 1)) (fun u => u.elim) =
        M₁.pV 1 obs' (fun u => u.elim) :=
      M₁.pV_local 1 _ _ _ _ (by simp [obs']) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp [obs']) (fun u => u.elim)
    have h2eq : M₂.pV 1 (Function.update (Function.update obs' 0 (obs' 0)) 1 (obs' 1)) (fun u => u.elim) =
        M₂.pV 1 obs' (fun u => u.elim) :=
      M₂.pV_local 1 _ _ _ _ (by simp [obs']) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp [obs']) (fun u => u.elim)
    rw [h1eq, h2eq] at hab
    exact hab
  · -- Agreement on right composition P_A(C) = Q({2}, {0})
    intro a
    let obs' := Function.update obs 0 a
    have h1 := (chain3_QXY_formulas M₁ obs').2.2.1
    have h2 := (chain3_QXY_formulas M₂ obs').2.2.1
    have ha := heq ({2}, {0}) (by simp [bridgeInputs]) obs'
    rw [h1, h2] at ha
    convert ha using 2 with b _
    · congr 1
      · apply M₁.pV_local 1 _ _ _ _ (by simp [obs']) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp [obs']) (fun u => u.elim)
      · apply M₁.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp [obs']) (fun u => u.elim)
    · congr 1
      · apply M₂.pV_local 1 _ _ _ _ (by simp [obs']) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp [obs']) (fun u => u.elim)
      · apply M₂.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by simp [chain3Graph] at hw; subst hw; simp [obs']) (fun u => u.elim)

/-- **Theorem (Complete Failure of Every Proper Horizon for `bridgeInputs` — Even on Binary Domains!)**:
    From `bridgeInputs = {P(B), P_A(B), P_A(C)}` on `chain3Graph`:
    1. Neither `Q[{0}] = P(A)` nor `Q[{2}] = P_B(C)` is identifiable — even on binary domains!
    2. Consequently, NONE of the proper horizons `H ∈ {{1, 2}, {0, 2}, {0, 1, 2}}` has an identifiable
       horizon distribution `Q(H, ∅)` — even on binary domains! -/
theorem chain3_bridge_all_proper_horizons_fail :
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs ({1, 2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs ({0, 2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs ({0, 1, 2} : Finset (Fin 3)) ∅ := by
  have hno0 : ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs
      ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by
    have hcomp : ({1, 2} : Finset (Fin 3)) = Finset.univ \ {0} := by decide
    rw [hcomp]
    apply not_QPGIdentifiableOn_bin_of_no_parent_covering
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact chain3Graph.mem_ccompOf_self (by simp)
    · intro p hp; simp only [bridgeInputs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
  have hno2 : ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs
      ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) := by
    have hcomp : ({0, 1} : Finset (Fin 3)) = Finset.univ \ {2} := by decide
    rw [hcomp]
    apply not_QPGIdentifiableOn_bin_of_no_parent_covering
    · refine ⟨⟨2, by simp⟩, fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact chain3Graph.mem_ccompOf_self (by simp)
    · intro p hp; simp only [bridgeInputs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · rintro ⟨h1, _⟩; exact absurd (h1 (Finset.mem_singleton_self 2)) (by decide)
      · rintro ⟨h1, _⟩; exact absurd (h1 (Finset.mem_singleton_self 2)) (by decide)
      · rintro ⟨_, h2⟩
        have h1pa : (1 : Fin 3) ∈ paOut chain3Graph {2} := by
          simp [paOut, chain3Graph]
        exact absurd (h2 h1pa) (by decide)
  have hno12 : ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs
      ({1, 2} : Finset (Fin 3)) ∅ := by
    intro h12
    apply hno2
    intro M₁ M₂ hpos₁ hpos₂ heq obs
    have hsingle := chain3_nonancestral_single_input_identifies_QS.2 (binObsDom (Fin 3)) M₁ M₂ hpos₁ hpos₂
    apply hsingle
    · intro p hp o; rw [Finset.mem_singleton.mp hp]; exact h12 M₁ M₂ hpos₁ hpos₂ heq o
  have hno02 : ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs
      ({0, 2} : Finset (Fin 3)) ∅ := by
    intro h02
    apply hno0
    intro M₁ M₂ hpos₁ hpos₂ heq obs
    -- P(A) = Q({0}, {1, 2}) = Q({0}, ∅) = sumOver {2} Q({0, 2}, ∅)
    have hstep : ∀ M : CausalModel chain3Graph (binObsDom (Fin 3)),
        M.QXY ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) obs =
        CausalModel.sumOver ({2} : Finset (Fin 3)) (M.QXY ({0, 2} : Finset (Fin 3)) ∅) obs := by
      intro M
      have h1 : M.QXY ({0} : Finset (Fin 3)) ∅ obs = M.QXY ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) obs :=
        QXY_add_nonanc_intervention M (X := {0}) (Y := ∅) (v := 1) (by decide) (by decide) obs
      have h2 : M.QXY ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) obs =
          M.QXY ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) obs := by
        have hins : ({1, 2} : Finset (Fin 3)) = insert 2 {1} := by decide
        rw [hins]
        exact QXY_add_nonanc_intervention M (X := {0}) (Y := {1}) (v := 2) (by decide) (by decide) obs
      rw [← h2, ← h1]
      have hsub : ({0, 2} : Finset (Fin 3)) \ {2} = {0} := by decide
      rw [← hsub, ← QXY_marginal M (X := {0, 2}) (Y := ∅) (Z := {2}) (by decide) (by decide) obs]
    rw [hstep M₁, hstep M₂]
    exact CausalModel.sumOver_congr (fun o _ => h02 M₁ M₂ hpos₁ hpos₂ heq o)
  have hno012 : ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) bridgeInputs
      ({0, 1, 2} : Finset (Fin 3)) ∅ := by
    intro h012
    apply hno02
    intro M₁ M₂ hpos₁ hpos₂ heq obs
    have hsub : ({0, 1, 2} : Finset (Fin 3)) \ {1} = {0, 2} := by decide
    rw [← hsub, ← QXY_marginal M₁ (X := {0, 1, 2}) (Y := ∅) (Z := {1}) (by decide) (by decide) obs,
        ← QXY_marginal M₂ (X := {0, 1, 2}) (Y := ∅) (Z := {1}) (by decide) (by decide) obs]
    exact CausalModel.sumOver_congr (fun o _ => h012 M₁ M₂ hpos₁ hpos₂ heq o)
  exact ⟨hno0, hno2, hno12, hno02, hno012⟩

/-- Helper constructor for binary positive models on `chain3Graph`:
    `pA = P(A = false)`, `pBA a = P(B = false | A = a)`, `pCB b = P(C = false | B = b)`. -/
private noncomputable def mkChain3Bin (pA : ℝ) (pBA pCB : Bool → ℝ)
    (hpA : 0 < pA ∧ pA < 1)
    (hpBA : ∀ a, 0 < pBA a ∧ pBA a < 1)
    (hpCB : ∀ b, 0 < pCB b ∧ pCB b < 1) :
    CausalModel chain3Graph (binObsDom (Fin 3)) where
  DomU u := u.elim
  finU u := u.elim
  decU u := u.elim
  nonemptyU u := u.elim
  pU u := u.elim
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v obs _ :=
    match v with
    | ⟨0, _⟩ => if obs 0 = false then pA else 1 - pA
    | ⟨1, _⟩ => if obs 1 = false then pBA (obs 0) else 1 - pBA (obs 0)
    | ⟨2, _⟩ => if obs 2 = false then pCB (obs 1) else 1 - pCB (obs 1)
  pV_nonneg v obs _ := by
    fin_cases v
    · dsimp only; split_ifs <;> linarith [hpA.1, hpA.2]
    · dsimp only; split_ifs <;> linarith [(hpBA (obs 0)).1, (hpBA (obs 0)).2]
    · dsimp only; split_ifs <;> linarith [(hpCB (obs 1)).1, (hpCB (obs 1)).2]
  pV_local v obs₁ obs₂ _ _ hv hpa _ := by
    fin_cases v
    · have hv' : obs₁ 0 = obs₂ 0 := hv; dsimp only; rw [hv']
    · have hv' : obs₁ 1 = obs₂ 1 := hv
      have h0 : obs₁ 0 = obs₂ 0 := hpa 0 (by simp [chain3Graph])
      dsimp only; rw [hv', h0]
    · have hv' : obs₁ 2 = obs₂ 2 := hv
      have h1 : obs₁ 1 = obs₂ 1 := hpa 1 (by simp [chain3Graph])
      dsimp only; rw [hv', h1]
  pV_sum_one v obs _ := by
    fin_cases v <;> (rw [Fintype.sum_bool]; simp [Function.update_self])

private lemma mkChain3Bin_pos {pA : ℝ} {pBA pCB : Bool → ℝ}
    (hpA : 0 < pA ∧ pA < 1) (hpBA : ∀ a, 0 < pBA a ∧ pBA a < 1)
    (hpCB : ∀ b, 0 < pCB b ∧ pCB b < 1) :
    (mkChain3Bin pA pBA pCB hpA hpBA hpCB).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [Q_empty_U, Fin.prod_univ_three]
  apply mul_pos (mul_pos _ _) _
  · dsimp only [mkChain3Bin]; split_ifs <;> linarith [hpA.1, hpA.2]
  · dsimp only [mkChain3Bin]; split_ifs <;> linarith [(hpBA (obs 0)).1, (hpBA (obs 0)).2]
  · dsimp only [mkChain3Bin]; split_ifs <;> linarith [(hpCB (obs 1)).1, (hpCB (obs 1)).2]

/-- **Theorem (Strict 3-Way Cooperation / Minimality of `bridgeInputs`)**:
    Removing ANY SINGLE input from `bridgeInputs = {P(B), P_A(B), P_A(C)}` makes `P(C)`
    unidentifiable — even on binary domains! -/
theorem chain3_bridge_minimal :
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) {({1}, {0}), ({2}, {0})} ({2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) {({1}, ∅), ({2}, {0})} ({2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn chain3Graph (binObsDom (Fin 3)) {({1}, ∅), ({1}, {0})} ({2} : Finset (Fin 3)) ∅ := by
  let obs₀ : ObsAssign (binObsDom (Fin 3)) := fun _ => false
  refine ⟨?_, ?_, ?_⟩
  · -- Drop P(B): vary pA ∈ {1/3, 2/3} with pBA = (1/4, 3/4), pCB = (1/4, 3/4)
    intro hid
    let pBA : Bool → ℝ := fun a => if a = false then 1/4 else 3/4
    let pCB : Bool → ℝ := fun b => if b = false then 1/4 else 3/4
    have hpBA : ∀ a, 0 < pBA a ∧ pBA a < 1 := fun a => by cases a <;> norm_num [pBA]
    have hpCB : ∀ b, 0 < pCB b ∧ pCB b < 1 := fun b => by cases b <;> norm_num [pCB]
    let M₁ := mkChain3Bin (1/3) pBA pCB (by norm_num) hpBA hpCB
    let M₂ := mkChain3Bin (2/3) pBA pCB (by norm_num) hpBA hpCB
    have hagree : ∀ p ∈ ({({1}, {0}), ({2}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [(chain3_QXY_formulas M₁ obs).1, (chain3_QXY_formulas M₂ obs).1]
        rfl
      · rw [(chain3_QXY_formulas M₁ obs).2.2.1, (chain3_QXY_formulas M₂ obs).2.2.1]
        rfl
    have hdiff := hid M₁ M₂ (mkChain3Bin_pos _ _ _) (mkChain3Bin_pos _ _ _) hagree obs₀
    rw [(chain3_QXY_formulas M₁ obs₀).2.2.2, (chain3_QXY_formulas M₂ obs₀).2.2.2] at hdiff
    simp [M₁, M₂, mkChain3Bin, pBA, pCB, obs₀] at hdiff
    norm_num at hdiff
  · -- Drop P_A(B): fix P(B=false) = 1/2 and P_A(C=false) = 1/2, vary P(C=false)!
    -- M₁: pA = 1/2, pBA = (1/2, 1/2), pCB = (1/2, 1/2) => P(B=f)=1/2, P_A(C=f)=1/2, P(C=f)=1/2.
    -- M₂: pA = 1/2, pBA = (1/4, 3/4), pCB = (1/3, 2/3)? Wait: need P_a(C=f) = 1/2 for BOTH a!
    -- Wait: with pA = 1/2, if pCB(f) = 1/3, pCB(t) = 2/3, then for P_a(C=f) = 1/2 we need pBA(a) = 1/2!
    -- Instead make P_a(C=f) CONSTANT in a AND ≠ 1/2? No! Make P_a(C=f) EQUAL in M₁ and M₂:
    -- M₁: pA = 1/4, pBA = (1/3, 2/3) => P(B=f) = 1/4*1/3 + 3/4*2/3 = 7/12.
    --     pCB = (1/4, 3/4) => P_{a=f}(C=f) = 1/3*1/4 + 2/3*3/4 = 7/12, P_{a=t}(C=f) = 2/3*1/4 + 1/3*3/4 = 5/12.
    --     P(C=f) = 1/4*7/12 + 3/4*5/12 = 22/48 = 11/24.
    -- M₂: pA = 3/4, pBA' = (2/3, 1/3) => P(B=f) = 3/4*2/3 + 1/4*1/3 = 7/12 (SAME P(B)!).
    --     pCB' = (3/4, 1/4) => P_{a=f}(C=f) = 2/3*3/4 + 1/3*1/4 = 7/12 (SAME!),
    --                          P_{a=t}(C=f) = 1/3*3/4 + 2/3*1/4 = 5/12 (SAME!).
    --     P(C=f) = 3/4*7/12 + 1/4*5/12 = 26/48 = 13/24 ≠ 11/24!!
    intro hid
    let pBA₁ : Bool → ℝ := fun a => if a = false then 1/3 else 2/3
    let pCB₁ : Bool → ℝ := fun b => if b = false then 1/4 else 3/4
    let pBA₂ : Bool → ℝ := fun a => if a = false then 2/3 else 1/3
    let pCB₂ : Bool → ℝ := fun b => if b = false then 3/4 else 1/4
    have hpBA₁ : ∀ a, 0 < pBA₁ a ∧ pBA₁ a < 1 := fun a => by cases a <;> norm_num [pBA₁]
    have hpCB₁ : ∀ b, 0 < pCB₁ b ∧ pCB₁ b < 1 := fun b => by cases b <;> norm_num [pCB₁]
    have hpBA₂ : ∀ a, 0 < pBA₂ a ∧ pBA₂ a < 1 := fun a => by cases a <;> norm_num [pBA₂]
    have hpCB₂ : ∀ b, 0 < pCB₂ b ∧ pCB₂ b < 1 := fun b => by cases b <;> norm_num [pCB₂]
    let M₁ := mkChain3Bin (1/4) pBA₁ pCB₁ (by norm_num) hpBA₁ hpCB₁
    let M₂ := mkChain3Bin (3/4) pBA₂ pCB₂ (by norm_num) hpBA₂ hpCB₂
    have hagree : ∀ p ∈ ({({1}, ∅), ({2}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [(chain3_QXY_formulas M₁ obs).2.1, (chain3_QXY_formulas M₂ obs).2.1]
        cases h1 : obs 1 <;> simp [M₁, M₂, mkChain3Bin, pBA₁, pBA₂] <;> norm_num
      · rw [(chain3_QXY_formulas M₁ obs).2.2.1, (chain3_QXY_formulas M₂ obs).2.2.1]
        cases h0 : obs 0 <;> cases h2 : obs 2 <;>
          simp [M₁, M₂, mkChain3Bin, pBA₁, pCB₁, pBA₂, pCB₂] <;> norm_num
    have hdiff := hid M₁ M₂ (mkChain3Bin_pos _ _ _) (mkChain3Bin_pos _ _ _) hagree obs₀
    rw [(chain3_QXY_formulas M₁ obs₀).2.2.2, (chain3_QXY_formulas M₂ obs₀).2.2.2] at hdiff
    simp [M₁, M₂, mkChain3Bin, pBA₁, pCB₁, pBA₂, pCB₂, obs₀] at hdiff
    norm_num at hdiff
  · -- Drop P_A(C): vary pCB ∈ {1/3, 2/3} with identical pA, pBA!
    intro hid
    let pBA : Bool → ℝ := fun _ => 1/2
    let M₁ := mkChain3Bin (1/2) pBA (fun _ => 1/3) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    let M₂ := mkChain3Bin (1/2) pBA (fun _ => 2/3) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    have hagree : ∀ p ∈ ({({1}, ∅), ({1}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [(chain3_QXY_formulas M₁ obs).2.1, (chain3_QXY_formulas M₂ obs).2.1]
        rfl
      · rw [(chain3_QXY_formulas M₁ obs).1, (chain3_QXY_formulas M₂ obs).1]
        rfl
    have hdiff := hid M₁ M₂ (mkChain3Bin_pos _ _ _) (mkChain3Bin_pos _ _ _) hagree obs₀
    rw [(chain3_QXY_formulas M₁ obs₀).2.2.2, (chain3_QXY_formulas M₂ obs₀).2.2.2] at hdiff
    simp [M₁, M₂, mkChain3Bin, pBA, obs₀] at hdiff
    norm_num at hdiff

/-! ### Part 3: Counterexample 2B — Collider Bilinear Associativity on `collider3Graph` (`A → C ← B`) -/

/-- 3-node Markovian collider `A → C ← B` (`0 = A, 1 = B, 2 = C`, no bidirected edges). -/
def collider3Graph : SemiMarkovianGraph (Fin 3) Empty where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin 3,
        Relation.TransGen (fun x y : Fin 3 => (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2)) a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 => rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih => rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- The 3-input partial-scope family `{P_{A, B}(C), P_A(C), P_B(C)}` on `collider3Graph`.
    Remarkably, NO input ever observes `A` or `B`! -/
def colliderInputs : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {({2}, {0, 1}), ({2}, {0}), ({2}, {1})}

/-- Helper: explicit evaluation of `Q({2}, {0, 1})`, `Q({2}, {1})`, `Q({2}, {0})`, `Q({2}, ∅)` on `collider3Graph`. -/
private lemma collider3_QXY_formulas {D : ObsDomain (Fin 3)}
    (M : CausalModel collider3Graph D) (obs : ObsAssign D) :
    let lat0 : ∀ u : Empty, M.DomU u := fun u => u.elim
    let pA (a : D.Dom 0) : ℝ := M.pV 0 (Function.update obs 0 a) lat0
    let pB (b : D.Dom 1) : ℝ := M.pV 1 (Function.update obs 1 b) lat0
    let K (a : D.Dom 0) (b : D.Dom 1) : ℝ :=
      M.pV 2 (Function.update (Function.update obs 0 a) 1 b) lat0
    M.QXY ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) obs = K (obs 0) (obs 1) ∧
    M.QXY ({2} : Finset (Fin 3)) ({1} : Finset (Fin 3)) obs = ∑ a : D.Dom 0, pA a * K a (obs 1) ∧
    M.QXY ({2} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs = ∑ b : D.Dom 1, pB b * K (obs 0) b ∧
    M.QXY ({2} : Finset (Fin 3)) ∅ obs = ∑ a : D.Dom 0, ∑ b : D.Dom 1, pA a * pB b * K a b := by
  intro lat0 pA pB K
  have hp0 : ∀ o₁ o₂ : ObsAssign D, o₁ 0 = o₂ 0 → M.pV 0 o₁ lat0 = M.pV 0 o₂ lat0 := by
    intro o₁ o₂ h0
    apply M.pV_local 0 o₁ o₂ lat0 lat0 h0
    · intro w hw; simp [collider3Graph] at hw
    · intro u; exact u.elim
  have hp1 : ∀ o₁ o₂ : ObsAssign D, o₁ 1 = o₂ 1 → M.pV 1 o₁ lat0 = M.pV 1 o₂ lat0 := by
    intro o₁ o₂ h1
    apply M.pV_local 1 o₁ o₂ lat0 lat0 h1
    · intro w hw; simp [collider3Graph] at hw
    · intro u; exact u.elim
  have hp2 : ∀ o₁ o₂ : ObsAssign D, o₁ 0 = o₂ 0 → o₁ 1 = o₂ 1 → o₁ 2 = o₂ 2 →
      M.pV 2 o₁ lat0 = M.pV 2 o₂ lat0 := by
    intro o₁ o₂ h0 h1 h2
    apply M.pV_local 2 o₁ o₂ lat0 lat0 h2
    · intro w hw; simp [collider3Graph] at hw; rcases hw with rfl | rfl; exact h0; exact h1
    · intro u; exact u.elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Q({2}, {0, 1}) = K (obs 0) (obs 1)
    have hcomp : ({0, 1} : Finset (Fin 3)) = Finset.univ \ {2} := by decide
    rw [hcomp, M.QXY_eq_Q_of_compl, Q_empty_U, Finset.prod_singleton]
    exact hp2 _ _ (by simp) (by simp) (by simp)
  · -- 2. Q({2}, {1}) = ∑ a, pA a * K a (obs 1)
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({2} : Finset (Fin 3)) ∪ {1}) = insert 0 ∅ := by decide
    have hs2 : Finset.univ \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
    rw [hs1, hs2, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro a _
    rw [Q_empty_U, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    congr 1
    exact hp2 _ _ (by simp) (by simp) (by simp)
  · -- 3. Q({2}, {0}) = ∑ b, pB b * K (obs 0) b
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({2} : Finset (Fin 3)) ∪ {0}) = insert 1 ∅ := by decide
    have hs2 : Finset.univ \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
    rw [hs1, hs2, CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro b _
    rw [Q_empty_U, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    congr 1
    exact hp2 _ _ (by simp) (by simp) (by simp)
  · -- 4. Q({2}, ∅) = ∑ a, ∑ b, pA a * pB b * K a b
    rw [M.QXY_eq_sumOver]
    have hs1 : Finset.univ \ (({2} : Finset (Fin 3)) ∪ ∅) = insert 1 (insert 0 ∅) := by decide
    rw [hs1, Finset.sdiff_empty, CausalModel.sumOver_insert (by decide),
      CausalModel.sumOver_insert (by simp), CausalModel.sumOver_empty]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Q_empty_U, Fin.prod_univ_three]
    have h0 : M.pV 0 (Function.update (Function.update obs 0 a) 1 b) lat0 = pA a :=
      hp0 _ _ (by simp)
    have h1 : M.pV 1 (Function.update (Function.update obs 0 a) 1 b) lat0 = pB b :=
      hp1 _ _ (by simp)
    rw [h0, h1]

/-- **Theorem (Collider Bilinear Identifiability on ALL Finite Domains — Even Without Positivity!)**:
    On `collider3Graph` (`A → C ← B`), the 3-input family `colliderInputs = {P_{A, B}(C), P_A(C), P_B(C)}`
    identifies `P(C) = Q({2}, ∅)` across **ALL** finite domains — even though NO input ever
    observes `A` or `B`! -/
theorem collider3_bilinear_identifiable :
    PGIdentifiable collider3Graph colliderInputs ({2} : Finset (Fin 3)) ∅ := by
  intro D M₁ M₂ _ _ heq obs
  have hf1 := collider3_QXY_formulas M₁ obs
  have hf2 := collider3_QXY_formulas M₂ obs
  rw [hf1.2.2.2, hf2.2.2.2]
  apply bilinear_associativity
  · -- Agreement on K(a, b) = Q({2}, {0, 1})
    intro a b
    let obs' := Function.update (Function.update obs 0 a) 1 b
    have h1 := (collider3_QXY_formulas M₁ obs').1
    have h2 := (collider3_QXY_formulas M₂ obs').1
    have hab := heq ({2}, {0, 1}) (by simp [colliderInputs]) obs'
    rw [h1, h2] at hab
    dsimp only at hab
    have h1eq : M₁.pV 2 (Function.update (Function.update obs' 0 (obs' 0)) 1 (obs' 1)) (fun u => u.elim) =
        M₁.pV 2 obs' (fun u => u.elim) :=
      M₁.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by
        simp [collider3Graph] at hw; rcases hw with rfl | rfl <;> simp [obs']) (fun u => u.elim)
    have h2eq : M₂.pV 2 (Function.update (Function.update obs' 0 (obs' 0)) 1 (obs' 1)) (fun u => u.elim) =
        M₂.pV 2 obs' (fun u => u.elim) :=
      M₂.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by
        simp [collider3Graph] at hw; rcases hw with rfl | rfl <;> simp [obs']) (fun u => u.elim)
    rw [h1eq, h2eq] at hab
    exact hab
  · -- Agreement on left contraction P_B(C) = Q({2}, {1})
    intro b
    let obs' := Function.update obs 1 b
    have h1 := (collider3_QXY_formulas M₁ obs').2.1
    have h2 := (collider3_QXY_formulas M₂ obs').2.1
    have hb := heq ({2}, {1}) (by simp [colliderInputs]) obs'
    rw [h1, h2] at hb
    convert hb using 2 with a _
    · congr 1
      · apply M₁.pV_local 0 _ _ _ _ (by simp [obs']) (fun w hw => by simp [collider3Graph] at hw) (fun u => u.elim)
      · apply M₁.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by
          simp [collider3Graph] at hw; rcases hw with rfl | rfl <;> simp [obs']) (fun u => u.elim)
    · congr 1
      · apply M₂.pV_local 0 _ _ _ _ (by simp [obs']) (fun w hw => by simp [collider3Graph] at hw) (fun u => u.elim)
      · apply M₂.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by
          simp [collider3Graph] at hw; rcases hw with rfl | rfl <;> simp [obs']) (fun u => u.elim)
  · -- Agreement on right contraction P_A(C) = Q({2}, {0})
    intro a
    let obs' := Function.update obs 0 a
    have h1 := (collider3_QXY_formulas M₁ obs').2.2.1
    have h2 := (collider3_QXY_formulas M₂ obs').2.2.1
    have ha := heq ({2}, {0}) (by simp [colliderInputs]) obs'
    rw [h1, h2] at ha
    convert ha using 2 with b _
    · congr 1
      · apply M₁.pV_local 1 _ _ _ _ (by simp [obs']) (fun w hw => by simp [collider3Graph] at hw) (fun u => u.elim)
      · apply M₁.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by
          simp [collider3Graph] at hw; rcases hw with rfl | rfl <;> simp [obs']) (fun u => u.elim)
    · congr 1
      · apply M₂.pV_local 1 _ _ _ _ (by simp [obs']) (fun w hw => by simp [collider3Graph] at hw) (fun u => u.elim)
      · apply M₂.pV_local 2 _ _ _ _ (by simp [obs']) (fun w hw => by
          simp [collider3Graph] at hw; rcases hw with rfl | rfl <;> simp [obs']) (fun u => u.elim)

/-- **Theorem (Complete Failure of Every Proper Horizon for `colliderInputs` — Even on Binary Domains!)**:
    From `colliderInputs = {P_{A, B}(C), P_A(C), P_B(C)}` on `collider3Graph`:
    1. Neither `Q[{0}] = P(A)` nor `Q[{1}] = P(B)` is identifiable — even on binary domains!
    2. Consequently, NONE of the proper horizons `H ∈ {{0, 2}, {1, 2}, {0, 1, 2}}` has an identifiable
       horizon distribution `Q(H, ∅)` — even on binary domains! -/
theorem collider3_bilinear_all_proper_horizons_fail :
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) ∧
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs ({0, 2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs ({1, 2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs ({0, 1, 2} : Finset (Fin 3)) ∅ := by
  have hno0 : ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs
      ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by
    have hcomp : ({1, 2} : Finset (Fin 3)) = Finset.univ \ {0} := by decide
    rw [hcomp]
    apply not_QPGIdentifiableOn_bin_of_no_parent_covering
    · refine ⟨⟨0, by simp⟩, fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact collider3Graph.mem_ccompOf_self (by simp)
    · intro p hp; simp only [colliderInputs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
  have hno1 : ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs
      ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) := by
    have hcomp : ({0, 2} : Finset (Fin 3)) = Finset.univ \ {1} := by decide
    rw [hcomp]
    apply not_QPGIdentifiableOn_bin_of_no_parent_covering
    · refine ⟨⟨1, by simp⟩, fun a ha b hb => ?_⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact collider3Graph.mem_ccompOf_self (by simp)
    · intro p hp; simp only [colliderInputs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
  have hno02 : ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs
      ({0, 2} : Finset (Fin 3)) ∅ := by
    intro h02
    apply hno0
    intro M₁ M₂ hpos₁ hpos₂ heq obs
    have hstep : ∀ M : CausalModel collider3Graph (binObsDom (Fin 3)),
        M.QXY ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) obs =
        CausalModel.sumOver ({2} : Finset (Fin 3)) (M.QXY ({0, 2} : Finset (Fin 3)) ∅) obs := by
      intro M
      have h1 : M.QXY ({0} : Finset (Fin 3)) ∅ obs = M.QXY ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) obs :=
        QXY_add_nonanc_intervention M (X := {0}) (Y := ∅) (v := 1) (by decide) (by decide) obs
      have h2 : M.QXY ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) obs =
          M.QXY ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) obs := by
        have hins : ({1, 2} : Finset (Fin 3)) = insert 2 {1} := by decide
        rw [hins]
        exact QXY_add_nonanc_intervention M (X := {0}) (Y := {1}) (v := 2) (by decide) (by decide) obs
      rw [← h2, ← h1]
      have hsub : ({0, 2} : Finset (Fin 3)) \ {2} = {0} := by decide
      rw [← hsub, ← QXY_marginal M (X := {0, 2}) (Y := ∅) (Z := {2}) (by decide) (by decide) obs]
    rw [hstep M₁, hstep M₂]
    exact CausalModel.sumOver_congr (fun o _ => h02 M₁ M₂ hpos₁ hpos₂ heq o)
  have hno12 : ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs
      ({1, 2} : Finset (Fin 3)) ∅ := by
    intro h12
    apply hno1
    intro M₁ M₂ hpos₁ hpos₂ heq obs
    have hstep : ∀ M : CausalModel collider3Graph (binObsDom (Fin 3)),
        M.QXY ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) obs =
        CausalModel.sumOver ({2} : Finset (Fin 3)) (M.QXY ({1, 2} : Finset (Fin 3)) ∅) obs := by
      intro M
      have h1 : M.QXY ({1} : Finset (Fin 3)) ∅ obs = M.QXY ({1} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs :=
        QXY_add_nonanc_intervention M (X := {1}) (Y := ∅) (v := 0) (by decide) (by decide) obs
      have h2 : M.QXY ({1} : Finset (Fin 3)) ({0} : Finset (Fin 3)) obs =
          M.QXY ({1} : Finset (Fin 3)) ({0, 2} : Finset (Fin 3)) obs := by
        have hins : ({0, 2} : Finset (Fin 3)) = insert 2 {0} := by decide
        rw [hins]
        exact QXY_add_nonanc_intervention M (X := {1}) (Y := {0}) (v := 2) (by decide) (by decide) obs
      rw [← h2, ← h1]
      have hsub : ({1, 2} : Finset (Fin 3)) \ {2} = {1} := by decide
      rw [← hsub, ← QXY_marginal M (X := {1, 2}) (Y := ∅) (Z := {2}) (by decide) (by decide) obs]
    rw [hstep M₁, hstep M₂]
    exact CausalModel.sumOver_congr (fun o _ => h12 M₁ M₂ hpos₁ hpos₂ heq o)
  have hno012 : ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) colliderInputs
      ({0, 1, 2} : Finset (Fin 3)) ∅ := by
    intro h012
    apply hno02
    intro M₁ M₂ hpos₁ hpos₂ heq obs
    have hsub : ({0, 1, 2} : Finset (Fin 3)) \ {1} = {0, 2} := by decide
    rw [← hsub, ← QXY_marginal M₁ (X := {0, 1, 2}) (Y := ∅) (Z := {1}) (by decide) (by decide) obs,
        ← QXY_marginal M₂ (X := {0, 1, 2}) (Y := ∅) (Z := {1}) (by decide) (by decide) obs]
    exact CausalModel.sumOver_congr (fun o _ => h012 M₁ M₂ hpos₁ hpos₂ heq o)
  exact ⟨hno0, hno1, hno02, hno12, hno012⟩

/-- Helper constructor for binary positive models on `collider3Graph`. -/
private noncomputable def mkCollider3Bin (pA pB : ℝ) (pC : Bool → Bool → ℝ)
    (hpA : 0 < pA ∧ pA < 1) (hpB : 0 < pB ∧ pB < 1)
    (hpC : ∀ a b, 0 < pC a b ∧ pC a b < 1) :
    CausalModel collider3Graph (binObsDom (Fin 3)) where
  DomU u := u.elim
  finU u := u.elim
  decU u := u.elim
  nonemptyU u := u.elim
  pU u := u.elim
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v obs _ :=
    match v with
    | ⟨0, _⟩ => if obs 0 = false then pA else 1 - pA
    | ⟨1, _⟩ => if obs 1 = false then pB else 1 - pB
    | ⟨2, _⟩ => if obs 2 = false then pC (obs 0) (obs 1) else 1 - pC (obs 0) (obs 1)
  pV_nonneg v obs _ := by
    fin_cases v
    · dsimp only; split_ifs <;> linarith [hpA.1, hpA.2]
    · dsimp only; split_ifs <;> linarith [hpB.1, hpB.2]
    · dsimp only; split_ifs <;> linarith [(hpC (obs 0) (obs 1)).1, (hpC (obs 0) (obs 1)).2]
  pV_local v obs₁ obs₂ _ _ hv hpa _ := by
    fin_cases v
    · have hv' : obs₁ 0 = obs₂ 0 := hv; dsimp only; rw [hv']
    · have hv' : obs₁ 1 = obs₂ 1 := hv; dsimp only; rw [hv']
    · have hv' : obs₁ 2 = obs₂ 2 := hv
      have h0 : obs₁ 0 = obs₂ 0 := hpa 0 (by simp [collider3Graph])
      have h1 : obs₁ 1 = obs₂ 1 := hpa 1 (by simp [collider3Graph])
      dsimp only; rw [hv', h0, h1]
  pV_sum_one v obs _ := by
    fin_cases v <;> (rw [Fintype.sum_bool]; simp [Function.update_self])

private lemma mkCollider3Bin_pos {pA pB : ℝ} {pC : Bool → Bool → ℝ}
    (hpA : 0 < pA ∧ pA < 1) (hpB : 0 < pB ∧ pB < 1)
    (hpC : ∀ a b, 0 < pC a b ∧ pC a b < 1) :
    (mkCollider3Bin pA pB pC hpA hpB hpC).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [Q_empty_U, Fin.prod_univ_three]
  apply mul_pos (mul_pos _ _) _
  · dsimp only [mkCollider3Bin]; split_ifs <;> linarith [hpA.1, hpA.2]
  · dsimp only [mkCollider3Bin]; split_ifs <;> linarith [hpB.1, hpB.2]
  · dsimp only [mkCollider3Bin]; split_ifs <;> linarith [(hpC (obs 0) (obs 1)).1, (hpC (obs 0) (obs 1)).2]

/-- **Theorem (Strict 3-Way Cooperation / Minimality of `colliderInputs`)**:
    Removing ANY SINGLE input from `colliderInputs = {P_{A, B}(C), P_A(C), P_B(C)}` makes `P(C)`
    unidentifiable — even on binary domains! -/
theorem collider3_bilinear_minimal :
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) {({2}, {0}), ({2}, {1})} ({2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) {({2}, {0, 1}), ({2}, {1})} ({2} : Finset (Fin 3)) ∅ ∧
    ¬ PGIdentifiableOn collider3Graph (binObsDom (Fin 3)) {({2}, {0, 1}), ({2}, {0})} ({2} : Finset (Fin 3)) ∅ := by
  let obs₀ : ObsAssign (binObsDom (Fin 3)) := fun _ => false
  refine ⟨?_, ?_, ?_⟩
  · -- Drop P_{A,B}(C):
    -- M₁: pA = 1/4, pB = 1/4, K₁ = [[1/2, 1/2], [1/2, 1/2]]? No, we need different P(C) with same P_A(C), P_B(C)!
    -- Take pA₁ = 1/4, pB₁ = 1/4, K₁(f,f)=1/4, K₁(f,t)=3/4, K₁(t,f)=3/4, K₁(t,t)=1/4:
    --   P_A1(f) = 1/4*1/4 + 3/4*3/4 = 10/16 = 5/8; P_A1(t) = 1/4*3/4 + 3/4*1/4 = 6/16 = 3/8.
    --   P_B1(f) = 5/8; P_B1(t) = 3/8.
    --   P1(C=f) = 1/4*5/8 + 3/4*3/8 = 14/32 = 7/16.
    -- Take pA₂ = 3/4, pB₂ = 3/4, K₂(f,f)=3/4, K₂(f,t)=1/4, K₂(t,f)=1/4, K₂(t,t)=3/4:
    --   P_A2(f) = 3/4*3/4 + 1/4*1/4 = 10/16 = 5/8 (SAME!); P_A2(t) = 3/4*1/4 + 1/4*3/4 = 3/8 (SAME!).
    --   P_B2(f) = 5/8 (SAME!); P_B2(t) = 3/8 (SAME!).
    --   P2(C=f) = 3/4*5/8 + 1/4*3/8 = 18/32 = 9/16 ≠ 7/16!!
    intro hid
    let K₁ : Bool → Bool → ℝ := fun a b => if a = b then 1/4 else 3/4
    let K₂ : Bool → Bool → ℝ := fun a b => if a = b then 3/4 else 1/4
    have hK₁ : ∀ a b, 0 < K₁ a b ∧ K₁ a b < 1 := fun a b => by cases a <;> cases b <;> norm_num [K₁]
    have hK₂ : ∀ a b, 0 < K₂ a b ∧ K₂ a b < 1 := fun a b => by cases a <;> cases b <;> norm_num [K₂]
    let M₁ := mkCollider3Bin (1/4) (1/4) K₁ (by norm_num) (by norm_num) hK₁
    let M₂ := mkCollider3Bin (3/4) (3/4) K₂ (by norm_num) (by norm_num) hK₂
    have hagree : ∀ p ∈ ({({2}, {0}), ({2}, {1})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [(collider3_QXY_formulas M₁ obs).2.2.1, (collider3_QXY_formulas M₂ obs).2.2.1]
        cases h0 : obs 0 <;> cases h2 : obs 2 <;>
          simp [M₁, M₂, mkCollider3Bin, K₁, K₂] <;> norm_num
      · rw [(collider3_QXY_formulas M₁ obs).2.1, (collider3_QXY_formulas M₂ obs).2.1]
        cases h1 : obs 1 <;> cases h2 : obs 2 <;>
          simp [M₁, M₂, mkCollider3Bin, K₁, K₂] <;> norm_num
    have hdiff := hid M₁ M₂ (mkCollider3Bin_pos _ _ _) (mkCollider3Bin_pos _ _ _) hagree obs₀
    rw [(collider3_QXY_formulas M₁ obs₀).2.2.2, (collider3_QXY_formulas M₂ obs₀).2.2.2] at hdiff
    simp [M₁, M₂, mkCollider3Bin, K₁, K₂, obs₀] at hdiff
    norm_num at hdiff
  · -- Drop P_A(C): fix pA = 1/2 and K(a, b) = (if b = false then 1/4 else 3/4), vary pB ∈ {1/3, 2/3}!
    intro hid
    let K : Bool → Bool → ℝ := fun _ b => if b = false then 1/4 else 3/4
    have hK : ∀ a b, 0 < K a b ∧ K a b < 1 := fun a b => by cases b <;> norm_num [K]
    let M₁ := mkCollider3Bin (1/2) (1/3) K (by norm_num) (by norm_num) hK
    let M₂ := mkCollider3Bin (1/2) (2/3) K (by norm_num) (by norm_num) hK
    have hagree : ∀ p ∈ ({({2}, {0, 1}), ({2}, {1})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [(collider3_QXY_formulas M₁ obs).1, (collider3_QXY_formulas M₂ obs).1]
        rfl
      · rw [(collider3_QXY_formulas M₁ obs).2.1, (collider3_QXY_formulas M₂ obs).2.1]
        rfl
    have hdiff := hid M₁ M₂ (mkCollider3Bin_pos _ _ _) (mkCollider3Bin_pos _ _ _) hagree obs₀
    rw [(collider3_QXY_formulas M₁ obs₀).2.2.2, (collider3_QXY_formulas M₂ obs₀).2.2.2] at hdiff
    simp [M₁, M₂, mkCollider3Bin, K, obs₀] at hdiff
    norm_num at hdiff
  · -- Drop P_B(C): symmetric — fix pB = 1/2 and K(a, b) = (if a = false then 1/4 else 3/4), vary pA ∈ {1/3, 2/3}!
    intro hid
    let K : Bool → Bool → ℝ := fun a _ => if a = false then 1/4 else 3/4
    have hK : ∀ a b, 0 < K a b ∧ K a b < 1 := fun a b => by cases a <;> norm_num [K]
    let M₁ := mkCollider3Bin (1/3) (1/2) K (by norm_num) (by norm_num) hK
    let M₂ := mkCollider3Bin (2/3) (1/2) K (by norm_num) (by norm_num) hK
    have hagree : ∀ p ∈ ({({2}, {0, 1}), ({2}, {0})} : Finset (Finset (Fin 3) × Finset (Fin 3))),
        ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · rw [(collider3_QXY_formulas M₁ obs).1, (collider3_QXY_formulas M₂ obs).1]
        rfl
      · rw [(collider3_QXY_formulas M₁ obs).2.2.1, (collider3_QXY_formulas M₂ obs).2.2.1]
        rfl
    have hdiff := hid M₁ M₂ (mkCollider3Bin_pos _ _ _) (mkCollider3Bin_pos _ _ _) hagree obs₀
    rw [(collider3_QXY_formulas M₁ obs₀).2.2.2, (collider3_QXY_formulas M₂ obs₀).2.2.2] at hdiff
    simp [M₁, M₂, mkCollider3Bin, K, obs₀] at hdiff
    norm_num at hdiff

/-! ### Part 4: Headline Refutation of General-Target Horizon Completeness (Case 4) -/

/-- **Headline Theorem — Refutation of General-Target Horizon Completeness in Case 4**:
    Even on 3-node purely Markovian DAGs (`U = Empty`), `PGID_Horizon` (factorizing any horizon
    `H` with `X ⊆ H ⊆ V \ Y` into identifiable latent-projected c-components) is **INCOMPLETE**
    for unrestricted-domain partial-scope identifiability `PGIdentifiable`:
    1. On `chain3Graph` (`A → B → C`), `bridgeInputs = {P(B), P_A(B), P_A(C)}` identifies `P(C)`
       on ALL finite domains, yet every proper horizon `H ⊃ {C}` fails (even on binary domains)
       and every 2-input subset fails (even on binary domains).
    2. On `collider3Graph` (`A → C ← B`), `colliderInputs = {P_{A, B}(C), P_A(C), P_B(C)}`
       identifies `P(C)` on ALL finite domains (without observing `A` or `B` in ANY input!),
       yet every proper horizon `H ⊃ {C}` fails (even on binary domains) and every 2-input subset
       fails (even on binary domains). -/
theorem horizon_incompleteness_case4 :
    -- 1. Chain-Bridge Counterexample
    (PGIdentifiable chain3Graph bridgeInputs ({2} : Finset (Fin 3)) ∅ ∧
     ¬ PGIdentifiable chain3Graph bridgeInputs ({1, 2} : Finset (Fin 3)) ∅ ∧
     ¬ PGIdentifiable chain3Graph bridgeInputs ({0, 2} : Finset (Fin 3)) ∅ ∧
     ¬ PGIdentifiable chain3Graph bridgeInputs ({0, 1, 2} : Finset (Fin 3)) ∅) ∧
    -- 2. Collider Bilinear Counterexample
    (PGIdentifiable collider3Graph colliderInputs ({2} : Finset (Fin 3)) ∅ ∧
     ¬ PGIdentifiable collider3Graph colliderInputs ({0, 2} : Finset (Fin 3)) ∅ ∧
     ¬ PGIdentifiable collider3Graph colliderInputs ({1, 2} : Finset (Fin 3)) ∅ ∧
     ¬ PGIdentifiable collider3Graph colliderInputs ({0, 1, 2} : Finset (Fin 3)) ∅) := by
  have hc := chain3_bridge_all_proper_horizons_fail
  have hl := collider3_bilinear_all_proper_horizons_fail
  exact ⟨⟨chain3_bridge_identifiable,
          fun h => hc.2.2.1 (h (binObsDom (Fin 3))),
          fun h => hc.2.2.2.1 (h (binObsDom (Fin 3))),
          fun h => hc.2.2.2.2 (h (binObsDom (Fin 3)))⟩,
         ⟨collider3_bilinear_identifiable,
          fun h => hl.2.2.1 (h (binObsDom (Fin 3))),
          fun h => hl.2.2.2.1 (h (binObsDom (Fin 3))),
          fun h => hl.2.2.2.2 (h (binObsDom (Fin 3)))⟩⟩

end MultiInputCase4
end Causality
