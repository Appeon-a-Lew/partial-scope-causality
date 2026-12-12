import Causality.TCPartialDepolAndDoubleTriangle

/-!
# Universal Switch-Closure Dichotomy, Unsummed-Leg Slicing, 5-Premise Double-Triangle Transition, Protected-Triangle Non-Separation, & Spectral Support Lower Bound (`TCSwitchObstructionAndProtectedTriangle`)

Four structural theorems advancing Goal 2B (switch-compiler no-go, `≤ 3`-changing-factor cutoff,
unsummed-leg slicing, sharp 5-premise double-triangle `d = 1 → 2` transition, and `2^{m-1}`
spectral-support lower bound for coupled figure-eights) and Goal 2A (protected bidirected-triangle
non-separation on Graph A via centered-contrast perturbation and Graph B via inverse-channel
compensation):

## Part 1 — Universal One-Switch No-Go, `≤ 2`-Switch-per-Premise Graph Dichotomy, & `≤ 3`-Changing-Factor Cutoff
* `oneSwitch_hyperTNEntails_iff`: When every factor `e ≠ s` has its singleton premise
  `({e}, inc e) ∈ Prem`, `HyperTNEntails inc Prem ↔ ∃ p ∈ Prem, s ∈ p.1` (blocking all one-switch
  shared-tensor compilers for Bridson–Wilton).
* `le2_switchesPerPremise_hyperTNEntails_iff`: For ANY finite hypergraph `(E, L, inc)`, any subset
  `U ⊆ E` of changing factors (every `e ∉ U` has its singleton premise `({e}, inc e) ∈ Prem`), and
  **arbitrarily many** boundary-closed premises each meeting `U` in at most `2` factors, form the
  undirected graph `H` on `U` with marks (`p.1 ∩ U = {u}`) and edges (`p.1 ∩ U = {u, v}`). Then
  `HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem ↔` every connected component of `H` is
  marked, OR bipartite with equal-size parts, OR non-bipartite of even order!
* `le3_changingFactors_hyperTNEntails_iff_dim1`: With `U.card ≤ 3` changing factors and
  **arbitrarily many** boundary-closed premises on ANY finite hypergraph,
  `HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem`!

## Part 2 — Permanently Open Leg Slicing, Failed Relator-Arc Compiler, & Sharp 5-Premise Double-Triangle Witness
* `hyperTNEntails_slice_unsummed_legs`: On ANY finite hypergraph `(E, L, inc)` (arbitrary leg
  degrees!) and ANY `Prem`, every leg `l` summed in NO premise can be simultaneously sliced to
  dimension `1` (`PUnit`) while preserving separation.
* `relatorArc_g_eq_1_not_entails_dim1`: Minimal non-singular dim-1 counterexample `(1,1,1)` vs
  `(1,2,1)` (and `(1,0,1)`) showing the relator-arc gadget for `⟨g | g = 1⟩`, `w = g^2` fails rigidity.
* `dt_5prem_unobsHub_properties`, `dt_5prem_unobsHub_entails_dim1`, `dt_5prem_unobsHub_not_entails_dim2`:
  On the double triangle, the 5-premise family `{h,x}, {h,x,y,u}, {h,x,y,v}, {h,u,v}, {h,y,u,v}`
  (masks `3, 15, 23, 25, 29`) has unobserved hub, cross-lobe premises, and zero feedback cuts;
  dim 1 entails equality (`χ₃₁ = -χ₃ + χ₁₅ + χ₂₃ + χ₂₅ - χ₂₉`), while an explicit rational
  dim-2 witness (`4 ≠ 1`) separates it!

## Part 3 — Protected-Triangle Non-Separation on Graph A & Graph B (Goal 2A)
* `graphA_target_PGIdentifiableOn_iff`: On Graph A (`A ↔ C ↔ D ↔ A, A,C,D → B`) over ANY finite
  domain `D` with `2 ≤ |D_B|`, `PGIdentifiableOn graphA D 𝒟 {3} {0, 1, 2}` holds **if and only if**
  some premise `(X, Y) ∈ 𝒟` reports `3 ∈ X` and accounts for every nontrivial root (`2 ≤ |D_r|`)
  in `X ∪ Y`.
* `graphB_invChanModel`, `graphB_invChanModel_preserves_premises`, `graphB_invChanModel_exists_small_sep`:
  On Graph B (`A ↔ C ↔ D ↔ A, A → B₁, C → B₂, D → B₃`), exact inverse-channel compensation
  (depolarizing the triangle by `λ` while compensating each child kernel via `M_λ⁻¹` scaled by `μ`)
  produces a valid `CrossScopeDistrictModel`, preserves EVERY partial-scope premise equality
  (canceling `M_λ · M_λ⁻¹ = I` on hidden parents), and preserves target separation arbitrarily close
  to uniform (`λ → 0⁺`, `μ = c λ²`).

## Part 4 — Spectral Support Lower Bound for Coupled Figure-Eight Growth
* `prod_zmod_zeroLineSums_card_ge_two_pow`: Any nonzero real array on `∏_{i : Fin m} ZMod (p i)`
  (`p i ≥ 2`) whose coordinate fiber sums all vanish has support cardinality `≥ 2^m`.
* `two_spectra_dim_ge_two_pow_pred`: Consequently, if the signed difference of two spectra of
  support `≤ d` each is nonzero with zero prime-power fiber sums on `m` factors, then `d ≥ 2^(m - 1)`.
-/

open scoped BigOperators

namespace Causality.TCSwitchObstructionAndProtectedTriangle

open Causality
open Causality.TCGeneralTNGenInv
open Causality.TCCycleDichotomyAndNestedMarkov
open Causality.TCGluingAndDepolarizingLift
open Causality.TCPartialDepolAndDoubleTriangle

/-! ==========================================================================
## Part 1 — Universal One-Switch No-Go, `≤ 2`-Switch Graph Dichotomy, & `≤ 3`-Changing-Factor Cutoff
========================================================================== -/

section SwitchClosureDichotomy

/-- Helper: if `e` has its singleton premise `({e}, inc e) ∈ Prem`, then any premise-matched
pair `(T₁, T₂)` satisfies `T₁ e = T₂ e`! -/
lemma eq_of_singleton_prem {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2)
    {e : E} (hSing : ({e}, inc e) ∈ Prem) : T₁ e = T₂ e := by
  funext y
  have h := congrFun (hPrem ({e}, inc e) hSing) y
  unfold evalSubTN at h
  have hEmpty : ({e} : Finset E).biUnion inc \ inc e = ∅ := by simp
  have hOne : ∀ (T : ∀ e' : E, HNTensor Dom (inc e')),
      (∑ w : LegAssign Dom (({e} : Finset E).biUnion inc \ inc e),
        ∏ e' : ↥({e} : Finset E),
          T e'.1 (fun l => if hl : l.1 ∈ inc e then y ⟨l.1, hl⟩
            else w ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e'.1, e'.2, l.2⟩, hl⟩⟩)) =
      T e y := by
    intro T
    let w0 : LegAssign Dom (({e} : Finset E).biUnion inc \ inc e) := fun l =>
      absurd (hEmpty ▸ l.2) (Finset.notMem_empty l.1)
    rw [Finset.sum_eq_single w0]
    · have hSingE : (Finset.univ : Finset ↥({e} : Finset E)) = {⟨e, Finset.mem_singleton_self e⟩} := by
        ext ⟨x, hx⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
        exact Finset.mem_singleton.mp hx
      rw [hSingE, Finset.prod_singleton]
      apply congrArg (T e); funext ⟨l, hl⟩; simp [hl]
    · intro w _ hne; exfalso; apply hne; funext ⟨l, hl⟩
      exact absurd (hEmpty ▸ hl) (Finset.notMem_empty l)
    · intro hM; exact absurd (Finset.mem_univ _) hM
  rwa [hOne T₁, hOne T₂] at h

/-- **HEADLINE THEOREM 1A (`oneSwitch_hyperTNEntails_iff` — Universal One-Switch Compiler No-Go):**
On **ANY** finite hypergraph `(E, L, inc)`, if every factor `e ≠ s` is shared via its singleton
premise `({e}, inc e) ∈ Prem` and all premises are boundary-closed (`boundaryLegs inc p.1 ⊆ p.2`
and `p.2 ⊆ p.1.biUnion inc`), then:
  `HyperTNEntails inc Prem ↔ ∃ p ∈ Prem, s ∈ p.1`! -/
theorem oneSwitch_hyperTNEntails_iff {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (s : E)
    (hShared : ∀ e : E, e ≠ s → ({e}, inc e) ∈ Prem)
    (hBdry : ∀ p ∈ Prem, boundaryLegs inc p.1 ⊆ p.2)
    (hOsub : ∀ p ∈ Prem, p.2 ⊆ p.1.biUnion inc) :
    HyperTNEntails inc Prem ↔ ∃ p ∈ Prem, s ∈ p.1 := by
  constructor
  · intro hEnt
    by_contra hNo
    push Not at hNo
    let T₁ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun _ _ => 1
    let T₂ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun e _ => if e = s then 0 else 1
    have hP : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2 := by
      intro p hp; funext x
      rw [evalSubTN_dim1, evalSubTN_dim1]
      apply Finset.prod_congr rfl; intro e he
      have hne : e ≠ s := fun h => hNo p hp (h ▸ he)
      simp [T₁, T₂, hne]
    have hF := congrFun (hEnt (fun _ => PUnit) T₁ T₂ hP) (fun l => nomatch l.2)
    unfold evalFullTN at hF
    rw [evalSubTN_dim1, evalSubTN_dim1] at hF
    have hL : (∏ e : E, T₁ e (fun _ => PUnit.unit)) = 1 := Finset.prod_const_one
    have hR : (∏ e : E, T₂ e (fun _ => PUnit.unit)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by simp [T₂])
    rw [hL, hR] at hF
    norm_num at hF
  · rintro ⟨p, hp, hs⟩ Dom _ _ T₁ T₂ hPrem
    exact evalFullTN_eq_of_monoFlip inc p.1 p.2 (hBdry p hp) (hOsub p hp) T₁ T₂ T₁ T₂ (hPrem p hp)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun e hne => eq_of_singleton_prem hPrem (hShared e (fun h => hne (h ▸ hs))))

/-- Switch graph induced by a premise set `Prem` on a set `U` of changing factors:
* `switchMark Prem U u` iff some premise hits `U` in `{u}`;
* `switchAdj Prem U u v` iff `u ≠ v` and some premise hits `U` in `{u, v}`. -/
def switchMark {E L : Type} [DecidableEq E] (Prem : Finset (Finset E × Finset L)) (U : Finset E) (u : E) : Prop :=
  ∃ p ∈ Prem, p.1 ∩ U = {u}

def switchAdj {E L : Type} [DecidableEq E] (Prem : Finset (Finset E × Finset L)) (U : Finset E) (u v : E) : Prop :=
  u ≠ v ∧ ∃ p ∈ Prem, p.1 ∩ U = {u, v}

lemma switchAdj_symm {E L : Type} [DecidableEq E] {Prem : Finset (Finset E × Finset L)} {U : Finset E}
    {u v : E} (h : switchAdj Prem U u v) : switchAdj Prem U v u :=
  ⟨h.1.symm, let ⟨p, hp, heq⟩ := h.2; ⟨p, hp, by rw [heq, Finset.pair_comm]⟩⟩

lemma switchAdj_mem {E L : Type} [DecidableEq E] {Prem : Finset (Finset E × Finset L)} {U : Finset E}
    {u v : E} (h : switchAdj Prem U u v) : u ∈ U ∧ v ∈ U := by
  rcases h.2 with ⟨p, _, heq⟩
  have hu : u ∈ p.1 ∩ U := by rw [heq]; simp
  have hv : v ∈ p.1 ∩ U := by rw [heq]; simp
  exact ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2⟩

/-- Connected component of `u ∈ U` in the switch graph `switchAdj Prem U`. -/
noncomputable def switchComp {E L : Type} [Fintype E] [DecidableEq E]
    (Prem : Finset (Finset E × Finset L)) (U : Finset E) (u : E) : Finset E :=
  by classical exact U.filter (fun v => Relation.ReflTransGen (switchAdj Prem U) u v)

/-- The exact component-level graph criterion for `≤ 2` changing factors per premise:
every component `C` of `(U, switchAdj Prem U)` either:
(a) contains a marked vertex, OR
(b) admits a 2-coloring `col : E → Bool` separating every edge in `C` with equally sized color classes, OR
(c) is non-bipartite (no proper 2-coloring on `C`) and has even cardinality! -/
def SwitchGraphEntailsCond {E L : Type} [Fintype E] [DecidableEq E]
    (Prem : Finset (Finset E × Finset L)) (U : Finset E) : Prop :=
  ∀ u ∈ U,
    let C := switchComp Prem U u
    (∃ m ∈ C, switchMark Prem U m) ∨
    (∃ col : E → Bool,
      (∀ x ∈ C, ∀ y ∈ C, switchAdj Prem U x y → col x ≠ col y) ∧
      (C.filter (fun x => col x = true)).card = (C.filter (fun x => col x = false)).card) ∨
    ((¬ ∃ col : E → Bool, ∀ x ∈ C, ∀ y ∈ C, switchAdj Prem U x y → col x ≠ col y) ∧ Even C.card)

/-- Walk of a given length `n` in an undirected relation `R`. -/
inductive WalkLen {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | zero (x : α) : WalkLen R 0 x x
  | cons {n : ℕ} {x y z : α} : R x y → WalkLen R n y z → WalkLen R (n + 1) x z

lemma walkLen_trans {α : Type} {R : α → α → Prop} {m n : ℕ} {x y z : α}
    (h1 : WalkLen R m x y) (h2 : WalkLen R n y z) : WalkLen R (m + n) x z := by
  induction h1 with
  | zero _ => simpa using h2
  | cons hxy _ ih =>
    rw [Nat.succ_add]
    exact WalkLen.cons hxy (ih h2)

lemma walkLen_symm {α : Type} {R : α → α → Prop} (hSymm : ∀ {a b}, R a b → R b a)
    {n : ℕ} {x y : α} (h : WalkLen R n x y) : WalkLen R n y x := by
  induction h with
  | zero _ => exact WalkLen.zero _
  | cons hxy _ ih => exact walkLen_trans ih (WalkLen.cons (hSymm hxy) (WalkLen.zero _))

lemma reflTransGen_iff_exists_walkLen {α : Type} {R : α → α → Prop} {x y : α} :
    Relation.ReflTransGen R x y ↔ ∃ n, WalkLen R n x y := by
  constructor
  · intro h; induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, WalkLen.zero _⟩
    | head hxy _ ih => rcases ih with ⟨n, hw⟩; exact ⟨n + 1, WalkLen.cons hxy hw⟩
  · rintro ⟨n, hw⟩; induction hw with
    | zero _ => exact Relation.ReflTransGen.refl
    | cons hxy _ ih => exact Relation.ReflTransGen.head hxy ih

/-- Helper: if a connected component `C` has NO odd closed walk (equivalently, no two vertices
joined by both an even and an odd walk), then `C` is bipartite! -/
private lemma exists_bipartite_of_no_odd_walk_same {α : Type} [DecidableEq α]
    (R : α → α → Prop) (_hSymm : ∀ {a b}, R a b → R b a)
    (C : Finset α) (u₀ : α) (hC : ∀ v, v ∈ C ↔ ∃ n, WalkLen R n u₀ v)
    (hNoOddLoop : ∀ v ∈ C, ∀ m n, WalkLen R m u₀ v → WalkLen R n u₀ v → (Even m ↔ Even n)) :
    ∃ col : α → Bool, ∀ x ∈ C, ∀ y ∈ C, R x y → col x ≠ col y := by
  classical
  let col : α → Bool := fun v =>
    if h : ∃ n, WalkLen R n u₀ v ∧ Even n then true else false
  refine ⟨col, fun x hx y hy hxy => ?_⟩
  rcases (hC x).mp hx with ⟨mx, hwx⟩
  rcases (hC y).mp hy with ⟨my, hwy⟩
  have hwy' : WalkLen R (mx + 1) u₀ y := walkLen_trans hwx (WalkLen.cons hxy (WalkLen.zero y))
  by_cases hmx : Even mx
  · have hcx : col x = true := by
      have hYes : ∃ n, WalkLen R n u₀ x ∧ Even n := ⟨mx, hwx, hmx⟩
      dsimp only [col]; simp only [eq_true hYes, ↓reduceDIte]
    have hcy : col y = false := by
      have hNo : ¬ ∃ k, WalkLen R k u₀ y ∧ Even k := by
        rintro ⟨k, hwk, hkEv⟩
        have h1 := (hNoOddLoop y hy k (mx + 1) hwk hwy').mp hkEv
        rw [Nat.even_add_one] at h1; exact h1 hmx
      dsimp only [col]; simp only [eq_false hNo, ↓reduceDIte]
    rw [hcx, hcy]; decide
  · have hcx : col x = false := by
      have hNo : ¬ ∃ k, WalkLen R k u₀ x ∧ Even k := by
        rintro ⟨k, hwk, hkEv⟩
        exact hmx ((hNoOddLoop x hx k mx hwk hwx).mp hkEv)
      dsimp only [col]; simp only [eq_false hNo, ↓reduceDIte]
    have hcy : col y = true := by
      have hYes : ∃ k, WalkLen R k u₀ y ∧ Even k := ⟨mx + 1, hwy', by rwa [Nat.even_add_one]⟩
      dsimp only [col]; simp only [eq_true hYes, ↓reduceDIte]
    rw [hcx, hcy]; decide

/-- Helper: if a connected component `C` is non-bipartite, then EVERY pair `x, y ∈ C` is joined
by an odd-length walk! -/
private lemma exists_odd_walk_of_nonbipartite {α : Type} [DecidableEq α]
    (R : α → α → Prop) (hSymm : ∀ {a b}, R a b → R b a)
    (C : Finset α) (u₀ : α) (hC : ∀ v, v ∈ C ↔ ∃ n, WalkLen R n u₀ v)
    (hNonBip : ¬ ∃ col : α → Bool, ∀ x ∈ C, ∀ y ∈ C, R x y → col x ≠ col y) :
    ∀ x ∈ C, ∀ y ∈ C, ∃ k, WalkLen R (2 * k + 1) x y := by
  have hExPar : ∃ v ∈ C, ∃ m n, WalkLen R m u₀ v ∧ WalkLen R n u₀ v ∧ ¬ (Even m ↔ Even n) := by
    by_contra hAll
    push Not at hAll
    exact hNonBip (exists_bipartite_of_no_odd_walk_same R hSymm C u₀ hC hAll)
  rcases hExPar with ⟨v, _, m, n, hwm, hwn, hDiff⟩
  -- Walk `u₀ ↝ v ↝ u₀` has odd length `m + n`!
  have hOddLoop : ∃ L, Odd L ∧ WalkLen R L u₀ u₀ := by
    refine ⟨m + n, ?_, walkLen_trans hwm (walkLen_symm hSymm hwn)⟩
    rw [Nat.odd_iff]
    rw [Nat.even_iff, Nat.even_iff] at hDiff
    omega
  rcases hOddLoop with ⟨L, hLodd, hwL⟩
  intro x hx y hy
  rcases (hC x).mp hx with ⟨mx, hwx⟩
  rcases (hC y).mp hy with ⟨my, hwy⟩
  have hw0 : WalkLen R (mx + my) x y := walkLen_trans (walkLen_symm hSymm hwx) hwy
  by_cases hEv : Even (mx + my)
  · have hw1 : WalkLen R (mx + L + my) x y :=
      walkLen_trans (walkLen_trans (walkLen_symm hSymm hwx) hwL) hwy
    rcases hLodd with ⟨kL, rfl⟩
    rcases hEv with ⟨k0, hk0⟩
    refine ⟨k0 + kL, ?_⟩
    have hLen : mx + (2 * kL + 1) + my = 2 * (k0 + kL) + 1 := by omega
    rwa [hLen] at hw1
  · have hOdd : Odd (mx + my) := Nat.not_even_iff_odd.mp hEv
    rcases hOdd with ⟨k, hk⟩
    exact ⟨k, hk ▸ hw0⟩

/-- Helper: in any bipartite component `C` with proper 2-coloring `col`, any `x` with `col x = true`
and `y` with `col y = false` are joined by an odd-length walk! -/
private lemma exists_odd_walk_of_bipartite_diff {α : Type} [DecidableEq α]
    (R : α → α → Prop) (hSymm : ∀ {a b}, R a b → R b a)
    (C : Finset α) (u₀ : α) (hC : ∀ v, v ∈ C ↔ ∃ n, WalkLen R n u₀ v)
    (col : α → Bool) (hCol : ∀ x ∈ C, ∀ y ∈ C, R x y → col x ≠ col y)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) (hdiff : col x ≠ col y) :
    ∃ k, WalkLen R (2 * k + 1) x y := by
  have hWalkPar : ∀ {n : ℕ} {a b : α}, a ∈ C → WalkLen R n a b →
      b ∈ C ∧ (Even n → col a = col b) ∧ (Odd n → col a ≠ col b) := by
    intro n a b ha hw
    induction hw with
    | zero a => exact ⟨ha, fun _ => rfl, fun h => by rcases h with ⟨k, hk⟩; omega⟩
    | @cons n a c b hac hcb ih =>
      have hc : c ∈ C := by
        rcases (hC a).mp ha with ⟨ma, hwa⟩
        exact (hC c).mpr ⟨ma + 1, walkLen_trans hwa (WalkLen.cons hac (WalkLen.zero c))⟩
      rcases ih hc with ⟨hb, hEv, hOdd⟩
      have hne : col a ≠ col c := hCol a ha c hc hac
      refine ⟨hb, fun hE => ?_, fun hO => ?_⟩
      · have hOn : Odd n := by rcases hE with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have hne2 := hOdd hOn
        cases ha' : col a <;> cases hc' : col c <;> cases hb' : col b <;> simp_all
      · have hEn : Even n := by rcases hO with ⟨k, hk⟩; exact ⟨k, by omega⟩
        rw [← hEv hEn]; exact hne
  rcases (hC x).mp hx with ⟨mx, hwx⟩
  rcases (hC y).mp hy with ⟨my, hwy⟩
  have hw : WalkLen R (mx + my) x y := walkLen_trans (walkLen_symm hSymm hwx) hwy
  have hOdd : Odd (mx + my) := by
    by_contra hNotOdd
    have hEv : Even (mx + my) := Nat.not_odd_iff_even.mp hNotOdd
    exact hdiff ((hWalkPar hx hw).2.1 hEv)
  rcases hOdd with ⟨k, hk⟩
  exact ⟨k, hk ▸ hw⟩

/-- **HEADLINE THEOREM 1B (`le2_switchesPerPremise_hyperTNEntails_iff` — Universal `≤ 2`-Switch-per-Premise Dichotomy):**
On **ANY** finite hypergraph `(E, L, inc)` with changing factors `U ⊆ E` (every `e ∉ U` has its
singleton premise `({e}, inc e) ∈ Prem`) and **ARBITRARILY MANY** boundary-closed premises each
intersecting `U` in at most `2` factors (`∀ p ∈ Prem, (p.1 ∩ U).card ≤ 2`):
  `HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem ↔ SwitchGraphEntailsCond Prem U`! -/
theorem le2_switchesPerPremise_hyperTNEntails_iff {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (U : Finset E)
    (hShared : ∀ e : E, e ∉ U → ({e}, inc e) ∈ Prem)
    (hLe2 : ∀ p ∈ Prem, (p.1 ∩ U).card ≤ 2)
    (hBdry : ∀ p ∈ Prem, boundaryLegs inc p.1 ⊆ p.2)
    (hOsub : ∀ p ∈ Prem, p.2 ⊆ p.1.biUnion inc) :
    (HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem) ∧
    (HyperTNEntailsDim1 inc Prem ↔ SwitchGraphEntailsCond Prem U) := by
  classical
  -- Show `(1) HyperTNEntails → HyperTNEntailsDim1`, `(2) HyperTNEntailsDim1 → SwitchGraphEntailsCond`,
  -- and `(3) SwitchGraphEntailsCond → HyperTNEntails`!
  have h12 : HyperTNEntails inc Prem → HyperTNEntailsDim1 inc Prem :=
    fun h T₁ T₂ hP => h (fun _ => PUnit) T₁ T₂ hP
  have h23 : HyperTNEntailsDim1 inc Prem → SwitchGraphEntailsCond Prem U := by
    intro hDim1 u₀ hu₀
    let C := switchComp Prem U u₀
    have hCsub : C ⊆ U := Finset.filter_subset _ _
    have hCclosed : ∀ x ∈ C, ∀ y ∈ U, switchAdj Prem U x y → y ∈ C := by
      intro x hx y hy hxy
      exact Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.tail (Finset.mem_filter.mp hx).2 hxy⟩
    have hCclosed_symm : ∀ x ∈ U, ∀ y ∈ C, switchAdj Prem U x y → x ∈ C :=
      fun x hx y hy hxy => hCclosed y hy x hx (switchAdj_symm hxy)
    by_cases hMark : ∃ m ∈ C, switchMark Prem U m
    · exact Or.inl hMark
    · push Not at hMark
      by_cases hBip : ∃ col : E → Bool, ∀ x ∈ C, ∀ y ∈ C, switchAdj Prem U x y → col x ≠ col y
      · rcases hBip with ⟨col, hCol⟩
        refine Or.inr (Or.inl ⟨col, hCol, ?_⟩)
        -- If `|C_true| ≠ |C_false|`, construct dim-1 `(2, 1/2)` witness on `C`!
        by_contra hNeCard
        let T₁ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun _ _ => 1
        let T₂ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun e _ =>
          if e ∈ C then (if col e then (2 : ℝ) else (1 / 2 : ℝ)) else 1
        have hP : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2 := by
          intro p hp; funext x
          rw [evalSubTN_dim1, evalSubTN_dim1]
          dsimp only [T₁, T₂]
          rw [Finset.prod_const_one]
          have hSubC : p.1 ∩ C ⊆ p.1 ∩ U := Finset.inter_subset_inter_left hCsub
          have hCard : (p.1 ∩ U).card ≤ 2 := hLe2 p hp
          have hProdEq : (∏ e ∈ p.1, if e ∈ C then (if col e then (2 : ℝ) else (1 / 2 : ℝ)) else 1) =
              ∏ e ∈ p.1 ∩ C, if col e then (2 : ℝ) else (1 / 2 : ℝ) := by
            rw [← Finset.prod_filter]
            have hF : p.1.filter (fun e => e ∈ C) = p.1 ∩ C := by ext e; simp
            rw [hF]
          rw [hProdEq]
          -- Case split on `(p.1 ∩ U).card ∈ {0, 1, 2}`!
          interval_cases hc : (p.1 ∩ U).card
          · have hE : p.1 ∩ C = ∅ := Finset.subset_empty.mp (by rw [← Finset.card_eq_zero.mp hc]; exact hSubC)
            rw [hE, Finset.prod_empty]
          · rcases Finset.card_eq_one.mp hc with ⟨v, hv⟩
            have hvNotC : v ∉ C := fun hvC => hMark v hvC ⟨p, hp, hv⟩
            have hE : p.1 ∩ C = ∅ := by
              ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
              intro hep heC
              have hev : e = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_inter.mpr ⟨hep, hCsub heC⟩)
              exact hvNotC (hev ▸ heC)
            rw [hE, Finset.prod_empty]
          · rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, hEq⟩
            have hAdj : switchAdj Prem U a b := ⟨hab, p, hp, hEq⟩
            have haU : a ∈ U := (switchAdj_mem hAdj).1
            have hbU : b ∈ U := (switchAdj_mem hAdj).2
            by_cases haC : a ∈ C
            · have hbC : b ∈ C := hCclosed a haC b hbU hAdj
              have hInter : p.1 ∩ C = {a, b} := by
                have haP : a ∈ p.1 := (Finset.mem_inter.mp (hEq ▸ Finset.mem_insert_self a {b})).1
                have hbP : b ∈ p.1 := (Finset.mem_inter.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
                ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨hep, heC⟩
                  have : e ∈ p.1 ∩ U := Finset.mem_inter.mpr ⟨hep, hCsub heC⟩
                  rw [hEq] at this; simpa using this
                · rintro (rfl | rfl)
                  · exact ⟨haP, haC⟩
                  · exact ⟨hbP, hbC⟩
              rw [hInter, Finset.prod_pair hab]
              have hneCol := hCol a haC b hbC hAdj
              cases hca : col a <;> cases hcb : col b <;> simp_all
            · have hbNC : b ∉ C := fun hbC => haC (hCclosed_symm a haU b hbC hAdj)
              have hE : p.1 ∩ C = ∅ := by
                ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
                intro hep heC
                have : e ∈ p.1 ∩ U := Finset.mem_inter.mpr ⟨hep, hCsub heC⟩
                rw [hEq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact haC heC
                · exact hbNC heC
              rw [hE, Finset.prod_empty]
        have hFull := congrFun (hDim1 T₁ T₂ hP) (fun l => nomatch l.2)
        unfold evalFullTN at hFull
        rw [evalSubTN_dim1, evalSubTN_dim1] at hFull
        dsimp only [T₁, T₂] at hFull
        rw [Finset.prod_const_one] at hFull
        have hSplit : (∏ e : E, if e ∈ C then (if col e then (2 : ℝ) else (1 / 2 : ℝ)) else 1) =
            (2 : ℝ) ^ (C.filter (fun x => col x = true)).card *
            (1 / 2 : ℝ) ^ (C.filter (fun x => col x = false)).card := by
          rw [← Finset.prod_filter]
          have hFC : Finset.univ.filter (fun e : E => e ∈ C) = C := by ext e; simp
          rw [hFC, ← Finset.prod_filter_mul_prod_filter_not C (fun x => col x = true)]
          congr 1
          · have hP1 : (∏ x ∈ C.filter (fun x => col x = true), if col x = true then (2 : ℝ) else 1 / 2) =
                ∏ _ ∈ C.filter (fun x => col x = true), (2 : ℝ) :=
              Finset.prod_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
            rw [hP1, Finset.prod_const]
          · have hF2 : C.filter (fun x => ¬ col x = true) = C.filter (fun x => col x = false) := by
              ext x; simp
            rw [hF2]
            have hP2 : (∏ x ∈ C.filter (fun x => col x = false), if col x = true then (2 : ℝ) else 1 / 2) =
                ∏ _ ∈ C.filter (fun x => col x = false), (1 / 2 : ℝ) :=
              Finset.prod_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2])
            rw [hP2, Finset.prod_const]
        rw [hSplit] at hFull
        set nT := (C.filter (fun x => col x = true)).card
        set nF := (C.filter (fun x => col x = false)).card
        have hPowEq : (2 : ℝ) ^ nT = (2 : ℝ) ^ nF := by
          have hInv : (1 / 2 : ℝ) ^ nF = ((2 : ℝ) ^ nF)⁻¹ := by rw [one_div, inv_pow]
          rw [hInv] at hFull
          have hPos : (2 : ℝ) ^ nF ≠ 0 := by positivity
          calc (2 : ℝ) ^ nT = (2 : ℝ) ^ nT * ((2 : ℝ) ^ nF)⁻¹ * (2 : ℝ) ^ nF := by field_simp [hPos]
            _ = 1 * (2 : ℝ) ^ nF := by rw [← hFull]
            _ = (2 : ℝ) ^ nF := one_mul _
        have hEqNat : nT = nF := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt) hPowEq
          · exact ne_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt) hPowEq
        exact hNeCard hEqNat
      · -- Non-bipartite unmarked component `C`: must have `Even C.card` via dim-1 `(-1)` witness!
        refine Or.inr (Or.inr ⟨hBip, ?_⟩)
        by_contra hNotEv
        have hOdd : Odd C.card := Nat.not_even_iff_odd.mp hNotEv
        let T₁ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun _ _ => 1
        let T₂ : ∀ e : E, HNTensor (fun _ : L => PUnit) (inc e) := fun e _ => if e ∈ C then (-1 : ℝ) else 1
        have hP : ∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2 := by
          intro p hp; funext x
          rw [evalSubTN_dim1, evalSubTN_dim1]
          dsimp only [T₁, T₂]
          rw [Finset.prod_const_one]
          have hProdEq : (∏ e ∈ p.1, if e ∈ C then (-1 : ℝ) else 1) =
              ∏ _ ∈ p.1 ∩ C, (-1 : ℝ) := by
            rw [← Finset.prod_filter]
            have hF : p.1.filter (fun e => e ∈ C) = p.1 ∩ C := by ext e; simp
            rw [hF]
          rw [hProdEq]
          have hSubC : p.1 ∩ C ⊆ p.1 ∩ U := Finset.inter_subset_inter_left hCsub
          have hCard : (p.1 ∩ U).card ≤ 2 := hLe2 p hp
          interval_cases hc : (p.1 ∩ U).card
          · have hE : p.1 ∩ C = ∅ := Finset.subset_empty.mp (by rw [← Finset.card_eq_zero.mp hc]; exact hSubC)
            rw [hE, Finset.prod_empty]
          · rcases Finset.card_eq_one.mp hc with ⟨v, hv⟩
            have hvNotC : v ∉ C := fun hvC => hMark v hvC ⟨p, hp, hv⟩
            have hE : p.1 ∩ C = ∅ := by
              ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
              intro hep heC
              have hev : e = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_inter.mpr ⟨hep, hCsub heC⟩)
              exact hvNotC (hev ▸ heC)
            rw [hE, Finset.prod_empty]
          · rcases Finset.card_eq_two.mp hc with ⟨a, b, hab, hEq⟩
            have hAdj : switchAdj Prem U a b := ⟨hab, p, hp, hEq⟩
            have haU : a ∈ U := (switchAdj_mem hAdj).1
            have hbU : b ∈ U := (switchAdj_mem hAdj).2
            by_cases haC : a ∈ C
            · have hbC : b ∈ C := hCclosed a haC b hbU hAdj
              have hInter : p.1 ∩ C = {a, b} := by
                have haP : a ∈ p.1 := (Finset.mem_inter.mp (hEq ▸ Finset.mem_insert_self a {b})).1
                have hbP : b ∈ p.1 := (Finset.mem_inter.mp (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
                ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ⟨hep, heC⟩
                  have : e ∈ p.1 ∩ U := Finset.mem_inter.mpr ⟨hep, hCsub heC⟩
                  rw [hEq] at this; simpa using this
                · rintro (rfl | rfl)
                  · exact ⟨haP, haC⟩
                  · exact ⟨hbP, hbC⟩
              rw [hInter, Finset.prod_pair hab]; norm_num
            · have hbNC : b ∉ C := fun hbC => haC (hCclosed_symm a haU b hbC hAdj)
              have hE : p.1 ∩ C = ∅ := by
                ext e; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
                intro hep heC
                have : e ∈ p.1 ∩ U := Finset.mem_inter.mpr ⟨hep, hCsub heC⟩
                rw [hEq, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl
                · exact haC heC
                · exact hbNC heC
              rw [hE, Finset.prod_empty]
        have hFull := congrFun (hDim1 T₁ T₂ hP) (fun l => nomatch l.2)
        unfold evalFullTN at hFull
        rw [evalSubTN_dim1, evalSubTN_dim1] at hFull
        dsimp only [T₁, T₂] at hFull
        rw [Finset.prod_const_one] at hFull
        have hProdC : (∏ e : E, if e ∈ C then (-1 : ℝ) else 1) = (-1 : ℝ) ^ C.card := by
          rw [← Finset.prod_filter]
          have hFC : Finset.univ.filter (fun e : E => e ∈ C) = C := by ext e; simp
          rw [hFC, Finset.prod_const]
        rw [hProdC, Odd.neg_one_pow hOdd] at hFull
        norm_num at hFull
  -- Step 3: `SwitchGraphEntailsCond Prem U → HyperTNEntails inc Prem` via monochromatic flip chains!
  have h31 : SwitchGraphEntailsCond Prem U → HyperTNEntails inc Prem := by
    intro hCond Dom _ _ T₁ T₂ hPrem
    -- Every `e ∉ U` already has `T₁ e = T₂ e`!
    have hEqOut : ∀ e : E, e ∉ U → T₁ e = T₂ e := fun e hne =>
      eq_of_singleton_prem hPrem (hShared e hne)
    -- State encoding: `netOf S` puts `T₂` on `S ⊆ U` and `T₁` outside `S`!
    let netOf (S : Finset E) : ∀ e : E, HNTensor Dom (inc e) :=
      fun e => if e ∈ S then T₂ e else T₁ e
    have hNetEmpty : netOf ∅ = T₁ := by funext e; simp [netOf]
    have hNetU : netOf U = T₂ := by
      funext e; dsimp only [netOf]
      by_cases he : e ∈ U
      · simp [he]
      · simp [he, hEqOut e he]
    -- Single-vertex flip if `switchMark Prem U m`!
    have hFlipOne : ∀ (m : E), switchMark Prem U m → ∀ (S : Finset E), m ∉ S →
        evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf (insert m S)) ∅ := by
      intro m ⟨p, hp, hInter⟩ S hmNS
      refine evalFullTN_eq_of_monoFlip inc p.1 p.2 (hBdry p hp) (hOsub p hp) T₁ T₂
        (netOf S) (netOf (insert m S)) (hPrem p hp) ?_ ?_ ?_
      · intro e he
        by_cases heU : e ∈ U
        · have hem : e = m := Finset.mem_singleton.mp (hInter ▸ Finset.mem_inter.mpr ⟨he, heU⟩)
          subst hem; simp [netOf, hmNS]
        · dsimp only [netOf]; split_ifs
          · exact (hEqOut e heU).symm
          · rfl
      · intro e he
        by_cases heU : e ∈ U
        · have hem : e = m := Finset.mem_singleton.mp (hInter ▸ Finset.mem_inter.mpr ⟨he, heU⟩)
          subst hem; simp [netOf]
        · dsimp only [netOf]; split_ifs
          · rfl
          · exact hEqOut e heU
      · intro e hne
        have hem : e ≠ m := fun h => hne (h ▸ (Finset.mem_inter.mp (hInter ▸ Finset.mem_singleton_self m)).1)
        simp [netOf, hem]
    -- Pair flip if `switchAdj Prem U u v`!
    let CanFlipPair (u v : E) : Prop :=
      u ≠ v ∧ ∀ (S : Finset E), u ∉ S → v ∉ S →
        evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf (insert u (insert v S))) ∅
    have hCanSymm : ∀ {u v}, CanFlipPair u v → CanFlipPair v u := by
      rintro u v ⟨hne, h⟩
      refine ⟨hne.symm, fun S hv hu => ?_⟩
      rw [Finset.insert_comm v u]
      exact h S hu hv
    have hEdgeFlip : ∀ {u v : E}, switchAdj Prem U u v → CanFlipPair u v := by
      intro u v ⟨hne, p, hp, hInter⟩
      refine ⟨hne, fun S hu hv => ?_⟩
      refine evalFullTN_eq_of_monoFlip inc p.1 p.2 (hBdry p hp) (hOsub p hp) T₁ T₂
        (netOf S) (netOf (insert u (insert v S))) (hPrem p hp) ?_ ?_ ?_
      · intro e he
        by_cases heU : e ∈ U
        · have : e ∈ ({u, v} : Finset E) := hInter ▸ Finset.mem_inter.mpr ⟨he, heU⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · simp [netOf, hu]
          · simp [netOf, hv]
        · dsimp only [netOf]; split_ifs
          · exact (hEqOut e heU).symm
          · rfl
      · intro e he
        by_cases heU : e ∈ U
        · have : e ∈ ({u, v} : Finset E) := hInter ▸ Finset.mem_inter.mpr ⟨he, heU⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · simp [netOf]
          · simp [netOf]
        · dsimp only [netOf]; split_ifs
          · rfl
          · exact hEqOut e heU
      · intro e hneP
        have heu : e ≠ u := fun h => hneP (h ▸ (Finset.mem_inter.mp (hInter ▸ Finset.mem_insert_self u {v})).1)
        have hev : e ≠ v := fun h => hneP (h ▸ (Finset.mem_inter.mp (hInter ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1)
        simp [netOf, heu, hev]
    -- 3-flip odd composition: `CanFlipPair x a ∧ CanFlipPair a b ∧ CanFlipPair b y ∧ x ≠ y → CanFlipPair x y`!
    have hComp3 : ∀ {x a b y : E}, CanFlipPair x a → CanFlipPair a b → CanFlipPair b y → x ≠ y → CanFlipPair x y := by
      intro x a b y hxa hab hby hxy
      by_cases hxb : x = b
      · subst hxb; exact hby
      · by_cases hay : a = y
        · subst hay; exact hxa
        · refine ⟨hxy, fun S hxNS hyNS => ?_⟩
          -- All four of `x, a, b, y` are pairwise distinct!
          have hxa_ne : x ≠ a := hxa.1
          have hab_ne : a ≠ b := hab.1
          have hby_ne : b ≠ y := hby.1
          have hxb_ne : x ≠ b := hxb
          have hay_ne : a ≠ y := hay
          by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S
          · -- `(1, 2, 2, 1)`: reverse `{a, b}` → `(1, 1, 1, 1)`, flip `{x, a}`, flip `{b, y}` → `(2, 2, 2, 2)`!
            let S0 := (S.erase a).erase b
            have hS_eq : S = insert a (insert b S0) := by
              ext z; simp only [S0, Finset.mem_insert, Finset.mem_erase]
              by_cases hza : z = a
              · subst hza; simp [haS]
              · by_cases hzb : z = b
                · subst hzb; simp [hbS, hza]
                · simp [hza, hzb]
            have hT_eq : insert x (insert y S) = insert b (insert y (insert x (insert a S0))) := by
              rw [hS_eq, Finset.insert_comm a b, Finset.insert_comm y b, Finset.insert_comm x b,
                  Finset.insert_comm y x]
            have ha0 : a ∉ S0 := by simp [S0]
            have hb0 : b ∉ S0 := by simp [S0]
            have hx0 : x ∉ S0 := fun h => hxNS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
            have hy0 : y ∉ S0 := fun h => hyNS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
            have h1 := (hab.2 S0 ha0 hb0).symm
            have h2 := hxa.2 S0 hx0 ha0
            have h3 := hby.2 (insert x (insert a S0))
              (by simp [hxb_ne.symm, hab_ne.symm, hb0]) (by simp [hxy.symm, hay_ne.symm, hy0])
            rw [hT_eq, hS_eq]
            exact h1.trans (h2.trans h3)
          · -- `(1, 2, 1, 1)`: flip `{b, y}` → `(1, 2, 2, 2)`, reverse `{a, b}` → `(1, 1, 1, 2)`, flip `{x, a}` → `(2, 2, 1, 2)`!
            let S0 := S.erase a
            have hS_eq : S = insert a S0 := (Finset.insert_erase haS).symm
            have ha0 : a ∉ S0 := Finset.notMem_erase a S
            have hb0 : b ∉ S0 := fun h => hbS (Finset.mem_of_mem_erase h)
            have hx0 : x ∉ S0 := fun h => hxNS (Finset.mem_of_mem_erase h)
            have hy0 : y ∉ S0 := fun h => hyNS (Finset.mem_of_mem_erase h)
            have h1 := hby.2 S hbS hyNS
            have h2_eq : insert b (insert y S) = insert a (insert b (insert y S0)) := by
              rw [hS_eq, Finset.insert_comm y a, Finset.insert_comm b a]
            have h2 := (hab.2 (insert y S0) (by simp [hay_ne, ha0]) (by simp [hby_ne, hb0])).symm
            have h3 := hxa.2 (insert y S0) (by simp [hxy, hx0]) (by simp [hay_ne, ha0])
            have h3_eq : insert x (insert a (insert y S0)) = insert x (insert y S) := by
              rw [hS_eq, Finset.insert_comm a y]
            have h2' : evalFullTN inc (netOf (insert b (insert y S))) ∅ = evalFullTN inc (netOf (insert y S0)) ∅ := by
              rw [h2_eq]; exact h2
            rw [← h3_eq]
            exact h1.trans (h2'.trans h3)
          · -- `(1, 1, 2, 1)`: flip `{x, a}` → `(2, 2, 2, 1)`, reverse `{a, b}` → `(2, 1, 1, 1)`, flip `{b, y}` → `(2, 1, 2, 2)`!
            let S0 := S.erase b
            have hS_eq : S = insert b S0 := (Finset.insert_erase hbS).symm
            have ha0 : a ∉ S0 := fun h => haS (Finset.mem_of_mem_erase h)
            have hb0 : b ∉ S0 := Finset.notMem_erase b S
            have hx0 : x ∉ S0 := fun h => hxNS (Finset.mem_of_mem_erase h)
            have hy0 : y ∉ S0 := fun h => hyNS (Finset.mem_of_mem_erase h)
            have h1 := hxa.2 S hxNS haS
            have h2_eq : insert x (insert a S) = insert a (insert b (insert x S0)) := by
              rw [hS_eq, Finset.insert_comm x a, Finset.insert_comm x b]
            have h2 := (hab.2 (insert x S0) (by simp [hxa_ne.symm, ha0]) (by simp [hxb_ne.symm, hb0])).symm
            have h3 := hby.2 (insert x S0) (by simp [hxb_ne.symm, hb0]) (by simp [hxy.symm, hy0])
            have h3_eq : insert b (insert y (insert x S0)) = insert x (insert y S) := by
              rw [hS_eq, Finset.insert_comm y x, Finset.insert_comm b x, Finset.insert_comm b y]
            have h2' : evalFullTN inc (netOf (insert x (insert a S))) ∅ = evalFullTN inc (netOf (insert x S0)) ∅ := by
              rw [h2_eq]; exact h2
            rw [← h3_eq]
            exact h1.trans (h2'.trans h3)
          · -- `(1, 1, 1, 1)`: flip `{x, a}`, flip `{b, y}`, reverse `{a, b}` → `(2, 1, 1, 2)`!
            have h1 := hxa.2 S hxNS haS
            have h2 := hby.2 (insert x (insert a S))
              (by simp [hxb_ne.symm, hab_ne.symm, hbS]) (by simp [hxy.symm, hay_ne.symm, hyNS])
            have h2_eq : insert b (insert y (insert x (insert a S))) = insert a (insert b (insert x (insert y S))) := by
              rw [Finset.insert_comm y x, Finset.insert_comm y a, Finset.insert_comm x a, Finset.insert_comm b a]
            have h3 := (hab.2 (insert x (insert y S))
              (by simp [hxa_ne.symm, hay_ne, haS]) (by simp [hxb_ne.symm, hby_ne, hbS])).symm
            exact h1.trans (h2.trans (by rw [h2_eq]; exact h3))
    -- Strong induction on `k`: ANY odd walk `WalkLen (switchAdj Prem U) (2*k+1) x y` with `x ≠ y` gives `CanFlipPair x y`!
    have hOddWalkFlip : ∀ (k : ℕ) (x y : E), WalkLen (switchAdj Prem U) (2 * k + 1) x y → x ≠ y → CanFlipPair x y := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x y hw hxy
        cases k with
        | zero =>
          cases hw with
          | cons hxy' h0 =>
            cases h0 with
            | zero => exact hEdgeFlip hxy'
        | succ k' =>
          cases hw with
          | @cons _ _ a _ hxa hw1 =>
            cases hw1 with
            | @cons _ _ b _ hab hwy =>
              by_cases hby : y = b
              · rcases hby with rfl
                cases k' with
                | zero =>
                  cases hwy with
                  | cons hyy h0 =>
                    cases h0 with
                    | zero => exact absurd rfl hyy.1
                | succ k'' =>
                  cases hwy with
                  | @cons _ _ c _ hyc hw2 =>
                    cases hw2 with
                    | @cons _ _ d _ hcd hdy =>
                      by_cases hxc : x = c
                      · rcases hxc with rfl; exact hEdgeFlip (switchAdj_symm hyc)
                      · by_cases hdy_eq : y = d
                        · rcases hdy_eq with rfl
                          exact ih (k'' + 1) (by omega) x y (WalkLen.cons hxa (WalkLen.cons hab hdy)) hxy
                        · have hFlipXC : CanFlipPair x c :=
                            hComp3 (hEdgeFlip hxa) (hEdgeFlip hab) (hEdgeFlip hyc) hxc
                          have hFlipDY : CanFlipPair d y :=
                            ih k'' (by omega) d y hdy (Ne.symm hdy_eq)
                          exact hComp3 hFlipXC (hEdgeFlip hcd) hFlipDY hxy
              · exact hComp3 (hEdgeFlip hxa) (hEdgeFlip hab) (ih k' (by omega) b y hwy (Ne.symm hby)) hxy
    -- Now: for ANY `u ∈ U`, we can flip a single vertex `x` along a path from a marked vertex `m`!
    have hFlipFromMark : ∀ (n : ℕ) (m x : E), switchMark Prem U m → WalkLen (switchAdj Prem U) n m x →
        ∀ (S : Finset E), x ∉ S → evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf (insert x S)) ∅ := by
      intro n
      induction n with
      | zero =>
        intro m x hm hw S hxNS
        cases hw with
        | zero => exact hFlipOne m hm S hxNS
      | succ n ih =>
        intro m x hm hw S hxNS
        -- Peel off the LAST edge `y - x` by symmetry (`WalkLen` reversal)!
        have hwRev := walkLen_symm switchAdj_symm hw
        cases hwRev with
        | @cons _ _ y _ hxy hwy =>
          have hmy := walkLen_symm switchAdj_symm hwy
          have hyx := switchAdj_symm hxy
          have hne : y ≠ x := hyx.1
          by_cases hyS : y ∈ S
          · -- `y` is in `S` (`T₂`), `x` is not (`T₁`): unflip `y` by IH, flip `{y, x}`, re-flip `y`!
            -- Wait: if `y ∈ S` and `x ∉ S`, unflip `y` (`S → S.erase y`), flip `{y, x}` (`→ insert y (insert x (S.erase y)) = insert x S`)!
            let S0 := S.erase y
            have hS_eq : S = insert y S0 := (Finset.insert_erase hyS).symm
            have h1 := (ih m y hm hmy S0 (Finset.notMem_erase y S)).symm
            have h2 := (hEdgeFlip hyx).2 S0 (Finset.notMem_erase y S) (fun h => hxNS (Finset.mem_of_mem_erase h))
            have h2_eq : insert y (insert x S0) = insert x S := by
              rw [hS_eq, Finset.insert_comm y x]
            rw [← h2_eq, hS_eq]
            exact h1.trans h2
          · -- `y ∉ S`, `x ∉ S`: flip `{y, x}` (`S → insert y (insert x S)`), then unflip `y` by IH (`→ insert x S`)!
            have h1 := (hEdgeFlip hyx).2 S hyS hxNS
            have h2 := (ih m y hm hmy (insert x S) (by simp [hne, hyS])).symm
            exact h1.trans h2
    -- Flip an ENTIRE component `C := switchComp Prem U u₀` disjoint from `S` (`Disjoint C S`)!
    have hFlipComp : ∀ (u₀ : E), u₀ ∈ U → ∀ (S : Finset E), Disjoint (switchComp Prem U u₀) S →
        evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf (switchComp Prem U u₀ ∪ S)) ∅ := by
      intro u₀ hu₀
      set C := switchComp Prem U u₀
      have hC_iff : ∀ v, v ∈ C ↔ ∃ n, WalkLen (switchAdj Prem U) n u₀ v := by
        intro v; simp only [C, switchComp, Finset.mem_filter, reflTransGen_iff_exists_walkLen]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro ⟨n, hw⟩
          refine ⟨?_, n, hw⟩
          cases hw with
          | zero => exact hu₀
          | cons _ hrest =>
            -- Walk of length ≥ 1 ends in `U`!
            have hEnd : ∀ {k : ℕ} {a b : E}, a ∈ U → WalkLen (switchAdj Prem U) k a b → b ∈ U := by
              intro k a b ha w; induction w with
              | zero _ => exact ha
              | cons hstep _ ihw => exact ihw (switchAdj_mem hstep).2
            exact hEnd hu₀ (WalkLen.cons ‹_› hrest)
      rcases hCond u₀ hu₀ with ⟨m, hmC, hmMark⟩ | ⟨col, hCol, hCardEq⟩ | ⟨hNonBip, hEvenC⟩
      · -- Case (a): `C` contains a marked vertex `m` → flip every vertex `x ∈ C` one by one!
        have hFlipSub : ∀ (A : Finset E), A ⊆ C → ∀ (S : Finset E), Disjoint A S →
            evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf (A ∪ S)) ∅ := by
          intro A
          induction A using Finset.induction_on with
          | empty => intro _ S _; simp
          | @insert x A' hxA ih =>
            intro hSub S hDisj
            have hxC : x ∈ C := hSub (Finset.mem_insert_self x A')
            have hA'sub : A' ⊆ C := Finset.Subset.trans (Finset.subset_insert x A') hSub
            have hDisjA' : Disjoint A' S := Disjoint.mono_left (Finset.subset_insert x A') hDisj
            have hxNS : x ∉ A' ∪ S := by
              rw [Finset.mem_union, not_or]
              exact ⟨hxA, Finset.disjoint_left.mp hDisj (Finset.mem_insert_self x A')⟩
            rcases (hC_iff m).mp hmC with ⟨nm, hwm⟩
            rcases (hC_iff x).mp hxC with ⟨nx, hwx⟩
            have hwmx : WalkLen (switchAdj Prem U) (nm + nx) m x :=
              walkLen_trans (walkLen_symm switchAdj_symm hwm) hwx
            rw [Finset.insert_union]
            exact (ih hA'sub S hDisjA').trans (hFlipFromMark (nm + nx) m x hmMark hwmx (A' ∪ S) hxNS)
        exact hFlipSub C (Finset.Subset.refl C)
      · -- Case (b): `C` is bipartite with `|C_true| = |C_false|` → pair up `C_true` and `C_false`!
        have hFlipBip : ∀ (A B : Finset E), A ⊆ C.filter (fun x => col x = true) →
            B ⊆ C.filter (fun x => col x = false) → A.card = B.card →
            ∀ (S : Finset E), Disjoint (A ∪ B) S →
            evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf ((A ∪ B) ∪ S)) ∅ := by
          intro A
          induction A using Finset.induction_on with
          | empty =>
            intro B _ _ hCard S _
            have hB : B = ∅ := Finset.card_eq_zero.mp hCard.symm
            simp [hB]
          | @insert x A' hxA ih =>
            intro B hAsub hBsub hCard S hDisj
            have hBne : B.Nonempty := Finset.card_pos.mp (by rw [← hCard, Finset.card_insert_of_notMem hxA]; omega)
            rcases hBne with ⟨y, hyB⟩
            let B' := B.erase y
            have hCard' : A'.card = B'.card := by
              have h1 := Finset.card_insert_of_notMem hxA
              have h2 := Finset.card_erase_add_one hyB
              have h3 : B'.card = (B.erase y).card := rfl
              omega
            have hA'sub : A' ⊆ C.filter (fun x => col x = true) :=
              Finset.Subset.trans (Finset.subset_insert x A') hAsub
            have hB'sub : B' ⊆ C.filter (fun x => col x = false) :=
              Finset.Subset.trans (Finset.erase_subset y B) hBsub
            have hxF := Finset.mem_filter.mp (hAsub (Finset.mem_insert_self x A'))
            have hyF := Finset.mem_filter.mp (hBsub hyB)
            have hdiff : col x ≠ col y := by rw [hxF.2, hyF.2]; decide
            have hxyNe : x ≠ y := fun h => hdiff (congrArg col h)
            rcases exists_odd_walk_of_bipartite_diff (switchAdj Prem U) switchAdj_symm C u₀ hC_iff col hCol
              hxF.1 hyF.1 hdiff with ⟨k, hwk⟩
            have hFlipXY := hOddWalkFlip k x y hwk hxyNe
            have hSubAB : A' ∪ B' ⊆ insert x A' ∪ B :=
              Finset.union_subset_union (Finset.subset_insert x A') (Finset.erase_subset y B)
            have hDisj' : Disjoint (A' ∪ B') S := Disjoint.mono_left hSubAB hDisj
            have hxNot : x ∉ (A' ∪ B') ∪ S := by
              simp only [Finset.mem_union, not_or]
              refine ⟨⟨hxA, fun hxB' => ?_⟩, Finset.disjoint_left.mp hDisj (Finset.mem_union_left B (Finset.mem_insert_self x A'))⟩
              have hxf := (Finset.mem_filter.mp (hB'sub hxB')).2
              rw [hxF.2] at hxf; exact absurd hxf (by decide)
            have hyNot : y ∉ (A' ∪ B') ∪ S := by
              simp only [Finset.mem_union, not_or]
              refine ⟨⟨fun hyA' => ?_, Finset.notMem_erase y B⟩,
                Finset.disjoint_left.mp hDisj (Finset.mem_union_right (insert x A') hyB)⟩
              have hyt := (Finset.mem_filter.mp (hA'sub hyA')).2
              rw [hyF.2] at hyt; exact absurd hyt (by decide)
            have hEqSet : insert x (insert y ((A' ∪ B') ∪ S)) = (insert x A' ∪ B) ∪ S := by
              ext z; simp only [B', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
              by_cases hzy : z = y
              · subst hzy; simp [hyB]
              · simp [hzy]; tauto
            rw [← hEqSet]
            exact (ih B' hA'sub hB'sub hCard' S hDisj').trans (hFlipXY.2 ((A' ∪ B') ∪ S) hxNot hyNot)
        have hC_eq : C.filter (fun x => col x = true) ∪ C.filter (fun x => col x = false) = C := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]
          cases col x <;> simp
        intro S hDisj
        rw [← hC_eq] at hDisj ⊢
        exact hFlipBip _ _ (Finset.Subset.refl _) (Finset.Subset.refl _) hCardEq S hDisj
      · -- Case (c): `C` is non-bipartite of even order → every pair `x ≠ y ∈ C` has an odd walk!
        have hPairAll : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → CanFlipPair x y := fun x hx y hy hxy =>
          let ⟨k, hwk⟩ := exists_odd_walk_of_nonbipartite (switchAdj Prem U) switchAdj_symm C u₀ hC_iff hNonBip x hx y hy
          hOddWalkFlip k x y hwk hxy
        have hFlipEven : ∀ (n : ℕ) (A : Finset E), A ⊆ C → A.card = 2 * n →
            ∀ (S : Finset E), Disjoint A S →
            evalFullTN inc (netOf S) ∅ = evalFullTN inc (netOf (A ∪ S)) ∅ := by
          intro n
          induction n with
          | zero =>
            intro A _ hCard S _
            have hA : A = ∅ := Finset.card_eq_zero.mp hCard
            simp [hA]
          | succ n ih =>
            intro A hAsub hCard S hDisj
            have hPos : 0 < A.card := by omega
            rcases Finset.card_pos.mp hPos with ⟨x, hxA⟩
            have hPos2 : 0 < (A.erase x).card := by rw [Finset.card_erase_of_mem hxA]; omega
            rcases Finset.card_pos.mp hPos2 with ⟨y, hyAx⟩
            have hyA : y ∈ A := Finset.mem_of_mem_erase hyAx
            have hxy : x ≠ y := (Finset.mem_erase.mp hyAx).1.symm
            let A' := (A.erase x).erase y
            have hCard' : A'.card = 2 * n := by
              rw [Finset.card_erase_of_mem hyAx, Finset.card_erase_of_mem hxA]; omega
            have hA'sub : A' ⊆ C :=
              Finset.Subset.trans (Finset.erase_subset _ _) (Finset.Subset.trans (Finset.erase_subset _ _) hAsub)
            have hDisj' : Disjoint A' S :=
              Disjoint.mono_left (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hDisj
            have hxNot : x ∉ A' ∪ S := by
              rw [Finset.mem_union, not_or]
              exact ⟨fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl,
                     Finset.disjoint_left.mp hDisj hxA⟩
            have hyNot : y ∉ A' ∪ S := by
              rw [Finset.mem_union, not_or]
              exact ⟨Finset.notMem_erase y _, Finset.disjoint_left.mp hDisj hyA⟩
            have hEqSet : insert x (insert y (A' ∪ S)) = A ∪ S := by
              ext z; simp only [A', Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
              by_cases hzx : z = x
              · subst hzx; simp [hxA]
              · by_cases hzy : z = y
                · subst hzy; simp [hyA, hzx]
                · simp [hzx, hzy]
            rw [← hEqSet]
            exact (ih A' hA'sub hCard' S hDisj').trans
              ((hPairAll x (hAsub hxA) y (hAsub hyA) hxy).2 (A' ∪ S) hxNot hyNot)
        rcases hEvenC with ⟨n, hn⟩
        have hCard2 : C.card = 2 * n := by
          change (switchComp Prem U u₀).card = 2 * n
          omega
        exact hFlipEven n C (Finset.Subset.refl C) hCard2
    -- Finally, flip all components of `U` one by one from `∅` to `U`!
    have hCompDisj : ∀ u ∈ U, ∀ v ∈ U, switchComp Prem U u = switchComp Prem U v ∨
        Disjoint (switchComp Prem U u) (switchComp Prem U v) := by
      intro u _ v _
      by_cases hRel : Relation.ReflTransGen (switchAdj Prem U) u v
      · left; ext w; simp only [switchComp, Finset.mem_filter]
        exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans
                 (reflTransGen_iff_exists_walkLen.mpr (let ⟨n, wn⟩ := reflTransGen_iff_exists_walkLen.mp hRel;
                   ⟨n, walkLen_symm switchAdj_symm wn⟩)) huw⟩,
               fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans hRel hvw⟩⟩
      · right; rw [Finset.disjoint_left]; intro w hwu hwv
        have hwv' : Relation.ReflTransGen (switchAdj Prem U) w v := by
          rcases reflTransGen_iff_exists_walkLen.mp (Finset.mem_filter.mp hwv).2 with ⟨n, wn⟩
          exact reflTransGen_iff_exists_walkLen.mpr ⟨n, walkLen_symm switchAdj_symm wn⟩
        exact hRel (Relation.ReflTransGen.trans (Finset.mem_filter.mp hwu).2 hwv')
    have hFlipComps : ∀ (K : Finset (Finset E)), (∀ C ∈ K, ∃ u ∈ U, C = switchComp Prem U u) →
        evalFullTN inc (netOf ∅) ∅ = evalFullTN inc (netOf (K.biUnion id)) ∅ := by
      intro K
      induction K using Finset.induction_on with
      | empty => intro _; simp
      | @insert C K' hCK ih =>
        intro hAll
        rcases hAll C (Finset.mem_insert_self C K') with ⟨u, huU, rfl⟩
        have hK' : ∀ C' ∈ K', ∃ v ∈ U, C' = switchComp Prem U v :=
          fun C' hC' => hAll C' (Finset.mem_insert_of_mem hC')
        have hDisj : Disjoint (switchComp Prem U u) (K'.biUnion id) := by
          rw [Finset.disjoint_biUnion_right]
          intro C' hC'
          rcases hK' C' hC' with ⟨v, hvU, rfl⟩
          rcases hCompDisj u huU v hvU with hEq | hD
          · exact absurd (hEq ▸ hC') hCK
          · exact hD
        rw [Finset.biUnion_insert]
        exact (ih hK').trans (hFlipComp u huU (K'.biUnion id) hDisj)
    let AllComps : Finset (Finset E) := U.image (switchComp Prem U)
    have hBiUnion : AllComps.biUnion id = U := by
      ext v; simp only [AllComps, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨_, ⟨u, _, rfl⟩, hv⟩; exact (Finset.mem_filter.mp hv).1
      · intro hv; exact ⟨switchComp Prem U v, ⟨v, hv, rfl⟩, Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩⟩
    rw [← hNetEmpty, ← hNetU, ← hBiUnion]
    exact hFlipComps AllComps (fun C hC => by
      rcases Finset.mem_image.mp hC with ⟨u, huU, rfl⟩; exact ⟨u, huU, rfl⟩)
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **HEADLINE THEOREM 1C (`le3_changingFactors_hyperTNEntails_iff_dim1` — Universal `≤ 3`-Changing-Factor Cutoff):**
On **ANY** finite hypergraph `(E, L, inc)` with at most `3` changing factors (`U.card ≤ 3`, every
`e ∉ U` shared via `({e}, inc e) ∈ Prem`) and **ARBITRARILY MANY** boundary-closed premises:
  `HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem`! -/
theorem le3_changingFactors_hyperTNEntails_iff_dim1 {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (U : Finset E)
    (hUcard : U.card ≤ 3)
    (hShared : ∀ e : E, e ∉ U → ({e}, inc e) ∈ Prem)
    (hBdry : ∀ p ∈ Prem, boundaryLegs inc p.1 ⊆ p.2)
    (hOsub : ∀ p ∈ Prem, p.2 ⊆ p.1.biUnion inc) :
    HyperTNEntails inc Prem ↔ HyperTNEntailsDim1 inc Prem := by
  by_cases hAll : ∃ p ∈ Prem, U ⊆ p.1
  · -- A single premise covers ALL changing factors `U` ⇒ 1 monochromatic flip settles `HyperTNEntails`!
    rcases hAll with ⟨p, hp, hUp⟩
    have hEnt : HyperTNEntails inc Prem := fun Dom _ _ T₁ T₂ hPrem =>
      evalFullTN_eq_of_monoFlip inc p.1 p.2 (hBdry p hp) (hOsub p hp) T₁ T₂ T₁ T₂ (hPrem p hp)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun e hne => eq_of_singleton_prem hPrem (hShared e (fun heU => hne (hUp heU))))
    exact ⟨fun _ T₁ T₂ hP => hEnt (fun _ => PUnit) T₁ T₂ hP, fun _ => hEnt⟩
  · -- No premise covers `U`, so every `p ∈ Prem` has `(p.1 ∩ U).card ≤ 2` ⇒ Theorem 1B applies!
    push Not at hAll
    have hLe2 : ∀ p ∈ Prem, (p.1 ∩ U).card ≤ 2 := by
      intro p hp
      have hStrict : p.1 ∩ U ⊂ U := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_right, fun hEq => hAll p hp (hEq ▸ Finset.inter_subset_left)⟩
      have hLt : (p.1 ∩ U).card < U.card := Finset.card_lt_card hStrict
      omega
    exact (le2_switchesPerPremise_hyperTNEntails_iff inc Prem U hShared hLe2 hBdry hOsub).1

end SwitchClosureDichotomy

/-! ==========================================================================
## Part 2 — Unsummed-Leg Slicing, Failed Relator-Arc Compiler, & 5-Premise Double-Triangle Transition
========================================================================== -/

section UnsummedLegsAndFivePremDoubleTriangle

/-- **HEADLINE THEOREM 2A (`hyperTNEntails_slice_unsummed_legs` — Permanently Open Leg Slicing):**
On **ANY** finite hypergraph `(E, L, inc)` (arbitrary leg degrees!) and **ANY** premise set `Prem`,
let `Uopen ⊆ L` be a set of legs summed in NO premise (`∀ l ∈ Uopen, ∀ p ∈ Prem, l ∈ p.1.biUnion inc → l ∈ p.2`).
If `¬ HyperTNEntails inc Prem`, then there exists a real counterexample `(T₁', T₂')` in which
**every leg `l ∈ Uopen` has dimension `1` (`PUnit`)**! -/
theorem hyperTNEntails_slice_unsummed_legs {E L : Type}
    [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) (Uopen : Finset L)
    (hOsub : ∀ p ∈ Prem, p.2 ⊆ p.1.biUnion inc)
    (hUnsum : ∀ l ∈ Uopen, ∀ p ∈ Prem, l ∈ p.1.biUnion inc → l ∈ p.2)
    (hNot : ¬ HyperTNEntails inc Prem) :
    ∃ (Dom : L → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
      (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)),
      (∀ l ∈ Uopen, Fintype.card (Dom l) = 1) ∧
      (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) ∧
      evalFullTN inc T₁ ∅ ≠ evalFullTN inc T₂ ∅ := by
  unfold HyperTNEntails at hNot
  push Not at hNot
  rcases hNot with ⟨Dom, hFin, hDec, T₁, T₂, hPrem, hNeq⟩
  -- Expand `evalFullTN inc T ∅` over `xU : LegAssign Dom (Uopen ∩ AllLegs)`!
  let AllLegs : Finset L := (Finset.univ : Finset E).biUnion inc
  let U0 : Finset L := Uopen ∩ AllLegs
  let Rest : Finset L := AllLegs \ U0
  let eSplit : (LegAssign Dom U0 × LegAssign Dom Rest) ≃ LegAssign Dom (AllLegs \ ∅) :=
    { toFun := fun ⟨xU, xR⟩ l =>
        if hl : l.1 ∈ U0 then xU ⟨l.1, hl⟩
        else xR ⟨l.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, hl⟩⟩
      invFun := fun w =>
        (fun l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp l.2).2, Finset.notMem_empty _⟩⟩,
         fun l => w ⟨l.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, Finset.notMem_empty _⟩⟩)
      left_inv := fun ⟨xU, xR⟩ => by
        ext ⟨l, hl⟩
        · simp [hl]
        · have hnot : l ∉ U0 := (Finset.mem_sdiff.mp hl).2
          simp [hnot]
      right_inv := fun w => by
        funext ⟨l, hl⟩
        by_cases hU : l ∈ U0 <;> simp [hU] }
  have hFullDecomp : ∀ (T : ∀ e : E, HNTensor Dom (inc e)),
      evalFullTN inc T ∅ (fun l => nomatch l.2) =
        ∑ xU : LegAssign Dom U0, ∑ xR : LegAssign Dom Rest,
          ∏ e : ↥(Finset.univ : Finset E),
            T e.1 (fun l => eSplit (xU, xR) ⟨l.1, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, Finset.notMem_empty _⟩⟩) := by
    intro T
    unfold evalFullTN evalSubTN
    rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro xU _
    apply Finset.sum_congr rfl; intro xR _
    apply Finset.prod_congr rfl; intro e _
    apply congrArg (T e.1); funext l
    have hnot : l.1 ∉ (∅ : Finset L) := Finset.notMem_empty _
    simp [hnot]
  have hNeVal : evalFullTN inc T₁ ∅ (fun l => nomatch l.2) ≠ evalFullTN inc T₂ ∅ (fun l => nomatch l.2) := by
    intro hEq; apply hNeq; funext x
    have hx : x = (fun l => nomatch l.2) := funext (fun l => nomatch l.2)
    rw [hx, hEq]
  rw [hFullDecomp T₁, hFullDecomp T₂] at hNeVal
  have hExSlice : ∃ xU : LegAssign Dom U0,
      (∑ xR : LegAssign Dom Rest,
        ∏ e : ↥(Finset.univ : Finset E),
          T₁ e.1 (fun l => eSplit (xU, xR) ⟨l.1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, Finset.notMem_empty _⟩⟩)) ≠
      (∑ xR : LegAssign Dom Rest,
        ∏ e : ↥(Finset.univ : Finset E),
          T₂ e.1 (fun l => eSplit (xU, xR) ⟨l.1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, Finset.notMem_empty _⟩⟩)) := by
    by_contra hAll; push Not at hAll
    exact hNeVal (Finset.sum_congr rfl (fun xU _ => hAll xU))
  rcases hExSlice with ⟨xU, hxU⟩
  -- Define sliced domain `Dom'` = `PUnit` on `Uopen`, `Dom l` outside `Uopen`!
  let Dom' : L → Type := fun l => if l ∈ Uopen then PUnit else Dom l
  let fin' : ∀ l, Fintype (Dom' l) := fun l => by
    dsimp only [Dom']; split_ifs <;> infer_instance
  let dec' : ∀ l, DecidableEq (Dom' l) := fun l => by
    dsimp only [Dom']; split_ifs <;> infer_instance
  let liftVal : ∀ (l : L), l ∈ AllLegs → Dom' l → Dom l := fun l hl v =>
    if hU : l ∈ Uopen then xU ⟨l, Finset.mem_inter.mpr ⟨hU, hl⟩⟩
    else cast (by dsimp only [Dom']; simp [hU]) v
  let T₁' : ∀ e : E, HNTensor Dom' (inc e) := fun e y =>
    T₁ e (fun l => liftVal l.1 (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩) (y l))
  let T₂' : ∀ e : E, HNTensor Dom' (inc e) := fun e y =>
    T₂ e (fun l => liftVal l.1 (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩) (y l))
  refine ⟨Dom', fin', dec', T₁', T₂', ?_, ?_, ?_⟩
  · -- Every `l ∈ Uopen` has `Fintype.card (Dom' l) = 1`!
    intro l hl
    have hEq : Dom' l = PUnit := by dsimp only [Dom']; simp [hl]
    exact Fintype.card_eq_one_iff.mpr ⟨cast hEq.symm PUnit.unit, fun a => by
      have : cast hEq a = PUnit.unit := rfl
      calc a = cast hEq.symm (cast hEq a) := by simp
        _ = cast hEq.symm PUnit.unit := by rw [this]⟩
  · -- Every premise `p ∈ Prem` agrees because NO leg in `Uopen` is summed in `p`!
    intro p hp
    funext y
    let IntP := p.1.biUnion inc \ p.2
    have hDisjInt : ∀ l : ↥IntP, l.1 ∉ Uopen := fun l hU =>
      (Finset.mem_sdiff.mp l.2).2 (hUnsum l.1 hU p hp (Finset.mem_sdiff.mp l.2).1)
    let eInt : LegAssign Dom' IntP ≃ LegAssign Dom IntP :=
      { toFun := fun w l => cast (by dsimp only [Dom']; simp [hDisjInt l]) (w l)
        invFun := fun w l => cast (by dsimp only [Dom']; simp [hDisjInt l]) (w l)
        left_inv := fun w => by funext l; simp
        right_inv := fun w => by funext l; simp }
    have hP2Sub : ∀ l : ↥p.2, l.1 ∈ AllLegs := fun l => by
      have h1 : l.1 ∈ p.1.biUnion inc := hOsub p hp l.2
      rcases Finset.mem_biUnion.mp h1 with ⟨e, _, hle⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩
    let yFull : LegAssign Dom p.2 := fun l => liftVal l.1 (hP2Sub l) (y l)
    have hEval : ∀ (T : ∀ e : E, HNTensor Dom (inc e)),
        evalSubTN inc (fun e z => T e (fun l => liftVal l.1 (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩) (z l))) p.1 p.2 y =
        evalSubTN inc T p.1 p.2 yFull := by
      intro T
      unfold evalSubTN
      rw [← Equiv.sum_comp eInt.symm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.prod_congr rfl; intro e _
      apply congrArg (T e.1); funext l
      by_cases hl : l.1 ∈ p.2
      · simp only [hl, ↓reduceDIte, yFull]
      · have hMemInt : l.1 ∈ IntP := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hl⟩
        have hNotU : l.1 ∉ Uopen := hDisjInt ⟨l.1, hMemInt⟩
        simp only [hl, ↓reduceDIte, liftVal, hNotU, eInt, Equiv.coe_fn_symm_mk]
        simp
    dsimp only [T₁', T₂']
    rw [hEval T₁, hEval T₂, hPrem p hp]
  · -- Full contractions still differ because `LegAssign Dom' (AllLegs \ ∅) ≃ LegAssign Dom Rest`!
    let eFull : LegAssign Dom Rest ≃ LegAssign Dom' (AllLegs \ ∅) :=
      { toFun := fun xR l =>
          if hU : l.1 ∈ Uopen then
            cast (by dsimp only [Dom']; simp [hU]) PUnit.unit
          else
            cast (by dsimp only [Dom']; simp [hU])
              (xR ⟨l.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, fun hm => hU (Finset.mem_inter.mp hm).1⟩⟩)
        invFun := fun w l =>
          have hNotU : l.1 ∉ Uopen := fun hU =>
            (Finset.mem_sdiff.mp l.2).2 (Finset.mem_inter.mpr ⟨hU, (Finset.mem_sdiff.mp l.2).1⟩)
          cast (by dsimp only [Dom']; simp [hNotU])
            (w ⟨l.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp l.2).1, Finset.notMem_empty _⟩⟩)
        left_inv := fun xR => by
          funext l
          have hNotU : l.1 ∉ Uopen := fun hU =>
            (Finset.mem_sdiff.mp l.2).2 (Finset.mem_inter.mpr ⟨hU, (Finset.mem_sdiff.mp l.2).1⟩)
          simp [hNotU]
        right_inv := fun w => by
          funext l
          by_cases hU : l.1 ∈ Uopen
          · simp only [hU, ↓reduceDIte]
            have hEq : Dom' l.1 = PUnit := by dsimp only [Dom']; simp [hU]
            have hUnit : cast hEq (w l) = PUnit.unit := rfl
            calc cast hEq.symm PUnit.unit = cast hEq.symm (cast hEq (w l)) := by rw [hUnit]
              _ = w l := by simp
          · simp [hU] }
    have hSliceEq : ∀ (T : ∀ e : E, HNTensor Dom (inc e)),
        evalFullTN inc (fun e z => T e (fun l => liftVal l.1 (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, l.2⟩) (z l))) ∅ (fun l => nomatch l.2) =
        ∑ xR : LegAssign Dom Rest,
          ∏ e : ↥(Finset.univ : Finset E),
            T e.1 (fun l => eSplit (xU, xR) ⟨l.1, Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, Finset.notMem_empty _⟩⟩) := by
      intro T
      unfold evalFullTN evalSubTN
      rw [← Equiv.sum_comp eFull]
      apply Finset.sum_congr rfl; intro xR _
      apply Finset.prod_congr rfl; intro e _
      apply congrArg (T e.1); funext l
      have hNotE : l.1 ∉ (∅ : Finset L) := Finset.notMem_empty _
      have hMemAll : l.1 ∈ AllLegs := Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ e.1, l.2⟩
      by_cases hU : l.1 ∈ Uopen
      · have hU0 : l.1 ∈ U0 := Finset.mem_inter.mpr ⟨hU, hMemAll⟩
        simp [hNotE, liftVal, hU, eSplit, hU0]
      · have hNotU0 : l.1 ∉ U0 := fun hm => hU (Finset.mem_inter.mp hm).1
        simp only [hNotE, ↓reduceDIte, liftVal, hU, eFull, Equiv.coe_fn_mk, eSplit, hNotU0]
        simp
    intro hEq
    have hVal := congrFun hEq (fun l => nomatch l.2)
    dsimp only [T₁', T₂'] at hVal
    rw [hSliceEq T₁, hSliceEq T₂] at hVal
    exact hxU hVal

/-- Relator-arc gadget hypergraph for `⟨g | g = 1⟩`, `w = g^2`:
3 sites (`0 = a, 1 = b, 2 = s`) and 3 legs (`0, 1` parallel between `a, b`; `2` degree-3 selector on `{a, b, s}`). -/
def relArcInc : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1, 2}
  | 1 => {0, 1, 2}
  | 2 => {2}

/-- Observed premise family `{a}, {s}, {a, s}` on `relArcInc` (all incident legs open). -/
def relArcPrem : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {({0}, {0, 1, 2}), ({2}, {2}), ({0, 2}, {0, 1, 2})}

/-- **HEADLINE THEOREM 2B (`relatorArc_g_eq_1_not_entails_dim1` — Failed Relator-Arc Rigidity):**
The candidate relator-arc gadget for `⟨g | g = 1⟩`, `w = g^2` fails rigidity already in dimension `1`,
even for strictly positive (nonsingular) scalar assignments `(1, 1, 1)` vs `(1, 2, 1)`! -/
theorem relatorArc_g_eq_1_not_entails_dim1 :
    ¬ HyperTNEntailsDim1 relArcInc relArcPrem ∧ ¬ HyperTNEntails relArcInc relArcPrem := by
  have hNot1 : ¬ HyperTNEntailsDim1 relArcInc relArcPrem := by
    intro hEnt
    let T₁ : ∀ e : Fin 3, HNTensor (fun _ : Fin 3 => PUnit) (relArcInc e) := fun _ _ => (1 : ℝ)
    let T₂ : ∀ e : Fin 3, HNTensor (fun _ : Fin 3 => PUnit) (relArcInc e) := fun e _ =>
      if e = 1 then (2 : ℝ) else (1 : ℝ)
    have hPrem : ∀ p ∈ relArcPrem, evalSubTN relArcInc T₁ p.1 p.2 = evalSubTN relArcInc T₂ p.1 p.2 := by
      intro p hp
      funext y
      rw [evalSubTN_dim1, evalSubTN_dim1]
      simp only [relArcPrem, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · simp [T₁, T₂]
      · simp [T₁, T₂]
      · simp [T₁, T₂, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    have hFull := congrFun (hEnt T₁ T₂ hPrem) (fun l => nomatch l.2)
    unfold evalFullTN at hFull
    rw [evalSubTN_dim1, evalSubTN_dim1] at hFull
    simp only [T₁, T₂, Fin.prod_univ_three] at hFull
    norm_num at hFull
  exact ⟨hNot1, fun hAll => hNot1 (fun T₁ T₂ hP => hAll (fun _ => PUnit) T₁ T₂ hP)⟩

/-- Sharp 5-premise connected exact-boundary family on the double triangle:
`{h,x}, {h,x,y,u}, {h,x,y,v}, {h,u,v}, {h,y,u,v}` (masks `3, 15, 23, 25, 29`). -/
def dtPrem5UnobsHub : Finset (Finset (Fin 5) × Finset (Fin 6)) :=
  {dtPrem {0, 1}, dtPrem {0, 1, 2, 3}, dtPrem {0, 1, 2, 4}, dtPrem {0, 3, 4}, dtPrem {0, 2, 3, 4}}

/-- **HEADLINE THEOREM 2C-i (`dt_5prem_unobsHub_properties`):**
The 5-premise family `dtPrem5UnobsHub` simultaneously has:
1. NO singleton hub observation (`{0} ∉ Prem.fst`),
2. cross-lobe coupled premises (`{0,1,2,3}` meets both `{1,2}` and `{3,4}`), and
3. ZERO eligible feedback cuts (every edge `l : Fin 6` is summed inside some premise)! -/
theorem dt_5prem_unobsHub_properties :
    (∀ p ∈ dtPrem5UnobsHub, p.1 ≠ {0}) ∧
    (∃ p ∈ dtPrem5UnobsHub, (∃ a ∈ p.1, a = 1 ∨ a = 2) ∧ (∃ b ∈ p.1, b = 3 ∨ b = 4)) ∧
    (∀ l : Fin 6, ∃ p ∈ dtPrem5UnobsHub, l ∈ p.1.biUnion dtInc ∧ l ∉ p.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [dtPrem5UnobsHub, dtPrem, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨dtPrem {0, 1, 2, 3}, by simp [dtPrem5UnobsHub], ⟨1, by decide, Or.inl rfl⟩, ⟨3, by decide, Or.inl rfl⟩⟩
  · intro l
    fin_cases l
    · exact ⟨dtPrem {0, 1}, by simp [dtPrem5UnobsHub], by decide, by decide⟩
    · exact ⟨dtPrem {0, 1, 2, 3}, by simp [dtPrem5UnobsHub], by decide, by decide⟩
    · exact ⟨dtPrem {0, 1, 2, 3}, by simp [dtPrem5UnobsHub], by decide, by decide⟩
    · exact ⟨dtPrem {0, 3, 4}, by simp [dtPrem5UnobsHub], by decide, by decide⟩
    · exact ⟨dtPrem {0, 3, 4}, by simp [dtPrem5UnobsHub], by decide, by decide⟩
    · exact ⟨dtPrem {0, 3, 4}, by simp [dtPrem5UnobsHub], by decide, by decide⟩

/-- **HEADLINE THEOREM 2C-ii (`dt_5prem_unobsHub_entails_dim1`):**
In dimension `1` (`PUnit`), `dtPrem5UnobsHub` entails full contraction equality unconditionally via
the integral incidence identity `χ_{31} = -χ_3 + χ_{15} + χ_{23} + χ_{25} - χ_{29}`! -/
theorem dt_5prem_unobsHub_entails_dim1 :
    HyperTNEntailsDim1 dtInc dtPrem5UnobsHub := by
  intro T₁ T₂ hP
  funext x₀
  unfold evalFullTN
  rw [evalSubTN_dim1, evalSubTN_dim1]
  let a (i : Fin 5) : ℝ := T₁ i (fun _ => PUnit.unit)
  let b (i : Fin 5) : ℝ := T₂ i (fun _ => PUnit.unit)
  have hEqOf : ∀ A : Finset (Fin 5), dtPrem A ∈ dtPrem5UnobsHub →
      (∏ e ∈ A, a e) = (∏ e ∈ A, b e) := by
    intro A hA
    have h := congrFun (hP (dtPrem A) hA) (fun _ => PUnit.unit)
    rwa [evalSubTN_dim1, evalSubTN_dim1] at h
  have h3 : a 0 * a 1 = b 0 * b 1 := by
    have h := hEqOf {0, 1} (by simp [dtPrem5UnobsHub])
    simpa [Finset.prod_pair (by decide : (0 : Fin 5) ≠ 1)] using h
  have h15 : a 0 * a 1 * a 2 * a 3 = b 0 * b 1 * b 2 * b 3 := by
    have h := hEqOf {0, 1, 2, 3} (by simp [dtPrem5UnobsHub])
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : Fin 5) ≠ 3),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : Fin 5) ≠ 3)] at h
    linarith
  have h23 : a 0 * a 1 * a 2 * a 4 = b 0 * b 1 * b 2 * b 4 := by
    have h := hEqOf {0, 1, 2, 4} (by simp [dtPrem5UnobsHub])
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : Fin 5) ≠ 4),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (2 : Fin 5) ≠ 4)] at h
    linarith
  have h25 : a 0 * a 3 * a 4 = b 0 * b 3 * b 4 := by
    have h := hEqOf {0, 3, 4} (by simp [dtPrem5UnobsHub])
    rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)] at h
    linarith
  have h29 : a 0 * a 2 * a 3 * a 4 = b 0 * b 2 * b 3 * b 4 := by
    have h := hEqOf {0, 2, 3, 4} (by simp [dtPrem5UnobsHub])
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide : (3 : Fin 5) ≠ 4)] at h
    linarith
  change (∏ i : Fin 5, a i) = ∏ i : Fin 5, b i
  rw [Fin.prod_univ_five, Fin.prod_univ_five]
  by_cases h0a : a 0 * a 1 = 0
  · have hb0 : b 0 * b 1 = 0 := by linarith
    calc a 0 * a 1 * a 2 * a 3 * a 4 = (a 0 * a 1) * (a 2 * a 3 * a 4) := by ring
      _ = 0 := by rw [h0a, zero_mul]
      _ = (b 0 * b 1) * (b 2 * b 3 * b 4) := by rw [hb0, zero_mul]
      _ = b 0 * b 1 * b 2 * b 3 * b 4 := by ring
  · by_cases h0b : a 0 * a 2 * a 3 * a 4 = 0
    · have hb0 : b 0 * b 2 * b 3 * b 4 = 0 := by linarith
      calc a 0 * a 1 * a 2 * a 3 * a 4 = a 1 * (a 0 * a 2 * a 3 * a 4) := by ring
        _ = 0 := by rw [h0b, mul_zero]
        _ = b 1 * (b 0 * b 2 * b 3 * b 4) := by rw [hb0, mul_zero]
        _ = b 0 * b 1 * b 2 * b 3 * b 4 := by ring
    · have hNz : (a 0 * a 1) * (a 0 * a 2 * a 3 * a 4) ≠ 0 := mul_ne_zero h0a h0b
      have hKey : ((a 0 * a 1) * (a 0 * a 2 * a 3 * a 4)) * (a 0 * a 1 * a 2 * a 3 * a 4) =
          ((a 0 * a 1) * (a 0 * a 2 * a 3 * a 4)) * (b 0 * b 1 * b 2 * b 3 * b 4) := by
        calc ((a 0 * a 1) * (a 0 * a 2 * a 3 * a 4)) * (a 0 * a 1 * a 2 * a 3 * a 4)
            = (a 0 * a 1 * a 2 * a 3) * (a 0 * a 1 * a 2 * a 4) * (a 0 * a 3 * a 4) := by ring
          _ = (b 0 * b 1 * b 2 * b 3) * (b 0 * b 1 * b 2 * b 4) * (b 0 * b 3 * b 4) := by rw [h15, h23, h25]
          _ = ((b 0 * b 1) * (b 0 * b 2 * b 3 * b 4)) * (b 0 * b 1 * b 2 * b 3 * b 4) := by ring
          _ = ((a 0 * a 1) * (a 0 * a 2 * a 3 * a 4)) * (b 0 * b 1 * b 2 * b 3 * b 4) := by rw [h3, h29]
      exact mul_left_cancel₀ hNz hKey

/-- Coupled diagonal-lobe tensor family on the double triangle with `Fin 2` on every leg:
`h` carries a 2×2 coupling matrix `H i j` between lobe-1 diagonal index `i` and lobe-2 diagonal index `j`,
while `x, y, u, v` are diagonal vectors on their respective lobes. -/
def dtCoupledT (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ) :
    ∀ e : Fin 5, HNTensor (fun _ : Fin 6 => Fin 2) (dtInc e)
  | 0 => fun z =>
      let l0 := z ⟨0, by decide⟩; let l1 := z ⟨1, by decide⟩
      let l3 := z ⟨3, by decide⟩; let l4 := z ⟨4, by decide⟩
      if l0 = l1 ∧ l3 = l4 then H l0 l3 else 0
  | 1 => fun z => if z ⟨0, by decide⟩ = z ⟨2, by decide⟩ then x (z ⟨0, by decide⟩) else 0
  | 2 => fun z => if z ⟨1, by decide⟩ = z ⟨2, by decide⟩ then y (z ⟨1, by decide⟩) else 0
  | 3 => fun z => if z ⟨3, by decide⟩ = z ⟨5, by decide⟩ then u (z ⟨3, by decide⟩) else 0
  | 4 => fun z => if z ⟨4, by decide⟩ = z ⟨5, by decide⟩ then v (z ⟨4, by decide⟩) else 0

private lemma dtPrem3_m1 : (1 : Fin 6) ∈ (dtPrem {0, 1}).2 := by decide
private lemma dtPrem3_m2 : (2 : Fin 6) ∈ (dtPrem {0, 1}).2 := by decide
private lemma dtPrem3_m3 : (3 : Fin 6) ∈ (dtPrem {0, 1}).2 := by decide
private lemma dtPrem3_m4 : (4 : Fin 6) ∈ (dtPrem {0, 1}).2 := by decide
private lemma dtPrem15_m4 : (4 : Fin 6) ∈ (dtPrem {0, 1, 2, 3}).2 := by decide
private lemma dtPrem15_m5 : (5 : Fin 6) ∈ (dtPrem {0, 1, 2, 3}).2 := by decide
private lemma dtPrem23_m3 : (3 : Fin 6) ∈ (dtPrem {0, 1, 2, 4}).2 := by decide
private lemma dtPrem23_m5 : (5 : Fin 6) ∈ (dtPrem {0, 1, 2, 4}).2 := by decide
private lemma dtPrem25_m0 : (0 : Fin 6) ∈ (dtPrem {0, 3, 4}).2 := by decide
private lemma dtPrem25_m1 : (1 : Fin 6) ∈ (dtPrem {0, 3, 4}).2 := by decide
private lemma dtPrem29_m0 : (0 : Fin 6) ∈ (dtPrem {0, 2, 3, 4}).2 := by decide
private lemma dtPrem29_m2 : (2 : Fin 6) ∈ (dtPrem {0, 2, 3, 4}).2 := by decide

private lemma dtCoupled_eval_3 (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ)
    (z : LegAssign (fun _ : Fin 6 => Fin 2) (dtPrem {0, 1}).2) :
    evalSubTN dtInc (dtCoupledT H x y u v) (dtPrem {0, 1}).1 (dtPrem {0, 1}).2 z =
      if z ⟨1, dtPrem3_m1⟩ = z ⟨2, dtPrem3_m2⟩ ∧ z ⟨3, dtPrem3_m3⟩ = z ⟨4, dtPrem3_m4⟩
      then H (z ⟨1, dtPrem3_m1⟩) (z ⟨3, dtPrem3_m3⟩) * x (z ⟨1, dtPrem3_m1⟩) else 0 := by
  have hInt : (dtPrem {0, 1}).1.biUnion dtInc \ (dtPrem {0, 1}).2 = {0} := by decide
  let e : Fin 2 ≃ LegAssign (fun _ : Fin 6 => Fin 2) ((dtPrem {0, 1}).1.biUnion dtInc \ (dtPrem {0, 1}).2) :=
    { toFun := fun a l => a
      invFun := fun w => w ⟨0, by rw [hInt]; decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩
        have h0 : l = 0 := Finset.mem_singleton.mp (hInt ▸ hl)
        subst h0; rfl }
  unfold evalSubTN
  rw [← Equiv.sum_comp e]
  have hProd : ∀ a : Fin 2,
      (∏ f : ↥(dtPrem {0, 1}).1,
        dtCoupledT H x y u v f.1 (fun l =>
          if hl : l.1 ∈ (dtPrem {0, 1}).2 then z ⟨l.1, hl⟩
          else e a ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, l.2⟩, hl⟩⟩)) =
      (if a = z ⟨1, dtPrem3_m1⟩ ∧ z ⟨3, dtPrem3_m3⟩ = z ⟨4, dtPrem3_m4⟩ then H a (z ⟨3, dtPrem3_m3⟩) else 0) *
      (if a = z ⟨2, dtPrem3_m2⟩ then x a else 0) := by
    intro a
    have hU : (Finset.univ : Finset ↥(dtPrem {0, 1}).1) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simp only [dtPrem, Finset.mem_insert, Finset.mem_singleton] at hf; exact hf
    rw [hU, Finset.prod_pair (by decide)]
    have h0n : (0 : Fin 6) ∉ (dtPrem {0, 1}).2 := by decide
    simp only [dtCoupledT, e, Equiv.coe_fn_mk, h0n, dtPrem3_m1, dtPrem3_m2, dtPrem3_m3, dtPrem3_m4, ↓reduceDIte]
  simp_rw [hProd, Fin.sum_univ_two]
  generalize z ⟨1, dtPrem3_m1⟩ = v1; generalize z ⟨2, dtPrem3_m2⟩ = v2
  generalize z ⟨3, dtPrem3_m3⟩ = v3; generalize z ⟨4, dtPrem3_m4⟩ = v4
  fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;> fin_cases v4 <;> simp

private lemma dtCoupled_eval_15 (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ)
    (z : LegAssign (fun _ : Fin 6 => Fin 2) (dtPrem {0, 1, 2, 3}).2) :
    evalSubTN dtInc (dtCoupledT H x y u v) (dtPrem {0, 1, 2, 3}).1 (dtPrem {0, 1, 2, 3}).2 z =
      if z ⟨4, dtPrem15_m4⟩ = z ⟨5, dtPrem15_m5⟩
      then (H 0 (z ⟨4, dtPrem15_m4⟩) * x 0 * y 0 + H 1 (z ⟨4, dtPrem15_m4⟩) * x 1 * y 1) * u (z ⟨4, dtPrem15_m4⟩)
      else 0 := by
  have hInt : (dtPrem {0, 1, 2, 3}).1.biUnion dtInc \ (dtPrem {0, 1, 2, 3}).2 = {0, 1, 2, 3} := by decide
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
      LegAssign (fun _ : Fin 6 => Fin 2) ((dtPrem {0, 1, 2, 3}).1.biUnion dtInc \ (dtPrem {0, 1, 2, 3}).2) :=
    { toFun := fun ⟨a0, a1, a2, a3⟩ l =>
        match l.1 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
      invFun := fun w =>
        (w ⟨0, by rw [hInt]; decide⟩, w ⟨1, by rw [hInt]; decide⟩,
         w ⟨2, by rw [hInt]; decide⟩, w ⟨3, by rw [hInt]; decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩
        have hl' : l ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := hInt ▸ hl
        fin_cases l <;> simp_all }
  unfold evalSubTN
  rw [← Equiv.sum_comp e]
  have hProd : ∀ t : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      (∏ f : ↥(dtPrem {0, 1, 2, 3}).1,
        dtCoupledT H x y u v f.1 (fun l =>
          if hl : l.1 ∈ (dtPrem {0, 1, 2, 3}).2 then z ⟨l.1, hl⟩
          else e t ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, l.2⟩, hl⟩⟩)) =
      (if t.1 = t.2.1 ∧ t.2.2.2 = z ⟨4, dtPrem15_m4⟩ then H t.1 t.2.2.2 else 0) *
      (if t.1 = t.2.2.1 then x t.1 else 0) *
      (if t.2.1 = t.2.2.1 then y t.2.1 else 0) *
      (if t.2.2.2 = z ⟨5, dtPrem15_m5⟩ then u t.2.2.2 else 0) := by
    rintro ⟨a0, a1, a2, a3⟩
    have hU : (Finset.univ : Finset ↥(dtPrem {0, 1, 2, 3}).1) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simp only [dtPrem, Finset.mem_insert, Finset.mem_singleton] at hf; exact hf
    rw [hU, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    have h0n : (0 : Fin 6) ∉ (dtPrem {0, 1, 2, 3}).2 := by decide
    have h1n : (1 : Fin 6) ∉ (dtPrem {0, 1, 2, 3}).2 := by decide
    have h2n : (2 : Fin 6) ∉ (dtPrem {0, 1, 2, 3}).2 := by decide
    have h3n : (3 : Fin 6) ∉ (dtPrem {0, 1, 2, 3}).2 := by decide
    simp only [dtCoupledT, e, Equiv.coe_fn_mk, h0n, h1n, h2n, h3n, dtPrem15_m4, dtPrem15_m5, ↓reduceDIte]
    ring
  simp_rw [hProd, Fintype.sum_prod_type, Fin.sum_univ_two]
  generalize z ⟨4, dtPrem15_m4⟩ = v4; generalize z ⟨5, dtPrem15_m5⟩ = v5
  fin_cases v4 <;> fin_cases v5 <;> simp <;> ring

private lemma dtCoupled_eval_23 (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ)
    (z : LegAssign (fun _ : Fin 6 => Fin 2) (dtPrem {0, 1, 2, 4}).2) :
    evalSubTN dtInc (dtCoupledT H x y u v) (dtPrem {0, 1, 2, 4}).1 (dtPrem {0, 1, 2, 4}).2 z =
      if z ⟨3, dtPrem23_m3⟩ = z ⟨5, dtPrem23_m5⟩
      then (H 0 (z ⟨3, dtPrem23_m3⟩) * x 0 * y 0 + H 1 (z ⟨3, dtPrem23_m3⟩) * x 1 * y 1) * v (z ⟨3, dtPrem23_m3⟩)
      else 0 := by
  have hInt : (dtPrem {0, 1, 2, 4}).1.biUnion dtInc \ (dtPrem {0, 1, 2, 4}).2 = {0, 1, 2, 4} := by decide
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
      LegAssign (fun _ : Fin 6 => Fin 2) ((dtPrem {0, 1, 2, 4}).1.biUnion dtInc \ (dtPrem {0, 1, 2, 4}).2) :=
    { toFun := fun ⟨a0, a1, a2, a4⟩ l =>
        match l.1 with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a4
      invFun := fun w =>
        (w ⟨0, by rw [hInt]; decide⟩, w ⟨1, by rw [hInt]; decide⟩,
         w ⟨2, by rw [hInt]; decide⟩, w ⟨4, by rw [hInt]; decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩
        have hl' : l ∈ ({0, 1, 2, 4} : Finset (Fin 6)) := hInt ▸ hl
        fin_cases l <;> simp_all }
  unfold evalSubTN
  rw [← Equiv.sum_comp e]
  have hProd : ∀ t : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      (∏ f : ↥(dtPrem {0, 1, 2, 4}).1,
        dtCoupledT H x y u v f.1 (fun l =>
          if hl : l.1 ∈ (dtPrem {0, 1, 2, 4}).2 then z ⟨l.1, hl⟩
          else e t ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, l.2⟩, hl⟩⟩)) =
      (if t.1 = t.2.1 ∧ z ⟨3, dtPrem23_m3⟩ = t.2.2.2 then H t.1 (z ⟨3, dtPrem23_m3⟩) else 0) *
      (if t.1 = t.2.2.1 then x t.1 else 0) *
      (if t.2.1 = t.2.2.1 then y t.2.1 else 0) *
      (if t.2.2.2 = z ⟨5, dtPrem23_m5⟩ then v t.2.2.2 else 0) := by
    rintro ⟨a0, a1, a2, a4⟩
    have hU : (Finset.univ : Finset ↥(dtPrem {0, 1, 2, 4}).1) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simp only [dtPrem, Finset.mem_insert, Finset.mem_singleton] at hf; exact hf
    rw [hU, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    have h0n : (0 : Fin 6) ∉ (dtPrem {0, 1, 2, 4}).2 := by decide
    have h1n : (1 : Fin 6) ∉ (dtPrem {0, 1, 2, 4}).2 := by decide
    have h2n : (2 : Fin 6) ∉ (dtPrem {0, 1, 2, 4}).2 := by decide
    have h4n : (4 : Fin 6) ∉ (dtPrem {0, 1, 2, 4}).2 := by decide
    simp only [dtCoupledT, e, Equiv.coe_fn_mk, h0n, h1n, h2n, h4n, dtPrem23_m3, dtPrem23_m5, ↓reduceDIte]
    ring
  simp_rw [hProd, Fintype.sum_prod_type, Fin.sum_univ_two]
  generalize z ⟨3, dtPrem23_m3⟩ = v3; generalize z ⟨5, dtPrem23_m5⟩ = v5
  fin_cases v3 <;> fin_cases v5 <;> simp <;> ring

private lemma dtCoupled_eval_25 (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ)
    (z : LegAssign (fun _ : Fin 6 => Fin 2) (dtPrem {0, 3, 4}).2) :
    evalSubTN dtInc (dtCoupledT H x y u v) (dtPrem {0, 3, 4}).1 (dtPrem {0, 3, 4}).2 z =
      if z ⟨0, dtPrem25_m0⟩ = z ⟨1, dtPrem25_m1⟩
      then H (z ⟨0, dtPrem25_m0⟩) 0 * u 0 * v 0 + H (z ⟨0, dtPrem25_m0⟩) 1 * u 1 * v 1
      else 0 := by
  have hInt : (dtPrem {0, 3, 4}).1.biUnion dtInc \ (dtPrem {0, 3, 4}).2 = {3, 4, 5} := by decide
  let e : (Fin 2 × Fin 2 × Fin 2) ≃
      LegAssign (fun _ : Fin 6 => Fin 2) ((dtPrem {0, 3, 4}).1.biUnion dtInc \ (dtPrem {0, 3, 4}).2) :=
    { toFun := fun ⟨a3, a4, a5⟩ l =>
        match l.1 with | 3 => a3 | 4 => a4 | _ => a5
      invFun := fun w =>
        (w ⟨3, by rw [hInt]; decide⟩, w ⟨4, by rw [hInt]; decide⟩, w ⟨5, by rw [hInt]; decide⟩)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩
        have hl' : l ∈ ({3, 4, 5} : Finset (Fin 6)) := hInt ▸ hl
        fin_cases l <;> simp_all }
  unfold evalSubTN
  rw [← Equiv.sum_comp e]
  have hProd : ∀ t : Fin 2 × Fin 2 × Fin 2,
      (∏ f : ↥(dtPrem {0, 3, 4}).1,
        dtCoupledT H x y u v f.1 (fun l =>
          if hl : l.1 ∈ (dtPrem {0, 3, 4}).2 then z ⟨l.1, hl⟩
          else e t ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, l.2⟩, hl⟩⟩)) =
      (if z ⟨0, dtPrem25_m0⟩ = z ⟨1, dtPrem25_m1⟩ ∧ t.1 = t.2.1 then H (z ⟨0, dtPrem25_m0⟩) t.1 else 0) *
      (if t.1 = t.2.2 then u t.1 else 0) *
      (if t.2.1 = t.2.2 then v t.2.1 else 0) := by
    rintro ⟨a3, a4, a5⟩
    have hU : (Finset.univ : Finset ↥(dtPrem {0, 3, 4}).1) =
        {⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simp only [dtPrem, Finset.mem_insert, Finset.mem_singleton] at hf; exact hf
    rw [hU, Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    have h3n : (3 : Fin 6) ∉ (dtPrem {0, 3, 4}).2 := by decide
    have h4n : (4 : Fin 6) ∉ (dtPrem {0, 3, 4}).2 := by decide
    have h5n : (5 : Fin 6) ∉ (dtPrem {0, 3, 4}).2 := by decide
    simp only [dtCoupledT, e, Equiv.coe_fn_mk, dtPrem25_m0, dtPrem25_m1, h3n, h4n, h5n, ↓reduceDIte]
    ring
  simp_rw [hProd, Fintype.sum_prod_type, Fin.sum_univ_two]
  generalize z ⟨0, dtPrem25_m0⟩ = v0; generalize z ⟨1, dtPrem25_m1⟩ = v1
  fin_cases v0 <;> fin_cases v1 <;> simp

private lemma dtCoupled_eval_29 (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ)
    (z : LegAssign (fun _ : Fin 6 => Fin 2) (dtPrem {0, 2, 3, 4}).2) :
    evalSubTN dtInc (dtCoupledT H x y u v) (dtPrem {0, 2, 3, 4}).1 (dtPrem {0, 2, 3, 4}).2 z =
      if z ⟨0, dtPrem29_m0⟩ = z ⟨2, dtPrem29_m2⟩
      then (H (z ⟨0, dtPrem29_m0⟩) 0 * u 0 * v 0 + H (z ⟨0, dtPrem29_m0⟩) 1 * u 1 * v 1) * y (z ⟨0, dtPrem29_m0⟩)
      else 0 := by
  have hInt : (dtPrem {0, 2, 3, 4}).1.biUnion dtInc \ (dtPrem {0, 2, 3, 4}).2 = {1, 3, 4, 5} := by decide
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃
      LegAssign (fun _ : Fin 6 => Fin 2) ((dtPrem {0, 2, 3, 4}).1.biUnion dtInc \ (dtPrem {0, 2, 3, 4}).2) :=
    { toFun := fun ⟨a1, a3, a4, a5⟩ l =>
        match l.1 with | 1 => a1 | 3 => a3 | 4 => a4 | _ => a5
      invFun := fun w =>
        (w ⟨1, by rw [hInt]; decide⟩, w ⟨3, by rw [hInt]; decide⟩,
         w ⟨4, by rw [hInt]; decide⟩, w ⟨5, by rw [hInt]; decide⟩)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun w => by
        funext ⟨l, hl⟩
        have hl' : l ∈ ({1, 3, 4, 5} : Finset (Fin 6)) := hInt ▸ hl
        fin_cases l <;> simp_all }
  unfold evalSubTN
  rw [← Equiv.sum_comp e]
  have hProd : ∀ t : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      (∏ f : ↥(dtPrem {0, 2, 3, 4}).1,
        dtCoupledT H x y u v f.1 (fun l =>
          if hl : l.1 ∈ (dtPrem {0, 2, 3, 4}).2 then z ⟨l.1, hl⟩
          else e t ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, l.2⟩, hl⟩⟩)) =
      (if z ⟨0, dtPrem29_m0⟩ = t.1 ∧ t.2.1 = t.2.2.1 then H (z ⟨0, dtPrem29_m0⟩) t.2.1 else 0) *
      (if t.1 = z ⟨2, dtPrem29_m2⟩ then y t.1 else 0) *
      (if t.2.1 = t.2.2.2 then u t.2.1 else 0) *
      (if t.2.2.1 = t.2.2.2 then v t.2.2.1 else 0) := by
    rintro ⟨a1, a3, a4, a5⟩
    have hU : (Finset.univ : Finset ↥(dtPrem {0, 2, 3, 4}).1) =
        {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
      simp only [dtPrem, Finset.mem_insert, Finset.mem_singleton] at hf; exact hf
    rw [hU, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    have h1n : (1 : Fin 6) ∉ (dtPrem {0, 2, 3, 4}).2 := by decide
    have h3n : (3 : Fin 6) ∉ (dtPrem {0, 2, 3, 4}).2 := by decide
    have h4n : (4 : Fin 6) ∉ (dtPrem {0, 2, 3, 4}).2 := by decide
    have h5n : (5 : Fin 6) ∉ (dtPrem {0, 2, 3, 4}).2 := by decide
    simp only [dtCoupledT, e, Equiv.coe_fn_mk, dtPrem29_m0, dtPrem29_m2, h1n, h3n, h4n, h5n, ↓reduceDIte]
    ring
  simp_rw [hProd, Fintype.sum_prod_type, Fin.sum_univ_two]
  generalize z ⟨0, dtPrem29_m0⟩ = v0; generalize z ⟨2, dtPrem29_m2⟩ = v2
  fin_cases v0 <;> fin_cases v2 <;> simp <;> ring

private lemma dtCoupled_eval_full (H : Fin 2 → Fin 2 → ℝ) (x y u v : Fin 2 → ℝ) :
    evalFullTN dtInc (dtCoupledT H x y u v) ∅ (fun l => nomatch l.2) =
      (H 0 0 * u 0 * v 0 + H 0 1 * u 1 * v 1) * x 0 * y 0 +
      (H 1 0 * u 0 * v 0 + H 1 1 * u 1 * v 1) * x 1 * y 1 := by
  have hInt : (Finset.univ : Finset (Fin 5)).biUnion dtInc \ ∅ = Finset.univ := by decide
  let e : ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2)) ≃
      LegAssign (fun _ : Fin 6 => Fin 2) ((Finset.univ : Finset (Fin 5)).biUnion dtInc \ ∅) :=
    { toFun := fun ⟨⟨a0, a1, a2⟩, ⟨a3, a4, a5⟩⟩ l =>
        match l.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
      invFun := fun w =>
        ((w ⟨0, by rw [hInt]; exact Finset.mem_univ _⟩,
          w ⟨1, by rw [hInt]; exact Finset.mem_univ _⟩,
          w ⟨2, by rw [hInt]; exact Finset.mem_univ _⟩),
         (w ⟨3, by rw [hInt]; exact Finset.mem_univ _⟩,
          w ⟨4, by rw [hInt]; exact Finset.mem_univ _⟩,
          w ⟨5, by rw [hInt]; exact Finset.mem_univ _⟩))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun w => by funext ⟨l, hl⟩; fin_cases l <;> rfl }
  unfold evalFullTN evalSubTN
  rw [← Equiv.sum_comp e]
  have hProd : ∀ t : (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2),
      (∏ f : ↥(Finset.univ : Finset (Fin 5)),
        dtCoupledT H x y u v f.1 (fun l =>
          if hl : l.1 ∈ (∅ : Finset (Fin 6)) then (fun l : ↥(∅ : Finset (Fin 6)) => nomatch l.2) ⟨l.1, hl⟩
          else e t ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f.1, f.2, l.2⟩, hl⟩⟩)) =
      ((if t.1.1 = t.1.2.1 ∧ t.2.1 = t.2.2.1 then H t.1.1 t.2.1 else 0) *
       (if t.1.1 = t.1.2.2 then x t.1.1 else 0) *
       (if t.1.2.1 = t.1.2.2 then y t.1.2.1 else 0)) *
      ((if t.2.1 = t.2.2.2 then u t.2.1 else 0) *
       (if t.2.2.1 = t.2.2.2 then v t.2.2.1 else 0)) := by
    rintro ⟨⟨a0, a1, a2⟩, ⟨a3, a4, a5⟩⟩
    have hU : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 5))) =
        {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩, ⟨2, Finset.mem_univ _⟩,
         ⟨3, Finset.mem_univ _⟩, ⟨4, Finset.mem_univ _⟩} := by
      ext ⟨f, hf⟩; fin_cases f <;> simp
    rw [hU, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    simp only [Finset.notMem_empty, ↓reduceDIte, dtCoupledT, e, Equiv.coe_fn_mk]
    ring
  simp_rw [hProd, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.isValue, and_true, and_false, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add, zero_ne_one, one_ne_zero]
  ring

/-- **HEADLINE THEOREM 2C-iii (`dt_5prem_unobsHub_not_entails_dim2`):**
On the double triangle, `dtPrem5UnobsHub` is separated in dimension `2` (`Fin 2` on all 6 edges)
by an explicit rational coupled-hub witness (`4 ≠ 1`), proving the `d = 2` cutoff stays sharp
through 5 connected exact-boundary premises even with an unobserved hub, cross-lobe premises,
and zero eligible feedback cuts! -/
theorem dt_5prem_unobsHub_not_entails_dim2 :
    ¬ HyperTNEntails dtInc dtPrem5UnobsHub := by
  let H0 : Fin 2 → Fin 2 → ℝ := fun i j => if i = 1 ∧ j = 1 then -1 else 1
  let x0 : Fin 2 → ℝ := fun _ => 1
  let y0 : Fin 2 → ℝ := fun i => if i = 0 then 2 else 1
  let u0 : Fin 2 → ℝ := fun _ => 1
  let v0 : Fin 2 → ℝ := fun _ => 1
  let H1 : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 then 4 else if j = 0 then 1 else -1
  let x1 : Fin 2 → ℝ := fun i => if i = 0 then (1 / 4 : ℝ) else 1
  let y1 : Fin 2 → ℝ := fun i => if i = 0 then 2 else 4
  let u1 : Fin 2 → ℝ := fun i => if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let v1 : Fin 2 → ℝ := fun i => if i = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  intro hEnt
  have hPrem : ∀ p ∈ dtPrem5UnobsHub,
      evalSubTN dtInc (dtCoupledT H0 x0 y0 u0 v0) p.1 p.2 =
      evalSubTN dtInc (dtCoupledT H1 x1 y1 u1 v1) p.1 p.2 := by
    intro p hp
    simp only [dtPrem5UnobsHub, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · funext z; rw [dtCoupled_eval_3, dtCoupled_eval_3]
      generalize z ⟨1, dtPrem3_m1⟩ = a1; generalize z ⟨3, dtPrem3_m3⟩ = a3
      fin_cases a1 <;> fin_cases a3 <;> simp [H0, x0, H1, x1]
    · funext z; rw [dtCoupled_eval_15, dtCoupled_eval_15]
      generalize z ⟨4, dtPrem15_m4⟩ = a4
      fin_cases a4 <;> simp [H0, x0, y0, u0, H1, x1, y1, u1] <;> norm_num
    · funext z; rw [dtCoupled_eval_23, dtCoupled_eval_23]
      generalize z ⟨3, dtPrem23_m3⟩ = a3
      fin_cases a3 <;> simp [H0, x0, y0, v0, H1, x1, y1, v1] <;> norm_num
    · funext z; rw [dtCoupled_eval_25, dtCoupled_eval_25]
      generalize z ⟨0, dtPrem25_m0⟩ = a0
      fin_cases a0
      · simp [H0, u0, v0, H1, u1, v1]; norm_num
      · simp [H0, u0, v0, H1, u1, v1]
    · funext z; rw [dtCoupled_eval_29, dtCoupled_eval_29]
      generalize z ⟨0, dtPrem29_m0⟩ = a0
      fin_cases a0
      · simp [H0, y0, u0, v0, H1, y1, u1, v1]; norm_num
      · simp [H0, y0, u0, v0, H1, y1, u1, v1]
  have hFull := congrFun (hEnt (fun _ => Fin 2) (dtCoupledT H0 x0 y0 u0 v0) (dtCoupledT H1 x1 y1 u1 v1) hPrem)
    (fun l => nomatch l.2)
  rw [dtCoupled_eval_full, dtCoupled_eval_full] at hFull
  dsimp only [H0, x0, y0, u0, v0, H1, x1, y1, u1, v1] at hFull
  norm_num at hFull

end UnsummedLegsAndFivePremDoubleTriangle

/-! ==========================================================================
## Part 3 — Protected-Triangle Non-Separation on Graph A & Graph B (Goal 2A)
========================================================================== -/

section ProtectedTriangleGraphA

/-- Graph A: bidirected triangle `0 ↔ 1 ↔ 2 ↔ 0` (`A, C, D`) with all three roots pointing into
a common child `3` (`B`): `0 → 3, 1 → 3, 2 → 3`. -/
def graphA : SemiMarkovianGraph (Fin 4) (Fin 3) where
  dir u v := u ≠ 3 ∧ v = 3
  decDir u v := inferInstanceAs (Decidable (u ≠ 3 ∧ v = 3))
  uChild₁
    | 0 => 0 | 1 => 1 | 2 => 2
  uChild₂
    | 0 => 1 | 1 => 2 | 2 => 0
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hEnds : ∀ {a b : Fin 4}, Relation.TransGen (fun u w : Fin 4 => u ≠ 3 ∧ w = 3) a b →
        a ≠ 3 ∧ b = 3 := by
      intro a b hp
      induction hp with
      | single hab => exact hab
      | tail _ hbc ih => exact ⟨ih.1, hbc.2⟩
    have hvv := hEnds h
    exact hvv.1 hvv.2

private lemma graphA_not_uHasChild_3 (u : Fin 3) : ¬ graphA.uHasChild u 3 := by
  fin_cases u <;> simp [SemiMarkovianGraph.uHasChild, graphA]

/-- Helper: in any `CausalModel graphA D`, `M.pV 3 obs lat` is independent of `lat`. -/
private lemma graphA_pV3_indep_lat {D : ObsDomain (Fin 4)} (M : CausalModel graphA D)
    (obs : ObsAssign D) (lat₁ lat₂ : ∀ u : Fin 3, M.DomU u) :
    M.pV 3 obs lat₁ = M.pV 3 obs lat₂ :=
  M.pV_local 3 obs obs lat₁ lat₂ rfl (fun _ _ => rfl) (fun u hu => absurd hu (graphA_not_uHasChild_3 u))

/-- Helper: in any `CausalModel graphA D`, for any scope `S` with `3 ∈ S`,
`M.Q S obs = M.pV 3 obs lat₀ * M.Q (S.erase 3) obs`. -/
private lemma graphA_Q_factor3 {D : ObsDomain (Fin 4)} (M : CausalModel graphA D)
    (S : Finset (Fin 4)) (h3 : (3 : Fin 4) ∈ S) (obs : ObsAssign D)
    (lat₀ : ∀ u : Fin 3, M.DomU u) :
    M.Q S obs = M.pV 3 obs lat₀ * M.Q (S.erase 3) obs := by
  unfold CausalModel.Q
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro lat _
  rw [← Finset.mul_prod_erase S _ h3, graphA_pV3_indep_lat M obs lat lat₀]
  ring

/-- Helper: in any `CausalModel graphA D`, `M.QXY {3} {0, 1, 2} obs = M.pV 3 obs lat₀`. -/
private lemma graphA_QXY_target {D : ObsDomain (Fin 4)} (M : CausalModel graphA D)
    (obs : ObsAssign D) (lat₀ : ∀ u : Fin 3, M.DomU u) :
    M.QXY {3} {0, 1, 2} obs = M.pV 3 obs lat₀ := by
  unfold CausalModel.QXY
  have hUnion : ({3} : Finset (Fin 4)) ∪ {0, 1, 2} = Finset.univ := by decide
  have hSdiff : (Finset.univ : Finset (Fin 4)) \ {0, 1, 2} = {3} := by decide
  rw [hUnion, hSdiff]
  have hFilt : Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn Finset.univ obs' obs) = {obs} := by
    ext obs'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext (fun v => h v (Finset.mem_univ v)), fun h => h ▸ fun _ _ => rfl⟩
  rw [hFilt, Finset.sum_singleton, graphA_Q_factor3 M {3} (by decide) obs lat₀]
  have hE : ({3} : Finset (Fin 4)).erase 3 = ∅ := by decide
  rw [hE, M.Q_empty, mul_one]

private lemma prod_le_one_of_nonneg_le_one {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have ht1 : ∏ i ∈ t, f i ≤ 1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Helper: in any `CausalModel graphA D`, `M.pV v obs lat ≤ 1`. -/
private lemma causalModel_pV_le_one {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    {G : SemiMarkovianGraph V U} {D : ObsDomain V} (M : CausalModel G D)
    (v : V) (obs : ObsAssign D) (lat : ∀ u : U, M.DomU u) :
    M.pV v obs lat ≤ 1 := by
  have hSum := M.pV_sum_one v obs lat
  have hTerm : M.pV v (Function.update obs v (obs v)) lat ≤
      ∑ val : D.Dom v, M.pV v (Function.update obs v val) lat :=
    Finset.single_le_sum (fun val _ => M.pV_nonneg v (Function.update obs v val) lat) (Finset.mem_univ (obs v))
  simpa [Function.update_eq_self, hSum] using hTerm

/-- **HEADLINE THEOREM 3A (`graphA_target_PGIdentifiableOn_iff` — Exact Graph-A Non-Separation Characterization):**
On Graph A (`A ↔ C ↔ D ↔ A`, `A, C, D → B`) over **ANY** finite observation domain `D` with `2 ≤ |D_B|`,
the target `P(B | do(A, C, D))` (`QXY {3} {0, 1, 2}`) is fixed-domain p-g-identifiable from `𝒟`
**if and only if** some premise `(X, Y) ∈ 𝒟` reports `B` (`3 ∈ X`, `3 ∉ Y`) and includes every
nontrivial root (`r ≠ 3` with `2 ≤ |D_r|`) in `X ∪ Y`!
In particular, Finner's triangle inequality NEVER creates a structural separation on Graph A for any
fixed finite alphabet. -/
theorem graphA_target_PGIdentifiableOn_iff (D : ObsDomain (Fin 4))
    (hB : 2 ≤ Fintype.card (D.Dom 3))
    (𝒟 : Finset (Finset (Fin 4) × Finset (Fin 4))) :
    PGIdentifiableOn graphA D 𝒟 {3} {0, 1, 2} ↔
      ∃ p ∈ 𝒟, (3 : Fin 4) ∈ p.1 ∧ (3 : Fin 4) ∉ p.2 ∧
        ∀ r : Fin 4, r ≠ 3 → 2 ≤ Fintype.card (D.Dom r) → r ∈ p.1 ∪ p.2 := by
  constructor
  · -- (→) Contrapositive: construct two positive SEMs with independent uniform roots and centered-contrast `B`!
    intro hID
    by_contra hNo
    push Not at hNo
    -- Pick a basepoint `base v : D.Dom v` for every `v : Fin 4`.
    let base : ObsAssign D := fun v => Classical.arbitrary (D.Dom v)
    -- Centered contrast `contrast v x`: sums to 0, `|contrast v x| ≤ 1`, and `contrast v (base v) > 0` when `2 ≤ card`.
    let contrast : ∀ v : Fin 4, D.Dom v → ℝ := fun v x =>
      if x = base v then 1 - 1 / (Fintype.card (D.Dom v) : ℝ)
      else -(1 / (Fintype.card (D.Dom v) : ℝ))
    have hCardPos : ∀ v : Fin 4, (0 : ℝ) < (Fintype.card (D.Dom v) : ℝ) := fun v =>
      Nat.cast_pos.mpr Fintype.card_pos
    have hContrastSum : ∀ v : Fin 4, ∑ x : D.Dom v, contrast v x = 0 := by
      intro v
      dsimp only [contrast]
      have hSplit : (∑ x : D.Dom v, if x = base v then (1 : ℝ) - 1 / (Fintype.card (D.Dom v) : ℝ)
          else -(1 / (Fintype.card (D.Dom v) : ℝ))) =
          (∑ x : D.Dom v, if x = base v then (1 : ℝ) else 0) +
          (∑ _x : D.Dom v, -(1 / (Fintype.card (D.Dom v) : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        split_ifs <;> ring
      rw [hSplit, Finset.sum_ite_eq' Finset.univ (base v), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hne : (Fintype.card (D.Dom v) : ℝ) ≠ 0 := ne_of_gt (hCardPos v)
      simp only [Finset.mem_univ, ↓reduceIte]
      field_simp [hne]; ring
    have hContrastAbs : ∀ v : Fin 4, ∀ x : D.Dom v, |contrast v x| ≤ 1 := by
      intro v x
      have h1 : (1 : ℝ) ≤ (Fintype.card (D.Dom v) : ℝ) := by exact_mod_cast Fintype.card_pos (α := D.Dom v)
      have hInvPos : (0 : ℝ) < 1 / (Fintype.card (D.Dom v) : ℝ) := div_pos zero_lt_one (hCardPos v)
      have hInvLe : 1 / (Fintype.card (D.Dom v) : ℝ) ≤ 1 := by
        rw [div_le_one (hCardPos v)]; exact h1
      dsimp only [contrast]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_neg, abs_of_pos hInvPos]; exact hInvLe
    have hContrastBasePos : ∀ v : Fin 4, 2 ≤ Fintype.card (D.Dom v) → 0 < contrast v (base v) := by
      intro v hv
      dsimp only [contrast]
      simp only [↓reduceIte]
      have h2 : (2 : ℝ) ≤ (Fintype.card (D.Dom v) : ℝ) := by exact_mod_cast hv
      have hInvLt : 1 / (Fintype.card (D.Dom v) : ℝ) < 1 := by
        rw [div_lt_one (hCardPos v)]; linarith
      linarith
    -- Set `S` of nontrivial roots (`r ≠ 3` and `2 ≤ card (D.Dom r)`).
    let S : Finset (Fin 4) := Finset.univ.filter (fun r : Fin 4 => r ≠ 3 ∧ 2 ≤ Fintype.card (D.Dom r))
    let eps : ℝ := 1 / (2 * (Fintype.card (D.Dom 3) : ℝ))
    have hEpsPos : 0 < eps := by dsimp only [eps]; have := hCardPos 3; positivity
    let pert (obs : ObsAssign D) : ℝ :=
      eps * contrast 3 (obs 3) * ∏ r ∈ S, contrast r (obs r)
    have hPertBound : ∀ obs : ObsAssign D, |pert obs| ≤ eps := by
      intro obs
      dsimp only [pert]
      rw [abs_mul, abs_mul, abs_of_pos hEpsPos, Finset.abs_prod]
      have hProdLe : (∏ r ∈ S, |contrast r (obs r)|) ≤ 1 :=
        prod_le_one_of_nonneg_le_one S _ (fun r _ => abs_nonneg _) (fun r _ => hContrastAbs r (obs r))
      have h3Le : |contrast 3 (obs 3)| ≤ 1 := hContrastAbs 3 (obs 3)
      have hStep1 : eps * |contrast 3 (obs 3)| ≤ eps := by nlinarith
      have hStep2 : 0 ≤ eps * |contrast 3 (obs 3)| := mul_nonneg (le_of_lt hEpsPos) (abs_nonneg _)
      nlinarith
    have hM2pV3Pos : ∀ obs : ObsAssign D, 0 < 1 / (Fintype.card (D.Dom 3) : ℝ) + pert obs := by
      intro obs
      have hb := (abs_le.mp (hPertBound obs)).1
      have hHalf : eps < 1 / (Fintype.card (D.Dom 3) : ℝ) := by
        dsimp only [eps]
        have h3 := hCardPos 3
        rw [div_lt_div_iff₀ (by positivity) h3]; nlinarith
      linarith
    -- Construct `M₁` (completely uniform) and `M₂` (uniform roots, perturbed `B | A,C,D`).
    let M₁ : CausalModel graphA D :=
      { DomU := fun _ => PUnit
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => ⟨PUnit.unit⟩
        pU := fun _ _ => 1
        pU_nonneg := fun _ _ => by norm_num
        pU_sum_one := fun _ => by simp
        pV := fun v _ _ => 1 / (Fintype.card (D.Dom v) : ℝ)
        pV_nonneg := fun v _ _ => le_of_lt (div_pos zero_lt_one (hCardPos v))
        pV_local := fun _ _ _ _ _ _ _ _ => rfl
        pV_sum_one := fun v _ _ => by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_one_div_cancel (ne_of_gt (hCardPos v)) }
    let M₂ : CausalModel graphA D :=
      { DomU := fun _ => PUnit
        finU := fun _ => inferInstance
        decU := fun _ => inferInstance
        nonemptyU := fun _ => ⟨PUnit.unit⟩
        pU := fun _ _ => 1
        pU_nonneg := fun _ _ => by norm_num
        pU_sum_one := fun _ => by simp
        pV := fun v obs _ =>
          if v = 3 then 1 / (Fintype.card (D.Dom 3) : ℝ) + pert obs
          else 1 / (Fintype.card (D.Dom v) : ℝ)
        pV_nonneg := fun v obs _ => by
          split_ifs
          · exact le_of_lt (hM2pV3Pos obs)
          · exact le_of_lt (div_pos zero_lt_one (hCardPos v))
        pV_local := fun v obs₁ obs₂ _ _ hv hpa _ => by
          split_ifs with hv3
          · subst hv3
            congr 1; dsimp only [pert]
            rw [hv]; congr 1
            apply Finset.prod_congr rfl; intro r hr
            have hrne : r ≠ 3 := (Finset.mem_filter.mp hr).2.1
            rw [hpa r ⟨hrne, rfl⟩]
          · rfl
        pV_sum_one := fun v obs _ => by
          split_ifs with hv3
          · subst hv3
            have hSum1 : (∑ val : D.Dom 3, (1 / (Fintype.card (D.Dom 3) : ℝ))) = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_one_div_cancel (ne_of_gt (hCardPos 3))
            have hSum2 : (∑ val : D.Dom 3, pert (Function.update obs 3 val)) = 0 := by
              have hEq : ∀ val : D.Dom 3,
                  pert (Function.update obs 3 val) =
                    eps * (∏ r ∈ S, contrast r (obs r)) * contrast 3 val := by
                intro val; dsimp only [pert]
                have hProd : (∏ r ∈ S, contrast r (Function.update obs 3 val r)) = ∏ r ∈ S, contrast r (obs r) := by
                  apply Finset.prod_congr rfl; intro r hr
                  have hrne : r ≠ 3 := (Finset.mem_filter.mp hr).2.1
                  rw [Function.update_of_ne hrne]
                rw [Function.update_self, hProd]; ring
              simp_rw [hEq, ← Finset.mul_sum, hContrastSum 3, mul_zero]
            rw [Finset.sum_add_distrib, hSum1, hSum2, add_zero]
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_one_div_cancel (ne_of_gt (hCardPos v)) }
    have hQ_triv : ∀ (M : CausalModel graphA D) (hTriv : M.DomU = fun _ => PUnit)
        (hPU : ∀ u x, M.pU u x = 1) (A : Finset (Fin 4)) (obs : ObsAssign D),
        M.Q A obs = ∏ v ∈ A, M.pV v obs (fun u => cast (congrFun hTriv u).symm PUnit.unit) := by
      intro M hTriv hPU A obs
      unfold CausalModel.Q
      let lat0 : ∀ u : Fin 3, M.DomU u := fun u => cast (congrFun hTriv u).symm PUnit.unit
      rw [Finset.sum_eq_single lat0]
      · simp [hPU]; rfl
      · intro lat _ hne; exfalso; apply hne; funext u
        have hEq : M.DomU u = PUnit := congrFun hTriv u
        have hU : cast hEq (lat u) = PUnit.unit := rfl
        calc lat u = cast hEq.symm (cast hEq (lat u)) := by simp
          _ = cast hEq.symm PUnit.unit := by rw [hU]
      · intro hM; exact absurd (Finset.mem_univ _) hM
    have hPos₁ : M₁.IsPositive := fun obs => by
      unfold CausalModel.Pobs
      rw [hQ_triv M₁ rfl (fun _ _ => rfl)]
      exact Finset.prod_pos (fun v _ => div_pos zero_lt_one (hCardPos v))
    have hPos₂ : M₂.IsPositive := fun obs => by
      unfold CausalModel.Pobs
      rw [hQ_triv M₂ rfl (fun _ _ => rfl)]
      apply Finset.prod_pos; intro v _
      dsimp only [M₂]; split_ifs
      · exact hM2pV3Pos obs
      · exact div_pos zero_lt_one (hCardPos v)
    -- Premise agreement for every `p = (X, Y) ∈ 𝒟`:
    have hPremEq : ∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
      intro p hp obs
      -- First write `M₂.Q (univ \ p.2) obs' - M₁.Q (univ \ p.2) obs'` cleanly!
      by_cases h3Y : (3 : Fin 4) ∈ p.2
      · -- Case 1: `3 ∈ p.2`, so `3 ∉ univ \ p.2`, hence `M₁.Q = M₂.Q` pointwise!
        unfold CausalModel.QXY
        apply Finset.sum_congr rfl; intro obs' _
        rw [hQ_triv M₁ rfl (fun _ _ => rfl), hQ_triv M₂ rfl (fun _ _ => rfl)]
        apply Finset.prod_congr rfl; intro v hv
        have hv3 : v ≠ 3 := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ h3Y)
        simp [M₁, M₂, hv3]
      · -- Now `3 ∈ univ \ p.2`. So `M₂.Q (univ \ p.2) obs' - M₁.Q (univ \ p.2) obs' = c * pert obs'`!
        have h3In : (3 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) \ p.2 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ 3, h3Y⟩
        let constFac : ℝ := ∏ v ∈ ((Finset.univ : Finset (Fin 4)) \ p.2).erase 3,
          (1 / (Fintype.card (D.Dom v) : ℝ))
        have hDiff : ∀ obs' : ObsAssign D,
            M₂.Q (Finset.univ \ p.2) obs' - M₁.Q (Finset.univ \ p.2) obs' = constFac * pert obs' := by
          intro obs'
          rw [hQ_triv M₁ rfl (fun _ _ => rfl), hQ_triv M₂ rfl (fun _ _ => rfl),
              ← Finset.mul_prod_erase _ _ h3In, ← Finset.mul_prod_erase _ _ h3In]
          have hRest : (∏ v ∈ (Finset.univ \ p.2).erase 3, M₂.pV v obs' (fun _ => PUnit.unit)) = constFac := by
            apply Finset.prod_congr rfl; intro v hv
            have hv3 : v ≠ 3 := (Finset.mem_erase.mp hv).1
            simp [M₂, hv3]
          have hRest1 : (∏ v ∈ (Finset.univ \ p.2).erase 3, M₁.pV v obs' (fun _ => PUnit.unit)) = constFac := rfl
          rw [hRest, hRest1]
          simp only [M₁, M₂, ↓reduceIte]; ring
        -- Hence `M₂.QXY p.1 p.2 obs - M₁.QXY p.1 p.2 obs = constFac * ∑_{obs' : AgreeOn (p.1 ∪ p.2)} pert obs'`!
        -- Pick ANY vertex `w ∉ p.1 ∪ p.2` whose `contrast w` enters `pert` (either `w = 3` if `3 ∉ p.1`, or `w = r ∈ S \ (p.1 ∪ p.2)`!).
        have hSumZero : ∀ (w : Fin 4), w ∉ p.1 ∪ p.2 → (w = 3 ∨ w ∈ S) →
            (∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (p.1 ∪ p.2) obs' obs), pert obs') = 0 := by
          intro w hwNot hwIn
          -- Group the sum over `obs'` by `obs'` with coordinate `w` fixed to `base w`, summed over `val : D.Dom w`!
          let F : Finset (ObsAssign D) := Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (p.1 ∪ p.2) obs' obs)
          let F0 : Finset (ObsAssign D) := F.filter (fun obs' : ObsAssign D => obs' w = base w)
          let eW : (↥F0 × D.Dom w) ≃ ↥F :=
            { toFun := fun ⟨⟨o, ho⟩, val⟩ =>
                ⟨Function.update o w val, by
                  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
                  intro v hv
                  have hvw : v ≠ w := fun h => hwNot (h ▸ hv)
                  rw [Function.update_of_ne hvw]
                  exact (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).2 v hv⟩
              invFun := fun ⟨o, ho⟩ =>
                (⟨Function.update o w (base w), by
                  simp only [F0, F, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
                  refine ⟨fun v hv => ?_, Function.update_self w (base w) o⟩
                  have hvw : v ≠ w := fun h => hwNot (h ▸ hv)
                  rw [Function.update_of_ne hvw]; exact ho v hv⟩, o w)
              left_inv := fun ⟨⟨o, ho⟩, val⟩ => by
                ext v
                · simp only [F0, Finset.mem_filter] at ho
                  by_cases hvw : v = w
                  · subst hvw; simp [ho.2]
                  · simp [Function.update_of_ne hvw]
                · simp
              right_inv := fun ⟨o, ho⟩ => by
                ext v
                by_cases hvw : v = w
                · subst hvw; simp
                · simp [Function.update_of_ne hvw] }
          rw [← Finset.sum_coe_sort F (fun o => pert o), ← Equiv.sum_comp eW, Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro ⟨o, _⟩ _
          rcases hwIn with rfl | hwS
          · have hTerm : ∀ val : D.Dom 3, pert (Function.update o 3 val) =
                eps * (∏ r ∈ S, contrast r (o r)) * contrast 3 val := by
              intro val; dsimp only [pert]
              have hPr : (∏ r ∈ S, contrast r (Function.update o 3 val r)) = ∏ r ∈ S, contrast r (o r) := by
                apply Finset.prod_congr rfl; intro r hr
                rw [Function.update_of_ne (Finset.mem_filter.mp hr).2.1]
              rw [Function.update_self, hPr]; ring
            simp_rw [eW, Equiv.coe_fn_mk, hTerm, ← Finset.mul_sum, hContrastSum 3, mul_zero]
          · have hw3 : w ≠ 3 := (Finset.mem_filter.mp hwS).2.1
            have hTerm : ∀ val : D.Dom w, pert (Function.update o w val) =
                eps * contrast 3 (o 3) * (∏ r ∈ S.erase w, contrast r (o r)) * contrast w val := by
              intro val; dsimp only [pert]
              rw [Function.update_of_ne hw3.symm, ← Finset.mul_prod_erase S _ hwS, Function.update_self]
              have hPr : (∏ r ∈ S.erase w, contrast r (Function.update o w val r)) =
                  ∏ r ∈ S.erase w, contrast r (o r) := by
                apply Finset.prod_congr rfl; intro r hr
                rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
              rw [hPr]; ring
            simp_rw [eW, Equiv.coe_fn_mk, hTerm, ← Finset.mul_sum, hContrastSum w, mul_zero]
        have hSubZero : M₂.QXY p.1 p.2 obs - M₁.QXY p.1 p.2 obs = 0 := by
          unfold CausalModel.QXY
          rw [← Finset.sum_sub_distrib]
          simp_rw [hDiff, ← Finset.mul_sum]
          by_cases h3X : (3 : Fin 4) ∈ p.1
          · rcases hNo p hp h3X h3Y with ⟨r, hrne, hr2, hrNot⟩
            rw [hSumZero r hrNot (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne, hr2⟩)), mul_zero]
          · have h3Not : (3 : Fin 4) ∉ p.1 ∪ p.2 := by simp [h3X, h3Y]
            rw [hSumZero 3 h3Not (Or.inl rfl), mul_zero]
        linarith
    -- Yet `M₁` and `M₂` disagree on `QXY {3} {0, 1, 2}` at `base`!
    have hTargetEq := hID M₁ M₂ hPos₁ hPos₂ hPremEq base
    rw [graphA_QXY_target M₁ base (fun _ => PUnit.unit),
        graphA_QXY_target M₂ base (fun _ => PUnit.unit)] at hTargetEq
    simp only [M₁, M₂, ↓reduceIte] at hTargetEq
    have hPertPos : 0 < pert base := by
      dsimp only [pert]
      have h3p : 0 < contrast 3 (base 3) := hContrastBasePos 3 hB
      have hSp : 0 < ∏ r ∈ S, contrast r (base r) :=
        Finset.prod_pos (fun r hr => hContrastBasePos r (Finset.mem_filter.mp hr).2.2)
      positivity
    linarith
  · -- (←) If `p = (X, Y) ∈ 𝒟` has `3 ∈ X`, `3 ∉ Y`, and every nontrivial root in `X ∪ Y`,
    -- then `M.QXY X Y obs = M.pV 3 obs * M.Q ((univ \ Y).erase 3) obs`, and summing over `D.Dom 3`
    -- identifies the strictly positive factor `M.Q ((univ \ Y).erase 3) obs`, hence `M.pV 3 obs`!
    rintro ⟨p, hp, h3X, h3Y, hRoots⟩ M₁ M₂ hPos₁ hPos₂ hPremEq obs
    have hUniqueObs : ∀ o obs' : ObsAssign D, AgreeOn (p.1 ∪ p.2) obs' o → obs' = o := by
      intro o obs' hAg
      funext v
      by_cases hv : v ∈ p.1 ∪ p.2
      · exact hAg v hv
      · have hv3 : v ≠ 3 := fun h => hv (Finset.mem_union_left p.2 (h ▸ h3X))
        have hCardLt : Fintype.card (D.Dom v) < 2 := by
          by_contra hGe; push Not at hGe
          exact hv (hRoots v hv3 hGe)
        have hCard1 : Fintype.card (D.Dom v) = 1 := by
          have := Fintype.card_pos (α := D.Dom v); omega
        have : Subsingleton (D.Dom v) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact Subsingleton.elim _ _
    have hQXY_eq_Q : ∀ (M : CausalModel graphA D) (o : ObsAssign D),
        M.QXY p.1 p.2 o = M.Q (Finset.univ \ p.2) o := by
      intro M o
      unfold CausalModel.QXY
      have hFilt : Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (p.1 ∪ p.2) o' o) = {o} := by
        ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hUniqueObs o o', fun h => h ▸ fun _ _ => rfl⟩
      rw [hFilt, Finset.sum_singleton]
    have h3In : (3 : Fin 4) ∈ (Finset.univ : Finset (Fin 4)) \ p.2 :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ 3, h3Y⟩
    have hLat₁ : ∀ u : Fin 3, M₁.DomU u := fun u => Classical.arbitrary (M₁.DomU u)
    have hLat₂ : ∀ u : Fin 3, M₂.DomU u := fun u => Classical.arbitrary (M₂.DomU u)
    -- Summing `M.Q (univ \ p.2) (update obs 3 val)` over `val : D.Dom 3` gives `M.Q ((univ \ p.2).erase 3) obs`!
    have hSum3 : ∀ (M : CausalModel graphA D) (lat₀ : ∀ u : Fin 3, M.DomU u),
        (∑ val : D.Dom 3, M.Q (Finset.univ \ p.2) (Function.update obs 3 val)) =
        M.Q ((Finset.univ \ p.2).erase 3) obs := by
      intro M lat₀
      have hTerm : ∀ val : D.Dom 3,
          M.Q (Finset.univ \ p.2) (Function.update obs 3 val) =
            M.pV 3 (Function.update obs 3 val) lat₀ * M.Q ((Finset.univ \ p.2).erase 3) obs := by
        intro val
        rw [graphA_Q_factor3 M _ h3In _ lat₀]
        congr 1
        apply M.Q_depends_on_set_and_pa
        · intro v hv; exact Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _
        · intro v hv w hw
          have hv3 : v ≠ 3 := (Finset.mem_erase.mp hv).1
          exact absurd hw.2 hv3
      simp_rw [hTerm, ← Finset.sum_mul, M.pV_sum_one 3 obs lat₀, one_mul]
    -- Positivity of `M.Q ((univ \ p.2).erase 3) obs` from `M.IsPositive` (`M.Pobs obs > 0`)!
    have hRestPos : ∀ (M : CausalModel graphA D), M.IsPositive →
        0 < M.Q ((Finset.univ \ p.2).erase 3) obs := by
      intro M hPos
      have hP : 0 < M.Q Finset.univ obs := hPos obs
      have hLe : M.Q Finset.univ obs ≤ M.Q ((Finset.univ \ p.2).erase 3) obs := by
        unfold CausalModel.Q
        apply Finset.sum_le_sum; intro lat _
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun u _ => M.pU_nonneg u (lat u)))
        have hSub : (Finset.univ \ p.2).erase 3 ⊆ (Finset.univ : Finset (Fin 4)) := Finset.subset_univ _
        rw [← Finset.prod_sdiff hSub]
        have h1 : (∏ v ∈ Finset.univ \ (Finset.univ \ p.2).erase 3, M.pV v obs lat) ≤ 1 :=
          prod_le_one_of_nonneg_le_one _ _ (fun v _ => M.pV_nonneg v obs lat) (fun v _ => causalModel_pV_le_one M v obs lat)
        have h2 : 0 ≤ ∏ v ∈ (Finset.univ \ p.2).erase 3, M.pV v obs lat :=
          Finset.prod_nonneg (fun v _ => M.pV_nonneg v obs lat)
        nlinarith
      linarith
    have hQeq : ∀ o : ObsAssign D, M₁.Q (Finset.univ \ p.2) o = M₂.Q (Finset.univ \ p.2) o := fun o => by
      rw [← hQXY_eq_Q M₁ o, ← hQXY_eq_Q M₂ o]
      exact hPremEq p hp o
    have hRestEq : M₁.Q ((Finset.univ \ p.2).erase 3) obs = M₂.Q ((Finset.univ \ p.2).erase 3) obs := by
      rw [← hSum3 M₁ hLat₁, ← hSum3 M₂ hLat₂]
      exact Finset.sum_congr rfl (fun val _ => hQeq (Function.update obs 3 val))
    have hProdEq : M₁.pV 3 obs hLat₁ * M₁.Q ((Finset.univ \ p.2).erase 3) obs =
        M₂.pV 3 obs hLat₂ * M₁.Q ((Finset.univ \ p.2).erase 3) obs := by
      rw [← graphA_Q_factor3 M₁ _ h3In obs hLat₁, hRestEq, ← graphA_Q_factor3 M₂ _ h3In obs hLat₂]
      exact hQeq obs
    rw [graphA_QXY_target M₁ obs hLat₁, graphA_QXY_target M₂ obs hLat₂]
    exact mul_right_cancel₀ (ne_of_gt (hRestPos M₁ hPos₁)) hProdEq

end ProtectedTriangleGraphA

section ProtectedTriangleGraphB

/-- Graph B: bidirected triangle `0 ↔ 1 ↔ 2 ↔ 0` (`A, C, D`) with three private children
`3, 4, 5` (`B₁, B₂, B₃`) and directed edges `0 → 3, 1 → 4, 2 → 5`. -/
def graphB : SemiMarkovianGraph (Fin 6) (Fin 3) where
  dir u v := (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5)
  decDir u v := inferInstanceAs (Decidable ((u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5)))
  uChild₁
    | 0 => 0 | 1 => 1 | 2 => 2
  uChild₂
    | 0 => 1 | 1 => 2 | 2 => 0
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hEnds : ∀ {a b : Fin 6},
        Relation.TransGen (fun u w : Fin 6 => (u = 0 ∧ w = 3) ∨ (u = 1 ∧ w = 4) ∨ (u = 2 ∧ w = 5)) a b →
        (a = 0 ∨ a = 1 ∨ a = 2) ∧ (b = 3 ∨ b = 4 ∨ b = 5) := by
      intro a b hp
      induction hp with
      | single hab => rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      | tail _ hbc ih =>
        refine ⟨ih.1, ?_⟩
        rcases hbc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have hvv := hEnds h
    rcases hvv with ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl <;> simp at h2

/-- The triangle roots `{0, 1, 2}` of `graphB`. -/
def graphBRoots : Finset (Fin 6) := {0, 1, 2}

/-- The three private children `{3, 4, 5}` of `graphB`. -/
def graphBChildren : Finset (Fin 6) := {3, 4, 5}

/-- Unique parent of each child (`3 ↦ 0, 4 ↦ 1, 5 ↦ 2`). -/
def graphBParent : Fin 6 → Fin 6
  | 3 => 0 | 4 => 1 | 5 => 2 | v => v

/-- Unique child of each root (`0 ↦ 3, 1 ↦ 4, 2 ↦ 5`). -/
def graphBChild : Fin 6 → Fin 6
  | 0 => 3 | 1 => 4 | 2 => 5 | v => v

private lemma graphB_dir_iff (u v : Fin 6) :
    graphB.dir u v ↔ u ∈ graphBRoots ∧ v = graphBChild u := by
  fin_cases u <;> fin_cases v <;> decide

private lemma graphB_dir_iff_parent (u v : Fin 6) :
    graphB.dir u v ↔ v ∈ graphBChildren ∧ u = graphBParent v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma graphB_not_uHasChild_child (u : Fin 3) (c : Fin 6) (hc : c ∈ graphBChildren) :
    ¬ graphB.uHasChild u c := by
  fin_cases u <;> fin_cases c <;> simp_all [SemiMarkovianGraph.uHasChild, graphB, graphBChildren]

private lemma graphB_root_not_child {v : Fin 6} (hR : v ∈ graphBRoots) (hC : v ∈ graphBChildren) : False := by
  fin_cases v <;> simp_all [graphBRoots, graphBChildren]

private lemma graphB_child_mem {r : Fin 6} (hR : r ∈ graphBRoots) : graphBChild r ∈ graphBChildren := by
  fin_cases r <;> simp_all [graphBRoots, graphBChild, graphBChildren]

private lemma graphB_parent_child {r : Fin 6} (hR : r ∈ graphBRoots) : graphBParent (graphBChild r) = r := by
  fin_cases r <;> simp_all [graphBRoots, graphBChild, graphBParent]

private lemma graphB_child_inj {a b : Fin 6} (ha : a ∈ graphBRoots) (hb : b ∈ graphBRoots)
    (h : graphBChild a = graphBChild b) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [graphBRoots, graphBChild]

private lemma graphB_child_ne_root {r r' : Fin 6} (hr : r ∈ graphBRoots) (hr' : r' ∈ graphBRoots) :
    graphBChild r ≠ r' := fun h => graphB_root_not_child (h ▸ hr') (graphB_child_mem hr)

private lemma graphB_ccompOf_child (P : Finset (Fin 6)) (c : Fin 6)
    (hcP : c ∈ P) (hc : c ∈ graphBChildren) :
    graphB.ccompOf P c = {c} := by
  ext w
  rw [graphB.mem_ccompOf_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hpath⟩
    induction hpath with
    | refl => rfl
    | @tail b d _ hbd ih =>
      rw [ih] at hbd
      rcases hbd.2.2 with ⟨u, ⟨h1, _⟩ | ⟨_, h2⟩⟩
      · exact absurd (Or.inl h1) (graphB_not_uHasChild_child u c hc)
      · exact absurd (Or.inr h2) (graphB_not_uHasChild_child u c hc)
  · rintro rfl; exact ⟨hcP, Relation.ReflTransGen.refl⟩

private lemma graphB_ccompOf_root (P : Finset (Fin 6)) (r : Fin 6)
    (hrP : r ∈ P) (hr : r ∈ graphBRoots) :
    graphB.ccompOf P r = graphB.ccompOf (P ∩ graphBRoots) r := by
  have hNoCross : ∀ a b : Fin 6, graphB.biAdjIn P a b → a ∈ graphBRoots ∧ b ∈ graphBRoots := by
    intro a b ⟨_, _, u, h⟩
    have hChildIn : ∀ v : Fin 6, graphB.uHasChild u v → v ∈ graphBRoots := by
      intro v hv; fin_cases u <;> fin_cases v <;> simp_all [SemiMarkovianGraph.uHasChild, graphB, graphBRoots]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hChildIn a (Or.inl h1), hChildIn b (Or.inr h2)⟩
    · exact ⟨hChildIn a (Or.inr h2), hChildIn b (Or.inl h1)⟩
  ext w
  rw [graphB.mem_ccompOf_iff, graphB.mem_ccompOf_iff]
  constructor
  · rintro ⟨_, hpath⟩
    refine ⟨Finset.mem_inter.mpr ⟨hrP, hr⟩, ?_⟩
    exact Relation.ReflTransGen.mono (fun a b hab =>
      ⟨Finset.mem_inter.mpr ⟨hab.1, (hNoCross a b hab).1⟩,
       Finset.mem_inter.mpr ⟨hab.2.1, (hNoCross a b hab).2⟩, hab.2.2⟩) _ _ hpath
  · rintro ⟨_, hpath⟩
    exact ⟨hrP, Relation.ReflTransGen.mono (fun a b hab =>
      ⟨(Finset.mem_inter.mp hab.1).1, (Finset.mem_inter.mp hab.2.1).1, hab.2.2⟩) _ _ hpath⟩

private lemma graphB_ccomps_split (P : Finset (Fin 6)) :
    graphB.ccomps P =
      graphB.ccomps (P ∩ graphBRoots) ∪ (P ∩ graphBChildren).image (fun c => ({c} : Finset (Fin 6))) := by
  ext K
  simp only [SemiMarkovianGraph.ccomps, Finset.mem_union, Finset.mem_image, Finset.mem_inter]
  constructor
  · rintro ⟨v, hvP, rfl⟩
    have hvOr : v ∈ graphBRoots ∨ v ∈ graphBChildren := by
      fin_cases v <;> decide
    rcases hvOr with hvR | hvC
    · exact Or.inl ⟨v, ⟨hvP, hvR⟩, (graphB_ccompOf_root P v hvP hvR).symm⟩
    · exact Or.inr ⟨v, ⟨hvP, hvC⟩, (graphB_ccompOf_child P v hvP hvC).symm⟩
  · rintro (⟨r, ⟨hrP, hrR⟩, rfl⟩ | ⟨c, ⟨hcP, hcC⟩, rfl⟩)
    · exact ⟨r, hrP, graphB_ccompOf_root P r hrP hrR⟩
    · exact ⟨c, hcP, graphB_ccompOf_child P c hcP hcC⟩

private lemma graphB_ccomps_disj (P : Finset (Fin 6)) :
    Disjoint (graphB.ccomps (P ∩ graphBRoots))
      ((P ∩ graphBChildren).image (fun c => ({c} : Finset (Fin 6)))) := by
  rw [Finset.disjoint_left]
  intro K hK1 hK2
  rcases Finset.mem_image.mp hK1 with ⟨r, hr, rfl⟩
  rcases Finset.mem_image.mp hK2 with ⟨c, hc, hEq⟩
  have hcMem : c ∈ graphB.ccompOf (P ∩ graphBRoots) r := hEq ▸ Finset.mem_singleton_self c
  have hcR : c ∈ graphBRoots := (Finset.mem_inter.mp (graphB.ccompOf_subset (P ∩ graphBRoots) r hcMem)).2
  have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp hc).2
  fin_cases c <;> simp_all [graphBRoots, graphBChildren]

/-- Helper: `sumOverSet` over a singleton `{v}` equals `∑ val : D.Dom v, f (Function.update obs v val)`. -/
private lemma sumOverSet_singleton_eq {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    (v : V) (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet {v} f obs = ∑ val : D.Dom v, f (Function.update obs v val) := by
  unfold sumOverSet
  let F : Finset (ObsAssign D) := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ {v}) o obs)
  let e : D.Dom v ≃ ↥F :=
    { toFun := fun val => ⟨Function.update obs v val, by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        intro w hw
        have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_singleton.mpr h)
        exact Function.update_of_ne hwv val obs⟩
      invFun := fun ⟨o, _⟩ => o v
      left_inv := fun val => Function.update_self v val obs
      right_inv := fun ⟨o, ho⟩ => by
        ext w
        dsimp only
        by_cases hwv : w = v
        · subst hwv; exact Function.update_self w (o w) obs
        · rw [Function.update_of_ne hwv]
          have hAg := (Finset.mem_filter.mp ho).2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwv]⟩)
          exact hAg.symm }
  rw [← Finset.sum_coe_sort F f, ← Equiv.sum_comp e]
  rfl

/-- Helper: `sumOverSet` over a disjoint union `A ∪ B` iterates `sumOverSet A` and `sumOverSet B`. -/
private lemma sumOverSet_union_disjoint {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    {A B : Finset V} (hDisj : Disjoint A B) (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet (A ∪ B) f obs = sumOverSet A (fun o => sumOverSet B f o) obs := by
  unfold sumOverSet
  let F_AB := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ (A ∪ B)) o obs)
  let F_A := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ A) o obs)
  -- Bijection between `F_AB` and pairs `(oA, oB)` where `oA ∈ F_A` and `oB` agrees with `obs` outside `B`!
  let F_B := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ B) o obs)
  let e : (↥F_A × ↥F_B) ≃ ↥F_AB :=
    { toFun := fun ⟨⟨oA, hoA⟩, ⟨oB, hoB⟩⟩ =>
        ⟨fun v => if v ∈ A then oA v else oB v, by
          simp only [F_AB, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hv
          have hvA : v ∉ A := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left B h)
          have hvB : v ∉ B := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right A h)
          simp only [hvA, ↓reduceIte]
          exact (Finset.mem_filter.mp hoB).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)⟩
      invFun := fun ⟨o, ho⟩ =>
        (⟨fun v => if v ∈ A then o v else obs v, by
            simp only [F_A, Finset.mem_filter, Finset.mem_univ, true_and]
            intro v hv; have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2; simp [hvA]⟩,
         ⟨fun v => if v ∈ B then o v else obs v, by
            simp only [F_B, Finset.mem_filter, Finset.mem_univ, true_and]
            intro v hv; have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2; simp [hvB]⟩)
      left_inv := fun ⟨⟨oA, hoA⟩, ⟨oB, hoB⟩⟩ => by
        ext v
        · by_cases hvA : v ∈ A
          · simp [hvA]
          · simp only [hvA, ↓reduceIte]
            exact ((Finset.mem_filter.mp hoA).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)).symm
        · by_cases hvB : v ∈ B
          · have hvA : v ∉ A := Finset.disjoint_right.mp hDisj hvB
            simp [hvB, hvA]
          · simp only [hvB, ↓reduceIte]
            exact ((Finset.mem_filter.mp hoB).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)).symm
      right_inv := fun ⟨o, ho⟩ => by
        ext v
        by_cases hvA : v ∈ A
        · simp [hvA]
        · by_cases hvB : v ∈ B
          · simp [hvA, hvB]
          · simp only [hvA, hvB, ↓reduceIte]
            have hvU : v ∉ A ∪ B := by simp [hvA, hvB]
            exact ((Finset.mem_filter.mp ho).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩)).symm }
  rw [← Finset.sum_coe_sort F_AB f, ← Equiv.sum_comp e, Fintype.sum_prod_type, ← Finset.sum_coe_sort F_A]
  apply Finset.sum_congr rfl; intro ⟨oA, hoA⟩ _
  let F_BoA := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ B) o oA)
  let eB : ↥F_B ≃ ↥F_BoA :=
    { toFun := fun ⟨oB, hoB⟩ =>
        ⟨fun v => if v ∈ A then oA v else oB v, by
          simp only [F_BoA, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hv
          have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2
          by_cases hvA : v ∈ A
          · simp [hvA]
          · simp only [hvA, ↓reduceIte]
            have h1 := (Finset.mem_filter.mp hoB).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)
            have h2 := (Finset.mem_filter.mp hoA).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)
            exact h1.trans h2.symm⟩
      invFun := fun ⟨o, ho⟩ =>
        ⟨fun v => if v ∈ B then o v else obs v, by
          simp only [F_B, Finset.mem_filter, Finset.mem_univ, true_and]
          intro v hv; have hvB : v ∉ B := (Finset.mem_sdiff.mp hv).2; simp [hvB]⟩
      left_inv := fun ⟨oB, hoB⟩ => by
        ext v
        by_cases hvB : v ∈ B
        · have hvA : v ∉ A := Finset.disjoint_right.mp hDisj hvB
          simp [hvB, hvA]
        · simp only [hvB, ↓reduceIte]
          exact ((Finset.mem_filter.mp hoB).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)).symm
      right_inv := fun ⟨o, ho⟩ => by
        ext v
        by_cases hvA : v ∈ A
        · have hvB : v ∉ B := Finset.disjoint_left.mp hDisj hvA
          simp only [hvA, ↓reduceIte]
          exact ((Finset.mem_filter.mp ho).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)).symm
        · by_cases hvB : v ∈ B
          · simp [hvA, hvB]
          · simp only [hvA, hvB, ↓reduceIte]
            have h1 := (Finset.mem_filter.mp ho).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩)
            have h2 := (Finset.mem_filter.mp hoA).2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)
            exact (h1.trans h2).symm }
  rw [← Finset.sum_coe_sort F_BoA f, ← Equiv.sum_comp eB]
  rfl

/-- Helper: `sumOverSet ∅ f obs = f obs`. -/
private lemma sumOverSet_empty_eq {V : Type} [Fintype V] [DecidableEq V] {D : ObsDomain V}
    (f : ObsAssign D → ℝ) (obs : ObsAssign D) :
    sumOverSet ∅ f obs = f obs := by
  unfold sumOverSet
  have hFilt : Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ ∅) o obs) = {obs} := by
    ext o; simp only [Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => funext (fun v => h v (Finset.mem_univ v)), fun h => h ▸ fun _ _ => rfl⟩
  rw [hFilt, Finset.sum_singleton]

/-- Average of child kernel `M.q {c}` over uniform parent values `a : D.Dom (graphBParent c)`. -/
noncomputable def graphBAvgK {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (c : Fin 6) (obs : ObsAssign D) : ℝ :=
  (1 / (Fintype.card (D.Dom (graphBParent c)) : ℝ)) *
    ∑ a : D.Dom (graphBParent c), M.q {c} (Function.update obs (graphBParent c) a)

/-- Inverse-channel compensated child kernel on `graphB`:
`K_c^{(λ, μ)}(b | a) = (1 - μ) / d_c + (μ / λ) (K_c(b | a) - (1 - λ) K̄_c(b))`. -/
noncomputable def graphBCompKernel {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (lam mu : ℝ) (c : Fin 6) (obs : ObsAssign D) : ℝ :=
  (1 - mu) * (1 / (Fintype.card (D.Dom c) : ℝ)) +
    (mu / lam) * (M.q {c} obs - (1 - lam) * graphBAvgK M c obs)

private lemma graphB_q_child_sum_one {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (c : Fin 6) (obs : ObsAssign D) :
    ∑ b : D.Dom c, M.q {c} (Function.update obs c b) = 1 := by
  have hAnc : graphB.ancIn {c} ∅ = ∅ := by
    ext v; rw [graphB.mem_ancIn_iff]; simp
  have hM := M.ancMarginal (Finset.empty_subset {c}) hAnc obs
  have hQ0 : M.q ∅ obs = 1 := by
    have hd := M.districtFactor ∅ obs
    have hc : graphB.ccomps ∅ = ∅ := by ext K; simp [SemiMarkovianGraph.ccomps]
    rw [hc, Finset.prod_empty] at hd; exact hd
  rw [Finset.sdiff_empty, sumOverSet_singleton_eq, hQ0] at hM
  exact hM

private lemma graphB_q_child_le_one {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (c : Fin 6) (obs : ObsAssign D) :
    M.q {c} obs ≤ 1 := by
  have hSum := graphB_q_child_sum_one M c obs
  have hLe : M.q {c} (Function.update obs c (obs c)) ≤
      ∑ b : D.Dom c, M.q {c} (Function.update obs c b) :=
    Finset.single_le_sum (fun b _ => le_of_lt (M.pos {c} _)) (Finset.mem_univ (obs c))
  simpa [Function.update_eq_self, hSum] using hLe

private lemma graphBAvgK_le_one {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (c : Fin 6) (obs : ObsAssign D) :
    graphBAvgK M c obs ≤ 1 := by
  unfold graphBAvgK
  have hPos : (0 : ℝ) < (Fintype.card (D.Dom (graphBParent c)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hSumLe : (∑ a : D.Dom (graphBParent c), M.q {c} (Function.update obs (graphBParent c) a)) ≤
      (Fintype.card (D.Dom (graphBParent c)) : ℝ) := by
    calc ∑ a : D.Dom (graphBParent c), M.q {c} (Function.update obs (graphBParent c) a)
        ≤ ∑ _a : D.Dom (graphBParent c), (1 : ℝ) :=
          Finset.sum_le_sum (fun a _ => graphB_q_child_le_one M c _)
      _ = (Fintype.card (D.Dom (graphBParent c)) : ℝ) := by simp
  have h1 : (1 / (Fintype.card (D.Dom (graphBParent c)) : ℝ)) *
      (∑ a : D.Dom (graphBParent c), M.q {c} (Function.update obs (graphBParent c) a)) ≤
      (1 / (Fintype.card (D.Dom (graphBParent c)) : ℝ)) * (Fintype.card (D.Dom (graphBParent c)) : ℝ) :=
    mul_le_mul_of_nonneg_left hSumLe (le_of_lt (div_pos zero_lt_one hPos))
  rw [one_div_mul_cancel (ne_of_gt hPos)] at h1
  exact h1

private lemma graphBCompKernel_pos {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) {lam mu : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hmu0 : 0 < mu)
    {c : Fin 6} (hmuBd : mu ≤ lam / (2 * (Fintype.card (D.Dom c) : ℝ))) (obs : ObsAssign D) :
    0 < graphBCompKernel M lam mu c obs := by
  unfold graphBCompKernel
  have hdc : (0 : ℝ) < (Fintype.card (D.Dom c) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdc1 : (1 : ℝ) ≤ (Fintype.card (D.Dom c) : ℝ) := by exact_mod_cast Fintype.card_pos (α := D.Dom c)
  have hMuLeHalf : mu ≤ 1 / 2 := by
    have h1 : lam / (2 * (Fintype.card (D.Dom c) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    exact le_trans hmuBd h1
  have hTerm1 : 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) ≤ (1 - mu) * (1 / (Fintype.card (D.Dom c) : ℝ)) := by
    have h12 : (1 / 2 : ℝ) ≤ 1 - mu := by linarith
    have hEq : 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) = (1 / 2 : ℝ) * (1 / (Fintype.card (D.Dom c) : ℝ)) := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right h12 (le_of_lt (div_pos zero_lt_one hdc))
  have hMuLam : mu / lam ≤ 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) := by
    rw [div_le_iff₀ hlam0]
    have hEq : 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) * lam = lam / (2 * (Fintype.card (D.Dom c) : ℝ)) := by ring
    rw [hEq]; exact hmuBd
  have hAvg : graphBAvgK M c obs ≤ 1 := graphBAvgK_le_one M c obs
  have hAvgNN : 0 ≤ graphBAvgK M c obs := by
    unfold graphBAvgK
    exact mul_nonneg (le_of_lt (div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)))
      (Finset.sum_nonneg (fun _ _ => le_of_lt (M.pos {c} _)))
  have hSub : (mu / lam) * ((1 - lam) * graphBAvgK M c obs) ≤ 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) := by
    have h1 : (1 - lam) * graphBAvgK M c obs ≤ 1 := by nlinarith
    have h2 : (mu / lam) * ((1 - lam) * graphBAvgK M c obs) ≤ (mu / lam) * 1 :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hmu0 hlam0))
    linarith
  have hPosQ : 0 < (mu / lam) * M.q {c} obs := mul_pos (div_pos hmu0 hlam0) (M.pos {c} obs)
  linarith

private lemma graphBCompKernel_sum_one {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ)
    {c : Fin 6} (hc : c ∈ graphBChildren) (obs : ObsAssign D) :
    ∑ b : D.Dom c, graphBCompKernel M lam mu c (Function.update obs c b) = 1 := by
  have hNe : c ≠ graphBParent c := by fin_cases c <;> simp_all [graphBChildren, graphBParent]
  have hdc : (Fintype.card (D.Dom c) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hdr : (Fintype.card (D.Dom (graphBParent c)) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hSumU : (∑ _b : D.Dom c, (1 / (Fintype.card (D.Dom c) : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hdc]
  have hSumAvg : (∑ b : D.Dom c, graphBAvgK M c (Function.update obs c b)) = 1 := by
    unfold graphBAvgK
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hInner : ∀ a : D.Dom (graphBParent c),
        (∑ b : D.Dom c, M.q {c} (Function.update (Function.update obs c b) (graphBParent c) a)) = 1 := by
      intro a
      have hComm : ∀ b : D.Dom c,
          Function.update (Function.update obs c b) (graphBParent c) a =
          Function.update (Function.update obs (graphBParent c) a) c b := fun b =>
        Function.update_comm hNe b a obs
      simp_rw [hComm]
      exact graphB_q_child_sum_one M c (Function.update obs (graphBParent c) a)
    simp_rw [hInner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_cancel hdr]
  unfold graphBCompKernel
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hSumU, graphB_q_child_sum_one M c obs, hSumAvg]
  field_simp [hlam]; ring

private lemma graphBCompKernel_local {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    (lam mu : ℝ) {c : Fin 6} (hc : c ∈ graphBChildren) {obs₁ obs₂ : ObsAssign D}
    (hcEq : obs₁ c = obs₂ c) (hpEq : obs₁ (graphBParent c) = obs₂ (graphBParent c)) :
    graphBCompKernel M lam mu c obs₁ = graphBCompKernel M lam mu c obs₂ := by
  have hPa : ∀ w ∈ ({c} : Finset (Fin 6)) ∪ paSet graphB {c}, w = c ∨ w = graphBParent c := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | ⟨v, hv, hdir⟩
    · exact Or.inl rfl
    · rw [hv] at hdir
      exact Or.inr ((graphB_dir_iff_parent w c).mp hdir).2
  have hQeq : M.q {c} obs₁ = M.q {c} obs₂ := by
    apply hLoc {c} obs₁ obs₂; intro w hw
    rcases hPa w hw with rfl | rfl <;> assumption
  have hAvgEq : graphBAvgK M c obs₁ = graphBAvgK M c obs₂ := by
    unfold graphBAvgK; congr 1
    apply Finset.sum_congr rfl; intro a _
    apply hLoc {c}; intro w hw
    rcases hPa w hw with rfl | rfl
    · have hne : w ≠ graphBParent w := by fin_cases w <;> simp_all [graphBChildren, graphBParent]
      rw [Function.update_of_ne hne, Function.update_of_ne hne, hcEq]
    · simp
  unfold graphBCompKernel
  rw [hQeq, hAvgEq]

/-- Raw kernel of the inverse-channel compensated model on `graphB`:
roots in `{0, 1, 2}` depolarized by `λ`, children in `{3, 4, 5}` compensated via `graphBCompKernel`. -/
noncomputable def graphB_invChanQ {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (lam mu : ℝ) (P : Finset (Fin 6)) (obs : ObsAssign D) : ℝ :=
  partialDepolQ M graphBRoots lam (P ∩ graphBRoots) obs *
    ∏ c ∈ P ∩ graphBChildren, graphBCompKernel M lam mu c obs

private lemma partialDepolQ_roots_indep_children {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    (lam : ℝ) (R : Finset (Fin 6)) (hR : R ⊆ graphBRoots)
    {obs₁ obs₂ : ObsAssign D} (hAg : AgreeOn R obs₁ obs₂) :
    partialDepolQ M graphBRoots lam R obs₁ = partialDepolQ M graphBRoots lam R obs₂ := by
  unfold partialDepolQ
  apply Finset.sum_congr rfl; intro B hB
  congr 1
  have hSdiff : R \ graphBRoots = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hR
  rw [hSdiff, Finset.empty_union]
  apply hLoc B obs₁ obs₂
  intro w hw
  have hBsubR : B ⊆ R := Finset.Subset.trans (Finset.mem_powerset.mp hB) Finset.inter_subset_left
  simp only [Finset.mem_union, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rcases hw with hwB | ⟨v, hvB, hdir⟩
  · exact hAg w (hBsubR hwB)
  · have hvR : v ∈ graphBRoots := hR (hBsubR hvB)
    have hvC : v ∈ graphBChildren := ((graphB_dir_iff_parent w v).mp hdir).1
    fin_cases v <;> simp_all [graphBRoots, graphBChildren]

/-- **HEADLINE THEOREM 3B-i (`graphB_invChanModel` — Valid Inverse-Channel Compensated Model on Graph B):**
For ANY finite domain `D`, ANY parent-local `CrossScopeDistrictModel graphB D`, ANY `λ ∈ (0, 1]`,
and ANY `0 < μ ≤ λ / (2 d_c)` (for `c ∈ {3, 4, 5}`), `graphB_invChanModel` is a valid
strictly positive `CrossScopeDistrictModel graphB D`! -/
noncomputable def graphB_invChanModel {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    (lam mu : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hmu0 : 0 < mu) (hmuBd : ∀ c ∈ graphBChildren, mu ≤ lam / (2 * (Fintype.card (D.Dom c) : ℝ))) :
    CrossScopeDistrictModel graphB D where
  q := graphB_invChanQ M lam mu
  pos := fun P obs => by
    unfold graphB_invChanQ
    have hRpos : 0 < partialDepolQ M graphBRoots lam (P ∩ graphBRoots) obs :=
      (partialDepolModel M hLoc graphBRoots lam (le_of_lt hlam0) hlam1).pos (P ∩ graphBRoots) obs
    have hCpos : 0 < ∏ c ∈ P ∩ graphBChildren, graphBCompKernel M lam mu c obs :=
      Finset.prod_pos (fun c hc => graphBCompKernel_pos M hlam0 hlam1 hmu0 (hmuBd c (Finset.mem_inter.mp hc).2) obs)
    exact mul_pos hRpos hCpos
  districtFactor := fun P obs => by
    rw [graphB_ccomps_split P, Finset.prod_union (graphB_ccomps_disj P)]
    have hRootPart : (∏ K ∈ graphB.ccomps (P ∩ graphBRoots), graphB_invChanQ M lam mu K obs) =
        partialDepolQ M graphBRoots lam (P ∩ graphBRoots) obs := by
      have hFac := (partialDepolModel M hLoc graphBRoots lam (le_of_lt hlam0) hlam1).districtFactor (P ∩ graphBRoots) obs
      dsimp only [partialDepolModel] at hFac
      rw [hFac]
      apply Finset.prod_congr rfl; intro K hK
      rcases Finset.mem_image.mp hK with ⟨r, hr, rfl⟩
      have hKsub : graphB.ccompOf (P ∩ graphBRoots) r ⊆ graphBRoots :=
        Finset.Subset.trans (graphB.ccompOf_subset _ r) Finset.inter_subset_right
      have hKI1 : graphB.ccompOf (P ∩ graphBRoots) r ∩ graphBRoots = graphB.ccompOf (P ∩ graphBRoots) r :=
        Finset.inter_eq_left.mpr hKsub
      have hKI2 : graphB.ccompOf (P ∩ graphBRoots) r ∩ graphBChildren = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hv1 hv2; have hvR := hKsub hv1
        fin_cases v <;> simp_all [graphBRoots, graphBChildren]
      unfold graphB_invChanQ
      rw [hKI1, hKI2, Finset.prod_empty, mul_one]
    have hChildPart : (∏ K ∈ (P ∩ graphBChildren).image (fun c => ({c} : Finset (Fin 6))),
        graphB_invChanQ M lam mu K obs) =
        ∏ c ∈ P ∩ graphBChildren, graphBCompKernel M lam mu c obs := by
      rw [Finset.prod_image (fun a _ b _ h => Finset.singleton_injective h)]
      apply Finset.prod_congr rfl; intro c hc
      have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp hc).2
      have hC1 : ({c} : Finset (Fin 6)) ∩ graphBRoots = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl hvR; exact graphB_root_not_child hvR hcC
      have hC2 : ({c} : Finset (Fin 6)) ∩ graphBChildren = {c} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hcC)
      unfold graphB_invChanQ
      rw [hC1, hC2, partialDepolQ_empty, one_mul, Finset.prod_singleton]
    rw [hRootPart, hChildPart]; rfl
  ancMarginal := fun {P A} hAP hAnc obs => by
    -- Split `P \ A` disjointly into `D_R = (P \ A) ∩ graphBRoots` and `D_C = (P \ A) ∩ graphBChildren`!
    let D_R := (P \ A) ∩ graphBRoots
    let D_C := (P \ A) ∩ graphBChildren
    have hSplit : P \ A = D_R ∪ D_C := by
      ext v; simp only [D_R, D_C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      have hvOr : v ∈ graphBRoots ∨ v ∈ graphBChildren := by fin_cases v <;> decide
      tauto
    have hDisjRC : Disjoint D_R D_C := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have hR := (Finset.mem_inter.mp h1).2; have hC := (Finset.mem_inter.mp h2).2
      fin_cases v <;> simp_all [graphBRoots, graphBChildren]
    rw [hSplit, sumOverSet_union_disjoint hDisjRC]
    -- Inner sum over `D_C` integrates out every deleted child kernel to `1`!
    have hInner : ∀ o : ObsAssign D,
        sumOverSet D_C (graphB_invChanQ M lam mu P) o =
        partialDepolQ M graphBRoots lam (P ∩ graphBRoots) o *
          ∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c o := by
      intro o
      have hPsplit : P ∩ graphBChildren = (A ∩ graphBChildren) ∪ D_C := by
        ext v; simp only [D_C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvP, hvC⟩; by_cases hvA : v ∈ A <;> [exact Or.inl ⟨hvA, hvC⟩; exact Or.inr ⟨⟨hvP, hvA⟩, hvC⟩]
        · rintro (⟨hvA, hvC⟩ | ⟨⟨hvP, _⟩, hvC⟩) <;> exact ⟨by first | exact hAP hvA | exact hvP, hvC⟩
      have hDisjAC : Disjoint (A ∩ graphBChildren) D_C := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      -- Prove by induction on any `S ⊆ D_C` (or just `S ⊆ graphBChildren`) that `sumOverSet S (∏ c ∈ S, K c) = 1`!
      have hProdOne : ∀ (S : Finset (Fin 6)), S ⊆ graphBChildren →
          ∀ (o₀ : ObsAssign D),
            sumOverSet S (fun o' => ∏ c ∈ S, graphBCompKernel M lam mu c o') o₀ = 1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _ o₀; rw [sumOverSet_empty_eq, Finset.prod_empty]
        | @insert c S' hcNS ih =>
          intro hSub o₀
          have hcC : c ∈ graphBChildren := hSub (Finset.mem_insert_self c S')
          have hS'C : S' ⊆ graphBChildren := Finset.Subset.trans (Finset.subset_insert c S') hSub
          have hDisj1 : Disjoint ({c} : Finset (Fin 6)) S' := Finset.disjoint_singleton_left.mpr hcNS
          rw [← Finset.singleton_union, sumOverSet_union_disjoint hDisj1, sumOverSet_singleton_eq]
          have hStep : ∀ b : D.Dom c,
              sumOverSet S' (fun o' => ∏ c' ∈ insert c S', graphBCompKernel M lam mu c' o') (Function.update o₀ c b) =
              graphBCompKernel M lam mu c (Function.update o₀ c b) *
                sumOverSet S' (fun o' => ∏ c' ∈ S', graphBCompKernel M lam mu c' o') (Function.update o₀ c b) := by
            intro b
            unfold sumOverSet
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro o' ho'
            dsimp only
            rw [Finset.prod_insert hcNS]
            congr 1
            have hAg := (Finset.mem_filter.mp ho').2
            have hcNS' : c ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hcNS⟩
            have hpNS' : graphBParent c ∈ Finset.univ \ S' := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => ?_⟩
              have hpC := hS'C hMem
              have hpR : graphBParent c ∈ graphBRoots := by fin_cases c <;> simp_all [graphBChildren, graphBParent]
              exact graphB_root_not_child hpR hpC
            exact graphBCompKernel_local M hLoc lam mu hcC (hAg c hcNS') (hAg (graphBParent c) hpNS')
          simp only [Finset.singleton_union]
          simp_rw [hStep]
          simp_rw [ih hS'C]
          simp only [mul_one]
          exact graphBCompKernel_sum_one M (ne_of_gt hlam0) mu hcC o₀
      -- Pull the `D_C`-independent prefix outside `sumOverSet D_C`!
      have hConst : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ D_C) o' o),
          graphB_invChanQ M lam mu P o' =
          (partialDepolQ M graphBRoots lam (P ∩ graphBRoots) o *
            ∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c o) *
          (∏ c ∈ D_C, graphBCompKernel M lam mu c o') := by
        intro o' ho'
        have hAg := (Finset.mem_filter.mp ho').2
        unfold graphB_invChanQ
        rw [hPsplit, Finset.prod_union hDisjAC]
        have hR : partialDepolQ M graphBRoots lam (P ∩ graphBRoots) o' =
            partialDepolQ M graphBRoots lam (P ∩ graphBRoots) o := by
          apply partialDepolQ_roots_indep_children M hLoc lam (P ∩ graphBRoots) Finset.inter_subset_right
          intro r hr
          apply hAg r
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun hMem => ?_⟩
          have hrR := (Finset.mem_inter.mp hr).2; have hrC := (Finset.mem_inter.mp hMem).2
          fin_cases r <;> simp_all [graphBRoots, graphBChildren]
        have hAC : (∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c o') =
            ∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c o := by
          apply Finset.prod_congr rfl; intro c hc
          have hcC := (Finset.mem_inter.mp hc).2
          have hcNotDC : c ∈ Finset.univ \ D_C :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, Finset.disjoint_left.mp hDisjAC hc⟩
          have hpNotDC : graphBParent c ∈ Finset.univ \ D_C := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => ?_⟩
            have hpC := (Finset.mem_inter.mp hMem).2
            fin_cases c <;> simp_all [graphBChildren, graphBParent]
          exact graphBCompKernel_local M hLoc lam mu hcC (hAg c hcNotDC) (hAg (graphBParent c) hpNotDC)
        rw [hR, hAC]; ring
      unfold sumOverSet
      rw [Finset.sum_congr rfl hConst, ← Finset.mul_sum]
      have h1 := hProdOne D_C Finset.inter_subset_right o
      unfold sumOverSet at h1
      rw [h1, mul_one]
    -- Outer sum over `D_R`: for every `c ∈ A ∩ graphBChildren`, `graphBParent c ∉ D_R` (by `hAnc`)!
    have hOuter : sumOverSet D_R (fun o =>
        partialDepolQ M graphBRoots lam (P ∩ graphBRoots) o *
          ∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c o) obs =
        (∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c obs) *
          sumOverSet D_R (partialDepolQ M graphBRoots lam (P ∩ graphBRoots)) obs := by
      unfold sumOverSet
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o ho
      dsimp only
      have hAg := (Finset.mem_filter.mp ho).2
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl; intro c hc
      have hcA : c ∈ A := (Finset.mem_inter.mp hc).1
      have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp hc).2
      have hcNotDR : c ∈ Finset.univ \ D_R := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hMem => ?_⟩
        have hcR := (Finset.mem_inter.mp hMem).2
        fin_cases c <;> simp_all [graphBRoots, graphBChildren]
      have hpNotDR : graphBParent c ∈ Finset.univ \ D_R := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => ?_⟩
        have hpP : graphBParent c ∈ P := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hMem).1).1
        have hpNA : graphBParent c ∉ A := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hMem).1).2
        have hpAnc : graphBParent c ∈ graphB.ancIn P A := by
          rw [graphB.mem_ancIn_iff]
          refine ⟨c, Finset.mem_inter.mpr ⟨hcA, hAP hcA⟩, hpP, Relation.ReflTransGen.single ⟨hpP, hAP hcA, ?_⟩⟩
          exact (graphB_dir_iff_parent (graphBParent c) c).mpr ⟨hcC, rfl⟩
        exact hpNA (hAnc ▸ hpAnc)
      exact graphBCompKernel_local M hLoc lam mu hcC (hAg c hcNotDR) (hAg (graphBParent c) hpNotDR)
    have hTrans : sumOverSet D_R (fun o => sumOverSet D_C (graphB_invChanQ M lam mu P) o) obs =
        sumOverSet D_R (fun o => partialDepolQ M graphBRoots lam (P ∩ graphBRoots) o *
          ∏ c ∈ A ∩ graphBChildren, graphBCompKernel M lam mu c o) obs := by
      unfold sumOverSet; exact Finset.sum_congr rfl (fun o _ => hInner o)
    rw [hTrans, hOuter]
    -- Finally apply `partialDepolModel.ancMarginal` on `A ∩ graphBRoots ⊆ P ∩ graphBRoots`!
    have hDR_eq : D_R = (P ∩ graphBRoots) \ (A ∩ graphBRoots) := by
      ext v; simp only [D_R, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hSubR : A ∩ graphBRoots ⊆ P ∩ graphBRoots := Finset.inter_subset_inter_right hAP
    have hAncR : graphB.ancIn (P ∩ graphBRoots) (A ∩ graphBRoots) = A ∩ graphBRoots := by
      apply Finset.Subset.antisymm
      · intro v hv
        rcases graphB.mem_ancIn_iff.mp hv with ⟨w, hw, _, hpath⟩
        cases hpath with
        | refl => exact (Finset.mem_inter.mp hw).1
        | @tail b _ _ hbw =>
          have hwR : w ∈ graphBRoots := (Finset.mem_inter.mp hbw.2.1).2
          have hwC : w ∈ graphBChildren := ((graphB_dir_iff_parent b w).mp hbw.2.2).1
          fin_cases w <;> simp_all [graphBRoots, graphBChildren]
      · exact graphB.subset_ancIn hSubR
    have hMargR := (partialDepolModel M hLoc graphBRoots lam (le_of_lt hlam0) hlam1).ancMarginal hSubR hAncR obs
    dsimp only [partialDepolModel] at hMargR
    rw [hDR_eq, hMargR, mul_comm]; rfl

/-- Core 1-root `M_λ · M_λ⁻¹ = I` cancellation identity on `graphB`:
summing `(λ M.q(insert r R) + (1 - λ) u_r M.q(R)) * K_{child r}^{(λ, μ)}` over `r`
cancels the `(1 - λ) K̄` cross-terms identically! -/
private lemma graphB_oneRoot_invChan_cancel {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ)
    {r : Fin 6} (hrR : r ∈ graphBRoots) {R : Finset (Fin 6)} (hRsub : R ⊆ graphBRoots) (hrNR : r ∉ R)
    (obs : ObsAssign D) :
    sumOverSet {r} (fun o =>
      (lam * M.q (insert r R) o + (1 - lam) * unifWeight D {r} * M.q R o) *
      graphBCompKernel M lam mu (graphBChild r) o) obs =
    (1 - mu) * unifWeight D {graphBChild r} * M.q R obs +
      mu * sumOverSet {r} (fun o => M.q (insert r R) o * M.q {graphBChild r} o) obs := by
  have hPar : graphBParent (graphBChild r) = r := by fin_cases r <;> simp_all [graphBRoots, graphBChild, graphBParent]
  have hCmem : graphBChild r ∈ graphBChildren := by fin_cases r <;> simp_all [graphBRoots, graphBChild, graphBChildren]
  have hCneR : graphBChild r ≠ r := by fin_cases r <;> simp_all [graphBRoots, graphBChild]
  have hUnifR : unifWeight D {r} = 1 / (Fintype.card (D.Dom r) : ℝ) := by
    unfold unifWeight; simp
  have hUnifC : unifWeight D {graphBChild r} = 1 / (Fintype.card (D.Dom (graphBChild r)) : ℝ) := by
    unfold unifWeight; simp
  have hdr : (Fintype.card (D.Dom r) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  -- `M.q R (update obs r a) = M.q R obs` since `r ∉ R` and `R ⊆ graphBRoots`!
  have hQR_indep : ∀ a : D.Dom r, M.q R (Function.update obs r a) = M.q R obs := by
    intro a; apply hLoc R; intro w hw
    simp only [Finset.mem_union, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with hwR | ⟨v, hvR, hdir⟩
    · exact Function.update_of_ne (fun h => hrNR (by rw [← h]; exact hwR)) a obs
    · have hv1 := hRsub hvR; have hv2 := ((graphB_dir_iff_parent w v).mp hdir).1
      fin_cases v <;> simp_all [graphBRoots, graphBChildren]
  -- `∑ a, M.q (insert r R) (update obs r a) = M.q R obs` by ancestral marginalization!
  have hQins_sum : (∑ a : D.Dom r, M.q (insert r R) (Function.update obs r a)) = M.q R obs := by
    have hSub : R ⊆ insert r R := Finset.subset_insert r R
    have hAnc : graphB.ancIn (insert r R) R = R := by
      apply Finset.Subset.antisymm
      · intro v hv; rcases graphB.mem_ancIn_iff.mp hv with ⟨w, hw, _, hpath⟩
        cases hpath with
        | refl => exact (Finset.mem_inter.mp hw).1
        | @tail b _ _ hbw =>
          have hwR : w ∈ graphBRoots := by
            have := hbw.2.1; simp only [Finset.mem_insert] at this
            rcases this with rfl | h1; exact hrR; exact hRsub h1
          have hwC := ((graphB_dir_iff_parent b w).mp hbw.2.2).1
          fin_cases w <;> simp_all [graphBRoots, graphBChildren]
      · exact graphB.subset_ancIn hSub
    have hM := M.ancMarginal hSub hAnc obs
    have hSd : insert r R \ R = {r} := Finset.insert_sdiff_cancel hrNR
    rw [hSd, sumOverSet_singleton_eq] at hM
    exact hM
  -- `graphBAvgK M (graphBChild r) (update obs r a) = graphBAvgK M (graphBChild r) obs`!
  have hAvg_indep : ∀ a : D.Dom r,
      graphBAvgK M (graphBChild r) (Function.update obs r a) = graphBAvgK M (graphBChild r) obs := by
    intro a; unfold graphBAvgK; rw [hPar]; congr 1
    apply Finset.sum_congr rfl; intro a' _
    simp [Function.update_idem]
  -- And `∑ a, M.q {graphBChild r} (update obs r a) = d_r * graphBAvgK M (graphBChild r) obs`!
  have hSumK : (1 / (Fintype.card (D.Dom r) : ℝ)) *
      (∑ a : D.Dom r, M.q {graphBChild r} (Function.update obs r a)) =
      graphBAvgK M (graphBChild r) obs := by
    unfold graphBAvgK; rw [hPar]
  -- Expand `sumOverSet {r}` and simplify!
  rw [sumOverSet_singleton_eq, sumOverSet_singleton_eq]
  set uC := (1 / (Fintype.card (D.Dom (graphBChild r)) : ℝ))
  set uR := (1 / (Fintype.card (D.Dom r) : ℝ))
  set Kbar := graphBAvgK M (graphBChild r) obs
  set qR := M.q R obs
  have hExpand : ∀ a : D.Dom r,
      (lam * M.q (insert r R) (Function.update obs r a) + (1 - lam) * unifWeight D {r} * M.q R (Function.update obs r a)) *
      graphBCompKernel M lam mu (graphBChild r) (Function.update obs r a) =
      (1 - mu) * uC * (lam * M.q (insert r R) (Function.update obs r a)) +
      (1 - mu) * uC * ((1 - lam) * uR * qR) +
      mu * (M.q (insert r R) (Function.update obs r a) * M.q {graphBChild r} (Function.update obs r a)) -
      mu * (1 - lam) * Kbar * M.q (insert r R) (Function.update obs r a) +
      ((mu / lam) * (1 - lam) * qR) * (uR * M.q {graphBChild r} (Function.update obs r a)) -
      ((mu / lam) * (1 - lam) ^ 2 * Kbar * qR) * uR := by
    intro a
    rw [hQR_indep a, hUnifR]
    unfold graphBCompKernel
    rw [hAvg_indep a]
    change (lam * M.q (insert r R) (Function.update obs r a) + (1 - lam) * uR * qR) *
        ((1 - mu) * uC + mu / lam * (M.q {graphBChild r} (Function.update obs r a) - (1 - lam) * Kbar)) = _
    field_simp [hlam]; ring
  simp_rw [hExpand]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hSumUR : (∑ _a : D.Dom r, uR) = 1 := by
    dsimp only [uR]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hdr]
  have hSumQ : (∑ _a : D.Dom r, qR) = (Fintype.card (D.Dom r) : ℝ) * qR := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hQins_sum, hSumQ, hSumK, hSumUR, hUnifC]
  dsimp only [uR]
  field_simp [hlam, hdr]; ring

/-- Multi-root induction for `M_λ · M_λ⁻¹ = I` on `graphB`:
integrating out any subset `H_R ⊆ graphBRoots` (disjoint from `B_X ⊆ graphBRoots`) against the
compensated child kernels expands into a convex-like linear combination of the original model's
marginalized hidden-parent observables `sumOverSet S_C (M.q (B_X ∪ S_C) * ∏_{r ∈ S_C} M.q {child r})`! -/
private lemma graphB_multiRoot_invChan_expand {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) :
    ∀ (H_R : Finset (Fin 6)), H_R ⊆ graphBRoots →
      ∀ (B_X : Finset (Fin 6)), B_X ⊆ graphBRoots → Disjoint B_X H_R →
      ∀ (obs : ObsAssign D),
        sumOverSet H_R (fun o =>
          (∑ B_H ∈ H_R.powerset,
            lam ^ B_H.card * (1 - lam) ^ (H_R \ B_H).card *
            unifWeight D (H_R \ B_H) * M.q (B_X ∪ B_H) o) *
          ∏ r ∈ H_R, graphBCompKernel M lam mu (graphBChild r) o) obs =
        ∑ S_C ∈ H_R.powerset,
          mu ^ S_C.card * (1 - mu) ^ (H_R \ S_C).card *
          unifWeight D ((H_R \ S_C).image graphBChild) *
          sumOverSet S_C (fun o => M.q (B_X ∪ S_C) o * ∏ r ∈ S_C, M.q {graphBChild r} o) obs := by
  intro H_R
  induction H_R using Finset.induction_on with
  | empty =>
    intro _ B_X _ _ obs
    simp [sumOverSet_empty_eq, unifWeight]
  | @insert r H' hrNH' ih =>
    intro hSub B_X hBX hDisj obs
    have hrR : r ∈ graphBRoots := hSub (Finset.mem_insert_self r H')
    have hH'R : H' ⊆ graphBRoots := Finset.Subset.trans (Finset.subset_insert r H') hSub
    have hrNBX : r ∉ B_X := fun h => (Finset.disjoint_left.mp hDisj h) (Finset.mem_insert_self r H')
    have hDisj' : Disjoint B_X H' := Finset.disjoint_of_subset_right (Finset.subset_insert r H') hDisj
    have hDisjIns : Disjoint (insert r B_X) H' := Finset.disjoint_insert_left.mpr ⟨hrNH', hDisj'⟩
    -- Step 1: Split `sumOverSet (insert r H') = sumOverSet H' (sumOverSet {r} ...)`!
    have hDisjR : Disjoint H' {r} := Finset.disjoint_singleton_right.mpr hrNH'
    have hInsUnion : insert r H' = H' ∪ {r} := by ext v; simp
    rw [hInsUnion, sumOverSet_union_disjoint hDisjR]
    -- Step 2: Inside `sumOverSet {r}`, split `B_H ∈ (insert r H').powerset` into `B'` and `insert r B'`!
    have hStepInner : ∀ o : ObsAssign D,
        sumOverSet {r} (fun o' =>
          (∑ B_H ∈ (H' ∪ {r}).powerset,
            lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
            unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') *
          ∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') o =
        ((1 - mu) * unifWeight D {graphBChild r}) *
          ((∑ B' ∈ H'.powerset,
            lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
            unifWeight D (H' \ B') * M.q (B_X ∪ B') o) *
           ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o) +
        mu * sumOverSet {r} (fun o' =>
          M.q {graphBChild r} o' *
          ((∑ B' ∈ H'.powerset,
            lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
            unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o') *
           ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o')) o := by
      intro o
      -- Rewrite the `B_H` sum as `∑ B' ∈ H'.powerset, w(B') * (lam * M.q(insert r (B_X ∪ B')) + (1-lam)*unif({r})*M.q(B_X ∪ B'))`!
      have hPowSplit : ∀ o' : ObsAssign D,
          (∑ B_H ∈ (H' ∪ {r}).powerset,
            lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
            unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') =
          ∑ B' ∈ H'.powerset,
            (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
            (lam * M.q (insert r (B_X ∪ B')) o' + (1 - lam) * unifWeight D {r} * M.q (B_X ∪ B') o') := by
        intro o'
        rw [← hInsUnion, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image (fun A hA B hB hEq => by
            have hAr : r ∉ A := fun h => hrNH' (Finset.mem_powerset.mp hA h)
            have hBr : r ∉ B := fun h => hrNH' (Finset.mem_powerset.mp hB h)
            have := congrArg (fun S => S.erase r) hEq
            simpa [Finset.erase_insert hAr, Finset.erase_insert hBr] using this)]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro B' hB'
          have hB'sub : B' ⊆ H' := Finset.mem_powerset.mp hB'
          have hrNB' : r ∉ B' := fun h => hrNH' (hB'sub h)
          have hSd1 : insert r H' \ B' = insert r (H' \ B') := Finset.insert_sdiff_of_notMem H' hrNB'
          have hSd2 : insert r H' \ insert r B' = H' \ B' := by
            ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h1, h2⟩
              · exact absurd (Or.inl rfl) h2
              · exact ⟨h1, fun hb => h2 (Or.inr hb)⟩
            · rintro ⟨h1, h2⟩
              exact ⟨Or.inr h1, fun h => h.elim (fun he => hrNH' (he ▸ h1)) h2⟩
          have hrNSd : r ∉ H' \ B' := fun h => hrNH' (Finset.mem_sdiff.mp h).1
          have hUW1 : unifWeight D (insert r (H' \ B')) = unifWeight D {r} * unifWeight D (H' \ B') := by
            rw [← Finset.singleton_union, unifWeight_union_disjoint D (Finset.disjoint_singleton_left.mpr hrNSd)]
          have hCard1 : (insert r (H' \ B')).card = (H' \ B').card + 1 := Finset.card_insert_of_notMem hrNSd
          have hCard2 : (insert r B').card = B'.card + 1 := Finset.card_insert_of_notMem hrNB'
          have hU2 : B_X ∪ insert r B' = insert r (B_X ∪ B') := by ext v; simp
          rw [hSd1, hSd2, hUW1, hCard1, hCard2, hU2, pow_succ, pow_succ]
          ring
        · rw [Finset.disjoint_left]; intro S hS1 hS2
          rcases Finset.mem_image.mp hS2 with ⟨A, _, rfl⟩
          exact hrNH' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self r A))
      -- Factor `∏ r' ∈ H' ∪ {r}, K'(r') o' = (∏ r' ∈ H', K'(r') o) * K'(r) o'` (since `H'` kernels don't depend on `r`)!
      have hK_H' : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' o),
          (∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') =
          (∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o) *
          graphBCompKernel M lam mu (graphBChild r) o' := by
        intro o' ho'
        have hAg := (Finset.mem_filter.mp ho').2
        rw [Finset.prod_union hDisjR, Finset.prod_singleton]
        congr 1
        apply Finset.prod_congr rfl; intro r' hr'
        have hr'R : r' ∈ graphBRoots := hH'R hr'
        have hr'ne : r' ≠ r := fun h => hrNH' (h ▸ hr')
        have hC' : graphBChild r' ∈ graphBChildren := graphB_child_mem hr'R
        have hP' : graphBParent (graphBChild r') = r' := graphB_parent_child hr'R
        have hC'ne : graphBChild r' ≠ r := graphB_child_ne_root hr'R hrR
        exact graphBCompKernel_local M hLoc lam mu hC'
          (hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hC'ne]⟩))
          (by rw [hP']; exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hr'ne]⟩))
      -- Pull `∏ r' ∈ H', K'(r') o` outside `sumOverSet {r}` and swap with `∑ B' ∈ H'.powerset`, then apply `graphB_oneRoot_invChan_cancel`!
      set P_H' := ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o
      have hL1 : sumOverSet {r} (fun o' =>
          (∑ B_H ∈ (H' ∪ {r}).powerset,
            lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
            unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') *
          ∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') o =
          P_H' * ∑ B' ∈ H'.powerset,
            (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
            sumOverSet {r} (fun o' =>
              (lam * M.q (insert r (B_X ∪ B')) o' + (1 - lam) * unifWeight D {r} * M.q (B_X ∪ B') o') *
              graphBCompKernel M lam mu (graphBChild r) o') o := by
        unfold sumOverSet
        have hTerm : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' o),
            (∑ B_H ∈ (H' ∪ {r}).powerset,
              lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
              unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') *
            (∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') =
            P_H' * ∑ B' ∈ H'.powerset,
              (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
              ((lam * M.q (insert r (B_X ∪ B')) o' + (1 - lam) * unifWeight D {r} * M.q (B_X ∪ B') o') *
               graphBCompKernel M lam mu (graphBChild r) o') := by
          intro o' ho'
          rw [hPowSplit o', hK_H' o' ho']
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro B' _; ring
        rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; apply Finset.sum_congr rfl; intro B' _
        rw [← Finset.mul_sum]
      rw [hL1]
      -- Apply `graphB_oneRoot_invChan_cancel` to every `B' ∈ H'.powerset`!
      have hCancel : ∀ B' ∈ H'.powerset,
          sumOverSet {r} (fun o' =>
            (lam * M.q (insert r (B_X ∪ B')) o' + (1 - lam) * unifWeight D {r} * M.q (B_X ∪ B') o') *
            graphBCompKernel M lam mu (graphBChild r) o') o =
          (1 - mu) * unifWeight D {graphBChild r} * M.q (B_X ∪ B') o +
          mu * sumOverSet {r} (fun o' => M.q (insert r B_X ∪ B') o' * M.q {graphBChild r} o') o := by
        intro B' hB'
        have hB'sub : B' ⊆ H' := Finset.mem_powerset.mp hB'
        have hSubU : B_X ∪ B' ⊆ graphBRoots := Finset.union_subset hBX (Finset.Subset.trans hB'sub hH'R)
        have hrNU : r ∉ B_X ∪ B' := by
          simp only [Finset.mem_union, not_or]; exact ⟨hrNBX, fun h => hrNH' (hB'sub h)⟩
        have hInsEq : insert r (B_X ∪ B') = insert r B_X ∪ B' := by ext v; simp
        rw [graphB_oneRoot_invChan_cancel M hLoc hlam mu hrR hSubU hrNU o, hInsEq]
      rw [Finset.sum_congr rfl (fun B' hB' => by rw [hCancel B' hB'])]
      -- Split into the `(1 - mu)` term and the `mu` term, and pull `P_H'` back inside `sumOverSet {r}`!
      have hPushPH' :
          P_H' * (∑ B' ∈ H'.powerset,
            (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
            (mu * sumOverSet {r} (fun o' => M.q (insert r B_X ∪ B') o' * M.q {graphBChild r} o') o)) =
          mu * sumOverSet {r} (fun o' =>
            M.q {graphBChild r} o' *
            ((∑ B' ∈ H'.powerset,
              lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
              unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o') *
             ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o')) o := by
        unfold sumOverSet
        have hKeq : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' o),
            (∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o') = P_H' := by
          intro o' ho'
          have hAg := (Finset.mem_filter.mp ho').2
          apply Finset.prod_congr rfl; intro r' hr'
          have hr'R : r' ∈ graphBRoots := hH'R hr'
          have hr'ne : r' ≠ r := fun h => hrNH' (h ▸ hr')
          have hC' : graphBChild r' ∈ graphBChildren := graphB_child_mem hr'R
          have hP' : graphBParent (graphBChild r') = r' := graphB_parent_child hr'R
          have hC'ne : graphBChild r' ≠ r := graphB_child_ne_root hr'R hrR
          exact graphBCompKernel_local M hLoc lam mu hC'
            (hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hC'ne]⟩))
            (by rw [hP']; exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hr'ne]⟩))
        have hRHS :
            mu * ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' o),
              M.q {graphBChild r} o' *
                ((∑ B' ∈ H'.powerset,
                  lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
                  unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o') *
                 ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o') =
            ∑ B' ∈ H'.powerset, ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' o),
              P_H' * (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
                (mu * (M.q (insert r B_X ∪ B') o' * M.q {graphBChild r} o')) := by
          rw [Finset.mul_sum]
          have hStep : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' o),
              mu * (M.q {graphBChild r} o' *
                ((∑ B' ∈ H'.powerset,
                  lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
                  unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o') *
                 ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o')) =
              ∑ B' ∈ H'.powerset,
                P_H' * (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
                  (mu * (M.q (insert r B_X ∪ B') o' * M.q {graphBChild r} o')) := by
            intro o' ho'
            rw [hKeq o' ho', Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro B' _; ring
          rw [Finset.sum_congr rfl hStep, Finset.sum_comm]
        rw [hRHS, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro B' _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o' _; ring
      have hSplitAdd :
          P_H' * (∑ B' ∈ H'.powerset,
            (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
            ((1 - mu) * unifWeight D {graphBChild r} * M.q (B_X ∪ B') o +
             mu * sumOverSet {r} (fun o' => M.q (insert r B_X ∪ B') o' * M.q {graphBChild r} o') o)) =
          ((1 - mu) * unifWeight D {graphBChild r}) *
            ((∑ B' ∈ H'.powerset,
              lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B') * M.q (B_X ∪ B') o) * P_H') +
          P_H' * (∑ B' ∈ H'.powerset,
            (lam ^ B'.card * (1 - lam) ^ (H' \ B').card * unifWeight D (H' \ B')) *
            (mu * sumOverSet {r} (fun o' => M.q (insert r B_X ∪ B') o' * M.q {graphBChild r} o') o)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
        congr 1
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro B' _; ring
      rw [hSplitAdd, hPushPH']
    -- Step 3: Apply `sumOverSet H'` to both terms and invoke the IH twice (`B_X` and `insert r B_X`)!
    have hOuterEq :
        sumOverSet H' (fun o =>
          sumOverSet {r} (fun o' =>
            (∑ B_H ∈ (H' ∪ {r}).powerset,
              lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
              unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') *
            ∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') o) obs =
        ((1 - mu) * unifWeight D {graphBChild r}) *
          sumOverSet H' (fun o =>
            (∑ B' ∈ H'.powerset,
              lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
              unifWeight D (H' \ B') * M.q (B_X ∪ B') o) *
            ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o) obs +
        mu * sumOverSet {r} (fun o' =>
          M.q {graphBChild r} o' *
          sumOverSet H' (fun o =>
            (∑ B' ∈ H'.powerset,
              lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
              unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o) *
            ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o) o') obs := by
      have h1 : sumOverSet H' (fun o =>
          sumOverSet {r} (fun o' =>
            (∑ B_H ∈ (H' ∪ {r}).powerset,
              lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
              unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') *
            ∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') o) obs =
          ((1 - mu) * unifWeight D {graphBChild r}) *
            sumOverSet H' (fun o =>
              (∑ B' ∈ H'.powerset,
                lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
                unifWeight D (H' \ B') * M.q (B_X ∪ B') o) *
              ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o) obs +
          mu * sumOverSet H' (fun o =>
            sumOverSet {r} (fun o' =>
              M.q {graphBChild r} o' *
              ((∑ B' ∈ H'.powerset,
                lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
                unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o') *
               ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o')) o) obs := by
        change (∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ H') o obs),
            sumOverSet {r} (fun o' =>
              (∑ B_H ∈ (H' ∪ {r}).powerset,
                lam ^ B_H.card * (1 - lam) ^ ((H' ∪ {r}) \ B_H).card *
                unifWeight D ((H' ∪ {r}) \ B_H) * M.q (B_X ∪ B_H) o') *
              ∏ r' ∈ H' ∪ {r}, graphBCompKernel M lam mu (graphBChild r') o') o) = _
        simp_rw [hStepInner]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rfl
      rw [h1]; congr 2
      -- Swap `sumOverSet H'` and `sumOverSet {r}` via `sumOverSet_comm`, then pull `M.q {graphBChild r} o'` outside `sumOverSet H'`!
      rw [sumOverSet_comm hDisjR]
      unfold sumOverSet
      apply Finset.sum_congr rfl; intro o' _
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o ho
      have hAg := (Finset.mem_filter.mp ho).2
      congr 1
      have hCmem : graphBChild r ∈ graphBChildren := graphB_child_mem hrR
      have hPeq : graphBParent (graphBChild r) = r := graphB_parent_child hrR
      apply hLoc {graphBChild r}; intro w hw
      simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | ⟨v, hv, hdir⟩
      · exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => graphB_root_not_child (hH'R hMem) hCmem⟩)
      · rw [hv] at hdir
        have hwr : w = r := (((graphB_dir_iff_parent w _).mp hdir).2).trans hPeq
        rw [hwr]
        exact hAg r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrNH'⟩)
    rw [hOuterEq, ih hH'R B_X hBX hDisj' obs]
    have hIH2 : ∀ o' : ObsAssign D,
        sumOverSet H' (fun o =>
          (∑ B' ∈ H'.powerset,
            lam ^ B'.card * (1 - lam) ^ (H' \ B').card *
            unifWeight D (H' \ B') * M.q (insert r B_X ∪ B') o) *
          ∏ r' ∈ H', graphBCompKernel M lam mu (graphBChild r') o) o' =
        ∑ S' ∈ H'.powerset,
          mu ^ S'.card * (1 - mu) ^ (H' \ S').card *
          unifWeight D ((H' \ S').image graphBChild) *
          sumOverSet S' (fun o => M.q (insert r B_X ∪ S') o * ∏ r' ∈ S', M.q {graphBChild r'} o) o' :=
      fun o' => ih hH'R (insert r B_X) (Finset.insert_subset hrR hBX) hDisjIns o'
    simp_rw [hIH2]
    -- Recombine the `S' ⊆ H'` terms and `insert r S'` terms into `∑ S_C ∈ (H' ∪ {r}).powerset`!
    rw [← hInsUnion, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (fun A hA B hB hEq => by
        have hAr : r ∉ A := fun h => hrNH' (Finset.mem_powerset.mp hA h)
        have hBr : r ∉ B := fun h => hrNH' (Finset.mem_powerset.mp hB h)
        have := congrArg (fun S => S.erase r) hEq
        simpa [Finset.erase_insert hAr, Finset.erase_insert hBr] using this)]
      congr 1
      · -- First sum: `S' ⊆ H'` (does not contain `r`)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro S' hS'
        have hrNS' : r ∉ S' := fun h => hrNH' (Finset.mem_powerset.mp hS' h)
        have hrNSd : r ∉ H' \ S' := fun h => hrNH' (Finset.mem_sdiff.mp h).1
        have hSd : insert r H' \ S' = insert r (H' \ S') := Finset.insert_sdiff_of_notMem H' hrNS'
        have hCard : (insert r (H' \ S')).card = (H' \ S').card + 1 := Finset.card_insert_of_notMem hrNSd
        have hImg : (insert r (H' \ S')).image graphBChild = {graphBChild r} ∪ (H' \ S').image graphBChild := by
          rw [Finset.image_insert, Finset.singleton_union]
        have hDisjImg : Disjoint ({graphBChild r} : Finset (Fin 6)) ((H' \ S').image graphBChild) := by
          rw [Finset.disjoint_singleton_left, Finset.mem_image]
          rintro ⟨r', hr', hEq⟩
          have hr'R : r' ∈ graphBRoots := hH'R (Finset.mem_sdiff.mp hr').1
          have hr'eq : r' = r := graphB_child_inj hr'R hrR hEq
          exact hrNSd (hr'eq ▸ hr')
        rw [hSd, hCard, hImg, unifWeight_union_disjoint D hDisjImg, pow_succ]; ring
      · -- Second sum: `insert r S'` (contains `r`)
        have hLHS :
            mu * sumOverSet {r} (fun o' =>
              M.q {graphBChild r} o' *
              ∑ S' ∈ H'.powerset,
                mu ^ S'.card * (1 - mu) ^ (H' \ S').card *
                unifWeight D ((H' \ S').image graphBChild) *
                sumOverSet S' (fun o => M.q (insert r B_X ∪ S') o * ∏ r' ∈ S', M.q {graphBChild r'} o) o') obs =
            ∑ S' ∈ H'.powerset,
              (mu * (mu ^ S'.card * (1 - mu) ^ (H' \ S').card * unifWeight D ((H' \ S').image graphBChild))) *
              sumOverSet {r} (fun o' =>
                M.q {graphBChild r} o' *
                sumOverSet S' (fun o => M.q (insert r B_X ∪ S') o * ∏ r' ∈ S', M.q {graphBChild r'} o) o') obs := by
          unfold sumOverSet
          rw [Finset.mul_sum]
          have h1 : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ {r}) o' obs),
              mu * (M.q {graphBChild r} o' *
                ∑ S' ∈ H'.powerset,
                  mu ^ S'.card * (1 - mu) ^ (H' \ S').card *
                  unifWeight D ((H' \ S').image graphBChild) *
                  ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ S') o o'),
                    M.q (insert r B_X ∪ S') o * ∏ r' ∈ S', M.q {graphBChild r'} o) =
              ∑ S' ∈ H'.powerset,
                (mu * (mu ^ S'.card * (1 - mu) ^ (H' \ S').card * unifWeight D ((H' \ S').image graphBChild))) *
                (M.q {graphBChild r} o' *
                  ∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ S') o o'),
                    M.q (insert r B_X ∪ S') o * ∏ r' ∈ S', M.q {graphBChild r'} o) := by
            intro o' _
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro S' _; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S' _
          rw [← Finset.mul_sum]
        rw [hLHS]
        apply Finset.sum_congr rfl; intro S' hS'
        have hS'sub : S' ⊆ H' := Finset.mem_powerset.mp hS'
        have hrNS' : r ∉ S' := fun h => hrNH' (hS'sub h)
        have hSd : insert r H' \ insert r S' = H' \ S' := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | h1, h2⟩
            · exact absurd (Or.inl rfl) h2
            · exact ⟨h1, fun hs => h2 (Or.inr hs)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨Or.inr h1, fun h => h.elim (fun he => hrNH' (he ▸ h1)) h2⟩
        have hCard : (insert r S').card = S'.card + 1 := Finset.card_insert_of_notMem hrNS'
        have hU : B_X ∪ insert r S' = insert r B_X ∪ S' := by ext v; simp
        have hSumS : sumOverSet (insert r S') (fun o =>
            M.q (insert r B_X ∪ S') o * ∏ r' ∈ insert r S', M.q {graphBChild r'} o) obs =
            sumOverSet {r} (fun o' => M.q {graphBChild r} o' *
              sumOverSet S' (fun o => M.q (insert r B_X ∪ S') o * ∏ r' ∈ S', M.q {graphBChild r'} o) o') obs := by
          have hDisjRS' : Disjoint ({r} : Finset (Fin 6)) S' := Finset.disjoint_singleton_left.mpr hrNS'
          rw [← Finset.singleton_union, sumOverSet_union_disjoint hDisjRS']
          unfold sumOverSet
          apply Finset.sum_congr rfl; intro o' _
          dsimp only
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro o ho
          have hAg := (Finset.mem_filter.mp ho).2
          rw [Finset.singleton_union, Finset.prod_insert hrNS']
          have hKe : M.q {graphBChild r} o = M.q {graphBChild r} o' := by
            have hCmem : graphBChild r ∈ graphBChildren := graphB_child_mem hrR
            have hPeq : graphBParent (graphBChild r) = r := graphB_parent_child hrR
            apply hLoc {graphBChild r}; intro w hw
            simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases hw with rfl | ⟨v, hv, hdir⟩
            · exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => graphB_root_not_child (hH'R (hS'sub hMem)) hCmem⟩)
            · rw [hv] at hdir
              have hwr : w = r := (((graphB_dir_iff_parent w _).mp hdir).2).trans hPeq
              rw [hwr]
              exact hAg r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrNS'⟩)
          rw [hKe]; ring
        rw [hSd, hCard, hU, pow_succ, hSumS]; ring
    · rw [Finset.disjoint_left]; intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨A, _, rfl⟩
      exact hrNH' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self r A))

/-- Helper: factorization of `csQuery M X Y obs` on `graphB` for any `IsParentLocal` model `M`
and any disjoint `(X, Y)`:
`csQuery M X Y obs = (∏ c ∈ X_C^{vis}, M.q {c} obs) * sumOverSet H_R (M.q (X_R ∪ H_R) * ∏ r ∈ H_R, M.q {child r}) obs`. -/
private lemma graphB_csQuery_factor {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    {X Y : Finset (Fin 6)} (hDisj : Disjoint X Y) (obs : ObsAssign D) :
    let H := graphB.ancIn (Finset.univ \ Y) X
    let H_R := H \ X
    let X_R := X ∩ graphBRoots
    let X_Cvis := (X ∩ graphBChildren).filter (fun c => graphBParent c ∉ H_R)
    csQuery M X Y obs =
      (∏ c ∈ X_Cvis, M.q {c} obs) *
      sumOverSet H_R (fun o => M.q (X_R ∪ H_R) o * ∏ r ∈ H_R, M.q {graphBChild r} o) obs := by
  intro H H_R X_R X_Cvis
  rw [csQuery_eq_anc M hDisj obs]
  have hXP : X ⊆ Finset.univ \ Y := fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hDisj hv⟩
  have hXH : X ⊆ H := graphB.subset_ancIn hXP
  -- Every `v ∈ H \ X` is a root whose child lies in `X ∩ graphBChildren`!
  have hHR_sub : H_R ⊆ graphBRoots := by
    intro v hv
    have hvH := (Finset.mem_sdiff.mp hv).1
    have hvNX := (Finset.mem_sdiff.mp hv).2
    rcases graphB.mem_ancIn_iff.mp hvH with ⟨w, hw, _, hpath⟩
    cases hpath with
    | refl => exact absurd (Finset.mem_inter.mp hw).1 hvNX
    | @tail b _ _ hbw =>
      -- `v` has a non-empty directed path to `w`, so `v` has an outgoing edge ⇒ `v ∈ graphBRoots`!
      have hHasOut : ∀ {a b : Fin 6}, Relation.ReflTransGen (graphB.dirIn (Finset.univ \ Y)) a b →
          a ≠ b → a ∈ graphBRoots := by
        intro a b hp hne
        cases hp with
        | refl => exact absurd rfl hne
        | @tail c _ hp1 hcb =>
          by_cases hac : a = c
          · subst hac; exact ((graphB_dir_iff a b).mp hcb.2.2).1
          · cases hp1 with
            | refl => exact absurd rfl hac
            | @tail d _ _ hdc =>
              have hcR := ((graphB_dir_iff c b).mp hcb.2.2).1
              have hcC := ((graphB_dir_iff_parent d c).mp hdc.2.2).1
              fin_cases c <;> simp_all [graphBRoots, graphBChildren]
      have hvw : v ≠ w := fun h => hvNX (h ▸ (Finset.mem_inter.mp hw).1)
      exact hHasOut (Relation.ReflTransGen.tail ‹_› hbw) hvw
  have hHC_eq : H ∩ graphBChildren = X ∩ graphBChildren := by
    ext v; simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hvH, hvC⟩
      refine ⟨?_, hvC⟩
      by_contra hvNX
      have hvR := hHR_sub (Finset.mem_sdiff.mpr ⟨hvH, hvNX⟩)
      fin_cases v <;> simp_all [graphBRoots, graphBChildren]
    · rintro ⟨hvX, hvC⟩; exact ⟨hXH hvX, hvC⟩
  have hHR_eq : H ∩ graphBRoots = X_R ∪ H_R := by
    ext v; simp only [X_R, H_R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hvH, hvR⟩
      by_cases hvX : v ∈ X <;> [exact Or.inl ⟨hvX, hvR⟩; exact Or.inr ⟨hvH, hvX⟩]
    · rintro (⟨hvX, hvR⟩ | ⟨hvH, hvNX⟩)
      · exact ⟨hXH hvX, hvR⟩
      · exact ⟨hvH, hHR_sub (Finset.mem_sdiff.mpr ⟨hvH, hvNX⟩)⟩
  have hChildHid : (X ∩ graphBChildren).filter (fun c => graphBParent c ∈ H_R) = H_R.image graphBChild := by
    ext c; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨_, hcC⟩, hpHR⟩
      refine ⟨graphBParent c, hpHR, ?_⟩
      fin_cases c <;> simp_all [graphBChildren, graphBParent, graphBChild]
    · rintro ⟨r, hrHR, rfl⟩
      have hrR := hHR_sub hrHR
      have hcC : graphBChild r ∈ graphBChildren := graphB_child_mem hrR
      have hPar : graphBParent (graphBChild r) = r := graphB_parent_child hrR
      refine ⟨⟨?_, hcC⟩, by rw [hPar]; exact hrHR⟩
      -- Since `r ∈ H \ X`, `r` has a path in `H` to some `w ∈ X`; the ONLY outgoing edge from `r` is `r → graphBChild r`!
      rcases graphB.mem_ancIn_iff.mp (Finset.mem_sdiff.mp hrHR).1 with ⟨w, hw, _, hpath⟩
      have hrNX := (Finset.mem_sdiff.mp hrHR).2
      cases hpath with
      | refl => exact absurd (Finset.mem_inter.mp hw).1 hrNX
      | @tail b _ hp1 hbw =>
        have hEq : b = r := by
          cases hp1 with
          | refl => rfl
          | @tail d _ _ hdb =>
            have hbR := ((graphB_dir_iff b w).mp hbw.2.2).1
            have hbC := ((graphB_dir_iff_parent d b).mp hdb.2.2).1
            exact absurd hbC (fun h => graphB_root_not_child hbR h)
        rw [hEq] at hbw
        have hwEq : w = graphBChild r := ((graphB_dir_iff r w).mp hbw.2.2).2
        exact hwEq ▸ (Finset.mem_inter.mp hw).1
  -- Factor `M.q H o` via `graphB_ccomps_split`!
  have hQfact : ∀ o : ObsAssign D,
      M.q H o = M.q (X_R ∪ H_R) o * (∏ c ∈ X_Cvis, M.q {c} o) * ∏ r ∈ H_R, M.q {graphBChild r} o := by
    intro o
    rw [M.districtFactor H o, graphB_ccomps_split H, Finset.prod_union (graphB_ccomps_disj H)]
    rw [← M.districtFactor (H ∩ graphBRoots) o, hHR_eq, hHC_eq]
    rw [Finset.prod_image (fun a _ b _ h => Finset.singleton_injective h)]
    rw [← Finset.prod_filter_mul_prod_filter_not (X ∩ graphBChildren) (fun c => graphBParent c ∉ H_R)]
    simp only [not_not, hChildHid]
    rw [Finset.prod_image (fun a ha b hb hEq => graphB_child_inj (hHR_sub ha) (hHR_sub hb) hEq)]
    ring
  -- Pull `∏ c ∈ X_Cvis, M.q {c} obs` outside `sumOverSet H_R`!
  unfold sumOverSet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro o ho
  have hAg := (Finset.mem_filter.mp ho).2
  rw [hQfact o]
  have hVisEq : (∏ c ∈ X_Cvis, M.q {c} o) = ∏ c ∈ X_Cvis, M.q {c} obs := by
    apply Finset.prod_congr rfl; intro c hc
    have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp (Finset.mem_filter.mp hc).1).2
    have hpNHR : graphBParent c ∉ H_R := (Finset.mem_filter.mp hc).2
    apply hLoc {c}; intro w hw
    simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | ⟨v, hv, hdir⟩
    · exact hAg w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hMem => graphB_root_not_child (hHR_sub hMem) hcC⟩)
    · rw [hv] at hdir
      rw [((graphB_dir_iff_parent w c).mp hdir).2]
      exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpNHR⟩)
  rw [hVisEq]; ring

/-- Helper: `graphB_invChanModel` is also `IsParentLocal`! -/
private lemma graphB_invChanModel_isParentLocal {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hLoc : IsParentLocal M)
    (lam mu : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hmu0 : 0 < mu) (hmuBd : ∀ c ∈ graphBChildren, mu ≤ lam / (2 * (Fintype.card (D.Dom c) : ℝ))) :
    IsParentLocal (graphB_invChanModel M hLoc lam mu hlam0 hlam1 hmu0 hmuBd) := by
  intro P obs₁ obs₂ hAg
  dsimp only [graphB_invChanModel, graphB_invChanQ]
  congr 1
  · apply partialDepolQ_roots_indep_children M hLoc lam (P ∩ graphBRoots) Finset.inter_subset_right
    intro r hr; exact hAg r (Finset.mem_union_left _ (Finset.mem_inter.mp hr).1)
  · apply Finset.prod_congr rfl; intro c hc
    have hcP : c ∈ P := (Finset.mem_inter.mp hc).1
    have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp hc).2
    apply graphBCompKernel_local M hLoc lam mu hcC (hAg c (Finset.mem_union_left _ hcP))
    apply hAg (graphBParent c) (Finset.mem_union_right _ _)
    simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c, hcP, (graphB_dir_iff_parent (graphBParent c) c).mpr ⟨hcC, rfl⟩⟩

/-- Hidden-parent marginalized observable on `graphB`:
`graphB_F_orig M B_X S_C o = sumOverSet S_C (M.q (B_X ∪ S_C) * ∏ r ∈ S_C, M.q {graphBChild r}) o`. -/
private noncomputable def graphB_F_orig {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (B_X S_C : Finset (Fin 6)) (o : ObsAssign D) : ℝ :=
  sumOverSet S_C (fun o' => M.q (B_X ∪ S_C) o' * ∏ r ∈ S_C, M.q {graphBChild r} o') o

/-- Marginalizing `graphB_F_orig M X_R H_R` over `(X_R \ B_X) ∪ (H_R \ S_C).image graphBChild`
produces `graphB_F_orig M B_X S_C` for every `B_X ⊆ X_R` and `S_C ⊆ H_R`! -/
private lemma graphB_F_orig_marg {D : ObsDomain (Fin 6)}
    (M : CrossScopeDistrictModel graphB D) (hL : IsParentLocal M)
    {X_R H_R : Finset (Fin 6)} (hXR_sub : X_R ⊆ graphBRoots) (hHR_sub : H_R ⊆ graphBRoots)
    (hDisjXH : Disjoint X_R H_R)
    {B_X S_C : Finset (Fin 6)} (hBX : B_X ⊆ X_R) (hSC : S_C ⊆ H_R)
    (o : ObsAssign D) :
    sumOverSet ((X_R \ B_X) ∪ (H_R \ S_C).image graphBChild) (graphB_F_orig M X_R H_R) o =
      graphB_F_orig M B_X S_C o := by
  have hDisj1 : Disjoint (X_R \ B_X) ((H_R \ S_C).image graphBChild) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hvR : v ∈ graphBRoots := hXR_sub (Finset.mem_sdiff.mp hv1).1
    rcases Finset.mem_image.mp hv2 with ⟨r, hr, rfl⟩
    exact graphB_root_not_child hvR (graphB_child_mem (hHR_sub (Finset.mem_sdiff.mp hr).1))
  rw [sumOverSet_union_disjoint hDisj1]
  let C_del := (H_R \ S_C).image graphBChild
  have hInnerC : ∀ o₁ : ObsAssign D,
      sumOverSet C_del (graphB_F_orig M X_R H_R) o₁ =
      sumOverSet S_C (fun o' => M.q (X_R ∪ S_C) o' * ∏ r ∈ S_C, M.q {graphBChild r} o') o₁ := by
    intro o₁
    have hDisjCH : Disjoint C_del H_R := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      have hvR := hHR_sub hv2
      rcases Finset.mem_image.mp hv1 with ⟨r, hr, rfl⟩
      exact graphB_root_not_child hvR (graphB_child_mem (hHR_sub (Finset.mem_sdiff.mp hr).1))
    unfold graphB_F_orig
    rw [sumOverSet_comm hDisjCH]
    have hHsplit : H_R = S_C ∪ (H_R \ S_C) := (Finset.union_sdiff_of_subset hSC).symm
    have hDisjS : Disjoint S_C (H_R \ S_C) := Finset.disjoint_sdiff
    rw [hHsplit, sumOverSet_union_disjoint hDisjS]
    unfold sumOverSet
    apply Finset.sum_congr rfl; intro o₂ _
    have hSubDel : ∀ o₃ : ObsAssign D,
        sumOverSet C_del (fun o' => M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o' *
          ∏ r ∈ S_C ∪ (H_R \ S_C), M.q {graphBChild r} o') o₃ =
        M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o₃ * ∏ r ∈ S_C, M.q {graphBChild r} o₃ := by
      intro o₃
      have hProd1 : ∀ (T : Finset (Fin 6)), T ⊆ graphBRoots →
          ∀ o₀ : ObsAssign D,
            sumOverSet (T.image graphBChild) (fun o' => ∏ r ∈ T, M.q {graphBChild r} o') o₀ = 1 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ o₀; simp [sumOverSet_empty_eq]
        | @insert r T' hrNT' ihT =>
          intro hTR o₀
          have hrR := hTR (Finset.mem_insert_self r T')
          have hT'R := Finset.Subset.trans (Finset.subset_insert r T') hTR
          have hDisjT : Disjoint ({graphBChild r} : Finset (Fin 6)) (T'.image graphBChild) := by
            rw [Finset.disjoint_singleton_left, Finset.mem_image]
            rintro ⟨r', hr', hEq⟩
            exact hrNT' (graphB_child_inj (hT'R hr') hrR hEq ▸ hr')
          rw [Finset.image_insert, ← Finset.singleton_union, sumOverSet_union_disjoint hDisjT, sumOverSet_singleton_eq]
          have hStep : ∀ b : D.Dom (graphBChild r),
              sumOverSet (T'.image graphBChild) (fun o' => ∏ r' ∈ insert r T', M.q {graphBChild r'} o') (Function.update o₀ (graphBChild r) b) =
              M.q {graphBChild r} (Function.update o₀ (graphBChild r) b) *
              sumOverSet (T'.image graphBChild) (fun o' => ∏ r' ∈ T', M.q {graphBChild r'} o') (Function.update o₀ (graphBChild r) b) := by
            intro b
            unfold sumOverSet; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro o' ho'
            dsimp only
            have hAg := (Finset.mem_filter.mp ho').2
            rw [Finset.prod_insert hrNT']; congr 1
            apply hL {graphBChild r}; intro w hw
            simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases hw with rfl | ⟨v, hv, hdir⟩
            · exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_singleton_left.mp hDisjT⟩)
            · apply hAg w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hMem => ?_⟩)
              have hwR := ((graphB_dir_iff w v).mp hdir).1
              rcases Finset.mem_image.mp hMem with ⟨r', hr', rfl⟩
              exact graphB_root_not_child hwR (graphB_child_mem (hT'R hr'))
          simp_rw [hStep]
          simp_rw [ihT hT'R]
          simp only [mul_one]
          exact graphB_q_child_sum_one M (graphBChild r) o₀
      have hTerm : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ C_del) o' o₃),
          M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o' * (∏ r ∈ S_C ∪ (H_R \ S_C), M.q {graphBChild r} o') =
          (M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o₃ * ∏ r ∈ S_C, M.q {graphBChild r} o₃) *
          (∏ r ∈ H_R \ S_C, M.q {graphBChild r} o') := by
        intro o' ho'
        have hAg := (Finset.mem_filter.mp ho').2
        rw [Finset.prod_union hDisjS]
        have hQeq : M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o' = M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o₃ := by
          apply hL; intro w hw
          have hwR : w ∈ graphBRoots := by
            simp only [Finset.mem_union, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases hw with (h1 | h2 | h3) | ⟨v, hv, hdir⟩
            · exact hXR_sub h1
            · exact hHR_sub (hSC h2)
            · exact hHR_sub (Finset.mem_sdiff.mp h3).1
            · exact ((graphB_dir_iff w v).mp hdir).1
          apply hAg w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hMem => ?_⟩)
          rcases Finset.mem_image.mp hMem with ⟨r, hr, rfl⟩
          exact graphB_root_not_child hwR (graphB_child_mem (hHR_sub (Finset.mem_sdiff.mp hr).1))
        have hPeq : (∏ r ∈ S_C, M.q {graphBChild r} o') = ∏ r ∈ S_C, M.q {graphBChild r} o₃ := by
          apply Finset.prod_congr rfl; intro r hr
          have hrR := hHR_sub (hSC hr)
          apply hL {graphBChild r}; intro w hw
          simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases hw with rfl | ⟨v, hv, hdir⟩
          · apply hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => ?_⟩)
            rcases Finset.mem_image.mp hMem with ⟨r', hr', hEq⟩
            exact (Finset.mem_sdiff.mp hr').2 (graphB_child_inj (hHR_sub (Finset.mem_sdiff.mp hr').1) hrR hEq ▸ hr)
          · apply hAg w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hMem => ?_⟩)
            have hwR := ((graphB_dir_iff w v).mp hdir).1
            rcases Finset.mem_image.mp hMem with ⟨r', hr', rfl⟩
            exact graphB_root_not_child hwR (graphB_child_mem (hHR_sub (Finset.mem_sdiff.mp hr').1))
        rw [hQeq, hPeq]; ring
      unfold sumOverSet
      rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum]
      have h1 := hProd1 (H_R \ S_C) (Finset.Subset.trans Finset.sdiff_subset hHR_sub) o₃
      unfold sumOverSet at h1
      rw [h1, mul_one]
    dsimp only
    have hSubEq := Finset.sum_congr rfl (fun o₃ (_ : o₃ ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ (H_R \ S_C)) o' o₂)) => hSubDel o₃)
    unfold sumOverSet at hSubEq
    rw [hSubEq]
    have hPull : ∀ o₃ ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ (H_R \ S_C)) o' o₂),
        M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o₃ * (∏ r ∈ S_C, M.q {graphBChild r} o₃) =
        M.q (X_R ∪ (S_C ∪ (H_R \ S_C))) o₃ * (∏ r ∈ S_C, M.q {graphBChild r} o₂) := by
      intro o₃ ho₃
      have hAg := (Finset.mem_filter.mp ho₃).2
      congr 1; apply Finset.prod_congr rfl; intro r hr
      have hrR := hHR_sub (hSC hr)
      apply hL {graphBChild r}; intro w hw
      simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with rfl | ⟨v, hv, hdir⟩
      · exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => graphB_root_not_child (hHR_sub (Finset.mem_sdiff.mp hMem).1) (graphB_child_mem hrR)⟩)
      · rw [hv] at hdir
        have hwr : w = r := (((graphB_dir_iff_parent w _).mp hdir).2).trans (graphB_parent_child hrR)
        rw [hwr]
        exact hAg r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, fun hMem => (Finset.mem_sdiff.mp hMem).2 hr⟩)
    rw [Finset.sum_congr rfl hPull, ← Finset.sum_mul]
    congr 1
    have hSubU : X_R ∪ S_C ⊆ X_R ∪ (S_C ∪ (H_R \ S_C)) := by
      intro v hv; simp only [Finset.mem_union] at hv ⊢
      rcases hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
    have hSdU : (X_R ∪ (S_C ∪ (H_R \ S_C))) \ (X_R ∪ S_C) = H_R \ S_C := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2 | ⟨h3, h4⟩, hN⟩
        · exact absurd (Or.inl h1) hN
        · exact absurd (Or.inr h2) hN
        · exact ⟨h3, h4⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr (Or.inr ⟨h1, h2⟩), fun h => by
          rcases h with hX | hS
          · exact (Finset.disjoint_left.mp hDisjXH hX) h1
          · exact h2 hS⟩
    have hAncU : graphB.ancIn (X_R ∪ (S_C ∪ (H_R \ S_C))) (X_R ∪ S_C) = X_R ∪ S_C := by
      apply Finset.Subset.antisymm
      · intro v hv; rcases graphB.mem_ancIn_iff.mp hv with ⟨w, hw, _, hpath⟩
        cases hpath with
        | refl => exact (Finset.mem_inter.mp hw).1
        | @tail b _ _ hbw =>
          have hwR : w ∈ graphBRoots := by
            have := hbw.2.1; simp only [Finset.mem_union] at this
            rcases this with h1 | h2 | h3
            · exact hXR_sub h1
            · exact hHR_sub (hSC h2)
            · exact hHR_sub (Finset.mem_sdiff.mp h3).1
          have hwC := ((graphB_dir_iff_parent b w).mp hbw.2.2).1
          exact absurd hwC (fun h => graphB_root_not_child hwR h)
      · exact graphB.subset_ancIn hSubU
    have hMarg := M.ancMarginal hSubU hAncU o₂
    rw [hSdU] at hMarg; exact hMarg
  have hStep1 : sumOverSet (X_R \ B_X) (fun o₁ => sumOverSet C_del (graphB_F_orig M X_R H_R) o₁) o =
      sumOverSet (X_R \ B_X) (fun o₁ => sumOverSet S_C (fun o' => M.q (X_R ∪ S_C) o' * ∏ r ∈ S_C, M.q {graphBChild r} o') o₁) o := by
    unfold sumOverSet; exact Finset.sum_congr rfl (fun o₁ _ => hInnerC o₁)
  rw [hStep1]
  have hDisjXS : Disjoint (X_R \ B_X) S_C :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right hSC hDisjXH)
  rw [sumOverSet_comm hDisjXS]
  unfold graphB_F_orig sumOverSet
  apply Finset.sum_congr rfl; intro o₂ _
  dsimp only
  have hPull2 : ∀ o₃ ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ (X_R \ B_X)) o' o₂),
      M.q (X_R ∪ S_C) o₃ * (∏ r ∈ S_C, M.q {graphBChild r} o₃) =
      M.q (X_R ∪ S_C) o₃ * (∏ r ∈ S_C, M.q {graphBChild r} o₂) := by
    intro o₃ ho₃
    have hAg := (Finset.mem_filter.mp ho₃).2
    congr 1; apply Finset.prod_congr rfl; intro r hr
    have hrR := hHR_sub (hSC hr)
    apply hL {graphBChild r}; intro w hw
    simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | ⟨v, hv, hdir⟩
    · exact hAg _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hMem => graphB_root_not_child (hXR_sub (Finset.mem_sdiff.mp hMem).1) (graphB_child_mem hrR)⟩)
    · rw [hv] at hdir
      have hwr : w = r := (((graphB_dir_iff_parent w _).mp hdir).2).trans (graphB_parent_child hrR)
      rw [hwr]
      exact hAg r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, Finset.disjoint_right.mp hDisjXS hr⟩)
  rw [Finset.sum_congr rfl hPull2, ← Finset.sum_mul]
  congr 1
  have hSub2 : B_X ∪ S_C ⊆ X_R ∪ S_C := Finset.union_subset_union_left hBX
  have hSd2 : (X_R ∪ S_C) \ (B_X ∪ S_C) = X_R \ B_X := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h2, hN⟩
      · exact ⟨h1, fun hB => hN (Or.inl hB)⟩
      · exact absurd (Or.inr h2) hN
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl h1, fun h => by
        rcases h with hB | hS
        · exact h2 hB
        · exact (Finset.disjoint_left.mp hDisjXH h1) (hSC hS)⟩
  have hAnc2 : graphB.ancIn (X_R ∪ S_C) (B_X ∪ S_C) = B_X ∪ S_C := by
    apply Finset.Subset.antisymm
    · intro v hv; rcases graphB.mem_ancIn_iff.mp hv with ⟨w, hw, _, hpath⟩
      cases hpath with
      | refl => exact (Finset.mem_inter.mp hw).1
      | @tail b _ _ hbw =>
        have hwR : w ∈ graphBRoots := by
          have := hbw.2.1; simp only [Finset.mem_union] at this
          rcases this with h1 | h2
          · exact hXR_sub h1
          · exact hHR_sub (hSC h2)
        have hwC := ((graphB_dir_iff_parent b w).mp hbw.2.2).1
        exact absurd hwC (fun h => graphB_root_not_child hwR h)
    · exact graphB.subset_ancIn hSub2
  have hMarg := M.ancMarginal hSub2 hAnc2 o₂
  rw [hSd2] at hMarg; exact hMarg

/-- **HEADLINE THEOREM 3B-ii (`graphB_invChanModel_preserves_premises` — Universal Premise Preservation on Graph B):**
For **ANY** disjoint partial-scope premise `(X, Y)` on Graph B (`Disjoint X Y`), if two parent-local
`CrossScopeDistrictModel graphB D` models `M₁, M₂` agree on `csQuery _ X Y`, then their inverse-channel
compensated lifts `graphB_invChanModel M₁ ... lam mu` and `graphB_invChanModel M₂ ... lam mu`
**STILL AGREE** on `csQuery _ X Y`! -/
theorem graphB_invChanModel_preserves_premises {D : ObsDomain (Fin 6)}
    (M₁ M₂ : CrossScopeDistrictModel graphB D) (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (lam mu : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hmu0 : 0 < mu) (hmuBd : ∀ c ∈ graphBChildren, mu ≤ lam / (2 * (Fintype.card (D.Dom c) : ℝ)))
    {X Y : Finset (Fin 6)} (hDisj : Disjoint X Y)
    (hEq : ∀ obs : ObsAssign D, csQuery M₁ X Y obs = csQuery M₂ X Y obs) :
    ∀ obs : ObsAssign D,
      csQuery (graphB_invChanModel M₁ hLoc₁ lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs =
      csQuery (graphB_invChanModel M₂ hLoc₂ lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs := by
  let M₁' := graphB_invChanModel M₁ hLoc₁ lam mu hlam0 hlam1 hmu0 hmuBd
  let M₂' := graphB_invChanModel M₂ hLoc₂ lam mu hlam0 hlam1 hmu0 hmuBd
  have hLoc₁' : IsParentLocal M₁' := graphB_invChanModel_isParentLocal M₁ hLoc₁ lam mu hlam0 hlam1 hmu0 hmuBd
  have hLoc₂' : IsParentLocal M₂' := graphB_invChanModel_isParentLocal M₂ hLoc₂ lam mu hlam0 hlam1 hmu0 hmuBd
  let H := graphB.ancIn (Finset.univ \ Y) X
  let H_R := H \ X
  let X_R := X ∩ graphBRoots
  let X_Cvis := (X ∩ graphBChildren).filter (fun c => graphBParent c ∉ H_R)
  have hHR_sub : H_R ⊆ graphBRoots := by
    intro v hv
    have hvH := (Finset.mem_sdiff.mp hv).1; have hvNX := (Finset.mem_sdiff.mp hv).2
    rcases graphB.mem_ancIn_iff.mp hvH with ⟨w, hw, _, hpath⟩
    cases hpath with
    | refl => exact absurd (Finset.mem_inter.mp hw).1 hvNX
    | @tail b _ hp1 hbw =>
      cases hp1 with
      | refl => exact ((graphB_dir_iff v w).mp hbw.2.2).1
      | @tail d _ _ hdb =>
        have hbR := ((graphB_dir_iff b w).mp hbw.2.2).1
        have hbC := ((graphB_dir_iff_parent d b).mp hdb.2.2).1
        fin_cases b <;> simp_all [graphBRoots, graphBChildren]
  have hDisjXH : Disjoint X_R H_R := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_inter.mp hv1).1
  -- Step 1: Extract equality of every visible child kernel `M₁.q {c} = M₂.q {c}` for `c ∈ X_Cvis`!
  let F_orig := @graphB_F_orig D
  have hF_pos : ∀ (M : CrossScopeDistrictModel graphB D) (B_X S_C : Finset (Fin 6)) (o : ObsAssign D),
      0 < F_orig M B_X S_C o := by
    intro M B_X S_C o; unfold F_orig graphB_F_orig sumOverSet
    have hMem : o ∈ Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ S_C) o' o) := by
      simp [AgreeOn]
    exact Finset.sum_pos' (fun o' _ => le_of_lt (mul_pos (M.pos _ o') (Finset.prod_pos (fun r _ => M.pos _ o'))))
      ⟨o, hMem, mul_pos (M.pos _ o) (Finset.prod_pos (fun r _ => M.pos _ o))⟩
  have hVisEq : ∀ c ∈ X_Cvis, ∀ o : ObsAssign D, M₁.q {c} o = M₂.q {c} o := by
    intro c hc o
    have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp (Finset.mem_filter.mp hc).1).2
    have hSumC : ∀ (M : CrossScopeDistrictModel graphB D) (hL : IsParentLocal M),
        sumOverSet {c} (csQuery M X Y) o =
        (∏ c' ∈ X_Cvis.erase c, M.q {c'} o) * F_orig M X_R H_R o := by
      intro M hL
      rw [sumOverSet_singleton_eq]
      have hTerm : ∀ b : D.Dom c,
          csQuery M X Y (Function.update o c b) =
          M.q {c} (Function.update o c b) * ((∏ c' ∈ X_Cvis.erase c, M.q {c'} o) * F_orig M X_R H_R o) := by
        intro b
        rw [graphB_csQuery_factor M hL hDisj (Function.update o c b), ← Finset.mul_prod_erase X_Cvis _ hc]
        have hOther : (∏ c' ∈ X_Cvis.erase c, M.q {c'} (Function.update o c b)) =
            ∏ c' ∈ X_Cvis.erase c, M.q {c'} o := by
          apply Finset.prod_congr rfl; intro c' hc'
          have hc'ne : c' ≠ c := (Finset.mem_erase.mp hc').1
          have hc'C : c' ∈ graphBChildren := (Finset.mem_inter.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hc').2).1).2
          apply hL {c'}; intro w hw
          simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases hw with rfl | ⟨v, hv, hdir⟩
          · exact Function.update_of_ne hc'ne b o
          · rw [hv] at hdir
            have hwc : w ≠ c := fun h => graphB_root_not_child (h ▸ ((graphB_dir_iff w c').mp hdir).1) hcC
            exact Function.update_of_ne hwc b o
        have hF_eq : F_orig M X_R H_R (Function.update o c b) = F_orig M X_R H_R o := by
          -- `c ∉ X_R ∪ H_R` and `c ∉ H_R.image graphBChild` (since `graphBParent c ∉ H_R`!)
          have hcNHR : c ∉ H_R := fun h => by
            have := hHR_sub h; fin_cases c <;> simp_all [graphBRoots, graphBChildren]
          have hpNHR : graphBParent c ∉ H_R := (Finset.mem_filter.mp hc).2
          unfold F_orig graphB_F_orig sumOverSet
          let F1 := Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ H_R) o' (Function.update o c b))
          let F2 := Finset.univ.filter (fun o' : ObsAssign D => AgreeOn (Finset.univ \ H_R) o' o)
          let e : ↥F1 ≃ ↥F2 :=
            { toFun := fun ⟨o', ho'⟩ => ⟨Function.update o' c (o c), by
                simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and]
                intro w hw
                by_cases hwc : w = c
                · subst hwc; exact Function.update_self w (o w) o'
                · rw [Function.update_of_ne hwc]
                  have hAg := (Finset.mem_filter.mp ho').2 w hw
                  rwa [Function.update_of_ne hwc] at hAg⟩
              invFun := fun ⟨o', ho'⟩ => ⟨Function.update o' c b, by
                simp only [F1, Finset.mem_filter, Finset.mem_univ, true_and]
                intro w hw
                by_cases hwc : w = c
                · subst hwc; simp
                · rw [Function.update_of_ne hwc, Function.update_of_ne hwc]
                  exact (Finset.mem_filter.mp ho').2 w hw⟩
              left_inv := fun ⟨o', ho'⟩ => by
                ext w; by_cases hwc : w = c
                · subst hwc; simp
                  have hAg := (Finset.mem_filter.mp ho').2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hcNHR⟩)
                  simpa using hAg.symm
                · simp [Function.update_of_ne hwc]
              right_inv := fun ⟨o', ho'⟩ => by
                ext w; by_cases hwc : w = c
                · subst hwc; simp
                  have hAg := (Finset.mem_filter.mp ho').2 w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hcNHR⟩)
                  exact hAg.symm
                · simp [Function.update_of_ne hwc] }
          rw [← Finset.sum_coe_sort F1, ← Finset.sum_coe_sort F2, ← Equiv.sum_comp e.symm]
          apply Finset.sum_congr rfl; intro ⟨o', _⟩ _
          congr 1
          · apply hL (X_R ∪ H_R); intro w hw
            have hwR : w ∈ graphBRoots := by
              simp only [Finset.mem_union, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              rcases hw with (h1 | h2) | ⟨v, hv, hdir⟩
              · exact (Finset.mem_inter.mp h1).2
              · exact hHR_sub h2
              · exact ((graphB_dir_iff w v).mp hdir).1
            have hwc : w ≠ c := fun h => graphB_root_not_child (h ▸ hwR) hcC
            exact Function.update_of_ne hwc b o'
          · apply Finset.prod_congr rfl; intro r hr
            have hrR := hHR_sub hr
            have hcrne : graphBChild r ≠ c := by
              intro hEq
              have hPar := graphB_parent_child hrR
              exact hpNHR (by rw [← hEq, hPar]; exact hr)
            apply hL {graphBChild r}; intro w hw
            simp only [Finset.mem_union, Finset.mem_singleton, paSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases hw with rfl | ⟨v, hv, hdir⟩
            · exact Function.update_of_ne hcrne b o'
            · have hwc : w ≠ c := fun h => graphB_root_not_child (h ▸ ((graphB_dir_iff w v).mp hdir).1) hcC
              exact Function.update_of_ne hwc b o'
        rw [hOther]
        change (M.q {c} (Function.update o c b) * ∏ c' ∈ X_Cvis.erase c, M.q {c'} o) * F_orig M X_R H_R (Function.update o c b) = _
        rw [hF_eq]; ring
      simp_rw [hTerm, ← Finset.sum_mul, graphB_q_child_sum_one M c o, one_mul]
    have hS1 := hSumC M₁ hLoc₁
    have hS2 := hSumC M₂ hLoc₂
    have hSeq : sumOverSet {c} (csQuery M₁ X Y) o = sumOverSet {c} (csQuery M₂ X Y) o := by
      unfold sumOverSet; exact Finset.sum_congr rfl (fun o' _ => hEq o')
    have hDenPos : 0 < (∏ c' ∈ X_Cvis.erase c, M₁.q {c'} o) * F_orig M₁ X_R H_R o :=
      mul_pos (Finset.prod_pos (fun c' _ => M₁.pos _ o)) (hF_pos M₁ X_R H_R o)
    have hQ1 := graphB_csQuery_factor M₁ hLoc₁ hDisj o
    have hQ2 := graphB_csQuery_factor M₂ hLoc₂ hDisj o
    dsimp only at hQ1 hQ2
    rw [← Finset.mul_prod_erase X_Cvis _ hc] at hQ1 hQ2
    change csQuery M₁ X Y o = (M₁.q {c} o * ∏ c' ∈ X_Cvis.erase c, M₁.q {c'} o) * F_orig M₁ X_R H_R o at hQ1
    change csQuery M₂ X Y o = (M₂.q {c} o * ∏ c' ∈ X_Cvis.erase c, M₂.q {c'} o) * F_orig M₂ X_R H_R o at hQ2
    have hProdEq : M₁.q {c} o * ((∏ c' ∈ X_Cvis.erase c, M₁.q {c'} o) * F_orig M₁ X_R H_R o) =
        M₂.q {c} o * ((∏ c' ∈ X_Cvis.erase c, M₁.q {c'} o) * F_orig M₁ X_R H_R o) := by
      have hDenEq : (∏ c' ∈ X_Cvis.erase c, M₁.q {c'} o) * F_orig M₁ X_R H_R o =
          (∏ c' ∈ X_Cvis.erase c, M₂.q {c'} o) * F_orig M₂ X_R H_R o := by
        rw [← hS1, ← hS2, hSeq]
      rw [hDenEq]
      calc M₁.q {c} o * ((∏ c' ∈ X_Cvis.erase c, M₂.q {c'} o) * F_orig M₂ X_R H_R o)
          = M₁.q {c} o * ((∏ c' ∈ X_Cvis.erase c, M₁.q {c'} o) * F_orig M₁ X_R H_R o) := by rw [← hDenEq]
        _ = csQuery M₁ X Y o := by rw [hQ1]; ring
        _ = csQuery M₂ X Y o := hEq o
        _ = M₂.q {c} o * ((∏ c' ∈ X_Cvis.erase c, M₂.q {c'} o) * F_orig M₂ X_R H_R o) := by rw [hQ2]; ring
    exact mul_right_cancel₀ (ne_of_gt hDenPos) hProdEq
  -- Step 2: Dividing out `∏ c ∈ X_Cvis, M.q {c}` gives `F_orig M₁ X_R H_R o = F_orig M₂ X_R H_R o`!
  have hF_top_eq : ∀ o : ObsAssign D, F_orig M₁ X_R H_R o = F_orig M₂ X_R H_R o := by
    intro o
    have h1 := graphB_csQuery_factor M₁ hLoc₁ hDisj o
    have h2 := graphB_csQuery_factor M₂ hLoc₂ hDisj o
    change csQuery M₁ X Y o = (∏ c ∈ X_Cvis, M₁.q {c} o) * F_orig M₁ X_R H_R o at h1
    change csQuery M₂ X Y o = (∏ c ∈ X_Cvis, M₂.q {c} o) * F_orig M₂ X_R H_R o at h2
    have hVisProd : (∏ c ∈ X_Cvis, M₁.q {c} o) = ∏ c ∈ X_Cvis, M₂.q {c} o :=
      Finset.prod_congr rfl (fun c hc => hVisEq c hc o)
    have hPosVis : 0 < ∏ c ∈ X_Cvis, M₁.q {c} o := Finset.prod_pos (fun c _ => M₁.pos _ o)
    have hMul : (∏ c ∈ X_Cvis, M₁.q {c} o) * F_orig M₁ X_R H_R o =
        (∏ c ∈ X_Cvis, M₁.q {c} o) * F_orig M₂ X_R H_R o := by
      rw [← h1, hEq o, h2, ← hVisProd]
    exact mul_left_cancel₀ (ne_of_gt hPosVis) hMul
  -- Step 3: Marginalizing `F_orig M X_R H_R` over `(X_R \ B_X) ∪ (H_R \ S_C).image graphBChild` gives `F_orig M B_X S_C`!
  -- Therefore `F_orig M₁ B_X S_C o = F_orig M₂ B_X S_C o` for ALL `B_X ⊆ X_R`, `S_C ⊆ H_R`, `o`!
  have hF_all_eq : ∀ B_X ∈ X_R.powerset, ∀ S_C ∈ H_R.powerset, ∀ o : ObsAssign D,
      F_orig M₁ B_X S_C o = F_orig M₂ B_X S_C o := by
    intro B_X hBX S_C hSC o
    dsimp only [F_orig]
    rw [← graphB_F_orig_marg M₁ hLoc₁ Finset.inter_subset_right hHR_sub hDisjXH (Finset.mem_powerset.mp hBX) (Finset.mem_powerset.mp hSC) o,
        ← graphB_F_orig_marg M₂ hLoc₂ Finset.inter_subset_right hHR_sub hDisjXH (Finset.mem_powerset.mp hBX) (Finset.mem_powerset.mp hSC) o]
    unfold sumOverSet; exact Finset.sum_congr rfl (fun o' _ => hF_top_eq o')
  -- Step 4: Express `csQuery M₁' X Y obs` and `csQuery M₂' X Y obs` via `graphB_multiRoot_invChan_expand` and match term-by-term!
  have hLiftExpand : ∀ (M : CrossScopeDistrictModel graphB D) (hL : IsParentLocal M) (obs : ObsAssign D),
      csQuery (graphB_invChanModel M hL lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs =
      (∏ c ∈ X_Cvis, graphBCompKernel M lam mu c obs) *
      ∑ B_X ∈ X_R.powerset,
        (lam ^ B_X.card * (1 - lam) ^ (X_R \ B_X).card * unifWeight D (X_R \ B_X)) *
        ∑ S_C ∈ H_R.powerset,
          mu ^ S_C.card * (1 - mu) ^ (H_R \ S_C).card *
          unifWeight D ((H_R \ S_C).image graphBChild) * F_orig M B_X S_C obs := by
    intro M hL obs
    let M' := graphB_invChanModel M hL lam mu hlam0 hlam1 hmu0 hmuBd
    have hL' := graphB_invChanModel_isParentLocal M hL lam mu hlam0 hlam1 hmu0 hmuBd
    rw [graphB_csQuery_factor M' hL' hDisj obs]
    have hVis : (∏ c ∈ X_Cvis, M'.q {c} obs) = ∏ c ∈ X_Cvis, graphBCompKernel M lam mu c obs := by
      apply Finset.prod_congr rfl; intro c hc
      have hcC : c ∈ graphBChildren := (Finset.mem_inter.mp (Finset.mem_filter.mp hc).1).2
      dsimp only [M', graphB_invChanModel, graphB_invChanQ]
      have h1 : ({c} : Finset (Fin 6)) ∩ graphBRoots = ∅ := by
        ext v; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl hvR; exact graphB_root_not_child hvR hcC
      have h2 : ({c} : Finset (Fin 6)) ∩ graphBChildren = {c} :=
        Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hcC)
      rw [h1, h2, partialDepolQ_empty, one_mul, Finset.prod_singleton]
    rw [hVis]; congr 1
    -- Rewrite `M'.q (X_R ∪ H_R) o` and `M'.q {graphBChild r} o`!
    have hSubR : X_R ∪ H_R ⊆ graphBRoots := Finset.union_subset Finset.inter_subset_right hHR_sub
    have hInnerEq : ∀ o : ObsAssign D,
        M'.q (X_R ∪ H_R) o * (∏ r ∈ H_R, M'.q {graphBChild r} o) =
        ∑ B_X ∈ X_R.powerset,
          (lam ^ B_X.card * (1 - lam) ^ (X_R \ B_X).card * unifWeight D (X_R \ B_X)) *
          ((∑ B_H ∈ H_R.powerset,
            lam ^ B_H.card * (1 - lam) ^ (H_R \ B_H).card *
            unifWeight D (H_R \ B_H) * M.q (B_X ∪ B_H) o) *
           ∏ r ∈ H_R, graphBCompKernel M lam mu (graphBChild r) o) := by
      intro o
      have hQ1 : M'.q (X_R ∪ H_R) o = partialDepolQ M graphBRoots lam (X_R ∪ H_R) o := by
        dsimp only [M', graphB_invChanModel, graphB_invChanQ]
        have h1 : (X_R ∪ H_R) ∩ graphBRoots = X_R ∪ H_R := Finset.inter_eq_left.mpr hSubR
        have h2 : (X_R ∪ H_R) ∩ graphBChildren = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hv1 hv2; exact graphB_root_not_child (hSubR hv1) hv2
        rw [h1, h2, Finset.prod_empty, mul_one]
      have hQ2 : (∏ r ∈ H_R, M'.q {graphBChild r} o) =
          ∏ r ∈ H_R, graphBCompKernel M lam mu (graphBChild r) o := by
        apply Finset.prod_congr rfl; intro r hr
        have hrR := hHR_sub hr
        have hcC : graphBChild r ∈ graphBChildren := graphB_child_mem hrR
        dsimp only [M', graphB_invChanModel, graphB_invChanQ]
        have h1 : ({graphBChild r} : Finset (Fin 6)) ∩ graphBRoots = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl hvR; exact graphB_root_not_child hvR hcC
        have h2 : ({graphBChild r} : Finset (Fin 6)) ∩ graphBChildren = {graphBChild r} :=
          Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hcC)
        rw [h1, h2, partialDepolQ_empty, one_mul, Finset.prod_singleton]
      rw [hQ1, hQ2]
      -- Split `B ∈ (X_R ∪ H_R).powerset` into `B_X ∈ X_R.powerset` × `B_H ∈ H_R.powerset`!
      unfold partialDepolQ
      have hI1 : (X_R ∪ H_R) ∩ graphBRoots = X_R ∪ H_R := Finset.inter_eq_left.mpr hSubR
      have hI2 : (X_R ∪ H_R) \ graphBRoots = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hSubR
      rw [hI1, hI2]
      simp only [Finset.empty_union]
      let ePow : (↥X_R.powerset × ↥H_R.powerset) ≃ ↥(X_R ∪ H_R).powerset :=
        { toFun := fun ⟨⟨BX, hBX⟩, ⟨BH, hBH⟩⟩ =>
            ⟨BX ∪ BH, Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hBX) (Finset.mem_powerset.mp hBH))⟩
          invFun := fun ⟨B, hB⟩ =>
            (⟨B ∩ X_R, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
             ⟨B ∩ H_R, Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
          left_inv := fun ⟨⟨BX, hBX⟩, ⟨BH, hBH⟩⟩ => by
            have hBX' := Finset.mem_powerset.mp hBX; have hBH' := Finset.mem_powerset.mp hBH
            ext v
            · simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h1, h2⟩ => h1.elim id (fun h => absurd h2 (Finset.disjoint_right.mp hDisjXH (hBH' h))),
                     fun h => ⟨Or.inl h, hBX' h⟩⟩
            · simp only [Finset.mem_inter, Finset.mem_union]
              exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => absurd h2 (Finset.disjoint_left.mp hDisjXH (hBX' h))) id,
                     fun h => ⟨Or.inr h, hBH' h⟩⟩
          right_inv := fun ⟨B, hB⟩ => by
            have hB' := Finset.mem_powerset.mp hB
            ext v; simp only [Finset.mem_union, Finset.mem_inter]
            exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1),
                   fun h => (Finset.mem_union.mp (hB' h)).elim (fun h1 => Or.inl ⟨h, h1⟩) (fun h2 => Or.inr ⟨h, h2⟩)⟩ }
      rw [← Finset.sum_coe_sort (X_R ∪ H_R).powerset, ← Equiv.sum_comp ePow, Fintype.sum_prod_type]
      rw [Finset.sum_mul, ← Finset.sum_coe_sort X_R.powerset]
      apply Finset.sum_congr rfl; intro ⟨BX, hBX⟩ _
      rw [Finset.sum_mul, ← Finset.sum_coe_sort H_R.powerset, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ⟨BH, hBH⟩ _
      have hBX' := Finset.mem_powerset.mp hBX; have hBH' := Finset.mem_powerset.mp hBH
      have hDisjB : Disjoint BX BH :=
        Finset.disjoint_of_subset_left hBX' (Finset.disjoint_of_subset_right hBH' hDisjXH)
      have hDisjSd : Disjoint (X_R \ BX) (H_R \ BH) :=
        Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjXH)
      have hSdEq : (X_R ∪ H_R) \ (BX ∪ BH) = (X_R \ BX) ∪ (H_R \ BH) := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hN⟩
          · exact Or.inl ⟨h1, fun h => hN (Or.inl h)⟩
          · exact Or.inr ⟨h2, fun h => hN (Or.inr h)⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, fun h => h.elim h2 (fun h' => (Finset.disjoint_left.mp hDisjXH h1) (hBH' h'))⟩
          · exact ⟨Or.inr h1, fun h => h.elim (fun h' => (Finset.disjoint_right.mp hDisjXH h1) (hBX' h')) h2⟩
      dsimp only [ePow, Equiv.coe_fn_mk]
      rw [hSdEq, Finset.card_union_of_disjoint hDisjB, Finset.card_union_of_disjoint hDisjSd,
          unifWeight_union_disjoint D hDisjSd, pow_add, pow_add]
      ring
    have hSwap : sumOverSet H_R (fun o => M'.q (X_R ∪ H_R) o * ∏ r ∈ H_R, M'.q {graphBChild r} o) obs =
        ∑ B_X ∈ X_R.powerset,
          (lam ^ B_X.card * (1 - lam) ^ (X_R \ B_X).card * unifWeight D (X_R \ B_X)) *
          sumOverSet H_R (fun o =>
            (∑ B_H ∈ H_R.powerset,
              lam ^ B_H.card * (1 - lam) ^ (H_R \ B_H).card *
              unifWeight D (H_R \ B_H) * M.q (B_X ∪ B_H) o) *
            ∏ r ∈ H_R, graphBCompKernel M lam mu (graphBChild r) o) obs := by
      unfold sumOverSet
      simp_rw [hInnerEq]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro B_X _
      rw [← Finset.mul_sum]
    rw [hSwap]
    apply Finset.sum_congr rfl; intro B_X hBX
    congr 1
    exact graphB_multiRoot_invChan_expand M hL (ne_of_gt hlam0) mu H_R hHR_sub B_X
      (Finset.Subset.trans (Finset.mem_powerset.mp hBX) Finset.inter_subset_right)
      (Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hBX) hDisjXH) obs
  intro obs
  rw [hLiftExpand M₁ hLoc₁ obs, hLiftExpand M₂ hLoc₂ obs]
  congr 1
  · apply Finset.prod_congr rfl; intro c hc
    have hcEq := hVisEq c hc
    unfold graphBCompKernel graphBAvgK
    rw [hcEq obs]
    congr 3; congr 1; congr 1; apply Finset.sum_congr rfl; intro a _; exact hcEq _
  · apply Finset.sum_congr rfl; intro B_X hBX
    congr 1; apply Finset.sum_congr rfl; intro S_C hSC
    rw [hF_all_eq B_X hBX S_C hSC obs]

/-- **HEADLINE THEOREM 3B-iii (`graphB_invChanModel_exists_small_sep` — Arbitrarily Close to Uniform Target Separation on Graph B):**
If `csQuery M₁ X Y obs ≠ csQuery M₂ X Y obs`, then for **EVERY** `δ > 0`, there exist
`λ ∈ (0, min δ 1)` and `μ` (`0 < μ ≤ λ / (2 d_c)` for all `c ∈ {3, 4, 5}`, with `μ / λ < δ`, so
BOTH the triangle roots AND all three child kernels lie arbitrarily close to uniform!) such that
`graphB_invChanModel M₁ ... lam mu` and `graphB_invChanModel M₂ ... lam mu` STILL disagree on
`csQuery _ X Y obs`! (Pure 1D polynomial root finiteness applied twice, zero `Analysis` imports!) -/
theorem graphB_invChanModel_exists_small_sep {D : ObsDomain (Fin 6)}
    (M₁ M₂ : CrossScopeDistrictModel graphB D) (hLoc₁ : IsParentLocal M₁) (hLoc₂ : IsParentLocal M₂)
    (X Y : Finset (Fin 6)) (obs : ObsAssign D)
    (hNeq : csQuery M₁ X Y obs ≠ csQuery M₂ X Y obs)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (lam mu : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
      (hmu0 : 0 < mu) (hmuBd : ∀ c ∈ graphBChildren, mu ≤ lam / (2 * (Fintype.card (D.Dom c) : ℝ))),
      lam < δ ∧ mu / lam < δ ∧
      csQuery (graphB_invChanModel M₁ hLoc₁ lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs ≠
      csQuery (graphB_invChanModel M₂ hLoc₂ lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs := by
  let S : Finset (Fin 6) := Finset.univ \ Y
  let S_R : Finset (Fin 6) := S ∩ graphBRoots
  let S_C : Finset (Fin 6) := S ∩ graphBChildren
  let F : Finset (ObsAssign D) := Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ (S \ X)) o obs)
  -- Helper: given any nonzero `P : Polynomial ℝ` and `m > 0`, find `t ∈ (0, m)` with `P.eval t ≠ 0`!
  have hNonRoot : ∀ (P : Polynomial ℝ) (m : ℝ), P ≠ 0 → 0 < m → ∃ t : ℝ, 0 < t ∧ t < m ∧ Polynomial.eval t P ≠ 0 := by
    intro P m hPnz hm
    let f : ℕ → ℝ := fun k => m / ((k : ℝ) + 2)
    have hfInj : Function.Injective f := by
      intro a b hab; dsimp only [f] at hab
      have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
      have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
      have h1 : m * ((b : ℝ) + 2) = m * ((a : ℝ) + 2) := (div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)).mp hab
      have h2 : (b : ℝ) + 2 = (a : ℝ) + 2 := mul_left_cancel₀ (ne_of_gt hm) h1
      exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
    have hEx : ∃ k : ℕ, f k ∉ P.roots.toFinset := by
      by_contra hall; push Not at hall
      have hInf : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hfInj
      have hSub : Set.range f ⊆ (P.roots.toFinset : Set ℝ) := by rintro _ ⟨k, rfl⟩; exact hall k
      exact hInf (Set.Finite.subset (Finset.finite_toSet _) hSub)
    rcases hEx with ⟨k, hk⟩
    have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    refine ⟨f k, div_pos hm hkpos, by dsimp only [f]; rw [div_lt_iff₀ hkpos]; nlinarith, fun h0 => hk ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPnz]; exact h0
  -- Step 1: Fix `lam = 1` and vary `alpha` in `P1 : Polynomial ℝ`:
  let compAt1 (M : CrossScopeDistrictModel graphB D) (c : Fin 6) (o : ObsAssign D) : Polynomial ℝ :=
    (1 - Polynomial.X) * Polynomial.C (1 / (Fintype.card (D.Dom c) : ℝ)) + Polynomial.X * Polynomial.C (M.q {c} o)
  let P1 : Polynomial ℝ :=
    ∑ o ∈ F,
      (Polynomial.C (M₁.q S_R o) * ∏ c ∈ S_C, compAt1 M₁ c o -
       Polynomial.C (M₂.q S_R o) * ∏ c ∈ S_C, compAt1 M₂ c o)
  have hS_factor : ∀ (M : CrossScopeDistrictModel graphB D) (o : ObsAssign D),
      M.q S o = M.q S_R o * ∏ c ∈ S_C, M.q {c} o := by
    intro M o
    rw [M.districtFactor S o, graphB_ccomps_split S, Finset.prod_union (graphB_ccomps_disj S),
        ← M.districtFactor S_R o, Finset.prod_image (fun a _ b _ h => Finset.singleton_injective h)]
  have hP1_at1 : Polynomial.eval 1 P1 = csQuery M₁ X Y obs - csQuery M₂ X Y obs := by
    dsimp only [P1, csQuery, sumOverSet]
    rw [← Polynomial.coe_evalRingHom, map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro o _
    rw [map_sub, map_mul, map_mul, map_prod, map_prod]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, compAt1, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      sub_self, zero_mul, zero_add, one_mul]
    rw [← hS_factor M₁ o, ← hS_factor M₂ o]
  have hP1_nz : P1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP1_at1
    exact hNeq (sub_eq_zero.mp hP1_at1.symm)
  -- Pick `mAlpha > 0` small enough that `alpha < δ` AND `alpha ≤ 1 / (2 * card (D.Dom c))` for all `c ∈ graphBChildren`!
  let maxCard : ℝ := max (Fintype.card (D.Dom 3) : ℝ)
    (max (Fintype.card (D.Dom 4) : ℝ) (Fintype.card (D.Dom 5) : ℝ))
  have hMaxPos : 0 < maxCard := by
    have h3 : (0 : ℝ) < (Fintype.card (D.Dom 3) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact lt_of_lt_of_le h3 (le_max_left _ _)
  let mAlpha : ℝ := min δ (1 / (2 * maxCard))
  have hmAlpha : 0 < mAlpha := lt_min hδ (by positivity)
  rcases hNonRoot P1 mAlpha hP1_nz hmAlpha with ⟨alpha, hAlphaPos, hAlphaLt, hP1Alpha⟩
  -- Step 2: Fix `alpha` and vary `lam` in `P2 : Polynomial ℝ` (with `mu = alpha * lam`, so `mu / lam = alpha`)!
  let depolPoly (M : CrossScopeDistrictModel graphB D) (o : ObsAssign D) : Polynomial ℝ :=
    ∑ B ∈ S_R.powerset,
      Polynomial.C (unifWeight D (S_R \ B) * M.q B o) * Polynomial.X ^ B.card * (1 - Polynomial.X) ^ (S_R \ B).card
  let compPoly (M : CrossScopeDistrictModel graphB D) (c : Fin 6) (o : ObsAssign D) : Polynomial ℝ :=
    (1 - Polynomial.C alpha * Polynomial.X) * Polynomial.C (1 / (Fintype.card (D.Dom c) : ℝ)) +
      Polynomial.C alpha * (Polynomial.C (M.q {c} o) - (1 - Polynomial.X) * Polynomial.C (graphBAvgK M c o))
  let P2 : Polynomial ℝ :=
    ∑ o ∈ F,
      (depolPoly M₁ o * ∏ c ∈ S_C, compPoly M₁ c o -
       depolPoly M₂ o * ∏ c ∈ S_C, compPoly M₂ c o)
  have hDepolEval : ∀ (M : CrossScopeDistrictModel graphB D) (lam : ℝ) (o : ObsAssign D),
      Polynomial.eval lam (depolPoly M o) = partialDepolQ M graphBRoots lam S_R o := by
    intro M lam o
    dsimp only [depolPoly, partialDepolQ]
    have hI1 : S_R ∩ graphBRoots = S_R := Finset.inter_eq_left.mpr Finset.inter_subset_right
    have hI2 : S_R \ graphBRoots = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.inter_subset_right
    rw [hI1, hI2, ← Polynomial.coe_evalRingHom, map_sum]
    apply Finset.sum_congr rfl; intro B _
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Finset.empty_union]
    ring
  have hCompEval : ∀ (M : CrossScopeDistrictModel graphB D) (lam : ℝ) (hlam : lam ≠ 0) (c : Fin 6) (o : ObsAssign D),
      Polynomial.eval lam (compPoly M c o) = graphBCompKernel M lam (alpha * lam) c o := by
    intro M lam hlam c o
    dsimp only [compPoly, graphBCompKernel]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_div_cancel_right₀ alpha hlam]
  have hP2_at1 : Polynomial.eval 1 P2 = Polynomial.eval alpha P1 := by
    dsimp only [P2, P1]
    rw [← Polynomial.coe_evalRingHom, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
    apply Finset.sum_congr rfl; intro o _
    rw [map_sub, map_mul, map_mul, map_prod, map_prod, map_sub, map_mul, map_mul, map_prod, map_prod]
    simp only [Polynomial.coe_evalRingHom, hDepolEval, partialDepolQ_one, Polynomial.eval_C]
    have hCE : ∀ (M : CrossScopeDistrictModel graphB D) (c : Fin 6),
        Polynomial.eval 1 (compPoly M c o) = Polynomial.eval alpha (compAt1 M c o) := by
      intro M c; dsimp only [compPoly, compAt1]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
        Polynomial.eval_C, Polynomial.eval_X, mul_one, sub_self, zero_mul, sub_zero]
    simp_rw [hCE]
  have hP2_nz : P2 ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP2_at1
    exact hP1Alpha hP2_at1.symm
  let mLam : ℝ := min δ 1
  have hmLam : 0 < mLam := lt_min hδ (by norm_num)
  rcases hNonRoot P2 mLam hP2_nz hmLam with ⟨lam, hlam0, hlamLt, hP2Lam⟩
  have hlam1 : lam ≤ 1 := le_trans (le_of_lt hlamLt) (min_le_right δ 1)
  have hlamδ : lam < δ := lt_of_lt_of_le hlamLt (min_le_left δ 1)
  have hAlphaδ : alpha < δ := lt_of_lt_of_le hAlphaLt (min_le_left δ _)
  have hAlphaMax : alpha ≤ 1 / (2 * maxCard) := le_trans (le_of_lt hAlphaLt) (min_le_right δ _)
  let mu : ℝ := alpha * lam
  have hmu0 : 0 < mu := mul_pos hAlphaPos hlam0
  have hmuBd : ∀ c ∈ graphBChildren, mu ≤ lam / (2 * (Fintype.card (D.Dom c) : ℝ)) := by
    intro c hc
    have hdc : (0 : ℝ) < (Fintype.card (D.Dom c) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hLeMax : (Fintype.card (D.Dom c) : ℝ) ≤ maxCard := by
      dsimp only [maxCard]
      fin_cases c
      · simp [graphBChildren] at hc
      · simp [graphBChildren] at hc
      · simp [graphBChildren] at hc
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : 1 / (2 * maxCard) ≤ 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : alpha ≤ 1 / (2 * (Fintype.card (D.Dom c) : ℝ)) := le_trans hAlphaMax h1
    dsimp only [mu]
    have hEq : (1 / (2 * (Fintype.card (D.Dom c) : ℝ))) * lam = lam / (2 * (Fintype.card (D.Dom c) : ℝ)) := by ring
    rw [← hEq]
    exact mul_le_mul_of_nonneg_right h2 (le_of_lt hlam0)
  refine ⟨lam, mu, hlam0, hlam1, hmu0, hmuBd, hlamδ, by dsimp only [mu]; rw [mul_div_cancel_right₀ alpha (ne_of_gt hlam0)]; exact hAlphaδ, ?_⟩
  intro hEq
  apply hP2Lam
  dsimp only [P2]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  have hEv : (∑ o ∈ F,
      Polynomial.evalRingHom lam (depolPoly M₁ o * ∏ c ∈ S_C, compPoly M₁ c o -
        depolPoly M₂ o * ∏ c ∈ S_C, compPoly M₂ c o)) =
      csQuery (graphB_invChanModel M₁ hLoc₁ lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs -
      csQuery (graphB_invChanModel M₂ hLoc₂ lam mu hlam0 hlam1 hmu0 hmuBd) X Y obs := by
    dsimp only [csQuery, sumOverSet, graphB_invChanModel, graphB_invChanQ]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro o _
    rw [map_sub, map_mul, map_mul, map_prod, map_prod]
    simp only [Polynomial.coe_evalRingHom, hDepolEval]
    have hC1 : ∀ c : Fin 6, Polynomial.eval lam (compPoly M₁ c o) = graphBCompKernel M₁ lam mu c o :=
      fun c => hCompEval M₁ lam (ne_of_gt hlam0) c o
    have hC2 : ∀ c : Fin 6, Polynomial.eval lam (compPoly M₂ c o) = graphBCompKernel M₂ lam mu c o :=
      fun c => hCompEval M₂ lam (ne_of_gt hlam0) c o
    simp_rw [hC1, hC2]
    rfl
  rw [hEv, hEq, sub_self]

end ProtectedTriangleGraphB

/-! ==========================================================================
## Part 4 — Spectral Support Lower Bound for Coupled Figure-Eight Growth
========================================================================== -/

section SpectralSupportLowerBound

/-- General finite-product spectral support lower bound:
any nonzero real array `f : (∀ i : Fin m, α i) → ℝ` whose coordinate fiber sums all vanish
has support cardinality at least `2 ^ m`! -/
theorem prod_zeroLineSums_card_ge_two_pow :
    ∀ (m : ℕ) (α : Fin m → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (f : (∀ i : Fin m, α i) → ℝ),
      (∃ x, f x ≠ 0) →
      (∀ (i : Fin m) (x : ∀ j : Fin m, α j), ∑ a : α i, f (Function.update x i a) = 0) →
      2 ^ m ≤ (Finset.univ.filter (fun x => f x ≠ 0)).card
  | 0, α, _, _, f, ⟨x₀, hx₀⟩, _ => by
    have hPos : 0 < (Finset.univ.filter (fun x => f x ≠ 0)).card :=
      Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
    simpa using hPos
  | m + 1, α, _, _, f, ⟨x₀, hx₀⟩, hZero => by
    -- Coordinate `0` line sum at `x₀` is `0`, yet `f (update x₀ 0 (x₀ 0)) = f x₀ ≠ 0`,
    -- so there exists `a₁ ≠ x₀ 0` with `f (update x₀ 0 a₁) ≠ 0`!
    have hExA1 : ∃ a₁ : α 0, a₁ ≠ x₀ 0 ∧ f (Function.update x₀ 0 a₁) ≠ 0 := by
      by_contra hNo; push Not at hNo
      have hLine := hZero 0 x₀
      rw [Finset.sum_eq_single (x₀ 0)] at hLine
      · rw [Function.update_eq_self] at hLine; exact hx₀ hLine
      · intro a _ hne; exact hNo a hne
      · intro hM; exact absurd (Finset.mem_univ _) hM
    rcases hExA1 with ⟨a₁, ha1_ne, ha1_nz⟩
    -- Define the `m`-dimensional slices `slice a y := f (Fin.cons a y)`!
    let α' : Fin m → Type := fun j => α j.succ
    let slice (a : α 0) : (∀ j : Fin m, α' j) → ℝ := fun y => f (Fin.cons a y)
    have hSliceZero : ∀ (a : α 0) (j : Fin m) (y : ∀ k : Fin m, α' k),
        ∑ b : α' j, slice a (Function.update y j b) = 0 := by
      intro a j y
      have hUpd : ∀ b : α' j,
          Fin.cons a (Function.update y j b) = Function.update (Fin.cons a y) j.succ b := by
        intro b; funext k
        refine Fin.cases ?_ ?_ k
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro k'
          by_cases hkj : k' = j
          · subst hkj; simp
          · have hne : k'.succ ≠ j.succ := fun h => hkj (Fin.succ_injective _ h)
            simp [Function.update_of_ne hkj, Function.update_of_ne hne]
      dsimp only [slice]
      simp_rw [hUpd]
      exact hZero j.succ (Fin.cons a y)
    have hCons0 : Fin.cons (x₀ 0) (Fin.tail x₀) = x₀ := Fin.cons_self_tail x₀
    have hCons1 : Fin.cons a₁ (Fin.tail x₀) = Function.update x₀ 0 a₁ := by
      funext k; refine Fin.cases ?_ ?_ k <;> simp [Fin.tail]
    have hS0 : 2 ^ m ≤ (Finset.univ.filter (fun y => slice (x₀ 0) y ≠ 0)).card :=
      prod_zeroLineSums_card_ge_two_pow m α' (slice (x₀ 0))
        ⟨Fin.tail x₀, by dsimp only [slice]; rw [hCons0]; exact hx₀⟩ (hSliceZero (x₀ 0))
    have hS1 : 2 ^ m ≤ (Finset.univ.filter (fun y => slice a₁ y ≠ 0)).card :=
      prod_zeroLineSums_card_ge_two_pow m α' (slice a₁)
        ⟨Fin.tail x₀, by dsimp only [slice]; rw [hCons1]; exact ha1_nz⟩ (hSliceZero a₁)
    let emb (a : α 0) : (∀ j : Fin m, α' j) ↪ (∀ i : Fin (m + 1), α i) :=
      ⟨Fin.cons a, fun y₁ y₂ h => by
        funext j
        have := congrFun h j.succ
        simpa using this⟩
    let A0 := (Finset.univ.filter (fun y => slice (x₀ 0) y ≠ 0)).map (emb (x₀ 0))
    let A1 := (Finset.univ.filter (fun y => slice a₁ y ≠ 0)).map (emb a₁)
    have hDisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      rcases Finset.mem_map.mp hx0 with ⟨y0, _, rfl⟩
      rcases Finset.mem_map.mp hx1 with ⟨y1, _, hEq⟩
      have h0 := congrFun hEq 0
      simp only [emb] at h0
      exact ha1_ne h0
    have hSub : A0 ∪ A1 ⊆ Finset.univ.filter (fun x => f x ≠ 0) := by
      intro x hx
      simp only [Finset.mem_union, A0, A1, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;> exact hy
    have hCard := Finset.card_le_card hSub
    rw [Finset.card_union_of_disjoint hDisj, Finset.card_map, Finset.card_map] at hCard
    calc 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      _ ≤ (Finset.univ.filter (fun y => slice (x₀ 0) y ≠ 0)).card +
          (Finset.univ.filter (fun y => slice a₁ y ≠ 0)).card := Nat.add_le_add hS0 hS1
      _ ≤ (Finset.univ.filter (fun x => f x ≠ 0)).card := hCard

/-- **HEADLINE THEOREM 4A (`prod_zmod_zeroLineSums_card_ge_two_pow` — Prime-Power Spectral Support Lower Bound):**
For any `m : ℕ` and moduli `p : Fin m → ℕ` (`∀ i, 2 ≤ p i`), any nonzero real function
`f : (∀ i : Fin m, ZMod (p i)) → ℝ` whose coordinate fiber sums all vanish has support size `≥ 2 ^ m`! -/
theorem prod_zmod_zeroLineSums_card_ge_two_pow (m : ℕ) (p : Fin m → ℕ) [∀ i, NeZero (p i)]
    (f : (∀ i : Fin m, ZMod (p i)) → ℝ)
    (hNz : ∃ x, f x ≠ 0)
    (hZero : ∀ (i : Fin m) (x : ∀ j : Fin m, ZMod (p j)),
      ∑ a : ZMod (p i), f (Function.update x i a) = 0) :
    2 ^ m ≤ (Finset.univ.filter (fun x => f x ≠ 0)).card :=
  prod_zeroLineSums_card_ge_two_pow m (fun i => ZMod (p i)) f hNz hZero

/-- **HEADLINE THEOREM 4B (`two_spectra_dim_ge_two_pow_pred` — `2^{m - 1}` Lobe-Dimension Lower Bound Engine):**
If two real spectra `s₁, s₂` on `∏_{i : Fin m} ZMod (p i)` (`[∀ i, NeZero (p i)]`) each have support size
at most `d`, and their difference `s₁ - s₂` is nonzero with all coordinate fiber sums vanishing, then
`2 ^ (m - 1) ≤ d`! This is the exact combinatorial engine behind the `2^{Ω(√(n / log n))}`
coupled-figure-eight dimension lower bound on BOTH lobes simultaneously. -/
theorem two_spectra_dim_ge_two_pow_pred (m : ℕ) (p : Fin m → ℕ) [∀ i, NeZero (p i)] (d : ℕ)
    (s₁ s₂ : (∀ i : Fin m, ZMod (p i)) → ℝ)
    (hNz : ∃ x, s₁ x - s₂ x ≠ 0)
    (hZero : ∀ (i : Fin m) (x : ∀ j : Fin m, ZMod (p j)),
      ∑ a : ZMod (p i), (s₁ (Function.update x i a) - s₂ (Function.update x i a)) = 0)
    (hSupp₁ : (Finset.univ.filter (fun x => s₁ x ≠ 0)).card ≤ d)
    (hSupp₂ : (Finset.univ.filter (fun x => s₂ x ≠ 0)).card ≤ d) :
    2 ^ (m - 1) ≤ d := by
  have hLB := prod_zmod_zeroLineSums_card_ge_two_pow m p (fun x => s₁ x - s₂ x) hNz hZero
  have hSub : Finset.univ.filter (fun x => s₁ x - s₂ x ≠ 0) ⊆
      Finset.univ.filter (fun x => s₁ x ≠ 0) ∪ Finset.univ.filter (fun x => s₂ x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_contra hBoth; push Not at hBoth
    exact hx (by rw [hBoth.1, hBoth.2, sub_self])
  have hUB : (Finset.univ.filter (fun x => s₁ x - s₂ x ≠ 0)).card ≤ d + d :=
    le_trans (Finset.card_le_card hSub) (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hSupp₁ hSupp₂))
  have hPow : 2 ^ m ≤ 2 * d := by omega
  cases m with
  | zero =>
    have hd : 1 ≤ d := by omega
    simpa using hd
  | succ m' =>
    have h2 : 2 * 2 ^ m' ≤ 2 * d := by
      calc 2 * 2 ^ m' = 2 ^ (m' + 1) := by ring
        _ ≤ 2 * d := hPow
    simpa using Nat.le_of_mul_le_mul_left h2 (by norm_num)

end SpectralSupportLowerBound

end Causality.TCSwitchObstructionAndProtectedTriangle