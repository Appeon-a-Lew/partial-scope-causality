import Causality.TCDiamondComplete

/-!
# Halmos Wire-Stack Collapse, Phase-Compression Automaton, and Unbounded Round Complexity (`TCOpSwapCollapse`)

Settles the arbitrary-depth / multi-round `OpSwap` decidability and round-complexity frontier on
`diamondGraph k` in four parts:

## Part 1: Arbitrary-Depth Halmos Wire-Stack Calculus (`OpWordStep`) & Exact Collapse Theorem
Generalizes depth-1 `OpKind` (`TCDiamondComplete`) to arbitrary-length alternating
generalized-inverse words `(L_i R_i)^n`, `(R_i L_i)^n`, `(L_i R_i)^n L_i`, `(R_i L_i)^n R_i` on
each wire `i : Fin k`:
- **`opWord_signedTensor_eq`**: unconditional soundness of arbitrary-depth Halmos words over ALL
  finite dimensions and ALL unconstrained signed real tensors.
- **`opWord_reachable_iff_opSwap_reachable`**: exact bisimulation/simulation collapsing arbitrary-depth
  Halmos wire-stack derivations 100% to depth-1 `OpSwapStep ℱ`.
- **`opSwap_reachable_decidable` & `opWord_reachable_decidable`**: finite-state decidability of
  arbitrary-depth disjoint-singleton `OpSwap` on `diamondGraph k` for EVERY `k` and EVERY `ℱ`.

## Part 2: Exact Phase-Compression Abstraction (`phiNet`, `countA`, `countB`) & Global `gcd` Obstruction
- Defines `wireWeight`, `countA`, `countB`, and `phiNet` on `OpState k` and proves exact step laws
  under all 11 constructors of `OpSwapStep ℱ` (for arbitrary, even asymmetric `ℱ`).
- **`opSwap_gcd_dvd_one`**: if `g ∣ (|S| - 1)` for every `S ∈ ℱ`, then `OpSwap` reachability
  forces `g ∣ 1` (valid for arbitrary round counts).

## Part 3: Unbounded Round-Complexity Lower Bound (`OpSwapLe`) via the Lyapunov Potential `Q = P + tag`
- Defines `OpSwapLe ℱ r st₁ st₂` (`OpSwap` derivations using at most `r` `swapK` transitions) and
  proves `opSwap_iff_exists_opSwapLe`.
- Constructs the exact Lyapunov potential `lyapQ t st := lyapP t (phiNet st) + lyapTag t st` on
  `diamondGraph (5 * t + 1)` (`t ≥ 3`) for ANY family `ℱ` with set sizes in `{1, 3t + 2, 4t + 2}`:
  - Non-increasing on every non-`swapK` step (`lyapQ_noninc_nonK`),
  - Increases by at most `+1` on every `swapK` step (`lyapQ_step_K`),
  - `lyapQ t start = 1`, `lyapQ t goal = 3 * t`.
- **`opSwap_round_lower_bound`**: EVERY `OpSwap` derivation on `(5t + 1, {1, 3t + 2, 4t + 2})`
  requires at least `3 * t - 1` `swapK` transitions!

## Part 4: Exact `(6t - 3)`-`swapK` Upper Bound & No Constant-Round Cutoff Theorem
- Proves exact symmetric lifting `phaseStep_lift_to_opSwap` from the 3-variable Phase-Compression
  Automaton `(sK, P, φ)` to `OpSwapStep (symFamily k m₁ m₂)` via in-place `[0, B)` / `[k - A, k)`
  canonical states.
- Constructs the explicit `(6t - 3)`-`swapK` `+1`-pumping derivation for ALL `t ≥ 3`, proving:
  - **`opSwap_family_reachable`** & **`opSwap_family_PGIdentifiable`** for ALL `t ≥ 3`,
  - **`opSwap_no_constant_round_cutoff`**: for EVERY constant bound `R : ℕ`, there exists `(k, ℱ)`
    that CANNOT be derived by `OpSwap` in `≤ R` `swapK` transitions, yet IS `OpSwap`-derivable
    and `PGIdentifiable` over all finite domains!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCOpSwapCollapse

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFactorSwapProj
open TCCyclicLRProj TCFourierObstruction TCGroupGaugeObstruction TCDiamondFrontier
open TCDiamondComplete

set_option linter.unusedSectionVars false

/-- Canonical `OpSwap` start state on `diamondGraph k`. -/
def opStart (k : ℕ) : OpState k :=
  ⟨false, false, fun _ => false, fun _ => .free⟩

/-- Canonical `OpSwap` goal state on `diamondGraph k`. -/
def opGoal (k : ℕ) : OpState k :=
  ⟨true, true, fun _ => true, fun _ => .free⟩

/-! ### Part 1: Arbitrary-Depth Halmos Wire-Stack Calculus (`OpWordStep`) & Exact Collapse -/

section HalmosWireStack

/-- Atomic generalized-inverse wire operators on branch `i`. -/
inductive WordAtom : Type where
  | P -- `G₁_i B₁_i` (base 1, top 1)
  | Q -- `G₂_i B₂_i` (base 2, top 2)
  | L -- `G₁_i B₂_i` (base 1, top 2)
  | R -- `G₂_i B₁_i` (base 2, top 1)
  deriving DecidableEq, Repr

/-- Left (base) model index of a `WordAtom`: `false` for `G₁`, `true` for `G₂`. -/
def atomBase : WordAtom → Bool
  | .P => false
  | .L => false
  | .Q => true
  | .R => true

/-- Right (top) model index of a `WordAtom`: `false` for `B₁`, `true` for `B₂`. -/
def atomTop : WordAtom → Bool
  | .P => false
  | .R => false
  | .Q => true
  | .L => true

/-- State of the arbitrary-depth Halmos wire-stack calculus on `diamondGraph k`. -/
structure OpWordState (k : ℕ) where
  sK : Bool
  sW : Bool
  mask : Fin k → Bool
  word : Fin k → List WordAtom

/-- Canonical `OpWord` start state. -/
def wordStart (k : ℕ) : OpWordState k :=
  ⟨false, false, fun _ => false, fun _ => []⟩

/-- Canonical `OpWord` goal state. -/
def wordGoal (k : ℕ) : OpWordState k :=
  ⟨true, true, fun _ => true, fun _ => []⟩

/-- Single-step relation of the arbitrary-depth Halmos wire-stack calculus on `diamondGraph k`.
Allows pushing/popping projectors `P, Q` at arbitrary word depth (generating `(L_i R_i)^n`,
`(R_i L_i)^n`, `(L_i R_i)^n L_i`, `(R_i L_i)^n R_i` on every wire `i`) and swapping the rightmost
atom via singleton premises `{i₀} ∈ ℱ`. -/
inductive OpWordStep {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    OpWordState k → OpWordState k → Prop where
  | swapK12 (sW : Bool) (word : Fin k → List WordAtom) :
      OpWordStep ℱ ⟨false, sW, fun _ => false, word⟩ ⟨true, sW, fun _ => true, word⟩
  | swapK21 (sW : Bool) (word : Fin k → List WordAtom) :
      OpWordStep ℱ ⟨true, sW, fun _ => true, word⟩ ⟨false, sW, fun _ => false, word⟩
  | swapSet (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (S : Finset (Fin k)) (hS : S ∈ ℱ)
      (hmask : ∀ i ∈ S, mask i = sW) (hword : ∀ i ∈ S, word i = []) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, word⟩
  | insBase1 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (hm : mask i₀ = false) (hw : word i₀ = []) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ [.P]⟩
  | remBase1 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (hm : mask i₀ = false) (hw : word i₀ = [.P]) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ []⟩
  | insBase2 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (hm : mask i₀ = true) (hw : word i₀ = []) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ [.Q]⟩
  | remBase2 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (hm : mask i₀ = true) (hw : word i₀ = [.Q]) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ []⟩
  | pushProj1 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom) (a : WordAtom)
      (ha : atomTop a = false) (hw : word i₀ = w ++ [a]) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ (w ++ [a, .P])⟩
  | popProj1 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom) (a : WordAtom)
      (ha : atomTop a = false) (hw : word i₀ = w ++ [a, .P]) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ (w ++ [a])⟩
  | pushProj2 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom) (a : WordAtom)
      (ha : atomTop a = true) (hw : word i₀ = w ++ [a]) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ (w ++ [a, .Q])⟩
  | popProj2 (sK sW : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom) (a : WordAtom)
      (ha : atomTop a = true) (hw : word i₀ = w ++ [a, .Q]) :
      OpWordStep ℱ ⟨sK, sW, mask, word⟩
        ⟨sK, sW, mask, Function.update word i₀ (w ++ [a])⟩
  | swapTopP1L (sK : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom)
      (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (hw : word i₀ = w ++ [.P]) :
      OpWordStep ℱ ⟨sK, false, mask, word⟩
        ⟨sK, true, mask, Function.update word i₀ (w ++ [.L])⟩
  | swapTopLP1 (sK : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom)
      (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (hw : word i₀ = w ++ [.L]) :
      OpWordStep ℱ ⟨sK, true, mask, word⟩
        ⟨sK, false, mask, Function.update word i₀ (w ++ [.P])⟩
  | swapTopQ2R (sK : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom)
      (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (hw : word i₀ = w ++ [.Q]) :
      OpWordStep ℱ ⟨sK, true, mask, word⟩
        ⟨sK, false, mask, Function.update word i₀ (w ++ [.R])⟩
  | swapTopRQ2 (sK : Bool) (mask : Fin k → Bool) (word : Fin k → List WordAtom)
      (i₀ : Fin k) (w : List WordAtom)
      (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (hw : word i₀ = w ++ [.R]) :
      OpWordStep ℱ ⟨sK, false, mask, word⟩
        ⟨sK, true, mask, Function.update word i₀ (w ++ [.Q])⟩

/-- Collapse projection of an arbitrary-depth Halmos word to a depth-1 `OpKind` via its
`(base, top)` endpoints. -/
def projWord : List WordAtom → OpKind
  | [] => .free
  | a :: ws =>
    match atomBase a, atomTop (ws.getLastD a) with
    | false, false => .proj1
    | false, true  => .leftFact
    | true,  true  => .proj2
    | true,  false => .rightFact

/-- Collapse projection of an `OpWordState` to an `OpState`. -/
def projWordState {k : ℕ} (st : OpWordState k) : OpState k :=
  ⟨st.sK, st.sW, st.mask, fun i => projWord (st.word i)⟩

/-- Embed a depth-1 `OpKind` as a length-`≤ 1` `WordAtom` list. -/
def embedOpKind : OpKind → List WordAtom
  | .free      => []
  | .proj1     => [.P]
  | .proj2     => [.Q]
  | .leftFact  => [.L]
  | .rightFact => [.R]

/-- Embed an `OpState` into `OpWordState`. -/
def embedOpState {k : ℕ} (st : OpState k) : OpWordState k :=
  ⟨st.sK, st.sW, st.mask, fun i => embedOpKind (st.op i)⟩

private lemma getLastD_append_singleton (w : List WordAtom) (a b : WordAtom) :
    (w ++ [b]).getLastD a = b := by
  induction w generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

private lemma projWord_append_singleton_eq (w : List WordAtom) (x : WordAtom) :
    projWord (w ++ [x]) =
      match w with
      | [] => projWord [x]
      | h :: _ =>
        match atomBase h, atomTop x with
        | false, false => .proj1
        | false, true  => .leftFact
        | true,  true  => .proj2
        | true,  false => .rightFact := by
  cases w with
  | nil => rfl
  | cons h t =>
    simp only [List.cons_append, projWord, getLastD_append_singleton]

private lemma projWord_append_two_eq (w : List WordAtom) (a b : WordAtom) :
    projWord (w ++ [a, b]) = projWord ((w ++ [a]) ++ [b]) := by
  simp [List.append_assoc]

private lemma projWord_push_eq (w : List WordAtom) (a b : WordAtom)
    (htop : atomTop a = atomTop b) :
    projWord (w ++ [a, b]) = projWord (w ++ [a]) := by
  cases w with
  | nil =>
    simp only [List.nil_append, projWord, List.getLastD_cons, List.getLastD_nil, htop]
  | cons h t =>
    rw [projWord_append_two_eq, projWord_append_singleton_eq, projWord_append_singleton_eq]
    simp [List.cons_append, htop]

private lemma comp_update {k : ℕ} {α β : Type} (f : α → β) (g : Fin k → α) (i₀ : Fin k) (v : α) :
    (fun i => f (Function.update g i₀ v i)) = Function.update (fun i => f (g i)) i₀ (f v) := by
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [Function.update]
  · simp [Function.update, hi]

/-- **Core Collapse Simulation (`opWordStep_proj`):** Every single transition of the arbitrary-depth
Halmos wire-stack calculus maps under `projWordState` to 0 or 1 steps of depth-1 `OpSwapStep`. -/
theorem opWordStep_proj {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    {st₁ st₂ : OpWordState k} (h : OpWordStep ℱ st₁ st₂) :
    Relation.ReflTransGen (OpSwapStep ℱ) (projWordState st₁) (projWordState st₂) := by
  cases h with
  | swapK12 sW word =>
    exact Relation.ReflTransGen.single (OpSwapStep.swapK12 sW _)
  | swapK21 sW word =>
    exact Relation.ReflTransGen.single (OpSwapStep.swapK21 sW _)
  | swapSet sK sW mask word S hS hmask hword =>
    exact Relation.ReflTransGen.single
      (OpSwapStep.swapSet sK sW mask _ S hS hmask (fun i hi => by simp [hword i hi, projWord]))
  | insBase1 sK sW mask word i₀ hm hw =>
    dsimp [projWordState]; rw [comp_update]
    exact Relation.ReflTransGen.single
      (OpSwapStep.insProj1 sK sW mask _ i₀ hm (by simp [hw, projWord]))
  | remBase1 sK sW mask word i₀ hm hw =>
    dsimp [projWordState]; rw [comp_update]
    exact Relation.ReflTransGen.single
      (OpSwapStep.remProj1 sK sW mask _ i₀ hm (by simp [hw, projWord, atomBase, atomTop]))
  | insBase2 sK sW mask word i₀ hm hw =>
    dsimp [projWordState]; rw [comp_update]
    exact Relation.ReflTransGen.single
      (OpSwapStep.insProj2 sK sW mask _ i₀ hm (by simp [hw, projWord]))
  | remBase2 sK sW mask word i₀ hm hw =>
    dsimp [projWordState]; rw [comp_update]
    exact Relation.ReflTransGen.single
      (OpSwapStep.remProj2 sK sW mask _ i₀ hm (by simp [hw, projWord, atomBase, atomTop]))
  | pushProj1 sK sW mask word i₀ w a ha hw =>
    have heq : projWordState ⟨sK, sW, mask, Function.update word i₀ (w ++ [a, .P])⟩ =
        projWordState ⟨sK, sW, mask, word⟩ := by
      dsimp [projWordState]; congr 1; funext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update, ↓reduceDIte, hw]
        exact projWord_push_eq w a .P (by rw [ha]; rfl)
      · simp [Function.update, hi]
    rw [heq]
  | popProj1 sK sW mask word i₀ w a ha hw =>
    have heq : projWordState ⟨sK, sW, mask, Function.update word i₀ (w ++ [a])⟩ =
        projWordState ⟨sK, sW, mask, word⟩ := by
      dsimp [projWordState]; congr 1; funext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update, ↓reduceDIte, hw]
        exact (projWord_push_eq w a .P (by rw [ha]; rfl)).symm
      · simp [Function.update, hi]
    rw [heq]
  | pushProj2 sK sW mask word i₀ w a ha hw =>
    have heq : projWordState ⟨sK, sW, mask, Function.update word i₀ (w ++ [a, .Q])⟩ =
        projWordState ⟨sK, sW, mask, word⟩ := by
      dsimp [projWordState]; congr 1; funext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update, ↓reduceDIte, hw]
        exact projWord_push_eq w a .Q (by rw [ha]; rfl)
      · simp [Function.update, hi]
    rw [heq]
  | popProj2 sK sW mask word i₀ w a ha hw =>
    have heq : projWordState ⟨sK, sW, mask, Function.update word i₀ (w ++ [a])⟩ =
        projWordState ⟨sK, sW, mask, word⟩ := by
      dsimp [projWordState]; congr 1; funext i
      by_cases hi : i = i₀
      · subst hi; simp only [Function.update, ↓reduceDIte, hw]
        exact (projWord_push_eq w a .Q (by rw [ha]; rfl)).symm
      · simp [Function.update, hi]
    rw [heq]
  | swapTopP1L sK mask word i₀ w hi₀ hw =>
    dsimp [projWordState]; rw [comp_update]
    cases w with
    | nil =>
      exact Relation.ReflTransGen.single
        (OpSwapStep.swapP1L sK mask _ i₀ hi₀ (by simp [hw, projWord, atomBase, atomTop]))
    | cons h t =>
      cases hb : atomBase h
      · have h1 : projWord (word i₀) = .proj1 := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.L]) = .leftFact := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapP1L sK mask _ i₀ hi₀ h1)
      · have h1 : projWord (word i₀) = .rightFact := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.L]) = .proj2 := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapRQ2 sK mask _ i₀ hi₀ h1)
  | swapTopLP1 sK mask word i₀ w hi₀ hw =>
    dsimp [projWordState]; rw [comp_update]
    cases w with
    | nil =>
      exact Relation.ReflTransGen.single
        (OpSwapStep.swapLP1 sK mask _ i₀ hi₀ (by simp [hw, projWord, atomBase, atomTop]))
    | cons h t =>
      cases hb : atomBase h
      · have h1 : projWord (word i₀) = .leftFact := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.P]) = .proj1 := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapLP1 sK mask _ i₀ hi₀ h1)
      · have h1 : projWord (word i₀) = .proj2 := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.P]) = .rightFact := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapQ2R sK mask _ i₀ hi₀ h1)
  | swapTopQ2R sK mask word i₀ w hi₀ hw =>
    dsimp [projWordState]; rw [comp_update]
    cases w with
    | nil =>
      exact Relation.ReflTransGen.single
        (OpSwapStep.swapQ2R sK mask _ i₀ hi₀ (by simp [hw, projWord, atomBase, atomTop]))
    | cons h t =>
      cases hb : atomBase h
      · have h1 : projWord (word i₀) = .leftFact := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.R]) = .proj1 := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapLP1 sK mask _ i₀ hi₀ h1)
      · have h1 : projWord (word i₀) = .proj2 := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.R]) = .rightFact := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapQ2R sK mask _ i₀ hi₀ h1)
  | swapTopRQ2 sK mask word i₀ w hi₀ hw =>
    dsimp [projWordState]; rw [comp_update]
    cases w with
    | nil =>
      exact Relation.ReflTransGen.single
        (OpSwapStep.swapRQ2 sK mask _ i₀ hi₀ (by simp [hw, projWord, atomBase, atomTop]))
    | cons h t =>
      cases hb : atomBase h
      · have h1 : projWord (word i₀) = .proj1 := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.Q]) = .leftFact := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapP1L sK mask _ i₀ hi₀ h1)
      · have h1 : projWord (word i₀) = .rightFact := by
          rw [hw, projWord_append_singleton_eq]; simp [hb, atomTop]
        have h2 : projWord (h :: t ++ [.Q]) = .proj2 := by
          rw [projWord_append_singleton_eq]; simp [hb, atomTop]
        rw [h2]
        exact Relation.ReflTransGen.single (OpSwapStep.swapRQ2 sK mask _ i₀ hi₀ h1)

/-- Embedding of depth-1 `OpSwapStep` into arbitrary-depth `OpWordStep`. -/
theorem opSwapStep_embed {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    {st₁ st₂ : OpState k} (h : OpSwapStep ℱ st₁ st₂) :
    OpWordStep ℱ (embedOpState st₁) (embedOpState st₂) := by
  cases h with
  | swapK12 sW op => exact OpWordStep.swapK12 sW _
  | swapK21 sW op => exact OpWordStep.swapK21 sW _
  | swapSet sK sW mask op S hS hmask hop =>
    exact OpWordStep.swapSet sK sW mask _ S hS hmask (fun i hi => by simp [hop i hi, embedOpKind])
  | insProj1 sK sW mask op i₀ hm ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.insBase1 sK sW mask _ i₀ hm (by simp [ho, embedOpKind])
  | remProj1 sK sW mask op i₀ hm ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.remBase1 sK sW mask _ i₀ hm (by simp [ho, embedOpKind])
  | insProj2 sK sW mask op i₀ hm ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.insBase2 sK sW mask _ i₀ hm (by simp [ho, embedOpKind])
  | remProj2 sK sW mask op i₀ hm ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.remBase2 sK sW mask _ i₀ hm (by simp [ho, embedOpKind])
  | swapP1L sK mask op i₀ hi₀ ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.swapTopP1L sK mask _ i₀ [] hi₀ (by simp [ho, embedOpKind])
  | swapLP1 sK mask op i₀ hi₀ ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.swapTopLP1 sK mask _ i₀ [] hi₀ (by simp [ho, embedOpKind])
  | swapQ2R sK mask op i₀ hi₀ ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.swapTopQ2R sK mask _ i₀ [] hi₀ (by simp [ho, embedOpKind])
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    dsimp [embedOpState]; rw [comp_update]
    exact OpWordStep.swapTopRQ2 sK mask _ i₀ [] hi₀ (by simp [ho, embedOpKind])

/-- **Halmos Wire-Stack Collapse Theorem (`opWord_reachable_iff_opSwap_reachable`):**
Arbitrary-depth alternating generalized-inverse words `(L_i R_i)^n` on each branch of
`diamondGraph k` add ZERO deductive power beyond depth-1 `OpSwapStep`! -/
theorem opWord_reachable_iff_opSwap_reachable {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    Relation.ReflTransGen (OpWordStep ℱ) (wordStart k) (wordGoal k) ↔
    Relation.ReflTransGen (OpSwapStep ℱ) (opStart k) (opGoal k) := by
  constructor
  · intro h
    have hproj : ∀ st₁ st₂, Relation.ReflTransGen (OpWordStep ℱ) st₁ st₂ →
        Relation.ReflTransGen (OpSwapStep ℱ) (projWordState st₁) (projWordState st₂) := by
      intro st₁ st₂ hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.trans (opWordStep_proj ℱ hstep)
    simpa [projWordState, wordStart, wordGoal, opStart, opGoal, projWord] using hproj _ _ h
  · intro h
    have hemb : ∀ st₁ st₂, Relation.ReflTransGen (OpSwapStep ℱ) st₁ st₂ →
        Relation.ReflTransGen (OpWordStep ℱ) (embedOpState st₁) (embedOpState st₂) := by
      intro st₁ st₂ hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact ih.tail (opSwapStep_embed ℱ hstep)
    simpa [embedOpState, wordStart, wordGoal, opStart, opGoal, embedOpKind] using hemb _ _ h

/-- **Unconditional Soundness of Arbitrary-Depth Halmos Wire-Stack Derivations
(`opWord_signedTensor_eq` & `diamond_PGIdentifiable_of_OpWord`):**
Follows in one line from `opWord_reachable_iff_opSwap_reachable` + `opSwap_signedTensor_eq`! -/
theorem opWord_signedTensor_eq {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ℱ : Finset (Finset (Fin k)))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (hpath : Relation.ReflTransGen (OpWordStep ℱ) (wordStart k) (wordGoal k)) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ :=
  opSwap_signedTensor_eq ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
    ((opWord_reachable_iff_opSwap_reachable ℱ).mp hpath)

theorem diamond_PGIdentifiable_of_OpWord {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (hpath : Relation.ReflTransGen (OpWordStep ℱ) (wordStart k) (wordGoal k)) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  diamond_PGIdentifiable_of_OpSwap hk ℱ ((opWord_reachable_iff_opSwap_reachable ℱ).mp hpath)

/-- `Fintype` equivalence for `OpKind` (cardinality 5). -/
instance : Fintype OpKind where
  elems := {.free, .proj1, .proj2, .leftFact, .rightFact}
  complete x := by cases x <;> simp

/-- `Fintype` and `DecidableEq` for `OpState k` (cardinality `4 * 10^k`). -/
def opStateEquiv (k : ℕ) : OpState k ≃ Bool × Bool × (Fin k → Bool) × (Fin k → OpKind) where
  toFun st := (st.sK, st.sW, st.mask, st.op)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv st := by cases st; rfl
  right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl

instance (k : ℕ) : DecidableEq (OpState k) :=
  fun a b => decidable_of_iff (opStateEquiv k a = opStateEquiv k b)
    (opStateEquiv k).injective.eq_iff

noncomputable instance (k : ℕ) : Fintype (OpState k) :=
  Fintype.ofEquiv _ (opStateEquiv k).symm

/-- Explicit computable decidability of `Relation.ReflTransGen` on any finite state space:
bounded reachability in `≤ n` steps agrees with `ReflTransGen` once `n = Fintype.card α`. -/
def ReachN {α : Type} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z, R x z ∧ ReachN R n z y

private lemma reachN_mono {α : Type} {R : α → α → Prop} {n : ℕ} {x y : α}
    (h : ReachN R n x y) : ReachN R (n + 1) x y := by
  induction n generalizing x with
  | zero => exact Or.inl h
  | succ m ih =>
    rcases h with rfl | ⟨z, hxz, hzy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z, hxz, ih hzy⟩

private lemma reachN_le {α : Type} {R : α → α → Prop} {m n : ℕ} (hmn : m ≤ n) {x y : α}
    (h : ReachN R m x y) : ReachN R n x y := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact reachN_mono ih

private lemma reachN_trans {α : Type} {R : α → α → Prop} {m n : ℕ} {x y z : α}
    (h1 : ReachN R m x y) (h2 : ReachN R n y z) : ReachN R (m + n) x z := by
  induction m generalizing x with
  | zero => subst h1; simpa using h2
  | succ m ih =>
    rcases h1 with rfl | ⟨w, hxw, hwy⟩
    · exact reachN_le (Nat.le_add_left n (m + 1)) h2
    · rw [Nat.succ_add]
      exact Or.inr ⟨w, hxw, ih hwy⟩

private lemma reachN_to_reflTransGen {α : Type} {R : α → α → Prop} {n : ℕ} {x y : α}
    (h : ReachN R n x y) : Relation.ReflTransGen R x y := by
  induction n generalizing x with
  | zero => subst h; exact Relation.ReflTransGen.refl
  | succ m ih =>
    rcases h with rfl | ⟨z, hxz, hzy⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hxz (ih hzy)

private lemma reflTransGen_to_reachN {α : Type} [Fintype α] {R : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen R x y) : ReachN R (Fintype.card α) x y := by
  have hex : ∃ n, ReachN R n x y := by
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hstep ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, reachN_trans hn (Or.inr ⟨_, hstep, rfl⟩)⟩
  -- Take minimum `n`; if `n > card α`, pigeonhole produces a repeated vertex and a shorter path!
  let n := Nat.find hex
  have hn : ReachN R n x y := Nat.find_spec hex
  have hle : n ≤ Fintype.card α := by
    by_contra hgt
    push Not at hgt
    -- Build the `n + 1` vertices along a length-`n` walk (`n ≥ card α + 1` ⇒ `n + 1 > card α`).
    have hwalk : ∀ m (a b : α), ReachN R m a b →
        ∃ (r : ℕ) (f : Fin (r + 1) → α), r ≤ m ∧ f 0 = a ∧ f ⟨r, Nat.lt_succ_self r⟩ = b ∧
          ∀ i : Fin r, R (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
      intro m
      induction m with
      | zero =>
        intro a b hab; subst hab
        exact ⟨0, fun _ => a, le_rfl, rfl, rfl, fun i => Fin.elim0 i⟩
      | succ m ih =>
        intro a b hab
        rcases hab with rfl | ⟨z, haz, hzb⟩
        · exact ⟨0, fun _ => a, Nat.zero_le _, rfl, rfl, fun i => Fin.elim0 i⟩
        · rcases ih z b hzb with ⟨r, f, hrm, hf0, hfr, hstep⟩
          refine ⟨r + 1, fun i => if h0 : i.val = 0 then a else f ⟨i.val - 1, by omega⟩,
            Nat.succ_le_succ hrm, by simp, ?_, ?_⟩
          · simp [hfr]
          · intro i
            by_cases hi : i.val = 0
            · have hi0 : i.val + 1 = 1 := by omega
              simp only [hi, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel]
              simpa [hf0] using haz
            · have hne1 : i.val + 1 ≠ 0 := by omega
              simp only [hi, ↓reduceDIte, hne1, Nat.add_sub_cancel]
              have hlt : i.val - 1 < r := by omega
              have heq : (i.val - 1) + 1 = i.val := by omega
              simpa [heq] using hstep ⟨i.val - 1, hlt⟩
    rcases hwalk n x y hn with ⟨r, f, hrn, hf0, hfr, hstep⟩
    have hr_ge : Fintype.card α < r + 1 := by
      by_cases hlt : r < n
      · -- Already a walk of length `r < n`!
        have hreach_r : ∀ (j : ℕ) (hj : j ≤ r), ReachN R (r - j) (f ⟨j, by omega⟩) y := by
          intro j hj
          induction hdiff : r - j generalizing j with
          | zero =>
            have hjeq : j = r := by omega
            subst hjeq; exact hfr
          | succ d ihd =>
            have hjlt : j < r := by omega
            refine Or.inr ⟨f ⟨j + 1, by omega⟩, hstep ⟨j, hjlt⟩, ?_⟩
            exact ihd (j + 1) (by omega) (by omega)
        have hshort : ReachN R r x y := by
          have := hreach_r 0 (Nat.zero_le r)
          simpa [hf0] using this
        exact absurd hshort (Nat.find_min hex hlt)
      · omega
    -- Pigeonhole on `f : Fin (r + 1) → α` since `Fintype.card α < Fintype.card (Fin (r + 1))`
    have hcard : Fintype.card α < Fintype.card (Fin (r + 1)) := by simpa using hr_ge
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨i, j, hij, hfeq⟩
    have hpair : ∃ p q : Fin (r + 1), p.val < q.val ∧ f p = f q := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
      · exact ⟨i, j, hlt, hfeq⟩
      · exact ⟨j, i, hlt, hfeq.symm⟩
    rcases hpair with ⟨p, q, hpq, hfpq⟩
    -- Build walk of length `p.val` from `x` to `f p` and length `r - q.val` from `f q` to `y`
    have hprefix : ∀ (j : ℕ) (hj : j ≤ r), ReachN R j x (f ⟨j, by omega⟩) := by
      intro j hj
      induction j with
      | zero => exact hf0.symm
      | succ j ihj =>
        exact reachN_trans (ihj (by omega)) (Or.inr ⟨_, hstep ⟨j, by omega⟩, rfl⟩)
    have hsuffix : ∀ (j : ℕ) (hj : j ≤ r), ReachN R (r - j) (f ⟨j, by omega⟩) y := by
      intro j hj
      induction hdiff : r - j generalizing j with
      | zero =>
        have hjeq : j = r := by omega
        subst hjeq; exact hfr
      | succ d ihd =>
        have hjlt : j < r := by omega
        exact Or.inr ⟨f ⟨j + 1, by omega⟩, hstep ⟨j, hjlt⟩, ihd (j + 1) (by omega) (by omega)⟩
    have h1 := hprefix p.val (by omega)
    have h2 := hsuffix q.val (by omega)
    rw [hfpq] at h1
    have hshort : ReachN R (p.val + (r - q.val)) x y := reachN_trans h1 h2
    have hlt_n : p.val + (r - q.val) < n := by omega
    exact Nat.find_min hex hlt_n hshort
  exact reachN_le hle hn

/-- **Finite-State Decidability of `OpSwap` and Arbitrary-Depth Halmos `OpWord` (`opSwap_reachable_decidable`,
`opWord_reachable_decidable`):**
Every `OpSwapStep` and arbitrary-depth `OpWordStep` reachability query on `diamondGraph k` is
equivalent to bounded finite-state reachability in `≤ Fintype.card (OpState k) = 4 * 10^k` steps. -/
theorem opSwap_reachable_iff_reachN {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (st₁ st₂ : OpState k) :
    Relation.ReflTransGen (OpSwapStep ℱ) st₁ st₂ ↔
    ReachN (OpSwapStep ℱ) (Fintype.card (OpState k)) st₁ st₂ :=
  ⟨reflTransGen_to_reachN, reachN_to_reflTransGen⟩

theorem opWord_reachable_iff_reachN {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    Relation.ReflTransGen (OpWordStep ℱ) (wordStart k) (wordGoal k) ↔
    ReachN (OpSwapStep ℱ) (Fintype.card (OpState k)) (opStart k) (opGoal k) :=
  (opWord_reachable_iff_opSwap_reachable ℱ).trans (opSwap_reachable_iff_reachN ℱ _ _)

end HalmosWireStack

/-! ### Part 2: Exact Weight Invariant `phiNet`, `countA`, `countB`, and Global `gcd` Obstruction -/

section PhaseAbstraction

/-- Per-wire signed weight `wireWeight (mask i) (op i) ∈ {-1, 0, 1, 2}`.
Satisfies `wireWeight true op = wireWeight false op + 1` for EVERY `op : OpKind`! -/
def wireWeight : Bool → OpKind → ℤ
  | false, .free      => 0
  | false, .proj1     => 0
  | false, .proj2     => 0
  | false, .leftFact  => 1
  | false, .rightFact => -1
  | true,  .free      => 1
  | true,  .proj1     => 1
  | true,  .proj2     => 1
  | true,  .leftFact  => 2
  | true,  .rightFact => 0

lemma wireWeight_true_eq_succ (op : OpKind) :
    wireWeight true op = wireWeight false op + 1 := by
  cases op <;> rfl

/-- Net signed weight `phiNet st = (∑ wireWeight) - sW - k * sK`.
Invariant under `swapK12`, `swapK21`, `insProj`, `remProj`, `swapP1L/LP1`, `swapQ2R/RQ2`;
changes by `±(|S| - 1)` under `swapSet S`! -/
def phiNet {k : ℕ} (st : OpState k) : ℤ :=
  (∑ i : Fin k, wireWeight (st.mask i) (st.op i)) -
    (if st.sW then 1 else 0) - (if st.sK then (k : ℤ) else 0)

/-- Number of `1`-family operators (`proj1` / `leftFact`) currently on `mask = true` wires. -/
def countA {k : ℕ} (st : OpState k) : ℕ :=
  (Finset.univ.filter fun i : Fin k =>
    st.mask i = true ∧ (st.op i = .proj1 ∨ st.op i = .leftFact)).card

/-- Number of `2`-family operators (`proj2` / `rightFact`) currently on `mask = false` wires. -/
def countB {k : ℕ} (st : OpState k) : ℕ :=
  (Finset.univ.filter fun i : Fin k =>
    st.mask i = false ∧ (st.op i = .proj2 ∨ st.op i = .rightFact)).card

/-- Phase-purity invariant satisfied by every state reachable from `opStart k`:
`sK = false → countA st = 0` and `sK = true → countB st = 0`. -/
def PhasePure {k : ℕ} (st : OpState k) : Prop :=
  (st.sK = false → countA st = 0) ∧ (st.sK = true → countB st = 0)

lemma phiNet_start (k : ℕ) : phiNet (opStart k) = 0 := by
  simp [phiNet, opStart, wireWeight]

lemma phiNet_goal (k : ℕ) : phiNet (opGoal k) = -1 := by
  simp [phiNet, opGoal, wireWeight]

lemma countA_start (k : ℕ) : countA (opStart k) = 0 := by
  simp [countA, opStart]

lemma countB_start (k : ℕ) : countB (opStart k) = 0 := by
  simp [countB, opStart]

lemma countA_goal (k : ℕ) : countA (opGoal k) = 0 := by
  simp [countA, opGoal]

lemma countB_goal (k : ℕ) : countB (opGoal k) = 0 := by
  simp [countB, opGoal]

lemma phasePure_start (k : ℕ) : PhasePure (opStart k) :=
  ⟨fun _ => countA_start k, fun h => by simp [opStart] at h⟩

private lemma sum_update_int {k : ℕ} (f : Fin k → ℤ) (i₀ : Fin k) (v : ℤ) :
    (∑ i : Fin k, Function.update f i₀ v i) = (∑ i : Fin k, f i) + (v - f i₀) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)]
  have hsum : (∑ i ∈ Finset.univ.erase i₀, Function.update f i₀ v i) =
      ∑ i ∈ Finset.univ.erase i₀, f i := by
    apply Finset.sum_congr rfl; intro j hj
    simp [Function.update, Finset.ne_of_mem_erase hj]
  rw [hsum]; simp [Function.update]; ring

/-- Exact `phiNet` step law for all 11 constructors of `OpSwapStep ℱ`. -/
lemma phiNet_step {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : OpState k} (h : OpSwapStep ℱ st₁ st₂) :
    (∃ S ∈ ℱ, phiNet st₂ = phiNet st₁ + ((S.card : ℤ) - 1) ∨
              phiNet st₂ = phiNet st₁ - ((S.card : ℤ) - 1)) ∨
    phiNet st₂ = phiNet st₁ := by
  cases h with
  | swapK12 sW op =>
    right; unfold phiNet
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, wireWeight_true_eq_succ,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  | swapK21 sW op =>
    right; unfold phiNet
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, wireWeight_true_eq_succ,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  | swapSet sK sW mask op S hS hmask hop =>
    left; refine ⟨S, hS, ?_⟩
    unfold phiNet
    have hdiff :
        (∑ i : Fin k, wireWeight (if i ∈ S then !sW else mask i) (op i)) -
        (∑ i : Fin k, wireWeight (mask i) (op i)) =
        if sW then -(S.card : ℤ) else (S.card : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hsub :
          (∑ i : Fin k, (wireWeight (if i ∈ S then !sW else mask i) (op i) -
            wireWeight (mask i) (op i))) =
          ∑ i ∈ S, (wireWeight (!sW) .free - wireWeight sW .free) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · apply Finset.sum_congr rfl; intro i hi
          simp [hi, hmask i hi, hop i hi]
        · intro i _ hi
          simp [hi]
      rw [hsub, Finset.sum_const, nsmul_eq_mul]
      cases sW <;> simp [wireWeight]
    cases sW
    · left; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hdiff ⊢; linarith
    · right; simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hdiff ⊢; linarith
  | insProj1 sK sW mask op i₀ hm ho =>
    right; unfold phiNet
    have hsum : (∑ i : Fin k, wireWeight (mask i) (Function.update op i₀ .proj1 i)) =
        ∑ i : Fin k, wireWeight (mask i) (op i) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm, ho, wireWeight]
      · simp [Function.update, hi]
    rw [hsum]
  | remProj1 sK sW mask op i₀ hm ho =>
    right; unfold phiNet
    have hsum : (∑ i : Fin k, wireWeight (mask i) (Function.update op i₀ .free i)) =
        ∑ i : Fin k, wireWeight (mask i) (op i) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm, ho, wireWeight]
      · simp [Function.update, hi]
    rw [hsum]
  | insProj2 sK sW mask op i₀ hm ho =>
    right; unfold phiNet
    have hsum : (∑ i : Fin k, wireWeight (mask i) (Function.update op i₀ .proj2 i)) =
        ∑ i : Fin k, wireWeight (mask i) (op i) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm, ho, wireWeight]
      · simp [Function.update, hi]
    rw [hsum]
  | remProj2 sK sW mask op i₀ hm ho =>
    right; unfold phiNet
    have hsum : (∑ i : Fin k, wireWeight (mask i) (Function.update op i₀ .free i)) =
        ∑ i : Fin k, wireWeight (mask i) (op i) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm, ho, wireWeight]
      · simp [Function.update, hi]
    rw [hsum]
  | swapP1L sK mask op i₀ hi₀ ho =>
    right; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .leftFact i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .leftFact) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .leftFact - wireWeight (mask i₀) (op i₀) = 1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp
  | swapLP1 sK mask op i₀ hi₀ ho =>
    right; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .proj1 i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .proj1) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .proj1 - wireWeight (mask i₀) (op i₀) = -1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp; ring
  | swapQ2R sK mask op i₀ hi₀ ho =>
    right; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .rightFact i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .rightFact) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .rightFact - wireWeight (mask i₀) (op i₀) = -1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp; ring
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    right; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .proj2 i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .proj2) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .proj2 - wireWeight (mask i₀) (op i₀) = 1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp

/-- **Global `gcd` Obstruction for Arbitrary-Round `OpSwap` (`opSwap_gcd_dvd_one`):**
If `g ∣ (|S| - 1)` for every `S ∈ ℱ`, then `OpSwap` reachability from `opStart k` to `opGoal k`
forces `g ∣ 1` (valid for ALL `k`, ALL arbitrary/asymmetric `ℱ`, and ARBITRARY round counts!). -/
theorem opSwap_gcd_dvd_one {k : ℕ} (ℱ : Finset (Finset (Fin k))) (g : ℤ)
    (hg : ∀ S ∈ ℱ, g ∣ ((S.card : ℤ) - 1))
    (hpath : Relation.ReflTransGen (OpSwapStep ℱ) (opStart k) (opGoal k)) :
    g ∣ 1 := by
  have hinv : ∀ st₁ st₂, Relation.ReflTransGen (OpSwapStep ℱ) st₁ st₂ →
      g ∣ (phiNet st₂ - phiNet st₁) := by
    intro st₁ st₂ hp
    induction hp with
    | refl => simp
    | @tail b c _ hstep ih =>
      have hdiff : g ∣ (phiNet c - phiNet b) := by
        rcases phiNet_step hstep with ⟨S, hS, hadd | hsub⟩ | heq
        · rw [hadd]; simpa using hg S hS
        · rw [hsub]; simpa using (hg S hS).neg_right
        · rw [heq]; simp
      have hadd := dvd_add ih hdiff
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hadd
  have h := hinv _ _ hpath
  rw [phiNet_start, phiNet_goal] at h
  simpa using h.neg_right

/-- Exact conservation of `countA` and `countB` under all non-`swapK` (`st₂.sK = st₁.sK`) steps. -/
lemma countA_countB_of_nonK {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : OpState k} (h : OpSwapStep ℱ st₁ st₂) (hnoK : st₂.sK = st₁.sK) :
    countA st₂ = countA st₁ ∧ countB st₂ = countB st₁ := by
  cases h with
  | swapK12 => simp at hnoK
  | swapK21 => simp at hnoK
  | swapSet sK sW mask op S hS hmask hop =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S
      · simp [hi, hop i hi]
      · simp [hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S
      · simp [hi, hop i hi]
      · simp [hi]
  | insProj1 sK sW mask op i₀ hm ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
  | remProj1 sK sW mask op i₀ hm ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
  | insProj2 sK sW mask op i₀ hm ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm]
      · simp [Function.update, hi]
  | remProj2 sK sW mask op i₀ hm ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, hm]
      · simp [Function.update, hi]
  | swapP1L sK mask op i₀ hi₀ ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
  | swapLP1 sK mask op i₀ hi₀ ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
  | swapQ2R sK mask op i₀ hi₀ ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    constructor
    · unfold countA; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]
    · unfold countB; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi; simp [Function.update, ho]
      · simp [Function.update, hi]

lemma phasePure_step {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : OpState k} (h : OpSwapStep ℱ st₁ st₂) (hp : PhasePure st₁) :
    PhasePure st₂ := by
  by_cases hsK : st₂.sK = st₁.sK
  · rcases countA_countB_of_nonK h hsK with ⟨hA, hB⟩
    exact ⟨fun hf => by rw [hA]; exact hp.1 (by simpa [hsK] using hf),
           fun ht => by rw [hB]; exact hp.2 (by simpa [hsK] using ht)⟩
  · cases h with
    | swapK12 sW op => exact ⟨fun hf => by simp at hf, fun _ => by simp [countB]⟩
    | swapK21 sW op => exact ⟨fun _ => by simp [countA], fun ht => by simp at ht⟩
    | _ => exact absurd rfl hsK

/-- Exact `swapSet` capacity & window inequalities derived directly from `wireWeight` sums. -/
lemma swapSet_window_bounds {k : ℕ} (st : OpState k) (hp : PhasePure st)
    (S : Finset (Fin k))
    (hmask : ∀ i ∈ S, st.mask i = st.sW) (hop : ∀ i ∈ S, st.op i = .free) :
    (st.sK = false →
      S.card + countB st ≤ k ∧
      (st.sW = false → -(countB st : ℤ) ≤ phiNet st ∧ phiNet st ≤ (k : ℤ) - countB st - S.card) ∧
      (st.sW = true  → (S.card : ℤ) - countB st - 1 ≤ phiNet st ∧ phiNet st ≤ (k : ℤ) - countB st - 1)) ∧
    (st.sK = true →
      S.card + countA st ≤ k ∧
      (st.sW = false → (countA st : ℤ) - k ≤ phiNet st ∧ phiNet st ≤ (countA st : ℤ) - S.card) ∧
      (st.sW = true  → (countA st : ℤ) + S.card - k - 1 ≤ phiNet st ∧ phiNet st ≤ (countA st : ℤ) - 1)) := by
  let SA := Finset.univ.filter fun i : Fin k =>
    st.mask i = true ∧ (st.op i = .proj1 ∨ st.op i = .leftFact)
  let SB := Finset.univ.filter fun i : Fin k =>
    st.mask i = false ∧ (st.op i = .proj2 ∨ st.op i = .rightFact)
  have hdisj_SA : Disjoint S SA := by
    rw [Finset.disjoint_left]; intro i hiS hiA
    simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
    rw [hop i hiS] at hiA; simp at hiA
  have hdisj_SB : Disjoint S SB := by
    rw [Finset.disjoint_left]; intro i hiS hiB
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
    rw [hop i hiS] at hiB; simp at hiB
  -- General pointwise bounds:
  -- On `S`: weight = `if sW then 1 else 0`.
  -- On `SA`: weight ∈ [1, 2].
  -- On `SB`: weight ∈ [-1, 0].
  -- Elsewhere: weight ∈ [0, 1].
  have hlow : ∀ i : Fin k,
      (if i ∈ S then (if st.sW then (1 : ℤ) else 0)
       else if i ∈ SA then 1
       else if i ∈ SB then -1 else 0) ≤ wireWeight (st.mask i) (st.op i) := by
    intro i
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte, hmask i hiS, hop i hiS]; cases st.sW <;> simp [wireWeight]
    · simp only [hiS, ↓reduceIte]
      by_cases hiA : i ∈ SA
      · simp only [hiA, ↓reduceIte]
        simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
        rcases hiA with ⟨hm, ho | ho⟩ <;> simp [hm, ho, wireWeight]
      · simp only [hiA, ↓reduceIte]
        by_cases hiB : i ∈ SB
        · simp only [hiB, ↓reduceIte]
          simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
          rcases hiB with ⟨hm, ho | ho⟩ <;> simp [hm, ho, wireWeight]
        · simp only [hiB, ↓reduceIte]
          simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_or] at hiB
          cases hm : st.mask i <;> cases ho : st.op i <;> simp [hm, ho, wireWeight] at hiB ⊢
  have hhigh : ∀ i : Fin k,
      wireWeight (st.mask i) (st.op i) ≤
      (if i ∈ S then (if st.sW then (1 : ℤ) else 0)
       else if i ∈ SA then 2
       else if i ∈ SB then 0 else 1) := by
    intro i
    by_cases hiS : i ∈ S
    · simp only [hiS, ↓reduceIte, hmask i hiS, hop i hiS]; cases st.sW <;> simp [wireWeight]
    · simp only [hiS, ↓reduceIte]
      by_cases hiA : i ∈ SA
      · simp only [hiA, ↓reduceIte]
        simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
        rcases hiA with ⟨hm, ho | ho⟩ <;> simp [hm, ho, wireWeight]
      · simp only [hiA, ↓reduceIte]
        by_cases hiB : i ∈ SB
        · simp only [hiB, ↓reduceIte]
          simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
          rcases hiB with ⟨hm, ho | ho⟩ <;> simp [hm, ho, wireWeight]
        · simp only [hiB, ↓reduceIte]
          simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_or] at hiA
          cases hm : st.mask i <;> cases ho : st.op i <;> simp [hm, ho, wireWeight] at hiA ⊢
  have hsum_low := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlow i)
  have hsum_high := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hhigh i)
  have hdisj_AB : Disjoint SA SB := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    rw [hiA.1] at hiB; simp at hiB
  -- Evaluate the lower and upper indicator sums using disjointness of S, SA, SB
  have heval_low :
      (∑ i : Fin k, (if i ∈ S then (if st.sW then (1 : ℤ) else 0)
        else if i ∈ SA then 1 else if i ∈ SB then -1 else 0)) =
      (if st.sW then (S.card : ℤ) else 0) + (SA.card : ℤ) - (SB.card : ℤ) := by
    have hpt : ∀ i : Fin k,
        (if i ∈ S then (if st.sW then (1 : ℤ) else 0)
         else if i ∈ SA then 1 else if i ∈ SB then -1 else 0) =
        (if i ∈ S then (if st.sW then (1 : ℤ) else 0) else 0) +
        (if i ∈ SA then (1 : ℤ) else 0) -
        (if i ∈ SB then (1 : ℤ) else 0) := by
      intro i
      by_cases hiS : i ∈ S
      · have hA : i ∉ SA := Finset.disjoint_left.mp hdisj_SA hiS
        have hB : i ∉ SB := Finset.disjoint_left.mp hdisj_SB hiS
        simp [hiS, hA, hB]
      · by_cases hiA : i ∈ SA
        · have hB : i ∉ SB := Finset.disjoint_left.mp hdisj_AB hiA
          simp [hiS, hiA, hB]
        · by_cases hiB : i ∈ SB <;> simp [hiS, hiA, hiB]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    cases st.sW <;> simp
  have heval_high :
      (∑ i : Fin k, (if i ∈ S then (if st.sW then (1 : ℤ) else 0)
        else if i ∈ SA then 2 else if i ∈ SB then 0 else 1)) =
      (k : ℤ) - (if st.sW then 0 else (S.card : ℤ)) + (SA.card : ℤ) - (SB.card : ℤ) := by
    have hpt : ∀ i : Fin k,
        (if i ∈ S then (if st.sW then (1 : ℤ) else 0)
         else if i ∈ SA then 2 else if i ∈ SB then 0 else 1) =
        (1 : ℤ) - (if i ∈ S then (if st.sW then (0 : ℤ) else 1) else 0) +
        (if i ∈ SA then (1 : ℤ) else 0) -
        (if i ∈ SB then (1 : ℤ) else 0) := by
      intro i
      by_cases hiS : i ∈ S
      · have hA : i ∉ SA := Finset.disjoint_left.mp hdisj_SA hiS
        have hB : i ∉ SB := Finset.disjoint_left.mp hdisj_SB hiS
        cases st.sW <;> simp [hiS, hA, hB]
      · by_cases hiA : i ∈ SA
        · have hB : i ∉ SB := Finset.disjoint_left.mp hdisj_AB hiA
          simp [hiS, hiA, hB]
        · by_cases hiB : i ∈ SB <;> simp [hiS, hiA, hiB]
    simp_rw [hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    cases st.sW <;> simp
  rw [heval_low] at hsum_low
  rw [heval_high] at hsum_high
  have hcardB_le : S.card + SB.card ≤ k := by
    have h := Finset.card_le_univ (S ∪ SB)
    rw [Finset.card_union_of_disjoint hdisj_SB, Fintype.card_fin] at h
    exact h
  have hcardA_le : S.card + SA.card ≤ k := by
    have h := Finset.card_le_univ (S ∪ SA)
    rw [Finset.card_union_of_disjoint hdisj_SA, Fintype.card_fin] at h
    exact h
  constructor
  · intro hsK
    have hA0 : SA.card = 0 := hp.1 hsK
    refine ⟨hcardB_le, ?_, ?_⟩
    · intro hsW
      unfold phiNet; simp only [hsK, hsW, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsum_low hsum_high ⊢
      change -(SB.card : ℤ) ≤ _ ∧ _ ≤ (k : ℤ) - (SB.card : ℤ) - (S.card : ℤ)
      rw [hA0] at hsum_low hsum_high; simp at hsum_low hsum_high
      constructor <;> linarith
    · intro hsW
      unfold phiNet; simp only [hsK, hsW, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsum_low hsum_high ⊢
      change (S.card : ℤ) - (SB.card : ℤ) - 1 ≤ _ ∧ _ ≤ (k : ℤ) - (SB.card : ℤ) - 1
      rw [hA0] at hsum_low hsum_high; simp at hsum_low hsum_high
      constructor <;> linarith
  · intro hsK
    have hB0 : SB.card = 0 := hp.2 hsK
    refine ⟨hcardA_le, ?_, ?_⟩
    · intro hsW
      unfold phiNet; simp only [hsK, hsW, Bool.false_eq_true, ↓reduceIte, sub_zero] at hsum_low hsum_high ⊢
      change (SA.card : ℤ) - (k : ℤ) ≤ _ ∧ _ ≤ (SA.card : ℤ) - (S.card : ℤ)
      rw [hB0] at hsum_low hsum_high; simp at hsum_low hsum_high
      constructor <;> linarith
    · intro hsW
      unfold phiNet; simp only [hsK, hsW, ↓reduceIte] at hsum_low hsum_high ⊢
      change (SA.card : ℤ) + (S.card : ℤ) - (k : ℤ) - 1 ≤ _ ∧ _ ≤ (SA.card : ℤ) - 1
      rw [hB0] at hsum_low hsum_high; simp at hsum_low hsum_high
      constructor <;> linarith

end PhaseAbstraction

/-! ### Part 3: Unbounded Round-Complexity Lower Bound (`OpSwapLe`) via Lyapunov Potential `Q` -/

section RoundLowerBound

/-- `OpSwapLe ℱ r st₁ st₂`: `OpSwap` reachability from `st₁` to `st₂` using at most `r`
`swapK` transitions (`swapK12` or `swapK21`, i.e., steps with `st₂.sK ≠ st₁.sK`). -/
inductive OpSwapLe {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    ℕ → OpState k → OpState k → Prop where
  | refl (r : ℕ) (st : OpState k) : OpSwapLe ℱ r st st
  | step_nonK {r : ℕ} {st₁ st₂ st₃ : OpState k}
      (h : OpSwapStep ℱ st₁ st₂) (hnoK : st₂.sK = st₁.sK)
      (hrest : OpSwapLe ℱ r st₂ st₃) : OpSwapLe ℱ r st₁ st₃
  | step_K {r : ℕ} {st₁ st₂ st₃ : OpState k}
      (h : OpSwapStep ℱ st₁ st₂) (hisK : st₂.sK ≠ st₁.sK)
      (hrest : OpSwapLe ℱ r st₂ st₃) : OpSwapLe ℱ (r + 1) st₁ st₃

lemma opSwapLe_mono {k : ℕ} {ℱ : Finset (Finset (Fin k))} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) {st₁ st₂ : OpState k} (h : OpSwapLe ℱ r₁ st₁ st₂) :
    OpSwapLe ℱ r₂ st₁ st₂ := by
  induction h generalizing r₂ with
  | refl _ st => exact OpSwapLe.refl r₂ st
  | step_nonK h hnoK _ ih => exact OpSwapLe.step_nonK h hnoK (ih hr)
  | step_K h hisK _ ih =>
    cases r₂ with
    | zero => omega
    | succ r₂' => exact OpSwapLe.step_K h hisK (ih (Nat.le_of_succ_le_succ hr))

theorem opSwap_iff_exists_opSwapLe {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (st₁ st₂ : OpState k) :
    Relation.ReflTransGen (OpSwapStep ℱ) st₁ st₂ ↔ ∃ r, OpSwapLe ℱ r st₁ st₂ := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, OpSwapLe.refl 0 _⟩
    | @head a b hstep _ ih =>
      rcases ih with ⟨r, hr⟩
      by_cases hK : b.sK = a.sK
      · exact ⟨r, OpSwapLe.step_nonK hstep hK hr⟩
      · exact ⟨r + 1, OpSwapLe.step_K hstep hK hr⟩
  · rintro ⟨r, hr⟩
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | step_nonK h _ _ ih => exact Relation.ReflTransGen.head h ih
    | step_K h _ _ ih => exact Relation.ReflTransGen.head h ih

/-- Modular potential `lyapP t φ := (3 * φ + 1) mod (3 * t + 1) ∈ [0, 3t]`.
- Invariant under `±(3t + 1)` (`m₁ = 3t + 2`),
- Increases by `+1` under `-(4t + 1)` and decreases by `-1` under `+(4t + 1)` (`m₂ = 4t + 2`),
- Has an impenetrable ONE-WAY WALL at `lyapP t φ = 0` (`3φ ≡ -1 (mod 3t + 1)`), where `+(4t + 1)`
  can NEVER fire! -/
def lyapP (t : ℕ) (φ : ℤ) : ℤ :=
  (3 * φ + 1) % (3 * (t : ℤ) + 1)

/-- Dead-zone vs. live-zone indicator `lyapTag t st ∈ {0, 1}` for `k = 5 * t + 1`. -/
def lyapTag (t : ℕ) (st : OpState (5 * t + 1)) : ℤ :=
  let param : ℕ := if st.sK then countA st else countB st
  if t ≤ param then 0
  else
    let L : ℤ := if st.sK then (param : ℤ) - (5 * (t : ℤ) + 1) else -(param : ℤ)
    let φ : ℤ := phiNet st
    if φ < L + (t : ℤ) ∨ (L + 3 * (t : ℤ) + 1 ≤ φ ∧ φ ≤ L + 4 * (t : ℤ)) then 0 else 1

/-- Master Lyapunov potential `lyapQ t st := lyapP t (phiNet st) + lyapTag t st`. -/
def lyapQ (t : ℕ) (st : OpState (5 * t + 1)) : ℤ :=
  lyapP t (phiNet st) + lyapTag t st

lemma lyapTag_bounds (t : ℕ) (st : OpState (5 * t + 1)) :
    0 ≤ lyapTag t st ∧ lyapTag t st ≤ 1 := by
  unfold lyapTag; dsimp only
  split_ifs <;> omega

lemma lyapP_add_d1 (t : ℕ) (φ : ℤ) :
    lyapP t (φ + (3 * (t : ℤ) + 1)) = lyapP t φ := by
  unfold lyapP
  have heq : 3 * (φ + (3 * (t : ℤ) + 1)) + 1 = (3 * φ + 1) + (3 * (t : ℤ) + 1) * 3 := by ring
  rw [heq, Int.add_mul_emod_self_left]

lemma lyapP_sub_d1 (t : ℕ) (φ : ℤ) :
    lyapP t (φ - (3 * (t : ℤ) + 1)) = lyapP t φ := by
  have := lyapP_add_d1 t (φ - (3 * (t : ℤ) + 1))
  simpa using this.symm

/-- **One-Way Wall Lemma (`lyapP_add_d2_eq_sub_one`):**
Whenever `φ` lies in a valid `set+(4t + 2)` firing window (either `-(t - 1) ≤ φ ≤ t - 1` or
`-(5t + 1) ≤ φ ≤ -(3t + 3)`), we have `lyapP t φ ≠ 0` (so `lyapP t (φ + (4t + 1)) = lyapP t φ - 1`
with ZERO wrap-around!). -/
lemma lyapP_add_d2_eq_sub_one (t : ℕ) (ht : 3 ≤ t) (φ : ℤ)
    (hwin : (-((t : ℤ) - 1) ≤ φ ∧ φ ≤ (t : ℤ) - 1) ∨
            (-(5 * (t : ℤ) + 1) ≤ φ ∧ φ ≤ -(3 * (t : ℤ) + 3))) :
    lyapP t (φ + (4 * (t : ℤ) + 1)) = lyapP t φ - 1 := by
  set M : ℤ := 3 * (t : ℤ) + 1
  have hMpos : 0 < M := by omega
  have hne0 : (3 * φ + 1) % M ≠ 0 := by
    intro h0
    have hdvd : M ∣ (3 * φ + 1) := Int.dvd_of_emod_eq_zero h0
    rcases hdvd with ⟨q, hq⟩
    rcases hwin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hq_lo : -1 < q := by nlinarith
      have hq_hi : q < 1 := by nlinarith
      have hq0 : q = 0 := by omega
      subst hq0; simp [M] at hq; omega
    · have hq_lo : -5 < q := by nlinarith
      have hq_hi : q < -3 := by nlinarith
      have hq4 : q = -4 := by omega
      subst hq4; dsimp [M] at hq; omega
  unfold lyapP
  change (3 * (φ + (4 * (t : ℤ) + 1)) + 1) % M = (3 * φ + 1) % M - 1
  have hrem_lo : 0 ≤ (3 * φ + 1) % M := Int.emod_nonneg _ (ne_of_gt hMpos)
  have hrem_hi : (3 * φ + 1) % M < M := Int.emod_lt_of_pos _ hMpos
  have hrem_pos : 1 ≤ (3 * φ + 1) % M := by omega
  have heq : 3 * (φ + (4 * (t : ℤ) + 1)) + 1 = (3 * φ + 1) - 1 + M * 4 := by
    dsimp [M]; ring
  rw [heq, Int.add_mul_emod_self_left]
  have hdiv : 3 * φ + 1 = M * ((3 * φ + 1) / M) + (3 * φ + 1) % M :=
    (Int.mul_ediv_add_emod (3 * φ + 1) M).symm
  have hrew : (3 * φ + 1) - 1 = ((3 * φ + 1) % M - 1) + M * ((3 * φ + 1) / M) := by linarith
  rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- On `-(4t + 1)`, `lyapP` increases by AT MOST `+1`. -/
lemma lyapP_sub_d2_le_add_one (t : ℕ) (φ : ℤ) :
    lyapP t (φ - (4 * (t : ℤ) + 1)) ≤ lyapP t φ + 1 := by
  set M : ℤ := 3 * (t : ℤ) + 1
  have hMpos : 0 < M := by omega
  unfold lyapP
  change (3 * (φ - (4 * (t : ℤ) + 1)) + 1) % M ≤ (3 * φ + 1) % M + 1
  have hrem_lo : 0 ≤ (3 * φ + 1) % M := Int.emod_nonneg _ (ne_of_gt hMpos)
  have hrem_hi : (3 * φ + 1) % M < M := Int.emod_lt_of_pos _ hMpos
  have heq : 3 * (φ - (4 * (t : ℤ) + 1)) + 1 = (3 * φ + 1) + 1 + M * (-4) := by
    dsimp [M]; ring
  rw [heq, Int.add_mul_emod_self_left]
  have hdiv : 3 * φ + 1 = M * ((3 * φ + 1) / M) + (3 * φ + 1) % M :=
    (Int.mul_ediv_add_emod (3 * φ + 1) M).symm
  have hrew : (3 * φ + 1) + 1 = ((3 * φ + 1) % M + 1) + M * ((3 * φ + 1) / M) := by linarith
  rw [hrew, Int.add_mul_emod_self_left]
  by_cases hlt : (3 * φ + 1) % M + 1 < M
  · rw [Int.emod_eq_of_lt (by omega) hlt]
  · have heqM : (3 * φ + 1) % M + 1 = M := by omega
    rw [heqM, Int.emod_self]; omega

/-- Exact `phiNet` formula for `OpSwapStep.swapSet`. -/
private lemma phiNet_swapSet {k : ℕ} (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
    (S : Finset (Fin k))
    (hmask : ∀ i ∈ S, mask i = sW) (hop : ∀ i ∈ S, op i = .free) :
    phiNet ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, op⟩ =
      phiNet ⟨sK, sW, mask, op⟩ +
        (if sW then -((S.card : ℤ) - 1) else ((S.card : ℤ) - 1)) := by
  unfold phiNet
  have hdiff :
      (∑ i : Fin k, wireWeight (if i ∈ S then !sW else mask i) (op i)) -
      (∑ i : Fin k, wireWeight (mask i) (op i)) =
      if sW then -(S.card : ℤ) else (S.card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    have hsub :
        (∑ i : Fin k, (wireWeight (if i ∈ S then !sW else mask i) (op i) -
          wireWeight (mask i) (op i))) =
        ∑ i ∈ S, (wireWeight (!sW) .free - wireWeight sW .free) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · apply Finset.sum_congr rfl; intro i hi
        simp [hi, hmask i hi, hop i hi]
      · intro i _ hi; simp [hi]
    rw [hsub, Finset.sum_const, nsmul_eq_mul]
    cases sW <;> simp [wireWeight]
  cases sW <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at hdiff ⊢ <;> linarith

/-- **Core Lyapunov Non-Increase Lemma (`lyapQ_noninc_nonK`):**
For EVERY `t ≥ 3`, EVERY family `ℱ` on `5t + 1` branches with set sizes in `{1, 3t + 2, 4t + 2}`,
and EVERY non-`swapK` step `st₁ → st₂` (`st₂.sK = st₁.sK`) from a `PhasePure` state,
`lyapQ t st₂ ≤ lyapQ t st₁`! -/
lemma lyapQ_noninc_nonK (t : ℕ) (ht : 3 ≤ t)
    (ℱ : Finset (Finset (Fin (5 * t + 1))))
    (hℱ : ∀ S ∈ ℱ, S.card = 1 ∨ S.card = 3 * t + 2 ∨ S.card = 4 * t + 2)
    {st₁ st₂ : OpState (5 * t + 1)} (h : OpSwapStep ℱ st₁ st₂) (hnoK : st₂.sK = st₁.sK)
    (hp : PhasePure st₁) :
    lyapQ t st₂ ≤ lyapQ t st₁ := by
  rcases countA_countB_of_nonK h hnoK with ⟨hA, hB⟩
  have hsame : phiNet st₂ = phiNet st₁ → lyapQ t st₂ = lyapQ t st₁ := by
    intro hphi
    unfold lyapQ lyapTag
    rw [hphi, hnoK, hA, hB]
  cases h with
  | swapK12 => simp at hnoK
  | swapK21 => simp at hnoK
  | insProj1 sK sW mask op i₀ hm ho =>
    apply le_of_eq; apply hsame; unfold phiNet; congr 2
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = i₀
    · subst hi; simp [Function.update, hm, ho, wireWeight]
    · simp [Function.update, hi]
  | remProj1 sK sW mask op i₀ hm ho =>
    apply le_of_eq; apply hsame; unfold phiNet; congr 2
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = i₀
    · subst hi; simp [Function.update, hm, ho, wireWeight]
    · simp [Function.update, hi]
  | insProj2 sK sW mask op i₀ hm ho =>
    apply le_of_eq; apply hsame; unfold phiNet; congr 2
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = i₀
    · subst hi; simp [Function.update, hm, ho, wireWeight]
    · simp [Function.update, hi]
  | remProj2 sK sW mask op i₀ hm ho =>
    apply le_of_eq; apply hsame; unfold phiNet; congr 2
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i = i₀
    · subst hi; simp [Function.update, hm, ho, wireWeight]
    · simp [Function.update, hi]
  | swapP1L sK mask op i₀ hi₀ ho =>
    apply le_of_eq; apply hsame; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .leftFact i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .leftFact) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .leftFact - wireWeight (mask i₀) (op i₀) = 1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp
  | swapLP1 sK mask op i₀ hi₀ ho =>
    apply le_of_eq; apply hsame; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .proj1 i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .proj1) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .proj1 - wireWeight (mask i₀) (op i₀) = -1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp; ring
  | swapQ2R sK mask op i₀ hi₀ ho =>
    apply le_of_eq; apply hsame; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .rightFact i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .rightFact) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .rightFact - wireWeight (mask i₀) (op i₀) = -1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp; ring
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    apply le_of_eq; apply hsame; unfold phiNet
    have hupd : (fun i => wireWeight (mask i) (Function.update op i₀ .proj2 i)) =
        Function.update (fun i => wireWeight (mask i) (op i)) i₀ (wireWeight (mask i₀) .proj2) := by
      funext i; by_cases hi : i = i₀
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hupd, sum_update_int]
    have hw : wireWeight (mask i₀) .proj2 - wireWeight (mask i₀) (op i₀) = 1 := by
      rw [ho]; cases mask i₀ <;> rfl
    rw [hw]; simp
  | swapSet sK sW mask op S hS hmask hop =>
    set st1 : OpState (5 * t + 1) := ⟨sK, sW, mask, op⟩
    set st2 : OpState (5 * t + 1) := ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, op⟩
    have hphi : phiNet st2 = phiNet st1 +
        (if sW then -((S.card : ℤ) - 1) else ((S.card : ℤ) - 1)) :=
      phiNet_swapSet sK sW mask op S hmask hop
    have hwin := swapSet_window_bounds st1 hp S hmask hop
    set param : ℕ := if sK then countA st1 else countB st1
    set L : ℤ := if sK then (param : ℤ) - (5 * (t : ℤ) + 1) else -(param : ℤ)
    have hparam_le : S.card + param ≤ 5 * t + 1 := by
      cases sK
      · exact (hwin.1 rfl).1
      · exact (hwin.2 rfl).1
    have hbounds : (sW = false → L ≤ phiNet st1 ∧ phiNet st1 ≤ L + (5 * (t : ℤ) + 1) - (S.card : ℤ)) ∧
        (sW = true → L + (S.card : ℤ) - 1 ≤ phiNet st1 ∧ phiNet st1 ≤ L + (5 * (t : ℤ) + 1) - 1) := by
      cases sK
      · have hL : L = -(countB st1 : ℤ) := by simp [L, param]
        rw [hL]
        have h0 := hwin.1 rfl
        constructor
        · intro hw; rcases h0.2.1 hw with ⟨h1, h2⟩; push_cast at h1 h2; constructor <;> linarith
        · intro hw; rcases h0.2.2 hw with ⟨h1, h2⟩; push_cast at h1 h2; constructor <;> linarith
      · have hL : L = (countA st1 : ℤ) - (5 * (t : ℤ) + 1) := by simp [L, param]
        rw [hL]
        have h1 := hwin.2 rfl
        constructor
        · intro hw; rcases h1.2.1 hw with ⟨h1', h2'⟩; push_cast at h1' h2'; constructor <;> linarith
        · intro hw; rcases h1.2.2 hw with ⟨h1', h2'⟩; push_cast at h1' h2'; constructor <;> linarith
    rcases hℱ S hS with hcard1 | hcard3 | hcard4
    · -- `|S| = 1`: `phiNet` unchanged!
      apply le_of_eq; apply hsame
      rw [hphi, hcard1]; cases sW <;> simp
    · -- `|S| = 3 * t + 2`: `phiNet` shifts by `±(3t + 1)`, so `lyapP` is invariant and dead-zone stays dead!
      have hP_eq : lyapP t (phiNet st2) = lyapP t (phiNet st1) := by
        rw [hphi, hcard3]
        cases sW
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : ((3 * t + 2 : ℕ) : ℤ) - 1 = 3 * (t : ℤ) + 1 := by push_cast; ring
          rw [this]; exact lyapP_add_d1 t _
        · simp only [↓reduceIte]
          have : phiNet st1 + -(((3 * t + 2 : ℕ) : ℤ) - 1) = phiNet st1 - (3 * (t : ℤ) + 1) := by
            push_cast; ring
          rw [this]; exact lyapP_sub_d1 t _
      unfold lyapQ
      rw [hP_eq]
      suffices htag : lyapTag t st2 ≤ lyapTag t st1 by linarith
      unfold lyapTag
      dsimp only
      rw [hA, hB]
      change (if t ≤ param then (0 : ℤ) else
          if phiNet st2 < L + (t : ℤ) ∨ (L + 3 * (t : ℤ) + 1 ≤ phiNet st2 ∧ phiNet st2 ≤ L + 4 * (t : ℤ))
          then 0 else 1) ≤
        (if t ≤ param then (0 : ℤ) else
          if phiNet st1 < L + (t : ℤ) ∨ (L + 3 * (t : ℤ) + 1 ≤ phiNet st1 ∧ phiNet st1 ≤ L + 4 * (t : ℤ))
          then 0 else 1)
      by_cases hpt : t ≤ param
      · simp [hpt]
      · simp only [hpt, ↓reduceIte]
        by_cases hdead1 : phiNet st1 < L + (t : ℤ) ∨
            (L + 3 * (t : ℤ) + 1 ≤ phiNet st1 ∧ phiNet st1 ≤ L + 4 * (t : ℤ))
        · simp only [hdead1, ↓reduceIte]
          have hdead2 : phiNet st2 < L + (t : ℤ) ∨
              (L + 3 * (t : ℤ) + 1 ≤ phiNet st2 ∧ phiNet st2 ≤ L + 4 * (t : ℤ)) := by
            cases sW
            · rcases hbounds.1 rfl with ⟨hlo, hhi⟩
              rw [hcard3] at hhi
              have hphi' : phiNet st2 = phiNet st1 + (3 * (t : ℤ) + 1) := by
                rw [hphi, hcard3]; simp; ring
              rcases hdead1 with hlt | ⟨h1, h2⟩
              · right; omega
              · omega
            · rcases hbounds.2 rfl with ⟨hlo, hhi⟩
              rw [hcard3] at hlo
              have hphi' : phiNet st2 = phiNet st1 - (3 * (t : ℤ) + 1) := by
                rw [hphi, hcard3]; simp; ring
              rcases hdead1 with hlt | ⟨h1, h2⟩
              · omega
              · left; omega
          split_ifs; omega
        · simp only [hdead1, ↓reduceIte]
          split_ifs <;> omega
    · -- `|S| = 4 * t + 2`: `param < t` forced! `+(4t+1)` uses One-Way Wall; `-(4t+1)` drops tag `1 → 0`!
      have hparam_lt : param < t := by omega
      have hpt : ¬ t ≤ param := by omega
      cases sW
      · -- `sW = false`: `phiNet st2 = phiNet st1 + (4t + 1)`
        rcases hbounds.1 rfl with ⟨hlo, hhi⟩
        rw [hcard4] at hhi
        have hphi' : phiNet st2 = phiNet st1 + (4 * (t : ℤ) + 1) := by
          rw [hphi, hcard4]; simp; ring
        have hwinP : (-((t : ℤ) - 1) ≤ phiNet st1 ∧ phiNet st1 ≤ (t : ℤ) - 1) ∨
            (-(5 * (t : ℤ) + 1) ≤ phiNet st1 ∧ phiNet st1 ≤ -(3 * (t : ℤ) + 3)) := by
          cases sK
          · left
            have hL : L = -(param : ℤ) := by simp [L]
            rw [hL] at hlo hhi; omega
          · right
            have hL : L = (param : ℤ) - (5 * (t : ℤ) + 1) := by simp [L]
            rw [hL] at hlo hhi; omega
        have hP' : lyapP t (phiNet st2) = lyapP t (phiNet st1) - 1 := by
          rw [hphi']; exact lyapP_add_d2_eq_sub_one t ht _ hwinP
        have htag1 : lyapTag t st1 = 0 := by
          unfold lyapTag; dsimp only
          change (if t ≤ param then (0 : ℤ) else
            if phiNet st1 < L + (t : ℤ) ∨ (L + 3 * (t : ℤ) + 1 ≤ phiNet st1 ∧ phiNet st1 ≤ L + 4 * (t : ℤ))
            then 0 else 1) = 0
          split_ifs <;> omega
        have htag2 := (lyapTag_bounds t st2).2
        unfold lyapQ; linarith
      · -- `sW = true`: `phiNet st2 = phiNet st1 - (4t + 1)`
        rcases hbounds.2 rfl with ⟨hlo, hhi⟩
        rw [hcard4] at hlo
        have hphi' : phiNet st2 = phiNet st1 - (4 * (t : ℤ) + 1) := by
          rw [hphi, hcard4]; simp; ring
        have hP' : lyapP t (phiNet st2) ≤ lyapP t (phiNet st1) + 1 := by
          rw [hphi']; exact lyapP_sub_d2_le_add_one t _
        have htag1 : lyapTag t st1 = 1 := by
          unfold lyapTag; dsimp only
          change (if t ≤ param then (0 : ℤ) else
            if phiNet st1 < L + (t : ℤ) ∨ (L + 3 * (t : ℤ) + 1 ≤ phiNet st1 ∧ phiNet st1 ≤ L + 4 * (t : ℤ))
            then 0 else 1) = 1
          split_ifs <;> omega
        have htag2 : lyapTag t st2 = 0 := by
          unfold lyapTag; dsimp only
          rw [hA, hB]
          change (if t ≤ param then (0 : ℤ) else
            if phiNet st2 < L + (t : ℤ) ∨ (L + 3 * (t : ℤ) + 1 ≤ phiNet st2 ∧ phiNet st2 ≤ L + 4 * (t : ℤ))
            then 0 else 1) = 0
          split_ifs <;> omega
        unfold lyapQ; linarith

/-- Every `swapK` step (`st₂.sK ≠ st₁.sK`) increases `lyapQ` by AT MOST `+1`. -/
lemma lyapQ_step_K (t : ℕ) {ℱ : Finset (Finset (Fin (5 * t + 1)))}
    {st₁ st₂ : OpState (5 * t + 1)} (h : OpSwapStep ℱ st₁ st₂) (hisK : st₂.sK ≠ st₁.sK) :
    lyapQ t st₂ ≤ lyapQ t st₁ + 1 := by
  have hphi : phiNet st₂ = phiNet st₁ := by
    cases h with
    | swapK12 sW op =>
      unfold phiNet
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, wireWeight_true_eq_succ,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; ring
    | swapK21 sW op =>
      unfold phiNet
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, wireWeight_true_eq_succ,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; ring
    | _ => exact absurd rfl hisK
  have hb1 := lyapTag_bounds t st₁
  have hb2 := lyapTag_bounds t st₂
  unfold lyapQ; rw [hphi]; linarith

lemma lyapQ_start (t : ℕ) (ht : 3 ≤ t) :
    lyapQ t (opStart (5 * t + 1)) = 1 := by
  unfold lyapQ lyapP lyapTag
  dsimp only
  rw [phiNet_start, countB_start]
  have hsK : (opStart (5 * t + 1)).sK = false := rfl
  rw [hsK]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : (3 * (0 : ℤ) + 1) % (3 * (t : ℤ) + 1) = 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  split_ifs <;> omega

lemma lyapQ_goal (t : ℕ) (ht : 3 ≤ t) :
    lyapQ t (opGoal (5 * t + 1)) = 3 * (t : ℤ) := by
  unfold lyapQ lyapP lyapTag
  dsimp only
  rw [phiNet_goal, countA_goal]
  have hsK : (opGoal (5 * t + 1)).sK = true := rfl
  rw [hsK]
  simp only [↓reduceIte]
  have h1 : (3 * (-1 : ℤ) + 1) % (3 * (t : ℤ) + 1) = 3 * (t : ℤ) - 1 := by
    have heq : 3 * (-1 : ℤ) + 1 = (3 * (t : ℤ) - 1) + (3 * (t : ℤ) + 1) * (-1) := by ring
    rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]
  split_ifs <;> omega

/-- **Unbounded Round-Complexity Lower Bound (`opSwap_round_lower_bound`):**
For EVERY `t ≥ 3` and EVERY family `ℱ` on `diamondGraph (5 * t + 1)` whose set cardinalities lie
in `{1, 3t + 2, 4t + 2}`, EVERY `OpSwap` derivation from `opStart` to `opGoal` MUST perform at
least `3 * t - 1` `swapK` transitions! -/
theorem opSwap_round_lower_bound (t : ℕ) (ht : 3 ≤ t)
    (ℱ : Finset (Finset (Fin (5 * t + 1))))
    (hℱ : ∀ S ∈ ℱ, S.card = 1 ∨ S.card = 3 * t + 2 ∨ S.card = 4 * t + 2)
    (r : ℕ) (hpath : OpSwapLe ℱ r (opStart (5 * t + 1)) (opGoal (5 * t + 1))) :
    3 * t - 1 ≤ r := by
  have hind : ∀ {r' : ℕ} {st₁ st₂ : OpState (5 * t + 1)},
      OpSwapLe ℱ r' st₁ st₂ → PhasePure st₁ → lyapQ t st₂ ≤ lyapQ t st₁ + (r' : ℤ) := by
    intro r' st₁ st₂ hp hpur
    induction hp with
    | refl _ _ => omega
    | step_nonK h hnoK _ ih =>
      have h1 := lyapQ_noninc_nonK t ht ℱ hℱ h hnoK hpur
      have h2 := ih (phasePure_step h hpur)
      linarith
    | step_K h hisK _ ih =>
      have h1 := lyapQ_step_K t h hisK
      have h2 := ih (phasePure_step h hpur)
      push_cast; linarith
  have hbound := hind hpath (phasePure_start (5 * t + 1))
  rw [lyapQ_start t ht, lyapQ_goal t ht] at hbound
  omega

end RoundLowerBound

/-! ### Part 4: Exact Symmetric Phase Lifting, `(6t - 3)`-`swapK` Upper Bound, & No Constant-Round Cutoff -/

section UnboundedRoundUpperBound

/-- Full symmetric `{1, m₁, m₂}` family on `Fin k`. -/
def symFamily (k m₁ m₂ : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter fun S : Finset (Fin k) => S.card = 1 ∨ S.card = m₁ ∨ S.card = m₂

lemma mem_symFamily_of_card {k m₁ m₂ : ℕ} (S : Finset (Fin k))
    (hc : S.card = 1 ∨ S.card = m₁ ∨ S.card = m₂) : S ∈ symFamily k m₁ m₂ := by
  simp [symFamily, hc]

lemma singleton_mem_symFamily {k m₁ m₂ : ℕ} (i : Fin k) :
    ({i} : Finset (Fin k)) ∈ symFamily k m₁ m₂ :=
  mem_symFamily_of_card {i} (Or.inl (Finset.card_singleton i))

/-- Canonical `sK = false` state with:
- `[0, c04)`: `(false, .rightFact)`
- `[c04, B)`: `(false, .proj2)`
- `[B, B + c10)`: `(true, .free)`
- `[B + c10, k)`: `(false, .free)` -/
def baseState0 (k B : ℕ) (sW : Bool) (c10 c04 : ℕ) : OpState k where
  sK := false
  sW := sW
  mask i := decide (B ≤ i.val ∧ i.val < B + c10)
  op i := if i.val < c04 then .rightFact else if i.val < B then .proj2 else .free

/-- Canonical `sK = true` state with:
- `[0, k - A - c00)`: `(true, .free)`
- `[k - A - c00, k - A)`: `(false, .free)`
- `[k - A, k - c13)`: `(true, .proj1)`
- `[k - c13, k)`: `(true, .leftFact)` -/
def baseState1 (k A : ℕ) (sW : Bool) (c00 c13 : ℕ) : OpState k where
  sK := true
  sW := sW
  mask i := decide (¬ (k - A - c00 ≤ i.val ∧ i.val < k - A))
  op i := if i.val < k - A then .free else if i.val < k - c13 then .proj1 else .leftFact

private lemma opState_eq {k : ℕ} {a b : OpState k}
    (h1 : a.sK = b.sK) (h2 : a.sW = b.sW)
    (h3 : ∀ i, a.mask i = b.mask i) (h4 : ∀ i, a.op i = b.op i) : a = b := by
  cases a; cases b; simp only [OpState.mk.injEq] at *; exact ⟨h1, h2, funext h3, funext h4⟩

lemma baseState0_start (k : ℕ) : baseState0 k 0 false 0 0 = opStart k :=
  opState_eq rfl rfl (fun _ => by simp [baseState0, opStart]) (fun _ => by simp [baseState0, opStart])

lemma baseState1_goal (k : ℕ) : baseState1 k 0 true 0 0 = opGoal k :=
  opState_eq rfl rfl (fun _ => by simp [baseState1, opGoal]) (fun _ => by simp [baseState1, opGoal])

/-- Helper: cardinality of an interval filter `{i : Fin k | a ≤ i.val ∧ i.val < b}` for `a ≤ b ≤ k`. -/
private lemma card_fin_interval {k a b : ℕ} (_hab : a ≤ b) (hbk : b ≤ k) :
    (Finset.univ.filter fun i : Fin k => a ≤ i.val ∧ i.val < b).card = b - a := by
  have heq : (Finset.univ.filter fun i : Fin k => a ≤ i.val ∧ i.val < b) =
      (Finset.Ico a b).attach.image (fun x => ⟨x.val, lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hbk⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨i.val, Finset.mem_Ico.mpr ⟨h1, h2⟩, Fin.ext rfl⟩
    · rintro ⟨x, hx, hxi⟩
      have hval : x = i.val := congrArg Fin.val hxi
      subst hval; exact Finset.mem_Ico.mp hx
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Ico]
  · intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)

/-- Single-step oscillation primitives on `baseState0`. -/
private lemma baseState0_inc_c10 {k m₁ m₂ B c10 c04 : ℕ} (h : B + c10 < k) (hc04 : c04 ≤ B) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState0 k B false c10 c04) (baseState0 k B true (c10 + 1) c04) := by
  let i₀ : Fin k := ⟨B + c10, h⟩
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    false false (baseState0 k B false c10 c04).mask (baseState0 k B false c10 c04).op
    {i₀} (singleton_mem_symFamily i₀)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp [baseState0, i₀])
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState0, i₀]
      split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState0, Bool.not_false]
  by_cases hi : i = i₀
  · subst hi; simp [i₀]
  · have hne : i.val ≠ B + c10 := fun hval => hi (Fin.ext hval)
    simp only [Finset.mem_singleton, hi, ↓reduceIte, decide_eq_decide]
    omega

private lemma baseState0_dec_c10 {k m₁ m₂ B c10 c04 : ℕ}
    (h1 : 0 < c10) (h2 : B + c10 ≤ k) (hc04 : c04 ≤ B) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState0 k B true c10 c04) (baseState0 k B false (c10 - 1) c04) := by
  let i₀ : Fin k := ⟨B + c10 - 1, by omega⟩
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    false true (baseState0 k B true c10 c04).mask (baseState0 k B true c10 c04).op
    {i₀} (singleton_mem_symFamily i₀)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState0, i₀, decide_eq_true_eq]; omega)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState0, i₀]
      split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState0, Bool.not_true]
  by_cases hi : i = i₀
  · subst hi; simp only [i₀, Finset.mem_singleton, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not]; omega
  · have hne : i.val ≠ B + c10 - 1 := fun hval => hi (Fin.ext hval)
    simp only [Finset.mem_singleton, hi, ↓reduceIte, decide_eq_decide]
    omega

private lemma baseState0_inc_c04 {k m₁ m₂ B c10 c04 : ℕ} (h1 : c04 < B) (h2 : B ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState0 k B true c10 c04) (baseState0 k B false c10 (c04 + 1)) := by
  let i₀ : Fin k := ⟨c04, by omega⟩
  have hstep := OpSwapStep.swapQ2R (ℱ := symFamily k m₁ m₂)
    false (baseState0 k B true c10 c04).mask (baseState0 k B true c10 c04).op
    i₀ (singleton_mem_symFamily i₀)
    (by simp only [baseState0, i₀]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl (fun _ => rfl) ?_
  intro i
  dsimp only [baseState0]
  by_cases hi : i = i₀
  · subst hi; simp [Function.update, i₀]
  · have hne : i.val ≠ c04 := fun hval => hi (Fin.ext hval)
    simp only [Function.update, hi, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

private lemma baseState0_dec_c04 {k m₁ m₂ B c10 c04 : ℕ} (h1 : 0 < c04) (h2 : c04 ≤ B) (h3 : B ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState0 k B false c10 c04) (baseState0 k B true c10 (c04 - 1)) := by
  let i₀ : Fin k := ⟨c04 - 1, by omega⟩
  have hstep := OpSwapStep.swapRQ2 (ℱ := symFamily k m₁ m₂)
    false (baseState0 k B false c10 c04).mask (baseState0 k B false c10 c04).op
    i₀ (singleton_mem_symFamily i₀)
    (by simp only [baseState0, i₀]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl (fun _ => rfl) ?_
  intro i
  dsimp only [baseState0]
  by_cases hi : i = i₀
  · subst hi; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
  · have hne : i.val ≠ c04 - 1 := fun hval => hi (Fin.ext hval)
    simp only [Function.update, hi, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

/-- Single-step oscillation primitives on `baseState1`. -/
private lemma baseState1_inc_c00 {k m₁ m₂ A c00 c13 : ℕ} (h : c00 + A < k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState1 k A true c00 c13) (baseState1 k A false (c00 + 1) c13) := by
  let i₀ : Fin k := ⟨k - A - c00 - 1, by omega⟩
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    true true (baseState1 k A true c00 c13).mask (baseState1 k A true c00 c13).op
    {i₀} (singleton_mem_symFamily i₀)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState1, i₀, decide_eq_true_eq]; omega)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState1, i₀]
      split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState1, Bool.not_true]
  by_cases hi : i = i₀
  · subst hi; simp only [i₀, Finset.mem_singleton, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not, not_not]; omega
  · have hne : i.val ≠ k - A - c00 - 1 := fun hval => hi (Fin.ext hval)
    simp only [Finset.mem_singleton, hi, ↓reduceIte, decide_eq_decide]
    omega

private lemma baseState1_dec_c00 {k m₁ m₂ A c00 c13 : ℕ} (h1 : 0 < c00) (h2 : c00 + A ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState1 k A false c00 c13) (baseState1 k A true (c00 - 1) c13) := by
  let i₀ : Fin k := ⟨k - A - c00, by omega⟩
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    true false (baseState1 k A false c00 c13).mask (baseState1 k A false c00 c13).op
    {i₀} (singleton_mem_symFamily i₀)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState1, i₀, decide_eq_false_iff_not, not_not]; omega)
    (fun i hi => by
      rw [Finset.mem_singleton.mp hi]; simp only [baseState1, i₀]
      split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState1, Bool.not_false]
  by_cases hi : i = i₀
  · subst hi; simp only [i₀, Finset.mem_singleton, ↓reduceIte, Bool.not_false, decide_eq_true_eq]; omega
  · have hne : i.val ≠ k - A - c00 := fun hval => hi (Fin.ext hval)
    simp only [Finset.mem_singleton, hi, ↓reduceIte, decide_eq_decide]
    omega

private lemma baseState1_inc_c13 {k m₁ m₂ A c00 c13 : ℕ} (h1 : c13 < A) (h2 : A ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState1 k A false c00 c13) (baseState1 k A true c00 (c13 + 1)) := by
  let i₀ : Fin k := ⟨k - c13 - 1, by omega⟩
  have hstep := OpSwapStep.swapP1L (ℱ := symFamily k m₁ m₂)
    true (baseState1 k A false c00 c13).mask (baseState1 k A false c00 c13).op
    i₀ (singleton_mem_symFamily i₀)
    (by simp only [baseState1, i₀]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl (fun _ => rfl) ?_
  intro i
  dsimp only [baseState1]
  by_cases hi : i = i₀
  · subst hi; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
  · have hne : i.val ≠ k - c13 - 1 := fun hval => hi (Fin.ext hval)
    simp only [Function.update, hi, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

private lemma baseState1_dec_c13 {k m₁ m₂ A c00 c13 : ℕ} (h1 : 0 < c13) (h2 : c13 ≤ A) (h3 : A ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState1 k A true c00 c13) (baseState1 k A false c00 (c13 - 1)) := by
  let i₀ : Fin k := ⟨k - c13, by omega⟩
  have hstep := OpSwapStep.swapLP1 (ℱ := symFamily k m₁ m₂)
    true (baseState1 k A true c00 c13).mask (baseState1 k A true c00 c13).op
    i₀ (singleton_mem_symFamily i₀)
    (by simp only [baseState1, i₀]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl (fun _ => rfl) ?_
  intro i
  dsimp only [baseState1]
  by_cases hi : i = i₀
  · subst hi; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
  · have hne : i.val ≠ k - c13 := fun hval => hi (Fin.ext hval)
    simp only [Function.update, hi, ↓reduceDIte]
    split_ifs <;> first | rfl | omega

/-- Exact `set+(m)` and `set-(m)` transitions on `baseState0`. -/
private lemma baseState0_set_add {k m₁ m₂ B c10 c04 m : ℕ}
    (hm : m = m₁ ∨ m = m₂) (h : B + c10 + m ≤ k) (hc04 : c04 ≤ B) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState0 k B false c10 c04) (baseState0 k B true (c10 + m) c04) := by
  let S : Finset (Fin k) := Finset.univ.filter fun i => B + c10 ≤ i.val ∧ i.val < B + c10 + m
  have hS : S ∈ symFamily k m₁ m₂ := by
    apply mem_symFamily_of_card
    have hcard : S.card = m := by
      simpa [S] using card_fin_interval (k := k) (a := B + c10) (b := B + c10 + m) (by omega) h
    rw [hcard]; exact Or.inr hm
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    false false (baseState0 k B false c10 c04).mask (baseState0 k B false c10 c04).op S hS
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState0, decide_eq_false_iff_not]; omega)
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState0]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState0, Bool.not_false]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, Bool.not_false, decide_eq_true_eq]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  · simp only [hi, ↓reduceIte, decide_eq_decide]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega

private lemma baseState0_set_sub {k m₁ m₂ B c10 c04 m : ℕ}
    (hm : m = m₁ ∨ m = m₂) (h1 : m ≤ c10) (h2 : B + c10 ≤ k) (hc04 : c04 ≤ B) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState0 k B true c10 c04) (baseState0 k B false (c10 - m) c04) := by
  let S : Finset (Fin k) := Finset.univ.filter fun i => B + c10 - m ≤ i.val ∧ i.val < B + c10
  have hS : S ∈ symFamily k m₁ m₂ := by
    apply mem_symFamily_of_card
    have hcard : S.card = m := by
      have hc := card_fin_interval (k := k) (a := B + c10 - m) (b := B + c10) (by omega) h2
      simpa [S, show B + c10 - (B + c10 - m) = m by omega] using hc
    rw [hcard]; exact Or.inr hm
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    false true (baseState0 k B true c10 c04).mask (baseState0 k B true c10 c04).op S hS
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState0, decide_eq_true_eq]; omega)
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState0]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState0, Bool.not_true]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  · simp only [hi, ↓reduceIte, decide_eq_decide]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega

/-- Exact `set+(m)` and `set-(m)` transitions on `baseState1`. -/
private lemma baseState1_set_add {k m₁ m₂ A c00 c13 m : ℕ}
    (hm : m = m₁ ∨ m = m₂) (h1 : m ≤ c00) (h2 : c00 + A ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState1 k A false c00 c13) (baseState1 k A true (c00 - m) c13) := by
  let S : Finset (Fin k) := Finset.univ.filter fun i => k - A - c00 ≤ i.val ∧ i.val < k - A - c00 + m
  have hS : S ∈ symFamily k m₁ m₂ := by
    apply mem_symFamily_of_card
    have hcard : S.card = m := by
      simpa [S] using card_fin_interval (k := k) (a := k - A - c00) (b := k - A - c00 + m)
        (by omega) (by omega)
    rw [hcard]; exact Or.inr hm
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    true false (baseState1 k A false c00 c13).mask (baseState1 k A false c00 c13).op S hS
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState1, decide_eq_false_iff_not, not_not]; omega)
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState1]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState1, Bool.not_false]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, Bool.not_false, decide_eq_true_eq]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  · simp only [hi, ↓reduceIte, decide_eq_decide]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega

private lemma baseState1_set_sub {k m₁ m₂ A c00 c13 m : ℕ}
    (hm : m = m₁ ∨ m = m₂) (h : c00 + m + A ≤ k) :
    OpSwapStep (symFamily k m₁ m₂)
      (baseState1 k A true c00 c13) (baseState1 k A false (c00 + m) c13) := by
  let S : Finset (Fin k) := Finset.univ.filter fun i => k - A - c00 - m ≤ i.val ∧ i.val < k - A - c00
  have hS : S ∈ symFamily k m₁ m₂ := by
    apply mem_symFamily_of_card
    have hcard : S.card = m := by
      have hc := card_fin_interval (k := k) (a := k - A - c00 - m) (b := k - A - c00)
        (by omega) (by omega)
      simpa [S, show k - A - c00 - (k - A - c00 - m) = m by omega] using hc
    rw [hcard]; exact Or.inr hm
  have hstep := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂)
    true true (baseState1 k A true c00 c13).mask (baseState1 k A true c00 c13).op S hS
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState1, decide_eq_true_eq]; omega)
    (fun i hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [baseState1]; split_ifs <;> first | rfl | omega)
  refine Eq.mpr (congrArg (OpSwapStep (symFamily k m₁ m₂) _) ?_) hstep
  refine opState_eq rfl rfl ?_ (fun _ => rfl)
  intro i
  dsimp only [baseState1, Bool.not_true]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, Bool.not_true, decide_eq_false_iff_not, not_not]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega
  · simp only [hi, ↓reduceIte, decide_eq_decide]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    omega

/-- Any two `baseState0` states with the same `(B, φ)` are mutually reachable in `OpSwapStep`. -/
private lemma baseState0_adjust {k m₁ m₂ B : ℕ}
    {sW₁ sW₂ : Bool} {c10₁ c04₁ c10₂ c04₂ : ℕ}
    (h1 : B + c10₁ ≤ k) (h2 : c04₁ ≤ B) (h3 : B + c10₂ ≤ k) (h4 : c04₂ ≤ B)
    (hphi : (c10₁ : ℤ) - (c04₁ : ℤ) - (if sW₁ then 1 else 0) =
            (c10₂ : ℤ) - (c04₂ : ℤ) - (if sW₂ then 1 else 0)) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState0 k B sW₁ c10₁ c04₁) (baseState0 k B sW₂ c10₂ c04₂) := by
  -- Helper: shift `(c10, c04)` simultaneously up by `+d` or down by `-d`
  have hup : ∀ (sW : Bool) (d a b : ℕ), B + (a + d) ≤ k → b + d ≤ B →
      Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
        (baseState0 k B sW a b) (baseState0 k B sW (a + d) (b + d)) := by
    intro sW d
    induction d with
    | zero => intro _ _ _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro a b ha hb
      have h1' : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
          (baseState0 k B sW a b) (baseState0 k B sW (a + 1) (b + 1)) := by
        cases sW
        · exact (Relation.ReflTransGen.single (baseState0_inc_c10 (by omega) (by omega))).tail
            (baseState0_inc_c04 (by omega) (by omega))
        · exact (Relation.ReflTransGen.single (baseState0_inc_c04 (by omega) (by omega))).tail
            (baseState0_inc_c10 (by omega) (by omega))
      have h2' := ih (a + 1) (b + 1) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using h1'.trans h2'
  have hdn : ∀ (sW : Bool) (d a b : ℕ), B + a ≤ k → b ≤ B → d ≤ a → d ≤ b →
      Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
        (baseState0 k B sW a b) (baseState0 k B sW (a - d) (b - d)) := by
    intro sW d
    induction d with
    | zero => intro _ _ _ _ _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro a b ha hb hda hdb
      have h1' : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
          (baseState0 k B sW a b) (baseState0 k B sW (a - 1) (b - 1)) := by
        cases sW
        · exact (Relation.ReflTransGen.single (baseState0_dec_c04 (by omega) hb (by omega))).tail
            (baseState0_dec_c10 (by omega) ha (by omega))
        · exact (Relation.ReflTransGen.single (baseState0_dec_c10 (by omega) ha hb)).tail
            (baseState0_dec_c04 (by omega) hb (by omega))
      have h2' := ih (a - 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
      simpa [Nat.sub_sub, Nat.add_comm 1 d] using h1'.trans h2'
  cases sW₁ <;> cases sW₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hphi
  · -- both false: `c10₁ - c04₁ = c10₂ - c04₂`
    by_cases hle : c10₁ ≤ c10₂
    · have hd : c04₂ = c04₁ + (c10₂ - c10₁) := by omega
      have h := hup false (c10₂ - c10₁) c10₁ c04₁ (by omega) (by omega)
      simpa [Nat.add_sub_cancel' hle, ← hd] using h
    · have hd : c04₂ = c04₁ - (c10₁ - c10₂) := by omega
      have h := hdn false (c10₁ - c10₂) c10₁ c04₁ h1 h2 (by omega) (by omega)
      simpa [show c10₁ - (c10₁ - c10₂) = c10₂ by omega, ← hd] using h
  · -- false → true: `c10₁ - c04₁ = c10₂ - c04₂ - 1`
    by_cases hinc : B + c10₁ < k
    · have hs := Relation.ReflTransGen.single (baseState0_inc_c10 (m₁ := m₁) (m₂ := m₂) (c04 := c04₁) hinc h2)
      by_cases hle : c10₁ + 1 ≤ c10₂
      · have hd : c04₂ = c04₁ + (c10₂ - (c10₁ + 1)) := by omega
        have h := hup true (c10₂ - (c10₁ + 1)) (c10₁ + 1) c04₁ (by omega) (by omega)
        exact hs.trans (by simpa [Nat.add_sub_cancel' hle, ← hd] using h)
      · have hd : c04₂ = c04₁ - (c10₁ + 1 - c10₂) := by omega
        have h := hdn true (c10₁ + 1 - c10₂) (c10₁ + 1) c04₁ (by omega) h2 (by omega) (by omega)
        exact hs.trans (by simpa [show c10₁ + 1 - (c10₁ + 1 - c10₂) = c10₂ by omega, ← hd] using h)
    · -- `B + c10₁ = k`, so `c10₂ ≤ c10₁` forces `c04₁ ≥ 1`!
      have hc04 : 0 < c04₁ := by omega
      have hs := Relation.ReflTransGen.single (baseState0_dec_c04 (k := k) (m₁ := m₁) (m₂ := m₂) (c10 := c10₁) hc04 h2 (by omega))
      have hle : c10₂ ≤ c10₁ := by omega
      have hd : c04₂ = (c04₁ - 1) - (c10₁ - c10₂) := by omega
      have h := hdn true (c10₁ - c10₂) c10₁ (c04₁ - 1) h1 (by omega) (by omega) (by omega)
      exact hs.trans (by simpa [show c10₁ - (c10₁ - c10₂) = c10₂ by omega, ← hd] using h)
  · -- true → false: `c10₁ - c04₁ - 1 = c10₂ - c04₂`
    by_cases hdec : 0 < c10₁
    · have hs := Relation.ReflTransGen.single (baseState0_dec_c10 (m₁ := m₁) (m₂ := m₂) (c04 := c04₁) hdec h1 h2)
      by_cases hle : c10₁ - 1 ≤ c10₂
      · have hd : c04₂ = c04₁ + (c10₂ - (c10₁ - 1)) := by omega
        have h := hup false (c10₂ - (c10₁ - 1)) (c10₁ - 1) c04₁ (by omega) (by omega)
        exact hs.trans (by simpa [Nat.add_sub_cancel' hle, ← hd] using h)
      · have hd : c04₂ = c04₁ - (c10₁ - 1 - c10₂) := by omega
        have h := hdn false (c10₁ - 1 - c10₂) (c10₁ - 1) c04₁ (by omega) h2 (by omega) (by omega)
        exact hs.trans (by simpa [show c10₁ - 1 - (c10₁ - 1 - c10₂) = c10₂ by omega, ← hd] using h)
    · -- `c10₁ = 0`, so `c04₁ < B`!
      have hc04 : c04₁ < B := by omega
      have hs := Relation.ReflTransGen.single (baseState0_inc_c04 (k := k) (m₁ := m₁) (m₂ := m₂) (c10 := c10₁) hc04 (by omega))
      have hd : c04₂ = (c04₁ + 1) + c10₂ := by omega
      have h := hup false c10₂ 0 (c04₁ + 1) (by omega) (by omega)
      have hc10z : c10₁ = 0 := by omega
      subst hc10z
      exact hs.trans (by simpa [← hd] using h)
  · -- both true: `c10₁ - c04₁ = c10₂ - c04₂`
    by_cases hle : c10₁ ≤ c10₂
    · have hd : c04₂ = c04₁ + (c10₂ - c10₁) := by omega
      have h := hup true (c10₂ - c10₁) c10₁ c04₁ (by omega) (by omega)
      simpa [Nat.add_sub_cancel' hle, ← hd] using h
    · have hd : c04₂ = c04₁ - (c10₁ - c10₂) := by omega
      have h := hdn true (c10₁ - c10₂) c10₁ c04₁ h1 h2 (by omega) (by omega)
      simpa [show c10₁ - (c10₁ - c10₂) = c10₂ by omega, ← hd] using h

/-- Any two `baseState1` states with the same `(A, φ)` are mutually reachable in `OpSwapStep`. -/
private lemma baseState1_adjust {k m₁ m₂ A : ℕ}
    {sW₁ sW₂ : Bool} {c00₁ c13₁ c00₂ c13₂ : ℕ}
    (h1 : c00₁ + A ≤ k) (h2 : c13₁ ≤ A) (h3 : c00₂ + A ≤ k) (h4 : c13₂ ≤ A)
    (hphi : (c13₁ : ℤ) - (c00₁ : ℤ) - (if sW₁ then 1 else 0) =
            (c13₂ : ℤ) - (c00₂ : ℤ) - (if sW₂ then 1 else 0)) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState1 k A sW₁ c00₁ c13₁) (baseState1 k A sW₂ c00₂ c13₂) := by
  have hup : ∀ (sW : Bool) (d a b : ℕ), (a + d) + A ≤ k → b + d ≤ A →
      Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
        (baseState1 k A sW a b) (baseState1 k A sW (a + d) (b + d)) := by
    intro sW d
    induction d with
    | zero => intro _ _ _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro a b ha hb
      have h1' : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
          (baseState1 k A sW a b) (baseState1 k A sW (a + 1) (b + 1)) := by
        cases sW
        · exact (Relation.ReflTransGen.single (baseState1_inc_c13 (by omega) (by omega))).tail
            (baseState1_inc_c00 (by omega))
        · exact (Relation.ReflTransGen.single (baseState1_inc_c00 (by omega))).tail
            (baseState1_inc_c13 (by omega) (by omega))
      have h2' := ih (a + 1) (b + 1) (by omega) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 d] using h1'.trans h2'
  have hdn : ∀ (sW : Bool) (d a b : ℕ), a + A ≤ k → b ≤ A → d ≤ a → d ≤ b →
      Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
        (baseState1 k A sW a b) (baseState1 k A sW (a - d) (b - d)) := by
    intro sW d
    induction d with
    | zero => intro _ _ _ _ _ _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro a b ha hb hda hdb
      have h1' : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
          (baseState1 k A sW a b) (baseState1 k A sW (a - 1) (b - 1)) := by
        cases sW
        · exact (Relation.ReflTransGen.single (baseState1_dec_c00 (by omega) ha)).tail
            (baseState1_dec_c13 (by omega) hb (by omega))
        · exact (Relation.ReflTransGen.single (baseState1_dec_c13 (by omega) hb (by omega))).tail
            (baseState1_dec_c00 (by omega) ha)
      have h2' := ih (a - 1) (b - 1) (by omega) (by omega) (by omega) (by omega)
      simpa [Nat.sub_sub, Nat.add_comm 1 d] using h1'.trans h2'
  cases sW₁ <;> cases sW₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hphi
  · by_cases hle : c00₁ ≤ c00₂
    · have hd : c13₂ = c13₁ + (c00₂ - c00₁) := by omega
      have h := hup false (c00₂ - c00₁) c00₁ c13₁ (by omega) (by omega)
      simpa [Nat.add_sub_cancel' hle, ← hd] using h
    · have hd : c13₂ = c13₁ - (c00₁ - c00₂) := by omega
      have h := hdn false (c00₁ - c00₂) c00₁ c13₁ h1 h2 (by omega) (by omega)
      simpa [show c00₁ - (c00₁ - c00₂) = c00₂ by omega, ← hd] using h
  · -- false → true: `c13₁ - c00₁ = c13₂ - c00₂ - 1`
    by_cases hdec : 0 < c00₁
    · have hs := Relation.ReflTransGen.single (baseState1_dec_c00 (m₁ := m₁) (m₂ := m₂) (c13 := c13₁) hdec h1)
      by_cases hle : c00₁ - 1 ≤ c00₂
      · have hd : c13₂ = c13₁ + (c00₂ - (c00₁ - 1)) := by omega
        have h := hup true (c00₂ - (c00₁ - 1)) (c00₁ - 1) c13₁ (by omega) (by omega)
        exact hs.trans (by simpa [Nat.add_sub_cancel' hle, ← hd] using h)
      · have hd : c13₂ = c13₁ - (c00₁ - 1 - c00₂) := by omega
        have h := hdn true (c00₁ - 1 - c00₂) (c00₁ - 1) c13₁ (by omega) h2 (by omega) (by omega)
        exact hs.trans (by simpa [show c00₁ - 1 - (c00₁ - 1 - c00₂) = c00₂ by omega, ← hd] using h)
    · have hc13 : c13₁ < A := by omega
      have hs := Relation.ReflTransGen.single (baseState1_inc_c13 (k := k) (m₁ := m₁) (m₂ := m₂) (c00 := c00₁) hc13 (by omega))
      have hd : c13₂ = (c13₁ + 1) + c00₂ := by omega
      have h := hup true c00₂ 0 (c13₁ + 1) (by omega) (by omega)
      have hc00z : c00₁ = 0 := by omega
      subst hc00z
      exact hs.trans (by simpa [← hd] using h)
  · -- true → false: `c13₁ - c00₁ - 1 = c13₂ - c00₂`
    by_cases hinc : c00₁ + A < k
    · have hs := Relation.ReflTransGen.single (baseState1_inc_c00 (m₁ := m₁) (m₂ := m₂) (c13 := c13₁) hinc)
      by_cases hle : c00₁ + 1 ≤ c00₂
      · have hd : c13₂ = c13₁ + (c00₂ - (c00₁ + 1)) := by omega
        have h := hup false (c00₂ - (c00₁ + 1)) (c00₁ + 1) c13₁ (by omega) (by omega)
        exact hs.trans (by simpa [Nat.add_sub_cancel' hle, ← hd] using h)
      · have hd : c13₂ = c13₁ - (c00₁ + 1 - c00₂) := by omega
        have h := hdn false (c00₁ + 1 - c00₂) (c00₁ + 1) c13₁ (by omega) h2 (by omega) (by omega)
        exact hs.trans (by simpa [show c00₁ + 1 - (c00₁ + 1 - c00₂) = c00₂ by omega, ← hd] using h)
    · have hc13 : 0 < c13₁ := by omega
      have hs := Relation.ReflTransGen.single (baseState1_dec_c13 (k := k) (m₁ := m₁) (m₂ := m₂) (c00 := c00₁) hc13 h2 (by omega))
      have hle : c00₂ ≤ c00₁ := by omega
      have hd : c13₂ = (c13₁ - 1) - (c00₁ - c00₂) := by omega
      have h := hdn false (c00₁ - c00₂) c00₁ (c13₁ - 1) h1 (by omega) (by omega) (by omega)
      exact hs.trans (by simpa [show c00₁ - (c00₁ - c00₂) = c00₂ by omega, ← hd] using h)
  · by_cases hle : c00₁ ≤ c00₂
    · have hd : c13₂ = c13₁ + (c00₂ - c00₁) := by omega
      have h := hup true (c00₂ - c00₁) c00₁ c13₁ (by omega) (by omega)
      simpa [Nat.add_sub_cancel' hle, ← hd] using h
    · have hd : c13₂ = c13₁ - (c00₁ - c00₂) := by omega
      have h := hdn true (c00₁ - c00₂) c00₁ c13₁ h1 h2 (by omega) (by omega)
      simpa [show c00₁ - (c00₁ - c00₂) = c00₂ by omega, ← hd] using h

/-- Helper: bulk `insProj1` on `[lo, hi)` when `mask = false` and `op = .free` on `[lo, hi)`. -/
private lemma bulk_insProj1 {k m₁ m₂ : ℕ} (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
    (lo hi : ℕ) (hhi : hi ≤ k)
    (hm : ∀ i : Fin k, lo ≤ i.val → i.val < hi → mask i = false)
    (ho : ∀ i : Fin k, lo ≤ i.val → i.val < hi → op i = .free) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      ⟨sK, sW, mask, op⟩
      ⟨sK, sW, mask, fun i => if lo ≤ i.val ∧ i.val < hi then .proj1 else op i⟩ := by
  induction hi generalizing op with
  | zero =>
    have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < 0 then OpKind.proj1 else op i) = op := by
      funext i; simp
    rw [heq]
  | succ hi ih =>
    by_cases hle : lo ≤ hi
    · have h1 := ih op (by omega) (fun i h1 h2 => hm i h1 (by omega)) (fun i h1 h2 => ho i h1 (by omega))
      let i₀ : Fin k := ⟨hi, by omega⟩
      have hstep := OpSwapStep.insProj1 (ℱ := symFamily k m₁ m₂) sK sW mask
        (fun i => if lo ≤ i.val ∧ i.val < hi then .proj1 else op i) i₀
        (hm i₀ hle (Nat.lt_succ_self hi))
        (by simp [i₀, ho i₀ hle (Nat.lt_succ_self hi)])
      refine h1.tail ?_
      convert hstep using 1
      congr 1; funext i
      by_cases hix : i = i₀
      · subst hix; simp [Function.update, i₀, hle]
      · have hne : i.val ≠ hi := fun hv => hix (Fin.ext hv)
        simp only [Function.update, hix, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    · have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < hi + 1 then OpKind.proj1 else op i) = op := by
        funext i; simp only [ite_eq_right_iff]; intro h; omega
      rw [heq]

/-- Helper: bulk `remProj1` on `[lo, hi)` when `mask = false` and `op = .proj1` on `[lo, hi)`. -/
private lemma bulk_remProj1 {k m₁ m₂ : ℕ} (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
    (lo hi : ℕ) (hhi : hi ≤ k)
    (hm : ∀ i : Fin k, lo ≤ i.val → i.val < hi → mask i = false)
    (ho : ∀ i : Fin k, lo ≤ i.val → i.val < hi → op i = .proj1) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      ⟨sK, sW, mask, op⟩
      ⟨sK, sW, mask, fun i => if lo ≤ i.val ∧ i.val < hi then .free else op i⟩ := by
  induction hi generalizing op with
  | zero =>
    have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < 0 then OpKind.free else op i) = op := by
      funext i; simp
    rw [heq]
  | succ hi ih =>
    by_cases hle : lo ≤ hi
    · have h1 := ih op (by omega) (fun i h1 h2 => hm i h1 (by omega)) (fun i h1 h2 => ho i h1 (by omega))
      let i₀ : Fin k := ⟨hi, by omega⟩
      have hstep := OpSwapStep.remProj1 (ℱ := symFamily k m₁ m₂) sK sW mask
        (fun i => if lo ≤ i.val ∧ i.val < hi then .free else op i) i₀
        (hm i₀ hle (Nat.lt_succ_self hi))
        (by simp [i₀, ho i₀ hle (Nat.lt_succ_self hi)])
      refine h1.tail ?_
      convert hstep using 1
      congr 1; funext i
      by_cases hix : i = i₀
      · subst hix; simp [Function.update, i₀, hle]
      · have hne : i.val ≠ hi := fun hv => hix (Fin.ext hv)
        simp only [Function.update, hix, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    · have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < hi + 1 then OpKind.free else op i) = op := by
        funext i; simp only [ite_eq_right_iff]; intro h; omega
      rw [heq]

/-- Helper: bulk `insProj2` on `[lo, hi)` when `mask = true` and `op = .free` on `[lo, hi)`. -/
private lemma bulk_insProj2 {k m₁ m₂ : ℕ} (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
    (lo hi : ℕ) (hhi : hi ≤ k)
    (hm : ∀ i : Fin k, lo ≤ i.val → i.val < hi → mask i = true)
    (ho : ∀ i : Fin k, lo ≤ i.val → i.val < hi → op i = .free) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      ⟨sK, sW, mask, op⟩
      ⟨sK, sW, mask, fun i => if lo ≤ i.val ∧ i.val < hi then .proj2 else op i⟩ := by
  induction hi generalizing op with
  | zero =>
    have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < 0 then OpKind.proj2 else op i) = op := by
      funext i; simp
    rw [heq]
  | succ hi ih =>
    by_cases hle : lo ≤ hi
    · have h1 := ih op (by omega) (fun i h1 h2 => hm i h1 (by omega)) (fun i h1 h2 => ho i h1 (by omega))
      let i₀ : Fin k := ⟨hi, by omega⟩
      have hstep := OpSwapStep.insProj2 (ℱ := symFamily k m₁ m₂) sK sW mask
        (fun i => if lo ≤ i.val ∧ i.val < hi then .proj2 else op i) i₀
        (hm i₀ hle (Nat.lt_succ_self hi))
        (by simp [i₀, ho i₀ hle (Nat.lt_succ_self hi)])
      refine h1.tail ?_
      convert hstep using 1
      congr 1; funext i
      by_cases hix : i = i₀
      · subst hix; simp [Function.update, i₀, hle]
      · have hne : i.val ≠ hi := fun hv => hix (Fin.ext hv)
        simp only [Function.update, hix, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    · have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < hi + 1 then OpKind.proj2 else op i) = op := by
        funext i; simp only [ite_eq_right_iff]; intro h; omega
      rw [heq]

/-- Helper: bulk `remProj2` on `[lo, hi)` when `mask = true` and `op = .proj2` on `[lo, hi)`. -/
private lemma bulk_remProj2 {k m₁ m₂ : ℕ} (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → OpKind)
    (lo hi : ℕ) (hhi : hi ≤ k)
    (hm : ∀ i : Fin k, lo ≤ i.val → i.val < hi → mask i = true)
    (ho : ∀ i : Fin k, lo ≤ i.val → i.val < hi → op i = .proj2) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      ⟨sK, sW, mask, op⟩
      ⟨sK, sW, mask, fun i => if lo ≤ i.val ∧ i.val < hi then .free else op i⟩ := by
  induction hi generalizing op with
  | zero =>
    have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < 0 then OpKind.free else op i) = op := by
      funext i; simp
    rw [heq]
  | succ hi ih =>
    by_cases hle : lo ≤ hi
    · have h1 := ih op (by omega) (fun i h1 h2 => hm i h1 (by omega)) (fun i h1 h2 => ho i h1 (by omega))
      let i₀ : Fin k := ⟨hi, by omega⟩
      have hstep := OpSwapStep.remProj2 (ℱ := symFamily k m₁ m₂) sK sW mask
        (fun i => if lo ≤ i.val ∧ i.val < hi then .free else op i) i₀
        (hm i₀ hle (Nat.lt_succ_self hi))
        (by simp [i₀, ho i₀ hle (Nat.lt_succ_self hi)])
      refine h1.tail ?_
      convert hstep using 1
      congr 1; funext i
      by_cases hix : i = i₀
      · subst hix; simp [Function.update, i₀, hle]
      · have hne : i.val ≠ hi := fun hv => hix (Fin.ext hv)
        simp only [Function.update, hix, ↓reduceDIte]
        split_ifs <;> first | rfl | omega
    · have heq : (fun i : Fin k => if lo ≤ i.val ∧ i.val < hi + 1 then OpKind.free else op i) = op := by
        funext i; simp only [ite_eq_right_iff]; intro h; omega
      rw [heq]

/-- Helper: `swapK12` transition from `baseState0 k B` to `baseState1 k A` when `φ < 0`
(`sW = true, c10 = 0, c04 ≤ B, B + A ≤ k, c04 + A < k` or `c04 = 0`). -/
private lemma baseState0_to_baseState1_neg {k m₁ m₂ B A c04 : ℕ}
    (hBA : B + A ≤ k) (hc04 : c04 ≤ B) (hspare : c04 = 0 ∨ c04 + A < k) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState0 k B true 0 c04) (baseState1 k A true c04 0) := by
  have h1 := bulk_insProj1 (m₁ := m₁) (m₂ := m₂) false true
    (baseState0 k B true 0 c04).mask (baseState0 k B true 0 c04).op (k - A) k le_rfl
    (fun i _ _ => by simp [baseState0])
    (fun i hlo _ => by simp only [baseState0]; split_ifs <;> first | rfl | omega)
  have hmask_all0 : (baseState0 k B true 0 c04).mask = fun _ => false := by
    funext i; simp [baseState0]
  let opMid : Fin k → OpKind := fun i =>
    if k - A ≤ i.val ∧ i.val < k then .proj1 else (baseState0 k B true 0 c04).op i
  have h2 : OpSwapStep (symFamily k m₁ m₂)
      ⟨false, true, (baseState0 k B true 0 c04).mask, opMid⟩
      ⟨true, true, fun _ => true, opMid⟩ := by
    rw [hmask_all0]; exact OpSwapStep.swapK12 true opMid
  have h3 := bulk_remProj2 (m₁ := m₁) (m₂ := m₂) true true (fun _ => true) opMid c04 B (by omega)
    (fun _ _ _ => rfl)
    (fun i hlo hhi => by simp only [opMid, baseState0]; split_ifs <;> first | rfl | omega)
  let stAfterRem : OpState k :=
    ⟨true, true, fun _ => true, fun i => if c04 ≤ i.val ∧ i.val < B then .free else opMid i⟩
  rcases hspare with rfl | hlt
  · refine (h1.tail h2).trans (by
      convert h3 using 1
      refine opState_eq rfl rfl (fun i => by simp [baseState1]) ?_
      intro i
      simp only [baseState1, opMid, baseState0, Nat.sub_zero, i.isLt, and_true]
      split_ifs <;> first | rfl | omega)
  · let loopSt (r : ℕ) (sW : Bool) : OpState k :=
      ⟨true, sW,
       fun i => decide (¬ (k - A - (c04 - r) ≤ i.val ∧ i.val < k - A)),
       fun i => if i.val < r then .rightFact else if i.val < k - A then .free else .proj1⟩
    have hstart_eq : stAfterRem = loopSt c04 true := by
      refine opState_eq rfl rfl (fun i => by simp [stAfterRem, loopSt]) ?_
      intro i
      simp only [stAfterRem, loopSt, opMid, baseState0, i.isLt, and_true]
      split_ifs <;> first | rfl | omega
    have hgoal_eq : loopSt 0 true = baseState1 k A true c04 0 := by
      refine opState_eq rfl rfl (fun i => by simp [loopSt, baseState1]) ?_
      intro i
      simp only [loopSt, baseState1, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      split_ifs <;> first | rfl | omega
    have hloop : ∀ r, r ≤ c04 →
        Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂)) (loopSt r true) (loopSt 0 true) := by
      intro r
      induction r with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr
        let j : Fin k := ⟨k - A - (c04 - (r + 1)) - 1, by omega⟩
        let i₀ : Fin k := ⟨r, by omega⟩
        have s1 := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂) true true
          (loopSt (r + 1) true).mask (loopSt (r + 1) true).op {j} (singleton_mem_symFamily j)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [loopSt, j, decide_eq_true_eq]; omega)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [loopSt, j]; split_ifs <;> first | rfl | omega)
        let mask' : Fin k → Bool := fun x => if x ∈ ({j} : Finset (Fin k)) then false else (loopSt (r + 1) true).mask x
        have hmask'_eq : mask' = (loopSt r true).mask := by
          funext x
          by_cases hx : x = j
          · subst hx
            simp only [mask', Finset.mem_singleton, ↓reduceIte, loopSt, j]
            rw [eq_comm, decide_eq_false_iff_not, not_not]; omega
          · have hxv : x.val ≠ k - A - (c04 - (r + 1)) - 1 := fun hv => hx (Fin.ext hv)
            simp only [mask', Finset.mem_singleton, hx, ↓reduceIte, loopSt, decide_eq_decide]; omega
        have s2 := OpSwapStep.swapRQ2 (ℱ := symFamily k m₁ m₂) true mask'
          (loopSt (r + 1) true).op i₀ (singleton_mem_symFamily i₀)
          (by simp only [loopSt, i₀]; split_ifs <;> first | rfl | omega)
        have s3 := OpSwapStep.remProj2 (ℱ := symFamily k m₁ m₂) true true mask'
          (Function.update (loopSt (r + 1) true).op i₀ .proj2) i₀
          (by rw [hmask'_eq]; simp only [loopSt, i₀, decide_eq_true_eq]; omega)
          (by simp [Function.update])
        have hstep3 : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
            (loopSt (r + 1) true) (loopSt r true) := by
          refine ((Relation.ReflTransGen.single s1).tail s2).tail ?_
          convert s3 using 1
          refine opState_eq rfl rfl (fun x => (congrFun hmask'_eq x).symm) ?_
          intro x
          dsimp only [loopSt]
          by_cases hx : x = i₀
          · subst hx; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
          · have hxv : x.val ≠ r := fun hv => hx (Fin.ext hv)
            simp only [Function.update, hx, ↓reduceDIte]
            split_ifs <;> first | rfl | omega
        exact hstep3.trans (ih (by omega))
    refine ((h1.tail h2).trans h3).trans ?_
    change Relation.ReflTransGen _ stAfterRem _
    rw [hstart_eq, ← hgoal_eq]
    exact hloop c04 le_rfl

/-- Helper: `swapK12` transition from `baseState0 k B` to `baseState1 k A` when `φ ≥ 0`
(`sW = false, c04 = 0, c10 = c03 ≤ A, B + A ≤ k, B + c03 < k`). -/
private lemma baseState0_to_baseState1_nonneg {k m₁ m₂ B A c03 : ℕ}
    (hBA : B + A ≤ k) (hc03 : c03 ≤ A) (hspare : c03 = 0 ∨ B + c03 < k) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState0 k B false c03 0) (baseState1 k A false 0 c03) := by
  let stReady : OpState k :=
    ⟨false, false, fun _ => false,
     fun i => if i.val < B then .proj2 else if i.val < k - c03 then .free else .leftFact⟩
  have hprep : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState0 k B false c03 0) stReady := by
    rcases hspare with rfl | hlt
    · have heq : baseState0 k B false 0 0 = stReady :=
        opState_eq rfl rfl (fun i => by simp [baseState0, stReady])
          (fun i => by simp only [baseState0, stReady, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, i.isLt])
      rw [heq]
    · by_cases hc0 : c03 = 0
      · subst hc0
        have heq : baseState0 k B false 0 0 = stReady :=
          opState_eq rfl rfl (fun i => by simp [baseState0, stReady])
            (fun i => by simp only [baseState0, stReady, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, i.isLt])
        rw [heq]
      · let tSt (r : ℕ) : OpState k :=
          ⟨false, true,
           fun i => decide (B ≤ i.val ∧ i.val < B + c03 - r + 1),
           fun i => if i.val < B then .proj2 else if i.val < k - r then .free else .leftFact⟩
        let lastI : Fin k := ⟨k - 1, by omega⟩
        have s0a := OpSwapStep.insProj1 (ℱ := symFamily k m₁ m₂) false false
          (baseState0 k B false c03 0).mask (baseState0 k B false c03 0).op lastI
          (by simp only [baseState0, lastI, decide_eq_false_iff_not]; omega)
          (by simp only [baseState0, lastI]; split_ifs <;> first | rfl | omega)
        have s0b := OpSwapStep.swapP1L (ℱ := symFamily k m₁ m₂) false
          (baseState0 k B false c03 0).mask
          (Function.update (baseState0 k B false c03 0).op lastI .proj1) lastI
          (singleton_mem_symFamily lastI) (by simp [Function.update])
        have hstep0 : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
            (baseState0 k B false c03 0) (tSt 1) := by
          refine (Relation.ReflTransGen.single s0a).tail ?_
          convert s0b using 1
          refine opState_eq rfl rfl
            (fun i => by simp only [tSt, baseState0, decide_eq_decide]; omega) ?_
          intro i
          dsimp only [tSt, baseState0]
          by_cases hi : i = lastI
          · subst hi; simp only [Function.update, ↓reduceDIte, lastI]; split_ifs <;> first | rfl | omega
          · have hv : i.val ≠ k - 1 := fun h => hi (Fin.ext h)
            have hlt' := i.isLt
            simp only [Function.update, hi, ↓reduceDIte, Nat.not_lt_zero]
            split_ifs <;> first | rfl | omega
        have hstep_r : ∀ r, 1 ≤ r → r < c03 →
            Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂)) (tSt r) (tSt (r + 1)) := by
          intro r hr1 hrc
          let j : Fin k := ⟨B + c03 - r, by omega⟩
          let i₀ : Fin k := ⟨k - (r + 1), by omega⟩
          have sa := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂) false true
            (tSt r).mask (tSt r).op {j} (singleton_mem_symFamily j)
            (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, j, decide_eq_true_eq]; omega)
            (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, j]; split_ifs <;> first | rfl | omega)
          let mask' : Fin k → Bool := fun x => if x ∈ ({j} : Finset (Fin k)) then false else (tSt r).mask x
          have hmask'_eq : mask' = (tSt (r + 1)).mask := by
            funext x
            by_cases hx : x = j
            · subst hx
              simp only [mask', Finset.mem_singleton, ↓reduceIte, tSt, j]
              rw [eq_comm, decide_eq_false_iff_not]; omega
            · have hv : x.val ≠ B + c03 - r := fun h => hx (Fin.ext h)
              simp only [mask', Finset.mem_singleton, hx, ↓reduceIte, tSt, decide_eq_decide]; omega
          have sb := OpSwapStep.insProj1 (ℱ := symFamily k m₁ m₂) false false mask' (tSt r).op i₀
            (by rw [hmask'_eq]; simp only [tSt, i₀, decide_eq_false_iff_not]; omega)
            (by simp only [tSt, i₀]; split_ifs <;> first | rfl | omega)
          have sc := OpSwapStep.swapP1L (ℱ := symFamily k m₁ m₂) false mask'
            (Function.update (tSt r).op i₀ .proj1) i₀
            (singleton_mem_symFamily i₀) (by simp [Function.update])
          refine ((Relation.ReflTransGen.single sa).tail sb).tail ?_
          convert sc using 1
          refine opState_eq rfl rfl (fun x => (congrFun hmask'_eq x).symm) ?_
          intro x
          dsimp only [tSt]
          by_cases hx : x = i₀
          · subst hx; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
          · have hv : x.val ≠ k - (r + 1) := fun h => hx (Fin.ext h)
            simp only [Function.update, hx, ↓reduceDIte]
            split_ifs <;> first | rfl | omega
        have hloop : ∀ r, 1 ≤ r → r ≤ c03 →
            Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂)) (tSt 1) (tSt r) := by
          intro r hr1 hrc
          induction r with
          | zero => omega
          | succ r ih =>
            by_cases hr0 : r = 0
            · subst hr0; exact Relation.ReflTransGen.refl
            · exact (ih (by omega) (by omega)).trans (hstep_r r (by omega) (by omega))
        let bI : Fin k := ⟨B, by omega⟩
        have sfin := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂) false true
          (tSt c03).mask (tSt c03).op {bI} (singleton_mem_symFamily bI)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, bI, decide_eq_true_eq]; omega)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, bI]; split_ifs <;> first | rfl | omega)
        have hfin : OpSwapStep (symFamily k m₁ m₂) (tSt c03) stReady := by
          convert sfin using 1
          refine opState_eq rfl rfl ?_ (fun _ => rfl)
          intro x
          dsimp only [stReady, tSt, Bool.not_true]
          by_cases hx : x = bI
          · subst hx; simp
          · have hv : x.val ≠ B := fun h => hx (Fin.ext h)
            simp only [Finset.mem_singleton, hx, ↓reduceIte]
            rw [eq_comm, decide_eq_false_iff_not]; omega
        exact (hstep0.trans (hloop c03 (by omega) le_rfl)).tail hfin
  have h1 := bulk_insProj1 (m₁ := m₁) (m₂ := m₂) false false stReady.mask stReady.op (k - A) (k - c03) (by omega)
    (fun _ _ _ => rfl)
    (fun i hlo hhi => by simp only [stReady]; split_ifs <;> first | rfl | omega)
  let opMid : Fin k → OpKind := fun i =>
    if k - A ≤ i.val ∧ i.val < k - c03 then .proj1 else stReady.op i
  have h2 := OpSwapStep.swapK12 (ℱ := symFamily k m₁ m₂) false opMid
  have h3 := bulk_remProj2 (m₁ := m₁) (m₂ := m₂) true false (fun _ => true) opMid 0 B (by omega)
    (fun _ _ _ => rfl)
    (fun i _ hhi => by simp only [opMid, stReady]; split_ifs <;> first | rfl | omega)
  refine hprep.trans ((h1.tail h2).trans ?_)
  convert h3 using 1
  refine opState_eq rfl rfl (fun i => by simp [baseState1]) ?_
  intro i
  simp only [baseState1, opMid, stReady]
  split_ifs <;> first | rfl | omega

/-- Helper: `swapK21` transition from `baseState1 k A` to `baseState0 k B` when `φ < 0`
(`sW = true, c13 = 0, c00 ≤ B, A + B ≤ k, A + c00 < k` or `c00 = 0`). -/
private lemma baseState1_to_baseState0_neg {k m₁ m₂ A B c00 : ℕ}
    (hAB : A + B ≤ k) (hc00 : c00 ≤ B) (hspare : c00 = 0 ∨ A + c00 < k) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState1 k A true c00 0) (baseState0 k B true 0 c00) := by
  let stReady : OpState k :=
    ⟨true, true, fun _ => true,
     fun i => if i.val < c00 then .rightFact else if i.val < k - A then .free else .proj1⟩
  have hprep : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState1 k A true c00 0) stReady := by
    rcases hspare with rfl | hlt
    · have heq : baseState1 k A true 0 0 = stReady :=
        opState_eq rfl rfl (fun i => by simp [baseState1, stReady])
          (fun i => by simp only [baseState1, stReady, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, i.isLt])
      rw [heq]
    · by_cases hc0 : c00 = 0
      · subst hc0
        have heq : baseState1 k A true 0 0 = stReady :=
          opState_eq rfl rfl (fun i => by simp [baseState1, stReady])
            (fun i => by simp only [baseState1, stReady, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, i.isLt])
        rw [heq]
      · let tSt (r : ℕ) : OpState k :=
          ⟨true, false,
           fun i => decide (¬ (k - A - c00 + r - 1 ≤ i.val ∧ i.val < k - A)),
           fun i => if i.val < r then .rightFact else if i.val < k - A then .free else .proj1⟩
        let zI : Fin k := ⟨0, by omega⟩
        have s0a := OpSwapStep.insProj2 (ℱ := symFamily k m₁ m₂) true true
          (baseState1 k A true c00 0).mask (baseState1 k A true c00 0).op zI
          (by simp only [baseState1, zI, decide_eq_true_eq]; omega)
          (by simp only [baseState1, zI]; split_ifs <;> first | rfl | omega)
        have s0b := OpSwapStep.swapQ2R (ℱ := symFamily k m₁ m₂) true
          (baseState1 k A true c00 0).mask
          (Function.update (baseState1 k A true c00 0).op zI .proj2) zI
          (singleton_mem_symFamily zI) (by simp [Function.update])
        have hstep0 : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
            (baseState1 k A true c00 0) (tSt 1) := by
          refine (Relation.ReflTransGen.single s0a).tail ?_
          convert s0b using 1
          refine opState_eq rfl rfl
            (fun i => by simp only [tSt, baseState1, decide_eq_decide]; omega) ?_
          intro i
          dsimp only [tSt, baseState1]
          by_cases hi : i = zI
          · subst hi; simp only [Function.update, ↓reduceDIte, zI]; split_ifs <;> first | rfl | omega
          · have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
            have hlt' := i.isLt
            simp only [Function.update, hi, ↓reduceDIte, Nat.sub_zero, hlt']
            split_ifs <;> first | rfl | omega
        have hstep_r : ∀ r, 1 ≤ r → r < c00 →
            Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂)) (tSt r) (tSt (r + 1)) := by
          intro r hr1 hrc
          let j : Fin k := ⟨k - A - c00 + r - 1, by omega⟩
          let i₀ : Fin k := ⟨r, by omega⟩
          have sa := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂) true false
            (tSt r).mask (tSt r).op {j} (singleton_mem_symFamily j)
            (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, j, decide_eq_false_iff_not, not_not]; omega)
            (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, j]; split_ifs <;> first | rfl | omega)
          let mask' : Fin k → Bool := fun x => if x ∈ ({j} : Finset (Fin k)) then true else (tSt r).mask x
          have hmask'_eq : mask' = (tSt (r + 1)).mask := by
            funext x
            by_cases hx : x = j
            · subst hx
              simp only [mask', Finset.mem_singleton, ↓reduceIte, tSt, j]
              rw [eq_comm, decide_eq_true_eq]; omega
            · have hv : x.val ≠ k - A - c00 + r - 1 := fun h => hx (Fin.ext h)
              simp only [mask', Finset.mem_singleton, hx, ↓reduceIte, tSt, decide_eq_decide]; omega
          have sb := OpSwapStep.insProj2 (ℱ := symFamily k m₁ m₂) true true mask' (tSt r).op i₀
            (by rw [hmask'_eq]; simp only [tSt, i₀, decide_eq_true_eq]; omega)
            (by simp only [tSt, i₀]; split_ifs <;> first | rfl | omega)
          have sc := OpSwapStep.swapQ2R (ℱ := symFamily k m₁ m₂) true mask'
            (Function.update (tSt r).op i₀ .proj2) i₀
            (singleton_mem_symFamily i₀) (by simp [Function.update])
          refine ((Relation.ReflTransGen.single sa).tail sb).tail ?_
          convert sc using 1
          refine opState_eq rfl rfl (fun x => (congrFun hmask'_eq x).symm) ?_
          intro x
          dsimp only [tSt]
          by_cases hx : x = i₀
          · subst hx; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
          · have hv : x.val ≠ r := fun h => hx (Fin.ext h)
            simp only [Function.update, hx, ↓reduceDIte]
            split_ifs <;> first | rfl | omega
        have hloop : ∀ r, 1 ≤ r → r ≤ c00 →
            Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂)) (tSt 1) (tSt r) := by
          intro r hr1 hrc
          induction r with
          | zero => omega
          | succ r ih =>
            by_cases hr0 : r = 0
            · subst hr0; exact Relation.ReflTransGen.refl
            · exact (ih (by omega) (by omega)).trans (hstep_r r (by omega) (by omega))
        let topJ : Fin k := ⟨k - A - 1, by omega⟩
        have sfin := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂) true false
          (tSt c00).mask (tSt c00).op {topJ} (singleton_mem_symFamily topJ)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, topJ, decide_eq_false_iff_not, not_not]; omega)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [tSt, topJ]; split_ifs <;> first | rfl | omega)
        have hfin : OpSwapStep (symFamily k m₁ m₂) (tSt c00) stReady := by
          convert sfin using 1
          refine opState_eq rfl rfl ?_ (fun _ => rfl)
          intro x
          dsimp only [stReady, tSt, Bool.not_false]
          by_cases hx : x = topJ
          · subst hx; simp
          · have hv : x.val ≠ k - A - 1 := fun h => hx (Fin.ext h)
            simp only [Finset.mem_singleton, hx, ↓reduceIte]
            rw [eq_comm, decide_eq_true_eq]; omega
        exact (hstep0.trans (hloop c00 (by omega) le_rfl)).tail hfin
  have h1 := bulk_insProj2 (m₁ := m₁) (m₂ := m₂) true true stReady.mask stReady.op c00 B (by omega)
    (fun _ _ _ => rfl)
    (fun i hlo hhi => by simp only [stReady]; split_ifs <;> first | rfl | omega)
  let opMid : Fin k → OpKind := fun i =>
    if c00 ≤ i.val ∧ i.val < B then .proj2 else stReady.op i
  have h2 := OpSwapStep.swapK21 (ℱ := symFamily k m₁ m₂) true opMid
  have h3 := bulk_remProj1 (m₁ := m₁) (m₂ := m₂) false true (fun _ => false) opMid (k - A) k le_rfl
    (fun _ _ _ => rfl)
    (fun i hlo _ => by simp only [opMid, stReady]; split_ifs <;> first | rfl | omega)
  refine hprep.trans ((h1.tail h2).trans ?_)
  convert h3 using 1
  refine opState_eq rfl rfl (fun i => by simp [baseState0]) ?_
  intro i
  simp only [baseState0, opMid, stReady, i.isLt, and_true]
  split_ifs <;> first | rfl | omega

/-- Helper: `swapK21` transition from `baseState1 k A` to `baseState0 k B` when `φ ≥ 0`
(`sW = false, c00 = 0, c13 ≤ A, A + B ≤ k, B + c13 < k` or `c13 = 0`). -/
private lemma baseState1_to_baseState0_nonneg {k m₁ m₂ A B c13 : ℕ}
    (hAB : A + B ≤ k) (hc13 : c13 ≤ A) (hspare : c13 = 0 ∨ B + c13 < k) :
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (baseState1 k A false 0 c13) (baseState0 k B false c13 0) := by
  have h1 := bulk_insProj2 (m₁ := m₁) (m₂ := m₂) true false
    (baseState1 k A false 0 c13).mask (baseState1 k A false 0 c13).op 0 B (by omega)
    (fun i _ _ => by simp [baseState1])
    (fun i _ hhi => by simp only [baseState1]; split_ifs <;> first | rfl | omega)
  have hmask_all1 : (baseState1 k A false 0 c13).mask = fun _ => true := by
    funext i; simp [baseState1]
  let opMid : Fin k → OpKind := fun i =>
    if 0 ≤ i.val ∧ i.val < B then .proj2 else (baseState1 k A false 0 c13).op i
  have h2 : OpSwapStep (symFamily k m₁ m₂)
      ⟨true, false, (baseState1 k A false 0 c13).mask, opMid⟩
      ⟨false, false, fun _ => false, opMid⟩ := by
    rw [hmask_all1]; exact OpSwapStep.swapK21 false opMid
  have h3 := bulk_remProj1 (m₁ := m₁) (m₂ := m₂) false false (fun _ => false) opMid (k - A) (k - c13) (by omega)
    (fun _ _ _ => rfl)
    (fun i hlo hhi => by simp only [opMid, baseState1]; split_ifs <;> first | rfl | omega)
  let stAfterRem : OpState k :=
    ⟨false, false, fun _ => false, fun i => if k - A ≤ i.val ∧ i.val < k - c13 then .free else opMid i⟩
  rcases hspare with rfl | hlt
  · refine (h1.tail h2).trans (by
      convert h3 using 1
      refine opState_eq rfl rfl (fun i => by simp [baseState0]) ?_
      intro i
      have hi := i.isLt
      simp only [baseState0, opMid, baseState1, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hi, Nat.zero_le, true_and, and_true]
      split_ifs <;> first | rfl | omega)
  · let loopSt (r : ℕ) : OpState k :=
      ⟨false, false,
       fun i => decide (B ≤ i.val ∧ i.val < B + (c13 - r)),
       fun i => if i.val < B then .proj2 else if i.val < k - r then .free else .leftFact⟩
    have hstart_eq : stAfterRem = loopSt c13 := by
      refine opState_eq rfl rfl (fun i => by simp [stAfterRem, loopSt]) ?_
      intro i
      have hi := i.isLt
      simp only [stAfterRem, loopSt, opMid, baseState1, Nat.zero_le, true_and]
      split_ifs <;> first | rfl | omega
    have hgoal_eq : loopSt 0 = baseState0 k B false c13 0 := by
      refine opState_eq rfl rfl (fun i => by simp [loopSt, baseState0]) ?_
      intro i
      simp only [loopSt, baseState0, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, i.isLt]
    have hloop : ∀ r, r ≤ c13 →
        Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂)) (loopSt r) (loopSt 0) := by
      intro r
      induction r with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr
        let j : Fin k := ⟨B + (c13 - (r + 1)), by omega⟩
        let i₀ : Fin k := ⟨k - (r + 1), by omega⟩
        have s1 := OpSwapStep.swapSet (ℱ := symFamily k m₁ m₂) false false
          (loopSt (r + 1)).mask (loopSt (r + 1)).op {j} (singleton_mem_symFamily j)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [loopSt, j, decide_eq_false_iff_not]; omega)
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; simp only [loopSt, j]; split_ifs <;> first | rfl | omega)
        let mask' : Fin k → Bool := fun x => if x ∈ ({j} : Finset (Fin k)) then true else (loopSt (r + 1)).mask x
        have hmask'_eq : mask' = (loopSt r).mask := by
          funext x
          by_cases hx : x = j
          · subst hx
            simp only [mask', Finset.mem_singleton, ↓reduceIte, loopSt, j]
            rw [eq_comm, decide_eq_true_eq]; omega
          · have hv : x.val ≠ B + (c13 - (r + 1)) := fun h => hx (Fin.ext h)
            simp only [mask', Finset.mem_singleton, hx, ↓reduceIte, loopSt, decide_eq_decide]; omega
        have s2 := OpSwapStep.swapLP1 (ℱ := symFamily k m₁ m₂) false mask'
          (loopSt (r + 1)).op i₀ (singleton_mem_symFamily i₀)
          (by simp only [loopSt, i₀]; split_ifs <;> first | rfl | omega)
        have s3 := OpSwapStep.remProj1 (ℱ := symFamily k m₁ m₂) false false mask'
          (Function.update (loopSt (r + 1)).op i₀ .proj1) i₀
          (by rw [hmask'_eq]; simp only [loopSt, i₀, decide_eq_false_iff_not]; omega)
          (by simp [Function.update])
        have hstep3 : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
            (loopSt (r + 1)) (loopSt r) := by
          refine ((Relation.ReflTransGen.single s1).tail s2).tail ?_
          convert s3 using 1
          refine opState_eq rfl rfl (fun x => (congrFun hmask'_eq x).symm) ?_
          intro x
          dsimp only [loopSt]
          by_cases hx : x = i₀
          · subst hx; simp only [Function.update, ↓reduceDIte, i₀]; split_ifs <;> first | rfl | omega
          · have hv : x.val ≠ k - (r + 1) := fun h => hx (Fin.ext h)
            simp only [Function.update, hx, ↓reduceDIte]
            split_ifs <;> first | rfl | omega
        exact hstep3.trans (ih (by omega))
    refine ((h1.tail h2).trans h3).trans ?_
    change Relation.ReflTransGen _ stAfterRem _
    rw [hstart_eq, ← hgoal_eq]
    exact hloop c13 le_rfl

/-- High-level phase reachability predicate on `(sK, param, φ)` for `symFamily k m₁ m₂`:
`PhaseReach k m₁ m₂ sK P φ` means some canonical `baseState` at `(sK, P, φ)` is reachable from
`opStart k` via `OpSwapStep (symFamily k m₁ m₂)`. -/
def Phase0Reach (k m₁ m₂ B : ℕ) (φ : ℤ) : Prop :=
  ∀ sW c10 c04, B + c10 ≤ k → c04 ≤ B →
    (c10 : ℤ) - (c04 : ℤ) - (if sW then 1 else 0) = φ →
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (opStart k) (baseState0 k B sW c10 c04)

def Phase1Reach (k m₁ m₂ A : ℕ) (φ : ℤ) : Prop :=
  ∀ sW c00 c13, c00 + A ≤ k → c13 ≤ A →
    (c13 : ℤ) - (c00 : ℤ) - (if sW then 1 else 0) = φ →
    Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (opStart k) (baseState1 k A sW c00 c13)

private lemma phase0Reach_of_one {k m₁ m₂ B : ℕ} {φ : ℤ}
    {sW : Bool} {c10 c04 : ℕ} (h1 : B + c10 ≤ k) (h2 : c04 ≤ B)
    (hphi : (c10 : ℤ) - (c04 : ℤ) - (if sW then 1 else 0) = φ)
    (hreach : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (opStart k) (baseState0 k B sW c10 c04)) :
    Phase0Reach k m₁ m₂ B φ := by
  intro sW' c10' c04' h1' h2' hphi'
  exact hreach.trans (baseState0_adjust h1 h2 h1' h2' (hphi.trans hphi'.symm))

private lemma phase1Reach_of_one {k m₁ m₂ A : ℕ} {φ : ℤ}
    {sW : Bool} {c00 c13 : ℕ} (h1 : c00 + A ≤ k) (h2 : c13 ≤ A)
    (hphi : (c13 : ℤ) - (c00 : ℤ) - (if sW then 1 else 0) = φ)
    (hreach : Relation.ReflTransGen (OpSwapStep (symFamily k m₁ m₂))
      (opStart k) (baseState1 k A sW c00 c13)) :
    Phase1Reach k m₁ m₂ A φ := by
  intro sW' c00' c13' h1' h2' hphi'
  exact hreach.trans (baseState1_adjust h1 h2 h1' h2' (hphi.trans hphi'.symm))

private lemma phase0_start (k m₁ m₂ : ℕ) : Phase0Reach k m₁ m₂ 0 0 :=
  phase0Reach_of_one (sW := false) (c10 := 0) (c04 := 0) (by omega) le_rfl (by simp)
    (by rw [baseState0_start])

private lemma phase0_add {k m₁ m₂ B m : ℕ} {φ : ℤ}
    (h : Phase0Reach k m₁ m₂ B φ) (hm : m = m₁ ∨ m = m₂)
    (hcap : B + m ≤ k) (hlo : -(B : ℤ) ≤ φ) (hhi : φ ≤ (k : ℤ) - B - m) :
    Phase0Reach k m₁ m₂ B (φ + (m : ℤ) - 1) := by
  let c10 : ℕ := if 0 ≤ φ then φ.toNat else 0
  let c04 : ℕ := if 0 ≤ φ then 0 else (-φ).toNat
  have hc10 : B + c10 + m ≤ k := by dsimp [c10]; split_ifs <;> omega
  have hc04 : c04 ≤ B := by dsimp [c04]; split_ifs <;> omega
  have hphi : (c10 : ℤ) - (c04 : ℤ) - (if false then 1 else 0) = φ := by
    dsimp [c10, c04]; split_ifs <;> simp <;> omega
  have hstep := baseState0_set_add (k := k) (m₁ := m₁) (m₂ := m₂) (B := B) (c10 := c10) (c04 := c04) hm hc10 hc04
  exact phase0Reach_of_one (sW := true) (c10 := c10 + m) (c04 := c04) (by omega) hc04
    (by push_cast; simp at hphi ⊢; linarith) ((h false c10 c04 (by omega) hc04 hphi).tail hstep)

private lemma phase0_sub {k m₁ m₂ B m : ℕ} {φ : ℤ}
    (h : Phase0Reach k m₁ m₂ B φ) (hm : m = m₁ ∨ m = m₂)
    (hcap : B + m ≤ k) (hlo : (m : ℤ) - B - 1 ≤ φ) (hhi : φ ≤ (k : ℤ) - B - 1) :
    Phase0Reach k m₁ m₂ B (φ - ((m : ℤ) - 1)) := by
  -- Want `c10 - c04 - 1 = φ`, `m ≤ c10 ≤ k - B`, `c04 ≤ B`
  let c10 : ℕ := if (m : ℤ) ≤ φ + 1 then (φ + 1).toNat else m
  let c04 : ℕ := if (m : ℤ) ≤ φ + 1 then 0 else ((m : ℤ) - (φ + 1)).toNat
  have hc10_ge : m ≤ c10 := by dsimp [c10]; split_ifs <;> omega
  have hc10_le : B + c10 ≤ k := by dsimp [c10]; split_ifs <;> omega
  have hc04 : c04 ≤ B := by dsimp [c04]; split_ifs <;> omega
  have hphi : (c10 : ℤ) - (c04 : ℤ) - (if true then 1 else 0) = φ := by
    dsimp [c10, c04]; split_ifs <;> simp <;> omega
  have hstep := baseState0_set_sub (k := k) (m₁ := m₁) (m₂ := m₂) (B := B) (c10 := c10) (c04 := c04) hm hc10_ge hc10_le hc04
  exact phase0Reach_of_one (sW := false) (c10 := c10 - m) (c04 := c04) (by omega) hc04
    (by simp at hphi ⊢; omega) ((h true c10 c04 hc10_le hc04 hphi).tail hstep)

private lemma phase1_add {k m₁ m₂ A m : ℕ} {φ : ℤ}
    (h : Phase1Reach k m₁ m₂ A φ) (hm : m = m₁ ∨ m = m₂)
    (hcap : A + m ≤ k) (hlo : (A : ℤ) - k ≤ φ) (hhi : φ ≤ (A : ℤ) - m) :
    Phase1Reach k m₁ m₂ A (φ + (m : ℤ) - 1) := by
  -- Want `c13 - c00 = φ`, `m ≤ c00 ≤ k - A`, `c13 ≤ A`
  let c00 : ℕ := if φ ≤ -(m : ℤ) then (-φ).toNat else m
  let c13 : ℕ := if φ ≤ -(m : ℤ) then 0 else (φ + (m : ℤ)).toNat
  have hc00_ge : m ≤ c00 := by dsimp [c00]; split_ifs <;> omega
  have hc00_le : c00 + A ≤ k := by dsimp [c00]; split_ifs <;> omega
  have hc13 : c13 ≤ A := by dsimp [c13]; split_ifs <;> omega
  have hphi : (c13 : ℤ) - (c00 : ℤ) - (if false then 1 else 0) = φ := by
    dsimp [c00, c13]; split_ifs <;> simp <;> omega
  have hstep := baseState1_set_add (k := k) (m₁ := m₁) (m₂ := m₂) (A := A) (c00 := c00) (c13 := c13) hm hc00_ge hc00_le
  exact phase1Reach_of_one (sW := true) (c00 := c00 - m) (c13 := c13) (by omega) hc13
    (by simp at hphi ⊢; omega) ((h false c00 c13 hc00_le hc13 hphi).tail hstep)

private lemma phase1_sub {k m₁ m₂ A m : ℕ} {φ : ℤ}
    (h : Phase1Reach k m₁ m₂ A φ) (hm : m = m₁ ∨ m = m₂)
    (hcap : A + m ≤ k) (hlo : (A : ℤ) + m - k - 1 ≤ φ) (hhi : φ ≤ (A : ℤ) - 1) :
    Phase1Reach k m₁ m₂ A (φ - ((m : ℤ) - 1)) := by
  -- Want `c13 - c00 - 1 = φ`, `c00 + m + A ≤ k`, `c13 ≤ A`
  let c13 : ℕ := if 0 ≤ φ + 1 then (φ + 1).toNat else 0
  let c00 : ℕ := if 0 ≤ φ + 1 then 0 else (-(φ + 1)).toNat
  have hc00 : c00 + m + A ≤ k := by dsimp [c00]; split_ifs <;> omega
  have hc13 : c13 ≤ A := by dsimp [c13]; split_ifs <;> omega
  have hphi : (c13 : ℤ) - (c00 : ℤ) - (if true then 1 else 0) = φ := by
    dsimp [c00, c13]; split_ifs <;> simp <;> omega
  have hstep := baseState1_set_sub (k := k) (m₁ := m₁) (m₂ := m₂) (A := A) (c00 := c00) (c13 := c13) hm hc00
  exact phase1Reach_of_one (sW := false) (c00 := c00 + m) (c13 := c13) (by omega) hc13
    (by push_cast; simp at hphi ⊢; linarith) ((h true c00 c13 (by omega) hc13 hphi).tail hstep)

private lemma phase0_to_phase1 {k m₁ m₂ B A : ℕ} {φ : ℤ}
    (h : Phase0Reach k m₁ m₂ B φ)
    (hBA : B + A ≤ k) (hlo : -(B : ℤ) - 1 ≤ φ) (hhi : φ ≤ (A : ℤ))
    (hstrict_hi : φ < (k : ℤ) - B) (hstrict_lo : (A : ℤ) - (k : ℤ) - 1 < φ) :
    Phase1Reach k m₁ m₂ A φ := by
  by_cases hneg : φ < 0
  · let c04 : ℕ := (-φ - 1).toNat
    have hc04 : c04 ≤ B := by dsimp [c04]; omega
    have hsp : c04 = 0 ∨ c04 + A < k := by dsimp [c04]; omega
    have hphi0 : ((0 : ℕ) : ℤ) - (c04 : ℤ) - (if true then 1 else 0) = φ := by dsimp [c04]; simp; omega
    have hphi1 : ((0 : ℕ) : ℤ) - (c04 : ℤ) - (if true then 1 else 0) = φ := hphi0
    exact phase1Reach_of_one (sW := true) (c00 := c04) (c13 := 0) (by omega) (Nat.zero_le A) hphi1
      ((h true 0 c04 (by omega) hc04 hphi0).trans (baseState0_to_baseState1_neg hBA hc04 hsp))
  · let c03 : ℕ := φ.toNat
    have hc03 : c03 ≤ A := by dsimp [c03]; omega
    have hsp : c03 = 0 ∨ B + c03 < k := by dsimp [c03]; omega
    have hphi0 : (c03 : ℤ) - ((0 : ℕ) : ℤ) - (if false then 1 else 0) = φ := by dsimp [c03]; simp; omega
    exact phase1Reach_of_one (sW := false) (c00 := 0) (c13 := c03) (by omega) hc03 hphi0
      ((h false c03 0 (by omega) (Nat.zero_le B) hphi0).trans (baseState0_to_baseState1_nonneg hBA hc03 hsp))

private lemma phase1_to_phase0 {k m₁ m₂ A B : ℕ} {φ : ℤ}
    (h : Phase1Reach k m₁ m₂ A φ)
    (hAB : A + B ≤ k) (hlo : -(B : ℤ) - 1 ≤ φ) (hhi : φ ≤ (A : ℤ))
    (hstrict_hi : φ < (k : ℤ) - B) (hstrict_lo : (A : ℤ) - (k : ℤ) - 1 < φ) :
    Phase0Reach k m₁ m₂ B φ := by
  by_cases hneg : φ < 0
  · let c00 : ℕ := (-φ - 1).toNat
    have hc00 : c00 ≤ B := by dsimp [c00]; omega
    have hsp : c00 = 0 ∨ A + c00 < k := by dsimp [c00]; omega
    have hphi1 : ((0 : ℕ) : ℤ) - (c00 : ℤ) - (if true then 1 else 0) = φ := by dsimp [c00]; simp; omega
    exact phase0Reach_of_one (sW := true) (c10 := 0) (c04 := c00) (by omega) hc00 hphi1
      ((h true c00 0 (by omega) (Nat.zero_le A) hphi1).trans (baseState1_to_baseState0_neg hAB hc00 hsp))
  · let c13 : ℕ := φ.toNat
    have hc13 : c13 ≤ A := by dsimp [c13]; omega
    have hsp : c13 = 0 ∨ B + c13 < k := by dsimp [c13]; omega
    have hphi1 : (c13 : ℤ) - ((0 : ℕ) : ℤ) - (if false then 1 else 0) = φ := by dsimp [c13]; simp; omega
    exact phase0Reach_of_one (sW := false) (c10 := c13) (c04 := 0) (by omega) (Nat.zero_le B) hphi1
      ((h false 0 c13 (by omega) hc13 hphi1).trans (baseState1_to_baseState0_nonneg hAB hc13 hsp))

/-- **Explicit `(6t - 3)`-`swapK` `+1`-Pumping Derivation (`opSwap_family_reachable`):**
For EVERY `t ≥ 3`, `diamondGraph (5 * t + 1)` with `symFamily (5 * t + 1) (3 * t + 2) (4 * t + 2)`
is `OpSwap`-reachable from `opStart` to `opGoal`! -/
theorem opSwap_family_reachable (t : ℕ) (ht : 3 ≤ t) :
    Relation.ReflTransGen (OpSwapStep (symFamily (5 * t + 1) (3 * t + 2) (4 * t + 2)))
      (opStart (5 * t + 1)) (opGoal (5 * t + 1)) := by
  set k := 5 * t + 1
  set m₁ := 3 * t + 2
  set m₂ := 4 * t + 2
  -- Pumping cycle: `(sK=0, B=0, φ=j) →* (sK=0, B=0, φ=j+1)` for every `0 ≤ j < t - 1`!
  have hpump : ∀ j : ℕ, j + 1 < t →
      Phase0Reach k m₁ m₂ 0 (j : ℤ) → Phase0Reach k m₁ m₂ 0 ((j + 1 : ℕ) : ℤ) := by
    intro j hj h0
    -- 1. `K12(A = j + 1)`: `(0, 0, j) → (1, j + 1, j)`
    have p1 : Phase1Reach k m₁ m₂ (j + 1) (j : ℤ) :=
      phase0_to_phase1 h0 (by omega) (by omega) (by omega) (by omega) (by omega)
    -- 2. `-(4t + 1)`: `φ = j - 4t - 1`
    have p2 : Phase1Reach k m₁ m₂ (j + 1) ((j : ℤ) - 4 * (t : ℤ) - 1) := by
      have h := phase1_sub p1 (m := m₂) (Or.inr rfl) (by omega) (by omega) (by omega)
      convert h using 1; dsimp [m₂]; ring
    -- 3. `+(3t + 1)`: `φ = j - t`
    have p3 : Phase1Reach k m₁ m₂ (j + 1) ((j : ℤ) - (t : ℤ)) := by
      have h := phase1_add p2 (m := m₁) (Or.inl rfl) (by omega) (by omega) (by omega)
      convert h using 1; dsimp [m₁]; ring
    -- 4. `K21(B = t - 1 - j)`: `(1, j + 1, j - t) → (0, t - 1 - j, j - t)`
    have p4 : Phase0Reach k m₁ m₂ (t - 1 - j) ((j : ℤ) - (t : ℤ)) :=
      phase1_to_phase0 p3 (by omega) (by omega) (by omega) (by omega) (by omega)
    -- 5. `K12(A = 0)`: `(0, t - 1 - j, j - t) → (1, 0, j - t)`
    have p5 : Phase1Reach k m₁ m₂ 0 ((j : ℤ) - (t : ℤ)) :=
      phase0_to_phase1 p4 (by omega) (by omega) (by omega) (by omega) (by omega)
    -- 6. `-(4t + 1)`: `φ = j - 5t - 1`
    have p6 : Phase1Reach k m₁ m₂ 0 ((j : ℤ) - 5 * (t : ℤ) - 1) := by
      have h := phase1_sub p5 (m := m₂) (Or.inr rfl) (by omega) (by omega) (by omega)
      convert h using 1; dsimp [m₂]; ring
    -- 7. `+(3t + 1)`: `φ = j - 2t`
    have p7 : Phase1Reach k m₁ m₂ 0 ((j : ℤ) - 2 * (t : ℤ)) := by
      have h := phase1_add p6 (m := m₁) (Or.inl rfl) (by omega) (by omega) (by omega)
      convert h using 1; dsimp [m₁]; ring
    -- 8. `K21(B = 2t - 1 - j)`: `(1, 0, j - 2t) → (0, 2t - 1 - j, j - 2t)`
    have p8 : Phase0Reach k m₁ m₂ (2 * t - 1 - j) ((j : ℤ) - 2 * (t : ℤ)) :=
      phase1_to_phase0 p7 (by omega) (by omega) (by omega) (by omega) (by omega)
    have p10 : Phase0Reach k m₁ m₂ 0 ((t : ℤ) + 1 + (j : ℤ)) := by
      by_cases hj0 : j = 0
      · subst hj0
        have q9 : Phase1Reach k m₁ m₂ (t + 2) (-2 * (t : ℤ)) :=
          phase0_to_phase1 (by simpa using p8) (by omega) (by omega) (by omega) (by omega) (by omega)
        have q10 : Phase1Reach k m₁ m₂ (t + 2) ((t : ℤ) + 1) := by
          have h := phase1_add q9 (m := m₁) (Or.inl rfl) (by omega) (by omega) (by omega)
          convert h using 1; dsimp [m₁]; ring
        have q11 : Phase0Reach k m₁ m₂ 0 ((t : ℤ) + 1) :=
          phase1_to_phase0 q10 (by omega) (by omega) (by omega) (by omega) (by omega)
        simpa using q11
      · have q8 : Phase0Reach k m₁ m₂ (2 * t - j) ((j : ℤ) - 2 * (t : ℤ)) :=
          phase1_to_phase0 p7 (by omega) (by omega) (by omega) (by omega) (by omega)
        have q9 : Phase0Reach k m₁ m₂ (2 * t - j) ((t : ℤ) + 1 + (j : ℤ)) := by
          have h := phase0_add q8 (m := m₁) (Or.inl rfl) (by omega) (by omega) (by omega)
          convert h using 1; dsimp [m₁]; ring
        have q10 : Phase1Reach k m₁ m₂ (t + 1 + j) ((t : ℤ) + 1 + (j : ℤ)) :=
          phase0_to_phase1 q9 (by omega) (by omega) (by omega) (by omega) (by omega)
        exact phase1_to_phase0 q10 (by omega) (by omega) (by omega) (by omega) (by omega)
    -- 11. `+(3t + 1)` at `B = 0`: `φ = 4t + 2 + j`
    have p11 : Phase0Reach k m₁ m₂ 0 (4 * (t : ℤ) + 2 + (j : ℤ)) := by
      have h := phase0_add p10 (m := m₁) (Or.inl rfl) (by omega) (by omega) (by omega)
      convert h using 1; dsimp [m₁]; ring
    -- 12. `-(4t + 1)` at `B = 0`: `φ = j + 1`!!
    have p12 : Phase0Reach k m₁ m₂ 0 ((j + 1 : ℕ) : ℤ) := by
      have h := phase0_sub p11 (m := m₂) (Or.inr rfl) (by omega) (by omega) (by omega)
      convert h using 1; dsimp [m₂]; ring
    exact p12
  -- Induct `j` from `0` to `t - 1`!
  have hreach_tm1 : ∀ j : ℕ, j ≤ t - 1 → Phase0Reach k m₁ m₂ 0 (j : ℤ) := by
    intro j
    induction j with
    | zero => intro _; simpa using phase0_start k m₁ m₂
    | succ j ih => intro hj; exact hpump j (by omega) (ih (by omega))
  have htm1 : Phase0Reach k m₁ m₂ 0 ((t - 1 : ℕ) : ℤ) := hreach_tm1 (t - 1) le_rfl
  -- Final exit from `(0, 0, t - 1)` to `(1, 0, -1)` in 3 `swapK`s!
  have f1 : Phase0Reach k m₁ m₂ 0 (4 * (t : ℤ)) := by
    have h := phase0_add htm1 (m := m₁) (Or.inl rfl) (by omega) (by omega) (by omega)
    convert h using 1; dsimp [m₁]; omega
  have f2 : Phase1Reach k m₁ m₂ (4 * t) (4 * (t : ℤ)) :=
    phase0_to_phase1 f1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have f3 : Phase0Reach k m₁ m₂ 1 (4 * (t : ℤ)) :=
    phase1_to_phase0 f2 (by omega) (by omega) (by omega) (by omega) (by omega)
  have f4 : Phase0Reach k m₁ m₂ 1 (-1 : ℤ) := by
    have h := phase0_sub f3 (m := m₂) (Or.inr rfl) (by omega) (by omega) (by omega)
    convert h using 1; dsimp [m₂]; ring
  have f5 : Phase1Reach k m₁ m₂ 0 (-1 : ℤ) :=
    phase0_to_phase1 f4 (by omega) (by omega) (by omega) (by omega) (by omega)
  simpa [baseState1_goal] using f5 true 0 0 (by omega) le_rfl (by simp)

/-- **Causal Identifiability of the Unbounded-Round Family (`opSwap_family_PGIdentifiable`):** -/
theorem opSwap_family_PGIdentifiable (t : ℕ) (ht : 3 ≤ t) :
    PGIdentifiable (diamondGraph (5 * t + 1))
      (diamondPremises (5 * t + 1) (symFamily (5 * t + 1) (3 * t + 2) (4 * t + 2)))
      {vE (5 * t + 1)} ∅ :=
  diamond_PGIdentifiable_of_OpSwap (by omega) _ (opSwap_family_reachable t ht)

/-- **NO CONSTANT-ROUND CUTOFF THEOREM (`opSwap_no_constant_round_cutoff`):**
For EVERY constant bound `R : ℕ`, there exists a `k`-branch diamond hypergraph `(k, ℱ)` that:
1. **CANNOT** be derived by `OpSwap` in `≤ R` `swapK` transitions (`¬ OpSwapLe ℱ R`),
2. **IS** derived by unbounded-round `OpSwap` (`Relation.ReflTransGen (OpSwapStep ℱ)`), and
3. **IS** `PGIdentifiable` over all finite domains!
Thus every fixed-round truncation `OpSwap_R` is STRICTLY WEAKER than unbounded `OpSwap`! -/
theorem opSwap_no_constant_round_cutoff (R : ℕ) :
    ∃ (k : ℕ) (ℱ : Finset (Finset (Fin k))),
      (¬ OpSwapLe ℱ R (opStart k) (opGoal k)) ∧
      Relation.ReflTransGen (OpSwapStep ℱ) (opStart k) (opGoal k) ∧
      PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let t := max 3 (R + 2)
  have ht : 3 ≤ t := le_max_left 3 (R + 2)
  refine ⟨5 * t + 1, symFamily (5 * t + 1) (3 * t + 2) (4 * t + 2), ?_,
    opSwap_family_reachable t ht, opSwap_family_PGIdentifiable t ht⟩
  intro hle
  have hlb := opSwap_round_lower_bound t ht (symFamily (5 * t + 1) (3 * t + 2) (4 * t + 2))
    (fun S hS => (Finset.mem_filter.mp hS).2) R hle
  omega

end UnboundedRoundUpperBound

end TCOpSwapCollapse
end Causality
