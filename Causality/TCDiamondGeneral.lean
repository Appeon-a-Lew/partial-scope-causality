import Causality.TCDiamondComplete

/-!
# General Diamond Frontier: Arbitrary-Depth `OpSwap` Collapse, Vector `BoxShift` No-Small-Sets Dichotomy, Branch-Erasure Lifting & No-`univ` Level-8 Witnesses (`TCDiamondGeneral`)

This module settles FOUR general structural questions on arbitrary-hypergraph diamond identifiability
(`diamondGraph k`, `diamondPremises k ℱ`, all finite dimensions, zero positivity/rank assumptions):

## Part 1: Arbitrary-Depth (`r`-Round) `OpSwap` & Exact Depth-1 Collapse Theorem
Formalizes unbounded-depth alternating generalized-inverse words on every wire `i : Fin k`:
- `g1 0 = G₁ B₁`, `g1 1 = G₁ B₂`, `g1 2 = G₁ B₂ G₂ B₁`, `g1 3 = G₁ B₂ G₂ B₁ G₁ B₂`, ...
- `g2 0 = G₂ B₂`, `g2 1 = G₂ B₁`, `g2 2 = G₂ B₁ G₁ B₂`, `g2 3 = G₂ B₁ G₁ B₂ G₂ B₁`, ...
1. **`iterOpSwap_signedTensor_eq`** & **`diamond_PGIdentifiable_of_IterOpSwap`**:
   Unconditional soundness of arbitrary-depth `IterOpSwapStep ℱ` over all finite dimensions.
2. **`iterOpSwap_iff_opSwap` (EXACT DEPTH-1 COLLAPSE THEOREM)**:
   For EVERY `k ≥ 1` and EVERY arbitrary hypergraph `ℱ : Finset (Finset (Fin k))`,
   arbitrary-depth `r`-round `IterOpSwap` derives the diamond target **if and only if**
   Depth-1 Level-8 `OpSwap` (`TCDiamondComplete.OpSwapStep`) already derives it!
   Proved via the explicit parity-quotient homomorphism `projectIterOp : IterOpKind → OpKind`.
   This rigorously proves that alternating single-anchor generalized-inverse word rewriting
   (`L_i R_i L_i ...`) produces **no infinite Level-9, 10, ... hierarchy** on `diamondGraph k`.

## Part 2: General `k`-Dimensional Vector `BoxShift[-1, 1]` & Exact No-Small-Sets Dichotomy
3. **`vectorBoxShift_not_PGIdentifiable`**:
   Lifts 1D scalar `BoxShift[-1, 1]` (`TCDiamondFrontier.boxShift_not_PGIdentifiable`) to arbitrary
   `k`-dimensional vector predicates `P : Bool → (Fin k → Fin 3) → Prop` on `{false, true} × {-1, 0, +1}^k`.
4. **`diamond_minSize_not_PGIdentifiable`** & **`diamond_minSize_PGIdentifiable_iff`**:
   For EVERY `k ≥ 1` and EVERY `1 ≤ s_min ≤ k`, let `ℱ_{≥ s_min} := {S : Finset (Fin k) | s_min ≤ S.card}`:
   ```
   PGIdentifiable (diamondGraph k) (diamondPremises k ℱ_{≥ s_min}) {vE k} ∅ ↔ 3 * s_min ≤ k
   ```
   Sharp at both extremes: when `3 * s_min ≤ k`, only 4 sets (`{P₀, P₁, P₂, P₀ ∪ P₂}`) suffice via
   `SwapStep`; when `k < 3 * s_min`, even ALL subsets of size `≥ s_min` fail via a 2-line
   `vectorBoxShift` invariant! Includes concrete corollaries `diamond4_ge2_not_PGIdentifiable`,
   `diamond5_ge2_not_PGIdentifiable`, `diamond6_ge3_not_PGIdentifiable`, `diamond6_ge2_PGIdentifiable`.

## Part 3: General Non-Singleton Branch-Erasure Lifting
5. **`diamond_not_PGIdentifiable_of_erase_branch`**:
   For EVERY `k ≥ 1`, `i₀ : Fin (k + 1)`, and `ℱ` with `{i₀} ∉ ℱ`: erasing branch `i₀`
   (`I i₀ := Unit`, `B₁ i₀ = B₂ i₀ = 1`) lifts ANY `k`-branch non-identifiability counterexample
   (including `M1, M2, M3` at `k = 4`) directly to `(k + 1)` branches!

## Part 4: Infinite Family of `MultiSplitLFS ⊊ OpSwap` Separations & First No-`univ` Level-8 Witness
6. **`diamond_mod_not_MultiSplitLFS`**:
   For EVERY `k ≥ 3`, `d ≥ 3` with `k % d ≠ 0` and `k % d ≠ 1`, and EVERY `ℱ` with
   `∀ S ∈ ℱ, S.card % d = 1 ∨ S = Finset.univ`: `¬ MultiSplitLFSPath (fun _ => {()}) J ℱ`
   for EVERY `J : Finset (Fin k)`. Simultaneously separates the entire infinite
   `(m - 1) ∣ (2k - 1) ∧ 3m < 2k + 2` family (`k = 8 m = 4`, `k = 11 m = 4`, `k = 13 m = 6`, ...)
   from Level-6 `MultiSplitLFS`!
7. **`diamond9_168_single_PGIdentifiable`**, **`diamond9_168_all_PGIdentifiable`**, and
   **`diamond9_168_all_not_MultiSplitLFS`**:
   First **no-`univ`** Level-8 `OpSwap` witness (`k = 9`, singletons + `{0..5}`, `{3..8}`, `{0..7}`,
   **zero `X_univ` premise**): provably `PGIdentifiable` via a 28-step `OpSwap` derivation, yet
   even with ALL 6-sets and ALL 8-sets (`102` premises), provably NOT derivable by `MultiSplitLFS`!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCDiamondGeneral

open CausalModel GeneralizedQ PartialScope TransferCalculus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCFourierObstruction
open TCGroupGaugeObstruction TCDiamondFrontier TCCyclicLRProj
open TCTNGenInv TCDiamondComplete

set_option linter.unusedSectionVars false

/-! ### Part 1: Arbitrary-Depth (`r`-Round) `OpSwap` Soundness & Exact Depth-1 Collapse -/

section IterOpSwapCalculus

/-- Arbitrary-depth alternating generalized-inverse operator kind on a single diamond branch:
- `free`: identity `I`
- `g1 d`: alternating word of depth `d` starting with `G₁`
  (`d = 0`: `G₁ B₁`; `d = 1`: `G₁ B₂`; `d = 2`: `G₁ B₂ G₂ B₁`; `d = 3`: `G₁ B₂ G₂ B₁ G₁ B₂`; ...)
- `g2 d`: alternating word of depth `d` starting with `G₂`
  (`d = 0`: `G₂ B₂`; `d = 1`: `G₂ B₁`; `d = 2`: `G₂ B₁ G₁ B₂`; `d = 3`: `G₂ B₁ G₁ B₂ G₂ B₁`; ...). -/
inductive IterOpKind where
  | free
  | g1 (depth : ℕ)
  | g2 (depth : ℕ)
  deriving DecidableEq, Repr

/-- Arbitrary-depth `OpSwap` state on `Fin k`. -/
structure IterOpState (k : ℕ) where
  sK : Bool
  sW : Bool
  mask : Fin k → Bool
  op : Fin k → IterOpKind

/-- **Arbitrary-Depth (`r`-Round) `OpSwap` Transition Relation (`IterOpSwapStep ℱ`):**
Allows all depth-1 moves PLUS unbounded-depth alternating steps `depth ↔ depth + 1`
on any singleton coordinate `{i₀} ∈ ℱ`! -/
inductive IterOpSwapStep {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    IterOpState k → IterOpState k → Prop
  | swapK (sK sW : Bool) (op : Fin k → IterOpKind) :
      IterOpSwapStep ℱ ⟨sK, sW, fun _ => sK, op⟩ ⟨!sK, sW, fun _ => !sK, op⟩
  | swapSet (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (S : Finset (Fin k)) (hS : S ∈ ℱ)
      (hmask : ∀ i ∈ S, mask i = sW) (hop : ∀ i ∈ S, op i = .free) :
      IterOpSwapStep ℱ ⟨sK, sW, mask, op⟩
        ⟨sK, !sW, fun i => if i ∈ S then !sW else mask i, op⟩
  | insProj1 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (hm : mask i₀ = false) (ho : op i₀ = .free) :
      IterOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ (.g1 0)⟩
  | remProj1 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (hm : mask i₀ = false) (ho : op i₀ = .g1 0) :
      IterOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .free⟩
  | insProj2 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (hm : mask i₀ = true) (ho : op i₀ = .free) :
      IterOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ (.g2 0)⟩
  | remProj2 (sK sW : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (hm : mask i₀ = true) (ho : op i₀ = .g2 0) :
      IterOpSwapStep ℱ ⟨sK, sW, mask, op⟩ ⟨sK, sW, mask, Function.update op i₀ .free⟩
  /-- Increment `g1 d ↦ g1 (d + 1)` using `{i₀} ∈ ℱ` (flips `sW` from `decide (d % 2 = 1)` to its negation). -/
  | stepUpG1 (sK : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (d : ℕ) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .g1 d) :
      IterOpSwapStep ℱ ⟨sK, decide (d % 2 = 1), mask, op⟩
        ⟨sK, !decide (d % 2 = 1), mask, Function.update op i₀ (.g1 (d + 1))⟩
  /-- Decrement `g1 (d + 1) ↦ g1 d` using `{i₀} ∈ ℱ`. -/
  | stepDownG1 (sK : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (d : ℕ) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .g1 (d + 1)) :
      IterOpSwapStep ℱ ⟨sK, !decide (d % 2 = 1), mask, op⟩
        ⟨sK, decide (d % 2 = 1), mask, Function.update op i₀ (.g1 d)⟩
  /-- Increment `g2 d ↦ g2 (d + 1)` using `{i₀} ∈ ℱ` (flips `sW` from `decide (d % 2 = 0)` to its negation). -/
  | stepUpG2 (sK : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (d : ℕ) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .g2 d) :
      IterOpSwapStep ℱ ⟨sK, decide (d % 2 = 0), mask, op⟩
        ⟨sK, !decide (d % 2 = 0), mask, Function.update op i₀ (.g2 (d + 1))⟩
  /-- Decrement `g2 (d + 1) ↦ g2 d` using `{i₀} ∈ ℱ`. -/
  | stepDownG2 (sK : Bool) (mask : Fin k → Bool) (op : Fin k → IterOpKind)
      (i₀ : Fin k) (d : ℕ) (hi₀ : ({i₀} : Finset (Fin k)) ∈ ℱ) (ho : op i₀ = .g2 (d + 1)) :
      IterOpSwapStep ℱ ⟨sK, !decide (d % 2 = 0), mask, op⟩
        ⟨sK, decide (d % 2 = 0), mask, Function.update op i₀ (.g2 d)⟩

/-- Parity-quotient homomorphism `projectIterOp : IterOpKind → OpKind`. -/
def projectIterOp : IterOpKind → OpKind
  | .free => .free
  | .g1 d => if d % 2 = 0 then .proj1 else .leftFact
  | .g2 d => if d % 2 = 0 then .proj2 else .rightFact

/-- Depth-1 embedding `embedOp : OpKind → IterOpKind`. -/
def embedOp : OpKind → IterOpKind
  | .free      => .free
  | .proj1     => .g1 0
  | .leftFact  => .g1 1
  | .proj2     => .g2 0
  | .rightFact => .g2 1

/-- Project an `IterOpState k` onto a Depth-1 `OpState k`. -/
def projectIterState {k : ℕ} (st : IterOpState k) : OpState k :=
  ⟨st.sK, st.sW, st.mask, fun i => projectIterOp (st.op i)⟩

/-- Embed a Depth-1 `OpState k` into an `IterOpState k`. -/
def embedOpState {k : ℕ} (st : OpState k) : IterOpState k :=
  ⟨st.sK, st.sW, st.mask, fun i => embedOp (st.op i)⟩

private lemma projectIterOp_update {k : ℕ} (op : Fin k → IterOpKind) (i₀ : Fin k) (x : IterOpKind) :
    (fun i => projectIterOp (Function.update op i₀ x i)) =
    Function.update (fun i => projectIterOp (op i)) i₀ (projectIterOp x) := by
  funext i; by_cases h : i = i₀
  · subst h; simp [Function.update]
  · simp [Function.update, h]

private lemma embedOp_update {k : ℕ} (op : Fin k → OpKind) (i₀ : Fin k) (x : OpKind) :
    (fun i => embedOp (Function.update op i₀ x i)) =
    Function.update (fun i => embedOp (op i)) i₀ (embedOp x) := by
  funext i; by_cases h : i = i₀
  · subst h; simp [Function.update]
  · simp [Function.update, h]

/-- **Single-Step Collapse Lemma (`iterOpSwapStep_project`):**
Every arbitrary-depth `IterOpSwapStep` projects under `projectIterState` to a single Depth-1 `OpSwapStep`! -/
theorem iterOpSwapStep_project {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : IterOpState k} (h : IterOpSwapStep ℱ st₁ st₂) :
    OpSwapStep ℱ (projectIterState st₁) (projectIterState st₂) := by
  cases h with
  | swapK sK sW op =>
    cases sK
    · exact OpSwapStep.swapK12 sW (fun i => projectIterOp (op i))
    · exact OpSwapStep.swapK21 sW (fun i => projectIterOp (op i))
  | swapSet sK sW mask op S hS hmask hop =>
    exact OpSwapStep.swapSet sK sW mask (fun i => projectIterOp (op i)) S hS hmask
      (fun i hi => by simp [hop i hi, projectIterOp])
  | insProj1 sK sW mask op i₀ hm ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    exact OpSwapStep.insProj1 sK sW mask (fun i => projectIterOp (op i)) i₀ hm
      (by simp [ho, projectIterOp])
  | remProj1 sK sW mask op i₀ hm ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    exact OpSwapStep.remProj1 sK sW mask (fun i => projectIterOp (op i)) i₀ hm
      (by simp [ho, projectIterOp])
  | insProj2 sK sW mask op i₀ hm ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    exact OpSwapStep.insProj2 sK sW mask (fun i => projectIterOp (op i)) i₀ hm
      (by simp [ho, projectIterOp])
  | remProj2 sK sW mask op i₀ hm ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    exact OpSwapStep.remProj2 sK sW mask (fun i => projectIterOp (op i)) i₀ hm
      (by simp [ho, projectIterOp])
  | stepUpG1 sK mask op i₀ d hi₀ ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    have hpar : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have h1' : (d + 1) % 2 = 1 := by omega
      have hd0 : decide (d % 2 = 1) = false := by simp [h0]
      have hproj_old : projectIterOp (op i₀) = .proj1 := by simp [ho, projectIterOp, h0]
      have hproj_new : projectIterOp (.g1 (d + 1)) = .leftFact := by simp [projectIterOp, h1']
      rw [hd0, hproj_new]
      exact OpSwapStep.swapP1L sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
    · have h0' : (d + 1) % 2 = 0 := by omega
      have hd1 : decide (d % 2 = 1) = true := by simp [h1]
      have hproj_old : projectIterOp (op i₀) = .leftFact := by simp [ho, projectIterOp, h1]
      have hproj_new : projectIterOp (.g1 (d + 1)) = .proj1 := by simp [projectIterOp, h0']
      rw [hd1, hproj_new]
      exact OpSwapStep.swapLP1 sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
  | stepDownG1 sK mask op i₀ d hi₀ ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    have hpar : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have h1' : (d + 1) % 2 = 1 := by omega
      have hd0 : decide (d % 2 = 1) = false := by simp [h0]
      have hproj_old : projectIterOp (op i₀) = .leftFact := by simp [ho, projectIterOp, h1']
      have hproj_new : projectIterOp (.g1 d) = .proj1 := by simp [projectIterOp, h0]
      rw [hd0, hproj_new]
      exact OpSwapStep.swapLP1 sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
    · have h0' : (d + 1) % 2 = 0 := by omega
      have hd1 : decide (d % 2 = 1) = true := by simp [h1]
      have hproj_old : projectIterOp (op i₀) = .proj1 := by simp [ho, projectIterOp, h0']
      have hproj_new : projectIterOp (.g1 d) = .leftFact := by simp [projectIterOp, h1]
      rw [hd1, hproj_new]
      exact OpSwapStep.swapP1L sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
  | stepUpG2 sK mask op i₀ d hi₀ ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    have hpar : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have h1' : (d + 1) % 2 = 1 := by omega
      have hd0 : decide (d % 2 = 0) = true := by simp [h0]
      have hproj_old : projectIterOp (op i₀) = .proj2 := by simp [ho, projectIterOp, h0]
      have hproj_new : projectIterOp (.g2 (d + 1)) = .rightFact := by simp [projectIterOp, h1']
      rw [hd0, hproj_new]
      exact OpSwapStep.swapQ2R sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
    · have h0' : (d + 1) % 2 = 0 := by omega
      have hd1 : decide (d % 2 = 0) = false := by simp [h1]
      have hproj_old : projectIterOp (op i₀) = .rightFact := by simp [ho, projectIterOp, h1]
      have hproj_new : projectIterOp (.g2 (d + 1)) = .proj2 := by simp [projectIterOp, h0']
      rw [hd1, hproj_new]
      exact OpSwapStep.swapRQ2 sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
  | stepDownG2 sK mask op i₀ d hi₀ ho =>
    unfold projectIterState
    rw [projectIterOp_update]
    have hpar : d % 2 = 0 ∨ d % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have h1' : (d + 1) % 2 = 1 := by omega
      have hd0 : decide (d % 2 = 0) = true := by simp [h0]
      have hproj_old : projectIterOp (op i₀) = .rightFact := by simp [ho, projectIterOp, h1']
      have hproj_new : projectIterOp (.g2 d) = .proj2 := by simp [projectIterOp, h0]
      rw [hd0, hproj_new]
      exact OpSwapStep.swapRQ2 sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old
    · have h0' : (d + 1) % 2 = 0 := by omega
      have hd1 : decide (d % 2 = 0) = false := by simp [h1]
      have hproj_old : projectIterOp (op i₀) = .proj2 := by simp [ho, projectIterOp, h0']
      have hproj_new : projectIterOp (.g2 d) = .rightFact := by simp [projectIterOp, h1]
      rw [hd1, hproj_new]
      exact OpSwapStep.swapQ2R sK mask (fun i => projectIterOp (op i)) i₀ hi₀ hproj_old

/-- Depth-1 `OpSwapStep` embeds directly into `IterOpSwapStep`. -/
theorem opSwapStep_embed {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : OpState k} (h : OpSwapStep ℱ st₁ st₂) :
    IterOpSwapStep ℱ (embedOpState st₁) (embedOpState st₂) := by
  cases h with
  | swapK12 sW op =>
    exact IterOpSwapStep.swapK false sW (fun i => embedOp (op i))
  | swapK21 sW op =>
    exact IterOpSwapStep.swapK true sW (fun i => embedOp (op i))
  | swapSet sK sW mask op S hS hmask hop =>
    exact IterOpSwapStep.swapSet sK sW mask (fun i => embedOp (op i)) S hS hmask
      (fun i hi => by simp [hop i hi, embedOp])
  | insProj1 sK sW mask op i₀ hm ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.insProj1 sK sW mask (fun i => embedOp (op i)) i₀ hm (by simp [ho, embedOp])
  | remProj1 sK sW mask op i₀ hm ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.remProj1 sK sW mask (fun i => embedOp (op i)) i₀ hm (by simp [ho, embedOp])
  | insProj2 sK sW mask op i₀ hm ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.insProj2 sK sW mask (fun i => embedOp (op i)) i₀ hm (by simp [ho, embedOp])
  | remProj2 sK sW mask op i₀ hm ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.remProj2 sK sW mask (fun i => embedOp (op i)) i₀ hm (by simp [ho, embedOp])
  | swapP1L sK mask op i₀ hi₀ ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.stepUpG1 sK mask (fun i => embedOp (op i)) i₀ 0 hi₀ (by simp [ho, embedOp])
  | swapLP1 sK mask op i₀ hi₀ ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.stepDownG1 sK mask (fun i => embedOp (op i)) i₀ 0 hi₀ (by simp [ho, embedOp])
  | swapQ2R sK mask op i₀ hi₀ ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.stepUpG2 sK mask (fun i => embedOp (op i)) i₀ 0 hi₀ (by simp [ho, embedOp])
  | swapRQ2 sK mask op i₀ hi₀ ho =>
    unfold embedOpState; rw [embedOp_update]
    exact IterOpSwapStep.stepDownG2 sK mask (fun i => embedOp (op i)) i₀ 0 hi₀ (by simp [ho, embedOp])

/-- **HEADLINE THEOREM 1 — Exact Arbitrary-Depth `OpSwap` Collapse (`iterOpSwap_iff_opSwap`):**
For EVERY `k : ℕ` and EVERY arbitrary hypergraph `ℱ : Finset (Finset (Fin k))`,
unbounded-depth (`r`-round) alternating generalized-inverse `IterOpSwap` derives the diamond
target **if and only if** Depth-1 Level-8 `OpSwap` (`TCDiamondComplete.OpSwapStep`) already
derives it! Thus single-anchor alternating word rewriting (`L_i R_i L_i ...`) produces **no
Level-9, 10, ... hierarchy** on `diamondGraph k`. -/
theorem iterOpSwap_iff_opSwap {k : ℕ} (ℱ : Finset (Finset (Fin k))) :
    Relation.ReflTransGen (IterOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ ↔
    Relation.ReflTransGen (OpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  constructor
  · intro hp
    have hgen : ∀ s₁ s₂ : IterOpState k,
        Relation.ReflTransGen (IterOpSwapStep ℱ) s₁ s₂ →
        Relation.ReflTransGen (OpSwapStep ℱ) (projectIterState s₁) (projectIterState s₂) := by
      intro s₁ s₂ h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (iterOpSwapStep_project hstep)
    exact hgen _ _ hp
  · intro hp
    have hgen : ∀ s₁ s₂ : OpState k,
        Relation.ReflTransGen (OpSwapStep ℱ) s₁ s₂ →
        Relation.ReflTransGen (IterOpSwapStep ℱ) (embedOpState s₁) (embedOpState s₂) := by
      intro s₁ s₂ h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (opSwapStep_embed hstep)
    exact hgen _ _ hp

/-- Explicit matrix realization of arbitrary-depth `IterOpKind` words on wire `i` (showing
`IterOpSwapStep` is ALSO genuinely sound directly as alternating generalized-inverse matrix products
`(G₁ B₂ G₂ B₁)^t (G₁ B₁)` etc., independent of the collapse). -/
def iterOpPrefixMat {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ) (i : Fin k) :
    Bool → ℕ → Matrix (I i) I_A ℝ
  | false, 0 => G₁ i
  | false, d + 1 =>
    if d % 2 = 0 then iterOpPrefixMat B₁ B₂ G₁ G₂ i false d
    else iterOpPrefixMat B₁ B₂ G₁ G₂ i false d * Matrix.of (B₂ i) * G₂ i
  | true, 0 => G₂ i
  | true, d + 1 =>
    if d % 2 = 0 then iterOpPrefixMat B₁ B₂ G₁ G₂ i true d
    else iterOpPrefixMat B₁ B₂ G₁ G₂ i true d * Matrix.of (B₁ i) * G₁ i

/-- Full arbitrary-depth operator matrix on wire `i` (ending in `B₁ i` or `B₂ i`). -/
def iterOpMat {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (G₁ G₂ : ∀ i : Fin k, Matrix (I i) I_A ℝ)
    (kind : IterOpKind) (i : Fin k) : Matrix (I i) (I i) ℝ :=
  match kind with
  | .free => 1
  | .g1 d =>
    iterOpPrefixMat B₁ B₂ G₁ G₂ i false d *
      if d % 2 = 0 then Matrix.of (B₁ i) else Matrix.of (B₂ i)
  | .g2 d =>
    iterOpPrefixMat B₁ B₂ G₁ G₂ i true d *
      if d % 2 = 0 then Matrix.of (B₂ i) else Matrix.of (B₁ i)

/-- **Unconditional Soundness of Arbitrary-Depth `IterOpSwap` (`iterOpSwap_signedTensor_eq`,
`diamond_PGIdentifiable_of_IterOpSwap`):**
Immediate 2-line corollary of `iterOpSwap_iff_opSwap` + `opSwap_signedTensor_eq`! -/
theorem iterOpSwap_signedTensor_eq {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ℱ : Finset (Finset (Fin k)))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (hpath : Relation.ReflTransGen (IterOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂ :=
  opSwap_signedTensor_eq ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX ((iterOpSwap_iff_opSwap ℱ).mp hpath)

theorem diamond_PGIdentifiable_of_IterOpSwap {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (hpath : Relation.ReflTransGen (IterOpSwapStep ℱ)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  diamond_PGIdentifiable_of_OpSwap hk ℱ ((iterOpSwap_iff_opSwap ℱ).mp hpath)

end IterOpSwapCalculus

/-! ### Part 2: General `k`-Dimensional Vector `BoxShift[-1, 1]` & Exact No-Small-Sets Dichotomy -/

section VectorBoxShiftEngine

/-- **Master `k`-Dimensional Vector `BoxShift[-1, 1]` Obstruction Engine
(`vectorBoxShift_not_PGIdentifiable`):**
Strictly generalizes 1D scalar `TCDiamondFrontier.boxShift_not_PGIdentifiable` to arbitrary
predicates `P : Bool → (Fin k → Fin 3) → Prop` on `{false, true} × {-1, 0, +1}^k`!
Using `p₁ = e_false`, `p₂ = e_true`, `B₁ = δ(b = target₁ a)`, `B₂ = δ(b = target₂ a)`
(`target₁(F) = 1, target₁(T) = 0`; `target₂(F) = 2, target₂(T) = 1`), and `W₁(b) = [P false b]`,
`W₂(b) = [P true b]`, ANY component separation between `(false, 1^k)` and `(true, 1^k)` yields a
strictly positive non-identifiability counterexample via `signed_twin_to_positive_diamond`! -/
theorem vectorBoxShift_not_PGIdentifiable {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (P : Bool → (Fin k → Fin 3) → Prop)
    (hP0 : P false (fun _ => 1))
    (hP1 : ¬ P true (fun _ => 1))
    (hInv0 : ∀ S ∈ ℱ, ∀ bR : (∀ _i : (Finset.univ \ S : Finset (Fin k)), Fin 3),
      P false (mergeSub (I := fun _ => Fin 3) S (fun _ => 1) bR) ↔
      P true  (mergeSub (I := fun _ => Fin 3) S (fun _ => 2) bR))
    (hInv1 : ∀ S ∈ ℱ, ∀ bR : (∀ _i : (Finset.univ \ S : Finset (Fin k)), Fin 3),
      P false (mergeSub (I := fun _ => Fin 3) S (fun _ => 0) bR) ↔
      P true  (mergeSub (I := fun _ => Fin 3) S (fun _ => 1) bR)) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let p₁ : Bool → ℝ := fun a => if a then 0 else 1
  let p₂ : Bool → ℝ := fun a => if a then 1 else 0
  let target1 : Bool → Fin 3 := fun a => if a then 0 else 1
  let target2 : Bool → Fin 3 := fun a => if a then 1 else 2
  let B₁ : ∀ _i : Fin k, Bool → Fin 3 → ℝ := fun _ a x => if x = target1 a then 1 else 0
  let B₂ : ∀ _i : Fin k, Bool → Fin 3 → ℝ := fun _ a x => if x = target2 a then 1 else 0
  let W₁ : (Fin k → Fin 3) → ℝ := fun b => if P false b then 1 else 0
  let W₂ : (Fin k → Fin 3) → ℝ := fun b => if P true b then 1 else 0
  have hK : ∀ b : Fin k → Fin 3, signedK p₁ B₁ b = signedK p₂ B₂ b := by
    intro b
    unfold signedK
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [p₁, p₂, B₁, B₂, target1, target2, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, one_mul, zero_add, add_zero]
  have hXS_eval : ∀ (tgt : Bool → Fin 3) (W : (Fin k → Fin 3) → ℝ)
      (S : Finset (Fin k)) (a : Bool) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), Fin 3),
      signedXS (fun _ a' x => if x = tgt a' then (1 : ℝ) else 0) W S a bR =
      W (mergeSub (I := fun _ => Fin 3) S (fun _ => tgt a) bR) := by
    intro tgt W S a bR
    unfold signedXS
    rw [Finset.sum_eq_single (fun _ => tgt a)]
    · simp
    · intro bS _ hne
      have hex : ∃ i : S, bS i ≠ tgt a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if bS i₀ = tgt a then (1 : ℝ) else 0) = 0 := by simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR := by
    intro S hS a bR
    change signedXS (fun _ a' x => if x = target1 a' then (1 : ℝ) else 0) W₁ S a bR =
      signedXS (fun _ a' x => if x = target2 a' then (1 : ℝ) else 0) W₂ S a bR
    rw [hXS_eval target1 W₁ S a bR, hXS_eval target2 W₂ S a bR]
    dsimp only [W₁, W₂]
    cases a
    · exact if_congr (hInv0 S hS bR) rfl rfl
    · exact if_congr (hInv1 S hS bR) rfl rfl
  have hT_eval : ∀ (W : (Fin k → Fin 3) → ℝ),
      ∑ b : Fin k → Fin 3, (∏ i : Fin k, if b i = (1 : Fin 3) then (1 : ℝ) else 0) * W b =
      W (fun _ => 1) := by
    intro W
    rw [Finset.sum_eq_single (fun _ => (1 : Fin 3))]
    · simp
    · intro b _ hne
      have hex : ∃ i : Fin k, b i ≠ 1 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h0 : (if b i₀ = (1 : Fin 3) then (1 : ℝ) else 0) = 0 := by simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT : signedT p₁ B₁ W₁ ≠ signedT p₂ B₂ W₂ := by
    unfold signedT
    rw [Fintype.sum_bool, Fintype.sum_bool]
    simp only [p₁, p₂, B₁, B₂, target1, target2, Bool.false_eq_true, ite_true, ite_false,
      zero_mul, one_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [hT_eval W₁, hT_eval W₂]
    dsimp only [W₁, W₂]
    simp only [hP0, hP1, ite_true, ite_false]
    norm_num
  exact signed_twin_to_positive_diamond hk ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hT

/-- Count of coordinates of `b : Fin k → Fin 3` equal to `v : Fin 3`. -/
private def countVal {k : ℕ} (b : Fin k → Fin 3) (v : Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => b i = v)).card

private lemma countVal_sum_eq {k : ℕ} (b : Fin k → Fin 3) :
    countVal b 0 + countVal b 1 + countVal b 2 = k := by
  have h01 : Disjoint (Finset.univ.filter fun i : Fin k => b i = 0)
      (Finset.univ.filter fun i : Fin k => b i = 1) := by
    rw [Finset.disjoint_filter]; intro i _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  have h012 : Disjoint ((Finset.univ.filter fun i : Fin k => b i = 0) ∪
      (Finset.univ.filter fun i : Fin k => b i = 1))
      (Finset.univ.filter fun i : Fin k => b i = 2) := by
    rw [Finset.disjoint_left]; intro i hi h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h2
    rcases hi with h0 | h1
    · rw [h0] at h2; exact absurd h2 (by decide)
    · rw [h1] at h2; exact absurd h2 (by decide)
  have hunion : (Finset.univ.filter fun i : Fin k => b i = 0) ∪
      (Finset.univ.filter fun i : Fin k => b i = 1) ∪
      (Finset.univ.filter fun i : Fin k => b i = 2) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    match h : b i with
    | ⟨0, _⟩ => left; left; rfl
    | ⟨1, _⟩ => left; right; rfl
    | ⟨2, _⟩ => right; rfl
  unfold countVal
  rw [← Finset.card_union_of_disjoint h01, ← Finset.card_union_of_disjoint h012, hunion,
    Finset.card_univ, Fintype.card_fin]

private lemma countVal_mergeSub {k : ℕ} (S : Finset (Fin k)) (c v : Fin 3)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), Fin 3) :
    countVal (mergeSub (I := fun _ => Fin 3) S (fun _ => c) bR) v =
      (if c = v then S.card else 0) +
      ((Finset.univ \ S).filter (fun i : Fin k =>
        ∃ h : i ∈ Finset.univ \ S, bR ⟨i, h⟩ = v)).card := by
  unfold countVal
  set A := (Finset.univ.filter fun i : Fin k =>
    mergeSub (I := fun _ => Fin 3) S (fun _ => c) bR i = v)
  have hsplit : A = (A ∩ S) ∪ (A ∩ (Finset.univ \ S)) := by
    ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hi : i ∈ S <;> simp [hi]
  have hdisj : Disjoint (A ∩ S) (A ∩ (Finset.univ \ S)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  · by_cases hcv : c = v
    · subst hcv
      have hEq : A ∩ S = S := by
        ext i; simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          and_iff_right_iff_imp]
        intro hi; simp [mergeSub, hi]
      simp [hEq]
    · have hEq : A ∩ S = ∅ := by
        ext i; simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_and]
        intro h1 hi; simp [mergeSub, hi] at h1; exact hcv h1
      simp [hcv, hEq]
  · congr 1; ext i
    simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, hiNotS⟩
      refine ⟨hiNotS, ⟨hiNotS, ?_⟩⟩
      simpa [mergeSub, hiNotS] using h1
    · rintro ⟨hiNotS, _, hb⟩
      exact ⟨by simpa [mergeSub, hiNotS] using hb, hiNotS⟩

/-- **No-Small-Sets Non-Identifiability (`diamond_minSize_not_PGIdentifiable`):**
For EVERY `k ≥ 1`, `s_min ≥ 1` with `k < 3 * s_min`, and EVERY `ℱ` with `∀ S ∈ ℱ, s_min ≤ S.card`:
`diamondPremises k ℱ` FAILS to identify `P(E)` — even when `ℱ` contains ALL subsets of size
`≥ s_min`! Proved in 4 lines via `vectorBoxShift_not_PGIdentifiable` with the invariant
`P(false, b) := (n₋(b) < s_min ∨ n₊(b) ≥ s_min)`, `P(true, b) := (n₊(b) ≥ s_min ∧ n₋(b) < s_min)`. -/
theorem diamond_minSize_not_PGIdentifiable {k s_min : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s_min)
    (hlt : k < 3 * s_min)
    (ℱ : Finset (Finset (Fin k))) (hℱ : ∀ S ∈ ℱ, s_min ≤ S.card) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let P : Bool → (Fin k → Fin 3) → Prop := fun side b =>
    if side then s_min ≤ countVal b 2 ∧ countVal b 0 < s_min
    else countVal b 0 < s_min ∨ s_min ≤ countVal b 2
  have hc0_const1 : countVal (fun _ : Fin k => (1 : Fin 3)) 0 = 0 := by
    unfold countVal; simp
  have hc2_const1 : countVal (fun _ : Fin k => (1 : Fin 3)) 2 = 0 := by
    unfold countVal; simp
  refine vectorBoxShift_not_PGIdentifiable hk ℱ P ?_ ?_ ?_ ?_
  · dsimp only [P]; simp only [Bool.false_eq_true, ↓reduceIte, hc0_const1]; left; omega
  · dsimp only [P]; simp only [↓reduceIte, hc2_const1]; omega
  · intro S hS bR
    have hScard : s_min ≤ S.card := hℱ S hS
    let v := mergeSub (I := fun _ => Fin 3) S (fun _ => 1) bR
    let w := mergeSub (I := fun _ => Fin 3) S (fun _ => 2) bR
    have hv_sum := countVal_sum_eq v
    have hv1 : s_min ≤ countVal v 1 := by
      have h := countVal_mergeSub S 1 1 bR
      simp only [↓reduceIte] at h
      change s_min ≤ countVal v 1; rw [h]; omega
    have hw0 : countVal w 0 = countVal v 0 := by
      change countVal (mergeSub (I := fun _ => Fin 3) S (fun _ => 2) bR) 0 =
        countVal (mergeSub (I := fun _ => Fin 3) S (fun _ => 1) bR) 0
      rw [countVal_mergeSub, countVal_mergeSub]
      simp
    have hw2 : s_min ≤ countVal w 2 := by
      have h := countVal_mergeSub S 2 2 bR
      simp only [↓reduceIte] at h
      change s_min ≤ countVal w 2; rw [h]; omega
    dsimp only [P]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (countVal v 0 < s_min ∨ s_min ≤ countVal v 2) ↔ (s_min ≤ countVal w 2 ∧ countVal w 0 < s_min)
    rw [hw0]
    constructor
    · rintro (h0 | h2)
      · exact ⟨hw2, h0⟩
      · exact ⟨hw2, by omega⟩
    · rintro ⟨_, h0⟩; exact Or.inl h0
  · intro S hS bR
    have hScard : s_min ≤ S.card := hℱ S hS
    let v := mergeSub (I := fun _ => Fin 3) S (fun _ => 0) bR
    let w := mergeSub (I := fun _ => Fin 3) S (fun _ => 1) bR
    have hw_sum := countVal_sum_eq w
    have hw1 : s_min ≤ countVal w 1 := by
      have h := countVal_mergeSub S 1 1 bR
      simp only [↓reduceIte] at h
      change s_min ≤ countVal w 1; rw [h]; omega
    have hv0 : s_min ≤ countVal v 0 := by
      have h := countVal_mergeSub S 0 0 bR
      simp only [↓reduceIte] at h
      change s_min ≤ countVal v 0; rw [h]; omega
    have hv2 : countVal v 2 = countVal w 2 := by
      change countVal (mergeSub (I := fun _ => Fin 3) S (fun _ => 0) bR) 2 =
        countVal (mergeSub (I := fun _ => Fin 3) S (fun _ => 1) bR) 2
      rw [countVal_mergeSub, countVal_mergeSub]
      simp
    dsimp only [P]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (countVal v 0 < s_min ∨ s_min ≤ countVal v 2) ↔ (s_min ≤ countVal w 2 ∧ countVal w 0 < s_min)
    rw [hv2]
    constructor
    · rintro (h0 | h2)
      · omega
      · exact ⟨h2, by omega⟩
    · rintro ⟨h2, _⟩; exact Or.inr h2

/-- Positive side of the No-Small-Sets Dichotomy: when `3 * s_min ≤ k`, just 4 sets
`{P₀, P₁, P₂, P₀ ∪ P₂}` (3 disjoint blocks of sizes `≥ s_min`) identify `P(E)` via `SwapStep`! -/
theorem diamond_minSize_PGIdentifiable_of_ge {k s_min : ℕ} (hs : 1 ≤ s_min) (hge : 3 * s_min ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S : Finset (Fin k), s_min ≤ S.card → S ∈ ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  have hk1 : 1 ≤ k := by omega
  let P₀ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val < s_min)
  let P₁ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => s_min ≤ i.val ∧ i.val < 2 * s_min)
  let P₂ : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => 2 * s_min ≤ i.val)
  have hP0_card : P₀.card = s_min := by
    have hbij : P₀ = (Finset.range s_min).attach.image
        (fun x => (⟨x.val, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
      ext i; simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.val, hi, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  have hP1_card : P₁.card = s_min := by
    have hbij : P₁ = (Finset.range s_min).attach.image
        (fun x => (⟨s_min + x.val, by have := Finset.mem_range.mp x.2; omega⟩ : Fin k)) := by
      ext i; simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨i.val - s_min, by omega, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨x, hx, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; dsimp at this; exact Subtype.ext (by omega)),
      Finset.card_attach, Finset.card_range]
  have hP01 : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_filter]; intro i _ h0 h1; omega
  have hP02 : Disjoint P₀ P₂ := by
    rw [Finset.disjoint_filter]; intro i _ h0 h2; omega
  have hP12 : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hP_union : P₀ ∪ P₁ ∪ P₂ = Finset.univ := by
    ext i; simp only [P₀, P₁, P₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hP2_card : s_min ≤ P₂.card := by
    have hsum : P₀.card + P₁.card + P₂.card = k := by
      have h1 : (P₀ ∪ P₁).card = P₀.card + P₁.card := Finset.card_union_of_disjoint hP01
      have h2 : (P₀ ∪ P₁ ∪ P₂).card = (P₀ ∪ P₁).card + P₂.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hP02, hP12⟩)
      rw [hP_union, Finset.card_univ, Fintype.card_fin] at h2
      omega
    omega
  have hP02_card : s_min ≤ (P₀ ∪ P₂).card := by
    rw [Finset.card_union_of_disjoint hP02]; omega
  have hmem0 : P₀ ∈ ℱ := hℱ P₀ (by omega)
  have hmem1 : P₁ ∈ ℱ := hℱ P₁ (by omega)
  have hmem2 : P₂ ∈ ℱ := hℱ P₂ hP2_card
  have hmem02 : P₀ ∪ P₂ ∈ ℱ := hℱ (P₀ ∪ P₂) hP02_card
  -- 5-step SwapStep path on `J = P₁` (`(P₁, F) →(P₀) (P₁∪P₀, T) →(P₁) (P₀, F) →(P₂) (P₀∪P₂, T) →(P₀∪P₂) (∅, F) →(P₁) (P₁, T)`)!
  let m0 : Fin k → Bool := fun i => decide (i ∈ P₁)
  let m1 : Fin k → Bool := fun i => decide (i ∈ P₀ ∪ P₁)
  let m2 : Fin k → Bool := fun i => decide (i ∈ P₀)
  let m3 : Fin k → Bool := fun i => decide (i ∈ P₀ ∪ P₂)
  let m4 : Fin k → Bool := fun _ => false
  have hs1 : SwapStep P₁ ℱ (m0, false) (m1, true) := by
    refine ⟨P₀, hmem0, Or.inr hP01, fun i hi => by
        simp [m0, Finset.disjoint_left.mp hP01 hi], rfl, ?_⟩
    funext i; by_cases h0 : i ∈ P₀ <;> simp [m0, m1, h0]
  have hs2 : SwapStep P₁ ℱ (m1, true) (m2, false) := by
    refine ⟨P₁, hmem1, Or.inl le_rfl, fun i hi => by simp [m1, hi], rfl, ?_⟩
    funext i; by_cases h1 : i ∈ P₁
    · simp [m2, h1, Finset.disjoint_right.mp hP01 h1]
    · simp [m1, m2, h1]
  have hs3 : SwapStep P₁ ℱ (m2, false) (m3, true) := by
    refine ⟨P₂, hmem2, Or.inr hP12.symm, fun i hi => by
        simp [m2, Finset.disjoint_right.mp hP02 hi], rfl, ?_⟩
    funext i; by_cases h2 : i ∈ P₂ <;> simp [m2, m3, h2]
  have hs4 : SwapStep P₁ ℱ (m3, true) (m4, false) := by
    refine ⟨P₀ ∪ P₂, hmem02, Or.inr (Finset.disjoint_union_left.mpr ⟨hP01, hP12.symm⟩),
      fun i hi => by simp only [m3, decide_eq_true_eq]; exact hi, rfl, ?_⟩
    funext i; by_cases h02 : i ∈ P₀ ∪ P₂
    · simp [m4, h02]
    · simp only [m3, m4, h02, ↓reduceIte]; rfl
  have hs5 : SwapStep P₁ ℱ (m4, false) (m0, true) := by
    refine ⟨P₁, hmem1, Or.inl le_rfl, fun _ _ => rfl, rfl, ?_⟩
    funext i; by_cases h1 : i ∈ P₁ <;> simp [m4, m0, h1]
  have hpath : Relation.ReflTransGen (SwapStep P₁ ℱ) (m0, false) (m0, true) :=
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single hs1) hs2) hs3) hs4) hs5
  rw [diamond_PGIdentifiable_iff_signedTensorID hk1 ℱ]
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  exact tensorSwapProj_eq P₁ ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hpath

/-- **HEADLINE THEOREM 2 — Exact All-`k`, All-`s_min` No-Small-Sets Dichotomy
(`diamond_minSize_PGIdentifiable_iff`):**
For EVERY `k ≥ 1` and EVERY `1 ≤ s_min ≤ k`, let `ℱ_{≥ s_min}` be the family of ALL subsets of
`Fin k` of cardinality `≥ s_min`. Then:
```
PGIdentifiable (diamondGraph k) (diamondPremises k ℱ_{≥ s_min}) {vE k} ∅ ↔ 3 * s_min ≤ k
```
Generalizes `diamond2_full_not_PGIdentifiable` (`s_min = 1, k = 2`) to all `k` and `s_min`! -/
theorem diamond_minSize_PGIdentifiable_iff (k s_min : ℕ) (hk : 1 ≤ k) (hs : 1 ≤ s_min) :
    let ℱ_ge : Finset (Finset (Fin k)) := Finset.univ.filter (fun S => s_min ≤ S.card)
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ_ge) {vE k} ∅ ↔ 3 * s_min ≤ k := by
  intro ℱ_ge
  constructor
  · intro hID
    by_contra hlt
    exact diamond_minSize_not_PGIdentifiable hk hs (by omega) ℱ_ge
      (fun S hS => (Finset.mem_filter.mp hS).2) hID
  · intro hge
    exact diamond_minSize_PGIdentifiable_of_ge hs hge ℱ_ge
      (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- Concrete corollaries for `k = 4, 5, 6`! -/
theorem diamond4_ge2_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 4)
      (diamondPremises 4 (Finset.univ.filter (fun S : Finset (Fin 4) => 2 ≤ S.card))) {vE 4} ∅ :=
  diamond_minSize_not_PGIdentifiable (by omega) (by omega) (by omega) _
    (fun _ hS => (Finset.mem_filter.mp hS).2)

theorem diamond5_ge2_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 5)
      (diamondPremises 5 (Finset.univ.filter (fun S : Finset (Fin 5) => 2 ≤ S.card))) {vE 5} ∅ :=
  diamond_minSize_not_PGIdentifiable (by omega) (by omega) (by omega) _
    (fun _ hS => (Finset.mem_filter.mp hS).2)

theorem diamond6_ge3_not_PGIdentifiable :
    ¬ PGIdentifiable (diamondGraph 6)
      (diamondPremises 6 (Finset.univ.filter (fun S : Finset (Fin 6) => 3 ≤ S.card))) {vE 6} ∅ :=
  diamond_minSize_not_PGIdentifiable (by omega) (by omega) (by omega) _
    (fun _ hS => (Finset.mem_filter.mp hS).2)

theorem diamond6_ge2_PGIdentifiable :
    PGIdentifiable (diamondGraph 6)
      (diamondPremises 6 (Finset.univ.filter (fun S : Finset (Fin 6) => 2 ≤ S.card))) {vE 6} ∅ :=
  (diamond_minSize_PGIdentifiable_iff 6 2 (by omega) (by omega)).mpr (by omega)

end VectorBoxShiftEngine

/-! ### Part 3: General Non-Singleton Branch-Erasure Lifting -/

section BranchErasure

/-- Erase coordinate `i₀ : Fin (k + 1)` from a subset `S : Finset (Fin (k + 1))`, pulling back
along `Fin.succAbove i₀ : Fin k ↪o Fin (k + 1)`. -/
def eraseBranch {k : ℕ} (i₀ : Fin (k + 1)) (S : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter (fun j : Fin k => i₀.succAbove j ∈ S)

private lemma mem_eraseBranch {k : ℕ} (i₀ : Fin (k + 1)) (S : Finset (Fin (k + 1))) (j : Fin k) :
    j ∈ eraseBranch i₀ S ↔ i₀.succAbove j ∈ S := by
  simp [eraseBranch]

/-- **HEADLINE THEOREM 3 — General Non-Singleton Branch-Erasure Lifting
(`diamond_not_PGIdentifiable_of_erase_branch`):**
For EVERY `k ≥ 1`, EVERY branch `i₀ : Fin (k + 1)`, and EVERY hypergraph `ℱ` on `Fin (k + 1)`:
if erasing `i₀` yields a non-identifiable `k`-branch hypergraph `ℱ.image (eraseBranch i₀)`, then
`ℱ` ITSELF is non-identifiable on `diamondGraph (k + 1)`!
(Note: if `{i₀} ∈ ℱ`, then `∅ ∈ ℱ.image (eraseBranch i₀)`, which is trivially identifiable, so the
hypothesis automatically holds only for non-singleton branches `i₀`.) -/
theorem diamond_not_PGIdentifiable_of_erase_branch {k : ℕ} (hk : 1 ≤ k)
    (i₀ : Fin (k + 1)) (ℱ : Finset (Finset (Fin (k + 1))))
    (hNonID : ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (ℱ.image (eraseBranch i₀)))
      {vE k} ∅) :
    ¬ PGIdentifiable (diamondGraph (k + 1)) (diamondPremises (k + 1) ℱ) {vE (k + 1)} ∅ := by
  rw [diamond_PGIdentifiable_iff_signedTensorID hk] at hNonID
  rw [diamond_PGIdentifiable_iff_signedTensorID (by omega : 1 ≤ k + 1)]
  intro hID
  apply hNonID
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  -- Lift `(I, B₁, B₂, W₁, W₂)` from `Fin k` to `Fin (k + 1)` by inserting a trivial `Unit` wire at `i₀`!
  have hsucc_range : ∀ i : Fin (k + 1), i ≠ i₀ → ∃ j : Fin k, i₀.succAbove j = i := by
    intro i hne
    rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
    exact ⟨j, hj⟩
  let toK (i : Fin (k + 1)) (h : i ≠ i₀) : Fin k := Classical.choose (hsucc_range i h)
  have htoK_spec : ∀ (i : Fin (k + 1)) (h : i ≠ i₀), i₀.succAbove (toK i h) = i :=
    fun i h => Classical.choose_spec (hsucc_range i h)
  have htoK_succ : ∀ (j : Fin k) (h : i₀.succAbove j ≠ i₀), toK (i₀.succAbove j) h = j :=
    fun j h => Fin.succAbove_right_injective (htoK_spec (i₀.succAbove j) h)
  let Iext : Fin (k + 1) → Type := fun i => if h : i = i₀ then Unit else I (toK i h)
  let : ∀ i, Fintype (Iext i) := fun i => by dsimp only [Iext]; split_ifs <;> infer_instance
  let : ∀ i, DecidableEq (Iext i) := fun i => by dsimp only [Iext]; split_ifs <;> infer_instance
  let restrictB : (∀ i : Fin (k + 1), Iext i) → (∀ j : Fin k, I j) := fun b j =>
    have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
    cast (by simp [Iext, hne, htoK_succ j hne]) (b (i₀.succAbove j))
  let extendB : (∀ j : Fin k, I j) → (∀ i : Fin (k + 1), Iext i) := fun b i =>
    if h : i = i₀ then cast (by simp [Iext, h]) ()
    else cast (by simp [Iext, h]) (b (toK i h))
  let ePi : (∀ j : Fin k, I j) ≃ (∀ i : Fin (k + 1), Iext i) :=
    { toFun := extendB
      invFun := restrictB
      left_inv := fun b => by
        funext j
        have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
        dsimp only [restrictB, extendB]
        simp only [hne, ↓reduceDIte]
        have hEqB : ∀ (j₁ j₂ : Fin k) (hj : j₁ = j₂)
            (hT1 : I j₁ = Iext (i₀.succAbove j₂)) (hT2 : Iext (i₀.succAbove j₂) = I j₂),
            cast hT2 (cast hT1 (b j₁)) = b j₂ := by
          intro j₁ j₂ hj; subst hj; intro _ _; simp
        exact hEqB (toK (i₀.succAbove j) hne) j (htoK_succ j hne) _ _
      right_inv := fun b => by
        funext i
        dsimp only [extendB, restrictB]
        by_cases h : i = i₀
        · subst h; simp only [↓reduceDIte]
          have hsub : Subsingleton (Iext i) := by dsimp only [Iext]; simp only [↓reduceDIte]; infer_instance
          exact Subsingleton.elim _ _
        · simp only [h, ↓reduceDIte]
          have hEqB : ∀ (i₁ i₂ : Fin (k + 1)) (hi : i₁ = i₂) (hne2 : i₂ ≠ i₀)
              (h1 : Iext i₁ = I (toK i₂ hne2)) (h2 : I (toK i₂ hne2) = Iext i₂),
              cast h2 (cast h1 (b i₁)) = b i₂ := by
            intro i₁ i₂ hi; subst hi; intro _ _ _; simp
          exact hEqB (i₀.succAbove (toK i h)) i (htoK_spec i h) h _ _ }
  let B₁' : ∀ i : Fin (k + 1), I_A → Iext i → ℝ := fun i a x =>
    if h : i = i₀ then 1 else B₁ (toK i h) a (cast (by simp [Iext, h]) x)
  let B₂' : ∀ i : Fin (k + 1), I_A → Iext i → ℝ := fun i a x =>
    if h : i = i₀ then 1 else B₂ (toK i h) a (cast (by simp [Iext, h]) x)
  let W₁' : (∀ i : Fin (k + 1), Iext i) → ℝ := fun b => W₁ (restrictB b)
  let W₂' : (∀ i : Fin (k + 1), Iext i) → ℝ := fun b => W₂ (restrictB b)
  have hprod_B : ∀ (B : ∀ j : Fin k, I_A → I j → ℝ) (a : I_A) (b : ∀ i : Fin (k + 1), Iext i),
      (∏ i : Fin (k + 1), (if h : i = i₀ then (1 : ℝ) else B (toK i h) a (cast (by simp [Iext, h]) (b i)))) =
      ∏ j : Fin k, B j a (restrictB b j) := by
    intro B a b
    rw [Fin.prod_univ_succAbove _ i₀]
    simp only [↓reduceDIte, one_mul]
    apply Finset.prod_congr rfl; intro j _
    have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
    simp only [hne, ↓reduceDIte, restrictB]
    have h1 : toK (i₀.succAbove j) hne = j := htoK_succ j hne
    have hgen : ∀ (j₁ j₂ : Fin k) (hj : j₁ = j₂) (x : Iext (i₀.succAbove j₂))
        (hT1 : Iext (i₀.succAbove j₂) = I j₁) (hT2 : Iext (i₀.succAbove j₂) = I j₂),
        B j₁ a (cast hT1 x) = B j₂ a (cast hT2 x) := by
      intro j₁ j₂ hj x hT1 hT2; subst hj; rfl
    exact hgen (toK (i₀.succAbove j) hne) j h1 (b (i₀.succAbove j)) _ _
  have hK' : ∀ b : (∀ i : Fin (k + 1), Iext i), signedK p₁ B₁' b = signedK p₂ B₂' b := by
    intro b
    unfold signedK
    have h1 : ∀ a, (∏ i : Fin (k + 1), B₁' i a (b i)) = ∏ j : Fin k, B₁ j a (restrictB b j) :=
      fun a => hprod_B B₁ a b
    have h2 : ∀ a, (∏ i : Fin (k + 1), B₂' i a (b i)) = ∏ j : Fin k, B₂ j a (restrictB b j) :=
      fun a => hprod_B B₂ a b
    simp_rw [h1, h2]
    exact hK (restrictB b)
  have hX' : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin (k + 1))), Iext i),
      signedXS B₁' W₁' S a bR = signedXS B₂' W₂' S a bR := by
    intro S hS a bR
    let S' : Finset (Fin k) := eraseBranch i₀ S
    have hS'_mem : S' ∈ ℱ.image (eraseBranch i₀) := Finset.mem_image.mpr ⟨S, hS, rfl⟩
    let bR' : ∀ j : (Finset.univ \ S' : Finset (Fin k)), I j := fun j =>
      have hnotS : i₀.succAbove j.val ∉ S := fun hm =>
        (Finset.mem_sdiff.mp j.2).2 ((mem_eraseBranch i₀ S j.val).mpr hm)
      have hne : i₀.succAbove j.val ≠ i₀ := Fin.succAbove_ne i₀ j.val
      cast (by simp [Iext, hne, htoK_succ j.val hne])
        (bR ⟨i₀.succAbove j.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotS⟩⟩)
    -- Bijection between `(∀ i : S, Iext i)` and `(∀ j : S', I j)` (since `Iext i₀ = Unit`!)
    let eS : (∀ j : S', I j) ≃ (∀ i : S, Iext i) :=
      { toFun := fun bS i =>
          if h : i.val = i₀ then cast (by simp [Iext, h]) ()
          else
            have hjS' : toK i.val h ∈ S' := by
              rw [mem_eraseBranch, htoK_spec i.val h]; exact i.2
            cast (by simp [Iext, h]) (bS ⟨toK i.val h, hjS'⟩)
        invFun := fun bS j =>
          have hne : i₀.succAbove j.val ≠ i₀ := Fin.succAbove_ne i₀ j.val
          have hjS : i₀.succAbove j.val ∈ S := (mem_eraseBranch i₀ S j.val).mp j.2
          cast (by simp [Iext, hne, htoK_succ j.val hne]) (bS ⟨i₀.succAbove j.val, hjS⟩)
        left_inv := fun bS => by
          funext j
          have hne : i₀.succAbove j.val ≠ i₀ := Fin.succAbove_ne i₀ j.val
          dsimp only; simp only [hne, ↓reduceDIte]
          have hEqB : ∀ (j₁ j₂ : S') (hj : j₁ = j₂)
              (hT1 : I j₁.val = Iext (i₀.succAbove j₂.val))
              (hT2 : Iext (i₀.succAbove j₂.val) = I j₂.val),
              cast hT2 (cast hT1 (bS j₁)) = bS j₂ := by
            intro j₁ j₂ hj; subst hj; intro _ _; simp
          exact hEqB ⟨toK (i₀.succAbove j.val) hne, _⟩ j (Subtype.ext (htoK_succ j.val hne)) _ _
        right_inv := fun bS => by
          funext i; dsimp only
          by_cases h : i.val = i₀
          · simp only [h, ↓reduceDIte]
            have hsub : Subsingleton (Iext i.val) := by dsimp only [Iext]; simp only [h, ↓reduceDIte]; infer_instance
            exact Subsingleton.elim _ _
          · simp only [h, ↓reduceDIte]
            have hEqB : ∀ (i₁ i₂ : S) (hi : i₁ = i₂) (hne2 : i₂.val ≠ i₀)
                (h1 : Iext i₁.val = I (toK i₂.val hne2)) (h2 : I (toK i₂.val hne2) = Iext i₂.val),
                cast h2 (cast h1 (bS i₁)) = bS i₂ := by
              intro i₁ i₂ hi; subst hi; intro _ _ _; simp
            exact hEqB ⟨i₀.succAbove (toK i.val h), _⟩ i (Subtype.ext (htoK_spec i.val h)) h _ _ }
    have hrew : ∀ (B : ∀ j : Fin k, I_A → I j → ℝ) (W : (∀ j : Fin k, I j) → ℝ),
        signedXS (fun i a' x => if h : i = i₀ then 1 else B (toK i h) a' (cast (by simp [Iext, h]) x))
          (fun b => W (restrictB b)) S a bR =
        signedXS B W S' a bR' := by
      intro B W
      unfold signedXS
      rw [← Equiv.sum_comp eS]
      apply Finset.sum_congr rfl; intro bS _
      have hmerge : restrictB (mergeSub (I := Iext) S (eS bS) bR) = mergeSub (I := I) S' bS bR' := by
        funext j
        dsimp only [restrictB]
        by_cases hj : j ∈ S'
        · have hjS : i₀.succAbove j ∈ S := (mem_eraseBranch i₀ S j).mp hj
          have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
          simp only [mergeSub, hj, hjS, ↓reduceDIte, eS, Equiv.coe_fn_mk, hne]
          have hEqB : ∀ (j₁ j₂ : S') (hj' : j₁ = j₂)
              (hT1 : I j₁.val = Iext (i₀.succAbove j₂.val))
              (hT2 : Iext (i₀.succAbove j₂.val) = I j₂.val),
              cast hT2 (cast hT1 (bS j₁)) = bS j₂ := by
            intro j₁ j₂ hj'; subst hj'; intro _ _; simp
          exact hEqB ⟨toK (i₀.succAbove j) hne, _⟩ ⟨j, hj⟩ (Subtype.ext (htoK_succ j hne)) _ _
        · have hjS : i₀.succAbove j ∉ S := fun hm => hj ((mem_eraseBranch i₀ S j).mpr hm)
          simp only [mergeSub, hj, hjS, ↓reduceDIte, bR']
      have hprod : (∏ i : S, (if h : i.val = i₀ then (1 : ℝ)
          else B (toK i.val h) a (cast (by simp [Iext, h]) (eS bS i)))) =
          ∏ j : S', B j.val a (bS j) := by
        symm
        refine Finset.prod_bij_ne_one (fun j _ _ => ⟨i₀.succAbove j.val, (mem_eraseBranch i₀ S j.val).mp j.2⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun j₁ _ _ j₂ _ _ h => Subtype.ext (Fin.succAbove_right_injective (congrArg Subtype.val h)))
          (fun i _ hne1 => by
            have hne : i.val ≠ i₀ := fun h => hne1 (by simp [h])
            refine ⟨⟨toK i.val hne, by rw [mem_eraseBranch, htoK_spec i.val hne]; exact i.2⟩,
              Finset.mem_univ _, ?_, Subtype.ext (htoK_spec i.val hne)⟩
            intro h1; apply hne1
            simp only [hne, ↓reduceDIte, eS, Equiv.coe_fn_mk] at h1 ⊢
            have hcast : ∀ (hT : Iext i.val = I (toK i.val hne)) (x : I (toK i.val hne)),
                cast hT (cast hT.symm x) = x := fun hT x => by simp
            rwa [hcast])
          (fun j _ _ => by
            have hne : i₀.succAbove j.val ≠ i₀ := Fin.succAbove_ne i₀ j.val
            simp only [hne, ↓reduceDIte, eS, Equiv.coe_fn_mk]
            have hEqB : ∀ (j₁ j₂ : S') (hj' : j₁ = j₂)
                (hT1 : I j₁.val = Iext (i₀.succAbove j₂.val))
                (hT2 : Iext (i₀.succAbove j₂.val) = I j₁.val),
                B j₂.val a (bS j₂) = B j₁.val a (cast hT2 (cast hT1 (bS j₁))) := by
              intro j₁ j₂ hj'; subst hj'; intro _ _; simp
            exact hEqB ⟨toK (i₀.succAbove j.val) hne, _⟩ j (Subtype.ext (htoK_succ j.val hne)) _ _)
      dsimp only
      rw [hmerge, hprod]
    rw [hrew B₁ W₁, hrew B₂ W₂]
    exact hX S' hS'_mem a bR'
  have hT' := hID I_A Iext p₁ p₂ B₁' B₂' W₁' W₂' hK' hX'
  have hT_eq : ∀ (p : I_A → ℝ) (B : ∀ j : Fin k, I_A → I j → ℝ) (W : (∀ j : Fin k, I j) → ℝ),
      signedT p (fun i a x => if h : i = i₀ then 1 else B (toK i h) a (cast (by simp [Iext, h]) x))
        (fun b => W (restrictB b)) = signedT p B W := by
    intro p B W
    unfold signedT
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp ePi]
    apply Finset.sum_congr rfl; intro b _
    dsimp only
    rw [hprod_B B a (ePi b)]
    have hinv : restrictB (ePi b) = b := ePi.left_inv b
    rw [hinv]
  rw [← hT_eq p₁ B₁ W₁, ← hT_eq p₂ B₂ W₂]
  exact hT'

end BranchErasure

/-! ### Part 4: Infinite Family of `MultiSplitLFS ⊊ OpSwap` Separations & First No-`univ` Level-8 Witness -/

section Level8SeparationsAndNoUniv

/-- Cardinality of the `true` support of a Boolean mask `Fin k → Bool`. -/
private def maskCard {k : ℕ} (m : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => m i = true)).card

private lemma maskCard_false {k : ℕ} : maskCard (fun _ : Fin k => false) = 0 := by
  unfold maskCard; simp

private lemma maskCard_decide {k : ℕ} (S : Finset (Fin k)) :
    maskCard (fun i => decide (i ∈ S)) = S.card := by
  unfold maskCard; congr 1; ext i; simp

private lemma maskCard_flip_false {k : ℕ} (m : Fin k → Bool) (S : Finset (Fin k))
    (hmatch : ∀ i ∈ S, m i = false) :
    maskCard (fun i => if i ∈ S then true else m i) = maskCard m + S.card := by
  unfold maskCard
  have hset : (Finset.univ.filter fun i : Fin k => (if i ∈ S then true else m i) = true) =
      (Finset.univ.filter fun i : Fin k => m i = true) ∪ S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi : i ∈ S <;> simp [hi]
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => m i = true) S := by
    rw [Finset.disjoint_left]; intro i hm hi
    have h1 := (Finset.mem_filter.mp hm).2
    have h2 := hmatch i hi
    rw [h1] at h2; exact absurd h2 (by decide)
  rw [hset, Finset.card_union_of_disjoint hdisj]

private lemma maskCard_flip_true {k : ℕ} (m : Fin k → Bool) (S : Finset (Fin k))
    (hmatch : ∀ i ∈ S, m i = true) :
    S.card ≤ maskCard m ∧
    maskCard (fun i => if i ∈ S then false else m i) + S.card = maskCard m := by
  unfold maskCard
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin k => m i = true) := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmatch i hi⟩
  have hset : (Finset.univ.filter fun i : Fin k => (if i ∈ S then false else m i) = true) =
      (Finset.univ.filter fun i : Fin k => m i = true) \ S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hset]
  have hle := Finset.card_le_card hsub
  exact ⟨hle, by rw [Finset.card_sdiff_of_subset hsub]; omega⟩

private lemma fullSwapStep_symm {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : (Fin k → Bool) × Bool} (h : FullSwapStep ℱ st₁ st₂) :
    FullSwapStep ℱ st₂ st₁ := by
  rcases h with ⟨S, hS, hmatch, hw2, hs2⟩
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · intro i hi; rw [hs2, hw2]; simp [hi]
  · rw [hw2]; cases st₁.2 <;> rfl
  · funext i; rw [hs2, hw2]
    by_cases hi : i ∈ S
    · simp [hi, hmatch i hi]
    · simp [hi]

private lemma fullSwapPath_symm {k : ℕ} {ℱ : Finset (Finset (Fin k))}
    {st₁ st₂ : (Fin k → Bool) × Bool} (h : Relation.ReflTransGen (FullSwapStep ℱ) st₁ st₂) :
    Relation.ReflTransGen (FullSwapStep ℱ) st₂ st₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (fullSwapStep_symm hstep) ih

/-- **HEADLINE THEOREM 4 — Infinite Family of Strict `MultiSplitLFS ⊊ OpSwap` Separations
(`diamond_mod_not_MultiSplitLFS`):**
For EVERY `k ≥ 3`, EVERY `d ≥ 3` with `k % d ≠ 0` and `k % d ≠ 1`, and EVERY hypergraph `ℱ` on
`Fin k` satisfying `∀ S ∈ ℱ, S.card % d = 1 ∨ S = Finset.univ`:
`MultiSplitLFSPath (fun _ => ({()} : Finset Unit)) J ℱ` is **FALSE** for EVERY `J : Finset (Fin k)`!
Simultaneously proves that EVERY `(k, m)` in the infinite Level-8 family
`(m - 1) ∣ (2k - 1) ∧ 3m < 2k + 2` (`k = 8 m = 4`, `k = 11 m = 4`, `k = 13 m = 6`, ...)
is provably beyond Level-6 `MultiSplitLFS` — even with ALL sets of size `≡ 1 (mod m - 1)` + `univ`! -/
theorem diamond_mod_not_MultiSplitLFS {k d : ℕ} (hk : 3 ≤ k) (hd : 3 ≤ d)
    (hnd0 : k % d ≠ 0) (hnd1 : k % d ≠ 1)
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S ∈ ℱ, S.card % d = 1 ∨ S = Finset.univ)
    (J : Finset (Fin k)) :
    ¬ MultiSplitLFSPath (fun _ : Fin k => ({()} : Finset Unit)) J ℱ := by
  -- Step 1: Invariant for `FullSwapStep ℱ`:
  -- `w = false → c % d = 0 ∨ (c + 1) % d = k % d`,
  -- `w = true  → c % d = 1 ∨ c % d = k % d`.
  let InvFS : (Fin k → Bool) × Bool → Prop := fun st =>
    if st.2 then maskCard st.1 % d = 1 ∨ maskCard st.1 % d = k % d
    else maskCard st.1 % d = 0 ∨ (maskCard st.1 + 1) % d = k % d
  have hd_pos : 0 < d := by omega
  have hadd_mod1 : ∀ a b : ℕ, b % d = 1 → (a + b) % d = (a + 1) % d := fun a b hb => by
    rw [Nat.add_mod, hb, Nat.add_mod a 1, Nat.mod_eq_of_lt (by omega : 1 < d)]
  have hmod1_zero : ∀ a : ℕ, (a + 1) % d = 1 → a % d = 0 := fun a h => by
    have hlt := Nat.mod_lt a hd_pos
    have h1lt : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.add_mod, h1lt] at h
    by_cases hlt1 : a % d + 1 < d
    · rw [Nat.mod_eq_of_lt hlt1] at h; omega
    · have hEq : a % d + 1 = d := by omega
      rw [hEq, Nat.mod_self] at h; omega
  have hInvFS_step : ∀ {s₁ s₂}, FullSwapStep ℱ s₁ s₂ → InvFS s₁ → InvFS s₂ := by
    intro s₁ s₂ ⟨S, hS, hmatch, hw2, hs2⟩ h1
    rcases s₁ with ⟨m, w⟩; rcases s₂ with ⟨m', w'⟩
    dsimp only at hw2 hs2 hmatch
    subst hw2; subst hs2
    dsimp only [InvFS] at h1 ⊢
    rcases hℱ S hS with hmod | rfl
    · cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 ⊢
        rw [maskCard_flip_false m S hmatch, hadd_mod1 _ _ hmod]
        rcases h1 with h0 | hk1
        · left; rw [Nat.add_mod, h0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        · right; exact hk1
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h1 ⊢
        obtain ⟨_hle, heq⟩ := maskCard_flip_true m S hmatch
        have hcm : maskCard m % d = (maskCard (fun i => if i ∈ S then false else m i) + 1) % d := by
          rw [← heq, hadd_mod1 _ _ hmod]
        rcases h1 with h1' | hk1
        · left; exact hmod1_zero _ (hcm.symm.trans h1')
        · right; exact hcm.symm.trans hk1
    · cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 ⊢
        have hm0 : maskCard m = 0 := by
          unfold maskCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; simp [hmatch i (Finset.mem_univ i)]
        rw [maskCard_flip_false m Finset.univ hmatch, hm0, zero_add, Finset.card_univ, Fintype.card_fin]
        exact Or.inr rfl
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h1 ⊢
        have hm' : (fun i : Fin k => if i ∈ (Finset.univ : Finset (Fin k)) then false else m i) =
            fun _ => false := by funext i; simp
        rw [hm', maskCard_false]
        exact Or.inl (Nat.zero_mod d)
  have hInvFS_path : ∀ {s₁ s₂}, Relation.ReflTransGen (FullSwapStep ℱ) s₁ s₂ → InvFS s₁ → InvFS s₂ := by
    intro s₁ s₂ hp h1
    induction hp with
    | refl => exact h1
    | tail _ hst ih => exact hInvFS_step hst ih
  -- Step 2: Every `MultiSplitSwapStep (fun _ => {()}) J ℱ` step satisfies `S ⊆ J ∨ Disjoint S J`.
  have hMS_split : ∀ {s₁ s₂}, MultiSplitSwapStep (fun _ : Fin k => ({()} : Finset Unit)) J ℱ s₁ s₂ →
      ∃ S ∈ ℱ, (S ⊆ J ∨ Disjoint S J) ∧ (∀ i ∈ S, s₁.1 i = s₁.2) ∧
        s₂.2 = !s₁.2 ∧ s₂.1 = fun i => if i ∈ S then !s₁.2 else s₁.1 i := by
    intro s₁ s₂ ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
    refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
    by_cases h1 : (S ∩ J).Nonempty
    · left; intro x hx
      by_contra hxJ
      obtain ⟨y, hy⟩ := h1
      have hL : () ∈ (S ∩ J).biUnion (fun _ : Fin k => ({()} : Finset Unit)) :=
        Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_singleton_self ()⟩
      have hR : () ∈ (S \ J).biUnion (fun _ : Fin k => ({()} : Finset Unit)) :=
        Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxJ⟩, Finset.mem_singleton_self ()⟩
      exact Finset.disjoint_left.mp hcompat hL hR
    · right
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp h1
  have hMS_to_FS : ∀ {s₁ s₂},
      Relation.ReflTransGen (MultiSplitSwapStep (fun _ : Fin k => ({()} : Finset Unit)) J ℱ) s₁ s₂ →
      Relation.ReflTransGen (FullSwapStep ℱ) s₁ s₂ := by
    intro s₁ s₂ hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      obtain ⟨S, hS, _, hm, hw, hs⟩ := hMS_split hst
      exact Relation.ReflTransGen.tail ih ⟨S, hS, hm, hw, hs⟩
  intro ⟨w₀, Ps, hw₀_emp, _hPs_mem, _hPs_disj, hPs_J, hDiag, hSplit⟩
  set U : Finset (Fin k) := Ps.biUnion id
  have hUJ : Disjoint U J := Finset.disjoint_left.mpr fun i hiU hiJ => by
    rcases Finset.mem_biUnion.mp hiU with ⟨S, hS, hiS⟩
    exact Finset.disjoint_left.mp (hPs_J S hS) hiS hiJ
  -- Case split on whether `J = ∅`, `J = Finset.univ`, or `∅ ⊂ J ⊂ Finset.univ`!
  by_cases hJ0 : J = ∅
  · -- `J = ∅`: every `MultiSplitSwapStep` is a `FullSwapStep`!
    have hSplitPath : Relation.ReflTransGen (FullSwapStep ℱ)
        (fun i => decide (i ∈ U ∪ J), w₀) (fun i => decide (i ∈ J), true) := hMS_to_FS hSplit
    have hUJ_eq : U ∪ J = U := by rw [hJ0, Finset.union_empty]
    have hJ_eq : (fun i : Fin k => decide (i ∈ J)) = fun _ => false := by
      funext i; simp [hJ0]
    rw [hUJ_eq, hJ_eq] at hSplitPath
    have hFull : Relation.ReflTransGen (FullSwapStep ℱ) (fun _ => false, false) (fun _ => false, true) :=
      hDiag.trans hSplitPath
    have h0 : InvFS (fun _ => false, false) := by
      dsimp only [InvFS]; simp only [Bool.false_eq_true, ↓reduceIte, maskCard_false]; exact Or.inl (Nat.zero_mod d)
    have hbad := hInvFS_path hFull h0
    dsimp only [InvFS] at hbad
    simp only [↓reduceIte, maskCard_false, Nat.zero_mod] at hbad
    rcases hbad with h1 | h2
    · exact absurd h1 (by omega)
    · exact hnd0 h2.symm
  · by_cases hJu : J = Finset.univ
    · -- `J = Finset.univ`: `Disjoint U univ` forces `U = ∅`, and every step is a `FullSwapStep`!
      have hU0 : U = ∅ := by
        ext i; simp only [Finset.notMem_empty, iff_false]
        intro hi; exact Finset.disjoint_left.mp hUJ hi (hJu ▸ Finset.mem_univ i)
      cases w₀
      · -- `w₀ = false`: `(univ, false) →* (univ, true)` in `FullSwapStep`!
        have hSplitPath : Relation.ReflTransGen (FullSwapStep ℱ)
            (fun i => decide (i ∈ U ∪ J), false) (fun i => decide (i ∈ J), true) := hMS_to_FS hSplit
        have hrev := fullSwapPath_symm hSplitPath
        have h1 : InvFS (fun i => decide (i ∈ J), true) := by
          dsimp only [InvFS]; simp only [↓reduceIte, maskCard_decide, hJu, Finset.card_univ, Fintype.card_fin]; exact Or.inr trivial
        have hbad := hInvFS_path hrev h1
        dsimp only [InvFS] at hbad
        simp only [Bool.false_eq_true, ↓reduceIte, maskCard_decide, hU0, Finset.empty_union,
          hJu, Finset.card_univ, Fintype.card_fin] at hbad
        rcases hbad with h0 | hk1
        · exact hnd0 h0
        · have hlt := Nat.mod_lt k hd_pos
          have h1lt : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
          rw [Nat.add_mod, h1lt] at hk1
          by_cases hlt1 : k % d + 1 < d
          · rw [Nat.mod_eq_of_lt hlt1] at hk1; omega
          · have hEq : k % d + 1 = d := by omega
            rw [hEq, Nat.mod_self] at hk1; exact hnd0 hk1.symm
      · -- `w₀ = true`: `hDiag` gives `(∅, false) →* (∅, true)` in `FullSwapStep`!
        have hU_eq : (fun i : Fin k => decide (i ∈ U)) = fun _ => false := by
          funext i; simp [hU0]
        rw [hU_eq] at hDiag
        have h0 : InvFS (fun _ => false, false) := by
          dsimp only [InvFS]; simp only [Bool.false_eq_true, ↓reduceIte, maskCard_false]; exact Or.inl (Nat.zero_mod d)
        have hbad := hInvFS_path hDiag h0
        dsimp only [InvFS] at hbad
        simp only [↓reduceIte, maskCard_false, Nat.zero_mod] at hbad
        rcases hbad with h1 | h2
        · exact absurd h1 (by omega)
        · exact hnd0 h2.symm
    · -- Proper nonempty `∅ ⊂ J ⊂ univ`: `Finset.univ` can NEVER be used in `MultiSplitSwapStep`!
      have hInvMS_step : ∀ {s₁ s₂},
          MultiSplitSwapStep (fun _ : Fin k => ({()} : Finset Unit)) J ℱ s₁ s₂ →
          (maskCard s₁.1 + if s₁.2 then d - 1 else 0) % d =
          (maskCard s₂.1 + if s₂.2 then d - 1 else 0) % d := by
        intro s₁ s₂ hst
        obtain ⟨S, hS, hSJ, hmatch, hw2, hs2⟩ := hMS_split hst
        have hS_ne_univ : S ≠ Finset.univ := by
          intro hSu; subst hSu
          rcases hSJ with hsub | hdisj
          · exact hJu (Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x))
          · exact hJ0 (Finset.eq_empty_of_forall_notMem fun x hx =>
              Finset.disjoint_left.mp hdisj (Finset.mem_univ x) hx)
        have hmod : S.card % d = 1 := (hℱ S hS).resolve_right hS_ne_univ
        rcases s₁ with ⟨m, w⟩; rcases s₂ with ⟨m', w'⟩
        dsimp only at hw2 hs2 hmatch
        subst hw2; subst hs2
        cases w
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, add_zero]
          rw [maskCard_flip_false m S hmatch]
          have h1 : (maskCard m + S.card + (d - 1)) % d = (maskCard m + (S.card + (d - 1))) % d := by
            congr 1; omega
          rw [h1, Nat.add_mod, Nat.add_mod S.card, hmod]
          have h2 : (1 + (d - 1) % d) % d = 0 := by
            rw [Nat.mod_eq_of_lt (by omega : d - 1 < d)]
            have : 1 + (d - 1) = d := by omega
            rw [this, Nat.mod_self]
          rw [h2, add_zero, Nat.mod_mod]
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
          obtain ⟨_hle, heq⟩ := maskCard_flip_true m S hmatch
          rw [← heq]
          have h1 : (maskCard (fun i => if i ∈ S then false else m i) + S.card + (d - 1)) % d =
              (maskCard (fun i => if i ∈ S then false else m i) + (S.card + (d - 1))) % d := by
            congr 1; omega
          rw [h1, Nat.add_mod, Nat.add_mod S.card, hmod]
          have h2 : (1 + (d - 1) % d) % d = 0 := by
            rw [Nat.mod_eq_of_lt (by omega : d - 1 < d)]
            have : 1 + (d - 1) = d := by omega
            rw [this, Nat.mod_self]
          rw [h2, add_zero, Nat.mod_mod]
      have hInvMS_path : ∀ {s₁ s₂},
          Relation.ReflTransGen (MultiSplitSwapStep (fun _ : Fin k => ({()} : Finset Unit)) J ℱ) s₁ s₂ →
          (maskCard s₁.1 + if s₁.2 then d - 1 else 0) % d =
          (maskCard s₂.1 + if s₂.2 then d - 1 else 0) % d := by
        intro s₁ s₂ hp
        induction hp with
        | refl => rfl
        | tail _ hst ih => exact ih.trans (hInvMS_step hst)
      have hEq := hInvMS_path hSplit
      cases w₀
      · have hPs0 : Ps = ∅ := hw₀_emp rfl
        have hU0 : U = ∅ := by simp [U, hPs0]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, maskCard_decide, hU0,
          Finset.empty_union] at hEq
        have h1 : (J.card + (d - 1) + 1) % d = (J.card + 1) % d := by
          rw [Nat.add_mod (J.card + (d - 1)), ← hEq, ← Nat.add_mod]
        have h2 : J.card + (d - 1) + 1 = J.card + d := by omega
        rw [h2, Nat.add_mod_right] at h1
        have hlt := Nat.mod_lt J.card hd_pos
        have h1lt : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.add_mod, h1lt] at h1
        by_cases hlt1 : J.card % d + 1 < d
        · rw [Nat.mod_eq_of_lt hlt1] at h1; omega
        · have hEq' : J.card % d + 1 = d := by omega
          rw [hEq', Nat.mod_self] at h1; omega
      · simp only [↓reduceIte, maskCard_decide, Finset.card_union_of_disjoint hUJ] at hEq
        have hU_mod0 : U.card % d = 0 := by
          have h1 : (U.card + (J.card + (d - 1))) % d = (J.card + (d - 1)) % d := by
            simpa [Nat.add_assoc] using hEq
          rw [Nat.add_mod] at h1
          have hltU := Nat.mod_lt U.card hd_pos
          have hltJ := Nat.mod_lt (J.card + (d - 1)) hd_pos
          by_cases hsum : U.card % d + (J.card + (d - 1)) % d < d
          · rw [Nat.mod_eq_of_lt hsum] at h1; omega
          · have hsub : (U.card % d + (J.card + (d - 1)) % d) % d =
                U.card % d + (J.card + (d - 1)) % d - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at h1; omega
        have h0 : InvFS (fun _ => false, false) := by
          dsimp only [InvFS]; simp only [Bool.false_eq_true, ↓reduceIte, maskCard_false]; exact Or.inl (Nat.zero_mod d)
        have hU_inv := hInvFS_path hDiag h0
        dsimp only [InvFS] at hU_inv
        simp only [↓reduceIte, maskCard_decide, hU_mod0] at hU_inv
        rcases hU_inv with h1 | h2
        · exact absurd h1 (by omega)
        · exact hnd0 h2.symm

/-- **Concrete Infinite-Family Corollary (`diamond_1mk_not_MultiSplitLFS_of_dvd_2k_sub_1`):**
For EVERY `k ≥ 3`, `4 ≤ m < k` with `(m - 1) ∣ (2 * k - 1)`, EVERY `ℱ` contained in
`{S | |S| % (m - 1) = 1 ∨ S = univ}` (including `{singletons, A, univ}` AND `{singletons, ALL m-sets, univ}`!)
is provably NOT derivable by `MultiSplitLFSPath`! -/
theorem diamond_1mk_not_MultiSplitLFS_of_dvd_2k_sub_1 {k m : ℕ} (hk : 3 ≤ k) (hm4 : 4 ≤ m)
    (hdvd : (m - 1) ∣ (2 * k - 1))
    (ℱ : Finset (Finset (Fin k)))
    (hℱ : ∀ S ∈ ℱ, S.card % (m - 1) = 1 ∨ S = Finset.univ)
    (J : Finset (Fin k)) :
    ¬ MultiSplitLFSPath (fun _ : Fin k => ({()} : Finset Unit)) J ℱ := by
  have hd3 : 3 ≤ m - 1 := by omega
  have hnd0 : k % (m - 1) ≠ 0 := by
    intro h0
    have hdvd_k : (m - 1) ∣ k := Nat.dvd_of_mod_eq_zero h0
    have hdvd_2k : (m - 1) ∣ (2 * k) := dvd_mul_of_dvd_right hdvd_k 2
    have hdvd_1 : (m - 1) ∣ (2 * k - (2 * k - 1)) := Nat.dvd_sub hdvd_2k hdvd
    have hsub1 : 2 * k - (2 * k - 1) = 1 := by omega
    rw [hsub1] at hdvd_1
    have hle := Nat.le_of_dvd (by omega) hdvd_1
    omega
  have hnd1 : k % (m - 1) ≠ 1 := by
    intro h1
    have hdiv := Nat.div_add_mod k (m - 1)
    rw [h1] at hdiv
    have hmul : 2 * ((m - 1) * (k / (m - 1))) = (m - 1) * (2 * (k / (m - 1))) := by ring
    have h2k1 : 2 * k - 1 = (m - 1) * (2 * (k / (m - 1))) + 1 := by omega
    have hmod1 : (2 * k - 1) % (m - 1) = 1 := by
      rw [h2k1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod0 : (2 * k - 1) % (m - 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  exact diamond_mod_not_MultiSplitLFS hk hd3 hnd0 hnd1 ℱ hℱ J

/-! #### First No-`univ` Level-8 `OpSwap` Witness: `k = 9, sizes = {1, 6, 8}` -/

/-- Minimal no-`univ` Level-8 hypergraph on `Fin 9`: ALL 9 singletons + `{0..5}` + `{3..8}` + `{0..7}`
(ZERO `X_univ` premise!). -/
def F9_168_min : Finset (Finset (Fin 9)) :=
  (Finset.univ.image (fun i : Fin 9 => ({i} : Finset (Fin 9)))) ∪
  {{0, 1, 2, 3, 4, 5}, {3, 4, 5, 6, 7, 8}, {0, 1, 2, 3, 4, 5, 6, 7}}

/-- Full symmetric no-`univ` hypergraph on `Fin 9`: ALL subsets of size `1, 6, 8` (`102` sets,
ZERO `X_univ` premise!). -/
def F9_168_all : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S : Finset (Fin 9) => S.card = 1 ∨ S.card = 6 ∨ S.card = 8)

private def mkM9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Fin 9 → Bool
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7 | 8 => b8

private def mkO9 (o0 o1 o2 o3 o4 o5 o6 o7 o8 : OpKind) : Fin 9 → OpKind
  | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | 4 => o4 | 5 => o5 | 6 => o6 | 7 => o7 | 8 => o8

private lemma op9_step_set {ℱ : Finset (Finset (Fin 9))} (sK sW : Bool) (m m' : Fin 9 → Bool)
    (op : Fin 9 → OpKind) (S : Finset (Fin 9)) (hS : S ∈ ℱ)
    (hm : ∀ i ∈ S, m i = sW) (ho : ∀ i ∈ S, op i = .free)
    (heq : ∀ i : Fin 9, (if i ∈ S then !sW else m i) = m' i) :
    OpSwapStep ℱ ⟨sK, sW, m, op⟩ ⟨sK, !sW, m', op⟩ := by
  have hfn : (fun i => if i ∈ S then !sW else m i) = m' := funext heq
  rw [← hfn]
  exact OpSwapStep.swapSet sK sW m op S hS hm ho

private lemma op9_step_K (ℱ : Finset (Finset (Fin 9))) (sK sW : Bool) (m m' : Fin 9 → Bool)
    (op : Fin 9 → OpKind) (h1 : ∀ i : Fin 9, m i = sK) (h2 : ∀ i : Fin 9, m' i = !sK) :
    OpSwapStep ℱ ⟨sK, sW, m, op⟩ ⟨!sK, sW, m', op⟩ := by
  have hm1 : m = fun _ => sK := funext h1
  have hm2 : m' = fun _ => !sK := funext h2
  rw [hm1, hm2]
  cases sK
  · exact OpSwapStep.swapK12 sW op
  · exact OpSwapStep.swapK21 sW op

private lemma op9_step_upd (ℱ : Finset (Finset (Fin 9))) {sK sW sW' : Bool} {m : Fin 9 → Bool}
    {op op' : Fin 9 → OpKind} {i₀ : Fin 9} {k' : OpKind}
    (hstep : OpSwapStep ℱ ⟨sK, sW, m, op⟩ ⟨sK, sW', m, Function.update op i₀ k'⟩)
    (heq : ∀ i : Fin 9, Function.update op i₀ k' i = op' i) :
    OpSwapStep ℱ ⟨sK, sW, m, op⟩ ⟨sK, sW', m, op'⟩ := by
  have hfn : Function.update op i₀ k' = op' := funext heq
  rwa [hfn] at hstep

/-- **Explicit 28-Macro-Step Level-8 `OpSwap` Path on `F9_168_min` (ZERO `X_univ` premise!).** -/
theorem opSwapPath_9_168 :
    Relation.ReflTransGen (OpSwapStep F9_168_min)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
  have hSingle : ∀ i : Fin 9, ({i} : Finset (Fin 9)) ∈ F9_168_min := fun i =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hA6 : ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)) ∈ F9_168_min := by
    unfold F9_168_min; simp
  have hB6 : ({3, 4, 5, 6, 7, 8} : Finset (Fin 9)) ∈ F9_168_min := by
    unfold F9_168_min; simp
  have hA8 : ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 9)) ∈ F9_168_min := by
    unfold F9_168_min; simp
  let F := OpKind.free
  let P1 := OpKind.proj1
  let P2 := OpKind.proj2
  let L := OpKind.leftFact
  let R := OpKind.rightFact
  have hstart : (⟨false, false, fun _ => false, fun _ => F⟩ : OpState 9) =
      ⟨false, false, mkM9 false false false false false false false false false,
                     mkO9 F F F F F F F F F⟩ := by
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  have hgoal : (⟨true, true, fun _ => true, fun _ => F⟩ : OpState 9) =
      ⟨true, true, mkM9 true true true true true true true true true,
                   mkO9 F F F F F F F F F⟩ := by
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  rw [hstart, hgoal]
  -- Phase 1: `swapSet+(8)`, `swapSet-(6)`, `P1L(8)`, `swapSet-(7)`, `P1L(6)`, `swapSet-(0..5)`
  have s01 := op9_step_set false false
    (mkM9 false false false false false false false false false)
    (mkM9 true true true true true true true true false)
    (mkO9 F F F F F F F F F) {0, 1, 2, 3, 4, 5, 6, 7} hA8 (by decide) (by decide) (by decide)
  have s02 := op9_step_set false true
    (mkM9 true true true true true true true true false)
    (mkM9 true true true true true true false true false)
    (mkO9 F F F F F F F F F) {6} (hSingle 6) (by decide) (by decide) (by decide)
  have s03a := op9_step_upd F9_168_min (op := mkO9 F F F F F F F F F) (op' := mkO9 F F F F F F F F P1)
    (OpSwapStep.insProj1 false false (mkM9 true true true true true true false true false)
      (mkO9 F F F F F F F F F) 8 rfl rfl) (by decide)
  have s03b := op9_step_upd F9_168_min (op := mkO9 F F F F F F F F P1) (op' := mkO9 F F F F F F F F L)
    (OpSwapStep.swapP1L false (mkM9 true true true true true true false true false)
      (mkO9 F F F F F F F F P1) 8 (hSingle 8) rfl) (by decide)
  have s04 := op9_step_set false true
    (mkM9 true true true true true true false true false)
    (mkM9 true true true true true true false false false)
    (mkO9 F F F F F F F F L) {7} (hSingle 7) (by decide) (by decide) (by decide)
  have s05a := op9_step_upd F9_168_min (op := mkO9 F F F F F F F F L) (op' := mkO9 F F F F F F P1 F L)
    (OpSwapStep.insProj1 false false (mkM9 true true true true true true false false false)
      (mkO9 F F F F F F F F L) 6 rfl rfl) (by decide)
  have s05b := op9_step_upd F9_168_min (op := mkO9 F F F F F F P1 F L) (op' := mkO9 F F F F F F L F L)
    (OpSwapStep.swapP1L false (mkM9 true true true true true true false false false)
      (mkO9 F F F F F F P1 F L) 6 (hSingle 6) rfl) (by decide)
  have s06 := op9_step_set false true
    (mkM9 true true true true true true false false false)
    (mkM9 false false false false false false false false false)
    (mkO9 F F F F F F L F L) {0, 1, 2, 3, 4, 5} hA6 (by decide) (by decide) (by decide)
  -- Phase 2: `swapK(0→1)`, `insProj2(0, 1, 2)`, `swapK(1→0)`
  have s07 := op9_step_K F9_168_min false false
    (mkM9 false false false false false false false false false)
    (mkM9 true true true true true true true true true)
    (mkO9 F F F F F F L F L) (by decide) (by decide)
  have s08a := op9_step_upd F9_168_min (op := mkO9 F F F F F F L F L) (op' := mkO9 P2 F F F F F L F L)
    (OpSwapStep.insProj2 true false (mkM9 true true true true true true true true true)
      (mkO9 F F F F F F L F L) 0 rfl rfl) (by decide)
  have s08b := op9_step_upd F9_168_min (op := mkO9 P2 F F F F F L F L) (op' := mkO9 P2 P2 F F F F L F L)
    (OpSwapStep.insProj2 true false (mkM9 true true true true true true true true true)
      (mkO9 P2 F F F F F L F L) 1 rfl rfl) (by decide)
  have s08c := op9_step_upd F9_168_min (op := mkO9 P2 P2 F F F F L F L) (op' := mkO9 P2 P2 P2 F F F L F L)
    (OpSwapStep.insProj2 true false (mkM9 true true true true true true true true true)
      (mkO9 P2 P2 F F F F L F L) 2 rfl rfl) (by decide)
  have s08d := op9_step_K F9_168_min true false
    (mkM9 true true true true true true true true true)
    (mkM9 false false false false false false false false false)
    (mkO9 P2 P2 P2 F F F L F L) (by decide) (by decide)
  -- Phase 3: clear `L` on `{6, 8}`, convert `P2` on `{0, 1, 2}` to `R`, fill `{3..8}`, `swapSet-(3..8)`
  have s09 := op9_step_set false false
    (mkM9 false false false false false false false false false)
    (mkM9 false false false true false false false false false)
    (mkO9 P2 P2 P2 F F F L F L) {3} (hSingle 3) (by decide) (by decide) (by decide)
  have s10a := op9_step_upd F9_168_min (op := mkO9 P2 P2 P2 F F F L F L) (op' := mkO9 P2 P2 P2 F F F P1 F L)
    (OpSwapStep.swapLP1 false (mkM9 false false false true false false false false false)
      (mkO9 P2 P2 P2 F F F L F L) 6 (hSingle 6) rfl) (by decide)
  have s10b := op9_step_upd F9_168_min (op := mkO9 P2 P2 P2 F F F P1 F L) (op' := mkO9 P2 P2 P2 F F F F F L)
    (OpSwapStep.remProj1 false false (mkM9 false false false true false false false false false)
      (mkO9 P2 P2 P2 F F F P1 F L) 6 rfl rfl) (by decide)
  have s11 := op9_step_set false false
    (mkM9 false false false true false false false false false)
    (mkM9 false false false true true false false false false)
    (mkO9 P2 P2 P2 F F F F F L) {4} (hSingle 4) (by decide) (by decide) (by decide)
  have s12a := op9_step_upd F9_168_min (op := mkO9 P2 P2 P2 F F F F F L) (op' := mkO9 P2 P2 P2 F F F F F P1)
    (OpSwapStep.swapLP1 false (mkM9 false false false true true false false false false)
      (mkO9 P2 P2 P2 F F F F F L) 8 (hSingle 8) rfl) (by decide)
  have s12b := op9_step_upd F9_168_min (op := mkO9 P2 P2 P2 F F F F F P1) (op' := mkO9 P2 P2 P2 F F F F F F)
    (OpSwapStep.remProj1 false false (mkM9 false false false true true false false false false)
      (mkO9 P2 P2 P2 F F F F F P1) 8 rfl rfl) (by decide)
  have s13 := op9_step_set false false
    (mkM9 false false false true true false false false false)
    (mkM9 false false false true true true false false false)
    (mkO9 P2 P2 P2 F F F F F F) {5} (hSingle 5) (by decide) (by decide) (by decide)
  have s14 := op9_step_upd F9_168_min (op := mkO9 P2 P2 P2 F F F F F F) (op' := mkO9 R P2 P2 F F F F F F)
    (OpSwapStep.swapQ2R false (mkM9 false false false true true true false false false)
      (mkO9 P2 P2 P2 F F F F F F) 0 (hSingle 0) rfl) (by decide)
  have s15 := op9_step_set false false
    (mkM9 false false false true true true false false false)
    (mkM9 false false false true true true true false false)
    (mkO9 R P2 P2 F F F F F F) {6} (hSingle 6) (by decide) (by decide) (by decide)
  have s16 := op9_step_upd F9_168_min (op := mkO9 R P2 P2 F F F F F F) (op' := mkO9 R R P2 F F F F F F)
    (OpSwapStep.swapQ2R false (mkM9 false false false true true true true false false)
      (mkO9 R P2 P2 F F F F F F) 1 (hSingle 1) rfl) (by decide)
  have s17 := op9_step_set false false
    (mkM9 false false false true true true true false false)
    (mkM9 false false false true true true true true false)
    (mkO9 R R P2 F F F F F F) {7} (hSingle 7) (by decide) (by decide) (by decide)
  have s18 := op9_step_upd F9_168_min (op := mkO9 R R P2 F F F F F F) (op' := mkO9 R R R F F F F F F)
    (OpSwapStep.swapQ2R false (mkM9 false false false true true true true true false)
      (mkO9 R R P2 F F F F F F) 2 (hSingle 2) rfl) (by decide)
  have s19 := op9_step_set false false
    (mkM9 false false false true true true true true false)
    (mkM9 false false false true true true true true true)
    (mkO9 R R R F F F F F F) {8} (hSingle 8) (by decide) (by decide) (by decide)
  have s20 := op9_step_set false true
    (mkM9 false false false true true true true true true)
    (mkM9 false false false false false false false false false)
    (mkO9 R R R F F F F F F) {3, 4, 5, 6, 7, 8} hB6 (by decide) (by decide) (by decide)
  -- Phase 4: `swapK(0→1)`, clear `R` on `{0, 1, 2}`, `swapSet-(0..5)`, `swapSet+(0..7)`!
  have s21 := op9_step_K F9_168_min false false
    (mkM9 false false false false false false false false false)
    (mkM9 true true true true true true true true true)
    (mkO9 R R R F F F F F F) (by decide) (by decide)
  have s22a := op9_step_upd F9_168_min (op := mkO9 R R R F F F F F F) (op' := mkO9 P2 R R F F F F F F)
    (OpSwapStep.swapRQ2 true (mkM9 true true true true true true true true true)
      (mkO9 R R R F F F F F F) 0 (hSingle 0) rfl) (by decide)
  have s22b := op9_step_upd F9_168_min (op := mkO9 P2 R R F F F F F F) (op' := mkO9 F R R F F F F F F)
    (OpSwapStep.remProj2 true true (mkM9 true true true true true true true true true)
      (mkO9 P2 R R F F F F F F) 0 rfl rfl) (by decide)
  have s23 := op9_step_set true true
    (mkM9 true true true true true true true true true)
    (mkM9 true true true true true true false true true)
    (mkO9 F R R F F F F F F) {6} (hSingle 6) (by decide) (by decide) (by decide)
  have s24a := op9_step_upd F9_168_min (op := mkO9 F R R F F F F F F) (op' := mkO9 F P2 R F F F F F F)
    (OpSwapStep.swapRQ2 true (mkM9 true true true true true true false true true)
      (mkO9 F R R F F F F F F) 1 (hSingle 1) rfl) (by decide)
  have s24b := op9_step_upd F9_168_min (op := mkO9 F P2 R F F F F F F) (op' := mkO9 F F R F F F F F F)
    (OpSwapStep.remProj2 true true (mkM9 true true true true true true false true true)
      (mkO9 F P2 R F F F F F F) 1 rfl rfl) (by decide)
  have s25 := op9_step_set true true
    (mkM9 true true true true true true false true true)
    (mkM9 true true true true true true false false true)
    (mkO9 F F R F F F F F F) {7} (hSingle 7) (by decide) (by decide) (by decide)
  have s26a := op9_step_upd F9_168_min (op := mkO9 F F R F F F F F F) (op' := mkO9 F F P2 F F F F F F)
    (OpSwapStep.swapRQ2 true (mkM9 true true true true true true false false true)
      (mkO9 F F R F F F F F F) 2 (hSingle 2) rfl) (by decide)
  have s26b := op9_step_upd F9_168_min (op := mkO9 F F P2 F F F F F F) (op' := mkO9 F F F F F F F F F)
    (OpSwapStep.remProj2 true true (mkM9 true true true true true true false false true)
      (mkO9 F F P2 F F F F F F) 2 rfl rfl) (by decide)
  have s27 := op9_step_set true true
    (mkM9 true true true true true true false false true)
    (mkM9 false false false false false false false false true)
    (mkO9 F F F F F F F F F) {0, 1, 2, 3, 4, 5} hA6 (by decide) (by decide) (by decide)
  have s28 := op9_step_set true false
    (mkM9 false false false false false false false false true)
    (mkM9 true true true true true true true true true)
    (mkO9 F F F F F F F F F) {0, 1, 2, 3, 4, 5, 6, 7} hA8 (by decide) (by decide) (by decide)
  -- Assemble the 4 phases cleanly!
  have p1 := (((((((Relation.ReflTransGen.single s01).tail s02).tail s03a).tail s03b).tail s04).tail
    s05a).tail s05b).tail s06
  have p2 := ((((Relation.ReflTransGen.single s07).tail s08a).tail s08b).tail s08c).tail s08d
  have p3 := (((((((((((((Relation.ReflTransGen.single s09).tail s10a).tail s10b).tail s11).tail
    s12a).tail s12b).tail s13).tail s14).tail s15).tail s16).tail s17).tail s18).tail s19).tail s20
  have p4 := (((((((((Relation.ReflTransGen.single s21).tail s22a).tail s22b).tail s23).tail
    s24a).tail s24b).tail s25).tail s26a).tail s26b).tail s27
  exact ((p1.trans p2).trans (p3.trans p4)).tail s28

/-- **HEADLINE THEOREM 5 — First No-`univ` Level-8 `OpSwap` Identifiability Theorem
(`diamond9_168_min_PGIdentifiable`, `diamond9_168_all_PGIdentifiable`):**
On `diamondGraph 9`, singletons + `{0..5}` + `{3..8}` + `{0..7}` (**ZERO `X_univ` premise!**)
identifies `P(E)` unconditionally over all finite domains! -/
theorem diamond9_168_min_PGIdentifiable :
    PGIdentifiable (diamondGraph 9) (diamondPremises 9 F9_168_min) {vE 9} ∅ :=
  diamond_PGIdentifiable_of_OpSwap (by omega) F9_168_min opSwapPath_9_168

theorem diamond9_168_all_PGIdentifiable :
    PGIdentifiable (diamondGraph 9) (diamondPremises 9 F9_168_all) {vE 9} ∅ := by
  have hsub : F9_168_min ⊆ F9_168_all := by decide
  have hpath : Relation.ReflTransGen (OpSwapStep F9_168_all)
      ⟨false, false, fun _ => false, fun _ => .free⟩
      ⟨true, true, fun _ => true, fun _ => .free⟩ := by
    have hmono : ∀ s₁ s₂, Relation.ReflTransGen (OpSwapStep F9_168_min) s₁ s₂ →
        Relation.ReflTransGen (OpSwapStep F9_168_all) s₁ s₂ := by
      intro s₁ s₂ hp
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hst ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hst with
        | swapK12 sW op => exact OpSwapStep.swapK12 sW op
        | swapK21 sW op => exact OpSwapStep.swapK21 sW op
        | swapSet sK sW m op S hS hm ho => exact OpSwapStep.swapSet sK sW m op S (hsub hS) hm ho
        | insProj1 sK sW m op i₀ hm ho => exact OpSwapStep.insProj1 sK sW m op i₀ hm ho
        | remProj1 sK sW m op i₀ hm ho => exact OpSwapStep.remProj1 sK sW m op i₀ hm ho
        | insProj2 sK sW m op i₀ hm ho => exact OpSwapStep.insProj2 sK sW m op i₀ hm ho
        | remProj2 sK sW m op i₀ hm ho => exact OpSwapStep.remProj2 sK sW m op i₀ hm ho
        | swapP1L sK m op i₀ hi₀ ho => exact OpSwapStep.swapP1L sK m op i₀ (hsub hi₀) ho
        | swapLP1 sK m op i₀ hi₀ ho => exact OpSwapStep.swapLP1 sK m op i₀ (hsub hi₀) ho
        | swapQ2R sK m op i₀ hi₀ ho => exact OpSwapStep.swapQ2R sK m op i₀ (hsub hi₀) ho
        | swapRQ2 sK m op i₀ hi₀ ho => exact OpSwapStep.swapRQ2 sK m op i₀ (hsub hi₀) ho
    exact hmono _ _ opSwapPath_9_168
  exact diamond_PGIdentifiable_of_OpSwap (by omega) F9_168_all hpath

/-- **No-`univ` Level-6 Failure (`diamond9_168_all_not_MultiSplitLFS`):**
Even with ALL `102` subsets of size `1, 6, 8` on `Fin 9`, `MultiSplitLFSPath` (`LFS`!) FAILS for
EVERY `J : Finset (Fin 9)`! Proved via the 2-residue mod-5 invariant `((c + (if w then 4 else 0)) % 5 ∈ {0, 2})`! -/
theorem diamond9_168_all_not_MultiSplitLFS (J : Finset (Fin 9)) :
    ¬ MultiSplitLFSPath (fun _ : Fin 9 => ({()} : Finset Unit)) J F9_168_all := by
  let Inv5 : (Fin 9 → Bool) × Bool → Prop := fun st =>
    (maskCard st.1 + if st.2 then 4 else 0) % 5 = 0 ∨
    (maskCard st.1 + if st.2 then 4 else 0) % 5 = 2
  have hmc_le9 : ∀ m : Fin 9 → Bool, maskCard m ≤ 9 := fun m => by
    unfold maskCard
    calc (Finset.univ.filter fun i : Fin 9 => m i = true).card
        ≤ (Finset.univ : Finset (Fin 9)).card := Finset.card_filter_le _ _
      _ = 9 := by simp
  have hInv5_step : ∀ {s₁ s₂}, FullSwapStep F9_168_all s₁ s₂ → Inv5 s₁ → Inv5 s₂ := by
    intro s₁ s₂ ⟨S, hS, hmatch, hw2, hs2⟩ h1
    rcases s₁ with ⟨m, w⟩; rcases s₂ with ⟨m', w'⟩
    dsimp only at hw2 hs2 hmatch
    subst hw2; subst hs2
    have hSc := (Finset.mem_filter.mp hS).2
    have hmle := hmc_le9 m
    dsimp only [Inv5] at h1 ⊢
    rcases hSc with hc1 | hc6 | hc8
    · cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false] at h1 ⊢
        rw [maskCard_flip_false m S hmatch, hc1]; omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero] at h1 ⊢
        obtain ⟨hle, heq⟩ := maskCard_flip_true m S hmatch; rw [hc1] at hle heq; omega
    · cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false] at h1 ⊢
        rw [maskCard_flip_false m S hmatch, hc6]; omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero] at h1 ⊢
        obtain ⟨hle, heq⟩ := maskCard_flip_true m S hmatch; rw [hc6] at hle heq; omega
    · cases w
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false] at h1 ⊢
        have hfl := maskCard_flip_false m S hmatch
        have hle' := hmc_le9 (fun i => if i ∈ S then true else m i)
        rw [hfl, hc8] at hle' ⊢
        -- `maskCard m + 8 ≤ 9` gives `maskCard m ≤ 1`; with `h1 : maskCard m % 5 ∈ {0, 2}`, `maskCard m = 0`!
        omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero] at h1 ⊢
        obtain ⟨hle, heq⟩ := maskCard_flip_true m S hmatch
        rw [hc8] at hle heq
        -- `8 ≤ maskCard m ≤ 9`; with `(maskCard m + 4) % 5 ∈ {0, 2}`, `maskCard m = 8`!
        omega
  have hInv5_path : ∀ {s₁ s₂}, Relation.ReflTransGen (FullSwapStep F9_168_all) s₁ s₂ →
      Inv5 s₁ → Inv5 s₂ := by
    intro s₁ s₂ hp h1
    induction hp with
    | refl => exact h1
    | tail _ hst ih => exact hInv5_step hst ih
  have hMS_split : ∀ {s₁ s₂}, MultiSplitSwapStep (fun _ : Fin 9 => ({()} : Finset Unit)) J F9_168_all s₁ s₂ →
      ∃ S ∈ F9_168_all, (S ⊆ J ∨ Disjoint S J) ∧ (∀ i ∈ S, s₁.1 i = s₁.2) ∧
        s₂.2 = !s₁.2 ∧ s₂.1 = fun i => if i ∈ S then !s₁.2 else s₁.1 i := by
    intro s₁ s₂ ⟨S, hS, hcompat, hmatch, hw2, hs2⟩
    refine ⟨S, hS, ?_, hmatch, hw2, hs2⟩
    by_cases h1 : (S ∩ J).Nonempty
    · left; intro x hx
      by_contra hxJ
      obtain ⟨y, hy⟩ := h1
      exact Finset.disjoint_left.mp hcompat
        (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_singleton_self ()⟩)
        (Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxJ⟩, Finset.mem_singleton_self ()⟩)
    · right; rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp h1
  have hMS_to_FS : ∀ {s₁ s₂},
      Relation.ReflTransGen (MultiSplitSwapStep (fun _ : Fin 9 => ({()} : Finset Unit)) J F9_168_all) s₁ s₂ →
      Relation.ReflTransGen (FullSwapStep F9_168_all) s₁ s₂ := by
    intro s₁ s₂ hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih =>
      obtain ⟨S, hS, _, hm, hw, hs⟩ := hMS_split hst
      exact Relation.ReflTransGen.tail ih ⟨S, hS, hm, hw, hs⟩
  intro ⟨w₀, Ps, hw₀_emp, _hPs_mem, _hPs_disj, hPs_J, hDiag, hSplit⟩
  set U : Finset (Fin 9) := Ps.biUnion id
  have hUJ : Disjoint U J := Finset.disjoint_left.mpr fun i hiU hiJ => by
    rcases Finset.mem_biUnion.mp hiU with ⟨S, hS, hiS⟩
    exact Finset.disjoint_left.mp (hPs_J S hS) hiS hiJ
  have hJ_le9 : J.card ≤ 9 := by simpa using Finset.card_le_univ J
  have hU_le9 : U.card + J.card ≤ 9 := by
    rw [← Finset.card_union_of_disjoint hUJ]; simpa using Finset.card_le_univ (U ∪ J)
  have h0 : Inv5 (fun _ => false, false) := by
    dsimp only [Inv5]; simp [maskCard_false]
  -- Case 1: `2 ≤ J.card ≤ 7` — NO 8-set can be contained in `J` or disjoint from `J`,
  -- so `(maskCard + if w then 4 else 0) % 5` is strictly invariant along `hSplit`!
  by_cases hmid : 2 ≤ J.card ∧ J.card ≤ 7
  · have hstep_strict : ∀ {s₁ s₂},
        MultiSplitSwapStep (fun _ : Fin 9 => ({()} : Finset Unit)) J F9_168_all s₁ s₂ →
        (maskCard s₁.1 + if s₁.2 then 4 else 0) % 5 =
        (maskCard s₂.1 + if s₂.2 then 4 else 0) % 5 := by
      intro s₁ s₂ hst
      obtain ⟨S, hS, hSJ, hmatch, hw2, hs2⟩ := hMS_split hst
      have hSc := (Finset.mem_filter.mp hS).2
      have hne8 : S.card ≠ 8 := by
        intro h8
        rcases hSJ with hsub | hdisj
        · have := Finset.card_le_card hsub; omega
        · have hle : S.card + J.card ≤ 9 := by
            rw [← Finset.card_union_of_disjoint hdisj]; simpa using Finset.card_le_univ (S ∪ J)
          omega
      rcases s₁ with ⟨m, w⟩; rcases s₂ with ⟨m', w'⟩
      dsimp only at hw2 hs2 hmatch
      subst hw2; subst hs2
      rcases hSc with hc1 | hc6 | hc8
      · cases w
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
          rw [maskCard_flip_false m S hmatch, hc1]; omega
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
          obtain ⟨hle, heq⟩ := maskCard_flip_true m S hmatch; rw [hc1] at hle heq; omega
      · cases w
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Bool.not_false]
          rw [maskCard_flip_false m S hmatch, hc6]; omega
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
          obtain ⟨hle, heq⟩ := maskCard_flip_true m S hmatch; rw [hc6] at hle heq; omega
      · exact absurd hc8 hne8
    have hpath_strict : ∀ {s₁ s₂},
        Relation.ReflTransGen (MultiSplitSwapStep (fun _ : Fin 9 => ({()} : Finset Unit)) J F9_168_all) s₁ s₂ →
        (maskCard s₁.1 + if s₁.2 then 4 else 0) % 5 =
        (maskCard s₂.1 + if s₂.2 then 4 else 0) % 5 := by
      intro s₁ s₂ hp
      induction hp with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hstep_strict hst)
    have hEq := hpath_strict hSplit
    cases w₀
    · have hPs0 : Ps = ∅ := hw₀_emp rfl
      have hU0 : U = ∅ := by simp [U, hPs0]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, maskCard_decide, hU0,
        Finset.empty_union] at hEq
      omega
    · simp only [↓reduceIte, maskCard_decide, Finset.card_union_of_disjoint hUJ] at hEq
      have hU_inv := hInv5_path hDiag h0
      dsimp only [Inv5] at hU_inv
      simp only [↓reduceIte, maskCard_decide] at hU_inv
      omega
  · -- Case 2: `J.card ∈ {0, 1, 8, 9}` — `Inv5` on `FullSwapStep` kills EVERY case!
    have hJcases : J.card = 0 ∨ J.card = 1 ∨ J.card = 8 ∨ J.card = 9 := by omega
    rcases hJcases with h0c | h1c | h8c | h9c
    · -- `J = ∅`: `(∅, F) →* (U, w₀) →* (∅, T)` violates `Inv5` at `(∅, T)`!
      have hJ0 : J = ∅ := Finset.card_eq_zero.mp h0c
      have hSplit' : Relation.ReflTransGen (FullSwapStep F9_168_all)
          (fun i => decide (i ∈ U), w₀) (fun i => decide (i ∈ J), true) := by
        have h1 : U ∪ J = U := by rw [hJ0, Finset.union_empty]
        rw [h1] at hSplit; exact hMS_to_FS hSplit
      have hbad := hInv5_path (hDiag.trans hSplit') h0
      dsimp only [Inv5] at hbad
      simp only [↓reduceIte, maskCard_decide, h0c] at hbad
      omega
    · -- `J.card = 1`: `(J, T)` satisfies `Inv5` (`(1 + 4) % 5 = 0`), so reverse `hSplit` preserves `Inv5`!
      have hEnd : Inv5 (fun i => decide (i ∈ J), true) := by
        dsimp only [Inv5]; simp [maskCard_decide, h1c]
      have hbad := hInv5_path (fullSwapPath_symm (hMS_to_FS hSplit)) hEnd
      dsimp only [Inv5] at hbad
      cases w₀
      · have hPs0 : Ps = ∅ := hw₀_emp rfl
        have hU0 : U = ∅ := by simp [U, hPs0]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, maskCard_decide, hU0,
          Finset.empty_union, h1c] at hbad
        omega
      · simp only [↓reduceIte, maskCard_decide, Finset.card_union_of_disjoint hUJ, h1c] at hbad
        have hU_inv := hInv5_path hDiag h0
        dsimp only [Inv5] at hU_inv
        simp only [↓reduceIte, maskCard_decide] at hU_inv
        omega
    · -- `J.card = 8`: `(J, T)` satisfies `Inv5` (`(8 + 4) % 5 = 2`), so reverse `hSplit` preserves `Inv5`!
      have hEnd : Inv5 (fun i => decide (i ∈ J), true) := by
        dsimp only [Inv5]; simp [maskCard_decide, h8c]
      have hbad := hInv5_path (fullSwapPath_symm (hMS_to_FS hSplit)) hEnd
      dsimp only [Inv5] at hbad
      cases w₀
      · have hPs0 : Ps = ∅ := hw₀_emp rfl
        have hU0 : U = ∅ := by simp [U, hPs0]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, maskCard_decide, hU0,
          Finset.empty_union, h8c] at hbad
        omega
      · simp only [↓reduceIte, maskCard_decide, Finset.card_union_of_disjoint hUJ, h8c] at hbad
        have hU_inv := hInv5_path hDiag h0
        dsimp only [Inv5] at hU_inv
        simp only [↓reduceIte, maskCard_decide] at hU_inv
        omega
    · -- `J.card = 9`: `U = ∅`; if `w₀ = true`, `hDiag` violates `Inv5`; if `w₀ = false`, `(univ, F) →* (univ, T)`!
      have hU0c : U.card = 0 := by omega
      have hU0 : U = ∅ := Finset.card_eq_zero.mp hU0c
      cases w₀
      · have hStuck : ∀ s₂, Relation.ReflTransGen (FullSwapStep F9_168_all)
            (fun i => decide (i ∈ J), false) s₂ → s₂ = (fun i => decide (i ∈ J), false) := by
          intro s₂ hp
          induction hp with
          | refl => rfl
          | tail _ hst ih =>
            rw [ih] at hst
            rcases hst with ⟨S, hS, hmatch, _, _⟩
            have hSc := (Finset.mem_filter.mp hS).2
            have hne : S.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨i, hi⟩ := hne
            have hJu : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using h9c)
            have h1 := hmatch i hi
            simp [hJu] at h1
        have hSplit' : Relation.ReflTransGen (FullSwapStep F9_168_all)
            (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) := by
          have h1 : U ∪ J = J := by rw [hU0, Finset.empty_union]
          rw [h1] at hSplit; exact hMS_to_FS hSplit
        have heq := hStuck _ hSplit'
        have htf : (true : Bool) ≠ false := by decide
        exact htf (congrArg Prod.snd heq)
      · have hbad := hInv5_path hDiag h0
        dsimp only [Inv5] at hbad
        simp only [↓reduceIte, maskCard_decide, hU0c] at hbad
        omega

end Level8SeparationsAndNoUniv

end TCDiamondGeneral
end Causality
