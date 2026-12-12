import Causality.TCTNGenInvL9

/-!
# Grand Unified Level-10 Two-Sided Wire Operator-Swap Calculus (`TNGenInvL10`) & Strict 10-Level Separation (`TNGenInvL9 ⊊ TNGenInvL10`)

This module introduces **Level 10** of the general all-finite-domain partial-scope identifiability
hierarchy (`TNGenInvL10`), extending `TNGenInvL9` with **two-sided double-anchor wire
generalized-inverse operator swapping (`TwoSidedOpSwap`)**, and establishes the **10th strict
separation** `TNGenInvL9 ⊊ TNGenInvL10` on a **7-node, 4-premise** ADMG `G7_L10_conf`
(plus the 7-node purely Markovian witness `G7_L10_markov`)!

## Headline Results

### Part 1: Abstract Two-Sided Wire Generalized-Inverse Operator-Swap (`TwoSidedOpSwap`)
- **`TwoSidedOpKind`** (8 wire operator states):
  - Free wires: `f0` (`B₁`), `f1` (`B₂`)
  - Single-flipped wires: `op001` (`B₁ G₁ B₂`), `op110` (`B₂ G₂ B₁`), `op100` (`B₂ G₁ B₁`), `op011` (`B₁ G₂ B₂`)
  - **Double-sided cross-model wires** (unreachable in `TNGenInvL1..L9`!): `op101` (`B₂ G₁ B₂`), `op010` (`B₁ G₂ B₁`)
- **`TwoSidedOpState K`**, **`TwoSidedOpSwapStep 𝒢 ℱ`** (arbitrary left hypergraph `𝒢` and right hypergraph `ℱ`).
- **`tensorTwoSidedOpSwap_eq`**: Unconditional soundness over ALL finite dimensions and ALL
  unconstrained signed real tensors (zero positivity, zero rank, zero SVD — pure `exists_generalized_inverse`).

### Part 2: General Semi-Markovian ADMG Rule & Grand Unified Level-10 Calculus (`TNGenInvL10`)
- **`admgTwoSidedOpSwap_PGIdentifiable`**: General semi-Markovian ADMG lifting of `TwoSidedOpSwap`
  to arbitrary two-anchor factor partitions `P_T = F_K ∪ (⋃_i F_B i) ∪ F_E`.
- **`TNGenInvL10Derivable`** & **`TNGenInvL10Identifies`**: Grand unified Level-10 calculus
  combining all 13 constructors of `TNGenInvL9Derivable` with `tnTwoSidedOpSwap`.
- **`TNGenInvL10Derivable.sound`**, **`TNGenInvL10Identifies.sound`**, **`TNGenInvL9Derivable.toTNGenInvL10`**.

### Part 3: Minimal 7-Node, 4-Premise Level-10 Witnesses (`G7_L10_conf` & `G7_L10_markov`)
- **`G7_L10_conf`** (7-vertex semi-Markovian ADMG: `A₀ ↔ A₁ ↔ A₂`, `A₀ → A₂`, `A₁ → A₂`, `A_i → B_i → E`)
  and **`G7_L10_markov`** (7-vertex purely Markovian DAG, zero confounders) with ONLY **4 premises**:
  `Y({0, 1}) = P(B₀, B₁, A₂)`, `X({0}) = P(E | do(A₀, A₁, A₂, B₁, B₂))`,
  `X({0, 1}) = P(E | do(A₀, A₁, A₂, B₂))`, `X({1, 2}) = P(E | do(A₀, A₁, A₂, B₀))`.
- **`twoSidedOpSwapPath_L10`**: Explicit **6-step** derivation using ONLY ONE generalized inverse `G₁₀`
  (forming `B₂₀ G₁₀ B₂₀` mid-derivation!).
- **`g7_l10_conf_TNGenInvL10Identifies`**, **`g7_l10_conf_PGIdentifiable`**,
  **`g7_l10_markov_TNGenInvL10Identifies`**, **`g7_l10_markov_PGIdentifiable`**.

### Part 4: Formal 10th Strict Separation (`TNGenInvL9 ⊊ TNGenInvL10`)
- **`not_dynBlockOpSwap_of_common_mem`** & **`not_multiSplitLFS_of_common_mem`**: Universal 1D sign-flip
  impossibility whenever all sets in `ℱ` share a common wire.
- **`TNGenInvL9Derivable_preserves_Inv10`**: Exact preservation of the 3-clause invariant `Inv10`
  across ALL 13 constructors of `TNGenInvL9Derivable` on `(G7_L10_conf, 𝒟10)`.
- **`g7_l10_conf_not_TNGenInvL9Identifies`**, **`tngeninvL9_incomplete_general`**,
  **`tngeninvL10_strictly_stronger_than_tngeninvL9`**.
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCTNGenInvL10

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCGenMCT TCPlus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCFourierObstruction
open TCGroupGaugeObstruction TCDiamondFrontier TCCyclicLRProj
open TCTNGenInv TCTNGenInvL8 TCTNGenInvL9

set_option linter.unusedSectionVars false

/-! ### Part 1: Abstract Two-Sided Wire Generalized-Inverse Operator-Swap Calculus -/

section TwoSidedOpSwap

/-- Eight wire-level generalized-inverse operator kinds on a two-sided wire `x_i → y_i`:
- `f0`: `B₁`
- `f1`: `B₂`
- `op001`: `B₁ G₁ B₂`
- `op110`: `B₂ G₂ B₁`
- `op100`: `B₂ G₁ B₁`
- `op011`: `B₁ G₂ B₂`
- `op101`: `B₂ G₁ B₂` (double-sided cross-model operator!)
- `op010`: `B₁ G₂ B₁` (double-sided cross-model operator!) -/
inductive TwoSidedOpKind : Type where
  | f0
  | f1
  | op001
  | op110
  | op100
  | op011
  | op101
  | op010
  deriving DecidableEq, Repr

/-- Left (K-side) model attachment of a `TwoSidedOpKind`. -/
def leftAtt : TwoSidedOpKind → Bool
  | .f0 | .op001 | .op011 | .op010 => false
  | .f1 | .op110 | .op100 | .op101 => true

/-- Right (E-side) model attachment of a `TwoSidedOpKind`. -/
def rightAtt : TwoSidedOpKind → Bool
  | .f0 | .op110 | .op100 | .op010 => false
  | .f1 | .op001 | .op011 | .op101 => true

/-- Encode `(l, g, r)` with collapse `B_g G_g B_g = B_g`. -/
def encWireOp (l g r : Bool) : TwoSidedOpKind :=
  match l, g, r with
  | false, false, false => .f0
  | true,  true,  true  => .f1
  | false, false, true  => .op001
  | true,  true,  false => .op110
  | true,  false, false => .op100
  | false, true,  true  => .op011
  | true,  false, true  => .op101
  | false, true,  false => .op010

/-- Valid single-wire transition under a left-side swap `Y(T)` from `sK = c` to `!c`. -/
inductive LeftWireStep : Bool → TwoSidedOpKind → TwoSidedOpKind → Prop where
  | direct0 : LeftWireStep false .f0 .f1
  | direct1 : LeftWireStep true  .f1 .f0
  | expand0 : LeftWireStep false .f0 .op100
  | expand1 : LeftWireStep true  .f1 .op011
  | flip (c g r : Bool) (hne : ¬ (c = g ∧ r = g)) :
      LeftWireStep c (encWireOp c g r) (encWireOp (!c) g r)

/-- Valid single-wire transition under a right-side swap `X(S)` from `sE = c` to `!c`. -/
inductive RightWireStep : Bool → TwoSidedOpKind → TwoSidedOpKind → Prop where
  | direct0 : RightWireStep false .f0 .f1
  | direct1 : RightWireStep true  .f1 .f0
  | expand0 : RightWireStep false .f0 .op001
  | expand1 : RightWireStep true  .f1 .op110
  | flip (c l g : Bool) (hne : ¬ (l = g ∧ c = g)) :
      RightWireStep c (encWireOp l g c) (encWireOp l g (!c))

/-- State of the two-sided wire operator-swap calculus on wire index type `K`. -/
structure TwoSidedOpState (K : Type) where
  sK : Bool
  sE : Bool
  wire : K → TwoSidedOpKind

/-- Single-step relation `TwoSidedOpSwapStep 𝒢 ℱ` for left hypergraph `𝒢` and right hypergraph `ℱ`. -/
inductive TwoSidedOpSwapStep {K : Type} [DecidableEq K]
    (𝒢 ℱ : Finset (Finset K)) : TwoSidedOpState K → TwoSidedOpState K → Prop where
  | swapY (T : Finset K) (hT : T ∈ 𝒢) (st₁ st₂ : TwoSidedOpState K)
      (hsK : st₂.sK = !st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i, i ∉ T → st₂.wire i = st₁.wire i)
      (hin : ∀ i, i ∈ T → LeftWireStep st₁.sK (st₁.wire i) (st₂.wire i)) :
      TwoSidedOpSwapStep 𝒢 ℱ st₁ st₂
  | swapX (S : Finset K) (hS : S ∈ ℱ) (st₁ st₂ : TwoSidedOpState K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = !st₁.sE)
      (hout : ∀ i, i ∉ S → st₂.wire i = st₁.wire i)
      (hin : ∀ i, i ∈ S → RightWireStep st₁.sE (st₁.wire i) (st₂.wire i)) :
      TwoSidedOpSwapStep 𝒢 ℱ st₁ st₂

section EvalTwoSided

variable {K : Type} [Fintype K] [DecidableEq K]
variable {Ix Iy : K → Type}
variable [∀ i, Fintype (Ix i)] [∀ i, DecidableEq (Ix i)]
variable [∀ i, Fintype (Iy i)] [∀ i, DecidableEq (Iy i)]

/-- Wire operator matrix `wireOpMat B₁ B₂ G₁ G₂ op x y`. -/
def wireOpMat {X Y : Type} [Fintype X] [Fintype Y]
    (B₁ B₂ : X → Y → ℝ) (G₁ G₂ : Y → X → ℝ) (op : TwoSidedOpKind) (x : X) (y : Y) : ℝ :=
  match op with
  | .f0    => B₁ x y
  | .f1    => B₂ x y
  | .op001 => ∑ y' : Y, ∑ x' : X, B₁ x y' * G₁ y' x' * B₂ x' y
  | .op110 => ∑ y' : Y, ∑ x' : X, B₂ x y' * G₂ y' x' * B₁ x' y
  | .op100 => ∑ y' : Y, ∑ x' : X, B₂ x y' * G₁ y' x' * B₁ x' y
  | .op011 => ∑ y' : Y, ∑ x' : X, B₁ x y' * G₂ y' x' * B₂ x' y
  | .op101 => ∑ y' : Y, ∑ x' : X, B₂ x y' * G₁ y' x' * B₂ x' y
  | .op010 => ∑ y' : Y, ∑ x' : X, B₁ x y' * G₂ y' x' * B₁ x' y

private lemma wireOpMat_enc {X Y : Type} [Fintype X] [Fintype Y]
    (B₁ B₂ : X → Y → ℝ) (G₁ G₂ : Y → X → ℝ)
    (hG₁ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₁ x y' * G₁ y' x' * B₁ x' y) = B₁ x y)
    (hG₂ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₂ x y' * G₂ y' x' * B₂ x' y) = B₂ x y)
    (l g r : Bool) (x : X) (y : Y) :
    wireOpMat B₁ B₂ G₁ G₂ (encWireOp l g r) x y =
      ∑ y' : Y, ∑ x' : X,
        (if l then B₂ x y' else B₁ x y') *
        (if g then G₂ y' x' else G₁ y' x') *
        (if r then B₂ x' y else B₁ x' y) := by
  cases l <;> cases g <;> cases r <;> simp [encWireOp, wireOpMat, hG₁, hG₂]

/-- Factor a `LeftWireStep c op₁ op₂` as `∑ y', B_c(x, y') * R(y', y)` and `∑ y', B_{!c}(x, y') * R(y', y)`. -/
private lemma leftWireStep_factor {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (B₁ B₂ : X → Y → ℝ) (G₁ G₂ : Y → X → ℝ)
    (hG₁ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₁ x y' * G₁ y' x' * B₁ x' y) = B₁ x y)
    (hG₂ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₂ x y' * G₂ y' x' * B₂ x' y) = B₂ x y)
    {c : Bool} {op₁ op₂ : TwoSidedOpKind} (h : LeftWireStep c op₁ op₂) :
    ∃ R : Y → Y → ℝ,
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₁ x y = ∑ y' : Y, (if c then B₂ x y' else B₁ x y') * R y' y) ∧
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₂ x y = ∑ y' : Y, (if !c then B₂ x y' else B₁ x y') * R y' y) := by
  cases h with
  | direct0 =>
    refine ⟨fun y' y => if y' = y then 1 else 0, fun x y => ?_, fun x y => ?_⟩
    · simp [wireOpMat]
    · simp [wireOpMat]
  | direct1 =>
    refine ⟨fun y' y => if y' = y then 1 else 0, fun x y => ?_, fun x y => ?_⟩
    · simp [wireOpMat]
    · simp [wireOpMat]
  | expand0 =>
    refine ⟨fun y' y => ∑ x' : X, G₁ y' x' * B₁ x' y, fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
      rw [← hG₁ x y]; apply Finset.sum_congr rfl; intro y' _
      apply Finset.sum_congr rfl; intro x' _; ring
    · simp only [wireOpMat, Bool.not_false, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y' _
      apply Finset.sum_congr rfl; intro x' _; ring
  | expand1 =>
    refine ⟨fun y' y => ∑ x' : X, G₂ y' x' * B₂ x' y, fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, ↓reduceIte, Finset.mul_sum]
      rw [← hG₂ x y]; apply Finset.sum_congr rfl; intro y' _
      apply Finset.sum_congr rfl; intro x' _; ring
    · simp only [wireOpMat, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y' _
      apply Finset.sum_congr rfl; intro x' _; ring
  | flip c g r _ =>
    refine ⟨fun y' y => ∑ x' : X, (if g then G₂ y' x' else G₁ y' x') * (if r then B₂ x' y else B₁ x' y),
      fun x y => ?_, fun x y => ?_⟩
    · rw [wireOpMat_enc B₁ B₂ G₁ G₂ hG₁ hG₂ c g r x y]
      apply Finset.sum_congr rfl; intro y' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _; ring
    · rw [wireOpMat_enc B₁ B₂ G₁ G₂ hG₁ hG₂ (!c) g r x y]
      apply Finset.sum_congr rfl; intro y' _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x' _; ring

/-- Factor a `RightWireStep c op₁ op₂` as `∑ x', L(x, x') * B_c(x', y)` and `∑ x', L(x, x') * B_{!c}(x', y)`. -/
private lemma rightWireStep_factor {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (B₁ B₂ : X → Y → ℝ) (G₁ G₂ : Y → X → ℝ)
    (hG₁ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₁ x y' * G₁ y' x' * B₁ x' y) = B₁ x y)
    (hG₂ : ∀ x y, (∑ y' : Y, ∑ x' : X, B₂ x y' * G₂ y' x' * B₂ x' y) = B₂ x y)
    {c : Bool} {op₁ op₂ : TwoSidedOpKind} (h : RightWireStep c op₁ op₂) :
    ∃ L : X → X → ℝ,
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₁ x y = ∑ x' : X, L x x' * (if c then B₂ x' y else B₁ x' y)) ∧
      (∀ x y, wireOpMat B₁ B₂ G₁ G₂ op₂ x y = ∑ x' : X, L x x' * (if !c then B₂ x' y else B₁ x' y)) := by
  cases h with
  | direct0 =>
    refine ⟨fun x x' => if x = x' then 1 else 0, fun x y => ?_, fun x y => ?_⟩
    · simp [wireOpMat]
    · simp [wireOpMat]
  | direct1 =>
    refine ⟨fun x x' => if x = x' then 1 else 0, fun x y => ?_, fun x y => ?_⟩
    · simp [wireOpMat]
    · simp [wireOpMat]
  | expand0 =>
    refine ⟨fun x x' => ∑ y' : Y, B₁ x y' * G₁ y' x', fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, Bool.false_eq_true, ↓reduceIte]
      rw [← hG₁ x y, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _
      rw [Finset.sum_mul]
    · simp only [wireOpMat, Bool.not_false, ↓reduceIte]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _
      rw [Finset.sum_mul]
  | expand1 =>
    refine ⟨fun x x' => ∑ y' : Y, B₂ x y' * G₂ y' x', fun x y => ?_, fun x y => ?_⟩
    · simp only [wireOpMat, ↓reduceIte]
      rw [← hG₂ x y, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _
      rw [Finset.sum_mul]
    · simp only [wireOpMat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _
      rw [Finset.sum_mul]
  | flip c l g _ =>
    refine ⟨fun x x' => ∑ y' : Y, (if l then B₂ x y' else B₁ x y') * (if g then G₂ y' x' else G₁ y' x'),
      fun x y => ?_, fun x y => ?_⟩
    · rw [wireOpMat_enc B₁ B₂ G₁ G₂ hG₁ hG₂ l g c x y, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
    · rw [wireOpMat_enc B₁ B₂ G₁ G₂ hG₁ hG₂ l g (!c) x y, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]

/-- Scalar contraction value of a `TwoSidedOpState K`. -/
def evalTwoSidedState
    (K₁ K₂ : (∀ i : K, Ix i) → ℝ)
    (B₁ B₂ : ∀ i : K, Ix i → Iy i → ℝ)
    (G₁ G₂ : ∀ i : K, Iy i → Ix i → ℝ)
    (E₁ E₂ : (∀ i : K, Iy i) → ℝ)
    (st : TwoSidedOpState K) : ℝ :=
  ∑ x : (∀ i : K, Ix i), ∑ y : (∀ i : K, Iy i),
    (if st.sK then K₂ x else K₁ x) *
    (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (st.wire i) (x i) (y i)) *
    (if st.sE then E₂ y else E₁ y)

/-- **HEADLINE THEOREM 1 — Unconditional Soundness of `TwoSidedOpSwap` over ALL Finite Dimensions
(`tensorTwoSidedOpSwap_eq`):** Zero positivity, zero rank, zero SVD! -/
theorem tensorTwoSidedOpSwap_eq
    (𝒢 ℱ : Finset (Finset K))
    (K₁ K₂ : (∀ i : K, Ix i) → ℝ)
    (B₁ B₂ : ∀ i : K, Ix i → Iy i → ℝ)
    (E₁ E₂ : (∀ i : K, Iy i) → ℝ)
    (hY : ∀ T ∈ 𝒢, ∀ (xR : ∀ i : (Finset.univ \ T : Finset K), Ix i) (yT : ∀ i : T, Iy i),
      ∑ xT : (∀ i : T, Ix i), K₁ (mergeSub T xT xR) * (∏ i : T, B₁ i.val (xT i) (yT i)) =
      ∑ xT : (∀ i : T, Ix i), K₂ (mergeSub T xT xR) * (∏ i : T, B₂ i.val (xT i) (yT i)))
    (hX : ∀ S ∈ ℱ, ∀ (xS : ∀ i : S, Ix i) (yR : ∀ i : (Finset.univ \ S : Finset K), Iy i),
      ∑ yS : (∀ i : S, Iy i), (∏ i : S, B₁ i.val (xS i) (yS i)) * E₁ (mergeSub S yS yR) =
      ∑ yS : (∀ i : S, Iy i), (∏ i : S, B₂ i.val (xS i) (yS i)) * E₂ (mergeSub S yS yR))
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    (∑ x : (∀ i : K, Ix i), ∑ y : (∀ i : K, Iy i), K₁ x * (∏ i : K, B₁ i (x i) (y i)) * E₁ y) =
    (∑ x : (∀ i : K, Ix i), ∑ y : (∀ i : K, Iy i), K₂ x * (∏ i : K, B₂ i (x i) (y i)) * E₂ y) := by
  have hG₁_ex : ∀ i : K, ∃ G : Matrix (Iy i) (Ix i) ℝ,
      Matrix.of (B₁ i) * G * Matrix.of (B₁ i) = Matrix.of (B₁ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₁ i))
  have hG₂_ex : ∀ i : K, ∃ G : Matrix (Iy i) (Ix i) ℝ,
      Matrix.of (B₂ i) * G * Matrix.of (B₂ i) = Matrix.of (B₂ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₂ i))
  let G₁ : ∀ i : K, Iy i → Ix i → ℝ := fun i => Classical.choose (hG₁_ex i)
  let G₂ : ∀ i : K, Iy i → Ix i → ℝ := fun i => Classical.choose (hG₂_ex i)
  have hG₁ : ∀ i x y, (∑ y' : Iy i, ∑ x' : Ix i, B₁ i x y' * G₁ i y' x' * B₁ i x' y) = B₁ i x y := by
    intro i x y
    have hm := congrFun (congrFun (Classical.choose_spec (hG₁_ex i)) x) y
    change (∑ x' : Ix i, (∑ y' : Iy i, B₁ i x y' * G₁ i y' x') * B₁ i x' y) = B₁ i x y at hm
    rw [← hm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  have hG₂ : ∀ i x y, (∑ y' : Iy i, ∑ x' : Ix i, B₂ i x y' * G₂ i y' x' * B₂ i x' y) = B₂ i x y := by
    intro i x y
    have hm := congrFun (congrFun (Classical.choose_spec (hG₂_ex i)) x) y
    change (∑ x' : Ix i, (∑ y' : Iy i, B₂ i x y' * G₂ i y' x') * B₂ i x' y) = B₂ i x y at hm
    rw [← hm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  have hstep : ∀ st₁ st₂, TwoSidedOpSwapStep 𝒢 ℱ st₁ st₂ →
      evalTwoSidedState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₁ =
      evalTwoSidedState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₂ := by
    intro st₁ st₂ hst
    cases hst with
    | swapY T hT st₁ st₂ hsK hsE hout hin =>
      have hR_ex : ∀ i : T, ∃ R : Iy i.val → Iy i.val → ℝ,
          (∀ x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) x y =
            ∑ y' : Iy i.val, (if st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R y' y) ∧
          (∀ x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) x y =
            ∑ y' : Iy i.val, (if !st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R y' y) :=
        fun i => leftWireStep_factor (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (hG₁ i.val) (hG₂ i.val) (hin i.val i.2)
      let R : ∀ i : T, Iy i.val → Iy i.val → ℝ := fun i => Classical.choose (hR_ex i)
      have hR₁ : ∀ (i : T) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) x y =
          ∑ y' : Iy i.val, (if st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R i y' y :=
        fun i => (Classical.choose_spec (hR_ex i)).1
      have hR₂ : ∀ (i : T) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) x y =
          ∑ y' : Iy i.val, (if !st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R i y' y :=
        fun i => (Classical.choose_spec (hR_ex i)).2
      have hrew : ∀ (c : Bool) (w : K → TwoSidedOpKind)
          (hw_in : ∀ (i : T) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) x y =
            ∑ y' : Iy i.val, (if c then B₂ i.val x y' else B₁ i.val x y') * R i y' y)
          (hw_out : ∀ i, i ∉ T → w i = st₁.wire i),
          evalTwoSidedState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨c, st₁.sE, w⟩ =
          ∑ xR : (∀ i : (Finset.univ \ T : Finset K), Ix i),
          ∑ y : (∀ i : K, Iy i),
          ∑ yT : (∀ i : T, Iy i),
            (∑ xT : (∀ i : T, Ix i),
              (if c then K₂ (mergeSub T xT xR) else K₁ (mergeSub T xT xR)) *
              (∏ i : T, if c then B₂ i.val (xT i) (yT i) else B₁ i.val (xT i) (yT i))) *
            (∏ i : T, R i (yT i) (y i.val)) *
            (∏ i : (Finset.univ \ T : Finset K),
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (xR i) (y i.val)) *
            (if st₁.sE then E₂ y else E₁ y) := by
        intro c w hw_in hw_out
        dsimp only [evalTwoSidedState]
        rw [← Equiv.sum_comp (splitPi (I := Ix) T).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro xR _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        have hinner : ∀ xT : (∀ i : T, Ix i),
            (if c then K₂ ((splitPi (I := Ix) T).symm (xT, xR)) else K₁ ((splitPi (I := Ix) T).symm (xT, xR))) *
            (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) ((splitPi (I := Ix) T).symm (xT, xR) i) (y i)) *
            (if st₁.sE then E₂ y else E₁ y) =
            ∑ yT : (∀ i : T, Iy i),
              ((if c then K₂ (mergeSub T xT xR) else K₁ (mergeSub T xT xR)) *
               (∏ i : T, if c then B₂ i.val (xT i) (yT i) else B₁ i.val (xT i) (yT i))) *
              (∏ i : T, R i (yT i) (y i.val)) *
              (∏ i : (Finset.univ \ T : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (xR i) (y i.val)) *
              (if st₁.sE then E₂ y else E₁ y) := by
          intro xT
          have hsp : (splitPi (I := Ix) T).symm (xT, xR) = mergeSub T xT xR := rfl
          rw [hsp]
          have hprod :
              (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) (mergeSub T xT xR i) (y i)) =
              (∏ i : (Finset.univ \ T : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (xR i) (y i.val)) *
              (∏ i : T, ∑ y' : Iy i.val, (if c then B₂ i.val (xT i) y' else B₁ i.val (xT i) y') * R i y' (y i.val)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ T)]
            congr 1
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ T := (Finset.mem_sdiff.mp i.2).2
              rw [hw_out i.val hi]; simp only [mergeSub, hi, ↓reduceDIte]
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              simp only [mergeSub, i.2, ↓reduceDIte]; exact hw_in i (xT i) (y i.val)
          rw [hprod, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro yT _
          rw [Finset.prod_mul_distrib]; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro yT _
        simp_rw [← Finset.sum_mul]
      have hst₁_eq : st₁ = ⟨st₁.sK, st₁.sE, st₁.wire⟩ := rfl
      have hst₂_eq : st₂ = ⟨!st₁.sK, st₁.sE, st₂.wire⟩ := by
        cases st₂; dsimp only at hsK hsE; subst hsK; subst hsE; rfl
      rw [hst₁_eq, hrew st₁.sK st₁.wire hR₁ (fun _ _ => rfl),
        hst₂_eq, hrew (!st₁.sK) st₂.wire hR₂ hout]
      apply Finset.sum_congr rfl; intro xR _
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro yT _
      congr 3
      cases st₁.sK
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hY T hT xR yT
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hY T hT xR yT).symm
    | swapX S hS st₁ st₂ hsK hsE hout hin =>
      have hL_ex : ∀ i : S, ∃ L : Ix i.val → Ix i.val → ℝ,
          (∀ x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) x y =
            ∑ x' : Ix i.val, L x x' * (if st₁.sE then B₂ i.val x' y else B₁ i.val x' y)) ∧
          (∀ x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) x y =
            ∑ x' : Ix i.val, L x x' * (if !st₁.sE then B₂ i.val x' y else B₁ i.val x' y)) :=
        fun i => rightWireStep_factor (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (hG₁ i.val) (hG₂ i.val) (hin i.val i.2)
      let L : ∀ i : S, Ix i.val → Ix i.val → ℝ := fun i => Classical.choose (hL_ex i)
      have hL₁ : ∀ (i : S) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) x y =
          ∑ x' : Ix i.val, L i x x' * (if st₁.sE then B₂ i.val x' y else B₁ i.val x' y) :=
        fun i => (Classical.choose_spec (hL_ex i)).1
      have hL₂ : ∀ (i : S) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) x y =
          ∑ x' : Ix i.val, L i x x' * (if !st₁.sE then B₂ i.val x' y else B₁ i.val x' y) :=
        fun i => (Classical.choose_spec (hL_ex i)).2
      have hrew : ∀ (c : Bool) (w : K → TwoSidedOpKind)
          (hw_in : ∀ (i : S) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) x y =
            ∑ x' : Ix i.val, L i x x' * (if c then B₂ i.val x' y else B₁ i.val x' y))
          (hw_out : ∀ i, i ∉ S → w i = st₁.wire i),
          evalTwoSidedState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨st₁.sK, c, w⟩ =
          ∑ x : (∀ i : K, Ix i),
          ∑ yR : (∀ i : (Finset.univ \ S : Finset K), Iy i),
          ∑ xS : (∀ i : S, Ix i),
            (if st₁.sK then K₂ x else K₁ x) *
            (∏ i : S, L i (x i.val) (xS i)) *
            (∏ i : (Finset.univ \ S : Finset K),
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x i.val) (yR i)) *
            (∑ yS : (∀ i : S, Iy i),
              (∏ i : S, if c then B₂ i.val (xS i) (yS i) else B₁ i.val (xS i) (yS i)) *
              (if c then E₂ (mergeSub S yS yR) else E₁ (mergeSub S yS yR))) := by
        intro c w hw_in hw_out
        dsimp only [evalTwoSidedState]
        apply Finset.sum_congr rfl; intro x _
        rw [← Equiv.sum_comp (splitPi (I := Iy) S).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro yR _
        have hinner : ∀ yS : (∀ i : S, Iy i),
            (if st₁.sK then K₂ x else K₁ x) *
            (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) (x i) ((splitPi (I := Iy) S).symm (yS, yR) i)) *
            (if c then E₂ ((splitPi (I := Iy) S).symm (yS, yR)) else E₁ ((splitPi (I := Iy) S).symm (yS, yR))) =
            ∑ xS : (∀ i : S, Ix i),
              (if st₁.sK then K₂ x else K₁ x) *
              (∏ i : S, L i (x i.val) (xS i)) *
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x i.val) (yR i)) *
              ((∏ i : S, if c then B₂ i.val (xS i) (yS i) else B₁ i.val (xS i) (yS i)) *
               (if c then E₂ (mergeSub S yS yR) else E₁ (mergeSub S yS yR))) := by
          intro yS
          have hsp : (splitPi (I := Iy) S).symm (yS, yR) = mergeSub S yS yR := rfl
          rw [hsp]
          have hprod :
              (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) (x i) (mergeSub S yS yR i)) =
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x i.val) (yR i)) *
              (∏ i : S, ∑ x' : Ix i.val, L i (x i.val) x' * (if c then B₂ i.val x' (yS i) else B₁ i.val x' (yS i))) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            congr 1
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
              rw [hw_out i.val hi]; simp only [mergeSub, hi, ↓reduceDIte]
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              simp only [mergeSub, i.2, ↓reduceDIte]; exact hw_in i (x i.val) (yS i)
          rw [hprod, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro xS _
          rw [Finset.prod_mul_distrib]; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro xS _
        rw [← Finset.mul_sum]
      have hst₁_eq : st₁ = ⟨st₁.sK, st₁.sE, st₁.wire⟩ := rfl
      have hst₂_eq : st₂ = ⟨st₁.sK, !st₁.sE, st₂.wire⟩ := by
        cases st₂; dsimp only at hsK hsE; subst hsK; subst hsE; rfl
      rw [hst₁_eq, hrew st₁.sE st₁.wire hL₁ (fun _ _ => rfl),
        hst₂_eq, hrew (!st₁.sE) st₂.wire hL₂ hout]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro yR _
      apply Finset.sum_congr rfl; intro xS _
      congr 1
      cases st₁.sE
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hX S hS xS yR
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hX S hS xS yR).symm
  have hgen : ∀ st₁ st₂, Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ) st₁ st₂ →
      evalTwoSidedState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₁ =
      evalTwoSidedState K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hgen _ _ hpath
  simpa only [evalTwoSidedState, wireOpMat, Bool.false_eq_true, ↓reduceIte] using heq

end EvalTwoSided

end TwoSidedOpSwap

/-! ### Part 2: General Semi-Markovian ADMG Lifting & Level-10 Unified Calculus (`TNGenInvL10`) -/

section ADMGTwoSidedOpSwap

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def patchL10 {Dom : ObsDomain V} (A : Finset V) (a : ∀ v : A, Dom.Dom v.val)
    (base : ObsAssign Dom) : ObsAssign Dom :=
  fun v => if hv : v ∈ A then a ⟨v, hv⟩ else base v

private lemma patchL10_mem {Dom : ObsDomain V} {A : Finset V} (a : ∀ v : A, Dom.Dom v.val)
    (base : ObsAssign Dom) {v : V} (hv : v ∈ A) : patchL10 A a base v = a ⟨v, hv⟩ := by
  simp [patchL10, hv]

private lemma patchL10_notMem {Dom : ObsDomain V} {A : Finset V} (a : ∀ v : A, Dom.Dom v.val)
    (base : ObsAssign Dom) {v : V} (hv : v ∉ A) : patchL10 A a base v = base v := by
  simp [patchL10, hv]

private lemma patchL10_comm {Dom : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (a : ∀ v : A, Dom.Dom v.val) (b : ∀ v : B, Dom.Dom v.val) (base : ObsAssign Dom) :
    patchL10 A a (patchL10 B b base) = patchL10 B b (patchL10 A a base) := by
  funext v
  by_cases hvA : v ∈ A
  · have hvB : v ∉ B := Finset.disjoint_left.mp hAB hvA
    simp [patchL10, hvA, hvB]
  · simp [patchL10, hvA]

private def splitDisjL10 {Dom : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), Dom.Dom v.val) ≃
      ((∀ v : A, Dom.Dom v.val) × (∀ v : B, Dom.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v :=
    if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
    else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by
    funext ⟨v, hv⟩; by_cases hvA : v ∈ A <;> simp [hvA]
  right_inv p := by
    rcases p with ⟨a, b⟩; ext ⟨v, hv⟩
    · simp [hv]
    · have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv; simp [hvA]

private lemma patchL10_union {Dom : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (a : ∀ v : A, Dom.Dom v.val) (b : ∀ v : B, Dom.Dom v.val) (base : ObsAssign Dom) :
    patchL10 (A ∪ B) ((splitDisjL10 hAB).symm (a, b)) base = patchL10 A a (patchL10 B b base) := by
  funext v; simp only [patchL10, splitDisjL10, Equiv.coe_fn_symm_mk]
  by_cases hvA : v ∈ A
  · simp [hvA]
  · by_cases hvB : v ∈ B <;> simp [hvA, hvB]

private noncomputable def splitBiUnionL10 {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    (S : Finset K) (I : K → Finset V) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j)) :
    (∀ v : S.biUnion I, Dom.Dom v.val) ≃ (∀ i : S, ∀ v : I i.val, Dom.Dom v.val) where
  toFun f i v := f ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun g v :=
    let i := Classical.choose (Finset.mem_biUnion.mp v.2)
    let hi := Classical.choose_spec (Finset.mem_biUnion.mp v.2)
    g ⟨i, hi.1⟩ ⟨v.val, hi.2⟩
  left_inv f := by
    funext ⟨v, hv⟩; dsimp only
  right_inv g := by
    funext ⟨i, hiS⟩ ⟨v, hvI⟩; dsimp only
    generalize_proofs h1
    set j := Classical.choose h1
    have hj := Classical.choose_spec h1
    have hij : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j hj.1 i hiS hne) hj.2 hvI
    subst hij; rfl

private noncomputable def patchBiUnionL10 {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    (S : Finset K) (I : K → Finset V) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (g : ∀ i : S, ∀ v : I i.val, Dom.Dom v.val) (base : ObsAssign Dom) : ObsAssign Dom :=
  patchL10 (S.biUnion I) ((splitBiUnionL10 S I hdisj).symm g) base

private def equivUnivPiL10 {K : Type} [Fintype K] (A : K → Type) :
    (∀ i : (Finset.univ : Finset K), A i.val) ≃ (∀ i : K, A i) where
  toFun f i := f ⟨i, Finset.mem_univ i⟩
  invFun g i := g i.val
  left_inv _ := rfl
  right_inv _ := rfl

private lemma patchBiUnionL10_mem {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    {S : Finset K} {I : K → Finset V} (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (g : ∀ i : S, ∀ v : I i.val, Dom.Dom v.val) (base : ObsAssign Dom)
    {i : K} (hiS : i ∈ S) {v : V} (hvI : v ∈ I i) :
    patchBiUnionL10 S I hdisj g base v = g ⟨i, hiS⟩ ⟨v, hvI⟩ := by
  have hvU : v ∈ S.biUnion I := Finset.mem_biUnion.mpr ⟨i, hiS, hvI⟩
  dsimp only [patchBiUnionL10, patchL10, splitBiUnionL10, Equiv.coe_fn_symm_mk]
  simp only [hvU, ↓reduceDIte]
  generalize_proofs h1
  set j := Classical.choose h1
  have hj := Classical.choose_spec h1
  have hij : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j hj.1 i hiS hne) hj.2 hvI
  subst hij; rfl

private lemma patchBiUnionL10_notMem {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    {S : Finset K} {I : K → Finset V} (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (g : ∀ i : S, ∀ v : I i.val, Dom.Dom v.val) (base : ObsAssign Dom)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchBiUnionL10 S I hdisj g base v = base v := by
  dsimp only [patchBiUnionL10]; exact patchL10_notMem _ _ hv

private def equivSubL10 (Dom : ObsDomain V) {A B : Finset V} (h : A = B) :
    (∀ v : A, Dom.Dom v.val) ≃ (∀ v : B, Dom.Dom v.val) where
  toFun f v := f ⟨v.val, h ▸ v.2⟩
  invFun g v := g ⟨v.val, h.symm ▸ v.2⟩
  left_inv f := by funext ⟨v, hv⟩; rfl
  right_inv g := by funext ⟨v, hv⟩; rfl

private lemma patchL10_equivSub {Dom : ObsDomain V} {A B : Finset V} (h : A = B)
    (g : ∀ v : B, Dom.Dom v.val) (base : ObsAssign Dom) :
    patchL10 A ((equivSubL10 Dom h).symm g) base = patchL10 B g base := by
  subst h; rfl

private lemma QXY_sum_patchL10 {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) (X Y : Finset V) (obs : ObsAssign Dom) :
    M.QXY X Y obs =
      ∑ a : (∀ v : (Finset.univ \ (X ∪ Y) : Finset V), Dom.Dom v.val),
        M.Q (Finset.univ \ Y) (patchL10 (Finset.univ \ (X ∪ Y)) a obs) := by
  unfold CausalModel.QXY
  refine Finset.sum_bij (fun o _ => fun v => o v.val) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro o₁ ho₁ o₂ ho₂ heq
    have h1 := (Finset.mem_filter.mp ho₁).2
    have h2 := (Finset.mem_filter.mp ho₂).2
    funext v
    by_cases hv : v ∈ X ∪ Y
    · exact (h1 v hv).trans (h2 v hv).symm
    · exact congrFun heq ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  · intro a _
    refine ⟨patchL10 (Finset.univ \ (X ∪ Y)) a obs, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      exact patchL10_notMem a obs (by simp [hv])
    · funext ⟨v, hv⟩; exact patchL10_mem a obs hv
  · intro o ho
    have ho_ag := (Finset.mem_filter.mp ho).2
    congr 1; funext v
    by_cases hv : v ∈ X ∪ Y
    · rw [patchL10_notMem _ obs (by simp [hv])]; exact ho_ag v hv
    · rw [patchL10_mem _ obs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)]

private lemma sdiff_sdiff_union_complL10 {A B : Finset V} (hAB : B ⊆ A) :
    Finset.univ \ ((A \ B) ∪ (Finset.univ \ A)) = B := by
  ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
  constructor
  · intro h; by_contra hvB
    by_cases hvA : v ∈ A
    · exact h (Or.inl ⟨hvA, hvB⟩)
    · exact h (Or.inr hvA)
  · intro hvB h; rcases h with ⟨_, h⟩ | h
    · exact h hvB
    · exact h (hAB hvB)

private lemma Q_dep_interL10 {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {F D Msum : Finset V}
    (hdep : (F ∪ paSet G F) ∩ Msum ⊆ D)
    {o₁ o₂ : ObsAssign Dom} (hag : ∀ v ∈ D ∪ (Finset.univ \ Msum), o₁ v = o₂ v) :
    M.Q F o₁ = M.Q F o₂ := by
  apply Q_dep M F o₁ o₂
  intro v hv
  by_cases hvM : v ∈ Msum
  · exact hag v (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨hv, hvM⟩)))
  · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩))

private lemma Q_biUnion_factorL10 {K : Type} [DecidableEq K]
    {G : SemiMarkovianGraph V U} {Dom : ObsDomain V} (M : CausalModel G Dom)
    (S : Finset K) (F : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (F i) (F j))
    (hlat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → NoCrossLatent G (F i) (F j))
    (o : ObsAssign Dom) :
    M.Q (S.biUnion F) o = ∏ i ∈ S, M.Q (F i) o := by
  induction S using Finset.induction_on with
  | empty => simp [M.Q_empty]
  | @insert a s has ih =>
    have hdisj_a : Disjoint (F a) (s.biUnion F) :=
      Finset.disjoint_left.mpr fun v hva hvs => by
        rcases Finset.mem_biUnion.mp hvs with ⟨j, hjs, hvj⟩
        exact Finset.disjoint_left.mp
          (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hjs)
            (fun h => has (h ▸ hjs))) hva hvj
    have hlat_a : NoCrossLatent G (F a) (s.biUnion F) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨j, hjs, hvj⟩
      exact hlat a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hjs)
        (fun h => has (h ▸ hjs)) u ⟨h1, w, hvj, huw⟩
    rw [Finset.biUnion_insert, Finset.prod_insert has, M.Q_union_of_no_cross_confounder hdisj_a hlat_a]
    congr 1
    exact ih (fun i hi j hj => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi j hj => hlat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))

/-- **HEADLINE THEOREM 2 — General Semi-Markovian ADMG Two-Sided Wire Operator-Swap Rule
(`admgTwoSidedOpSwap_PGIdentifiable`):**
For ANY semi-Markovian ADMG `G`, ANY two-anchor factor partition `P_T = F_K ∪ (⋃_i F_B i) ∪ F_E`,
ANY pairwise-disjoint marginalized partition `P_T \ X_T = I_K ∪ (⋃_i I_x i) ∪ (⋃_i I_B i) ∪ (⋃_i I_y i) ∪ I_E`,
and ANY left/right hypergraphs `𝒢, ℱ` with a `TwoSidedOpSwapStep 𝒢 ℱ` derivation from start to goal,
`Q(X_T, V \ P_T)` is unconditionally `PGIdentifiable`! -/
theorem admgTwoSidedOpSwap_PGIdentifiable {K : Type} [Fintype K] [DecidableEq K]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T F_K F_E I_K I_E : Finset V}
    {F_B I_x I_B I_y : K → Finset V}
    (𝒢 ℱ : Finset (Finset K))
    (_hX_sub : X_T ⊆ P_T)
    (hF_part : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hFK_FB : ∀ i, Disjoint F_K (F_B i))
    (hFK_FE : Disjoint F_K F_E)
    (hFB_FB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j))
    (hFB_FE : ∀ i, Disjoint (F_B i) F_E)
    (hlFK_FB : ∀ i, NoCrossLatent G F_K (F_B i))
    (hlFK_FE : NoCrossLatent G F_K F_E)
    (hlFB_FB : ∀ i j, i ≠ j → NoCrossLatent G (F_B i) (F_B j))
    (hlFB_FE : ∀ i, NoCrossLatent G (F_B i) F_E)
    (hI_part : I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T)
    (hIK_Ix : ∀ i, Disjoint I_K (I_x i))
    (hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (hIK_Iy : ∀ i, Disjoint I_K (I_y i))
    (hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ i j, i ≠ j → Disjoint (I_x i) (I_x j))
    (hIx_IB : ∀ i j, Disjoint (I_x i) (I_B j))
    (hIx_Iy : ∀ i j, Disjoint (I_x i) (I_y j))
    (hIx_IE : ∀ i, Disjoint (I_x i) I_E)
    (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j))
    (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j))
    (hIB_IE : ∀ i, Disjoint (I_B i) I_E)
    (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j))
    (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K)
    (hIx_sub : ∀ i, I_x i ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i)
    (hIy_sub : ∀ i, I_y i ⊆ F_B i)
    (hIE_sub : I_E ⊆ F_E)
    (hdep_FK : (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdep_FB : ∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x i ∪ I_B i ∪ I_y i)
    (hdep_FE : (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E)
    (hY_id : ∀ T ∈ 𝒢,
      PGIdentifiable G 𝒟
        ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B))
        (Finset.univ \ (F_K ∪ T.biUnion F_B)))
    (hX_id : ∀ S ∈ ℱ,
      PGIdentifiable G 𝒟
        ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
        (Finset.univ \ (S.biUnion F_B ∪ F_E)))
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  set Msum : Finset V := P_T \ X_T
  set IxU : Finset V := Finset.univ.biUnion I_x
  set IBU : Finset V := Finset.univ.biUnion I_B
  set IyU : Finset V := Finset.univ.biUnion I_y
  let Tx : K → Type := fun i => ∀ v : I_x i, Dom.Dom v.val
  let Ty : K → Type := fun i => ∀ v : I_y i, Dom.Dom v.val
  let TB : K → Type := fun i => ∀ v : I_B i, Dom.Dom v.val
  let TK : Type := ∀ v : I_K, Dom.Dom v.val
  let TE : Type := ∀ v : I_E, Dom.Dom v.val
  have hIx_d : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K), i ≠ j → Disjoint (I_x i) (I_x j) :=
    fun i _ j _ h => hIx_Ix i j h
  have hIB_d : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K), i ≠ j → Disjoint (I_B i) (I_B j) :=
    fun i _ j _ h => hIB_IB i j h
  have hIy_d : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K), i ≠ j → Disjoint (I_y i) (I_y j) :=
    fun i _ j _ h => hIy_Iy i j h
  -- Subsets of Msum
  have hIK_M : I_K ⊆ Msum := fun v hv => by rw [← hI_part]; simp [hv]
  have hIx_M : ∀ i, I_x i ⊆ Msum := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))))
  have hIB_M : ∀ i, I_B i ⊆ Msum := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)))
  have hIy_M : ∀ i, I_y i ⊆ Msum := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  have hIE_M : I_E ⊆ Msum := fun v hv => by rw [← hI_part]; simp [hv]
  -- Pairwise disjointness among the 5 macro groups
  have hd_IK_IxU : Disjoint I_K IxU := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIK_Ix i) hv1 hi
  have hd_IKIx_IBU : Disjoint (I_K ∪ IxU) IBU := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
    rcases Finset.mem_union.mp hv1 with h1 | h2
    · exact Finset.disjoint_left.mp (hIK_IB j) h1 hj
    · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIx_IB i j) hi hj
  have hd_3_IyU : Disjoint (I_K ∪ IxU ∪ IBU) IyU := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
    rcases Finset.mem_union.mp hv1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.disjoint_left.mp (hIK_Iy j) h1 hj
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIx_Iy i j) hi hj
    · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIB_Iy i j) hi hj
  have hd_4_IE : Disjoint (I_K ∪ IxU ∪ IBU ∪ IyU) I_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_union.mp hv1 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.disjoint_left.mp hIK_IE h1 hv2
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIx_IE i) hi hv2
      · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIB_IE i) hi hv2
    · rcases Finset.mem_biUnion.mp h4 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIy_IE i) hi hv2
  -- Patch helpers on the macro groups
  let patchX (x : ∀ i : K, Tx i) (o : ObsAssign Dom) : ObsAssign Dom :=
    patchBiUnionL10 Finset.univ I_x hIx_d (fun i => x i.val) o
  let patchY (y : ∀ i : K, Ty i) (o : ObsAssign Dom) : ObsAssign Dom :=
    patchBiUnionL10 Finset.univ I_y hIy_d (fun i => y i.val) o
  -- Tensor factors for any CausalModel M'
  let K_fn (M' : CausalModel G Dom) (x : ∀ i : K, Tx i) : ℝ :=
    ∑ ak : TK, M'.Q F_K (patchL10 I_K ak (patchX x obs))
  let B_fn (M' : CausalModel G Dom) (i : K) (xi : Tx i) (yi : Ty i) : ℝ :=
    ∑ bi : TB i, M'.Q (F_B i) (patchL10 (I_x i) xi (patchL10 (I_B i) bi (patchL10 (I_y i) yi obs)))
  let E_fn (M' : CausalModel G Dom) (y : ∀ i : K, Ty i) : ℝ :=
    ∑ ae : TE, M'.Q F_E (patchL10 I_E ae (patchY y obs))
  -- Q factorization lemmas
  have hQ_PT : ∀ (M' : CausalModel G Dom) (o : ObsAssign Dom),
      M'.Q P_T o = M'.Q F_K o * (∏ i : K, M'.Q (F_B i) o) * M'.Q F_E o := by
    intro M' o
    have hdisj1 : Disjoint F_K (Finset.univ.biUnion F_B) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) hv1 hi
    have hlat1 : NoCrossLatent G F_K (Finset.univ.biUnion F_B) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩; exact hlFK_FB i u ⟨h1, w, hi, huw⟩
    have hdisj2 : Disjoint (F_K ∪ Finset.univ.biUnion F_B) F_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_union.mp hv1 with h1 | h2
      · exact Finset.disjoint_left.mp hFK_FE h1 hv2
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi hv2
    have hlat2 : NoCrossLatent G (F_K ∪ Finset.univ.biUnion F_B) F_E := by
      rintro u ⟨⟨a, ha, hua⟩, w, hw, huw⟩
      rcases Finset.mem_union.mp ha with h1 | h2
      · exact hlFK_FE u ⟨⟨a, h1, hua⟩, w, hw, huw⟩
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact hlFB_FE i u ⟨⟨a, hi, hua⟩, w, hw, huw⟩
    rw [← hF_part, M'.Q_union_of_no_cross_confounder hdisj2 hlat2, M'.Q_union_of_no_cross_confounder hdisj1 hlat1,
      Q_biUnion_factorL10 M' Finset.univ F_B (fun i _ j _ h => hFB_FB i j h) (fun i _ j _ h => hlFB_FB i j h)]
  have hQ_Y : ∀ (M' : CausalModel G Dom) (T : Finset K) (o : ObsAssign Dom),
      M'.Q (F_K ∪ T.biUnion F_B) o = M'.Q F_K o * (∏ i ∈ T, M'.Q (F_B i) o) := by
    intro M' T o
    have hdisj : Disjoint F_K (T.biUnion F_B) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) hv1 hi
    have hlat : NoCrossLatent G F_K (T.biUnion F_B) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩; exact hlFK_FB i u ⟨h1, w, hi, huw⟩
    rw [M'.Q_union_of_no_cross_confounder hdisj hlat,
      Q_biUnion_factorL10 M' T F_B (fun i _ j _ h => hFB_FB i j h) (fun i _ j _ h => hlFB_FB i j h)]
  have hQ_X : ∀ (M' : CausalModel G Dom) (S : Finset K) (o : ObsAssign Dom),
      M'.Q (S.biUnion F_B ∪ F_E) o = (∏ i ∈ S, M'.Q (F_B i) o) * M'.Q F_E o := by
    intro M' S o
    have hdisj : Disjoint (S.biUnion F_B) F_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_biUnion.mp hv1 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi hv2
    have hlat : NoCrossLatent G (S.biUnion F_B) F_E := by
      rintro u ⟨⟨a, ha, hua⟩, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩; exact hlFB_FE i u ⟨⟨a, hi, hua⟩, w, hw, huw⟩
    rw [M'.Q_union_of_no_cross_confounder hdisj hlat,
      Q_biUnion_factorL10 M' S F_B (fun i _ j _ h => hFB_FB i j h) (fun i _ j _ h => hlFB_FB i j h)]
  -- Step 1: Express target QXY as tensor contraction
  have hTarget_eq : ∀ (M' : CausalModel G Dom),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ x : (∀ i : K, Tx i), ∑ y : (∀ i : K, Ty i),
        K_fn M' x * (∏ i : K, B_fn M' i (x i) (y i)) * E_fn M' y := by
    intro M'
    rw [QXY_sum_patchL10]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_K ∪ IxU ∪ IBU ∪ IyU ∪ I_E := by
      rw [hI_part]; dsimp only [Msum]; ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
      constructor
      · intro h; exact ⟨by by_contra hn; exact h (Or.inr hn), fun hx => h (Or.inl hx)⟩
      · rintro ⟨hp, hx⟩ (h1 | h2); exact hx h1; exact h2 hp
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    rw [hset2, ← Equiv.sum_comp (equivSubL10 Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjL10 hd_4_IE).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL10 hd_3_IyU).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL10 hd_IKIx_IBU).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL10 hd_IK_IxU).symm, Fintype.sum_prod_type]
    -- Reorder sums cleanly: x : ∀ i, Tx i, y : ∀ i, Ty i, then ak, b, ae
    have h_inner : ∀ (ak : TK) (xU : ∀ v : IxU, Dom.Dom v.val) (bU : ∀ v : IBU, Dom.Dom v.val)
        (yU : ∀ v : IyU, Dom.Dom v.val) (ae : TE),
        let oFull := patchL10 I_K ak (patchL10 IxU xU (patchL10 IBU bU (patchL10 IyU yU (patchL10 I_E ae obs))))
        M'.Q P_T oFull =
          M'.Q F_K (patchL10 I_K ak (patchX (fun i => splitBiUnionL10 Finset.univ I_x hIx_d xU ⟨i, Finset.mem_univ i⟩) obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL10 (I_x i) (splitBiUnionL10 Finset.univ I_x hIx_d xU ⟨i, Finset.mem_univ i⟩)
            (patchL10 (I_B i) (splitBiUnionL10 Finset.univ I_B hIB_d bU ⟨i, Finset.mem_univ i⟩)
              (patchL10 (I_y i) (splitBiUnionL10 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs)))) *
          M'.Q F_E (patchL10 I_E ae (patchY (fun i => splitBiUnionL10 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs)) := by
      intro ak xU bU yU ae oFull
      rw [hQ_PT]
      have hK_e : M'.Q F_K oFull = M'.Q F_K (patchL10 I_K ak
          (patchX (fun i => splitBiUnionL10 Finset.univ I_x hIx_d xU ⟨i, Finset.mem_univ i⟩) obs)) := by
        apply Q_dep_interL10 M' hdep_FK; intro v hv
        rcases Finset.mem_union.mp hv with hvK | hvOut
        · rcases Finset.mem_union.mp hvK with hvIK | hvIxU
          · simp [oFull, patchL10, hvIK]
          · have hvNotIK : v ∉ I_K := Finset.disjoint_right.mp hd_IK_IxU hvIxU
            rcases Finset.mem_biUnion.mp hvIxU with ⟨i, _, hvi⟩
            simp only [oFull, patchL10, hvNotIK, ↓reduceDIte, hvIxU, patchX]
            rw [patchBiUnionL10_mem hIx_d _ obs (Finset.mem_univ i) hvi]; rfl
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
          have h2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIx_M i hi)
          have h3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIB_M i hi)
          have h4 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIy_M i hi)
          have h5 : v ∉ I_E := fun h => hvNotM (hIE_M h)
          simp [oFull, patchX, patchBiUnionL10_notMem hIx_d _ obs h2, patchL10, h1, h2, h3, h4, h5]
      have hB_e : ∀ i : K, M'.Q (F_B i) oFull =
          M'.Q (F_B i) (patchL10 (I_x i) (splitBiUnionL10 Finset.univ I_x hIx_d xU ⟨i, Finset.mem_univ i⟩)
            (patchL10 (I_B i) (splitBiUnionL10 Finset.univ I_B hIB_d bU ⟨i, Finset.mem_univ i⟩)
              (patchL10 (I_y i) (splitBiUnionL10 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs))) := by
        intro i; apply Q_dep_interL10 M' (hdep_FB i); intro v hv
        rcases Finset.mem_union.mp hv with hvB | hvOut
        · rcases Finset.mem_union.mp hvB with hvxB | hvy
          · rcases Finset.mem_union.mp hvxB with hvx | hvb
            · have hv1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Ix i) hvx
              have hv2 : v ∈ IxU := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvx⟩
              simp [oFull, patchL10, hv1, hv2, hvx, splitBiUnionL10]
            · have hv1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_IB i) hvb
              have hv2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_IB j i) hj hvb
              have hv3 : v ∈ IBU := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvb⟩
              have hvx : v ∉ I_x i := Finset.disjoint_right.mp (hIx_IB i i) hvb
              simp [oFull, patchL10, hv1, hv2, hv3, hvx, hvb, splitBiUnionL10]
          · have hv1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Iy i) hvy
            have hv2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_Iy j i) hj hvy
            have hv3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy j i) hj hvy
            have hv4 : v ∈ IyU := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvy⟩
            have hvx : v ∉ I_x i := Finset.disjoint_right.mp (hIx_Iy i i) hvy
            have hvb : v ∉ I_B i := Finset.disjoint_right.mp (hIB_Iy i i) hvy
            simp [oFull, patchL10, hv1, hv2, hv3, hv4, hvx, hvb, hvy, splitBiUnionL10]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
          have h2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIx_M j hj)
          have h3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
          have h4 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
          have h5 : v ∉ I_E := fun h => hvNotM (hIE_M h)
          have h6 : v ∉ I_x i := fun h => hvNotM (hIx_M i h)
          have h7 : v ∉ I_B i := fun h => hvNotM (hIB_M i h)
          have h8 : v ∉ I_y i := fun h => hvNotM (hIy_M i h)
          simp [oFull, patchL10, h1, h2, h3, h4, h5, h6, h7, h8]
      have hE_e : M'.Q F_E oFull = M'.Q F_E (patchL10 I_E ae
          (patchY (fun i => splitBiUnionL10 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs)) := by
        apply Q_dep_interL10 M' hdep_FE; intro v hv
        rcases Finset.mem_union.mp hv with hvE | hvOut
        · rcases Finset.mem_union.mp hvE with hvIyU | hvIE
          · have h1 : v ∉ I_K := fun h => Finset.disjoint_left.mp hd_3_IyU (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hvIyU
            have h2 : v ∉ IxU := fun h => Finset.disjoint_left.mp hd_3_IyU (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hvIyU
            have h3 : v ∉ IBU := fun h => Finset.disjoint_left.mp hd_3_IyU (Finset.mem_union_right _ h) hvIyU
            have h5 : v ∉ I_E := Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_right _ hvIyU)
            rcases Finset.mem_biUnion.mp hvIyU with ⟨i, _, hvi⟩
            simp only [oFull, patchL10, h1, h2, h3, h5, ↓reduceDIte, hvIyU, patchY]
            rw [patchBiUnionL10_mem hIy_d _ obs (Finset.mem_univ i) hvi]; rfl
          · have h1 : v ∉ I_K := Finset.disjoint_right.mp hIK_IE hvIE
            have h2 : v ∉ IxU := fun h => Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))) hvIE
            have h3 : v ∉ IBU := fun h => Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hvIE
            have h4 : v ∉ IyU := fun h => Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_right _ h) hvIE
            simp [oFull, patchL10, h1, h2, h3, h4, hvIE]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
          have h2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIx_M j hj)
          have h3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
          have h4 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
          have h5 : v ∉ I_E := fun h => hvNotM (hIE_M h)
          simp [oFull, patchY, patchBiUnionL10_notMem hIy_d _ obs h4, patchL10, h1, h2, h3, h4, h5]
      rw [hK_e, hE_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    -- Re-index xU, bU, yU via splitBiUnionL10 and factor the product of sums!
    have hrew_sum :
        (∑ ak : TK, ∑ xU : (∀ v : IxU, Dom.Dom v.val), ∑ bU : (∀ v : IBU, Dom.Dom v.val),
          ∑ yU : (∀ v : IyU, Dom.Dom v.val), ∑ ae : TE,
            M'.Q P_T (patchL10 (Finset.univ \ (X_T ∪ (Finset.univ \ P_T)))
              ((equivSubL10 Dom hset1).symm
                ((splitDisjL10 hd_4_IE).symm
                  ((splitDisjL10 hd_3_IyU).symm
                    ((splitDisjL10 hd_IKIx_IBU).symm ((splitDisjL10 hd_IK_IxU).symm (ak, xU), bU), yU), ae))) obs)) =
        ∑ ak : TK, ∑ x : (∀ i : K, Tx i), ∑ b : (∀ i : K, TB i), ∑ y : (∀ i : K, Ty i), ∑ ae : TE,
          M'.Q F_K (patchL10 I_K ak (patchX x obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL10 (I_x i) (x i) (patchL10 (I_B i) (b i) (patchL10 (I_y i) (y i) obs)))) *
          M'.Q F_E (patchL10 I_E ae (patchY y obs)) := by
      apply Finset.sum_congr rfl; intro ak _
      rw [← Equiv.sum_comp (splitBiUnionL10 Finset.univ I_x hIx_d).symm,
          ← Equiv.sum_comp (equivUnivPiL10 Tx).symm]
      apply Finset.sum_congr rfl; intro x _
      rw [← Equiv.sum_comp (splitBiUnionL10 Finset.univ I_B hIB_d).symm,
          ← Equiv.sum_comp (equivUnivPiL10 TB).symm]
      apply Finset.sum_congr rfl; intro b _
      rw [← Equiv.sum_comp (splitBiUnionL10 Finset.univ I_y hIy_d).symm,
          ← Equiv.sum_comp (equivUnivPiL10 Ty).symm]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro ae _
      rw [patchL10_equivSub hset1, patchL10_union hd_4_IE, patchL10_union hd_3_IyU,
        patchL10_union hd_IKIx_IBU, patchL10_union hd_IK_IxU, h_inner]
      simp only [Equiv.apply_symm_apply, equivUnivPiL10, Equiv.coe_fn_symm_mk]
    rw [hrew_sum]
    -- Commute sums to pull `x` and `y` outside, and collapse `ak`, `b`, `ae`!
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    calc ∑ ak : TK, ∑ b : (∀ i : K, TB i), ∑ y : (∀ i : K, Ty i), ∑ ae : TE,
          M'.Q F_K (patchL10 I_K ak (patchX x obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL10 (I_x i) (x i) (patchL10 (I_B i) (b i) (patchL10 (I_y i) (y i) obs)))) *
          M'.Q F_E (patchL10 I_E ae (patchY y obs))
      _ = ∑ ak : TK, ∑ y : (∀ i : K, Ty i), ∑ b : (∀ i : K, TB i), ∑ ae : TE,
          M'.Q F_K (patchL10 I_K ak (patchX x obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL10 (I_x i) (x i) (patchL10 (I_B i) (b i) (patchL10 (I_y i) (y i) obs)))) *
          M'.Q F_E (patchL10 I_E ae (patchY y obs)) := by
            apply Finset.sum_congr rfl; intro ak _; rw [Finset.sum_comm]
      _ = ∑ y : (∀ i : K, Ty i), ∑ ak : TK, ∑ b : (∀ i : K, TB i), ∑ ae : TE,
          M'.Q F_K (patchL10 I_K ak (patchX x obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL10 (I_x i) (x i) (patchL10 (I_B i) (b i) (patchL10 (I_y i) (y i) obs)))) *
          M'.Q F_E (patchL10 I_E ae (patchY y obs)) := by
            rw [Finset.sum_comm]
      _ = ∑ y : (∀ i : K, Ty i), K_fn M' x * (∏ i : K, B_fn M' i (x i) (y i)) * E_fn M' y := by
            apply Finset.sum_congr rfl; intro y _
            dsimp only [K_fn, B_fn, E_fn]
            rw [Fintype.prod_sum]
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro ak _
            rw [Finset.mul_sum]
  -- Step 2: Match all left premises Y(T) for T ∈ 𝒢
  have hY_eq : ∀ T ∈ 𝒢, ∀ (xR : ∀ i : (Finset.univ \ T : Finset K), Tx i) (yT : ∀ i : T, Ty i),
      ∑ xT : (∀ i : T, Tx i), K_fn M₁ (mergeSub T xT xR) * (∏ i : T, B_fn M₁ i.val (xT i) (yT i)) =
      ∑ xT : (∀ i : T, Tx i), K_fn M₂ (mergeSub T xT xR) * (∏ i : T, B_fn M₂ i.val (xT i) (yT i)) := by
    intro T hT xR yT
    have hY_sem := hY_id T hT Dom M₁ M₂ hpos₁ hpos₂ heq
    have hT_x : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I_x i) (I_x j) := fun i _ j _ h => hIx_Ix i j h
    have hR_x : ∀ i ∈ (Finset.univ \ T : Finset K), ∀ j ∈ (Finset.univ \ T : Finset K), i ≠ j → Disjoint (I_x i) (I_x j) :=
      fun i _ j _ h => hIx_Ix i j h
    have hT_B : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I_B i) (I_B j) := fun i _ j _ h => hIB_IB i j h
    have hT_y : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I_y i) (I_y j) := fun i _ j _ h => hIy_Iy i j h
    let o0 : ObsAssign Dom :=
      patchBiUnionL10 (Finset.univ \ T) I_x hR_x xR (patchBiUnionL10 T I_y hT_y yT obs)
    have hY_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B))
          (Finset.univ \ (F_K ∪ T.biUnion F_B)) o0 =
        ∑ xT : (∀ i : T, Tx i), K_fn M' (mergeSub T xT xR) * (∏ i : T, B_fn M' i.val (xT i) (yT i)) := by
      intro M'
      rw [QXY_sum_patchL10]
      have hI_sub_Y : I_K ∪ T.biUnion I_x ∪ T.biUnion I_B ⊆ F_K ∪ T.biUnion F_B :=
        Finset.union_subset
          (Finset.union_subset (hIK_sub.trans Finset.subset_union_left)
            (Finset.biUnion_subset.mpr fun i _ => (hIx_sub i).trans Finset.subset_union_left))
          (Finset.biUnion_subset.mpr fun i hi =>
            (hIB_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_right))
      have hset1 : Finset.univ \ (((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B)) ∪
          (Finset.univ \ (F_K ∪ T.biUnion F_B))) = I_K ∪ T.biUnion I_x ∪ T.biUnion I_B :=
        sdiff_sdiff_union_complL10 hI_sub_Y
      have hset2 : Finset.univ \ (Finset.univ \ (F_K ∪ T.biUnion F_B)) = F_K ∪ T.biUnion F_B := by ext v; simp
      have hd1 : Disjoint I_K (T.biUnion I_x) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIK_Ix i) hv1 hi
      have hd2 : Disjoint (I_K ∪ T.biUnion I_x) (T.biUnion I_B) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
        rcases Finset.mem_union.mp hv1 with h1 | h2
        · exact Finset.disjoint_left.mp (hIK_IB j) h1 hj
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIx_IB i j) hi hj
      rw [hset2, ← Equiv.sum_comp (equivSubL10 Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjL10 hd2).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitDisjL10 hd1).symm, Fintype.sum_prod_type]
      have hinner : ∀ (ak : TK) (xT : ∀ i : T, Tx i) (bT : ∀ i : T, TB i.val),
          let oP := patchL10 I_K ak (patchBiUnionL10 T I_x hT_x xT (patchBiUnionL10 T I_B hT_B bT o0))
          M'.Q (F_K ∪ T.biUnion F_B) oP =
            M'.Q F_K (patchL10 I_K ak (patchX (mergeSub T xT xR) obs)) *
            (∏ i : T, M'.Q (F_B i.val) (patchL10 (I_x i.val) (xT i) (patchL10 (I_B i.val) (bT i) (patchL10 (I_y i.val) (yT i) obs)))) := by
        intro ak xT bT oP
        rw [hQ_Y, ← Finset.prod_coe_sort]
        have hKe : M'.Q F_K oP = M'.Q F_K (patchL10 I_K ak (patchX (mergeSub T xT xR) obs)) := by
          apply Q_dep_interL10 M' hdep_FK; intro v hv
          rcases Finset.mem_union.mp hv with hvK | hvOut
          · rcases Finset.mem_union.mp hvK with hvIK | hvIxU
            · simp [oP, patchL10, hvIK]
            · have hv1 : v ∉ I_K := Finset.disjoint_right.mp hd_IK_IxU hvIxU
              rcases Finset.mem_biUnion.mp hvIxU with ⟨i, _, hvi⟩
              simp only [oP, patchL10, hv1, ↓reduceDIte, patchX]
              rw [patchBiUnionL10_mem hIx_d _ obs (Finset.mem_univ i) hvi]
              by_cases hiT : i ∈ T
              · rw [patchBiUnionL10_mem hT_x xT _ hiT hvi]; simp [mergeSub, hiT]
              · have hnotTx : v ∉ T.biUnion I_x := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, hjT, hvj⟩
                  exact hiT ((by_contra fun hne => Finset.disjoint_left.mp (hIx_Ix i j hne) hvi hvj) ▸ hjT)
                have hnotTB : v ∉ T.biUnion I_B := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩; exact Finset.disjoint_left.mp (hIx_IB i j) hvi hvj
                rw [patchBiUnionL10_notMem hT_x xT _ hnotTx, patchBiUnionL10_notMem hT_B bT _ hnotTB]
                dsimp only [o0]
                rw [patchBiUnionL10_mem hR_x xR _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩) hvi]
                simp [mergeSub, hiT]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
            have h2 : v ∉ T.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIx_M i hi)
            have h3 : v ∉ T.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIB_M i hi)
            have h4 : v ∉ (Finset.univ \ T).biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIx_M i hi)
            have h5 : v ∉ T.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIy_M i hi)
            have h6 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIx_M i hi)
            simp only [oP, o0, patchX, patchL10, h1, ↓reduceDIte]
            rw [patchBiUnionL10_notMem hT_x xT _ h2, patchBiUnionL10_notMem hT_B bT _ h3,
              patchBiUnionL10_notMem hR_x xR _ h4, patchBiUnionL10_notMem hT_y yT _ h5,
              patchBiUnionL10_notMem hIx_d _ obs h6]
        have hBe : ∀ i : T, M'.Q (F_B i.val) oP =
            M'.Q (F_B i.val) (patchL10 (I_x i.val) (xT i) (patchL10 (I_B i.val) (bT i) (patchL10 (I_y i.val) (yT i) obs))) := by
          intro i; apply Q_dep_interL10 M' (hdep_FB i.val); intro v hv
          rcases Finset.mem_union.mp hv with hvB | hvOut
          · rcases Finset.mem_union.mp hvB with hvxB | hvy
            · rcases Finset.mem_union.mp hvxB with hvx | hvb
              · have h1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Ix i.val) hvx
                simp only [oP, patchL10, h1, ↓reduceDIte, hvx]
                rw [patchBiUnionL10_mem hT_x xT _ i.2 hvx]
              · have h1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_IB i.val) hvb
                have h2 : v ∉ T.biUnion I_x := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_IB j i.val) hj hvb
                have hvx : v ∉ I_x i.val := Finset.disjoint_right.mp (hIx_IB i.val i.val) hvb
                simp only [oP, patchL10, h1, ↓reduceDIte, hvx, hvb]
                rw [patchBiUnionL10_notMem hT_x xT _ h2, patchBiUnionL10_mem hT_B bT _ i.2 hvb]
            · have h1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Iy i.val) hvy
              have h2 : v ∉ T.biUnion I_x := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_Iy j i.val) hj hvy
              have h3 : v ∉ T.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy j i.val) hj hvy
              have h4 : v ∉ (Finset.univ \ T).biUnion I_x := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_Iy j i.val) hj hvy
              have hvx : v ∉ I_x i.val := Finset.disjoint_right.mp (hIx_Iy i.val i.val) hvy
              have hvb : v ∉ I_B i.val := Finset.disjoint_right.mp (hIB_Iy i.val i.val) hvy
              simp only [oP, o0, patchL10, h1, ↓reduceDIte, hvx, hvb, hvy]
              rw [patchBiUnionL10_notMem hT_x xT _ h2, patchBiUnionL10_notMem hT_B bT _ h3,
                patchBiUnionL10_notMem hR_x xR _ h4, patchBiUnionL10_mem hT_y yT _ i.2 hvy]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
            have h2 : v ∉ T.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIx_M j hj)
            have h3 : v ∉ T.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h4 : v ∉ (Finset.univ \ T).biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIx_M j hj)
            have h5 : v ∉ T.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have hvx : v ∉ I_x i.val := fun h => hvNotM (hIx_M i.val h)
            have hvb : v ∉ I_B i.val := fun h => hvNotM (hIB_M i.val h)
            have hvy : v ∉ I_y i.val := fun h => hvNotM (hIy_M i.val h)
            simp only [oP, o0, patchL10, h1, ↓reduceDIte, hvx, hvb, hvy]
            rw [patchBiUnionL10_notMem hT_x xT _ h2, patchBiUnionL10_notMem hT_B bT _ h3,
              patchBiUnionL10_notMem hR_x xR _ h4, patchBiUnionL10_notMem hT_y yT _ h5]
        rw [hKe]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hBe i
      have hsum_eq :
          (∑ ak : TK, ∑ xU : (∀ v : T.biUnion I_x, Dom.Dom v.val), ∑ bU : (∀ v : T.biUnion I_B, Dom.Dom v.val),
            M'.Q (F_K ∪ T.biUnion F_B) (patchL10 (Finset.univ \ (((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B)) ∪ (Finset.univ \ (F_K ∪ T.biUnion F_B))))
              ((equivSubL10 Dom hset1).symm ((splitDisjL10 hd2).symm ((splitDisjL10 hd1).symm (ak, xU), bU))) o0)) =
          ∑ ak : TK, ∑ xT : (∀ i : T, Tx i), ∑ bT : (∀ i : T, TB i.val),
            M'.Q F_K (patchL10 I_K ak (patchX (mergeSub T xT xR) obs)) *
            (∏ i : T, M'.Q (F_B i.val) (patchL10 (I_x i.val) (xT i) (patchL10 (I_B i.val) (bT i) (patchL10 (I_y i.val) (yT i) obs)))) := by
        apply Finset.sum_congr rfl; intro ak _
        rw [← Equiv.sum_comp (splitBiUnionL10 T I_x hT_x).symm]
        apply Finset.sum_congr rfl; intro xT _
        rw [← Equiv.sum_comp (splitBiUnionL10 T I_B hT_B).symm]
        apply Finset.sum_congr rfl; intro bT _
        rw [patchL10_equivSub hset1, patchL10_union hd2, patchL10_union hd1]
        exact hinner ak xT bT
      rw [hsum_eq, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xT _
      dsimp only [K_fn, B_fn]
      rw [Fintype.prod_sum]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hY_eval M₁, ← hY_eval M₂]; exact hY_sem o0
  -- Step 3: Match all right premises X(S) for S ∈ ℱ
  have hX_eq : ∀ S ∈ ℱ, ∀ (xS : ∀ i : S, Tx i) (yR : ∀ i : (Finset.univ \ S : Finset K), Ty i),
      ∑ yS : (∀ i : S, Ty i), (∏ i : S, B_fn M₁ i.val (xS i) (yS i)) * E_fn M₁ (mergeSub S yS yR) =
      ∑ yS : (∀ i : S, Ty i), (∏ i : S, B_fn M₂ i.val (xS i) (yS i)) * E_fn M₂ (mergeSub S yS yR) := by
    intro S hS xS yR
    have hX_sem := hX_id S hS Dom M₁ M₂ hpos₁ hpos₂ heq
    have hS_x : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I_x i) (I_x j) := fun i _ j _ h => hIx_Ix i j h
    have hS_B : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I_B i) (I_B j) := fun i _ j _ h => hIB_IB i j h
    have hS_y : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I_y i) (I_y j) := fun i _ j _ h => hIy_Iy i j h
    have hR_y : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K), i ≠ j → Disjoint (I_y i) (I_y j) :=
      fun i _ j _ h => hIy_Iy i j h
    let o0 : ObsAssign Dom :=
      patchBiUnionL10 S I_x hS_x xS (patchBiUnionL10 (Finset.univ \ S) I_y hR_y yR obs)
    have hX_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
          (Finset.univ \ (S.biUnion F_B ∪ F_E)) o0 =
        ∑ yS : (∀ i : S, Ty i), (∏ i : S, B_fn M' i.val (xS i) (yS i)) * E_fn M' (mergeSub S yS yR) := by
      intro M'
      rw [QXY_sum_patchL10]
      have hI_sub_X : S.biUnion I_B ∪ S.biUnion I_y ∪ I_E ⊆ S.biUnion F_B ∪ F_E :=
        Finset.union_subset
          (Finset.union_subset
            (Finset.biUnion_subset.mpr fun i hi =>
              (hIB_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_left))
            (Finset.biUnion_subset.mpr fun i hi =>
              (hIy_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_left)))
          (hIE_sub.trans Finset.subset_union_right)
      have hset1 : Finset.univ \ (((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) ∪
          (Finset.univ \ (S.biUnion F_B ∪ F_E))) = S.biUnion I_B ∪ S.biUnion I_y ∪ I_E :=
        sdiff_sdiff_union_complL10 hI_sub_X
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F_B ∪ F_E)) = S.biUnion F_B ∪ F_E := by ext v; simp
      have hd1 : Disjoint (S.biUnion I_B) (S.biUnion I_y) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, _, hi⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hIB_Iy i j) hi hj
      have hd2 : Disjoint (S.biUnion I_B ∪ S.biUnion I_y) I_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_union.mp hv1 with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIB_IE i) hi hv2
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIy_IE i) hi hv2
      rw [hset2, ← Equiv.sum_comp (equivSubL10 Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjL10 hd2).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitDisjL10 hd1).symm, Fintype.sum_prod_type]
      have hinner : ∀ (bS : ∀ i : S, TB i.val) (yS : ∀ i : S, Ty i) (ae : TE),
          let oP := patchBiUnionL10 S I_B hS_B bS (patchBiUnionL10 S I_y hS_y yS (patchL10 I_E ae o0))
          M'.Q (S.biUnion F_B ∪ F_E) oP =
            (∏ i : S, M'.Q (F_B i.val) (patchL10 (I_x i.val) (xS i) (patchL10 (I_B i.val) (bS i) (patchL10 (I_y i.val) (yS i) obs)))) *
            M'.Q F_E (patchL10 I_E ae (patchY (mergeSub S yS yR) obs)) := by
        intro bS yS ae oP
        rw [hQ_X, ← Finset.prod_coe_sort]
        have hBe : ∀ i : S, M'.Q (F_B i.val) oP =
            M'.Q (F_B i.val) (patchL10 (I_x i.val) (xS i) (patchL10 (I_B i.val) (bS i) (patchL10 (I_y i.val) (yS i) obs))) := by
          intro i; apply Q_dep_interL10 M' (hdep_FB i.val); intro v hv
          rcases Finset.mem_union.mp hv with hvB | hvOut
          · rcases Finset.mem_union.mp hvB with hvxB | hvy
            · rcases Finset.mem_union.mp hvxB with hvx | hvb
              · have h1 : v ∉ S.biUnion I_B := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_IB i.val j) hvx hj
                have h2 : v ∉ S.biUnion I_y := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_Iy i.val j) hvx hj
                have h3 : v ∉ I_E := Finset.disjoint_left.mp (hIx_IE i.val) hvx
                simp only [oP, o0]
                rw [patchBiUnionL10_notMem hS_B bS _ h1, patchBiUnionL10_notMem hS_y yS _ h2,
                  patchL10_notMem _ _ h3, patchBiUnionL10_mem hS_x xS _ i.2 hvx, patchL10_mem _ _ hvx]
              · have hvx : v ∉ I_x i.val := Finset.disjoint_right.mp (hIx_IB i.val i.val) hvb
                simp only [oP]
                rw [patchBiUnionL10_mem hS_B bS _ i.2 hvb, patchL10_notMem _ _ hvx, patchL10_mem _ _ hvb]
            · have h1 : v ∉ S.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy j i.val) hj hvy
              have hvx : v ∉ I_x i.val := Finset.disjoint_right.mp (hIx_Iy i.val i.val) hvy
              have hvb : v ∉ I_B i.val := Finset.disjoint_right.mp (hIB_Iy i.val i.val) hvy
              simp only [oP]
              rw [patchBiUnionL10_notMem hS_B bS _ h1, patchBiUnionL10_mem hS_y yS _ i.2 hvy,
                patchL10_notMem _ _ hvx, patchL10_notMem _ _ hvb, patchL10_mem _ _ hvy]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ S.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h2 : v ∉ S.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h3 : v ∉ I_E := fun h => hvNotM (hIE_M h)
            have h4 : v ∉ S.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIx_M j hj)
            have h5 : v ∉ (Finset.univ \ S).biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have hvx : v ∉ I_x i.val := fun h => hvNotM (hIx_M i.val h)
            have hvb : v ∉ I_B i.val := fun h => hvNotM (hIB_M i.val h)
            have hvy : v ∉ I_y i.val := fun h => hvNotM (hIy_M i.val h)
            simp only [oP, o0]
            rw [patchBiUnionL10_notMem hS_B bS _ h1, patchBiUnionL10_notMem hS_y yS _ h2,
              patchL10_notMem _ _ h3, patchBiUnionL10_notMem hS_x xS _ h4, patchBiUnionL10_notMem hR_y yR _ h5,
              patchL10_notMem _ _ hvx, patchL10_notMem _ _ hvb, patchL10_notMem _ _ hvy]
        have hEe : M'.Q F_E oP = M'.Q F_E (patchL10 I_E ae (patchY (mergeSub S yS yR) obs)) := by
          apply Q_dep_interL10 M' hdep_FE; intro v hv
          rcases Finset.mem_union.mp hv with hvE | hvOut
          · rcases Finset.mem_union.mp hvE with hvIyU | hvIE
            · have h1 : v ∉ S.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
                rcases Finset.mem_biUnion.mp hvIyU with ⟨i, _, hi⟩
                exact Finset.disjoint_left.mp (hIB_Iy j i) hj hi
              have h3 : v ∉ I_E := Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_right _ hvIyU)
              rcases Finset.mem_biUnion.mp hvIyU with ⟨i, _, hvi⟩
              simp only [oP, patchY]
              rw [patchBiUnionL10_notMem hS_B bS _ h1, patchL10_notMem _ _ h3,
                patchBiUnionL10_mem hIy_d _ obs (Finset.mem_univ i) hvi]
              by_cases hiS : i ∈ S
              · rw [patchBiUnionL10_mem hS_y yS _ hiS hvi]; simp [mergeSub, hiS]
              · have hnotSy : v ∉ S.biUnion I_y := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                  exact hiS ((by_contra fun hne => Finset.disjoint_left.mp (hIy_Iy i j hne) hvi hvj) ▸ hjS)
                have hnotSx : v ∉ S.biUnion I_x := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩; exact Finset.disjoint_left.mp (hIx_Iy j i) hvj hvi
                rw [patchBiUnionL10_notMem hS_y yS _ hnotSy, patchL10_notMem _ _ h3]
                dsimp only [o0]
                rw [patchBiUnionL10_notMem hS_x xS _ hnotSx,
                  patchBiUnionL10_mem hR_y yR _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) hvi]
                simp [mergeSub, hiS]
            · have h1 : v ∉ S.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_IE j) hj hvIE
              have h2 : v ∉ S.biUnion I_y := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIy_IE j) hj hvIE
              simp only [oP]
              rw [patchBiUnionL10_notMem hS_B bS _ h1, patchBiUnionL10_notMem hS_y yS _ h2,
                patchL10_mem _ _ hvIE, patchL10_mem _ _ hvIE]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ S.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h2 : v ∉ S.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h3 : v ∉ I_E := fun h => hvNotM (hIE_M h)
            have h4 : v ∉ S.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIx_M j hj)
            have h5 : v ∉ (Finset.univ \ S).biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h6 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            simp only [oP, o0, patchY]
            rw [patchBiUnionL10_notMem hS_B bS _ h1, patchBiUnionL10_notMem hS_y yS _ h2,
              patchL10_notMem _ _ h3, patchBiUnionL10_notMem hS_x xS _ h4, patchBiUnionL10_notMem hR_y yR _ h5,
              patchL10_notMem _ _ h3, patchBiUnionL10_notMem hIy_d _ obs h6]
        rw [hEe]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hBe i
      have hsum_eq :
          (∑ bU : (∀ v : S.biUnion I_B, Dom.Dom v.val), ∑ yU : (∀ v : S.biUnion I_y, Dom.Dom v.val), ∑ ae : TE,
            M'.Q (S.biUnion F_B ∪ F_E) (patchL10 (Finset.univ \ (((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) ∪ (Finset.univ \ (S.biUnion F_B ∪ F_E))))
              ((equivSubL10 Dom hset1).symm ((splitDisjL10 hd2).symm ((splitDisjL10 hd1).symm (bU, yU), ae))) o0)) =
          ∑ bS : (∀ i : S, TB i.val), ∑ yS : (∀ i : S, Ty i), ∑ ae : TE,
            (∏ i : S, M'.Q (F_B i.val) (patchL10 (I_x i.val) (xS i) (patchL10 (I_B i.val) (bS i) (patchL10 (I_y i.val) (yS i) obs)))) *
            M'.Q F_E (patchL10 I_E ae (patchY (mergeSub S yS yR) obs)) := by
        rw [← Equiv.sum_comp (splitBiUnionL10 S I_B hS_B).symm]
        apply Finset.sum_congr rfl; intro bS _
        rw [← Equiv.sum_comp (splitBiUnionL10 S I_y hS_y).symm]
        apply Finset.sum_congr rfl; intro yS _
        apply Finset.sum_congr rfl; intro ae _
        rw [patchL10_equivSub hset1, patchL10_union hd2, patchL10_union hd1]
        exact hinner bS yS ae
      rw [hsum_eq, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro yS _
      dsimp only [B_fn, E_fn]
      rw [Fintype.prod_sum]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← hX_eval M₁, ← hX_eval M₂]; exact hX_sem o0
  rw [hTarget_eq M₁, hTarget_eq M₂]
  exact tensorTwoSidedOpSwap_eq 𝒢 ℱ (K_fn M₁) (K_fn M₂) (B_fn M₁) (B_fn M₂) (E_fn M₁) (E_fn M₂) hY_eq hX_eq hpath

/-- **Grand Unified Level-10 Calculus (`TNGenInvL10Derivable`):**
Extends `TNGenInvL9Derivable` (all 13 constructors of Levels 1–9) with `tnTwoSidedOpSwap`
(two-sided double-anchor wire generalized-inverse operator swap on arbitrary semi-Markovian ADMGs)! -/
inductive TNGenInvL10Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | ofL9 {X P : Finset V} : TNGenInvL9Derivable G 𝒟 X P → TNGenInvL10Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TNGenInvL10Derivable G 𝒟 X P →
      TNGenInvL10Derivable G 𝒟 X' P
  | canon_down {X P : Finset V} : X ⊆ P → TNGenInvL10Derivable G 𝒟 X P →
      TNGenInvL10Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TNGenInvL10Derivable G 𝒟 X (G.ancIn P X) →
      TNGenInvL10Derivable G 𝒟 X P
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TNGenInvL10Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TNGenInvL10Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TNGenInvL10Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TNGenInvL10Derivable G 𝒟 X (A ∪ Mid ∪ L)
  /-- **Level-10 Two-Sided Double-Anchor Wire Operator-Swap (`tnTwoSidedOpSwap`).** -/
  | tnTwoSidedOpSwap {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_K F_E I_K I_E : Finset V} {F_B I_x I_B I_y : K → Finset V}
      (𝒢 ℱ : Finset (Finset K)) :
      X_T ⊆ P_T → F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T →
      (∀ i, Disjoint F_K (F_B i)) → Disjoint F_K F_E →
      (∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) → (∀ i, Disjoint (F_B i) F_E) →
      (∀ i, NoCrossLatent G F_K (F_B i)) → NoCrossLatent G F_K F_E →
      (∀ i j, i ≠ j → NoCrossLatent G (F_B i) (F_B j)) → (∀ i, NoCrossLatent G (F_B i) F_E) →
      I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T →
      (∀ i, Disjoint I_K (I_x i)) → (∀ i, Disjoint I_K (I_B i)) → (∀ i, Disjoint I_K (I_y i)) →
      Disjoint I_K I_E →
      (∀ i j, i ≠ j → Disjoint (I_x i) (I_x j)) → (∀ i j, Disjoint (I_x i) (I_B j)) →
      (∀ i j, Disjoint (I_x i) (I_y j)) → (∀ i, Disjoint (I_x i) I_E) →
      (∀ i j, i ≠ j → Disjoint (I_B i) (I_B j)) → (∀ i j, Disjoint (I_B i) (I_y j)) →
      (∀ i, Disjoint (I_B i) I_E) → (∀ i j, i ≠ j → Disjoint (I_y i) (I_y j)) →
      (∀ i, Disjoint (I_y i) I_E) →
      I_K ⊆ F_K → (∀ i, I_x i ⊆ F_K) → (∀ i, I_B i ⊆ F_B i) → (∀ i, I_y i ⊆ F_B i) → I_E ⊆ F_E →
      (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x →
      (∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x i ∪ I_B i ∪ I_y i) →
      (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E →
      (∀ T ∈ 𝒢, TNGenInvL10Derivable G 𝒟
        ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B)) (F_K ∪ T.biUnion F_B)) →
      (∀ S ∈ ℱ, TNGenInvL10Derivable G 𝒟
        ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) (S.biUnion F_B ∪ F_E)) →
      Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
        ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ →
      TNGenInvL10Derivable G 𝒟 X_T P_T

/-- `TNGenInvL10` identifies target `(X, Y)`. -/
def TNGenInvL10Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TNGenInvL10Derivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 3 — Full Soundness of `TNGenInvL10` on ALL Semi-Markovian ADMGs:** -/
theorem TNGenInvL10Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TNGenInvL10Derivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | ofL9 h9 => exact h9.sound
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | tnTwoSidedOpSwap 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 _ _ hpath ihY ihX =>
    exact admgTwoSidedOpSwap_PGIdentifiable 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 ihY ihX hpath

theorem TNGenInvL10Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TNGenInvL10Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have h1 := TNGenInvL10Derivable.sound h
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  rwa [hcc] at h1

/-- Full subsumption: every `TNGenInvL9` derivation embeds directly into `TNGenInvL10` (Levels 1–9 ⊆ Level 10)! -/
theorem TNGenInvL9Derivable.toTNGenInvL10 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL9Derivable G 𝒟 X P) : TNGenInvL10Derivable G 𝒟 X P :=
  .ofL9 h

end ADMGTwoSidedOpSwap

/-! ### Part 3: Minimal 7-Node, 4-Premise Level-10 Witnesses (`G7_L10_conf` & `G7_L10_markov`) -/

section Level10Witnesses

/-- **7-Node Confounded ADMG Witness `G7_L10_conf`** (`0=A₀, 1=A₁, 2=A₂, 3=B₀, 4=B₁, 5=B₂, 6=E`):
- Directed edges: `0→2, 1→2, 0→3, 1→4, 2→5, 3→6, 4→6, 5→6`
- Bidirected clique on `{0, 1, 2}`: `u=0: 0↔1`, `u=1: 1↔2`, `u=2: 0↔2`. -/
def G7_L10_conf : SemiMarkovianGraph (Fin 7) (Fin 3) where
  dir u v :=
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
    (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)
  decDir := inferInstance
  acyclic := by
    have hlt : ∀ u v : Fin 7,
        ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
         (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
         (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)) → u.val < v.val := by
      intro u v h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have htr : ∀ u v : Fin 7,
        Relation.TransGen (fun u v : Fin 7 =>
          (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
          (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)) u v → u.val < v.val := by
      intro u v hp; induction hp with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact lt_trans ih (hlt _ _ h)
    intro v hv; exact lt_irrefl _ (htr v v hv)
  uChild₁ u := match u with | 0 => 0 | 1 => 1 | 2 => 0
  uChild₂ u := match u with | 0 => 1 | 1 => 2 | 2 => 2
  uChild_ne u := by fin_cases u <;> decide

/-- **7-Node Purely Markovian DAG Witness `G7_L10_markov`** (`U = Empty`, ZERO confounders!):
- Directed edges: `0→1, 0→2, 1→2, 0→3, 1→4, 2→5, 3→6, 4→6, 5→6`. -/
def G7_L10_markov : SemiMarkovianGraph (Fin 7) Empty where
  dir u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
    (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)
  decDir := inferInstance
  acyclic := by
    have hlt : ∀ u v : Fin 7,
        ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
         (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
         (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)) → u.val < v.val := by
      intro u v h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have htr : ∀ u v : Fin 7,
        Relation.TransGen (fun u v : Fin 7 =>
          (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 5) ∨
          (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 5 ∧ v = 6)) u v → u.val < v.val := by
      intro u v hp; induction hp with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact lt_trans ih (hlt _ _ h)
    intro v hv; exact lt_irrefl _ (htr v v hv)
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- The **4 partial-scope premises** `𝒟10`:
1. `Y({0, 1}) = P(B₀, B₁, A₂)` (`X = {2, 3, 4}`, `Y = {5, 6}`)
2. `X({0}) = P(E | do(A₀, A₁, A₂, B₁, B₂))` (`X = {6}`, `Y = {0, 1, 2, 4, 5}`)
3. `X({0, 1}) = P(E | do(A₀, A₁, A₂, B₂))` (`X = {6}`, `Y = {0, 1, 2, 5}`)
4. `X({1, 2}) = P(E | do(A₀, A₁, A₂, B₀))` (`X = {6}`, `Y = {0, 1, 2, 3}`). -/
def 𝒟10 : Finset (Finset (Fin 7) × Finset (Fin 7)) :=
  {({2, 3, 4}, {5, 6}), ({6}, {0, 1, 2, 4, 5}), ({6}, {0, 1, 2, 5}), ({6}, {0, 1, 2, 3})}

/-- Left hypergraph `𝒢10 = {{0, 1}}` and right hypergraph `ℱ10 = {{0}, {0, 1}, {1, 2}}` on `Fin 3`. -/
def 𝒢10 : Finset (Finset (Fin 3)) := {{0, 1}}
def ℱ10 : Finset (Finset (Fin 3)) := {{0}, {0, 1}, {1, 2}}

/-- **Explicit 6-Step Level-10 Derivation (`twoSidedOpSwapPath_L10`):**
Uses ONLY ONE generalized inverse `G₁₀` on wire 0, passing through the brand-new
double-sided cross-model state `op101` (`B₂₀ G₁₀ B₂₀`)! -/
theorem twoSidedOpSwapPath_L10 :
    Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢10 ℱ10)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ := by
  let st0 : TwoSidedOpState (Fin 3) := ⟨false, false, fun _ => .f0⟩
  let st1 : TwoSidedOpState (Fin 3) := ⟨false, true,  fun i => if i = 0 then .op001 else .f0⟩
  let st2 : TwoSidedOpState (Fin 3) := ⟨true,  true,  fun i => if i = 0 then .op101 else if i = 1 then .f1 else .f0⟩
  let st3 : TwoSidedOpState (Fin 3) := ⟨true,  false, fun i => if i = 0 then .op100 else .f0⟩
  let st4 : TwoSidedOpState (Fin 3) := ⟨true,  true,  fun i => if i = 0 then .op100 else .f1⟩
  let st5 : TwoSidedOpState (Fin 3) := ⟨false, true,  fun i => if i = 2 then .f1 else .f0⟩
  let st6 : TwoSidedOpState (Fin 3) := ⟨true,  true,  fun _ => .f1⟩
  have h1 : TwoSidedOpSwapStep 𝒢10 ℱ10 st0 st1 := by
    refine .swapX {0} (by decide) st0 st1 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [st0, st1]
    · fin_cases i <;> simp_all [st0, st1]; exact .expand0
  have h2 : TwoSidedOpSwapStep 𝒢10 ℱ10 st1 st2 := by
    refine .swapY {0, 1} (by decide) st1 st2 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [st1, st2]
    · fin_cases i <;> simp_all [st1, st2]
      · exact .flip false false true (by decide)
      · exact .direct0
  have h3 : TwoSidedOpSwapStep 𝒢10 ℱ10 st2 st3 := by
    refine .swapX {0, 1} (by decide) st2 st3 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [st2, st3]
    · fin_cases i <;> simp_all [st2, st3]
      · exact .flip true true false (by decide)
      · exact .direct1
  have h4 : TwoSidedOpSwapStep 𝒢10 ℱ10 st3 st4 := by
    refine .swapX {1, 2} (by decide) st3 st4 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [st3, st4]
    · fin_cases i <;> simp_all [st3, st4]
      · exact .direct0
      · exact .direct0
  have h5 : TwoSidedOpSwapStep 𝒢10 ℱ10 st4 st5 := by
    refine .swapY {0, 1} (by decide) st4 st5 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [st4, st5]
    · fin_cases i <;> simp_all [st4, st5]
      · exact .flip true false false (by decide)
      · exact .direct1
  have h6 : TwoSidedOpSwapStep 𝒢10 ℱ10 st5 st6 := by
    refine .swapY {0, 1} (by decide) st5 st6 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [st5, st6]
    · fin_cases i <;> simp_all [st5, st6]
      · exact .direct0
      · exact .direct0
  exact Relation.ReflTransGen.head h1
    (Relation.ReflTransGen.head h2
      (Relation.ReflTransGen.head h3
        (Relation.ReflTransGen.head h4
          (Relation.ReflTransGen.head h5
            (Relation.ReflTransGen.single h6)))))

private lemma g7_l10_uHasChild_lt3 {u : Fin 3} {v : Fin 7} (h : G7_L10_conf.uHasChild u v) :
    v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases u <;> simp only [G7_L10_conf, SemiMarkovianGraph.uHasChild] at h <;>
    rcases h with rfl | rfl <;> simp

/-- **HEADLINE THEOREM 4 — `TNGenInvL10` Identifies `P(E)` on the 7-Node ADMG `G7_L10_conf`:** -/
theorem g7_l10_conf_TNGenInvL10Identifies :
    TNGenInvL10Identifies G7_L10_conf 𝒟10 {6} ∅ := by
  unfold TNGenInvL10Identifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 7))) = Finset.univ := by simp
  rw [hU]
  let F_K : Finset (Fin 7) := {0, 1, 2}
  let F_E : Finset (Fin 7) := {6}
  let F_B : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5}
  let I_K : Finset (Fin 7) := ∅
  let I_E : Finset (Fin 7) := ∅
  let I_x : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => {0} | 1 => {1} | 2 => {2}
  let I_B : Fin 3 → Finset (Fin 7) := fun _ => ∅
  let I_y : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5}
  refine TNGenInvL10Derivable.tnTwoSidedOpSwap (K := Fin 3)
    (F_K := F_K) (F_E := F_E) (I_K := I_K) (I_E := I_E)
    (F_B := F_B) (I_x := I_x) (I_B := I_B) (I_y := I_y)
    𝒢10 ℱ10
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [F_B])
    (fun i => by fin_cases i <;> decide)
    (fun i => by
      rintro u ⟨_, w, hw, huw⟩
      rcases g7_l10_uHasChild_lt3 huw with rfl | rfl | rfl <;>
        fin_cases i <;> simp [F_B] at hw)
    (by
      rintro u ⟨_, w, hw, huw⟩
      rcases g7_l10_uHasChild_lt3 huw with rfl | rfl | rfl <;> simp [F_E] at hw)
    (fun i j _ => by
      rintro u ⟨_, w, hw, huw⟩
      rcases g7_l10_uHasChild_lt3 huw with rfl | rfl | rfl <;>
        fin_cases j <;> simp [F_B] at hw)
    (fun i => by
      rintro u ⟨_, w, hw, huw⟩
      rcases g7_l10_uHasChild_lt3 huw with rfl | rfl | rfl <;> simp [F_E] at hw)
    (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [I_x])
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [I_B])
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [I_y])
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (by intro v hv; fin_cases v <;> simp_all [F_K, I_K, I_x, paSet, G7_L10_conf] <;> decide)
    (fun i => by fin_cases i <;> intro v hv <;> fin_cases v <;> simp_all [F_B, I_x, I_B, I_y, paSet, G7_L10_conf])
    (by intro v hv; fin_cases v <;> simp_all [F_E, I_y, I_E, paSet, G7_L10_conf] <;> decide)
    (fun T hT => by
      simp only [𝒢10, Finset.mem_singleton] at hT; subst hT
      have h1 : ((F_K ∪ ({0, 1} : Finset (Fin 3)).biUnion F_B) \ (I_K ∪ ({0, 1} : Finset (Fin 3)).biUnion I_x ∪ ({0, 1} : Finset (Fin 3)).biUnion I_B)) = {2, 3, 4} := by decide
      have h2 : (F_K ∪ ({0, 1} : Finset (Fin 3)).biUnion F_B) = Finset.univ \ {5, 6} := by decide
      rw [h1, h2]
      exact .ofL9 (.input (p := ({2, 3, 4}, {5, 6})) (by decide) (by decide)))
    (fun S hS => by
      simp only [ℱ10, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · have h1 : ((({0} : Finset (Fin 3)).biUnion F_B ∪ F_E) \ (({0} : Finset (Fin 3)).biUnion I_B ∪ ({0} : Finset (Fin 3)).biUnion I_y ∪ I_E)) = {6} := by decide
        have h2 : (({0} : Finset (Fin 3)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 4, 5} := by decide
        rw [h1, h2]; exact .ofL9 (.input (p := ({6}, {0, 1, 2, 4, 5})) (by decide) (by decide))
      · have h1 : ((({0, 1} : Finset (Fin 3)).biUnion F_B ∪ F_E) \ (({0, 1} : Finset (Fin 3)).biUnion I_B ∪ ({0, 1} : Finset (Fin 3)).biUnion I_y ∪ I_E)) = {6} := by decide
        have h2 : (({0, 1} : Finset (Fin 3)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 5} := by decide
        rw [h1, h2]; exact .ofL9 (.input (p := ({6}, {0, 1, 2, 5})) (by decide) (by decide))
      · have h1 : ((({1, 2} : Finset (Fin 3)).biUnion F_B ∪ F_E) \ (({1, 2} : Finset (Fin 3)).biUnion I_B ∪ ({1, 2} : Finset (Fin 3)).biUnion I_y ∪ I_E)) = {6} := by decide
        have h2 : (({1, 2} : Finset (Fin 3)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 3} := by decide
        rw [h1, h2]; exact .ofL9 (.input (p := ({6}, {0, 1, 2, 3})) (by decide) (by decide)))
    twoSidedOpSwapPath_L10

theorem g7_l10_conf_PGIdentifiable :
    PGIdentifiable G7_L10_conf 𝒟10 {6} ∅ :=
  g7_l10_conf_TNGenInvL10Identifies.sound

/-- **HEADLINE THEOREM 5 — `TNGenInvL10` Identifies `P(E)` on the 7-Node Purely Markovian DAG `G7_L10_markov`:** -/
theorem g7_l10_markov_TNGenInvL10Identifies :
    TNGenInvL10Identifies G7_L10_markov 𝒟10 {6} ∅ := by
  unfold TNGenInvL10Identifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 7))) = Finset.univ := by simp
  rw [hU]
  let F_K : Finset (Fin 7) := {0, 1, 2}
  let F_E : Finset (Fin 7) := {6}
  let F_B : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5}
  let I_K : Finset (Fin 7) := ∅
  let I_E : Finset (Fin 7) := ∅
  let I_x : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => {0} | 1 => {1} | 2 => {2}
  let I_B : Fin 3 → Finset (Fin 7) := fun _ => ∅
  let I_y : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5}
  refine TNGenInvL10Derivable.tnTwoSidedOpSwap (K := Fin 3)
    (F_K := F_K) (F_E := F_E) (I_K := I_K) (I_E := I_E)
    (F_B := F_B) (I_x := I_x) (I_B := I_B) (I_y := I_y)
    𝒢10 ℱ10
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [F_B])
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide)
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [I_x])
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [I_B])
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [I_y])
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (by intro v hv; fin_cases v <;> simp_all [F_K, I_K, I_x, paSet, G7_L10_markov] <;> decide)
    (fun i => by fin_cases i <;> intro v hv <;> fin_cases v <;> simp_all [F_B, I_x, I_B, I_y, paSet, G7_L10_markov])
    (by intro v hv; fin_cases v <;> simp_all [F_E, I_y, I_E, paSet, G7_L10_markov] <;> decide)
    (fun T hT => by
      simp only [𝒢10, Finset.mem_singleton] at hT; subst hT
      have h1 : ((F_K ∪ ({0, 1} : Finset (Fin 3)).biUnion F_B) \ (I_K ∪ ({0, 1} : Finset (Fin 3)).biUnion I_x ∪ ({0, 1} : Finset (Fin 3)).biUnion I_B)) = {2, 3, 4} := by decide
      have h2 : (F_K ∪ ({0, 1} : Finset (Fin 3)).biUnion F_B) = Finset.univ \ {5, 6} := by decide
      rw [h1, h2]
      exact .ofL9 (.input (p := ({2, 3, 4}, {5, 6})) (by decide) (by decide)))
    (fun S hS => by
      simp only [ℱ10, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl
      · have h1 : ((({0} : Finset (Fin 3)).biUnion F_B ∪ F_E) \ (({0} : Finset (Fin 3)).biUnion I_B ∪ ({0} : Finset (Fin 3)).biUnion I_y ∪ I_E)) = {6} := by decide
        have h2 : (({0} : Finset (Fin 3)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 4, 5} := by decide
        rw [h1, h2]; exact .ofL9 (.input (p := ({6}, {0, 1, 2, 4, 5})) (by decide) (by decide))
      · have h1 : ((({0, 1} : Finset (Fin 3)).biUnion F_B ∪ F_E) \ (({0, 1} : Finset (Fin 3)).biUnion I_B ∪ ({0, 1} : Finset (Fin 3)).biUnion I_y ∪ I_E)) = {6} := by decide
        have h2 : (({0, 1} : Finset (Fin 3)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 5} := by decide
        rw [h1, h2]; exact .ofL9 (.input (p := ({6}, {0, 1, 2, 5})) (by decide) (by decide))
      · have h1 : ((({1, 2} : Finset (Fin 3)).biUnion F_B ∪ F_E) \ (({1, 2} : Finset (Fin 3)).biUnion I_B ∪ ({1, 2} : Finset (Fin 3)).biUnion I_y ∪ I_E)) = {6} := by decide
        have h2 : (({1, 2} : Finset (Fin 3)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 3} := by decide
        rw [h1, h2]; exact .ofL9 (.input (p := ({6}, {0, 1, 2, 3})) (by decide) (by decide)))
    twoSidedOpSwapPath_L10

theorem g7_l10_markov_PGIdentifiable :
    PGIdentifiable G7_L10_markov 𝒟10 {6} ∅ :=
  g7_l10_markov_TNGenInvL10Identifies.sound

end Level10Witnesses

/-! ### Part 4: Formal 10th Strict Separation (`TNGenInvL9 ⊊ TNGenInvL10`) -/

section Level10Separation

/-! #### 4A. Universal Algebraic Obstructions for `DynBlockOpSwap`, `MultiSplitLFS`, and `QuiverTNGenInv` -/

private lemma prod_ite_neg_one {K : Type} [DecidableEq K] (S : Finset K) {i₀ : K} (hi : i₀ ∈ S) :
    (∏ i ∈ S, if i = i₀ then (-1 : ℝ) else 1) = -1 := by
  rw [← Finset.mul_prod_erase S _ hi]
  simp only [↓reduceIte]
  have h1 : (∏ i ∈ S.erase i₀, if i = i₀ then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun i hi' => by simp [(Finset.mem_erase.mp hi').1]
  rw [h1, mul_one]

/-- **Universal 1D Sign-Flip Obstruction for `DynBlockOpSwap` (`not_dynBlockOpSwap_of_common_mem`):**
If every premise set `S ∈ ℱ` contains a common wire `i₀ : K`, no `DynBlockOpSwap` derivation exists! -/
theorem not_dynBlockOpSwap_of_common_mem {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)} (i₀ : K) (hall : ∀ S ∈ ℱ, i₀ ∈ S)
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩
      ⟨true, true, fun _ => true, []⟩) : False := by
  have heq := tensorDynBlockOpSwap_eq (I_A := Unit) (I := fun _ => Unit) ℱ
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => if i = i₀ then (-1 : ℝ) else 1)
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))
    (fun _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [prod_ite_neg_one Finset.univ (Finset.mem_univ i₀)]; norm_num)
    (fun S hS _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => if i = i₀ then (-1 : ℝ) else 1),
        prod_ite_neg_one S (hall S hS)]
      norm_num)
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_ite_neg_one Finset.univ (Finset.mem_univ i₀)] at heq
  norm_num at heq

/-- Empty-hypergraph impossibility for `DynBlockOpSwap`. -/
theorem not_dynBlockOpSwap_empty {K : Type} [Fintype K] [DecidableEq K]
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep (∅ : Finset (Finset K)))
      ⟨false, false, fun _ => false, []⟩
      ⟨true, true, fun _ => true, []⟩) : False := by
  have heq := tensorDynBlockOpSwap_eq (I_A := Unit) (I := fun _ => Unit) ∅
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => (1 : ℝ))
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ))
    (fun _ => by simp)
    (fun S hS => False.elim (Finset.notMem_empty S hS))
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  norm_num at heq

/-- **Universal 1D Sign-Flip Obstruction for `MultiSplitLFS` (`not_multiSplitLFS_of_common_mem`):**
If every premise set `S ∈ ℱ` contains a common wire `i₀ : K`, no `MultiSplitLFS` derivation exists! -/
theorem not_multiSplitLFS_of_common_mem {K R : Type} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (i₀ : K) (hall : ∀ S ∈ ℱ, i₀ ∈ S)
    (hpath : MultiSplitLFSPath D J ℱ) : False := by
  have heq := tensorMultiSplitLFS_eq (I_A := fun _ : R => Unit) (I := fun _ => Unit) D J ℱ
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => if i = i₀ then (-1 : ℝ) else 1)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ))
    (fun _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [prod_ite_neg_one Finset.univ (Finset.mem_univ i₀)]; norm_num)
    (fun S hS _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => if i = i₀ then (-1 : ℝ) else 1),
        prod_ite_neg_one S (hall S hS)]
      norm_num)
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_ite_neg_one Finset.univ (Finset.mem_univ i₀)] at heq
  norm_num at heq

/-- Empty-hypergraph impossibility for `MultiSplitLFS`. -/
theorem not_multiSplitLFS_empty {K R : Type} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] {D : K → Finset R} {J : Finset K}
    (hpath : MultiSplitLFSPath D J (∅ : Finset (Finset K))) : False := by
  have heq := tensorMultiSplitLFS_eq (I_A := fun _ : R => Unit) (I := fun _ => Unit) D J ∅
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => (1 : ℝ))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ))
    (fun _ => by simp)
    (fun S hS => False.elim (Finset.notMem_empty S hS))
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  norm_num at heq

private lemma matUnit_mul (a b : ℝ) :
    (Matrix.of (fun (_ _ : Unit) => a)) * (Matrix.of (fun (_ _ : Unit) => b)) =
      Matrix.of (fun (_ _ : Unit) => a * b) := by
  ext i j; simp [Matrix.mul_apply]

private lemma evalWord_matUnit {E : Type} (f : E → ℝ) (u : List E) :
    evalWord (fun e => Matrix.of (fun (_ _ : Unit) => f e)) u =
      Matrix.of (fun (_ _ : Unit) => (u.map f).prod) := by
  induction u with
  | nil => ext i j; simp [evalWord]
  | cons e rest ih =>
    simp only [evalWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, matUnit_mul]

private lemma prod_map_two_zpow {E : Type} (w : E → ℤ) (u : List E) :
    (u.map (fun e => (2 : ℝ) ^ (w e))).prod = (2 : ℝ) ^ ((u.map w).sum) := by
  induction u with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Universal 1D `ℤ`-Weight Obstruction for `QuiverTNGenInv` (`not_quiverTNGenInv_of_int_weight`):**
If `w : E → ℤ` has zero sum on every premise word `u ∈ 𝒲` and nonzero sum on target word `c`,
then `c` is NOT derivable in `QuiverTNGenInvDerivable 𝒲 c`! -/
theorem not_quiverTNGenInv_of_int_weight {E : Type}
    {𝒲 : Set (List E)} {c : List E} (w : E → ℤ)
    (hPrem : ∀ u ∈ 𝒲, (u.map w).sum = 0)
    (hc : (c.map w).sum ≠ 0)
    (h : QuiverTNGenInvDerivable 𝒲 c) : False := by
  let M : E → Matrix Unit Unit ℝ := fun _ => Matrix.of (fun _ _ => (1 : ℝ))
  let M' : E → Matrix Unit Unit ℝ := fun e => Matrix.of (fun _ _ => (2 : ℝ) ^ (w e))
  have hEq : ∀ u ∈ 𝒲, evalWord M u = evalWord M' u := fun u hu => by
    rw [evalWord_matUnit, evalWord_matUnit]
    have h1 : (u.map (fun _ => (1 : ℝ))).prod = 1 := by
      induction u with | nil => simp | cons _ _ ih => simp [ih]
    have h2 : (u.map (fun e => (2 : ℝ) ^ (w e))).prod = 1 := by
      rw [prod_map_two_zpow, hPrem u hu, zpow_zero]
    rw [h1, h2]
  have htr := h.sound hEq
  rw [evalWord_matUnit, evalWord_matUnit] at htr
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_unique] at htr
  have h1 : (c.map (fun _ => (1 : ℝ))).prod = 1 := by
    induction c with | nil => simp | cons _ _ ih => simp [ih]
  rw [h1, prod_map_two_zpow] at htr
  set n : ℤ := (c.map w).sum
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hlt : (2 : ℝ) ^ n < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hn
    rw [zpow_zero] at hlt; linarith
  · exact hc hn
  · have hgt : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ n := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hn
    rw [zpow_zero] at hgt; linarith

/-! #### 4B. Structural Properties of `G7_L10_conf` and Exact Invariant `Inv10` -/

private def g7Step (P S : Finset (Fin 7)) : Finset (Fin 7) :=
  S ∪ P.filter (fun u => ∃ v ∈ S, G7_L10_conf.dir u v)

private def g7AncIn (P X : Finset (Fin 7)) : Finset (Fin 7) :=
  g7Step P (g7Step P (g7Step P (X ∩ P)))

private def g7Rank : Fin 7 → ℕ
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 3

private lemma g7_dir_rank_lt {u v : Fin 7} (h : G7_L10_conf.dir u v) : g7Rank u < g7Rank v := by
  fin_cases u <;> fin_cases v <;> simp_all [G7_L10_conf, g7Rank]

private lemma g7_rank_le_3 (v : Fin 7) : g7Rank v ≤ 3 := by
  fin_cases v <;> decide

private lemma g7Step_sub_ancIn {P X S : Finset (Fin 7)} (hS : S ⊆ G7_L10_conf.ancIn P X) :
    g7Step P S ⊆ G7_L10_conf.ancIn P X := by
  intro u hu
  simp only [g7Step, Finset.mem_union, Finset.mem_filter] at hu
  rcases hu with huS | ⟨huP, v, hvS, huv⟩
  · exact hS huS
  · exact G7_L10_conf.ancIn_closed huP (hS hvS) huv

private lemma g7Step_mono {P S₁ S₂ : Finset (Fin 7)} (h : S₁ ⊆ S₂) : g7Step P S₁ ⊆ g7Step P S₂ := by
  intro u hu
  simp only [g7Step, Finset.mem_union, Finset.mem_filter] at hu ⊢
  rcases hu with hu1 | ⟨huP, v, hv1, huv⟩
  · exact Or.inl (h hu1)
  · exact Or.inr ⟨huP, v, h hv1, huv⟩

private lemma g7_path_mem_iter {P X : Finset (Fin 7)} {u v : Fin 7}
    (hp : Relation.ReflTransGen (G7_L10_conf.dirIn P) u v) (hv : v ∈ X ∩ P) :
    u ∈ (g7Step P)^[g7Rank v - g7Rank u] (X ∩ P) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => simp [hv]
  | @head a b hab hbv ih =>
    have hlt : g7Rank a < g7Rank b := g7_dir_rank_lt hab.2.2
    have hle : g7Rank b ≤ g7Rank v := by
      clear hab ih hlt a
      induction hbv using Relation.ReflTransGen.head_induction_on with
      | refl => exact le_refl _
      | @head c d hcd _ ih' => exact le_trans (le_of_lt (g7_dir_rank_lt hcd.2.2)) ih'
    have hstep1 : a ∈ g7Step P ((g7Step P)^[g7Rank v - g7Rank b] (X ∩ P)) := by
      simp only [g7Step, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hab.1, b, ih, hab.2.2⟩
    have hmono_iter : ∀ n m S, n ≤ m → (g7Step P)^[n] S ⊆ (g7Step P)^[m] S := by
      intro n m S hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        intro x hx; simp only [g7Step, Finset.mem_union]; exact Or.inl (ihk hx)
    have h1 : g7Rank v - g7Rank b + 1 ≤ g7Rank v - g7Rank a := by omega
    have hmem' : a ∈ (g7Step P)^[g7Rank v - g7Rank b + 1] (X ∩ P) := by
      rw [Function.iterate_succ_apply']; exact hstep1
    exact hmono_iter _ _ _ h1 hmem'

private lemma g7_ancIn_eq (P X : Finset (Fin 7)) : G7_L10_conf.ancIn P X = g7AncIn P X := by
  apply Finset.Subset.antisymm
  · intro u hu
    rcases G7_L10_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
    have hmem := g7_path_mem_iter hp hv
    have hle : g7Rank v - g7Rank u ≤ 3 := by have := g7_rank_le_3 v; omega
    have hmono_iter : ∀ n m S, n ≤ m → (g7Step P)^[n] S ⊆ (g7Step P)^[m] S := by
      intro n m S hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        intro x hx; simp only [g7Step, Finset.mem_union]; exact Or.inl (ihk hx)
    have h3 := hmono_iter _ 3 _ hle hmem
    simpa [g7AncIn] using h3
  · exact g7Step_sub_ancIn (g7Step_sub_ancIn (g7Step_sub_ancIn (G7_L10_conf.inter_subset_ancIn P X)))

private lemma g7_ancIn_empty (P : Finset (Fin 7)) : G7_L10_conf.ancIn P ∅ = ∅ := by
  rw [g7_ancIn_eq]; simp [g7AncIn, g7Step]

private lemma mem_paSet_of_dir {S : Finset (Fin 7)} {u w : Fin 7} (hw : w ∈ S) (h : G7_L10_conf.dir u w) :
    u ∈ paSet G7_L10_conf S := by
  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, h⟩

private lemma mem_openIdx_iff {X P B : Finset (Fin 7)} {v : Fin 7} :
    v ∈ openIdx G7_L10_conf X P B ↔ v ∈ B ∧ (v ∈ X ∨ ∃ w ∈ P \ B, G7_L10_conf.dir v w) := by
  simp [openIdx, paSet]

private lemma g7_noCrossLatent_A {A B : Finset (Fin 7)} (h : NoCrossLatent G7_L10_conf A B) :
    (∀ a ∈ A, a = 0 ∨ a = 1 ∨ a = 2 → ∀ b ∈ B, b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2) := by
  intro a ha ha3 b hb
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    rcases ha3 with rfl | rfl | rfl
    · exact h 0 ⟨⟨0, ha, Or.inl rfl⟩, 0, hb, Or.inl rfl⟩
    · exact h 0 ⟨⟨1, ha, Or.inr rfl⟩, 0, hb, Or.inl rfl⟩
    · exact h 2 ⟨⟨2, ha, Or.inr rfl⟩, 0, hb, Or.inl rfl⟩
  · rintro rfl
    rcases ha3 with rfl | rfl | rfl
    · exact h 0 ⟨⟨0, ha, Or.inl rfl⟩, 1, hb, Or.inr rfl⟩
    · exact h 0 ⟨⟨1, ha, Or.inr rfl⟩, 1, hb, Or.inr rfl⟩
    · exact h 1 ⟨⟨2, ha, Or.inr rfl⟩, 1, hb, Or.inl rfl⟩
  · rintro rfl
    rcases ha3 with rfl | rfl | rfl
    · exact h 2 ⟨⟨0, ha, Or.inl rfl⟩, 2, hb, Or.inr rfl⟩
    · exact h 1 ⟨⟨1, ha, Or.inl rfl⟩, 2, hb, Or.inr rfl⟩
    · exact h 1 ⟨⟨2, ha, Or.inr rfl⟩, 2, hb, Or.inr rfl⟩

/-- The exact 7 canonical E-pairs of `Inv10` on `(G7_L10_conf, 𝒟10)`. -/
private def E10_pairs : Finset (Finset (Fin 7) × Finset (Fin 7)) :=
  { ({6}, {3, 6}),
    ({6}, {3, 4, 6}),
    ({6}, {1, 3, 4, 6}),
    ({6}, {4, 5, 6}),
    ({6}, {0, 3, 4, 5, 6}),
    ({3, 6}, {0, 3, 4, 5, 6}),
    ({4, 6}, {1, 3, 4, 6}) }

/-- Exact 3-clause canonical invariant core `Inv10Core X₀ P₀`. -/
private def Inv10Core (X₀ P₀ : Finset (Fin 7)) : Prop :=
  X₀ = ∅ ∨
  (6 ∉ P₀ ∧ 5 ∉ P₀ ∧ 0 ∉ X₀ ∧ 1 ∉ X₀ ∧
   (3 ∈ P₀ → 0 ∈ P₀) ∧ (4 ∈ P₀ → 1 ∈ P₀) ∧
   (2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀) ∧ (0 ∈ P₀ ∨ 1 ∈ P₀)) ∨
  (X₀, P₀) ∈ E10_pairs

private instance (X₀ P₀ : Finset (Fin 7)) : Decidable (Inv10Core X₀ P₀) := by
  unfold Inv10Core; infer_instance

/-- **Exact Level-9 Invariant `Inv10` on `(G7_L10_conf, 𝒟10)`.** -/
private def Inv10 (X P : Finset (Fin 7)) : Prop :=
  Inv10Core (X ∩ P) (G7_L10_conf.ancIn P (X ∩ P))

private lemma Inv10_iff_g7AncIn (X P : Finset (Fin 7)) :
    Inv10 X P ↔ Inv10Core (X ∩ P) (g7AncIn P (X ∩ P)) := by
  unfold Inv10; rw [g7_ancIn_eq]

private lemma inv10_not_mem_X {X P : Finset (Fin 7)} (h : Inv10 X P) :
    0 ∉ X ∩ P ∧ 1 ∉ X ∩ P ∧ 5 ∉ X ∩ P := by
  have hsub : X ∩ P ⊆ G7_L10_conf.ancIn P (X ∩ P) :=
    G7_L10_conf.subset_ancIn Finset.inter_subset_right
  rcases h with h1 | ⟨_, h5, h0, h1, _⟩ | hE
  · rw [h1]; simp
  · exact ⟨h0, h1, fun h5X => h5 (hsub h5X)⟩
  · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
    rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ <;>
      rw [hX] <;> decide

private lemma g7_ancIn_sub_of_sub {P X' X : Finset (Fin 7)} (hX' : X' ⊆ X) :
    G7_L10_conf.ancIn P X' ⊆ G7_L10_conf.ancIn P X := by
  intro u hu
  rcases G7_L10_conf.mem_ancIn_iff.mp hu with ⟨v, hv, huP, hp⟩
  exact G7_L10_conf.mem_ancIn_iff.mpr
    ⟨v, Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩, huP, hp⟩

private lemma g7_dir_from_0 {w : Fin 7} (h : G7_L10_conf.dir 0 w) : w = 2 ∨ w = 3 := by
  fin_cases w <;> simp [G7_L10_conf] at h ⊢
private lemma g7_dir_from_1 {w : Fin 7} (h : G7_L10_conf.dir 1 w) : w = 2 ∨ w = 4 := by
  fin_cases w <;> simp [G7_L10_conf] at h ⊢
private lemma g7_dir_from_2 {w : Fin 7} (h : G7_L10_conf.dir 2 w) : w = 5 := by
  fin_cases w <;> simp [G7_L10_conf] at h ⊢
private lemma g7_dir_from_3 {w : Fin 7} (h : G7_L10_conf.dir 3 w) : w = 6 := by
  fin_cases w <;> simp [G7_L10_conf] at h ⊢
private lemma g7_dir_from_4 {w : Fin 7} (h : G7_L10_conf.dir 4 w) : w = 6 := by
  fin_cases w <;> simp [G7_L10_conf] at h ⊢
private lemma g7_dir_from_5 {w : Fin 7} (h : G7_L10_conf.dir 5 w) : w = 6 := by
  fin_cases w <;> simp [G7_L10_conf] at h ⊢
private lemma g7_dir_from_6 {w : Fin 7} (h : G7_L10_conf.dir 6 w) : False := by
  fin_cases w <;> simp [G7_L10_conf] at h

private lemma g7_ancIn_mono_P {P₁ P₂ X : Finset (Fin 7)} (hP : P₁ ⊆ P₂) :
    G7_L10_conf.ancIn P₁ X ⊆ G7_L10_conf.ancIn P₂ X := by
  have hlift : ∀ a b, Relation.ReflTransGen (G7_L10_conf.dirIn P₁) a b →
      Relation.ReflTransGen (G7_L10_conf.dirIn P₂) a b := by
    intro a b hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.tail ih ⟨hP hbc.1, hP hbc.2.1, hbc.2.2⟩
  intro u hu
  rcases G7_L10_conf.mem_ancIn_iff.mp hu with ⟨v, hv, huP, hp⟩
  exact G7_L10_conf.mem_ancIn_iff.mpr
    ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hP (Finset.mem_inter.mp hv).2⟩, hP huP, hlift u v hp⟩

private lemma g7_ancIn_ancIn_sub {P X' X : Finset (Fin 7)} (hX' : X' ⊆ X) :
    G7_L10_conf.ancIn (G7_L10_conf.ancIn P X) X' = G7_L10_conf.ancIn P X' := by
  apply Finset.Subset.antisymm
  · exact g7_ancIn_mono_P (G7_L10_conf.ancIn_subset P X)
  · intro u hu
    rcases G7_L10_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
    have hlift : ∀ a, Relation.ReflTransGen (G7_L10_conf.dirIn P) a v →
        a ∈ G7_L10_conf.ancIn P X ∧
        Relation.ReflTransGen (G7_L10_conf.dirIn (G7_L10_conf.ancIn P X)) a v := by
      intro a hp'
      induction hp' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨G7_L10_conf.inter_subset_ancIn P X
          (Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩),
          Relation.ReflTransGen.refl⟩
      | @head p q hpq _ ih =>
        have hpA : p ∈ G7_L10_conf.ancIn P X := G7_L10_conf.ancIn_closed hpq.1 ih.1 hpq.2.2
        exact ⟨hpA, Relation.ReflTransGen.head ⟨hpA, ih.1, hpq.2.2⟩ ih.2⟩
    rcases hlift u hp with ⟨huA, hpA⟩
    have hvA : v ∈ X' ∩ G7_L10_conf.ancIn P X :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        G7_L10_conf.inter_subset_ancIn P X
          (Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)⟩
    exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hvA, huA, hpA⟩

private lemma g7_mem_ancIn_6_iff {P X : Finset (Fin 7)} :
    6 ∈ G7_L10_conf.ancIn P (X ∩ P) ↔ 6 ∈ X ∩ P := by
  constructor
  · intro h
    rcases G7_L10_conf.mem_ancIn_iff.mp h with ⟨v, hv, _, hp⟩
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
    · exact (Finset.mem_inter.mp hv).1
    · exfalso; have hdir := hw.2.2; fin_cases w <;> simp [G7_L10_conf] at hdir
  · intro h; exact G7_L10_conf.subset_ancIn Finset.inter_subset_right h

private lemma g7_mem_ancIn_5_imp {P X : Finset (Fin 7)} (h5 : 5 ∈ G7_L10_conf.ancIn P (X ∩ P)) :
    5 ∈ X ∩ P ∨ 6 ∈ X ∩ P := by
  rcases G7_L10_conf.mem_ancIn_iff.mp h5 with ⟨v, hv, _, hp⟩
  rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
  · exact Or.inl (Finset.mem_inter.mp hv).1
  · have hw6 : w = 6 := g7_dir_from_5 hw.2.2
    subst hw6
    rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
    · exact Or.inr (Finset.mem_inter.mp hv).1
    · exact False.elim (g7_dir_from_6 hz.2.2)

/-! #### 4C. Preservation of `Inv10` under `r1`, `r2`, and `r4` -/

private lemma inv10_r1 {X P X' : Finset (Fin 7)} (hXP : X ⊆ P) (hX'X : X' ⊆ X)
    (h : Inv10 X P) : Inv10 X' P := by
  have hX'P : X' ⊆ P := hX'X.trans hXP
  have hIX : X ∩ P = X := Finset.inter_eq_left.mpr hXP
  have hIX' : X' ∩ P = X' := Finset.inter_eq_left.mpr hX'P
  unfold Inv10 at h ⊢; rw [hIX] at h; rw [hIX']
  by_cases hE0 : X' = ∅
  · exact Or.inl hE0
  rcases h with h1 | ⟨h6, h5, h0, h1', h30, h41, h201, _⟩ | hE
  · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX'X))
  · right; left
    have hsub : G7_L10_conf.ancIn P X' ⊆ G7_L10_conf.ancIn P X := g7_ancIn_sub_of_sub hX'X
    have hPsub : G7_L10_conf.ancIn P X ⊆ P := G7_L10_conf.ancIn_subset P X
    have h30' : 3 ∈ G7_L10_conf.ancIn P X' → 0 ∈ G7_L10_conf.ancIn P X' := fun h3 =>
      G7_L10_conf.ancIn_closed (hPsub (h30 (hsub h3))) h3 (by decide)
    have h41' : 4 ∈ G7_L10_conf.ancIn P X' → 1 ∈ G7_L10_conf.ancIn P X' := fun h4 =>
      G7_L10_conf.ancIn_closed (hPsub (h41 (hsub h4))) h4 (by decide)
    have h201' : 2 ∈ G7_L10_conf.ancIn P X' →
        0 ∈ G7_L10_conf.ancIn P X' ∧ 1 ∈ G7_L10_conf.ancIn P X' := fun h2 =>
      ⟨G7_L10_conf.ancIn_closed (hPsub (h201 (hsub h2)).1) h2 (by decide),
       G7_L10_conf.ancIn_closed (hPsub (h201 (hsub h2)).2) h2 (by decide)⟩
    have h01' : 0 ∈ G7_L10_conf.ancIn P X' ∨ 1 ∈ G7_L10_conf.ancIn P X' := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hxA : x ∈ G7_L10_conf.ancIn P X' := G7_L10_conf.subset_ancIn hX'P hx
      have hxX : x ∈ X := hX'X hx
      fin_cases x
      · exact False.elim (h0 hxX)
      · exact False.elim (h1' hxX)
      · exact Or.inl (h201' hxA).1
      · exact Or.inl (h30' hxA)
      · exact Or.inr (h41' hxA)
      · exact False.elim (h5 (hsub hxA))
      · exact False.elim (h6 (hsub hxA))
    exact ⟨fun hc => h6 (hsub hc), fun hc => h5 (hsub hc), fun hc => h0 (hX'X hc),
      fun hc => h1' (hX'X hc), h30', h41', h201', h01'⟩
  · have hanc_eq : G7_L10_conf.ancIn P X' = g7AncIn (G7_L10_conf.ancIn P X) X' := by
      rw [← g7_ancIn_eq, g7_ancIn_ancIn_sub hX'X]
    rw [hanc_eq]
    have hsub1 : ∀ {a : Fin 7} {Y : Finset (Fin 7)}, Y ⊆ {a} → Y = ∅ ∨ Y = {a} := by
      intro a Y h
      by_cases ha : a ∈ Y
      · exact Or.inr (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr ha))
      · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ha (Finset.mem_singleton.mp (h hx) ▸ hx))
    have hsub2 : ∀ {a b : Fin 7} {Y : Finset (Fin 7)}, Y ⊆ {a, b} → Y = ∅ ∨ Y = {a} ∨ Y = {b} ∨ Y = {a, b} := by
      intro a b Y h
      by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y
      · right; right; right; exact Finset.Subset.antisymm h (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      · right; left; exact Finset.Subset.antisymm (fun x hx => by have := h hx; simp at this ⊢; exact this.resolve_right (fun hc => hb (hc ▸ hx))) (Finset.singleton_subset_iff.mpr ha)
      · right; right; left; exact Finset.Subset.antisymm (fun x hx => by have := h hx; simp at this ⊢; exact this.resolve_left (fun hc => ha (hc ▸ hx))) (Finset.singleton_subset_iff.mpr hb)
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by have := h hx; simp at this; rcases this with rfl | rfl; exact ha hx; exact hb hx
    simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
    rcases hE with ⟨rfl, hA⟩ | ⟨rfl, hA⟩ | ⟨rfl, hA⟩ | ⟨rfl, hA⟩ | ⟨rfl, hA⟩ | ⟨rfl, hA⟩ | ⟨rfl, hA⟩
    · rw [hA]; rcases hsub1 hX'X with rfl | rfl <;> decide
    · rw [hA]; rcases hsub1 hX'X with rfl | rfl <;> decide
    · rw [hA]; rcases hsub1 hX'X with rfl | rfl <;> decide
    · rw [hA]; rcases hsub1 hX'X with rfl | rfl <;> decide
    · rw [hA]; rcases hsub1 hX'X with rfl | rfl <;> decide
    · rw [hA]; rcases hsub2 hX'X with rfl | rfl | rfl | rfl <;> decide
    · rw [hA]; rcases hsub2 hX'X with rfl | rfl | rfl | rfl <;> decide

private lemma inv10_r2 {X P C : Finset (Fin 7)} (hXP : X ⊆ P) (hanc : G7_L10_conf.ancIn P X = P)
    (h : Inv10 X P) :
    Inv10 (PGIDHorizon.latProjCCompOfSet G7_L10_conf (P \ X) X C)
      (latProjBlock G7_L10_conf (P \ X) (PGIDHorizon.latProjCCompOfSet G7_L10_conf (P \ X) X C)) := by
  set X' := PGIDHorizon.latProjCCompOfSet G7_L10_conf (P \ X) X C
  set P' := latProjBlock G7_L10_conf (P \ X) X'
  have hX'X : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G7_L10_conf (P \ X) X C
  have hX'P' : X' ⊆ P' := PGIDHorizon.subset_latProjBlock G7_L10_conf (P \ X) X'
  have hanc' : G7_L10_conf.ancIn P' X' = P' := PGIDHorizon.ancIn_latProjBlock_eq_self G7_L10_conf (P \ X) X'
  have hP'P : P' ⊆ P := by
    intro v hv
    simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hv | ⟨hv, _⟩
    · exact hXP (hX'X hv)
    · exact (Finset.mem_sdiff.mp hv).1
  unfold Inv10 at h ⊢
  rw [Finset.inter_eq_left.mpr hXP, hanc] at h
  rw [Finset.inter_eq_left.mpr hX'P', hanc']
  by_cases hE0 : X' = ∅
  · exact Or.inl hE0
  rcases h with rfl | ⟨h6, h5, h0, h1, h30, h41, h201, _⟩ | hE
  · exact Or.inl (Finset.subset_empty.mp hX'X)
  · right; left
    have hstep : ∀ {u v : Fin 7}, u ∈ P \ X → v ∈ P' → G7_L10_conf.dir u v → u ∈ P' := by
      intro u v huW hvP' huv
      simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP' ⊢
      rcases hvP' with hvX' | ⟨hvW, c, hcX', hvc⟩
      · exact Or.inr ⟨huW, v, hvX', Relation.ReflTransGen.single ⟨huW, huv⟩⟩
      · exact Or.inr ⟨huW, c, hcX', Relation.ReflTransGen.head ⟨huW, huv⟩ hvc⟩
    have h30' : 3 ∈ P' → 0 ∈ P' := fun h3 =>
      hstep (Finset.mem_sdiff.mpr ⟨h30 (hP'P h3), h0⟩) h3 (by decide)
    have h41' : 4 ∈ P' → 1 ∈ P' := fun h4 =>
      hstep (Finset.mem_sdiff.mpr ⟨h41 (hP'P h4), h1⟩) h4 (by decide)
    have h201' : 2 ∈ P' → 0 ∈ P' ∧ 1 ∈ P' := fun h2 =>
      ⟨hstep (Finset.mem_sdiff.mpr ⟨(h201 (hP'P h2)).1, h0⟩) h2 (by decide),
       hstep (Finset.mem_sdiff.mpr ⟨(h201 (hP'P h2)).2, h1⟩) h2 (by decide)⟩
    have h01' : 0 ∈ P' ∨ 1 ∈ P' := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hxX : x ∈ X := hX'X hx
      have hxP' : x ∈ P' := hX'P' hx
      fin_cases x
      · exact False.elim (h0 hxX)
      · exact False.elim (h1 hxX)
      · exact Or.inl (h201' hxP').1
      · exact Or.inl (h30' hxP')
      · exact Or.inr (h41' hxP')
      · exact False.elim (h5 (hP'P hxP'))
      · exact False.elim (h6 (hP'P hxP'))
    exact ⟨fun hc => h6 (hP'P hc), fun hc => h5 (hP'P hc), fun hc => h0 (hX'X hc),
      fun hc => h1 (hX'X hc), h30', h41', h201', h01'⟩
  · have hP'eq : P' = PGIDHorizon.latProjBlockB G7_L10_conf (P \ X) X' :=
      (PGIDHorizon.latProjBlockB_eq G7_L10_conf (P \ X) X').symm
    rw [hP'eq]
    have hsub1 : ∀ {a : Fin 7} {Y : Finset (Fin 7)}, Y ⊆ {a} → Y = ∅ ∨ Y = {a} := by
      intro a Y h
      by_cases ha : a ∈ Y
      · exact Or.inr (Finset.Subset.antisymm h (Finset.singleton_subset_iff.mpr ha))
      · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ha (Finset.mem_singleton.mp (h hx) ▸ hx))
    have hsub2 : ∀ {a b : Fin 7} {Y : Finset (Fin 7)}, Y ⊆ {a, b} → Y = ∅ ∨ Y = {a} ∨ Y = {b} ∨ Y = {a, b} := by
      intro a b Y h
      by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y
      · right; right; right; exact Finset.Subset.antisymm h (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      · right; left; exact Finset.Subset.antisymm (fun x hx => by have := h hx; simp at this ⊢; exact this.resolve_right (fun hc => hb (hc ▸ hx))) (Finset.singleton_subset_iff.mpr ha)
      · right; right; left; exact Finset.Subset.antisymm (fun x hx => by have := h hx; simp at this ⊢; exact this.resolve_left (fun hc => ha (hc ▸ hx))) (Finset.singleton_subset_iff.mpr hb)
      · left; exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by have := h hx; simp at this; rcases this with rfl | rfl; exact ha hx; exact hb hx
    simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
    rcases hE with ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub1 hX'X with hY | hY <;> rw [hY] <;> decide
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub1 hX'X with hY | hY <;> rw [hY] <;> decide
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub1 hX'X with hY | hY <;> rw [hY] <;> decide
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub1 hX'X with hY | hY <;> rw [hY] <;> decide
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub1 hX'X with hY | hY <;> rw [hY] <;> decide
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub2 hX'X with hY | hY | hY | hY <;> rw [hY] <;> decide
    · rw [hX] at hX'X; rw [hX, hP]; rcases hsub2 hX'X with hY | hY | hY | hY <;> rw [hY] <;> decide

private lemma inv10_r4 {X S₁ S₂ : Finset (Fin 7)} (_hdisj : Disjoint S₁ S₂)
    (_hlat : NoCrossLatent G7_L10_conf S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G7_L10_conf.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G7_L10_conf.dir w v → w ∈ X)
    (hT : Inv10 X (S₁ ∪ S₂)) :
    Inv10 (openIdx G7_L10_conf X (S₁ ∪ S₂) S₂) S₂ := by
  have hopen : openIdx G7_L10_conf X (S₁ ∪ S₂) S₂ = X ∩ S₂ := by
    ext v
    rw [mem_openIdx_iff, Finset.mem_inter]
    constructor
    · rintro ⟨hvS₂, hvX | ⟨w, hw, hvw⟩⟩
      · exact ⟨hvX, hvS₂⟩
      · have hwS₁ : w ∈ S₁ := by
          rcases Finset.mem_sdiff.mp hw with ⟨hwU, hwNot2⟩
          exact (Finset.mem_union.mp hwU).resolve_right hwNot2
        exact ⟨h12 w hwS₁ v hvS₂ hvw, hvS₂⟩
    · rintro ⟨hvX, hvS₂⟩; exact ⟨hvS₂, Or.inl hvX⟩
  rw [hopen]
  have hI2 : (X ∩ S₂) ∩ S₂ = X ∩ S₂ := by ext v; simp
  unfold Inv10 at hT ⊢; rw [hI2]
  by_cases hE0 : X ∩ S₂ = ∅
  · exact Or.inl hE0
  have hX2_sub : X ∩ S₂ ⊆ X ∩ (S₁ ∪ S₂) := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_union_right S₁ (Finset.mem_inter.mp hv).2⟩
  have hP2_sub : G7_L10_conf.ancIn S₂ (X ∩ S₂) ⊆ G7_L10_conf.ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂)) :=
    (g7_ancIn_mono_P Finset.subset_union_right).trans (g7_ancIn_sub_of_sub hX2_sub)
  have hPsub : G7_L10_conf.ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂)) ⊆ S₁ ∪ S₂ := G7_L10_conf.ancIn_subset _ _
  have hpull : ∀ {u v : Fin 7}, u ∈ S₁ ∪ S₂ → u ∉ X ∩ (S₁ ∪ S₂) →
      v ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) → G7_L10_conf.dir u v → u ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) := by
    intro u v huU huNotX hvA huv
    have hvS₂ : v ∈ S₂ := G7_L10_conf.ancIn_subset _ _ hvA
    have huS₂ : u ∈ S₂ := by
      rcases Finset.mem_union.mp huU with huS₁ | huS₂
      · exfalso; exact huNotX (Finset.mem_inter.mpr ⟨h21 v hvS₂ u huS₁ huv, huU⟩)
      · exact huS₂
    exact G7_L10_conf.ancIn_closed huS₂ hvA huv
  rcases hT with h1 | ⟨h6, h5, h0, h1', h30, h41, h201, _⟩ | hE
  · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX2_sub))
  · right; left
    have h30' : 3 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) → 0 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) := fun h3 =>
      hpull (hPsub (h30 (hP2_sub h3))) h0 h3 (by decide)
    have h41' : 4 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) → 1 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) := fun h4 =>
      hpull (hPsub (h41 (hP2_sub h4))) h1' h4 (by decide)
    have h201' : 2 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) →
        0 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) ∧ 1 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) := fun h2 =>
      ⟨hpull (hPsub (h201 (hP2_sub h2)).1) h0 h2 (by decide),
       hpull (hPsub (h201 (hP2_sub h2)).2) h1' h2 (by decide)⟩
    have h01' : 0 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) ∨ 1 ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hxA : x ∈ G7_L10_conf.ancIn S₂ (X ∩ S₂) :=
        G7_L10_conf.inter_subset_ancIn S₂ (X ∩ S₂) (by simpa using hx)
      have hxX : x ∈ X ∩ (S₁ ∪ S₂) := hX2_sub hx
      fin_cases x
      · exact False.elim (h0 hxX)
      · exact False.elim (h1' hxX)
      · exact Or.inl (h201' hxA).1
      · exact Or.inl (h30' hxA)
      · exact Or.inr (h41' hxA)
      · exact False.elim (h5 (hP2_sub hxA))
      · exact False.elim (h6 (hP2_sub hxA))
    exact ⟨fun hc => h6 (hP2_sub hc), fun hc => h5 (hP2_sub hc), fun hc => h0 (hX2_sub hc),
      fun hc => h1' (hX2_sub hc), h30', h41', h201', h01'⟩
  · -- Clause 3: 7 concrete E10_pairs
    set X₀ := X ∩ (S₁ ∪ S₂)
    set P₀ := G7_L10_conf.ancIn (S₁ ∪ S₂) X₀
    set X₂ := X ∩ S₂
    set P₂ := G7_L10_conf.ancIn S₂ X₂
    have h0n : 0 ∉ X₀ := by
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ <;>
        rw [hX] <;> decide
    have h1n : 1 ∉ X₀ := by
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ <;>
        rw [hX] <;> decide
    have h5n : 5 ∉ X₀ := by
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ <;>
        rw [hX] <;> decide
    have hP2_eq : ∀ u : Fin 7, u ∈ P₂ → u ∈ P₀ := fun u hu => hP2_sub hu
    simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
    rcases hE with ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩ | ⟨hX, hP⟩
    · -- ({6}, {3, 6})
      have hX2eq : X₂ = {6} := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have hx' : x ∈ ({6} : Finset (Fin 7)) := hX ▸ hX2_sub hx
        rw [Finset.mem_singleton] at hx'; subst hx'
        ext v; constructor
        · intro hv; exact hX ▸ hX2_sub hv
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hx
      have h6P2 : 6 ∈ P₂ := G7_L10_conf.inter_subset_ancIn S₂ X₂ (by simp [hX2eq]; exact (Finset.mem_inter.mp (hX2eq ▸ Finset.mem_singleton_self 6)).2)
      have h3P2 : 3 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have hP2eq : P₂ = {3, 6} := by
        apply Finset.Subset.antisymm (hP ▸ hP2_sub)
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl; exact h3P2; exact h6P2
      right; right; rw [hX2eq, hP2eq]; decide
    · -- ({6}, {3, 4, 6})
      have hX2eq : X₂ = {6} := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have hx' : x ∈ ({6} : Finset (Fin 7)) := hX ▸ hX2_sub hx
        rw [Finset.mem_singleton] at hx'; subst hx'
        ext v; constructor
        · intro hv; exact hX ▸ hX2_sub hv
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hx
      have h6P2 : 6 ∈ P₂ := G7_L10_conf.inter_subset_ancIn S₂ X₂ (by simp [hX2eq]; exact (Finset.mem_inter.mp (hX2eq ▸ Finset.mem_singleton_self 6)).2)
      have h3P2 : 3 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have h4P2 : 4 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have hP2eq : P₂ = {3, 4, 6} := by
        apply Finset.Subset.antisymm (hP ▸ hP2_sub)
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exact h3P2; exact h4P2; exact h6P2
      right; right; rw [hX2eq, hP2eq]; decide
    · -- ({6}, {1, 3, 4, 6})
      have hX2eq : X₂ = {6} := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have hx' : x ∈ ({6} : Finset (Fin 7)) := hX ▸ hX2_sub hx
        rw [Finset.mem_singleton] at hx'; subst hx'
        ext v; constructor
        · intro hv; exact hX ▸ hX2_sub hv
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hx
      have h6P2 : 6 ∈ P₂ := G7_L10_conf.inter_subset_ancIn S₂ X₂ (by simp [hX2eq]; exact (Finset.mem_inter.mp (hX2eq ▸ Finset.mem_singleton_self 6)).2)
      have h3P2 : 3 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have h4P2 : 4 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have h1P2 : 1 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h1n h4P2 (by decide)
      have hP2eq : P₂ = {1, 3, 4, 6} := by
        apply Finset.Subset.antisymm (hP ▸ hP2_sub)
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl; exact h1P2; exact h3P2; exact h4P2; exact h6P2
      right; right; rw [hX2eq, hP2eq]; decide
    · -- ({6}, {4, 5, 6})
      have hX2eq : X₂ = {6} := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have hx' : x ∈ ({6} : Finset (Fin 7)) := hX ▸ hX2_sub hx
        rw [Finset.mem_singleton] at hx'; subst hx'
        ext v; constructor
        · intro hv; exact hX ▸ hX2_sub hv
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hx
      have h6P2 : 6 ∈ P₂ := G7_L10_conf.inter_subset_ancIn S₂ X₂ (by simp [hX2eq]; exact (Finset.mem_inter.mp (hX2eq ▸ Finset.mem_singleton_self 6)).2)
      have h4P2 : 4 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have h5P2 : 5 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h5n h6P2 (by decide)
      have hP2eq : P₂ = {4, 5, 6} := by
        apply Finset.Subset.antisymm (hP ▸ hP2_sub)
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl; exact h4P2; exact h5P2; exact h6P2
      right; right; rw [hX2eq, hP2eq]; decide
    · -- ({6}, {0, 3, 4, 5, 6})
      have hX2eq : X₂ = {6} := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
        have hx' : x ∈ ({6} : Finset (Fin 7)) := hX ▸ hX2_sub hx
        rw [Finset.mem_singleton] at hx'; subst hx'
        ext v; constructor
        · intro hv; exact hX ▸ hX2_sub hv
        · intro hv; rw [Finset.mem_singleton.mp hv]; exact hx
      have h6P2 : 6 ∈ P₂ := G7_L10_conf.inter_subset_ancIn S₂ X₂ (by simp [hX2eq]; exact (Finset.mem_inter.mp (hX2eq ▸ Finset.mem_singleton_self 6)).2)
      have h3P2 : 3 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have h4P2 : 4 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
      have h5P2 : 5 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h5n h6P2 (by decide)
      have h0P2 : 0 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h0n h3P2 (by decide)
      have hP2eq : P₂ = {0, 3, 4, 5, 6} := by
        apply Finset.Subset.antisymm (hP ▸ hP2_sub)
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl; exact h0P2; exact h3P2; exact h4P2; exact h5P2; exact h6P2
      right; right; rw [hX2eq, hP2eq]; decide
    · -- ({3, 6}, {0, 3, 4, 5, 6})
      have hX2sub36 : X₂ ⊆ {3, 6} := hX ▸ hX2_sub
      by_cases h6X2 : 6 ∈ X₂
      · have h6P2 : 6 ∈ P₂ := G7_L10_conf.subset_ancIn Finset.inter_subset_right h6X2
        have h4P2 : 4 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
        have h5P2 : 5 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h5n h6P2 (by decide)
        by_cases h3S2 : 3 ∈ S₂
        · have h3X2 : 3 ∈ X₂ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hX ▸ Finset.mem_insert_self 3 {6})).1, h3S2⟩
          have h3P2 : 3 ∈ P₂ := G7_L10_conf.subset_ancIn Finset.inter_subset_right h3X2
          have h0P2 : 0 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h0n h3P2 (by decide)
          have hX2eq : X₂ = {3, 6} := Finset.Subset.antisymm hX2sub36 (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exact h3X2; exact h6X2)
          have hP2eq : P₂ = {0, 3, 4, 5, 6} := Finset.Subset.antisymm (hP ▸ hP2_sub) (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl; exact h0P2; exact h3P2; exact h4P2; exact h5P2; exact h6P2)
          right; right; rw [hX2eq, hP2eq]; decide
        · have hX2eq : X₂ = {6} := Finset.Subset.antisymm (fun v hv => by
            have := hX2sub36 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_left fun h3 => h3S2 (h3 ▸ (Finset.mem_inter.mp hv).2)) (Finset.singleton_subset_iff.mpr h6X2)
          have h0nP2 : 0 ∉ P₂ := fun h0P2 => by
            rcases G7_L10_conf.mem_ancIn_iff.mp h0P2 with ⟨v, hv, _, hp⟩
            have hv6 : v = 6 := by
              have := (Finset.mem_inter.mp hv).1; rw [hX2eq, Finset.mem_singleton] at this; exact this
            subst hv6
            rcases Relation.ReflTransGen.cases_head hp with h06 | ⟨w, hw, hp'⟩
            · exact absurd h06 (by decide)
            · have hw23 : w = 2 ∨ w = 3 := g7_dir_from_0 hw.2.2
              rcases hw23 with rfl | rfl
              · have h2P2 : 2 ∈ P₂ := G7_L10_conf.mem_ancIn_iff.mpr ⟨6, hv, hw.2.1, hp'⟩
                exact absurd (hP ▸ hP2_sub h2P2) (by decide)
              · exact h3S2 hw.2.1
          have hP2eq : P₂ = {4, 5, 6} := by
            apply Finset.Subset.antisymm
            · intro v hv
              have hvP : v ∈ ({0, 3, 4, 5, 6} : Finset (Fin 7)) := hP ▸ hP2_sub hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvP ⊢
              rcases hvP with rfl | rfl | rfl | rfl | rfl
              · exact False.elim (h0nP2 hv)
              · exact False.elim (h3S2 (G7_L10_conf.ancIn_subset _ _ hv))
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl | rfl; exact h4P2; exact h5P2; exact h6P2
          right; right; rw [hX2eq, hP2eq]; decide
      · have hX2eq : X₂ = {3} := by
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
          have hx' := hX2sub36 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          have hx3 : x = 3 := hx'.resolve_right fun h => h6X2 (h ▸ hx)
          subst hx3
          exact Finset.Subset.antisymm (fun v hv => by
            have := hX2sub36 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_right fun h => h6X2 (h ▸ hv)) (Finset.singleton_subset_iff.mpr hx)
        have h3P2 : 3 ∈ P₂ := G7_L10_conf.subset_ancIn Finset.inter_subset_right (show 3 ∈ X₂ by rw [hX2eq]; simp)
        have h0P2 : 0 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h0n h3P2 (by decide)
        have hP2eq : P₂ = {0, 3} := by
          apply Finset.Subset.antisymm
          · have hsubU : P₂ ⊆ G7_L10_conf.ancIn Finset.univ {3} := by
              change G7_L10_conf.ancIn S₂ X₂ ⊆ _
              rw [hX2eq]; exact g7_ancIn_mono_P (Finset.subset_univ S₂)
            have hU03 : G7_L10_conf.ancIn Finset.univ {3} = {0, 3} := by rw [g7_ancIn_eq]; decide
            exact hU03 ▸ hsubU
          · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exact h0P2; exact h3P2
        right; left; rw [hX2eq, hP2eq]; decide
    · -- ({4, 6}, {1, 3, 4, 6})
      have hX2sub46 : X₂ ⊆ {4, 6} := hX ▸ hX2_sub
      by_cases h6X2 : 6 ∈ X₂
      · have h6P2 : 6 ∈ P₂ := G7_L10_conf.subset_ancIn Finset.inter_subset_right h6X2
        have h3P2 : 3 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) (by rw [hX]; decide) h6P2 (by decide)
        by_cases h4S2 : 4 ∈ S₂
        · have h4X2 : 4 ∈ X₂ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hX ▸ Finset.mem_insert_self 4 {6})).1, h4S2⟩
          have h4P2 : 4 ∈ P₂ := G7_L10_conf.subset_ancIn Finset.inter_subset_right h4X2
          have h1P2 : 1 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h1n h4P2 (by decide)
          have hX2eq : X₂ = {4, 6} := Finset.Subset.antisymm hX2sub46 (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exact h4X2; exact h6X2)
          have hP2eq : P₂ = {1, 3, 4, 6} := Finset.Subset.antisymm (hP ▸ hP2_sub) (by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl; exact h1P2; exact h3P2; exact h4P2; exact h6P2)
          right; right; rw [hX2eq, hP2eq]; decide
        · have hX2eq : X₂ = {6} := Finset.Subset.antisymm (fun v hv => by
            have := hX2sub46 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_left fun h4 => h4S2 (h4 ▸ (Finset.mem_inter.mp hv).2)) (Finset.singleton_subset_iff.mpr h6X2)
          have h1nP2 : 1 ∉ P₂ := fun h1P2 => by
            rcases G7_L10_conf.mem_ancIn_iff.mp h1P2 with ⟨v, hv, _, hp⟩
            have hv6 : v = 6 := by
              have := (Finset.mem_inter.mp hv).1; rw [hX2eq, Finset.mem_singleton] at this; exact this
            subst hv6
            rcases Relation.ReflTransGen.cases_head hp with h16 | ⟨w, hw, hp'⟩
            · exact absurd h16 (by decide)
            · have hw24 : w = 2 ∨ w = 4 := g7_dir_from_1 hw.2.2
              rcases hw24 with rfl | rfl
              · have h2P2 : 2 ∈ P₂ := G7_L10_conf.mem_ancIn_iff.mpr ⟨6, hv, hw.2.1, hp'⟩
                exact absurd (hP ▸ hP2_sub h2P2) (by decide)
              · exact h4S2 hw.2.1
          have hP2eq : P₂ = {3, 6} := by
            apply Finset.Subset.antisymm
            · intro v hv
              have hvP : v ∈ ({1, 3, 4, 6} : Finset (Fin 7)) := hP ▸ hP2_sub hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hvP ⊢
              rcases hvP with rfl | rfl | rfl | rfl
              · exact False.elim (h1nP2 hv)
              · exact Or.inl rfl
              · exact False.elim (h4S2 (G7_L10_conf.ancIn_subset _ _ hv))
              · exact Or.inr rfl
            · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl; exact h3P2; exact h6P2
          right; right; rw [hX2eq, hP2eq]; decide
      · have hX2eq : X₂ = {4} := by
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
          have hx' := hX2sub46 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          have hx4 : x = 4 := hx'.resolve_right fun h => h6X2 (h ▸ hx)
          subst hx4
          exact Finset.Subset.antisymm (fun v hv => by
            have := hX2sub46 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            exact this.resolve_right fun h => h6X2 (h ▸ hv)) (Finset.singleton_subset_iff.mpr hx)
        have h4P2 : 4 ∈ P₂ := G7_L10_conf.subset_ancIn Finset.inter_subset_right (show 4 ∈ X₂ by rw [hX2eq]; simp)
        have h1P2 : 1 ∈ P₂ := hpull (hPsub (by rw [hP]; decide)) h1n h4P2 (by decide)
        have hP2eq : P₂ = {1, 4} := by
          apply Finset.Subset.antisymm
          · have hsubU : P₂ ⊆ G7_L10_conf.ancIn Finset.univ {4} := by
              change G7_L10_conf.ancIn S₂ X₂ ⊆ _
              rw [hX2eq]; exact g7_ancIn_mono_P (Finset.subset_univ S₂)
            have hU14 : G7_L10_conf.ancIn Finset.univ {4} = {1, 4} := by rw [g7_ancIn_eq]; decide
            exact hU14 ▸ hsubU
          · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exact h1P2; exact h4P2
        right; left; rw [hX2eq, hP2eq]; decide

/-! #### 4D. Preservation of `Inv10` under `hg` and `r3` -/

private lemma exists_mem_of_flipPath10 {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) (i₀ : ι) :
    ∃ J ∈ 𝒥, i₀ ∈ J := by
  by_contra hno; push Not at hno
  have hconst : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → st₁ i₀ = st₂ i₀ := by
    intro st₁ st₂ hp
    induction hp with
    | refl => rfl
    | @tail _ _ _ hstep ih =>
      rcases hstep with ⟨J, _, hJ, _, rfl⟩
      exact ih.trans (by simp [flipOn, hno J hJ])
  exact Bool.false_ne_true (hconst _ _ hr)

private lemma not_flipPath_of_split_inv {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (iA iE i3 i4 : ι)
    (hA : ∀ J ∈ 𝒥, iA ∈ J → i3 ∈ J ∧ i4 ∈ J ∧ iE ∉ J)
    (hE : ∀ J ∈ 𝒥, iE ∈ J → iA ∉ J ∧ (i3 ∈ J ∨ i4 ∈ J))
    (h3 : ∀ J ∈ 𝒥, i3 ∈ J → iA ∈ J ∨ iE ∈ J)
    (h4 : ∀ J ∈ 𝒥, i4 ∈ J → iA ∈ J ∨ iE ∈ J)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  let Inv : (ι → Bool) → Prop := fun st =>
    (st iA = true → st i3 = true ∧ st i4 = true ∧ st iE = false) ∧
    (st iE = true → st iA = false ∧ (st i3 = true ∨ st i4 = true))
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Inv st₁ → Inv st₂ := by
    intro st₁ st₂ hp
    induction hp with
    | refl => exact id
    | @tail st _ _ hstep ih =>
      intro h0
      have hst := ih h0
      rcases hstep with ⟨J, b, hJ, hunif, rfl⟩
      by_cases hiA : iA ∈ J
      · rcases hA J hJ hiA with ⟨hi3, hi4, hiEn⟩
        have hbA := hunif iA hiA; have hb3 := hunif i3 hi3; have hb4 := hunif i4 hi4
        cases b with
        | false =>
          have hEf : st iE = false := by
            by_contra hEt; simp only [Bool.not_eq_false] at hEt
            rcases (hst.2 hEt).2 with h | h <;> simp_all
          refine ⟨fun _ => ?_, fun h => ?_⟩
          · simp [flipOn, hi3, hi4, hiEn, hb3, hb4, hEf]
          · simp [flipOn, hiEn, hEf] at h
        | true =>
          have hEf : st iE = false := (hst.1 hbA).2.2
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp [flipOn, hiA, hbA] at h
          · simp [flipOn, hiEn, hEf] at h
      · by_cases hiE : iE ∈ J
        · rcases hE J hJ hiE with ⟨_, h34⟩
          have hbE := hunif iE hiE
          cases b with
          | false =>
            have hAf : st iA = false := by
              by_contra hAt; simp only [Bool.not_eq_false] at hAt
              rcases h34 with hi3 | hi4
              · have := hunif i3 hi3; have := (hst.1 hAt).1; simp_all
              · have := hunif i4 hi4; have := (hst.1 hAt).2.1; simp_all
            refine ⟨fun h => ?_, fun _ => ?_⟩
            · simp [flipOn, hiA, hAf] at h
            · refine ⟨by simp [flipOn, hiA, hAf], ?_⟩
              rcases h34 with hi3 | hi4
              · exact Or.inl (by simp [flipOn, hi3, hunif i3 hi3])
              · exact Or.inr (by simp [flipOn, hi4, hunif i4 hi4])
          | true =>
            have hAf : st iA = false := (hst.2 hbE).1
            refine ⟨fun h => ?_, fun h => ?_⟩
            · simp [flipOn, hiA, hAf] at h
            · simp [flipOn, hiE, hbE] at h
        · have hi3n : i3 ∉ J := fun hi3 => (h3 J hJ hi3).elim hiA hiE
          have hi4n : i4 ∉ J := fun hi4 => (h4 J hJ hi4).elim hiA hiE
          simpa [Inv, flipOn, hiA, hiE, hi3n, hi4n] using hst
  have hfin := hpres _ _ hr ⟨by simp, by simp⟩
  have := (hfin.1 rfl).2.2; simp at this

private lemma not_flipPath_of_mutex_inv {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (i3 i5 i6 : ι)
    (h3 : ∀ J ∈ 𝒥, i3 ∈ J → i6 ∈ J ∧ i5 ∉ J)
    (h5 : ∀ J ∈ 𝒥, i5 ∈ J → i6 ∈ J ∧ i3 ∉ J)
    (h6 : ∀ J ∈ 𝒥, i6 ∈ J → i3 ∈ J ∨ i5 ∈ J)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  let Inv : (ι → Bool) → Prop := fun st =>
    (st i3 = false ∨ st i5 = false) ∧ st i6 = (st i3 || st i5)
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Inv st₁ → Inv st₂ := by
    intro st₁ st₂ hp
    induction hp with
    | refl => exact id
    | @tail st _ _ hstep ih =>
      intro h0
      have hst := ih h0
      rcases hstep with ⟨J, b, hJ, hunif, rfl⟩
      by_cases hi3 : i3 ∈ J
      · rcases h3 J hJ hi3 with ⟨hi6, hi5n⟩
        have hb3 := hunif i3 hi3; have hb6 := hunif i6 hi6
        have h5f : st i5 = false := by
          rcases hst.1 with h3f | h5f
          · have h6eq := hst.2; rw [hb3, hb6] at h6eq
            cases b
            · simpa using h6eq.symm
            · exact absurd h3f (by simp [hb3])
          · exact h5f
        refine ⟨Or.inr (by simp [flipOn, hi5n, h5f]), ?_⟩
        simp [flipOn, hi3, hi6, hi5n, hb3, hb6, h5f]
      · by_cases hi5 : i5 ∈ J
        · rcases h5 J hJ hi5 with ⟨hi6, _⟩
          have hb5 := hunif i5 hi5; have hb6 := hunif i6 hi6
          have h3f : st i3 = false := by
            rcases hst.1 with h3f | h5f
            · exact h3f
            · have h6eq := hst.2; rw [hb5, hb6] at h6eq
              cases b
              · simpa using h6eq.symm
              · exact absurd h5f (by simp [hb5])
          refine ⟨Or.inl (by simp [flipOn, hi3, h3f]), ?_⟩
          simp [flipOn, hi3, hi5, hi6, hb5, hb6, h3f]
        · have hi6n : i6 ∉ J := fun hi6 => (h6 J hJ hi6).elim hi3 hi5
          simpa [Inv, flipOn, hi3, hi5, hi6n] using hst
  have hfin := hpres _ _ hr ⟨Or.inl rfl, rfl⟩
  rcases hfin.1 with h | h <;> simp at h

private lemma mem_ancIn_openIdx_of_mem_ancIn {X P B : Finset (Fin 7)} (_hBP : B ⊆ P) {v : Fin 7}
    (hvA : v ∈ G7_L10_conf.ancIn P (X ∩ P)) (hvB : v ∈ B) :
    v ∈ G7_L10_conf.ancIn B (openIdx G7_L10_conf X P B ∩ B) := by
  rcases G7_L10_conf.mem_ancIn_iff.mp hvA with ⟨x, hx, _, hp⟩
  have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
  have hwalk : ∀ a, Relation.ReflTransGen (G7_L10_conf.dirIn P) a x → a ∈ B →
      a ∈ G7_L10_conf.ancIn B (openIdx G7_L10_conf X P B ∩ B) := by
    intro a hp'
    induction hp' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hxB
      have hxo : x ∈ openIdx G7_L10_conf X P B ∩ B :=
        Finset.mem_inter.mpr ⟨mem_openIdx_iff.mpr ⟨hxB, Or.inl (Finset.mem_inter.mp hxXP).1⟩, hxB⟩
      exact G7_L10_conf.subset_ancIn Finset.inter_subset_right hxo
    | @head p q hpq _ ih =>
      intro hpB
      by_cases hqB : q ∈ B
      · exact G7_L10_conf.ancIn_closed hpB (ih hqB) hpq.2.2
      · have hpo : p ∈ openIdx G7_L10_conf X P B ∩ B :=
          Finset.mem_inter.mpr
            ⟨mem_openIdx_iff.mpr ⟨hpB, Or.inr ⟨q, Finset.mem_sdiff.mpr ⟨hpq.2.1, hqB⟩, hpq.2.2⟩⟩, hpB⟩
        exact G7_L10_conf.subset_ancIn Finset.inter_subset_right hpo
  exact hwalk v hp hvB

private lemma openIdx_sub_self (X P B : Finset (Fin 7)) :
    openIdx G7_L10_conf X P B ⊆ B := fun _ hv => (mem_openIdx_iff.mp hv).1

private lemma inv10Core_parents {X' P' : Finset (Fin 7)} (hsub : X' ⊆ P')
    (hi : Inv10Core X' (G7_L10_conf.ancIn P' X')) :
    (3 ∈ X' → 0 ∈ P') ∧ (4 ∈ X' → 1 ∈ P') ∧ (2 ∈ X' → 0 ∈ P' ∧ 1 ∈ P') := by
  have hAsub := G7_L10_conf.ancIn_subset P' X'
  rcases hi with rfl | ⟨_, _, _, _, h30, h41, h201, _⟩ | hE
  · simp
  · exact ⟨fun h3 => hAsub (h30 (G7_L10_conf.subset_ancIn hsub h3)),
           fun h4 => hAsub (h41 (G7_L10_conf.subset_ancIn hsub h4)),
           fun h2 => ⟨hAsub (h201 (G7_L10_conf.subset_ancIn hsub h2)).1,
                      hAsub (h201 (G7_L10_conf.subset_ancIn hsub h2)).2⟩⟩
  · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
    rcases hE with ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', hA⟩ | ⟨hX', hA⟩
    · rw [hX']; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hX']; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hX']; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hX']; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hX']; exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hX']; exact ⟨fun _ => hAsub (by rw [hA]; decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · rw [hX']; exact ⟨fun h => absurd h (by decide), fun _ => hAsub (by rw [hA]; decide), fun h => absurd h (by decide)⟩

set_option maxHeartbeats 600000 in
private lemma inv10_hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset (Fin 7)}
    {X : Finset (Fin 7)} {𝒥 : Finset (Finset ι)} (hP : BlockPartition G7_L10_conf S)
    (hJ_inv : ∀ J ∈ 𝒥, Inv10 (openIdx G7_L10_conf X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv10 X (Finset.univ.biUnion S) := by
  set P := Finset.univ.biUnion S
  set X₀ := X ∩ P
  set P₀ := G7_L10_conf.ancIn P X₀
  by_cases hX0 : X₀ = ∅
  · exact Or.inl hX0
  have hblk : ∀ v ∈ P, ∃ i : ι, v ∈ S i := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact ⟨i, hvi⟩
  have hblk_uniq : ∀ {i j : ι} {v : Fin 7}, v ∈ S i → v ∈ S j → i = j := by
    intro i j v hi hj
    by_contra hne; exact Finset.disjoint_left.mp (hP.disj i j hne) hi hj
  have hA_same : ∀ {i j : ι} {a b : Fin 7}, a ∈ S i → b ∈ S j →
      (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) → i = j := by
    intro i j a b ha hb ha3 hb3
    by_contra hne
    have hlat : NoCrossLatent G7_L10_conf (S i) (S j) := hP.noLat i j hne
    have hnb := g7_noCrossLatent_A hlat a ha ha3 b hb
    rcases hb3 with rfl | rfl | rfl
    · exact hnb.1 rfl
    · exact hnb.2.1 rfl
    · exact hnb.2.2 rfl
  have hJ_sub : ∀ J : Finset ι, J.biUnion S ⊆ P := fun J =>
    Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
  have hJ_anc : ∀ {J : Finset ι} {v : Fin 7}, v ∈ P₀ → v ∈ J.biUnion S →
      v ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S) :=
    fun hvP0 hvJ => mem_ancIn_openIdx_of_mem_ancIn (hJ_sub _) hvP0 hvJ
  have hJ_not015 : ∀ J ∈ 𝒥,
      0 ∉ openIdx G7_L10_conf X P (J.biUnion S) ∧
      1 ∉ openIdx G7_L10_conf X P (J.biUnion S) ∧
      5 ∉ openIdx G7_L10_conf X P (J.biUnion S) := fun J hJ => by
    have h := inv10_not_mem_X (hJ_inv J hJ)
    rwa [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h
  have hX0_not015 : 0 ∉ X₀ ∧ 1 ∉ X₀ ∧ 5 ∉ X₀ := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi⟩ := hblk 0 (Finset.mem_inter.mp h).2
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath10 hr i
      exact (hJ_not015 J hJ).1 (mem_openIdx_iff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩, Or.inl (Finset.mem_inter.mp h).1⟩)
    · obtain ⟨i, hi⟩ := hblk 1 (Finset.mem_inter.mp h).2
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath10 hr i
      exact (hJ_not015 J hJ).2.1 (mem_openIdx_iff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩, Or.inl (Finset.mem_inter.mp h).1⟩)
    · obtain ⟨i, hi⟩ := hblk 5 (Finset.mem_inter.mp h).2
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath10 hr i
      exact (hJ_not015 J hJ).2.2 (mem_openIdx_iff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩, Or.inl (Finset.mem_inter.mp h).1⟩)
  -- Edge-locking helper: if u ∈ {0, 1, 5}, u ∈ J.biUnion S, w ∈ P, u → w, then w ∈ J.biUnion S!
  have hlock : ∀ {J : Finset ι} (hJ : J ∈ 𝒥) {u w : Fin 7}, (u = 0 ∨ u = 1 ∨ u = 5) →
      u ∈ J.biUnion S → w ∈ P → G7_L10_conf.dir u w → w ∈ J.biUnion S := by
    intro J hJ u w hu3 huJ hwP huw
    by_contra hwNot
    have huo : u ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
      mem_openIdx_iff.mpr ⟨huJ, Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwP, hwNot⟩, huw⟩⟩
    rcases hu3 with rfl | rfl | rfl
    · exact (hJ_not015 J hJ).1 huo
    · exact (hJ_not015 J hJ).2.1 huo
    · exact (hJ_not015 J hJ).2.2 huo
  -- Helper: 6 ∈ ancIn (J.biUnion S) ... ↔ 6 ∈ X ∩ J.biUnion S
  have h6_in_J : ∀ {J : Finset ι},
      6 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S) ↔
      6 ∈ X₀ ∧ 6 ∈ J.biUnion S := by
    intro J
    rw [g7_mem_ancIn_6_iff, Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S)), mem_openIdx_iff]
    constructor
    · rintro ⟨h6J, h6X | ⟨w, _, h6w⟩⟩
      · exact ⟨Finset.mem_inter.mpr ⟨h6X, hJ_sub J h6J⟩, h6J⟩
      · exfalso; fin_cases w <;> simp [G7_L10_conf] at h6w
    · rintro ⟨h6X0, h6J⟩; exact ⟨h6J, Or.inl (Finset.mem_inter.mp h6X0).1⟩
  by_cases h6P0 : 6 ∈ P₀
  · -- Case 2: 6 ∈ P₀ (hence 6 ∈ X₀)
    have h6X0 : 6 ∈ X₀ := g7_mem_ancIn_6_iff.mp h6P0
    have h6P : 6 ∈ P := (Finset.mem_inter.mp h6X0).2
    obtain ⟨iE, h6iE⟩ := hblk 6 h6P
    have hJ_E10 : ∀ J ∈ 𝒥, iE ∈ J →
        (openIdx G7_L10_conf X P (J.biUnion S),
          G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) ∈ E10_pairs := by
      intro J hJ hiEJ
      have hinv := hJ_inv J hJ
      unfold Inv10 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
      have h6J : 6 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨iE, hiEJ, h6iE⟩
      have h6A : 6 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)) := by
        have := (h6_in_J (J := J)).mpr ⟨h6X0, h6J⟩
        rwa [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at this
      rcases hinv with h1 | ⟨h6n, _⟩ | hE
      · rw [h1] at h6A; simp [g7_ancIn_empty] at h6A
      · exact False.elim (h6n h6A)
      · exact hE
    have h3_or_4_P0 : 3 ∈ P₀ ∨ 4 ∈ P₀ := by
      obtain ⟨J, hJ, hiEJ⟩ := exists_mem_of_flipPath10 hr iE
      have hE := hJ_E10 J hJ hiEJ
      have h34J : 3 ∈ J.biUnion S ∨ 4 ∈ J.biUnion S := by
        have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · exact Or.inl (hsub (by rw [hA]; decide))
        · exact Or.inl (hsub (by rw [hA]; decide))
        · exact Or.inl (hsub (by rw [hA]; decide))
        · exact Or.inr (hsub (by rw [hA]; decide))
        · exact Or.inl (hsub (by rw [hA]; decide))
        · exact Or.inl (hsub (by rw [hA]; decide))
        · exact Or.inl (hsub (by rw [hA]; decide))
      rcases h34J with h3J | h4J
      · exact Or.inl (G7_L10_conf.ancIn_closed (hJ_sub J h3J) h6P0 (by decide))
      · exact Or.inr (G7_L10_conf.ancIn_closed (hJ_sub J h4J) h6P0 (by decide))
    -- Show 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀
    have h2_imp_01 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2P0 => by
      obtain ⟨i2, h2i2⟩ := hblk 2 (G7_L10_conf.ancIn_subset _ _ h2P0)
      obtain ⟨J, hJ, hi2J⟩ := exists_mem_of_flipPath10 hr i2
      have h2A := hJ_anc h2P0 (Finset.mem_biUnion.mpr ⟨i2, hi2J, h2i2⟩)
      have hinv := hJ_inv J hJ; unfold Inv10 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv h2A
      rcases hinv with h1 | ⟨_, _, _, _, _, _, h201, _⟩ | hE
      · rw [h1] at h2A; simp [g7_ancIn_empty] at h2A
      · have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
        exact ⟨G7_L10_conf.ancIn_closed (hsub (h201 h2A).1) h2P0 (by decide),
               G7_L10_conf.ancIn_closed (hsub (h201 h2A).2) h2P0 (by decide)⟩
      · exfalso
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
          (rw [hA] at h2A; exact absurd h2A (by decide))
    -- Kill 0 ∈ P₀ ∧ 1 ∈ P₀ via InvHG_split!
    have hnot01 : ¬ (0 ∈ P₀ ∧ 1 ∈ P₀) := by
      rintro ⟨h0P0, h1P0⟩
      obtain ⟨iA, h0iA⟩ := hblk 0 (G7_L10_conf.ancIn_subset _ _ h0P0)
      obtain ⟨i1, h1i1⟩ := hblk 1 (G7_L10_conf.ancIn_subset _ _ h1P0)
      have hi1eq : i1 = iA := hA_same h1i1 h0iA (Or.inr (Or.inl rfl)) (Or.inl rfl)
      subst i1
      have h01_not_iE : ∀ J ∈ 𝒥, iA ∈ J → iE ∉ J := fun J hJ hiAJ hiEJ => by
        have hE := hJ_E10 J hJ hiEJ
        have h0A := hJ_anc h0P0 (Finset.mem_biUnion.mpr ⟨iA, hiAJ, h0iA⟩)
        have h1A := hJ_anc h1P0 (Finset.mem_biUnion.mpr ⟨iA, hiAJ, h1i1⟩)
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h0A h1A
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
          (rw [hA] at h0A h1A; first | exact absurd h0A (by decide) | exact absurd h1A (by decide))
      have h3_mem_A_or_E : ∀ (i3 : ι), 3 ∈ S i3 → ∀ J ∈ 𝒥, i3 ∈ J → iA ∈ J ∨ iE ∈ J := fun i3 h3i3 J hJ hi3J => by
        by_contra hno; push Not at hno
        have h3J : 3 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩
        have h6notJ : 6 ∉ J.biUnion S := fun h6J => by
          rcases Finset.mem_biUnion.mp h6J with ⟨j, hjJ, h6j⟩
          exact hno.2 ((hblk_uniq h6iE h6j) ▸ hjJ)
        have h3o : 3 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
          mem_openIdx_iff.mpr ⟨h3J, Or.inr ⟨6, Finset.mem_sdiff.mpr ⟨h6P, h6notJ⟩, by decide⟩⟩
        have hinv := hJ_inv J hJ; unfold Inv10 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
        have h3A : 3 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)) :=
          G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h3o
        rcases hinv with h1 | ⟨_, _, _, _, h30, _⟩ | hE
        · rw [h1] at h3o; exact Finset.notMem_empty _ h3o
        · have h0J : 0 ∈ J.biUnion S := G7_L10_conf.ancIn_subset _ _ (h30 h3A)
          rcases Finset.mem_biUnion.mp h0J with ⟨j, hjJ, h0j⟩
          exact hno.1 ((hblk_uniq h0iA h0j) ▸ hjJ)
        · have h6J : 6 ∈ J.biUnion S := by
            have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              exact hsub (by rw [hA]; decide)
          exact h6notJ h6J
      have h4_mem_A_or_E : ∀ (i4 : ι), 4 ∈ S i4 → ∀ J ∈ 𝒥, i4 ∈ J → iA ∈ J ∨ iE ∈ J := fun i4 h4i4 J hJ hi4J => by
        by_contra hno; push Not at hno
        have h4J : 4 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i4, hi4J, h4i4⟩
        have h6notJ : 6 ∉ J.biUnion S := fun h6J => by
          rcases Finset.mem_biUnion.mp h6J with ⟨j, hjJ, h6j⟩
          exact hno.2 ((hblk_uniq h6iE h6j) ▸ hjJ)
        have h4o : 4 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
          mem_openIdx_iff.mpr ⟨h4J, Or.inr ⟨6, Finset.mem_sdiff.mpr ⟨h6P, h6notJ⟩, by decide⟩⟩
        have hinv := hJ_inv J hJ; unfold Inv10 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
        have h4A : 4 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)) :=
          G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h4o
        rcases hinv with h1 | ⟨_, _, _, _, _, h41, _⟩ | hE
        · rw [h1] at h4o; exact Finset.notMem_empty _ h4o
        · have h1J : 1 ∈ J.biUnion S := G7_L10_conf.ancIn_subset _ _ (h41 h4A)
          rcases Finset.mem_biUnion.mp h1J with ⟨j, hjJ, h1j⟩
          exact hno.1 ((hblk_uniq h1i1 h1j) ▸ hjJ)
        · have h6J : 6 ∈ J.biUnion S := by
            have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              exact hsub (by rw [hA]; decide)
          exact h6notJ h6J
      by_cases h3P : 3 ∈ P
      · obtain ⟨i3, h3i3⟩ := hblk 3 h3P
        by_cases h4P : 4 ∈ P
        · obtain ⟨i4, h4i4⟩ := hblk 4 h4P
          refine not_flipPath_of_split_inv iA iE i3 i4 ?_ ?_ (h3_mem_A_or_E i3 h3i3) (h4_mem_A_or_E i4 h4i4) hr
          · intro J hJ hiAJ
            have h3J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨iA, hiAJ, h0iA⟩) h3P (by decide)
            have h4J := hlock hJ (Or.inr (Or.inl rfl)) (Finset.mem_biUnion.mpr ⟨iA, hiAJ, h1i1⟩) h4P (by decide)
            rcases Finset.mem_biUnion.mp h3J with ⟨j3, hj3, h3j3⟩
            rcases Finset.mem_biUnion.mp h4J with ⟨j4, hj4, h4j4⟩
            exact ⟨(hblk_uniq h3i3 h3j3) ▸ hj3, (hblk_uniq h4i4 h4j4) ▸ hj4, h01_not_iE J hJ hiAJ⟩
          · intro J hJ hiEJ
            refine ⟨fun hiAJ => h01_not_iE J hJ hiAJ hiEJ, ?_⟩
            have hE := hJ_E10 J hJ hiEJ
            have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
            have h34J : 3 ∈ J.biUnion S ∨ 4 ∈ J.biUnion S := by
              simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
              rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
              · exact Or.inl (hsub (by rw [hA]; decide))
              · exact Or.inl (hsub (by rw [hA]; decide))
              · exact Or.inl (hsub (by rw [hA]; decide))
              · exact Or.inr (hsub (by rw [hA]; decide))
              · exact Or.inl (hsub (by rw [hA]; decide))
              · exact Or.inl (hsub (by rw [hA]; decide))
              · exact Or.inl (hsub (by rw [hA]; decide))
            rcases h34J with h3J | h4J
            · rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩
              exact Or.inl ((hblk_uniq h3i3 h3j) ▸ hj)
            · rcases Finset.mem_biUnion.mp h4J with ⟨j, hj, h4j⟩
              exact Or.inr ((hblk_uniq h4i4 h4j) ▸ hj)
        · refine not_flipPath_of_split_inv iA iE i3 i3 ?_ ?_ (h3_mem_A_or_E i3 h3i3) (h3_mem_A_or_E i3 h3i3) hr
          · intro J hJ hiAJ
            have h3J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨iA, hiAJ, h0iA⟩) h3P (by decide)
            rcases Finset.mem_biUnion.mp h3J with ⟨j3, hj3, h3j3⟩
            exact ⟨(hblk_uniq h3i3 h3j3) ▸ hj3, (hblk_uniq h3i3 h3j3) ▸ hj3, h01_not_iE J hJ hiAJ⟩
          · intro J hJ hiEJ
            refine ⟨fun hiAJ => h01_not_iE J hJ hiAJ hiEJ, ?_⟩
            have hE := hJ_E10 J hJ hiEJ
            have hsub := (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)))
            have h3J : 3 ∈ J.biUnion S := by
              simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
              rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
              · exact False.elim (h4P (hJ_sub J (hsub (by rw [hA]; decide))))
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
            rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩
            exact Or.inl ((hblk_uniq h3i3 h3j) ▸ hj)
      · have h4P : 4 ∈ P := by
          rcases h3_or_4_P0 with h3P0 | h4P0
          · exact False.elim (h3P (G7_L10_conf.ancIn_subset _ _ h3P0))
          · exact G7_L10_conf.ancIn_subset _ _ h4P0
        obtain ⟨i4, h4i4⟩ := hblk 4 h4P
        refine not_flipPath_of_split_inv iA iE i4 i4 ?_ ?_ (h4_mem_A_or_E i4 h4i4) (h4_mem_A_or_E i4 h4i4) hr
        · intro J hJ hiAJ
          have h4J := hlock hJ (Or.inr (Or.inl rfl)) (Finset.mem_biUnion.mpr ⟨iA, hiAJ, h1i1⟩) h4P (by decide)
          rcases Finset.mem_biUnion.mp h4J with ⟨j4, hj4, h4j4⟩
          exact ⟨(hblk_uniq h4i4 h4j4) ▸ hj4, (hblk_uniq h4i4 h4j4) ▸ hj4, h01_not_iE J hJ hiAJ⟩
        · intro J hJ hiEJ
          refine ⟨fun hiAJ => h01_not_iE J hJ hiAJ hiEJ, ?_⟩
          have hE := hJ_E10 J hJ hiEJ
          have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
          have h4J : 4 ∈ J.biUnion S := by
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · exact False.elim (h3P (hJ_sub J (hsub (by rw [hA]; decide))))
            · exact hsub (by rw [hA]; decide)
            · exact hsub (by rw [hA]; decide)
            · exact hsub (by rw [hA]; decide)
            · exact hsub (by rw [hA]; decide)
            · exact hsub (by rw [hA]; decide)
            · exact hsub (by rw [hA]; decide)
          rcases Finset.mem_biUnion.mp h4J with ⟨j, hj, h4j⟩
          exact Or.inl ((hblk_uniq h4i4 h4j) ▸ hj)
    have h2nP0 : 2 ∉ P₀ := fun h2 => hnot01 (h2_imp_01 h2)
    have h5_imp_4 : 5 ∈ P₀ → 4 ∈ P₀ := fun h5P0 => by
      obtain ⟨i5, h5i5⟩ := hblk 5 (G7_L10_conf.ancIn_subset _ _ h5P0)
      obtain ⟨J, hJ, hi5J⟩ := exists_mem_of_flipPath10 hr i5
      have h6J := hlock hJ (Or.inr (Or.inr rfl)) (Finset.mem_biUnion.mpr ⟨i5, hi5J, h5i5⟩) h6P (by decide)
      rcases Finset.mem_biUnion.mp h6J with ⟨jE, hjEJ, h6j⟩
      have hiEJ : iE ∈ J := (hblk_uniq h6iE h6j) ▸ hjEJ
      have hE := hJ_E10 J hJ hiEJ
      have h5A := hJ_anc h5P0 (Finset.mem_biUnion.mpr ⟨i5, hi5J, h5i5⟩)
      rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h5A
      have h4J : 4 ∈ J.biUnion S := by
        have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · exact hsub (by rw [hA]; decide)
        · exact hsub (by rw [hA]; decide)
        · exact hsub (by rw [hA]; decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
      exact G7_L10_conf.ancIn_closed (hJ_sub J h4J) h6P0 (by decide)
    -- Kill (3 ∈ P₀ ∧ 5 ∈ P₀ ∧ 0 ∉ P₀) via InvHG_mutex!
    have hnot35n0 : ¬ (3 ∈ P₀ ∧ 5 ∈ P₀ ∧ 0 ∉ P₀) := by
      rintro ⟨h3P0, h5P0, h0nP0⟩
      have h0nP : 0 ∉ P := fun h0P => h0nP0 (G7_L10_conf.ancIn_closed h0P h3P0 (by decide))
      obtain ⟨i3, h3i3⟩ := hblk 3 (G7_L10_conf.ancIn_subset _ _ h3P0)
      obtain ⟨i5, h5i5⟩ := hblk 5 (G7_L10_conf.ancIn_subset _ _ h5P0)
      refine not_flipPath_of_mutex_inv i3 i5 iE ?_ ?_ ?_ hr
      · intro J hJ hi3J
        have hiEJ : iE ∈ J := by
          by_contra hiEn
          have h6notJ : 6 ∉ J.biUnion S := fun h6J => by
            rcases Finset.mem_biUnion.mp h6J with ⟨j, hj, h6j⟩; exact hiEn ((hblk_uniq h6iE h6j) ▸ hj)
          have h3o : 3 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
            mem_openIdx_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩,
              Or.inr ⟨6, Finset.mem_sdiff.mpr ⟨h6P, h6notJ⟩, by decide⟩⟩
          have hinv := hJ_inv J hJ; unfold Inv10 at hinv
          rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
          have h3A : 3 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)) :=
            G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h3o
          rcases hinv with h1 | ⟨_, _, _, _, h30, _⟩ | hE
          · rw [h1] at h3o; exact Finset.notMem_empty _ h3o
          · exact h0nP (hJ_sub J (G7_L10_conf.ancIn_subset _ _ (h30 h3A)))
          · have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              exact h6notJ (hsub (by rw [hA]; decide))
        refine ⟨hiEJ, fun hi5J => ?_⟩
        have hE := hJ_E10 J hJ hiEJ
        have h3A := hJ_anc h3P0 (Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩)
        have h5A := hJ_anc h5P0 (Finset.mem_biUnion.mpr ⟨i5, hi5J, h5i5⟩)
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h3A h5A
        have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h3A; exact absurd h3A (by decide)
        · exact h0nP (hsub (by rw [hA]; decide))
        · exact h0nP (hsub (by rw [hA]; decide))
        · rw [hA] at h5A; exact absurd h5A (by decide)
      · intro J hJ hi5J
        have h6J := hlock hJ (Or.inr (Or.inr rfl)) (Finset.mem_biUnion.mpr ⟨i5, hi5J, h5i5⟩) h6P (by decide)
        rcases Finset.mem_biUnion.mp h6J with ⟨jE, hjEJ, h6j⟩
        have hiEJ : iE ∈ J := (hblk_uniq h6iE h6j) ▸ hjEJ
        refine ⟨hiEJ, fun hi3J => ?_⟩
        have hE := hJ_E10 J hJ hiEJ
        have h3A := hJ_anc h3P0 (Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩)
        have h5A := hJ_anc h5P0 (Finset.mem_biUnion.mpr ⟨i5, hi5J, h5i5⟩)
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h3A h5A
        have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h5A; exact absurd h5A (by decide)
        · rw [hA] at h3A; exact absurd h3A (by decide)
        · exact h0nP (hsub (by rw [hA]; decide))
        · exact h0nP (hsub (by rw [hA]; decide))
        · rw [hA] at h5A; exact absurd h5A (by decide)
      · intro J hJ hiEJ
        have hE := hJ_E10 J hJ hiEJ
        have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
        have h35J : 3 ∈ J.biUnion S ∨ 5 ∈ J.biUnion S := by
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · exact Or.inl (hsub (by rw [hA]; decide))
          · exact Or.inl (hsub (by rw [hA]; decide))
          · exact Or.inl (hsub (by rw [hA]; decide))
          · exact Or.inr (hsub (by rw [hA]; decide))
          · exact Or.inl (hsub (by rw [hA]; decide))
          · exact Or.inl (hsub (by rw [hA]; decide))
          · exact Or.inl (hsub (by rw [hA]; decide))
        rcases h35J with h3J | h5J
        · rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩
          exact Or.inl ((hblk_uniq h3i3 h3j) ▸ hj)
        · rcases Finset.mem_biUnion.mp h5J with ⟨j, hj, h5j⟩
          exact Or.inr ((hblk_uniq h5i5 h5j) ▸ hj)
    -- Kill (0 ∈ P₀ ∧ 5 ∉ P₀) via InvHG_split!
    have hnot0n5 : ¬ (0 ∈ P₀ ∧ 5 ∉ P₀) := by
      rintro ⟨h0P0, h5nP0⟩
      have h5nP : 5 ∉ P := fun h5P => h5nP0 (G7_L10_conf.ancIn_closed h5P h6P0 (by decide))
      have h3P0 : 3 ∈ P₀ := by
        rcases G7_L10_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (hX0_not015.1 (Finset.mem_inter.mp hv).1)
        · have hw23 : w = 2 ∨ w = 3 := g7_dir_from_0 hw.2.2
          rcases hw23 with rfl | rfl
          · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
          · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
      obtain ⟨i0, h0i0⟩ := hblk 0 (G7_L10_conf.ancIn_subset _ _ h0P0)
      obtain ⟨i3, h3i3⟩ := hblk 3 (G7_L10_conf.ancIn_subset _ _ h3P0)
      have h0_not_E : ∀ J ∈ 𝒥, i0 ∈ J → iE ∉ J := fun J hJ hi0J hiEJ => by
        have hE := hJ_E10 J hJ hiEJ
        have h0A := hJ_anc h0P0 (Finset.mem_biUnion.mpr ⟨i0, hi0J, h0i0⟩)
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h0A
        have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · rw [hA] at h0A; exact absurd h0A (by decide)
        · rw [hA] at h0A; exact absurd h0A (by decide)
        · rw [hA] at h0A; exact absurd h0A (by decide)
        · rw [hA] at h0A; exact absurd h0A (by decide)
        · exact h5nP (hsub (by rw [hA]; decide))
        · exact h5nP (hsub (by rw [hA]; decide))
        · rw [hA] at h0A; exact absurd h0A (by decide)
      have h3_AE : ∀ J ∈ 𝒥, i3 ∈ J → i0 ∈ J ∨ iE ∈ J := fun J hJ hi3J => by
        by_contra hno; push Not at hno
        have h6notJ : 6 ∉ J.biUnion S := fun h6J => by
          rcases Finset.mem_biUnion.mp h6J with ⟨j, hj, h6j⟩; exact hno.2 ((hblk_uniq h6iE h6j) ▸ hj)
        have h3o : 3 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
          mem_openIdx_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩,
            Or.inr ⟨6, Finset.mem_sdiff.mpr ⟨h6P, h6notJ⟩, by decide⟩⟩
        have hinv := hJ_inv J hJ; unfold Inv10 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
        have h3A : 3 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)) :=
          G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h3o
        rcases hinv with h1 | ⟨_, _, _, _, h30, _⟩ | hE
        · rw [h1] at h3o; exact Finset.notMem_empty _ h3o
        · rcases Finset.mem_biUnion.mp (G7_L10_conf.ancIn_subset _ _ (h30 h3A)) with ⟨j, hj, h0j⟩
          exact hno.1 ((hblk_uniq h0i0 h0j) ▸ hj)
        · have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
            exact h6notJ (hsub (by rw [hA]; decide))
      refine not_flipPath_of_split_inv i0 iE i3 i3 ?_ ?_ h3_AE h3_AE hr
      · intro J hJ hi0J
        have h3J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨i0, hi0J, h0i0⟩)
          (G7_L10_conf.ancIn_subset _ _ h3P0) (by decide)
        rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩
        exact ⟨(hblk_uniq h3i3 h3j) ▸ hj, (hblk_uniq h3i3 h3j) ▸ hj, h0_not_E J hJ hi0J⟩
      · intro J hJ hiEJ
        refine ⟨fun hi0J => h0_not_E J hJ hi0J hiEJ, ?_⟩
        have hE := hJ_E10 J hJ hiEJ
        have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
        have h3J : 3 ∈ J.biUnion S := by
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact False.elim (h5nP (hJ_sub J (hsub (by rw [hA]; decide))))
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
        rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩
        exact Or.inl ((hblk_uniq h3i3 h3j) ▸ hj)
    -- Kill (1 ∈ P₀ ∧ 5 ∈ P₀) via InvHG_split (since 3 ∉ P₀ follows from hnot35n0 + hnot01)!
    have hnot15 : ¬ (1 ∈ P₀ ∧ 5 ∈ P₀) := by
      rintro ⟨h1P0, h5P0⟩
      have h0nP0 : 0 ∉ P₀ := fun h0 => hnot01 ⟨h0, h1P0⟩
      have h3nP0 : 3 ∉ P₀ := fun h3 => hnot35n0 ⟨h3, h5P0, h0nP0⟩
      have h3nP : 3 ∉ P := fun h3P => h3nP0 (G7_L10_conf.ancIn_closed h3P h6P0 (by decide))
      have h4P0 : 4 ∈ P₀ := h5_imp_4 h5P0
      obtain ⟨i1, h1i1⟩ := hblk 1 (G7_L10_conf.ancIn_subset _ _ h1P0)
      obtain ⟨i4, h4i4⟩ := hblk 4 (G7_L10_conf.ancIn_subset _ _ h4P0)
      have h1_not_E : ∀ J ∈ 𝒥, i1 ∈ J → iE ∉ J := fun J hJ hi1J hiEJ => by
        have hE := hJ_E10 J hJ hiEJ
        have h1A := hJ_anc h1P0 (Finset.mem_biUnion.mpr ⟨i1, hi1J, h1i1⟩)
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at h1A
        have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · rw [hA] at h1A; exact absurd h1A (by decide)
        · rw [hA] at h1A; exact absurd h1A (by decide)
        · exact h3nP (hsub (by rw [hA]; decide))
        · rw [hA] at h1A; exact absurd h1A (by decide)
        · rw [hA] at h1A; exact absurd h1A (by decide)
        · rw [hA] at h1A; exact absurd h1A (by decide)
        · exact h3nP (hsub (by rw [hA]; decide))
      have h4_AE : ∀ J ∈ 𝒥, i4 ∈ J → i1 ∈ J ∨ iE ∈ J := fun J hJ hi4J => by
        by_contra hno; push Not at hno
        have h6notJ : 6 ∉ J.biUnion S := fun h6J => by
          rcases Finset.mem_biUnion.mp h6J with ⟨j, hj, h6j⟩; exact hno.2 ((hblk_uniq h6iE h6j) ▸ hj)
        have h4o : 4 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
          mem_openIdx_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i4, hi4J, h4i4⟩,
            Or.inr ⟨6, Finset.mem_sdiff.mpr ⟨h6P, h6notJ⟩, by decide⟩⟩
        have hinv := hJ_inv J hJ; unfold Inv10 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
        have h4A : 4 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S)) :=
          G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h4o
        rcases hinv with h1 | ⟨_, _, _, _, _, h41, _⟩ | hE
        · rw [h1] at h4o; exact Finset.notMem_empty _ h4o
        · rcases Finset.mem_biUnion.mp (G7_L10_conf.ancIn_subset _ _ (h41 h4A)) with ⟨j, hj, h1j⟩
          exact hno.1 ((hblk_uniq h1i1 h1j) ▸ hj)
        · have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
            exact h6notJ (hsub (by rw [hA]; decide))
      refine not_flipPath_of_split_inv i1 iE i4 i4 ?_ ?_ h4_AE h4_AE hr
      · intro J hJ hi1J
        have h4J := hlock hJ (Or.inr (Or.inl rfl)) (Finset.mem_biUnion.mpr ⟨i1, hi1J, h1i1⟩)
          (G7_L10_conf.ancIn_subset _ _ h4P0) (by decide)
        rcases Finset.mem_biUnion.mp h4J with ⟨j, hj, h4j⟩
        exact ⟨(hblk_uniq h4i4 h4j) ▸ hj, (hblk_uniq h4i4 h4j) ▸ hj, h1_not_E J hJ hi1J⟩
      · intro J hJ hiEJ
        refine ⟨fun hi1J => h1_not_E J hJ hi1J hiEJ, ?_⟩
        have hE := hJ_E10 J hJ hiEJ
        have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
        have h4J : 4 ∈ J.biUnion S := by
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · exact False.elim (h3nP (hJ_sub J (hsub (by rw [hA]; decide))))
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
        rcases Finset.mem_biUnion.mp h4J with ⟨j, hj, h4j⟩
        exact Or.inl ((hblk_uniq h4i4 h4j) ▸ hj)
    -- Helper: 3 ∈ X₀ → 0 ∈ P₀, and 4 ∈ X₀ → 1 ∈ P₀
    have h3X_imp_0 : 3 ∈ X₀ → 0 ∈ P₀ := fun h3X0 => by
      obtain ⟨i3, h3i3⟩ := hblk 3 (Finset.mem_inter.mp h3X0).2
      obtain ⟨J, hJ, hi3J⟩ := exists_mem_of_flipPath10 hr i3
      have h3o : 3 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
        mem_openIdx_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩, Or.inl (Finset.mem_inter.mp h3X0).1⟩
      have hinv := hJ_inv J hJ; unfold Inv10 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
      have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
      have h0P : 0 ∈ P := by
        rcases hinv with h1 | ⟨_, _, _, _, h30, _⟩ | hE
        · rw [h1] at h3o; exact False.elim (Finset.notMem_empty _ h3o)
        · exact hsub (h30 (G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h3o))
        · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨_, hA⟩ | ⟨hX, _⟩
          · rw [hX] at h3o; exact absurd h3o (by decide)
          · rw [hX] at h3o; exact absurd h3o (by decide)
          · rw [hX] at h3o; exact absurd h3o (by decide)
          · rw [hX] at h3o; exact absurd h3o (by decide)
          · rw [hX] at h3o; exact absurd h3o (by decide)
          · exact hsub (by rw [hA]; decide)
          · rw [hX] at h3o; exact absurd h3o (by decide)
      exact G7_L10_conf.ancIn_closed h0P (G7_L10_conf.subset_ancIn Finset.inter_subset_right h3X0) (by decide)
    have h4X_imp_1 : 4 ∈ X₀ → 1 ∈ P₀ := fun h4X0 => by
      obtain ⟨i4, h4i4⟩ := hblk 4 (Finset.mem_inter.mp h4X0).2
      obtain ⟨J, hJ, hi4J⟩ := exists_mem_of_flipPath10 hr i4
      have h4o : 4 ∈ openIdx G7_L10_conf X P (J.biUnion S) :=
        mem_openIdx_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i4, hi4J, h4i4⟩, Or.inl (Finset.mem_inter.mp h4X0).1⟩
      have hinv := hJ_inv J hJ; unfold Inv10 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx_sub_self X P (J.biUnion S))] at hinv
      have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))) (hJ_sub J)
      have h1P : 1 ∈ P := by
        rcases hinv with h1 | ⟨_, _, _, _, _, h41, _⟩ | hE
        · rw [h1] at h4o; exact False.elim (Finset.notMem_empty _ h4o)
        · exact hsub (h41 (G7_L10_conf.subset_ancIn (openIdx_sub_self X P (J.biUnion S)) h4o))
        · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨_, hA⟩
          · rw [hX] at h4o; exact absurd h4o (by decide)
          · rw [hX] at h4o; exact absurd h4o (by decide)
          · rw [hX] at h4o; exact absurd h4o (by decide)
          · rw [hX] at h4o; exact absurd h4o (by decide)
          · rw [hX] at h4o; exact absurd h4o (by decide)
          · rw [hX] at h4o; exact absurd h4o (by decide)
          · exact hsub (by rw [hA]; decide)
      exact G7_L10_conf.ancIn_closed h1P (G7_L10_conf.subset_ancIn Finset.inter_subset_right h4X0) (by decide)
    -- Also 0 ∈ P₀ → 3 ∈ P₀ (since 2 ∉ P₀, 0 ∉ X₀), and 1 ∈ P₀ → 4 ∈ P₀
    have h0_imp_3 : 0 ∈ P₀ → 3 ∈ P₀ := fun h0P0 => by
      rcases G7_L10_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hX0_not015.1 (Finset.mem_inter.mp hv).1)
      · have hw23 : w = 2 ∨ w = 3 := g7_dir_from_0 hw.2.2
        rcases hw23 with rfl | rfl
        · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
    have h1_imp_4 : 1 ∈ P₀ → 4 ∈ P₀ := fun h1P0 => by
      rcases G7_L10_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hX0_not015.2.1 (Finset.mem_inter.mp hv).1)
      · have hw24 : w = 2 ∨ w = 4 := g7_dir_from_1 hw.2.2
        rcases hw24 with rfl | rfl
        · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
    -- And if 5 ∉ P₀, then 3 ∈ P₀ (since iE ∈ J forces 3 ∈ P₀_J when 5 ∉ P₀)!
    have hn5_imp_3 : 5 ∉ P₀ → 3 ∈ P₀ := fun h5nP0 => by
      have h5nP : 5 ∉ P := fun h5P => h5nP0 (G7_L10_conf.ancIn_closed h5P h6P0 (by decide))
      obtain ⟨J, hJ, hiEJ⟩ := exists_mem_of_flipPath10 hr iE
      have hE := hJ_E10 J hJ hiEJ
      have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S))
      have h3J : 3 ∈ J.biUnion S := by
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · exact hsub (by rw [hA]; decide)
        · exact hsub (by rw [hA]; decide)
        · exact hsub (by rw [hA]; decide)
        · exact False.elim (h5nP (hJ_sub J (hsub (by rw [hA]; decide))))
        · exact hsub (by rw [hA]; decide)
        · exact hsub (by rw [hA]; decide)
        · exact hsub (by rw [hA]; decide)
      exact G7_L10_conf.ancIn_closed (hJ_sub J h3J) h6P0 (by decide)
    -- Every remaining (X₀, P₀) lies in E10_pairs!
    have hX0_sub_P0 : X₀ ⊆ P₀ := G7_L10_conf.subset_ancIn Finset.inter_subset_right
    unfold Inv10; right; right
    change (X₀, P₀) ∈ E10_pairs
    -- Case split on the 4 remaining booleans (0 ∈ P₀, 1 ∈ P₀, 3 ∈ P₀, 4 ∈ P₀, 5 ∈ P₀) and (3 ∈ X₀, 4 ∈ X₀)
    have h2nX0 : 2 ∉ X₀ := fun h => h2nP0 (hX0_sub_P0 h)
    have hmemP0 : ∀ v : Fin 7, v ∈ P₀ ↔
        (v = 0 ∧ 0 ∈ P₀) ∨ (v = 1 ∧ 1 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨
        (v = 4 ∧ 4 ∈ P₀) ∨ (v = 5 ∧ 5 ∈ P₀) ∨ v = 6 := fun v => by
      fin_cases v <;> simp [h2nP0, h6P0]
    have hmemX0 : ∀ v : Fin 7, v ∈ X₀ ↔ (v = 3 ∧ 3 ∈ X₀) ∨ (v = 4 ∧ 4 ∈ X₀) ∨ v = 6 := fun v => by
      fin_cases v <;> simp [hX0_not015.1, hX0_not015.2.1, hX0_not015.2.2, h2nX0, h6X0]
    by_cases h5 : 5 ∈ P₀
    · have h4 : 4 ∈ P₀ := h5_imp_4 h5
      have h1 : 1 ∉ P₀ := fun h => hnot15 ⟨h, h5⟩
      have h4X : 4 ∉ X₀ := fun h => h1 (h4X_imp_1 h)
      by_cases h3 : 3 ∈ P₀
      · have h0 : 0 ∈ P₀ := by by_contra hn; exact hnot35n0 ⟨h3, h5, hn⟩
        have hP0eq : P₀ = {0, 3, 4, 5, 6} := by
          ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
        by_cases h3X : 3 ∈ X₀
        · have hX0eq : X₀ = {3, 6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
          rw [hX0eq, hP0eq]; decide
        · have hX0eq : X₀ = {6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
          rw [hX0eq, hP0eq]; decide
      · have h0 : 0 ∉ P₀ := fun h => h3 (h0_imp_3 h)
        have h3X : 3 ∉ X₀ := fun h => h3 (hX0_sub_P0 h)
        have hP0eq : P₀ = {4, 5, 6} := by
          ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
        have hX0eq : X₀ = {6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
        rw [hX0eq, hP0eq]; decide
    · have h3 : 3 ∈ P₀ := hn5_imp_3 h5
      have h0 : 0 ∉ P₀ := fun h => hnot0n5 ⟨h, h5⟩
      have h3X : 3 ∉ X₀ := fun h => h0 (h3X_imp_0 h)
      by_cases h4 : 4 ∈ P₀
      · by_cases h1 : 1 ∈ P₀
        · have hP0eq : P₀ = {1, 3, 4, 6} := by
            ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
          by_cases h4X : 4 ∈ X₀
          · have hX0eq : X₀ = {4, 6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
          · have hX0eq : X₀ = {6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
        · have h4X : 4 ∉ X₀ := fun h => h1 (h4X_imp_1 h)
          have hP0eq : P₀ = {3, 4, 6} := by
            ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
          have hX0eq : X₀ = {6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
          rw [hX0eq, hP0eq]; decide
      · have h1 : 1 ∉ P₀ := fun h => h4 (h1_imp_4 h)
        have h4X : 4 ∉ X₀ := fun h => h4 (hX0_sub_P0 h)
        have hP0eq : P₀ = {3, 6} := by
          ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
        have hX0eq : X₀ = {6} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
        rw [hX0eq, hP0eq]; decide
  · -- Case 1: 6 ∉ P₀ → Clause 2!
    have h6nX0 : 6 ∉ X₀ := fun h => h6P0 (g7_mem_ancIn_6_iff.mpr h)
    have h5nP0 : 5 ∉ P₀ := fun h5 => (g7_mem_ancIn_5_imp h5).elim hX0_not015.2.2 h6nX0
    have hJ_cl2 : ∀ J ∈ 𝒥, ∀ v ∈ P₀, v ∈ J.biUnion S →
        (3 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S) →
          0 ∈ J.biUnion S) ∧
        (4 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S) →
          1 ∈ J.biUnion S) ∧
        (2 ∈ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S) →
          0 ∈ J.biUnion S ∧ 1 ∈ J.biUnion S) := by
      intro J hJ v hvP0 hvJ
      have h6nJ : 6 ∉ G7_L10_conf.ancIn (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S) :=
        fun h => h6nX0 ((h6_in_J (J := J)).mp h).1
      have hinv := hJ_inv J hJ; unfold Inv10 at hinv
      have hsub := G7_L10_conf.ancIn_subset (J.biUnion S) (openIdx G7_L10_conf X P (J.biUnion S) ∩ J.biUnion S)
      rcases hinv with h1 | ⟨_, _, _, _, h30, h41, h201, _⟩ | hE
      · rw [h1] at *; simp [g7_ancIn_empty]
      · exact ⟨fun h3 => hsub (h30 h3), fun h4 => hsub (h41 h4), fun h2 => ⟨hsub (h201 h2).1, hsub (h201 h2).2⟩⟩
      · exfalso
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
          exact h6nJ (by rw [hA]; decide)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      obtain ⟨i3, h3i3⟩ := hblk 3 (G7_L10_conf.ancIn_subset _ _ h3)
      obtain ⟨J, hJ, hi3J⟩ := exists_mem_of_flipPath10 hr i3
      have h3J : 3 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩
      have h0J := (hJ_cl2 J hJ 3 h3 h3J).1 (hJ_anc h3 h3J)
      exact G7_L10_conf.ancIn_closed (hJ_sub J h0J) h3 (by decide)
    have h41 : 4 ∈ P₀ → 1 ∈ P₀ := fun h4 => by
      obtain ⟨i4, h4i4⟩ := hblk 4 (G7_L10_conf.ancIn_subset _ _ h4)
      obtain ⟨J, hJ, hi4J⟩ := exists_mem_of_flipPath10 hr i4
      have h4J : 4 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i4, hi4J, h4i4⟩
      have h1J := (hJ_cl2 J hJ 4 h4 h4J).2.1 (hJ_anc h4 h4J)
      exact G7_L10_conf.ancIn_closed (hJ_sub J h1J) h4 (by decide)
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      obtain ⟨i2, h2i2⟩ := hblk 2 (G7_L10_conf.ancIn_subset _ _ h2)
      obtain ⟨J, hJ, hi2J⟩ := exists_mem_of_flipPath10 hr i2
      have h2J : 2 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨i2, hi2J, h2i2⟩
      have ⟨h0J, h1J⟩ := (hJ_cl2 J hJ 2 h2 h2J).2.2 (hJ_anc h2 h2J)
      exact ⟨G7_L10_conf.ancIn_closed (hJ_sub J h0J) h2 (by decide),
             G7_L10_conf.ancIn_closed (hJ_sub J h1J) h2 (by decide)⟩
    have h01 : 0 ∈ P₀ ∨ 1 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      have hxA : x ∈ P₀ := G7_L10_conf.subset_ancIn Finset.inter_subset_right hx
      fin_cases x
      · exact False.elim (hX0_not015.1 hx)
      · exact False.elim (hX0_not015.2.1 hx)
      · exact Or.inl (h201 hxA).1
      · exact Or.inl (h30 hxA)
      · exact Or.inr (h41 hxA)
      · exact False.elim (h5nP0 hxA)
      · exact False.elim (h6P0 hxA)
    right; left
    exact ⟨h6P0, h5nP0, hX0_not015.1, hX0_not015.2.1, h30, h41, h201, h01⟩

/-- **`r3` is a 12-line corollary of `inv10_hg` on `Fin 3` (`𝒥 = {{0, 1}, {1}, {1, 2}}`)!** -/
private lemma inv10_r3 {A Mid L X : Finset (Fin 7)}
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G7_L10_conf A Mid) (lAL : NoCrossLatent G7_L10_conf A L)
    (lML : NoCrossLatent G7_L10_conf Mid L)
    (h1 : Inv10 (openIdx G7_L10_conf X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid))
    (h2 : Inv10 (openIdx G7_L10_conf X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L))
    (h3 : Inv10 (openIdx G7_L10_conf X (A ∪ Mid ∪ L) Mid) Mid) :
    Inv10 X (A ∪ Mid ∪ L) := by
  let S : Fin 3 → Finset (Fin 7) := fun i => match i with | 0 => A | 1 => Mid | 2 => L
  have hU : Finset.univ.biUnion S = A ∪ Mid ∪ L := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have hP : BlockPartition G7_L10_conf S :=
    ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [S, Disjoint.symm],
     fun i j hij u ⟨ha, hb⟩ => by
       fin_cases i <;> fin_cases j
       · exact hij rfl
       · exact lAM u ⟨ha, hb⟩
       · exact lAL u ⟨ha, hb⟩
       · exact lAM u ⟨hb, ha⟩
       · exact hij rfl
       · exact lML u ⟨ha, hb⟩
       · exact lAL u ⟨hb, ha⟩
       · exact lML u ⟨hb, ha⟩
       · exact hij rfl⟩
  let 𝒥 : Finset (Finset (Fin 3)) := {{0, 1}, {1}, {1, 2}}
  have hJ : ∀ J ∈ 𝒥, Inv10 (openIdx G7_L10_conf X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) := by
    intro J hJ; rw [hU]
    simp only [𝒥, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl
    · have : ({0, 1} : Finset (Fin 3)).biUnion S = A ∪ Mid := by ext v; simp [S]
      rwa [this]
    · have : ({1} : Finset (Fin 3)).biUnion S = Mid := by ext v; simp [S]
      rwa [this]
    · have : ({1, 2} : Finset (Fin 3)).biUnion S = Mid ∪ L := by ext v; simp [S]
      rwa [this]
  have hpath : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) := by
    let st1 : Fin 3 → Bool := fun i => match i with | 0 => true | 1 => true | 2 => false
    let st2 : Fin 3 → Bool := fun i => match i with | 0 => true | 1 => false | 2 => false
    have s1 : FlipStep (· ∈ 𝒥) (fun _ => false) st1 :=
      ⟨{0, 1}, false, by decide, fun i _ => rfl, by funext i; fin_cases i <;> decide⟩
    have s2 : FlipStep (· ∈ 𝒥) st1 st2 :=
      ⟨{1}, true, by decide, fun i hi => by fin_cases i <;> simp_all [st1], by funext i; fin_cases i <;> decide⟩
    have s3 : FlipStep (· ∈ 𝒥) st2 (fun _ => true) :=
      ⟨{1, 2}, false, by decide, fun i hi => by fin_cases i <;> simp_all [st2], by funext i; fin_cases i <;> decide⟩
    exact Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s3))
  rw [← hU]; exact inv10_hg hP hJ hpath

/-! #### 4E. Shared Structural Preservation for BOTH `tnMultiSplitLFS` (L7) & `tnDynBlockOpSwap` (L9) -/

/-- Shared structural theorem: for ANY valid two-anchor decomposition of `(X_T, P_T)` on `G7_L10_conf`,
if `Inv10` holds on `PK` and on every `S ∈ ℱ`, AND `ℱ` is nonempty with NO common wire `i₀`,
then `Inv10 X_T P_T` holds! -/
private lemma inv10_of_blockSwap_core {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset (Fin 7)} {F I : K → Finset (Fin 7)}
    {ℱ : Finset (Finset K)}
    (hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i, Disjoint F_A (F i)) (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hF_FW : ∀ i, Disjoint (F i) F_W)
    (hlFA_F : ∀ i, NoCrossLatent G7_L10_conf F_A (F i))
    (hlFA_FW : NoCrossLatent G7_L10_conf F_A F_W)
    (hlF_F : ∀ i j, i ≠ j → NoCrossLatent G7_L10_conf (F i) (F j))
    (hlF_FW : ∀ i, NoCrossLatent G7_L10_conf (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i)) (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i, I i ⊆ F i ∪ F_W) (hIW_sub_FW : I_W ⊆ F_W)
    (hdep_FA : (F_A ∪ paSet G7_L10_conf F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i, (F i ∪ paSet G7_L10_conf (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_FW : (F_W ∪ paSet G7_L10_conf F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK : Inv10 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (hS : ∀ S ∈ ℱ, Inv10 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hne : ℱ.Nonempty)
    (hno_common : ∀ i₀ : K, ¬ (∀ S ∈ ℱ, i₀ ∈ S)) :
    Inv10 X_T P_T := by
  set PK := F_A ∪ Finset.univ.biUnion F
  set Fall := Finset.univ.biUnion F
  set Iall := Finset.univ.biUnion I
  set M := P_T \ X_T
  have hPK_disj_FW : Disjoint PK F_W :=
    Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hv hvW => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hF_FW i) hvi hvW⟩
  have hPK_noLat_FW : NoCrossLatent G7_L10_conf PK F_W := by
    rintro u ⟨⟨a, ha, hua⟩, b, hb, hub⟩
    rcases Finset.mem_union.mp ha with haA | haF
    · exact hlFA_FW u ⟨⟨a, haA, hua⟩, b, hb, hub⟩
    · rcases Finset.mem_biUnion.mp haF with ⟨i, _, hai⟩
      exact hlF_FW i u ⟨⟨a, hai, hua⟩, b, hb, hub⟩
  have hIA_disj_Iall : Disjoint I_A Iall := Finset.disjoint_right.mpr fun v hv hvA => by
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
  have hPK_sub_P : PK ⊆ P_T := hF_part ▸ Finset.subset_union_left
  have hFW_sub_P : F_W ⊆ P_T := hF_part ▸ Finset.subset_union_right
  have hPS_sub_P : ∀ S : Finset K, S.biUnion F ∪ F_W ⊆ P_T := fun S =>
    Finset.union_subset ((Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S)).trans
      (Finset.subset_union_right.trans hPK_sub_P)) hFW_sub_P
  have hIA_sub_M : I_A ⊆ M := hI_part ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ M := hI_part ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hIW_sub_M : I_W ⊆ M := hI_part ▸ Finset.subset_union_right
  have hXT_not_IA : ∀ v ∈ X_T, v ∉ I_A := fun v hv h => (Finset.mem_sdiff.mp (hIA_sub_M h)).2 hv
  have hXT_not_IS : ∀ S : Finset K, ∀ v ∈ X_T, v ∉ S.biUnion I ∪ I_W := fun S v hv h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩
      exact (Finset.mem_sdiff.mp (hIall_sub_M (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩))).2 hv
    · exact (Finset.mem_sdiff.mp (hIW_sub_M h2)).2 hv
  obtain ⟨S₀, hS₀⟩ := hne
  -- Simplify intersections in hK and hS
  have hK' : Inv10Core (PK \ I_A) (G7_L10_conf.ancIn PK (PK \ I_A)) := by
    simpa [Inv10, Finset.inter_eq_left.mpr Finset.sdiff_subset] using hK
  have hS' : ∀ S ∈ ℱ, Inv10Core ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (G7_L10_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))) := fun S hSm => by
    simpa [Inv10, Finset.inter_eq_left.mpr Finset.sdiff_subset] using hS S hSm
  have hK_not015 := inv10_not_mem_X hK
  rw [Finset.inter_eq_left.mpr Finset.sdiff_subset] at hK_not015
  have hS_not015 : ∀ S ∈ ℱ, 0 ∉ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) ∧
      1 ∉ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) ∧
      5 ∉ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := fun S hSm => by
    have h := inv10_not_mem_X (hS S hSm)
    rwa [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h
  have hXT_not015 : 0 ∉ X_T ∧ 1 ∉ X_T ∧ 5 ∉ X_T := by
    have hmem : ∀ v ∈ X_T, v ∈ PK \ I_A ∨ v ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) := fun v hv => by
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hPKv | hFWv
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hPKv, hXT_not_IA v hv⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hFWv, hXT_not_IS S₀ v hv⟩)
    exact ⟨fun h => (hmem 0 h).elim hK_not015.1 (hS_not015 S₀ hS₀).1,
           fun h => (hmem 1 h).elim hK_not015.2.1 (hS_not015 S₀ hS₀).2.1,
           fun h => (hmem 5 h).elim hK_not015.2.2 (hS_not015 S₀ hS₀).2.2⟩
  -- Key helper 1: if v ∈ F_W ∩ I i₀ and i₀ ∉ S, then v ∈ X_S!
  have hFW_Ii_mem_XS : ∀ {v : Fin 7} {i₀ : K} {S : Finset K},
      v ∈ F_W → v ∈ I i₀ → i₀ ∉ S → v ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := by
    intro v i₀ S hvFW hvIi hiNotS
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvFW, fun hIS => ?_⟩
    rcases Finset.mem_union.mp hIS with hSI | hIW
    · rcases Finset.mem_biUnion.mp hSI with ⟨j, hjS, hvIj⟩
      exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hvIi hvIj
    · exact Finset.disjoint_left.mp (hI_IW i₀) hvIi hIW
  -- Key helper 2: if u ∈ F_W ∩ M and u → w ∈ PK, then ∃ i₀, w ∈ F i₀ ∧ u ∈ I i₀!
  have hFW_edge_PK : ∀ {u w : Fin 7}, u ∈ F_W → u ∈ M → w ∈ PK → G7_L10_conf.dir u w →
      ∃ i₀ : K, w ∈ F i₀ ∧ u ∈ I i₀ := by
    intro u w huFW huM hwPK huw
    rcases Finset.mem_union.mp hwPK with hwFA | hwFall
    · exfalso
      have huIA : u ∈ I_A := hdep_FA (Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (mem_paSet_of_dir hwFA huw), huM⟩)
      exact Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK huIA) huFW
    · rcases Finset.mem_biUnion.mp hwFall with ⟨i₀, _, hwFi⟩
      have huAI := hdep_Fi i₀ (Finset.mem_inter.mpr
        ⟨Finset.mem_union_right _ (mem_paSet_of_dir hwFi huw), huM⟩)
      have huIi : u ∈ I i₀ := (Finset.mem_union.mp huAI).resolve_left fun hIA =>
        Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hIA) huFW
      exact ⟨i₀, hwFi, huIi⟩
  -- Key helper 3: if u ∈ {0, 1, 5} and u ∈ F_W and u → w ∈ PK, contradiction via hno_common!
  have hnot_015_FW_to_PK : ∀ {u w : Fin 7}, (u = 0 ∨ u = 1 ∨ u = 5) →
      u ∈ F_W → w ∈ PK → G7_L10_conf.dir u w → False := by
    intro u w hu3 huFW hwPK huw
    have huM : u ∈ M := Finset.mem_sdiff.mpr ⟨hFW_sub_P huFW, by
      rcases hu3 with rfl | rfl | rfl
      · exact hXT_not015.1
      · exact hXT_not015.2.1
      · exact hXT_not015.2.2⟩
    obtain ⟨i₀, _, huIi⟩ := hFW_edge_PK huFW huM hwPK huw
    apply hno_common i₀; intro S hSm; by_contra hiNotS
    have huXS := hFW_Ii_mem_XS huFW huIi hiNotS
    rcases hu3 with rfl | rfl | rfl
    · exact (hS_not015 S hSm).1 huXS
    · exact (hS_not015 S hSm).2.1 huXS
    · exact (hS_not015 S hSm).2.2 huXS
  -- Key helper 4: if u ∈ PK and u → w ∈ F_W, then u ∈ PK \ I_A!
  have hPK_edge_FW_mem_XK : ∀ {u w : Fin 7}, u ∈ PK → w ∈ F_W → G7_L10_conf.dir u w → u ∈ PK \ I_A := by
    intro u w huPK hwFW huw
    refine Finset.mem_sdiff.mpr ⟨huPK, fun huIA => ?_⟩
    have huM : u ∈ M := hIA_sub_M huIA
    have hmem := hdep_FW (Finset.mem_inter.mpr
      ⟨Finset.mem_union_right _ (mem_paSet_of_dir hwFW huw), huM⟩)
    rcases Finset.mem_union.mp hmem with hIall | hIW
    · exact Finset.disjoint_left.mp hIA_disj_Iall huIA hIall
    · exact Finset.disjoint_left.mp hIA_IW huIA hIW
  -- Key helper 5: for ANY Inv10Core X' (ancIn P' X'), 3 ∈ X' → 0 ∈ P', 4 ∈ X' → 1 ∈ P', 2 ∈ X' → 0, 1 ∈ P'!
  have hInv_parents : ∀ {X' P' : Finset (Fin 7)}, X' ⊆ P' → Inv10Core X' (G7_L10_conf.ancIn P' X') →
      (3 ∈ X' → 0 ∈ P') ∧ (4 ∈ X' → 1 ∈ P') ∧ (2 ∈ X' → 0 ∈ P' ∧ 1 ∈ P') :=
    fun hsub hi => inv10Core_parents hsub hi
  unfold Inv10; rw [Finset.inter_eq_left.mpr hX_sub]
  set P₀ := G7_L10_conf.ancIn P_T X_T
  by_cases hX0 : X_T = ∅
  · exact Or.inl hX0
  by_cases h6P0 : 6 ∈ P₀
  · have h6XT : 6 ∈ X_T := by
      have := g7_mem_ancIn_6_iff (P := P_T) (X := X_T)
      rw [Finset.inter_eq_left.mpr hX_sub] at this; exact this.mp h6P0
    have h6P : 6 ∈ P_T := hX_sub h6XT
    rcases Finset.mem_union.mp (hF_part.symm ▸ h6P) with h6PK | h6FW
    · -- Subcase 2A: 6 ∈ PK
      have h6XK : 6 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨h6PK, hXT_not_IA 6 h6XT⟩
      have hK_E10 : (PK \ I_A, G7_L10_conf.ancIn PK (PK \ I_A)) ∈ E10_pairs := by
        rcases hK' with h1 | ⟨h6n, _⟩ | hE
        · rw [h1] at h6XK; exact False.elim (Finset.notMem_empty _ h6XK)
        · exact False.elim (h6n (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XK))
        · exact hE
      have h5nFW : 5 ∉ F_W := fun h5FW => hnot_015_FW_to_PK (Or.inr (Or.inr rfl)) h5FW h6PK (by decide)
      -- Helper: if u ∈ {3, 4} and u ∈ F_W, then u ∈ P_T, and either u ∈ X_T or u ∈ I i₀ (where 6 ∈ F i₀),
      -- and in both cases 0 ∈ F_W (for u=3) or 1 ∈ F_W (for u=4)!
      have h3FW_imp_0FW : 3 ∈ F_W → 0 ∈ F_W := fun h3FW => by
        by_cases h3XT : 3 ∈ X_T
        · have h3XS : 3 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h3FW, hXT_not_IS S₀ 3 h3XT⟩
          have h0PS := (hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).1 h3XS
          rcases Finset.mem_union.mp h0PS with h0SF | h0FW
          · exfalso
            have h0PK : 0 ∈ PK := Finset.mem_union_right _
              (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) h0SF)
            exact hK_not015.1 (hPK_edge_FW_mem_XK h0PK h3FW (by decide))
          · exact h0FW
        · have h3M : 3 ∈ M := Finset.mem_sdiff.mpr ⟨hFW_sub_P h3FW, h3XT⟩
          obtain ⟨i₀, _, h3Ii⟩ := hFW_edge_PK h3FW h3M h6PK (by decide)
          have hex : ∃ S ∈ ℱ, i₀ ∉ S := by
            by_contra hall; push Not at hall; exact hno_common i₀ hall
          obtain ⟨S, hSm, hiNotS⟩ := hex
          have h3XS := hFW_Ii_mem_XS h3FW h3Ii hiNotS
          have h0PS := (hInv_parents Finset.sdiff_subset (hS' S hSm)).1 h3XS
          rcases Finset.mem_union.mp h0PS with h0SF | h0FW
          · exfalso
            have h0PK : 0 ∈ PK := Finset.mem_union_right _
              (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h0SF)
            exact hK_not015.1 (hPK_edge_FW_mem_XK h0PK h3FW (by decide))
          · exact h0FW
      have h4FW_imp_1FW : 4 ∈ F_W → 1 ∈ F_W := fun h4FW => by
        by_cases h4XT : 4 ∈ X_T
        · have h4XS : 4 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩
          have h1PS := (hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.1 h4XS
          rcases Finset.mem_union.mp h1PS with h1SF | h1FW
          · exfalso
            have h1PK : 1 ∈ PK := Finset.mem_union_right _
              (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) h1SF)
            exact hK_not015.2.1 (hPK_edge_FW_mem_XK h1PK h4FW (by decide))
          · exact h1FW
        · have h4M : 4 ∈ M := Finset.mem_sdiff.mpr ⟨hFW_sub_P h4FW, h4XT⟩
          obtain ⟨i₀, _, h4Ii⟩ := hFW_edge_PK h4FW h4M h6PK (by decide)
          have hex : ∃ S ∈ ℱ, i₀ ∉ S := by
            by_contra hall; push Not at hall; exact hno_common i₀ hall
          obtain ⟨S, hSm, hiNotS⟩ := hex
          have h4XS := hFW_Ii_mem_XS h4FW h4Ii hiNotS
          have h1PS := (hInv_parents Finset.sdiff_subset (hS' S hSm)).2.1 h4XS
          rcases Finset.mem_union.mp h1PS with h1SF | h1FW
          · exfalso
            have h1PK : 1 ∈ PK := Finset.mem_union_right _
              (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h1SF)
            exact hK_not015.2.1 (hPK_edge_FW_mem_XK h1PK h4FW (by decide))
          · exact h1FW
      -- Also 2 ∉ P₀!
      have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
        have h2P : 2 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h2P0
        rcases Finset.mem_union.mp (hF_part.symm ▸ h2P) with h2PK | h2FW
        · -- 2 ∈ PK: if 5 ∈ PK then 2 → 5 → 6 puts 2 ∈ ancIn PK (PK \ I_A), impossible in E10_pairs!
          -- And 5 ∉ F_W, so if 5 ∉ PK then 5 ∉ P_T, hence 2 ∈ P₀ forces 2 ∈ X_T → 2 ∈ PK \ I_A, impossible!
          by_cases h5PK : 5 ∈ PK
          · have h2A : 2 ∈ G7_L10_conf.ancIn PK (PK \ I_A) :=
              G7_L10_conf.ancIn_closed h2PK
                (G7_L10_conf.ancIn_closed h5PK (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XK) (by decide)) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hK_E10
            rcases hK_E10 with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              (rw [hA] at h2A; exact absurd h2A (by decide))
          · have h5nP : 5 ∉ P_T := fun h5P => (Finset.mem_union.mp (hF_part.symm ▸ h5P)).elim h5PK h5nFW
            have h2XT : 2 ∈ X_T := by
              rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact (Finset.mem_inter.mp hv).1
              · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
                exact False.elim (h5nP (hw5 ▸ hw.2.1))
            have h2XK : 2 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 h2XT⟩
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hK_E10
            rcases hK_E10 with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ <;>
              (rw [hX] at h2XK; exact absurd h2XK (by decide))
        · -- 2 ∈ F_W: then 0, 1 ∉ PK (NoCrossLatent)!
          have h01nPK : 0 ∉ PK ∧ 1 ∉ PK :=
            ⟨fun h0PK => (g7_noCrossLatent_A hPK_noLat_FW 0 h0PK (Or.inl rfl) 2 h2FW).2.2 rfl,
             fun h1PK => (g7_noCrossLatent_A hPK_noLat_FW 1 h1PK (Or.inr (Or.inl rfl)) 2 h2FW).2.2 rfl⟩
          -- Either 2 ∈ X_T (→ 0, 1 ∈ F_W) or 5 ∈ PK (2 → 5 → 6, → 2 ∈ I i₀ → ∃ S, 2 ∈ X_S → 0, 1 ∈ F_W)!
          have h01FW : 0 ∈ F_W ∧ 1 ∈ F_W := by
            by_cases h2XT : 2 ∈ X_T
            · have h2XS : 2 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 h2XT⟩
              have ⟨h0PS, h1PS⟩ := (hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.2 h2XS
              exact ⟨(Finset.mem_union.mp h0PS).resolve_left fun h => h01nPK.1 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) h)),
                (Finset.mem_union.mp h1PS).resolve_left fun h => h01nPK.2 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) h))⟩
            · have h5P : 5 ∈ P_T := by
                rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
                rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
                · exact False.elim (h2XT (Finset.mem_inter.mp hv).1)
                · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
                  exact hw5 ▸ hw.2.1
              have h5PK : 5 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ h5P)).resolve_right h5nFW
              obtain ⟨i₀, _, h2Ii⟩ := hFW_edge_PK h2FW (Finset.mem_sdiff.mpr ⟨h2P, h2XT⟩) h5PK (by decide)
              have hex : ∃ S ∈ ℱ, i₀ ∉ S := by by_contra hall; push Not at hall; exact hno_common i₀ hall
              obtain ⟨S, hSm, hiNotS⟩ := hex
              have ⟨h0PS, h1PS⟩ := (hInv_parents Finset.sdiff_subset (hS' S hSm)).2.2 (hFW_Ii_mem_XS h2FW h2Ii hiNotS)
              exact ⟨(Finset.mem_union.mp h0PS).resolve_left fun h => h01nPK.1 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h)),
                (Finset.mem_union.mp h1PS).resolve_left fun h => h01nPK.2 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h))⟩
          -- Since hK_E10 ∈ E10_pairs, 3 ∈ PK ∨ 4 ∈ PK → 0 → 3 ∈ PK or 1 → 4 ∈ PK, killing by hnot_015_FW_to_PK!
          have h34PK : 3 ∈ PK ∨ 4 ∈ PK := by
            have hsub := G7_L10_conf.ancIn_subset PK (PK \ I_A)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hK_E10
            rcases hK_E10 with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · exact Or.inl (hsub (by rw [hA]; decide))
            · exact Or.inl (hsub (by rw [hA]; decide))
            · exact Or.inl (hsub (by rw [hA]; decide))
            · exact Or.inr (hsub (by rw [hA]; decide))
            · exact Or.inl (hsub (by rw [hA]; decide))
            · exact Or.inl (hsub (by rw [hA]; decide))
            · exact Or.inl (hsub (by rw [hA]; decide))
          rcases h34PK with h3PK | h4PK
          · exact hnot_015_FW_to_PK (Or.inl rfl) h01FW.1 h3PK (by decide)
          · exact hnot_015_FW_to_PK (Or.inr (Or.inl rfl)) h01FW.2 h4PK (by decide)
      -- Now match all 7 cases of hK_E10!
      have hK_anc_sub_P0 : G7_L10_conf.ancIn PK (PK \ I_A) ⊆ PK := G7_L10_conf.ancIn_subset _ _
      -- Any v ∈ {3, 4, 5} in PK is in ancIn PK (PK \ I_A) (since v → 6 ∈ PK \ I_A)!
      have h3PK_anc : 3 ∈ PK → 3 ∈ G7_L10_conf.ancIn PK (PK \ I_A) := fun h =>
        G7_L10_conf.ancIn_closed h (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XK) (by decide)
      have h4PK_anc : 4 ∈ PK → 4 ∈ G7_L10_conf.ancIn PK (PK \ I_A) := fun h =>
        G7_L10_conf.ancIn_closed h (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XK) (by decide)
      have h5PK_anc : 5 ∈ PK → 5 ∈ G7_L10_conf.ancIn PK (PK \ I_A) := fun h =>
        G7_L10_conf.ancIn_closed h (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XK) (by decide)
      have h0PK_anc : 0 ∈ PK → 3 ∈ PK → 0 ∈ G7_L10_conf.ancIn PK (PK \ I_A) := fun h0 h3 =>
        G7_L10_conf.ancIn_closed h0 (h3PK_anc h3) (by decide)
      have h1PK_anc : 1 ∈ PK → 4 ∈ PK → 1 ∈ G7_L10_conf.ancIn PK (PK \ I_A) := fun h1 h4 =>
        G7_L10_conf.ancIn_closed h1 (h4PK_anc h4) (by decide)
      have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G7_L10_conf.subset_ancIn hX_sub h)
      have hmemP0 : ∀ v : Fin 7, v ∈ P₀ ↔
          (v = 0 ∧ 0 ∈ P₀) ∨ (v = 1 ∧ 1 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨
          (v = 4 ∧ 4 ∈ P₀) ∨ (v = 5 ∧ 5 ∈ P₀) ∨ v = 6 := fun v => by
        fin_cases v <;> simp [h2nP0, h6P0]
      have hmemXT : ∀ v : Fin 7, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 6 := fun v => by
        fin_cases v <;> simp [hXT_not015.1, hXT_not015.2.1, hXT_not015.2.2, h2nXT, h6XT]
      have h0_imp_3 : 0 ∈ P₀ → 3 ∈ P₀ := fun h0P0 => by
        rcases G7_L10_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (hXT_not015.1 (Finset.mem_inter.mp hv).1)
        · have hw23 : w = 2 ∨ w = 3 := g7_dir_from_0 hw.2.2
          rcases hw23 with rfl | rfl
          · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
          · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
      have h1_imp_4 : 1 ∈ P₀ → 4 ∈ P₀ := fun h1P0 => by
        rcases G7_L10_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (hXT_not015.2.1 (Finset.mem_inter.mp hv).1)
        · have hw24 : w = 2 ∨ w = 4 := g7_dir_from_1 hw.2.2
          rcases hw24 with rfl | rfl
          · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
          · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
      right; right
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hK_E10
      rcases hK_E10 with ⟨hX, hA⟩ | ⟨hX, hA⟩ | ⟨hX, hA⟩ | ⟨hX, hA⟩ | ⟨hX, hA⟩ | ⟨hX, hA⟩ | ⟨hX, hA⟩
      · -- PK: ({6}, {3, 6})
        have h3PK : 3 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h3PK) h6P0 (by decide)
        have h0nP : 0 ∉ P_T := fun h0P => (Finset.mem_union.mp (hF_part.symm ▸ h0P)).elim
          (fun h0PK => absurd (hA ▸ h0PK_anc h0PK h3PK) (by decide))
          (fun h0FW => hnot_015_FW_to_PK (Or.inl rfl) h0FW h3PK (by decide))
        have h5nP : 5 ∉ P_T := fun h5P => (Finset.mem_union.mp (hF_part.symm ▸ h5P)).elim
          (fun h5PK => absurd (hA ▸ h5PK_anc h5PK) (by decide)) h5nFW
        have h0nP0 : 0 ∉ P₀ := fun h => h0nP (G7_L10_conf.ancIn_subset _ _ h)
        have h5nP0 : 5 ∉ P₀ := fun h => h5nP (G7_L10_conf.ancIn_subset _ _ h)
        have h3nXT : 3 ∉ X_T := fun h3XT => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h3XT⟩) (by decide)
        by_cases h4P0 : 4 ∈ P₀
        · have h4FW : 4 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h4P0)).resolve_left
            fun h4PK => absurd (hA ▸ h4PK_anc h4PK) (by decide)
          have h1FW : 1 ∈ F_W := h4FW_imp_1FW h4FW
          have h1P0 : 1 ∈ P₀ := G7_L10_conf.ancIn_closed (hFW_sub_P h1FW) h4P0 (by decide)
          have hP0eq : P₀ = {1, 3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1P0, h3P0, h4P0, h5nP0]
          by_cases h4XT : 4 ∈ X_T
          · have hXTeq : X_T = {4, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4XT]
            rw [hXTeq, hP0eq]; decide
          · have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4XT]
            rw [hXTeq, hP0eq]; decide
        · have h1nP0 : 1 ∉ P₀ := fun h => h4P0 (h1_imp_4 h)
          have h4nXT : 4 ∉ X_T := fun h => h4P0 (G7_L10_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {3, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1nP0, h3P0, h4P0, h5nP0]
          have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
          rw [hXTeq, hP0eq]; decide
      · -- PK: ({6}, {3, 4, 6})
        have h3PK : 3 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h4PK : 4 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h3PK) h6P0 (by decide)
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h4PK) h6P0 (by decide)
        have h0nP0 : 0 ∉ P₀ := fun h0 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h0)).elim
          (fun h0PK => absurd (hA ▸ h0PK_anc h0PK h3PK) (by decide))
          (fun h0FW => hnot_015_FW_to_PK (Or.inl rfl) h0FW h3PK (by decide))
        have h1nP0 : 1 ∉ P₀ := fun h1 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h1)).elim
          (fun h1PK => absurd (hA ▸ h1PK_anc h1PK h4PK) (by decide))
          (fun h1FW => hnot_015_FW_to_PK (Or.inr (Or.inl rfl)) h1FW h4PK (by decide))
        have h5nP0 : 5 ∉ P₀ := fun h5 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h5)).elim
          (fun h5PK => absurd (hA ▸ h5PK_anc h5PK) (by decide)) h5nFW
        have h3nXT : 3 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h⟩) (by decide)
        have h4nXT : 4 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h⟩) (by decide)
        have hP0eq : P₀ = {3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1nP0, h3P0, h4P0, h5nP0]
        have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
        rw [hXTeq, hP0eq]; decide
      · -- PK: ({6}, {1, 3, 4, 6})
        have h1PK : 1 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3PK : 3 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h4PK : 4 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h3PK) h6P0 (by decide)
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h4PK) h6P0 (by decide)
        have h1P0 : 1 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h1PK) h4P0 (by decide)
        have h0nP0 : 0 ∉ P₀ := fun h0 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h0)).elim
          (fun h0PK => absurd (hA ▸ h0PK_anc h0PK h3PK) (by decide))
          (fun h0FW => hnot_015_FW_to_PK (Or.inl rfl) h0FW h3PK (by decide))
        have h5nP0 : 5 ∉ P₀ := fun h5 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h5)).elim
          (fun h5PK => absurd (hA ▸ h5PK_anc h5PK) (by decide)) h5nFW
        have h3nXT : 3 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h⟩) (by decide)
        have h4nXT : 4 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h⟩) (by decide)
        have hP0eq : P₀ = {1, 3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1P0, h3P0, h4P0, h5nP0]
        have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
        rw [hXTeq, hP0eq]; decide
      · -- PK: ({6}, {4, 5, 6})
        have h4PK : 4 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h5PK : 5 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h4PK) h6P0 (by decide)
        have h5P0 : 5 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h5PK) h6P0 (by decide)
        have h1nP0 : 1 ∉ P₀ := fun h1 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h1)).elim
          (fun h1PK => absurd (hA ▸ h1PK_anc h1PK h4PK) (by decide))
          (fun h1FW => hnot_015_FW_to_PK (Or.inr (Or.inl rfl)) h1FW h4PK (by decide))
        have h4nXT : 4 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h⟩) (by decide)
        by_cases h3P0 : 3 ∈ P₀
        · have h3FW : 3 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h3P0)).resolve_left
            fun h3PK => absurd (hA ▸ h3PK_anc h3PK) (by decide)
          have h0FW : 0 ∈ F_W := h3FW_imp_0FW h3FW
          have h0P0 : 0 ∈ P₀ := G7_L10_conf.ancIn_closed (hFW_sub_P h0FW) h3P0 (by decide)
          have hP0eq : P₀ = {0, 3, 4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0P0, h1nP0, h3P0, h4P0, h5P0]
          by_cases h3XT : 3 ∈ X_T
          · have hXTeq : X_T = {3, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3XT, h4nXT]
            rw [hXTeq, hP0eq]; decide
          · have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3XT, h4nXT]
            rw [hXTeq, hP0eq]; decide
        · have h0nP0 : 0 ∉ P₀ := fun h => h3P0 (h0_imp_3 h)
          have h3nXT : 3 ∉ X_T := fun h => h3P0 (G7_L10_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1nP0, h3P0, h4P0, h5P0]
          have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
          rw [hXTeq, hP0eq]; decide
      · -- PK: ({6}, {0, 3, 4, 5, 6})
        have h0PK : 0 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3PK : 3 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h4PK : 4 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h5PK : 5 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h3PK) h6P0 (by decide)
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h4PK) h6P0 (by decide)
        have h5P0 : 5 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h5PK) h6P0 (by decide)
        have h0P0 : 0 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h0PK) h3P0 (by decide)
        have h1nP0 : 1 ∉ P₀ := fun h1 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h1)).elim
          (fun h1PK => absurd (hA ▸ h1PK_anc h1PK h4PK) (by decide))
          (fun h1FW => hnot_015_FW_to_PK (Or.inr (Or.inl rfl)) h1FW h4PK (by decide))
        have h3nXT : 3 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h⟩) (by decide)
        have h4nXT : 4 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h⟩) (by decide)
        have hP0eq : P₀ = {0, 3, 4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0P0, h1nP0, h3P0, h4P0, h5P0]
        have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
        rw [hXTeq, hP0eq]; decide
      · -- PK: ({3, 6}, {0, 3, 4, 5, 6})
        have h0PK : 0 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3PK : 3 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h4PK : 4 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h5PK : 5 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h3PK) h6P0 (by decide)
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h4PK) h6P0 (by decide)
        have h5P0 : 5 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h5PK) h6P0 (by decide)
        have h0P0 : 0 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h0PK) h3P0 (by decide)
        have h1nP0 : 1 ∉ P₀ := fun h1 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h1)).elim
          (fun h1PK => absurd (hA ▸ h1PK_anc h1PK h4PK) (by decide))
          (fun h1FW => hnot_015_FW_to_PK (Or.inr (Or.inl rfl)) h1FW h4PK (by decide))
        have h4nXT : 4 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h⟩) (by decide)
        have hP0eq : P₀ = {0, 3, 4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0P0, h1nP0, h3P0, h4P0, h5P0]
        by_cases h3XT : 3 ∈ X_T
        · have hXTeq : X_T = {3, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3XT, h4nXT]
          rw [hXTeq, hP0eq]; decide
        · have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3XT, h4nXT]
          rw [hXTeq, hP0eq]; decide
      · -- PK: ({4, 6}, {1, 3, 4, 6})
        have h1PK : 1 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3PK : 3 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h4PK : 4 ∈ PK := hK_anc_sub_P0 (by rw [hA]; decide)
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h3PK) h6P0 (by decide)
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h4PK) h6P0 (by decide)
        have h1P0 : 1 ∈ P₀ := G7_L10_conf.ancIn_closed (hPK_sub_P h1PK) h4P0 (by decide)
        have h0nP0 : 0 ∉ P₀ := fun h0 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h0)).elim
          (fun h0PK => absurd (hA ▸ h0PK_anc h0PK h3PK) (by decide))
          (fun h0FW => hnot_015_FW_to_PK (Or.inl rfl) h0FW h3PK (by decide))
        have h5nP0 : 5 ∉ P₀ := fun h5 => (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h5)).elim
          (fun h5PK => absurd (hA ▸ h5PK_anc h5PK) (by decide)) h5nFW
        have h3nXT : 3 ∉ X_T := fun h => absurd (hX ▸ Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h⟩) (by decide)
        have hP0eq : P₀ = {1, 3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1P0, h3P0, h4P0, h5nP0]
        by_cases h4XT : 4 ∈ X_T
        · have hXTeq : X_T = {4, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4XT]
          rw [hXTeq, hP0eq]; decide
        · have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4XT]
          rw [hXTeq, hP0eq]; decide
    · -- Subcase 2B: 6 ∈ F_W! Every S ∈ ℱ has (X_S, PS₀(S)) ∈ E10_pairs!
      have hS_E10 : ∀ S ∈ ℱ,
          ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W),
            G7_L10_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))) ∈ E10_pairs := by
        intro S hSm
        have h6XS : 6 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S 6 h6XT⟩
        rcases hS' S hSm with h1 | ⟨h6n, _⟩ | hE
        · rw [h1] at h6XS; exact False.elim (Finset.notMem_empty _ h6XS)
        · exact False.elim (h6n (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS))
        · exact hE
      -- Helper: if v ∈ PK and v ∈ S.biUnion F ∪ F_W for EVERY S ∈ ℱ, contradiction!
      have hnot_PK_in_all_S : ∀ {v : Fin 7}, v ∈ PK → (∀ S ∈ ℱ, v ∈ S.biUnion F ∪ F_W) → False := by
        intro v hvPK hall
        have hvnFW : v ∉ F_W := Finset.disjoint_left.mp hPK_disj_FW hvPK
        rcases Finset.mem_union.mp hvPK with hvFA | hvFall
        · have hvS₀ : v ∈ S₀.biUnion F := (Finset.mem_union.mp (hall S₀ hS₀)).resolve_right hvnFW
          rcases Finset.mem_biUnion.mp hvS₀ with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hFA_F i) hvFA hvi
        · rcases Finset.mem_biUnion.mp hvFall with ⟨i₀, _, hvi₀⟩
          apply hno_common i₀; intro S hSm
          have hvSF : v ∈ S.biUnion F := (Finset.mem_union.mp (hall S hSm)).resolve_right hvnFW
          rcases Finset.mem_biUnion.mp hvSF with ⟨j, hjS, hvj⟩
          have hji : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hF_F j i₀ hne) hvj hvi₀
          exact hji ▸ hjS
      -- Consequences of 6 ∈ F_W:
      have h5nPK : 5 ∉ PK := fun h5PK => hK_not015.2.2 (hPK_edge_FW_mem_XK h5PK h6FW (by decide))
      have h3PK_imp_0PK : 3 ∈ PK → 0 ∈ PK := fun h3PK =>
        (hInv_parents Finset.sdiff_subset hK').1 (hPK_edge_FW_mem_XK h3PK h6FW (by decide))
      have h4PK_imp_1PK : 4 ∈ PK → 1 ∈ PK := fun h4PK =>
        (hInv_parents Finset.sdiff_subset hK').2.1 (hPK_edge_FW_mem_XK h4PK h6FW (by decide))
      have h6nPK : 6 ∉ PK := Finset.disjoint_right.mp hPK_disj_FW h6FW
      have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
        have h2P : 2 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h2P0
        rcases Finset.mem_union.mp (hF_part.symm ▸ h2P) with h2PK | h2FW
        · by_cases h5FW : 5 ∈ F_W
          · exact False.elim (by
              -- 2 ∈ PK, 5 ∈ F_W, 2 → 5 → 2 ∈ PK \ I_A → 0, 1 ∈ PK!
              have h2XK : 2 ∈ PK \ I_A := hPK_edge_FW_mem_XK h2PK h5FW (by decide)
              have ⟨h0PK, h1PK⟩ := (hInv_parents Finset.sdiff_subset hK').2.2 h2XK
              -- 5 ∈ F_W → for every S ∈ ℱ, 4 ∈ PS(S)! So 4 ∈ F_W (else hnot_PK_in_all_S)!
              have h4_all : ∀ S ∈ ℱ, 4 ∈ S.biUnion F ∪ F_W := fun S hSm => by
                have hE := hS_E10 S hSm
                have h6XS : 6 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S 6 h6XT⟩
                have h5A : 5 ∈ G7_L10_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                  G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5FW)
                    (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)
                have hsub := G7_L10_conf.ancIn_subset (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
                simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
                rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
                · rw [hA] at h5A; exact absurd h5A (by decide)
                · rw [hA] at h5A; exact absurd h5A (by decide)
                · rw [hA] at h5A; exact absurd h5A (by decide)
                · exact hsub (by rw [hA]; decide)
                · exact hsub (by rw [hA]; decide)
                · exact hsub (by rw [hA]; decide)
                · rw [hA] at h5A; exact absurd h5A (by decide)
              have h4FW : 4 ∈ F_W := by
                have h4P : 4 ∈ P_T := hPS_sub_P S₀ (h4_all S₀ hS₀)
                exact (Finset.mem_union.mp (hF_part.symm ▸ h4P)).resolve_left fun h4PK =>
                  hnot_PK_in_all_S h4PK h4_all
              -- Now 1 ∈ PK and 4 ∈ F_W, 1 → 4 → 1 ∈ PK \ I_A, contradiction!
              exact hK_not015.2.1 (hPK_edge_FW_mem_XK h1PK h4FW (by decide)))
          · have h5nP : 5 ∉ P_T := fun h5P => (Finset.mem_union.mp (hF_part.symm ▸ h5P)).elim h5nPK h5FW
            have h2XT : 2 ∈ X_T := by
              rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact (Finset.mem_inter.mp hv).1
              · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
                exact False.elim (h5nP (hw5 ▸ hw.2.1))
            have h2XK : 2 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 h2XT⟩
            have ⟨h0PK, h1PK⟩ := (hInv_parents Finset.sdiff_subset hK').2.2 h2XK
            -- 5 ∉ P_T → for every S ∈ ℱ, 3 ∈ PS(S), so 3 ∈ F_W!
            have h3_all : ∀ S ∈ ℱ, 3 ∈ S.biUnion F ∪ F_W := fun S hSm => by
              have hE := hS_E10 S hSm
              have hsub := G7_L10_conf.ancIn_subset (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
              simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
              rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
              · exact False.elim (h5nP (hPS_sub_P S (hsub (by rw [hA]; decide))))
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
              · exact hsub (by rw [hA]; decide)
            have h3FW : 3 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ hPS_sub_P S₀ (h3_all S₀ hS₀))).resolve_left
              fun h3PK => hnot_PK_in_all_S h3PK h3_all
            exact hK_not015.1 (hPK_edge_FW_mem_XK h0PK h3FW (by decide))
        · -- 2 ∈ F_W: if 5 ∈ F_W, then 2 → 5 → 6 puts 2 ∈ ancIn PS(S₀) X_{S₀}, impossible in E10_pairs!
          -- If 5 ∉ F_W (hence 5 ∉ P_T), then 2 ∈ X_T → 2 ∈ X_{S₀}, impossible in E10_pairs!
          have hE := hS_E10 S₀ hS₀
          have h6XS : 6 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S₀ 6 h6XT⟩
          by_cases h5FW : 5 ∈ F_W
          · have h2A : 2 ∈ G7_L10_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
              G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h2FW)
                (G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5FW)
                  (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              (rw [hA] at h2A; exact absurd h2A (by decide))
          · have h5nP : 5 ∉ P_T := fun h5P => (Finset.mem_union.mp (hF_part.symm ▸ h5P)).elim h5nPK h5FW
            have h2XT : 2 ∈ X_T := by
              rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact (Finset.mem_inter.mp hv).1
              · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
                exact False.elim (h5nP (hw5 ▸ hw.2.1))
            have h2XS : 2 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 h2XT⟩
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ <;>
              (rw [hX] at h2XS; exact absurd h2XS (by decide))
      have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G7_L10_conf.subset_ancIn hX_sub h)
      have hmemP0 : ∀ v : Fin 7, v ∈ P₀ ↔
          (v = 0 ∧ 0 ∈ P₀) ∨ (v = 1 ∧ 1 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨
          (v = 4 ∧ 4 ∈ P₀) ∨ (v = 5 ∧ 5 ∈ P₀) ∨ v = 6 := fun v => by
        fin_cases v <;> simp [h2nP0, h6P0]
      have hmemXT : ∀ v : Fin 7, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 6 := fun v => by
        fin_cases v <;> simp [hXT_not015.1, hXT_not015.2.1, hXT_not015.2.2, h2nXT, h6XT]
      have h0_imp_3 : 0 ∈ P₀ → 3 ∈ P₀ := fun h0P0 => by
        rcases G7_L10_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (hXT_not015.1 (Finset.mem_inter.mp hv).1)
        · have hw23 : w = 2 ∨ w = 3 := g7_dir_from_0 hw.2.2
          rcases hw23 with rfl | rfl
          · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
          · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
      have h1_imp_4 : 1 ∈ P₀ → 4 ∈ P₀ := fun h1P0 => by
        rcases G7_L10_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (hXT_not015.2.1 (Finset.mem_inter.mp hv).1)
        · have hw24 : w = 2 ∨ w = 4 := g7_dir_from_1 hw.2.2
          rcases hw24 with rfl | rfl
          · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
          · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
      right; right
      by_cases h5P0 : 5 ∈ P₀
      · -- 5 ∈ P₀ → 5 ∈ F_W!
        have h5FW : 5 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h5P0)).resolve_left h5nPK
        have h4_all : ∀ S ∈ ℱ, 4 ∈ S.biUnion F ∪ F_W := fun S hSm => by
          have hE := hS_E10 S hSm
          have h6XS : 6 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S 6 h6XT⟩
          have h5A : 5 ∈ G7_L10_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
            G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5FW)
              (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)
          have hsub := G7_L10_conf.ancIn_subset (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · rw [hA] at h5A; exact absurd h5A (by decide)
          · rw [hA] at h5A; exact absurd h5A (by decide)
          · rw [hA] at h5A; exact absurd h5A (by decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · rw [hA] at h5A; exact absurd h5A (by decide)
        have h4FW : 4 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ hPS_sub_P S₀ (h4_all S₀ hS₀))).resolve_left
          fun h4PK => hnot_PK_in_all_S h4PK h4_all
        have h4P0 : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hFW_sub_P h4FW) h6P0 (by decide)
        have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
          rcases Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h1P0) with h1PK | h1FW
          · exact hK_not015.2.1 (hPK_edge_FW_mem_XK h1PK h4FW (by decide))
          · have hE := hS_E10 S₀ hS₀
            have h6XS : 6 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S₀ 6 h6XT⟩
            have h5A : 5 ∈ G7_L10_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
              G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5FW) (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)
            have h1A : 1 ∈ G7_L10_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
              G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h1FW)
                (G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h4FW) (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              (rw [hA] at h1A h5A; first | exact absurd h1A (by decide) | exact absurd h5A (by decide))
        have h4nXT : 4 ∉ X_T := fun h4XT => by
          have hE := hS_E10 S₀ hS₀
          have h4XS : 4 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩
          have h6XS : 6 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S₀ 6 h6XT⟩
          have h5A : 5 ∈ G7_L10_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
            G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5FW) (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨_, hA⟩
          · rw [hX] at h4XS; exact absurd h4XS (by decide)
          · rw [hX] at h4XS; exact absurd h4XS (by decide)
          · rw [hX] at h4XS; exact absurd h4XS (by decide)
          · rw [hX] at h4XS; exact absurd h4XS (by decide)
          · rw [hX] at h4XS; exact absurd h4XS (by decide)
          · rw [hX] at h4XS; exact absurd h4XS (by decide)
          · rw [hA] at h5A; exact absurd h5A (by decide)
        by_cases h3P0 : 3 ∈ P₀
        · have h0P0 : 0 ∈ P₀ := by
            rcases Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h3P0) with h3PK | h3FW
            · exact G7_L10_conf.ancIn_closed (hPK_sub_P (h3PK_imp_0PK h3PK)) h3P0 (by decide)
            · have h0_all : ∀ S ∈ ℱ, 0 ∈ S.biUnion F ∪ F_W := fun S hSm => by
                have hE := hS_E10 S hSm
                have h6XS : 6 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S 6 h6XT⟩
                have h3A : 3 ∈ G7_L10_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                  G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h3FW) (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)
                have h5A : 5 ∈ G7_L10_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                  G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5FW) (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)
                have hsub := G7_L10_conf.ancIn_subset (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
                simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
                rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
                · rw [hA] at h5A; exact absurd h5A (by decide)
                · rw [hA] at h5A; exact absurd h5A (by decide)
                · rw [hA] at h5A; exact absurd h5A (by decide)
                · rw [hA] at h3A; exact absurd h3A (by decide)
                · exact hsub (by rw [hA]; decide)
                · exact hsub (by rw [hA]; decide)
                · rw [hA] at h5A; exact absurd h5A (by decide)
              exact G7_L10_conf.ancIn_closed (hPS_sub_P S₀ (h0_all S₀ hS₀)) h3P0 (by decide)
          have hP0eq : P₀ = {0, 3, 4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0P0, h1nP0, h3P0, h4P0, h5P0]
          by_cases h3XT : 3 ∈ X_T
          · have hXTeq : X_T = {3, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3XT, h4nXT]
            rw [hXTeq, hP0eq]; decide
          · have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3XT, h4nXT]
            rw [hXTeq, hP0eq]; decide
        · have h0nP0 : 0 ∉ P₀ := fun h => h3P0 (h0_imp_3 h)
          have h3nXT : 3 ∉ X_T := fun h => h3P0 (G7_L10_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1nP0, h3P0, h4P0, h5P0]
          have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
          rw [hXTeq, hP0eq]; decide
      · -- 5 ∉ P₀ → 5 ∉ P_T → 3 ∈ F_W!
        have h5nP : 5 ∉ P_T := fun h5P => h5P0 (G7_L10_conf.ancIn_closed h5P h6P0 (by decide))
        have h3_all : ∀ S ∈ ℱ, 3 ∈ S.biUnion F ∪ F_W := fun S hSm => by
          have hE := hS_E10 S hSm
          have hsub := G7_L10_conf.ancIn_subset (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact False.elim (h5nP (hPS_sub_P S (hsub (by rw [hA]; decide))))
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
          · exact hsub (by rw [hA]; decide)
        have h3FW : 3 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ hPS_sub_P S₀ (h3_all S₀ hS₀))).resolve_left
          fun h3PK => hnot_PK_in_all_S h3PK h3_all
        have h3P0 : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hFW_sub_P h3FW) h6P0 (by decide)
        have h0nP0 : 0 ∉ P₀ := fun h0P0 => by
          rcases Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h0P0) with h0PK | h0FW
          · exact hK_not015.1 (hPK_edge_FW_mem_XK h0PK h3FW (by decide))
          · have hE := hS_E10 S₀ hS₀
            have h6XS : 6 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h6FW, hXT_not_IS S₀ 6 h6XT⟩
            have h0A : 0 ∈ G7_L10_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
              G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h0FW)
                (G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h3FW) (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6XS) (by decide)) (by decide)
            have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W))) (hPS_sub_P S₀)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · rw [hA] at h0A; exact absurd h0A (by decide)
            · rw [hA] at h0A; exact absurd h0A (by decide)
            · rw [hA] at h0A; exact absurd h0A (by decide)
            · rw [hA] at h0A; exact absurd h0A (by decide)
            · exact h5nP (hsub (by rw [hA]; decide))
            · exact h5nP (hsub (by rw [hA]; decide))
            · rw [hA] at h0A; exact absurd h0A (by decide)
        have h3nXT : 3 ∉ X_T := fun h3XT => by
          have hE := hS_E10 S₀ hS₀
          have h3XS : 3 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h3FW, hXT_not_IS S₀ 3 h3XT⟩
          have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W))) (hPS_sub_P S₀)
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨hX, _⟩ | ⟨_, hA⟩ | ⟨hX, _⟩
          · rw [hX] at h3XS; exact absurd h3XS (by decide)
          · rw [hX] at h3XS; exact absurd h3XS (by decide)
          · rw [hX] at h3XS; exact absurd h3XS (by decide)
          · rw [hX] at h3XS; exact absurd h3XS (by decide)
          · rw [hX] at h3XS; exact absurd h3XS (by decide)
          · exact h5nP (hsub (by rw [hA]; decide))
          · rw [hX] at h3XS; exact absurd h3XS (by decide)
        by_cases h4P0 : 4 ∈ P₀
        · by_cases h1P0 : 1 ∈ P₀
          · have hP0eq : P₀ = {1, 3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1P0, h3P0, h4P0, h5P0]
            by_cases h4XT : 4 ∈ X_T
            · have hXTeq : X_T = {4, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4XT]
              rw [hXTeq, hP0eq]; decide
            · have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4XT]
              rw [hXTeq, hP0eq]; decide
          · have h4FW : 4 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ G7_L10_conf.ancIn_subset _ _ h4P0)).resolve_left
              fun h4PK => h1P0 (G7_L10_conf.ancIn_closed (hPK_sub_P (h4PK_imp_1PK h4PK)) h4P0 (by decide))
            have h4nXT : 4 ∉ X_T := fun h4XT => by
              have h4XS : 4 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩
              exact h1P0 (G7_L10_conf.ancIn_closed (hPS_sub_P S₀ ((hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.1 h4XS)) h4P0 (by decide))
            have hP0eq : P₀ = {3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1P0, h3P0, h4P0, h5P0]
            have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
            rw [hXTeq, hP0eq]; decide
        · have h1nP0 : 1 ∉ P₀ := fun h => h4P0 (h1_imp_4 h)
          have h4nXT : 4 ∉ X_T := fun h => h4P0 (G7_L10_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {3, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0nP0, h1nP0, h3P0, h4P0, h5P0]
          have hXTeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3nXT, h4nXT]
          rw [hXTeq, hP0eq]; decide
  · -- Case 1: 6 ∉ P₀ → Clause 2!
    have h6nXT : 6 ∉ X_T := fun h => h6P0 (G7_L10_conf.subset_ancIn hX_sub h)
    have h5nP0 : 5 ∉ P₀ := fun h5 => by
      have := g7_mem_ancIn_5_imp (P := P_T) (X := X_T)
      rw [Finset.inter_eq_left.mpr hX_sub] at this
      exact (this h5).elim hXT_not015.2.2 h6nXT
    have h234_in_XT : ∀ u : Fin 7, (u = 2 ∨ u = 3 ∨ u = 4) → u ∈ P₀ → u ∈ X_T := by
      intro u hu3 huP0
      rcases G7_L10_conf.mem_ancIn_iff.mp huP0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact (Finset.mem_inter.mp hv).1
      · exfalso
        have hwA : w ∈ P₀ := G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
        rcases hu3 with rfl | rfl | rfl
        · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
          exact h5nP0 (hw5 ▸ hwA)
        · have hw6 : w = 6 := g7_dir_from_3 hw.2.2
          exact h6P0 (hw6 ▸ hwA)
        · have hw6 : w = 6 := g7_dir_from_4 hw.2.2
          exact h6P0 (hw6 ▸ hwA)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      have h3XT := h234_in_XT 3 (Or.inr (Or.inl rfl)) h3
      have h0P : 0 ∈ P_T := by
        rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h3XT) with h3PK | h3FW
        · exact hPK_sub_P ((hInv_parents Finset.sdiff_subset hK').1 (Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h3XT⟩))
        · exact hPS_sub_P S₀ ((hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).1
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h3FW, hXT_not_IS S₀ 3 h3XT⟩))
      exact G7_L10_conf.ancIn_closed h0P h3 (by decide)
    have h41 : 4 ∈ P₀ → 1 ∈ P₀ := fun h4 => by
      have h4XT := h234_in_XT 4 (Or.inr (Or.inr rfl)) h4
      have h1P : 1 ∈ P_T := by
        rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h4XT) with h4PK | h4FW
        · exact hPK_sub_P ((hInv_parents Finset.sdiff_subset hK').2.1 (Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h4XT⟩))
        · exact hPS_sub_P S₀ ((hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.1
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩))
      exact G7_L10_conf.ancIn_closed h1P h4 (by decide)
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      have h2XT := h234_in_XT 2 (Or.inl rfl) h2
      have h01P : 0 ∈ P_T ∧ 1 ∈ P_T := by
        rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h2XT) with h2PK | h2FW
        · have ⟨h0, h1⟩ := (hInv_parents Finset.sdiff_subset hK').2.2 (Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 h2XT⟩)
          exact ⟨hPK_sub_P h0, hPK_sub_P h1⟩
        · have ⟨h0, h1⟩ := (hInv_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.2
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 h2XT⟩)
          exact ⟨hPS_sub_P S₀ h0, hPS_sub_P S₀ h1⟩
      exact ⟨G7_L10_conf.ancIn_closed h01P.1 h2 (by decide), G7_L10_conf.ancIn_closed h01P.2 h2 (by decide)⟩
    have h01 : 0 ∈ P₀ ∨ 1 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      have hxA : x ∈ P₀ := G7_L10_conf.subset_ancIn hX_sub hx
      fin_cases x
      · exact False.elim (hXT_not015.1 hx)
      · exact False.elim (hXT_not015.2.1 hx)
      · exact Or.inl (h201 hxA).1
      · exact Or.inl (h30 hxA)
      · exact Or.inr (h41 hxA)
      · exact False.elim (h5nP0 hxA)
      · exact False.elim (h6P0 hxA)
    right; left
    exact ⟨h6P0, h5nP0, hXT_not015.1, hXT_not015.2.1, h30, h41, h201, h01⟩

/-! #### 4F. Preservation of `Inv10` under `tnCyclicTNGenInv` (Arbitrary `L ≥ 1`) -/

private lemma cycleWord_map_sum {L : ℕ} (F : Fin (L + 1) → Finset (Fin 7))
    (hFd : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (F r) (F s))
    (w : Fin 7 → ℤ) (s : Fin (L + 1)) (len : ℕ) (hlen : len ≤ L + 1) :
    ((cycleWord L s len).map (fun r => ∑ v ∈ F r, w v)).sum =
      ∑ v ∈ cyclicArcF F s len, w v := by
  induction len with
  | zero => simp [cycleWord, cyclicArcF]
  | succ k ih =>
    have hk : k ≤ L + 1 := Nat.le_of_succ_le hlen
    have hlt : k < L + 1 := hlen
    rw [cycleWord, List.map_append, List.sum_append, ih hk]
    simp only [List.map_singleton, List.sum_singleton]
    have hEq : cyclicArcF F s (k + 1) = cyclicArcF F s k ∪ F (s + finNat L k) := by
      unfold cyclicArcF
      rw [Finset.range_add_one, Finset.image_insert, Finset.biUnion_insert, Finset.union_comm]
    have hdisj : Disjoint (cyclicArcF F s k) (F (s + finNat L k)) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.mp hv1 with ⟨r, hr, hvr⟩
      rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
      have htk : t < k := Finset.mem_range.mp ht
      have hne : s + finNat L t ≠ s + finNat L k := fun heq => by
        have h1 : finNat L t = finNat L k := add_left_cancel heq
        have h2 := congrArg Fin.val h1
        rw [finNat_val_of_lt (lt_trans htk hlt), finNat_val_of_lt hlt] at h2
        omega
      exact Finset.disjoint_left.mp (hFd _ _ hne) hvr hv2
    rw [hEq, Finset.sum_union hdisj]

private lemma cyclicArcF_full {L : ℕ} (F : Fin (L + 1) → Finset (Fin 7)) :
    cyclicArcF F 0 (L + 1) = Finset.univ.biUnion F := by
  unfold cyclicArcF
  congr 1; ext r; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
  refine ⟨r.val, r.isLt, ?_⟩
  ext; simp [finNat, Nat.mod_eq_of_lt r.isLt]

/-- Four-arc Helly impossibility on ANY circle `Fin (L + 1)`: no 5 distinct positions `rA, r3, r4, r5, r6`
can simultaneously have contiguous arcs containing `{rA,r3,r4}\\{r5,r6}`, `{r3,r6}\\{rA,r4,r5}`,
`{r4,r5,r6}\\{rA,r3}`, and `{r3,r4,r6}\\{rA,r5}`! -/
private lemma no_four_circle_arcs {L : ℕ} (rA r3 r4 r5 r6 : Fin (L + 1))
    (h1 : ∃ s len, 1 ≤ len ∧ len ≤ L ∧
      rA ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r3 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r4 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r5 ∉ (Finset.range len).image (fun t => s + finNat L t) ∧
      r6 ∉ (Finset.range len).image (fun t => s + finNat L t))
    (h2 : ∃ s len, 1 ≤ len ∧ len ≤ L ∧
      r3 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r6 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      rA ∉ (Finset.range len).image (fun t => s + finNat L t) ∧
      r4 ∉ (Finset.range len).image (fun t => s + finNat L t) ∧
      r5 ∉ (Finset.range len).image (fun t => s + finNat L t))
    (h3 : ∃ s len, 1 ≤ len ∧ len ≤ L ∧
      r4 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r5 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r6 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      rA ∉ (Finset.range len).image (fun t => s + finNat L t) ∧
      r3 ∉ (Finset.range len).image (fun t => s + finNat L t))
    (h4 : ∃ s len, 1 ≤ len ∧ len ≤ L ∧
      r3 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r4 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      r6 ∈ (Finset.range len).image (fun t => s + finNat L t) ∧
      rA ∉ (Finset.range len).image (fun t => s + finNat L t) ∧
      r5 ∉ (Finset.range len).image (fun t => s + finNat L t)) : False := by
  -- Shift coordinates by `-r6` so `r6` maps to `0`!
  let sh : Fin (L + 1) → ℕ := fun x => (x - r6).val
  have hmem_sh : ∀ (s : Fin (L + 1)) (len : ℕ), len ≤ L →
      ∀ x : Fin (L + 1),
        x ∈ (Finset.range len).image (fun t => s + finNat L t) ↔
        (if sh s + len ≤ L + 1 then sh s ≤ sh x ∧ sh x < sh s + len
         else sh s ≤ sh x ∨ sh x < sh s + len - (L + 1)) := by
    intro s len hlen x
    have hiff : x ∈ (Finset.range len).image (fun t => s + finNat L t) ↔
        ∃ t < len, (s - r6) + finNat L t = x - r6 := by
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨t, ht, htx⟩; exact ⟨t, ht, by rw [← htx]; abel⟩
      · rintro ⟨t, ht, htx⟩; exact ⟨t, ht, by
          have := congrArg (· + r6) htx; simpa [sub_add_cancel, add_assoc] using this⟩
    rw [hiff]
    have hs_lt : sh s < L + 1 := (s - r6).isLt
    have hx_lt : sh x < L + 1 := (x - r6).isLt
    have hval : ∀ t < len, ((s - r6) + finNat L t = x - r6) ↔ (sh s + t) % (L + 1) = sh x := fun t ht => by
      constructor
      · intro h; have := congrArg Fin.val h
        simpa [sh, Fin.val_add, finNat, Nat.mod_eq_of_lt (lt_of_lt_of_le ht (Nat.le_succ_of_le hlen))] using this
      · intro h; apply Fin.ext
        simpa [sh, Fin.val_add, finNat, Nat.mod_eq_of_lt (lt_of_lt_of_le ht (Nat.le_succ_of_le hlen))] using h
    split_ifs with hwrap
    · constructor
      · rintro ⟨t, ht, htx⟩
        have hm := (hval t ht).mp htx
        rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
      · rintro ⟨h1, h2⟩
        refine ⟨sh x - sh s, by omega, (hval _ (by omega)).mpr ?_⟩
        rw [show sh s + (sh x - sh s) = sh x by omega, Nat.mod_eq_of_lt hx_lt]
    · constructor
      · rintro ⟨t, ht, htx⟩
        have hm := (hval t ht).mp htx
        by_cases hlt : sh s + t < L + 1
        · rw [Nat.mod_eq_of_lt hlt] at hm; omega
        · have hsub : (sh s + t) % (L + 1) = sh s + t - (L + 1) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hm; omega
      · rintro (hle | hlt)
        · refine ⟨sh x - sh s, by omega, (hval _ (by omega)).mpr ?_⟩
          rw [show sh s + (sh x - sh s) = sh x by omega, Nat.mod_eq_of_lt hx_lt]
        · refine ⟨L + 1 - sh s + sh x, by omega, (hval _ (by omega)).mpr ?_⟩
          have hsum : sh s + (L + 1 - sh s + sh x) = (L + 1) + sh x := by omega
          rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hx_lt]
  have hsh6 : sh r6 = 0 := by simp [sh]
  rcases h1 with ⟨s1, l1, _, hl1, h1A, h13, h14, h15, h16⟩
  rcases h2 with ⟨s2, l2, _, hl2, h23, h26, h2A, h24, h25⟩
  rcases h3 with ⟨s3, l3, _, hl3, h34, h35, h36, h3A, h33⟩
  rcases h4 with ⟨s4, l4, _, hl4, h43, h44, h46, h4A, h45⟩
  rw [hmem_sh s1 l1 hl1] at h1A h13 h14 h15 h16
  rw [hmem_sh s2 l2 hl2] at h23 h26 h2A h24 h25
  rw [hmem_sh s3 l3 hl3] at h34 h35 h36 h3A h33
  rw [hmem_sh s4 l4 hl4] at h43 h44 h46 h4A h45
  rw [hsh6] at h16 h26 h36 h46
  split_ifs at h1A h13 h14 h15 h16 h23 h26 h2A h24 h25 h34 h35 h36 h3A h33 h43 h44 h46 h4A h45 <;>
    omega

private lemma inv10_cyclic {L : ℕ} (_hL : 1 ≤ L) {X_T P_T : Finset (Fin 7)}
    {F I : Fin (L + 1) → Finset (Fin 7)} {𝒜 : Finset (Fin (L + 1) × ℕ)}
    (hX : X_T ⊆ P_T) (hFp : Finset.univ.biUnion F = P_T)
    (hFd : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (F r) (F s))
    (hFl : ∀ r s : Fin (L + 1), r ≠ s → NoCrossLatent G7_L10_conf (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hId : ∀ r s : Fin (L + 1), r ≠ s → Disjoint (I r) (I s))
    (_hIs : ∀ r : Fin (L + 1), I (r + 1) ⊆ F r ∪ F (r + 1))
    (hdep : ∀ r : Fin (L + 1), (F r ∪ paSet G7_L10_conf (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (ha_len : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (ha_inv : ∀ a ∈ 𝒜, Inv10 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) (cyclicArcF F a.1 a.2))
    (hpath : QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    Inv10 X_T P_T := by
  by_contra hnotInv
  -- Vertex-weight killer helper!
  have hkill : ∀ w : Fin 7 → ℤ,
      (∀ a ∈ 𝒜, ∑ v ∈ cyclicArcF F a.1 a.2, w v = 0) →
      (∑ v ∈ P_T, w v ≠ 0) → False := fun w hzero hnz => by
    refine not_quiverTNGenInv_of_int_weight (fun r => ∑ v ∈ F r, w v) ?_ ?_ hpath
    · rintro u ⟨a, ha, rfl⟩
      rw [cycleWord_map_sum F hFd w a.1 a.2 (Nat.le_succ_of_le (ha_len a ha).2)]
      exact hzero a ha
    · rw [cycleWord_map_sum F hFd w 0 (L + 1) (le_refl _), cyclicArcF_full, hFp]
      exact hnz
  have hkill_single : ∀ v ∈ P_T, (∀ a ∈ 𝒜, v ∉ cyclicArcF F a.1 a.2) → False := fun v hvP hno => by
    refine hkill (fun u => if u = v then 1 else 0) (fun a ha => ?_) ?_
    · exact Finset.sum_eq_zero fun u hu => by
        have hne : u ≠ v := fun h => hno a ha (h ▸ hu)
        simp [hne]
    · rw [Finset.sum_ite_eq' P_T v]; simp [hvP]
  -- Basic arc properties:
  -- 1) X_T ∩ cyclicArcF ⊆ X_arc (since cyclicArcI ⊆ P_T \ X_T)
  have hI_sub_M : ∀ r, I r ⊆ P_T \ X_T := fun r =>
    (Finset.subset_biUnion_of_mem I (Finset.mem_univ r)).trans hIp.subset
  have harc_sub_P : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 ⊆ P_T := fun a =>
    (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ _)).trans hFp.subset
  have hXT_in_Xarc : ∀ {a : Fin (L + 1) × ℕ} {v : Fin 7},
      v ∈ X_T → v ∈ cyclicArcF F a.1 a.2 → v ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := by
    intro a v hvX hvA
    refine Finset.mem_sdiff.mpr ⟨hvA, fun hvI => ?_⟩
    rcases Finset.mem_biUnion.mp hvI with ⟨r, _, hvr⟩
    exact (Finset.mem_sdiff.mp (hI_sub_M r hvr)).2 hvX
  -- 2) Edge-exit property: if u ∈ arcF, w ∈ P_T \ arcF, u → w, then u ∈ arcF \ arcI!
  have hexit_in_Xarc : ∀ {a : Fin (L + 1) × ℕ}, a ∈ 𝒜 → ∀ {u w : Fin 7},
      u ∈ cyclicArcF F a.1 a.2 → w ∈ P_T → w ∉ cyclicArcF F a.1 a.2 → G7_L10_conf.dir u w →
      u ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := by
    intro a ha u w huA hwP hwNotA huw
    refine Finset.mem_sdiff.mpr ⟨huA, fun huI => ?_⟩
    rcases Finset.mem_biUnion.mp huI with ⟨r, hr, hur⟩
    rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
    have ht_lt : t < a.2 - 1 := Finset.mem_range.mp ht
    have hlen := ha_len a ha
    have huM : u ∈ P_T \ X_T := hI_sub_M _ hur
    -- w is in some F s
    rcases Finset.mem_biUnion.mp (hFp.symm ▸ hwP) with ⟨s, _, hws⟩
    have huIs := hdep s (Finset.mem_inter.mpr
      ⟨Finset.mem_union_right _ (mem_paSet_of_dir hws huw), huM⟩)
    -- So a.1 + finNat L (t + 1) ∈ {s, s + 1}!
    have hs_in : s = a.1 + finNat L (t + 1) ∨ s = a.1 + finNat L t := by
      rcases Finset.mem_union.mp huIs with hus | hus1
      · left; by_contra hne; exact Finset.disjoint_left.mp (hId _ _ hne) hus hur
      · right
        have hEq : s + 1 = a.1 + finNat L (t + 1) := by
          by_contra hne; exact Finset.disjoint_left.mp (hId _ _ hne) hus1 hur
        rw [finNat_succ, ← add_assoc] at hEq
        exact add_right_cancel hEq
    apply hwNotA
    rcases hs_in with rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨a.1 + finNat L (t + 1),
        Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩, hws⟩
    · exact Finset.mem_biUnion.mpr ⟨a.1 + finNat L t,
        Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩, hws⟩
  -- 3) A-clique gluing: if a1, a2 ∈ {0, 1, 2} ∩ P_T, they lie in the same F r, so a1 ∈ arcF ↔ a2 ∈ arcF!
  have hA_arc_iff : ∀ {a : Fin (L + 1) × ℕ} {u v : Fin 7},
      u ∈ P_T → v ∈ P_T → (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) →
      (u ∈ cyclicArcF F a.1 a.2 ↔ v ∈ cyclicArcF F a.1 a.2) := by
    intro a u v huP hvP hu3 hv3
    rcases Finset.mem_biUnion.mp (hFp.symm ▸ huP) with ⟨ru, _, hur⟩
    rcases Finset.mem_biUnion.mp (hFp.symm ▸ hvP) with ⟨rv, _, hvr⟩
    have hreq : ru = rv := by
      by_contra hne
      have hnb := g7_noCrossLatent_A (hFl ru rv hne) u hur hu3 v hvr
      rcases hv3 with rfl | rfl | rfl
      · exact hnb.1 rfl
      · exact hnb.2.1 rfl
      · exact hnb.2.2 rfl
    subst hreq
    constructor
    · intro huA
      rcases Finset.mem_biUnion.mp huA with ⟨r, hr, hur'⟩
      have hrr : r = ru := by by_contra hne; exact Finset.disjoint_left.mp (hFd r ru hne) hur' hur
      exact Finset.mem_biUnion.mpr ⟨r, hr, hrr ▸ hvr⟩
    · intro hvA
      rcases Finset.mem_biUnion.mp hvA with ⟨r, hr, hvr'⟩
      have hrr : r = ru := by by_contra hne; exact Finset.disjoint_left.mp (hFd r ru hne) hvr' hvr
      exact Finset.mem_biUnion.mpr ⟨r, hr, hrr ▸ hur⟩
  -- 4) Every a ∈ 𝒜 satisfies Inv10Core on (arcF \ arcI, ancIn arcF (arcF \ arcI))
  have ha_core : ∀ a ∈ 𝒜, Inv10Core (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
      (G7_L10_conf.ancIn (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) := fun a ha => by
    simpa [Inv10, Finset.inter_eq_left.mpr Finset.sdiff_subset] using ha_inv a ha
  have ha_not015 : ∀ a ∈ 𝒜,
      0 ∉ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 ∧
      1 ∉ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 ∧
      5 ∉ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := fun a ha => by
    have h := inv10_not_mem_X (ha_inv a ha)
    rwa [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h
  have hlock : ∀ {a : Fin (L + 1) × ℕ}, a ∈ 𝒜 → ∀ {u w : Fin 7},
      (u = 0 ∨ u = 1 ∨ u = 5) → u ∈ cyclicArcF F a.1 a.2 → w ∈ P_T → G7_L10_conf.dir u w →
      w ∈ cyclicArcF F a.1 a.2 := by
    intro a ha u w hu3 huA hwP huw
    by_contra hwNot
    have huX := hexit_in_Xarc ha huA hwP hwNot huw
    rcases hu3 with rfl | rfl | rfl
    · exact (ha_not015 a ha).1 huX
    · exact (ha_not015 a ha).2.1 huX
    · exact (ha_not015 a ha).2.2 huX
  have hInv_parents : ∀ {X' P' : Finset (Fin 7)}, X' ⊆ P' → Inv10Core X' (G7_L10_conf.ancIn P' X') →
      (3 ∈ X' → 0 ∈ P') ∧ (4 ∈ X' → 1 ∈ P') ∧ (2 ∈ X' → 0 ∈ P' ∧ 1 ∈ P') :=
    fun hsub hi => inv10Core_parents hsub hi
  -- Step 1: 0, 1, 5 ∉ X_T (else hkill_single!)
  have h0nXT : 0 ∉ X_T := fun h => hkill_single 0 (hX h) fun a ha h0A => (ha_not015 a ha).1 (hXT_in_Xarc h h0A)
  have h1nXT : 1 ∉ X_T := fun h => hkill_single 1 (hX h) fun a ha h1A => (ha_not015 a ha).2.1 (hXT_in_Xarc h h1A)
  have h5nXT : 5 ∉ X_T := fun h => hkill_single 5 (hX h) fun a ha h5A => (ha_not015 a ha).2.2 (hXT_in_Xarc h h5A)
  set P₀ := G7_L10_conf.ancIn P_T X_T
  have hXne : X_T ≠ ∅ := fun h0 => hnotInv (by unfold Inv10; rw [Finset.inter_eq_left.mpr hX]; exact Or.inl h0)
  by_cases h6P0 : 6 ∈ P₀
  · have h6XT : 6 ∈ X_T := by
      have := g7_mem_ancIn_6_iff (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX] at this; exact this.mp h6P0
    have h6P : 6 ∈ P_T := hX h6XT
    have ha_E10 : ∀ a ∈ 𝒜, 6 ∈ cyclicArcF F a.1 a.2 →
        (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2,
          G7_L10_conf.ancIn (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) ∈ E10_pairs := by
      intro a ha h6A
      have h6Xa := hXT_in_Xarc h6XT h6A
      rcases ha_core a ha with h1 | ⟨h6n, _⟩ | hE
      · rw [h1] at h6Xa; exact False.elim (Finset.notMem_empty _ h6Xa)
      · exact False.elim (h6n (G7_L10_conf.subset_ancIn Finset.sdiff_subset h6Xa))
      · exact hE
    -- Helper: if 3 ∉ P₀ ∧ 4 ∉ P₀ → w = δ_6 kills!
    have h3_or_4 : 3 ∈ P₀ ∨ 4 ∈ P₀ := by
      by_contra hno; push Not at hno
      have h3nP : 3 ∉ P_T := fun h => hno.1 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      have h4nP : 4 ∉ P_T := fun h => hno.2 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      refine hkill_single 6 h6P fun a ha h6A => ?_
      have hE := ha_E10 a ha h6A
      have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h4nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
    -- Helper: if 5 ∈ P₀ → 4 ∈ P₀ (else w = δ_5 kills!)
    have h5_imp_4 : 5 ∈ P₀ → 4 ∈ P₀ := fun h5P0 => by
      by_contra h4nP0
      have h4nP : 4 ∉ P_T := fun h => h4nP0 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      refine hkill_single 5 (G7_L10_conf.ancIn_subset _ _ h5P0) fun a ha h5A => ?_
      have h6A := hlock ha (Or.inr (Or.inr rfl)) h5A h6P (by decide)
      have hE := ha_E10 a ha h6A
      have h5anc : 5 ∈ G7_L10_conf.ancIn (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) :=
        G7_L10_conf.ancIn_closed h5A (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6A)) (by decide)
      have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
      · rw [hA] at h5anc; exact absurd h5anc (by decide)
      · rw [hA] at h5anc; exact absurd h5anc (by decide)
      · rw [hA] at h5anc; exact absurd h5anc (by decide)
      · exact h4nP (hsub (by rw [hA]; decide))
      · exact h4nP (hsub (by rw [hA]; decide))
      · exact h4nP (hsub (by rw [hA]; decide))
      · rw [hA] at h5anc; exact absurd h5anc (by decide)
    -- Helper: if 3 ∈ P₀ ∧ 5 ∈ P₀ ∧ 0 ∉ P₀ → w = (0,0,0,1,0,1,-1) kills!
    have hnot35n0 : ¬ (3 ∈ P₀ ∧ 5 ∈ P₀ ∧ 0 ∉ P₀) := by
      rintro ⟨h3P0, h5P0, h0nP0⟩
      have h3P : 3 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h3P0
      have h5P : 5 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h5P0
      have h0nP : 0 ∉ P_T := fun h => h0nP0 (G7_L10_conf.ancIn_closed h h3P0 (by decide))
      let w : Fin 7 → ℤ := fun v => match v with | 3 => 1 | 5 => 1 | 6 => -1 | _ => 0
      refine hkill w (fun a ha => ?_) ?_
      · set B := cyclicArcF F a.1 a.2
        have hsum : ∑ v ∈ B, w v = (if 3 ∈ B then 1 else 0) + (if 5 ∈ B then 1 else 0) + (if 6 ∈ B then -1 else 0) := by
          have hsub : B ⊆ Finset.univ := Finset.subset_univ B
          have := Finset.sum_ite_mem Finset.univ B w
          simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_seven]; simp [w]
        rw [hsum]
        by_cases h6B : 6 ∈ B
        · have hE := ha_E10 a ha h6B
          have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
          have h3anc : 3 ∈ B → 3 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h3B =>
            G7_L10_conf.ancIn_closed h3B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)
          have h5anc : 5 ∈ B → 5 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h5B =>
            G7_L10_conf.ancIn_closed h5B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · have h3B : 3 ∈ B := G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            have h5nB : 5 ∉ B := fun h => absurd (hA ▸ h5anc h) (by decide)
            simp [h3B, h5nB, h6B]
          · have h3B : 3 ∈ B := G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            have h5nB : 5 ∉ B := fun h => absurd (hA ▸ h5anc h) (by decide)
            simp [h3B, h5nB, h6B]
          · have h3B : 3 ∈ B := G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            have h5nB : 5 ∉ B := fun h => absurd (hA ▸ h5anc h) (by decide)
            simp [h3B, h5nB, h6B]
          · have h5B : 5 ∈ B := G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            have h3nB : 3 ∉ B := fun h => absurd (hA ▸ h3anc h) (by decide)
            simp [h3nB, h5B, h6B]
          · exact False.elim (h0nP (hsub (by rw [hA]; decide)))
          · exact False.elim (h0nP (hsub (by rw [hA]; decide)))
          · have h3B : 3 ∈ B := G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            have h5nB : 5 ∉ B := fun h => absurd (hA ▸ h5anc h) (by decide)
            simp [h3B, h5nB, h6B]
        · have h3nB : 3 ∉ B := fun h3B =>
            h0nP (harc_sub_P a ((hInv_parents Finset.sdiff_subset (ha_core a ha)).1
              (hexit_in_Xarc ha h3B h6P h6B (by decide))))
          have h5nB : 5 ∉ B := fun h5B => h6B (hlock ha (Or.inr (Or.inr rfl)) h5B h6P (by decide))
          simp [h3nB, h5nB, h6B]
      · have hsum : ∑ v ∈ P_T, w v = (if 3 ∈ P_T then 1 else 0) + (if 5 ∈ P_T then 1 else 0) + (if 6 ∈ P_T then -1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_seven]; simp [w]
        rw [hsum]; simp [h3P, h5P, h6P]
    -- Helper: if 0 ∈ P₀ ∧ 5 ∉ P₀ → w = (1,0,0,-1,0,0,1) kills!
    have hnot0n5 : ¬ (0 ∈ P₀ ∧ 5 ∉ P₀) := by
      rintro ⟨h0P0, h5nP0⟩
      have h5nP : 5 ∉ P_T := fun h => h5nP0 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      have h0P : 0 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h0P0
      have h3P : 3 ∈ P_T := by
        by_contra h3nP
        refine hkill_single 6 h6P fun a' ha' h6A' => ?_
        have hE := ha_E10 a' ha' h6A'
        have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (cyclicArcF F a'.1 a'.2) (cyclicArcF F a'.1 a'.2 \ cyclicArcI I a'.1 a'.2)) (harc_sub_P a')
        simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
        · exact h3nP (hsub (by rw [hA]; decide))
        · exact h3nP (hsub (by rw [hA]; decide))
        · exact h3nP (hsub (by rw [hA]; decide))
        · exact h5nP (hsub (by rw [hA]; decide))
        · exact h3nP (hsub (by rw [hA]; decide))
        · exact h3nP (hsub (by rw [hA]; decide))
        · exact h3nP (hsub (by rw [hA]; decide))
      let w : Fin 7 → ℤ := fun v => match v with | 0 => 1 | 3 => -1 | 6 => 1 | _ => 0
      refine hkill w (fun a ha => ?_) ?_
      · set B := cyclicArcF F a.1 a.2
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 3 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_seven]; simp [w]
        rw [hsum]
        by_cases h6B : 6 ∈ B
        · have hE := ha_E10 a ha h6B
          have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
          have h3B : 3 ∈ B := by
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact False.elim (h5nP (hsub (by rw [hA]; decide)))
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
          have h0nB : 0 ∉ B := fun h0B => by
            have h0anc : 0 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) :=
              G7_L10_conf.ancIn_closed h0B
                (G7_L10_conf.ancIn_closed h3B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · rw [hA] at h0anc; exact absurd h0anc (by decide)
            · rw [hA] at h0anc; exact absurd h0anc (by decide)
            · rw [hA] at h0anc; exact absurd h0anc (by decide)
            · rw [hA] at h0anc; exact absurd h0anc (by decide)
            · exact h5nP (hsub (by rw [hA]; decide))
            · exact h5nP (hsub (by rw [hA]; decide))
            · rw [hA] at h0anc; exact absurd h0anc (by decide)
          simp [h0nB, h3B, h6B]
        · have h03 : 0 ∈ B ↔ 3 ∈ B :=
            ⟨fun h0B => hlock ha (Or.inl rfl) h0B h3P (by decide),
             fun h3B => (hInv_parents Finset.sdiff_subset (ha_core a ha)).1 (hexit_in_Xarc ha h3B h6P h6B (by decide))⟩
          by_cases h3B : 3 ∈ B <;> simp [h03, h3B, h6B]
      · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 3 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_seven]; simp [w]
        rw [hsum]; simp [h0P, h3P, h6P]
    -- Helper: if 1 ∈ P₀ ∧ 5 ∈ P₀ ∧ 3 ∉ P₀ → w = (0,1,0,0,-1,0,1) kills!
    have hnot15n3 : ¬ (1 ∈ P₀ ∧ 5 ∈ P₀ ∧ 3 ∉ P₀) := by
      rintro ⟨h1P0, h5P0, h3nP0⟩
      have h3nP : 3 ∉ P_T := fun h => h3nP0 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      have h1P : 1 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h1P0
      have h4P : 4 ∈ P_T := G7_L10_conf.ancIn_subset _ _ (h5_imp_4 h5P0)
      let w : Fin 7 → ℤ := fun v => match v with | 1 => 1 | 4 => -1 | 6 => 1 | _ => 0
      refine hkill w (fun a ha => ?_) ?_
      · set B := cyclicArcF F a.1 a.2
        have hsum : ∑ v ∈ B, w v = (if 1 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_seven]; simp [w]
        rw [hsum]
        by_cases h6B : 6 ∈ B
        · have hE := ha_E10 a ha h6B
          have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
          have h4B : 4 ∈ B := by
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · exact False.elim (h3nP (hsub (by rw [hA]; decide)))
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
            · exact G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)
          have h1nB : 1 ∉ B := fun h1B => by
            have h1anc : 1 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) :=
              G7_L10_conf.ancIn_closed h1B
                (G7_L10_conf.ancIn_closed h4B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
            · rw [hA] at h1anc; exact absurd h1anc (by decide)
            · rw [hA] at h1anc; exact absurd h1anc (by decide)
            · exact h3nP (hsub (by rw [hA]; decide))
            · rw [hA] at h1anc; exact absurd h1anc (by decide)
            · rw [hA] at h1anc; exact absurd h1anc (by decide)
            · rw [hA] at h1anc; exact absurd h1anc (by decide)
            · exact h3nP (hsub (by rw [hA]; decide))
          simp [h1nB, h4B, h6B]
        · have h14 : 1 ∈ B ↔ 4 ∈ B :=
            ⟨fun h1B => hlock ha (Or.inr (Or.inl rfl)) h1B h4P (by decide),
             fun h4B => (hInv_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hexit_in_Xarc ha h4B h6P h6B (by decide))⟩
          by_cases h4B : 4 ∈ B <;> simp [h14, h4B, h6B]
      · have hsum : ∑ v ∈ P_T, w v = (if 1 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_seven]; simp [w]
        rw [hsum]; simp [h1P, h4P, h6P]
    -- Helper: 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ (via hkill_single if 0 ∉ P_T or 1 ∉ P_T!)
    have h2_imp_01 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2P0 => by
      have h2P : 2 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h2P0
      have h01P : 0 ∈ P_T ∧ 1 ∈ P_T := by
        by_contra hno
        refine hkill_single 2 h2P fun a ha h2B => ?_
        by_cases h6B : 6 ∈ cyclicArcF F a.1 a.2
        · have hE := ha_E10 a ha h6B
          have h5P : 5 ∈ P_T := by
            rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · have h2Xa := hXT_in_Xarc (Finset.mem_inter.mp hv).1 h2B
              simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
              rcases hE with ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ <;>
                (rw [hX'] at h2Xa; exact absurd h2Xa (by decide))
            · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
              exact hw5 ▸ hw.2.1
          by_cases h5B : 5 ∈ cyclicArcF F a.1 a.2
          · have h2anc : 2 ∈ G7_L10_conf.ancIn (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) :=
              G7_L10_conf.ancIn_closed h2B
                (G7_L10_conf.ancIn_closed h5B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              (rw [hA] at h2anc; exact absurd h2anc (by decide))
          · have h2Xa := hexit_in_Xarc ha h2B h5P h5B (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ | ⟨hX', _⟩ <;>
              (rw [hX'] at h2Xa; exact absurd h2Xa (by decide))
        · have h2Xa : 2 ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := by
            rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · exact hXT_in_Xarc (Finset.mem_inter.mp hv).1 h2B
            · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
              have h5P : 5 ∈ P_T := hw5 ▸ hw.2.1
              have h5nB : 5 ∉ cyclicArcF F a.1 a.2 := fun h5B => h6B (hlock ha (Or.inr (Or.inr rfl)) h5B h6P (by decide))
              exact hexit_in_Xarc ha h2B h5P h5nB (by decide)
          have ⟨h0B, h1B⟩ := (hInv_parents Finset.sdiff_subset (ha_core a ha)).2.2 h2Xa
          exact hno ⟨harc_sub_P a h0B, harc_sub_P a h1B⟩
      exact ⟨G7_L10_conf.ancIn_closed h01P.1 h2P0 (by decide), G7_L10_conf.ancIn_closed h01P.2 h2P0 (by decide)⟩
    -- Now kill 0 ∈ P₀ ∧ 1 ∈ P₀ using our 4-arc Helly lemma + 4 explicit weights!
    have hnot01 : ¬ (0 ∈ P₀ ∧ 1 ∈ P₀) := by
      rintro ⟨h0P0, h1P0⟩
      have h5P0 : 5 ∈ P₀ := by by_contra hn; exact hnot0n5 ⟨h0P0, hn⟩
      have h4P0 : 4 ∈ P₀ := h5_imp_4 h5P0
      have h3P0 : 3 ∈ P₀ := by by_contra hn; exact hnot15n3 ⟨h1P0, h5P0, hn⟩
      have h0P : 0 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h0P0
      have h1P : 1 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h1P0
      have h3P : 3 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h3P0
      have h4P : 4 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h4P0
      have h5P : 5 ∈ P_T := G7_L10_conf.ancIn_subset _ _ h5P0
      -- In EVERY arc B = cyclicArcF F a.1 a.2:
      --   0 ∈ B ↔ 1 ∈ B (hA_arc_iff!)
      --   If 6 ∈ B: 0 ∉ B and 1 ∉ B! (Since no E10_pair has both 0 and 1!)
      --   If 6 ∉ B: 5 ∉ B; and if 0 ∈ B then 3, 4 ∈ B; if 3 ∈ B then 0 ∈ B; if 4 ∈ B then 1 ∈ B!
      --   Therefore: EVERY arc B falls into ONE of 5 shapes on {0, 3, 4, 5, 6}:
      --     (0) empty on {0, 3, 4, 5, 6}
      --     (1) {0, 3, 4}   (6 ∉ B, 5 ∉ B, 0,1,3,4 ∈ B)
      --     (2) {3, 6}      (6 ∈ B, 0,1,4,5 ∉ B, 3 ∈ B)
      --     (3) {3, 4, 6}   (6 ∈ B, 0,1,5 ∉ B, 3,4 ∈ B)
      --     (4) {4, 5, 6}   (6 ∈ B, 0,1,3 ∉ B, 4,5 ∈ B)
      have harc_classify : ∀ a ∈ 𝒜,
          let B := cyclicArcF F a.1 a.2
          (0 ∉ B ∧ 3 ∉ B ∧ 4 ∉ B ∧ 5 ∉ B ∧ 6 ∉ B) ∨
          (0 ∈ B ∧ 3 ∈ B ∧ 4 ∈ B ∧ 5 ∉ B ∧ 6 ∉ B) ∨
          (0 ∉ B ∧ 3 ∈ B ∧ 4 ∉ B ∧ 5 ∉ B ∧ 6 ∈ B) ∨
          (0 ∉ B ∧ 3 ∈ B ∧ 4 ∈ B ∧ 5 ∉ B ∧ 6 ∈ B) ∨
          (0 ∉ B ∧ 3 ∉ B ∧ 4 ∈ B ∧ 5 ∈ B ∧ 6 ∈ B) := by
        intro a ha; dsimp only; set B := cyclicArcF F a.1 a.2
        have h01B : 0 ∈ B ↔ 1 ∈ B := hA_arc_iff h0P h1P (Or.inl rfl) (Or.inr (Or.inl rfl))
        by_cases h6B : 6 ∈ B
        · have hE := ha_E10 a ha h6B
          have h3anc : 3 ∈ B → 3 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h3B =>
            G7_L10_conf.ancIn_closed h3B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)
          have h4anc : 4 ∈ B → 4 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h4B =>
            G7_L10_conf.ancIn_closed h4B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)
          have h5anc : 5 ∈ B → 5 ∈ G7_L10_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h5B =>
            G7_L10_conf.ancIn_closed h5B (G7_L10_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h6XT h6B)) (by decide)
          have h0nB : 0 ∉ B := fun h0B => by
            have h1B : 1 ∈ B := h01B.mp h0B
            have h3B : 3 ∈ B := hlock ha (Or.inl rfl) h0B h3P (by decide)
            have h4B : 4 ∈ B := hlock ha (Or.inr (Or.inl rfl)) h1B h4P (by decide)
            have h0anc := G7_L10_conf.ancIn_closed h0B (h3anc h3B) (by decide)
            have h1anc := G7_L10_conf.ancIn_closed h1B (h4anc h4B) (by decide)
            simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
            rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
              (rw [hA] at h0anc h1anc; first | exact absurd h0anc (by decide) | exact absurd h1anc (by decide))
          have h1nB : 1 ∉ B := fun h1B => h0nB (h01B.mpr h1B)
          simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · right; right; left
            exact ⟨h0nB, G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide),
              fun h => absurd (hA ▸ h4anc h) (by decide), fun h => absurd (hA ▸ h5anc h) (by decide), h6B⟩
          · right; right; right; left
            exact ⟨h0nB, G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide),
              G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide), fun h => absurd (hA ▸ h5anc h) (by decide), h6B⟩
          · exact False.elim (h1nB (G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)))
          · right; right; right; right
            exact ⟨h0nB, fun h => absurd (hA ▸ h3anc h) (by decide),
              G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide), G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide), h6B⟩
          · exact False.elim (h0nB (G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)))
          · exact False.elim (h0nB (G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)))
          · exact False.elim (h1nB (G7_L10_conf.ancIn_subset B _ (by rw [hA]; decide)))
        · have h5nB : 5 ∉ B := fun h5B => h6B (hlock ha (Or.inr (Or.inr rfl)) h5B h6P (by decide))
          by_cases h0B : 0 ∈ B
          · have h1B : 1 ∈ B := h01B.mp h0B
            right; left
            exact ⟨h0B, hlock ha (Or.inl rfl) h0B h3P (by decide),
              hlock ha (Or.inr (Or.inl rfl)) h1B h4P (by decide), h5nB, h6B⟩
          · have h3nB : 3 ∉ B := fun h3B =>
              h0B ((hInv_parents Finset.sdiff_subset (ha_core a ha)).1 (hexit_in_Xarc ha h3B h6P h6B (by decide)))
            have h4nB : 4 ∉ B := fun h4B =>
              h0B (h01B.mpr ((hInv_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hexit_in_Xarc ha h4B h6P h6B (by decide))))
            exact Or.inl ⟨h0B, h3nB, h4nB, h5nB, h6B⟩
      -- Check if all 4 nonempty shapes appear in 𝒜; if any one is missing, an explicit weight kills it!
      -- Missing (1) {0,3,4}: w = δ_0
      have hex1 : ∃ a ∈ 𝒜, 0 ∈ cyclicArcF F a.1 a.2 ∧ 3 ∈ cyclicArcF F a.1 a.2 ∧ 4 ∈ cyclicArcF F a.1 a.2 ∧
          5 ∉ cyclicArcF F a.1 a.2 ∧ 6 ∉ cyclicArcF F a.1 a.2 := by
        by_contra hno
        refine hkill_single 0 h0P fun a ha h0B => ?_
        rcases harc_classify a ha with ⟨h0n, _⟩ | ⟨_, h3B, h4B, h5n, h6n⟩ | ⟨h0n, _⟩ | ⟨h0n, _⟩ | ⟨h0n, _⟩
        · exact h0n h0B
        · exact hno ⟨a, ha, h0B, h3B, h4B, h5n, h6n⟩
        · exact h0n h0B
        · exact h0n h0B
        · exact h0n h0B
      -- Missing (2) {3,6}: w = (1,0,0,0,-1,0,1)
      have hex2 : ∃ a ∈ 𝒜, 0 ∉ cyclicArcF F a.1 a.2 ∧ 3 ∈ cyclicArcF F a.1 a.2 ∧ 4 ∉ cyclicArcF F a.1 a.2 ∧
          5 ∉ cyclicArcF F a.1 a.2 ∧ 6 ∈ cyclicArcF F a.1 a.2 := by
        by_contra hno
        let w : Fin 7 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
        refine hkill w (fun a ha => ?_) ?_
        · set B := cyclicArcF F a.1 a.2
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_seven]; simp [w]
          rw [hsum]
          rcases harc_classify a ha with ⟨h0, _, h4, _, h6⟩ | ⟨h0, _, h4, _, h6⟩ | ⟨h0, h3, h4, h5, h6⟩ | ⟨h0, _, h4, _, h6⟩ | ⟨h0, _, h4, _, h6⟩
          · simp [B, h0, h4, h6]
          · simp [B, h0, h4, h6]
          · exact False.elim (hno ⟨a, ha, h0, h3, h4, h5, h6⟩)
          · simp [B, h0, h4, h6]
          · simp [B, h0, h4, h6]
        · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_seven]; simp [w]
          rw [hsum]; simp [h0P, h4P, h6P]
      -- Missing (3) {3,4,6}: w = (0,0,0,-1,1,-2,1)
      have hex3 : ∃ a ∈ 𝒜, 0 ∉ cyclicArcF F a.1 a.2 ∧ 3 ∈ cyclicArcF F a.1 a.2 ∧ 4 ∈ cyclicArcF F a.1 a.2 ∧
          5 ∉ cyclicArcF F a.1 a.2 ∧ 6 ∈ cyclicArcF F a.1 a.2 := by
        by_contra hno
        let w : Fin 7 → ℤ := fun v => match v with | 3 => -1 | 4 => 1 | 5 => -2 | 6 => 1 | _ => 0
        refine hkill w (fun a ha => ?_) ?_
        · set B := cyclicArcF F a.1 a.2
          have hsum : ∑ v ∈ B, w v = (if 3 ∈ B then -1 else 0) + (if 4 ∈ B then 1 else 0) +
              (if 5 ∈ B then -2 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_seven]; simp [w]
          rw [hsum]
          rcases harc_classify a ha with ⟨_, h3, h4, h5, h6⟩ | ⟨_, h3, h4, h5, h6⟩ | ⟨_, h3, h4, h5, h6⟩ | ⟨h0, h3, h4, h5, h6⟩ | ⟨_, h3, h4, h5, h6⟩
          · simp [B, h3, h4, h5, h6]
          · simp [B, h3, h4, h5, h6]
          · simp [B, h3, h4, h5, h6]
          · exact False.elim (hno ⟨a, ha, h0, h3, h4, h5, h6⟩)
          · simp [B, h3, h4, h5, h6]
        · have hsum : ∑ v ∈ P_T, w v = (if 3 ∈ P_T then -1 else 0) + (if 4 ∈ P_T then 1 else 0) +
              (if 5 ∈ P_T then -2 else 0) + (if 6 ∈ P_T then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_seven]; simp [w]
          rw [hsum]; simp [h3P, h4P, h5P, h6P]
      -- Missing (4) {4,5,6}: w = (1,0,0,-1,0,0,1)
      have hex4 : ∃ a ∈ 𝒜, 0 ∉ cyclicArcF F a.1 a.2 ∧ 3 ∉ cyclicArcF F a.1 a.2 ∧ 4 ∈ cyclicArcF F a.1 a.2 ∧
          5 ∈ cyclicArcF F a.1 a.2 ∧ 6 ∈ cyclicArcF F a.1 a.2 := by
        by_contra hno
        let w : Fin 7 → ℤ := fun v => match v with | 0 => 1 | 3 => -1 | 6 => 1 | _ => 0
        refine hkill w (fun a ha => ?_) ?_
        · set B := cyclicArcF F a.1 a.2
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 3 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_seven]; simp [w]
          rw [hsum]
          rcases harc_classify a ha with ⟨h0, h3, _, _, h6⟩ | ⟨h0, h3, _, _, h6⟩ | ⟨h0, h3, _, _, h6⟩ | ⟨h0, h3, _, _, h6⟩ | ⟨h0, h3, h4, h5, h6⟩
          · simp [B, h0, h3, h6]
          · simp [B, h0, h3, h6]
          · simp [B, h0, h3, h6]
          · simp [B, h0, h3, h6]
          · exact False.elim (hno ⟨a, ha, h0, h3, h4, h5, h6⟩)
        · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 3 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_seven]; simp [w]
          rw [hsum]; simp [h0P, h3P, h6P]
      -- All 4 shapes exist → map vertices 0,3,4,5,6 to their unique blocks and invoke `no_four_circle_arcs`!
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h0P) with ⟨rA, _, h0rA⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h3P) with ⟨r3, _, h3r3⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h4P) with ⟨r4, _, h4r4⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h5P) with ⟨r5, _, h5r5⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h6P) with ⟨r6, _, h6r6⟩
      have hmem_iff : ∀ {v : Fin 7} {rv : Fin (L + 1)} (hvr : v ∈ F rv) (a : Fin (L + 1) × ℕ),
          v ∈ cyclicArcF F a.1 a.2 ↔ rv ∈ (Finset.range a.2).image (fun t => a.1 + finNat L t) := by
        intro v rv hvr a
        constructor
        · intro hvA
          rcases Finset.mem_biUnion.mp hvA with ⟨r, hr, hvFr⟩
          have hreq : r = rv := by by_contra hne; exact Finset.disjoint_left.mp (hFd r rv hne) hvFr hvr
          exact hreq ▸ hr
        · intro hrv; exact Finset.mem_biUnion.mpr ⟨rv, hrv, hvr⟩
      rcases hex1 with ⟨a1, ha1, h10, h13, h14, h15, h16⟩
      rcases hex2 with ⟨a2, ha2, h20, h23, h24, h25, h26⟩
      rcases hex3 with ⟨a3, ha3, h30, h33, h34, h35, h36⟩
      rcases hex4 with ⟨a4, ha4, h40, h43, h44, h45, h46⟩
      exact no_four_circle_arcs rA r3 r4 r5 r6
        ⟨a1.1, a1.2, (ha_len a1 ha1).1, (ha_len a1 ha1).2,
          (hmem_iff h0rA a1).mp h10, (hmem_iff h3r3 a1).mp h13, (hmem_iff h4r4 a1).mp h14,
          fun h => h15 ((hmem_iff h5r5 a1).mpr h), fun h => h16 ((hmem_iff h6r6 a1).mpr h)⟩
        ⟨a2.1, a2.2, (ha_len a2 ha2).1, (ha_len a2 ha2).2,
          (hmem_iff h3r3 a2).mp h23, (hmem_iff h6r6 a2).mp h26,
          fun h => h20 ((hmem_iff h0rA a2).mpr h), fun h => h24 ((hmem_iff h4r4 a2).mpr h),
          fun h => h25 ((hmem_iff h5r5 a2).mpr h)⟩
        ⟨a4.1, a4.2, (ha_len a4 ha4).1, (ha_len a4 ha4).2,
          (hmem_iff h4r4 a4).mp h44, (hmem_iff h5r5 a4).mp h45, (hmem_iff h6r6 a4).mp h46,
          fun h => h40 ((hmem_iff h0rA a4).mpr h), fun h => h43 ((hmem_iff h3r3 a4).mpr h)⟩
        ⟨a3.1, a3.2, (ha_len a3 ha3).1, (ha_len a3 ha3).2,
          (hmem_iff h3r3 a3).mp h33, (hmem_iff h4r4 a3).mp h34, (hmem_iff h6r6 a3).mp h36,
          fun h => h30 ((hmem_iff h0rA a3).mpr h), fun h => h35 ((hmem_iff h5r5 a3).mpr h)⟩
    -- Now remaining cases for 6 ∈ P₀: 2 ∉ P₀, ¬(0∈P₀∧1∈P₀), etc. → must be in E10_pairs!
    have h2nP0 : 2 ∉ P₀ := fun h2 => hnot01 (h2_imp_01 h2)
    have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G7_L10_conf.subset_ancIn hX h)
    have h0_imp_3 : 0 ∈ P₀ → 3 ∈ P₀ := fun h0P0 => by
      rcases G7_L10_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (h0nXT (Finset.mem_inter.mp hv).1)
      · have hw23 : w = 2 ∨ w = 3 := g7_dir_from_0 hw.2.2
        rcases hw23 with rfl | rfl
        · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
    have h1_imp_4 : 1 ∈ P₀ → 4 ∈ P₀ := fun h1P0 => by
      rcases G7_L10_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (h1nXT (Finset.mem_inter.mp hv).1)
      · have hw24 : w = 2 ∨ w = 4 := g7_dir_from_1 hw.2.2
        rcases hw24 with rfl | rfl
        · exact False.elim (h2nP0 (G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
    have h3X_imp_0 : 3 ∈ X_T → 0 ∈ P₀ := fun h3XT => by
      by_contra h0nP0
      have h0nP : 0 ∉ P_T := fun h => h0nP0 (G7_L10_conf.ancIn_closed h (G7_L10_conf.subset_ancIn hX h3XT) (by decide))
      exact hkill_single 3 (hX h3XT) fun a ha h3B =>
        h0nP (harc_sub_P a ((hInv_parents Finset.sdiff_subset (ha_core a ha)).1 (hXT_in_Xarc h3XT h3B)))
    have h4X_imp_1 : 4 ∈ X_T → 1 ∈ P₀ := fun h4XT => by
      by_contra h1nP0
      have h1nP : 1 ∉ P_T := fun h => h1nP0 (G7_L10_conf.ancIn_closed h (G7_L10_conf.subset_ancIn hX h4XT) (by decide))
      exact hkill_single 4 (hX h4XT) fun a ha h4B =>
        h1nP (harc_sub_P a ((hInv_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hXT_in_Xarc h4XT h4B)))
    have hn5_imp_3 : 5 ∉ P₀ → 3 ∈ P₀ := fun h5nP0 => by
      by_contra h3nP0
      have h3nP : 3 ∉ P_T := fun h => h3nP0 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      have h5nP : 5 ∉ P_T := fun h => h5nP0 (G7_L10_conf.ancIn_closed h h6P0 (by decide))
      refine hkill_single 6 h6P fun a ha h6B => ?_
      have hE := ha_E10 a ha h6B
      have hsub := Finset.Subset.trans (G7_L10_conf.ancIn_subset (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
      simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
      rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h5nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
      · exact h3nP (hsub (by rw [hA]; decide))
    have hmemP0 : ∀ v : Fin 7, v ∈ P₀ ↔
        (v = 0 ∧ 0 ∈ P₀) ∨ (v = 1 ∧ 1 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨
        (v = 4 ∧ 4 ∈ P₀) ∨ (v = 5 ∧ 5 ∈ P₀) ∨ v = 6 := fun v => by
      fin_cases v <;> simp [h2nP0, h6P0]
    have hmemXT : ∀ v : Fin 7, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 6 := fun v => by
      fin_cases v <;> simp [h0nXT, h1nXT, h5nXT, h2nXT, h6XT]
    apply hnotInv; unfold Inv10; rw [Finset.inter_eq_left.mpr hX]; right; right
    change (X_T, P₀) ∈ E10_pairs
    by_cases h5 : 5 ∈ P₀
    · have h4 : 4 ∈ P₀ := h5_imp_4 h5
      by_cases h3 : 3 ∈ P₀
      · have h0 : 0 ∈ P₀ := by by_contra hn; exact hnot35n0 ⟨h3, h5, hn⟩
        have h1 : 1 ∉ P₀ := fun h => hnot01 ⟨h0, h⟩
        have h4X : 4 ∉ X_T := fun h => h1 (h4X_imp_1 h)
        have hP0eq : P₀ = {0, 3, 4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
        by_cases h3X : 3 ∈ X_T
        · have hXeq : X_T = {3, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [hXeq, hP0eq]; decide
        · have hXeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [hXeq, hP0eq]; decide
      · have h0 : 0 ∉ P₀ := fun h => h3 (h0_imp_3 h)
        have h1 : 1 ∉ P₀ := fun h => hnot15n3 ⟨h, h5, h3⟩
        have h3X : 3 ∉ X_T := fun h => h3 (G7_L10_conf.subset_ancIn hX h)
        have h4X : 4 ∉ X_T := fun h => h1 (h4X_imp_1 h)
        have hP0eq : P₀ = {4, 5, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
        have hXeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
        rw [hXeq, hP0eq]; decide
    · have h3 : 3 ∈ P₀ := hn5_imp_3 h5
      have h0 : 0 ∉ P₀ := fun h => hnot0n5 ⟨h, h5⟩
      have h3X : 3 ∉ X_T := fun h => h0 (h3X_imp_0 h)
      by_cases h4 : 4 ∈ P₀
      · by_cases h1 : 1 ∈ P₀
        · have hP0eq : P₀ = {1, 3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
          by_cases h4X : 4 ∈ X_T
          · have hXeq : X_T = {4, 6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [hXeq, hP0eq]; decide
          · have hXeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [hXeq, hP0eq]; decide
        · have h4X : 4 ∉ X_T := fun h => h1 (h4X_imp_1 h)
          have hP0eq : P₀ = {3, 4, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
          have hXeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [hXeq, hP0eq]; decide
      · have h1 : 1 ∉ P₀ := fun h => h4 (h1_imp_4 h)
        have h4X : 4 ∉ X_T := fun h => h4 (G7_L10_conf.subset_ancIn hX h)
        have hP0eq : P₀ = {3, 6} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h1, h3, h4, h5]
        have hXeq : X_T = {6} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
        rw [hXeq, hP0eq]; decide
  · -- Case 1: 6 ∉ P₀ → Clause 2!
    have h6nXT : 6 ∉ X_T := fun h => h6P0 (G7_L10_conf.subset_ancIn hX h)
    have h5nP0 : 5 ∉ P₀ := fun h5 => by
      have := g7_mem_ancIn_5_imp (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX] at this
      exact (this h5).elim h5nXT h6nXT
    have h234_in_XT : ∀ u : Fin 7, (u = 2 ∨ u = 3 ∨ u = 4) → u ∈ P₀ → u ∈ X_T := by
      intro u hu3 huP0
      rcases G7_L10_conf.mem_ancIn_iff.mp huP0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact (Finset.mem_inter.mp hv).1
      · exfalso
        have hwA : w ∈ P₀ := G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
        rcases hu3 with rfl | rfl | rfl
        · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
          exact h5nP0 (hw5 ▸ hwA)
        · have hw6 : w = 6 := g7_dir_from_3 hw.2.2
          exact h6P0 (hw6 ▸ hwA)
        · have hw6 : w = 6 := g7_dir_from_4 hw.2.2
          exact h6P0 (hw6 ▸ hwA)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      by_contra h0n
      have h0nP : 0 ∉ P_T := fun h => h0n (G7_L10_conf.ancIn_closed h h3 (by decide))
      have h3XT := h234_in_XT 3 (Or.inr (Or.inl rfl)) h3
      exact hkill_single 3 (hX h3XT) fun a ha h3B =>
        h0nP (harc_sub_P a ((hInv_parents Finset.sdiff_subset (ha_core a ha)).1 (hXT_in_Xarc h3XT h3B)))
    have h41 : 4 ∈ P₀ → 1 ∈ P₀ := fun h4 => by
      by_contra h1n
      have h1nP : 1 ∉ P_T := fun h => h1n (G7_L10_conf.ancIn_closed h h4 (by decide))
      have h4XT := h234_in_XT 4 (Or.inr (Or.inr rfl)) h4
      exact hkill_single 4 (hX h4XT) fun a ha h4B =>
        h1nP (harc_sub_P a ((hInv_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hXT_in_Xarc h4XT h4B)))
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      by_contra hno
      have h2XT := h234_in_XT 2 (Or.inl rfl) h2
      exact hkill_single 2 (hX h2XT) fun a ha h2B => by
        have ⟨h0B, h1B⟩ := (hInv_parents Finset.sdiff_subset (ha_core a ha)).2.2 (hXT_in_Xarc h2XT h2B)
        exact hno ⟨G7_L10_conf.ancIn_closed (harc_sub_P a h0B) h2 (by decide),
                   G7_L10_conf.ancIn_closed (harc_sub_P a h1B) h2 (by decide)⟩
    have h01 : 0 ∈ P₀ ∨ 1 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
      have hxA : x ∈ P₀ := G7_L10_conf.subset_ancIn hX hx
      fin_cases x
      · exact False.elim (h0nXT hx)
      · exact False.elim (h1nXT hx)
      · exact Or.inl (h201 hxA).1
      · exact Or.inl (h30 hxA)
      · exact Or.inr (h41 hxA)
      · exact False.elim (h5nP0 hxA)
      · exact False.elim (h6P0 hxA)
    apply hnotInv; unfold Inv10; rw [Finset.inter_eq_left.mpr hX]; right; left
    exact ⟨h6P0, h5nP0, h0nXT, h1nXT, h30, h41, h201, h01⟩

/-! #### 4G. Preservation of `Inv10` under `tnGenMCT` -/

private lemma mem_interToU_iff {A B : Finset (Fin 7)} {v : Fin 7} :
    v ∈ interToU G7_L10_conf A B ↔ v ∈ A ∧ ∃ w ∈ B, G7_L10_conf.dir v w := by
  simp [interToU]

private lemma inv10_genMCT {X_T P_T L M R S : Finset (Fin 7)}
    (hX : X_T ⊆ P_T) (hL : L ⊆ P_T) (hM : M ⊆ P_T) (hR : R ⊆ P_T)
    (hdLM : Disjoint L M) (_hdLR : Disjoint L R) (hdMR : Disjoint M R)
    (hlLM : NoCrossLatent G7_L10_conf L M) (_hlLR : NoCrossLatent G7_L10_conf L R)
    (hlMR : NoCrossLatent G7_L10_conf M R)
    (_hlWL : NoCrossLatent G7_L10_conf (P_T \ (L ∪ M ∪ R)) L)
    (hlWM : NoCrossLatent G7_L10_conf (P_T \ (L ∪ M ∪ R)) M)
    (_hlWR : NoCrossLatent G7_L10_conf (P_T \ (L ∪ M ∪ R)) R)
    (hS : S ⊆ P_T \ (L ∪ M ∪ R)) (hMX : Disjoint M X_T)
    (_h1 : ∀ u ∈ L, ∀ w ∈ R, ¬ G7_L10_conf.dir u w)
    (_h2 : ∀ u ∈ R, ∀ w ∈ L, ¬ G7_L10_conf.dir u w)
    (h3 : ∀ u ∈ M, ∀ w ∈ L, ¬ G7_L10_conf.dir u w)
    (_h4 : ∀ u ∈ R, ∀ w ∈ M, ¬ G7_L10_conf.dir u w)
    (h5 : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G7_L10_conf.dir u w)
    (_h6 : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G7_L10_conf.dir p u)
    (hp1 : Inv10 ((interToU G7_L10_conf L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G7_L10_conf M R) (L ∪ M))
    (hp2 : Inv10 (interToU G7_L10_conf R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R))
    (_hp3 : Inv10 ((interToU G7_L10_conf L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
      (interToU G7_L10_conf R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T))) (L ∪ M ∪ R))
    (hp4 : Inv10 (X_T ∪ interToU G7_L10_conf L M ∪ S) (P_T \ M)) :
    Inv10 X_T P_T := by
  set W := P_T \ (L ∪ M ∪ R)
  set X1 := (interToU G7_L10_conf L W ∪ (L ∩ X_T)) ∪ interToU G7_L10_conf M R
  set X2 := interToU G7_L10_conf R W ∪ (R ∩ X_T)
  set X4 := X_T ∪ interToU G7_L10_conf L M ∪ S
  have hX4_sub : X4 ⊆ P_T \ M := by
    intro v hv
    simp only [X4, Finset.mem_union] at hv
    rcases hv with (hvX | hvLM) | hvS
    · exact Finset.mem_sdiff.mpr ⟨hX hvX, Finset.disjoint_right.mp hMX hvX⟩
    · have hvL : v ∈ L := (mem_interToU_iff.mp hvLM).1
      exact Finset.mem_sdiff.mpr ⟨hL hvL, Finset.disjoint_left.mp hdLM hvL⟩
    · have hvW := hS hvS
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvW).1, fun hvM =>
        (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))⟩
  have hXT_sub_X4 : X_T ⊆ X4 := Finset.subset_union_left.trans Finset.subset_union_left
  have hp4_XT : Inv10 X_T (P_T \ M) := inv10_r1 hX4_sub hXT_sub_X4 hp4
  have hX1_sub : X1 ⊆ L ∪ M := by
    intro v hv; simp only [X1, Finset.mem_union, Finset.mem_inter] at hv
    rcases hv with (h | ⟨h, _⟩) | h
    · exact Finset.mem_union_left _ (mem_interToU_iff.mp h).1
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (mem_interToU_iff.mp h).1
  have hX2_sub : X2 ⊆ M ∪ R := by
    intro v hv; simp only [X2, Finset.mem_union, Finset.mem_inter] at hv
    rcases hv with h | ⟨h, _⟩
    · exact Finset.mem_union_right _ (mem_interToU_iff.mp h).1
    · exact Finset.mem_union_right _ h
  have hp1_not015 := inv10_not_mem_X hp1
  rw [Finset.inter_eq_left.mpr hX1_sub] at hp1_not015
  have hp4_not015 := inv10_not_mem_X hp4
  rw [Finset.inter_eq_left.mpr hX4_sub] at hp4_not015
  set P₀ := G7_L10_conf.ancIn P_T X_T
  by_cases hM0 : Disjoint M P₀
  · -- If M ∩ P₀ = ∅, then ancIn P_T X_T = ancIn (P_T \ M) X_T, so hp4_XT immediately gives Inv10 X_T P_T!
    have hanc_eq : G7_L10_conf.ancIn P_T X_T = G7_L10_conf.ancIn (P_T \ M) X_T := by
      apply Finset.Subset.antisymm
      · intro u hu
        rcases G7_L10_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
        have hlift : ∀ a, Relation.ReflTransGen (G7_L10_conf.dirIn P_T) a v →
            a ∈ P_T \ M ∧ Relation.ReflTransGen (G7_L10_conf.dirIn (P_T \ M)) a v := by
          intro a hp'
          induction hp' using Relation.ReflTransGen.head_induction_on with
          | refl =>
            have hvPM : v ∈ P_T \ M := Finset.mem_sdiff.mpr
              ⟨(Finset.mem_inter.mp hv).2, Finset.disjoint_right.mp hMX (Finset.mem_inter.mp hv).1⟩
            exact ⟨hvPM, Relation.ReflTransGen.refl⟩
          | @head p q hpq hqv ih =>
            have hpA : p ∈ P₀ := G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hpq.1, Relation.ReflTransGen.head hpq hqv⟩
            have hpPM : p ∈ P_T \ M := Finset.mem_sdiff.mpr ⟨hpq.1, Finset.disjoint_right.mp hM0 hpA⟩
            exact ⟨hpPM, Relation.ReflTransGen.head ⟨hpPM, ih.1, hpq.2.2⟩ ih.2⟩
        rcases hlift u hp with ⟨huPM, hpPM⟩
        have hvPM : v ∈ X_T ∩ (P_T \ M) := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2, Finset.disjoint_right.mp hMX (Finset.mem_inter.mp hv).1⟩⟩
        exact G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hvPM, huPM, hpPM⟩
      · exact g7_ancIn_mono_P Finset.sdiff_subset
    unfold Inv10 at hp4_XT ⊢
    rw [Finset.inter_eq_left.mpr (hXT_sub_X4.trans hX4_sub)] at hp4_XT
    rw [Finset.inter_eq_left.mpr hX, hanc_eq]; exact hp4_XT
  · -- M ∩ P₀ is nonempty! Find m ∈ M ∩ P₀ with an outgoing edge m → r ∈ R!
    have hex_m : ∃ m ∈ M ∩ P₀, ∃ r ∈ R, G7_L10_conf.dir m r := by
      rw [Finset.not_disjoint_iff] at hM0
      obtain ⟨m₀, hm₀M, hm₀P0⟩ := hM0
      rcases G7_L10_conf.mem_ancIn_iff.mp hm₀P0 with ⟨v, hv, _, hp⟩
      have hwalk : ∀ a, Relation.ReflTransGen (G7_L10_conf.dirIn P_T) a v → a ∈ M →
          ∃ m ∈ M ∩ P₀, ∃ r ∈ R, G7_L10_conf.dir m r := by
        intro a hp' haM
        induction hp' using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (Finset.disjoint_left.mp hMX haM (Finset.mem_inter.mp hv).1)
        | @head p q hpq hqv ih =>
          by_cases hqM : q ∈ M
          · exact ih hqM
          · have hqR : q ∈ R := by
              by_contra hqNotR
              by_cases hqL : q ∈ L
              · exact h3 p haM q hqL hpq.2.2
              · have hqW : q ∈ W := Finset.mem_sdiff.mpr ⟨hpq.2.1, fun hU => by
                  simp only [Finset.mem_union] at hU
                  rcases hU with (h | h) | h; exact hqL h; exact hqM h; exact hqNotR h⟩
                exact h5 p haM q hqW hpq.2.2
            exact ⟨p, Finset.mem_inter.mpr ⟨haM,
              G7_L10_conf.mem_ancIn_iff.mpr ⟨v, hv, hpq.1, Relation.ReflTransGen.head hpq hqv⟩⟩,
              q, hqR, hpq.2.2⟩
      exact hwalk m₀ hp hm₀M
    obtain ⟨m, hmMP0, r, hrR, hmr⟩ := hex_m
    have hmM : m ∈ M := (Finset.mem_inter.mp hmMP0).1
    have hmP0 : m ∈ P₀ := (Finset.mem_inter.mp hmMP0).2
    have hmX1 : m ∈ X1 := Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨hmM, r, hrR, hmr⟩)
    -- Helper: if u ∈ {0, 1, 2} ∩ M and v ∈ {0, 1, 2} ∩ P_T, then v ∈ M (by NoCrossLatent)!
    have hA_in_M : ∀ {u v : Fin 7}, u ∈ M → v ∈ P_T → (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) → v ∈ M := by
      intro u v huM hvP hu3 hv3
      by_contra hvNotM
      have hdis : ∀ B : Finset (Fin 7), NoCrossLatent G7_L10_conf B M → v ∈ B → False := fun B hl hvB => by
        have hnb := g7_noCrossLatent_A hl v hvB hv3 u huM
        rcases hu3 with rfl | rfl | rfl; exact hnb.1 rfl; exact hnb.2.1 rfl; exact hnb.2.2 rfl
      by_cases hvL : v ∈ L
      · exact hdis L hlLM hvL
      · by_cases hvR : v ∈ R
        · exact hdis R (fun u' ⟨h1', h2'⟩ => hlMR u' ⟨h2', h1'⟩) hvR
        · have hvW : v ∈ W := Finset.mem_sdiff.mpr ⟨hvP, fun hU => by
            simp only [Finset.mem_union] at hU
            rcases hU with (h | h) | h; exact hvL h; exact hvNotM h; exact hvR h⟩
          exact hdis W hlWM hvW
    -- Only m ∈ {2, 3, 4} is possible!
    have hm234 : m = 2 ∨ m = 3 ∨ m = 4 := by
      fin_cases m
      · exact False.elim (hp1_not015.1 hmX1)
      · exact False.elim (hp1_not015.2.1 hmX1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (hp1_not015.2.2 hmX1)
      · exfalso; fin_cases r <;> simp [G7_L10_conf] at hmr
    -- Helper: Inv10Core parents
    have hInv_parents : ∀ {X' P' : Finset (Fin 7)}, X' ⊆ P' → Inv10Core X' (G7_L10_conf.ancIn P' X') →
        (3 ∈ X' → 0 ∈ P') ∧ (4 ∈ X' → 1 ∈ P') ∧ (2 ∈ X' → 0 ∈ P' ∧ 1 ∈ P') :=
      fun hsub hi => inv10Core_parents hsub hi
    have hp1' : Inv10Core X1 (G7_L10_conf.ancIn (L ∪ M) X1) := by
      simpa [Inv10, Finset.inter_eq_left.mpr hX1_sub] using hp1
    have hp2' : Inv10Core X2 (G7_L10_conf.ancIn (M ∪ R) X2) := by
      simpa [Inv10, Finset.inter_eq_left.mpr hX2_sub] using hp2
    have hp4' : Inv10Core X4 (G7_L10_conf.ancIn (P_T \ M) X4) := by
      simpa [Inv10, Finset.inter_eq_left.mpr hX4_sub] using hp4
    rcases hm234 with rfl | rfl | rfl
    · -- m = 2: r = 5 ∈ R! Since 2 ∈ P₀, 5 ∈ P₀; 5 ∉ X_T (since hp4_not015.2.2) so 6 ∈ X_T!
      exfalso
      have hr5 : r = 5 := g7_dir_from_2 hmr
      subst hr5
      have h5nXT : 5 ∉ X_T := fun h => hp4_not015.2.2 (hXT_sub_X4 h)
      -- 5 ∈ R, and 2 ∈ P₀ reaches X_T via 5 → 6 (so 6 ∈ X_T)
      have h6XT : 6 ∈ X_T := by
        rcases G7_L10_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
          subst hw5
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, hp''⟩
          · exact False.elim (h5nXT (Finset.mem_inter.mp hv).1)
          · have hz6 : z = 6 := g7_dir_from_5 hz.2.2
            subst hz6
            rcases Relation.ReflTransGen.cases_head hp'' with rfl | ⟨y, hy, _⟩
            · exact (Finset.mem_inter.mp hv).1
            · exact False.elim (g7_dir_from_6 hy.2.2)
      have h6R : 6 ∈ R := by
        by_contra h6nR
        have h6W : 6 ∈ W := by
          have h6P := hX h6XT
          have h6nM : 6 ∉ M := Finset.disjoint_right.mp hMX h6XT
          have h6nL : 6 ∉ L := fun h6L => _h2 5 hrR 6 h6L (by decide)
          exact Finset.mem_sdiff.mpr ⟨h6P, fun hU => by
            simp only [Finset.mem_union] at hU
            rcases hU with (h | h) | h; exact h6nL h; exact h6nM h; exact h6nR h⟩
        have h5X2 : 5 ∈ X2 := Finset.mem_union_left _ (mem_interToU_iff.mpr ⟨hrR, 6, h6W, by decide⟩)
        have h2n := inv10_not_mem_X hp2
        rw [Finset.inter_eq_left.mpr hX2_sub] at h2n
        exact h2n.2.2 h5X2
      have h6X2 : 6 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h6R, h6XT⟩)
      have h2anc2 : 2 ∈ G7_L10_conf.ancIn (M ∪ R) X2 :=
        G7_L10_conf.ancIn_closed (Finset.mem_union_left _ hmM)
          (G7_L10_conf.ancIn_closed (Finset.mem_union_right _ hrR)
            (G7_L10_conf.subset_ancIn hX2_sub h6X2) (by decide)) (by decide)
      have h6anc2 : 6 ∈ G7_L10_conf.ancIn (M ∪ R) X2 := G7_L10_conf.subset_ancIn hX2_sub h6X2
      rcases hp2' with h1' | ⟨h6n, _⟩ | hE
      · rw [h1'] at h6X2; exact Finset.notMem_empty _ h6X2
      · exact h6n h6anc2
      · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
        rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ <;>
          (rw [hA] at h2anc2; exact absurd h2anc2 (by decide))
    · -- m = 3: r = 6 ∈ R ∩ X_T!
      have hr6 : r = 6 := g7_dir_from_3 hmr
      subst hr6
      have h6XT : 6 ∈ X_T := by
        rcases G7_L10_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw6 : w = 6 := g7_dir_from_3 hw.2.2
          subst hw6
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨y, hy, _⟩
          · exact (Finset.mem_inter.mp hv).1
          · exact False.elim (g7_dir_from_6 hy.2.2)
      have h0LM : 0 ∈ L ∪ M := (hInv_parents hX1_sub hp1').1 hmX1
      have h0M : 0 ∈ M := (Finset.mem_union.mp h0LM).resolve_left fun h0L =>
        hp4_not015.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h0L, 3, hmM, by decide⟩)))
      have h6X2 : 6 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrR, h6XT⟩)
      have h0anc2 : 0 ∈ G7_L10_conf.ancIn (M ∪ R) X2 :=
        G7_L10_conf.ancIn_closed (Finset.mem_union_left _ h0M)
          (G7_L10_conf.ancIn_closed (Finset.mem_union_left _ hmM)
            (G7_L10_conf.subset_ancIn hX2_sub h6X2) (by decide)) (by decide)
      -- In hp2', 6 ∈ X2 and 0 ∈ ancIn (M ∪ R) X2 → ancIn (M ∪ R) X2 = {0, 3, 4, 5, 6}!
      have hp2_A : G7_L10_conf.ancIn (M ∪ R) X2 = {0, 3, 4, 5, 6} := by
        rcases hp2' with h1' | ⟨h6n, _⟩ | hE
        · rw [h1'] at h6X2; exact False.elim (Finset.notMem_empty _ h6X2)
        · exact False.elim (h6n (G7_L10_conf.subset_ancIn hX2_sub h6X2))
        · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · rw [hA] at h0anc2; exact absurd h0anc2 (by decide)
          · rw [hA] at h0anc2; exact absurd h0anc2 (by decide)
          · rw [hA] at h0anc2; exact absurd h0anc2 (by decide)
          · rw [hA] at h0anc2; exact absurd h0anc2 (by decide)
          · exact hA
          · exact hA
          · rw [hA] at h0anc2; exact absurd h0anc2 (by decide)
      have h5MR : 5 ∈ M ∪ R := G7_L10_conf.ancIn_subset _ _ (by rw [hp2_A]; decide)
      have h5R : 5 ∈ R := (Finset.mem_union.mp h5MR).resolve_left fun h5M =>
        hp1_not015.2.2 (Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h5M, 6, hrR, by decide⟩))
      -- In hp4' (on P_T \ M): 6 ∈ X4, 5 ∈ R ⊆ P_T \ M, 3 ∈ M (∉ P_T \ M)!
      -- So 5 ∈ ancIn (P_T \ M) X4 and 3 ∉ ancIn (P_T \ M) X4 → (X4, ancIn (P_T \ M) X4) = ({6}, {4, 5, 6})!
      have h6X4 : 6 ∈ X4 := hXT_sub_X4 h6XT
      have h5PM : 5 ∈ P_T \ M := Finset.mem_sdiff.mpr ⟨hR h5R, Finset.disjoint_right.mp hdMR h5R⟩
      have h5anc4 : 5 ∈ G7_L10_conf.ancIn (P_T \ M) X4 :=
        G7_L10_conf.ancIn_closed h5PM (G7_L10_conf.subset_ancIn hX4_sub h6X4) (by decide)
      have h3nanc4 : 3 ∉ G7_L10_conf.ancIn (P_T \ M) X4 := fun h =>
        (Finset.mem_sdiff.mp (G7_L10_conf.ancIn_subset _ _ h)).2 hmM
      have hp4_eq : X4 = {6} ∧ G7_L10_conf.ancIn (P_T \ M) X4 = {4, 5, 6} := by
        rcases hp4' with h1' | ⟨h6n, _⟩ | hE
        · rw [h1'] at h6X4; exact False.elim (Finset.notMem_empty _ h6X4)
        · exact False.elim (h6n (G7_L10_conf.subset_ancIn hX4_sub h6X4))
        · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨hX', hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · rw [hA] at h5anc4; exact absurd h5anc4 (by decide)
          · rw [hA] at h5anc4; exact absurd h5anc4 (by decide)
          · rw [hA] at h5anc4; exact absurd h5anc4 (by decide)
          · exact ⟨hX', hA⟩
          · exact False.elim (h3nanc4 (by rw [hA]; decide))
          · exact False.elim (h3nanc4 (by rw [hA]; decide))
          · rw [hA] at h5anc4; exact absurd h5anc4 (by decide)
      have h4MR : 4 ∈ M ∪ R := G7_L10_conf.ancIn_subset _ _ (by rw [hp2_A]; decide)
      have h4PM : 4 ∈ P_T \ M := G7_L10_conf.ancIn_subset _ _ (by rw [hp4_eq.2]; decide)
      have h4R : 4 ∈ R := (Finset.mem_union.mp h4MR).resolve_left (Finset.mem_sdiff.mp h4PM).2
      have h1nP : 1 ∉ P_T := fun h1P => by
        have h1M : 1 ∈ M := hA_in_M h0M h1P (Or.inl rfl) (Or.inr (Or.inl rfl))
        exact hp1_not015.2.1 (Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h1M, 4, h4R, by decide⟩))
      have h2nP : 2 ∉ P_T := fun h2P => by
        have h2M : 2 ∈ M := hA_in_M h0M h2P (Or.inl rfl) (Or.inr (Or.inr rfl))
        have h2anc2 : 2 ∈ G7_L10_conf.ancIn (M ∪ R) X2 :=
          G7_L10_conf.ancIn_closed (Finset.mem_union_left _ h2M)
            (G7_L10_conf.ancIn_closed (Finset.mem_union_right _ h5R)
              (G7_L10_conf.subset_ancIn hX2_sub h6X2) (by decide)) (by decide)
        rw [hp2_A] at h2anc2; exact absurd h2anc2 (by decide)
      -- Therefore X_T = {6} and P₀ = {0, 3, 4, 5, 6}!
      have hXTeq : X_T = {6} := Finset.Subset.antisymm (hp4_eq.1 ▸ hXT_sub_X4) (Finset.singleton_subset_iff.mpr h6XT)
      have hP0eq : P₀ = {0, 3, 4, 5, 6} := by
        apply Finset.Subset.antisymm
        · intro v hv
          have hvP := G7_L10_conf.ancIn_subset _ _ hv
          fin_cases v
          · decide
          · exact False.elim (h1nP hvP)
          · exact False.elim (h2nP hvP)
          · decide
          · decide
          · decide
          · decide
        · intro v hv
          have h6P0 : 6 ∈ P₀ := G7_L10_conf.subset_ancIn hX h6XT
          have h3P0' : 3 ∈ P₀ := G7_L10_conf.ancIn_closed (hM hmM) h6P0 (by decide)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl
          · exact G7_L10_conf.ancIn_closed (hM h0M) h3P0' (by decide)
          · exact h3P0'
          · exact G7_L10_conf.ancIn_closed (hR h4R) h6P0 (by decide)
          · exact G7_L10_conf.ancIn_closed (hR h5R) h6P0 (by decide)
          · exact h6P0
      unfold Inv10; rw [Finset.inter_eq_left.mpr hX]; right; right; change (X_T, P₀) ∈ E10_pairs; rw [hXTeq, hP0eq]; decide
    · -- m = 4: r = 6 ∈ R ∩ X_T!
      have hr6 : r = 6 := g7_dir_from_4 hmr
      subst hr6
      have h6XT : 6 ∈ X_T := by
        rcases G7_L10_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw6 : w = 6 := g7_dir_from_4 hw.2.2
          subst hw6
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨y, hy, _⟩
          · exact (Finset.mem_inter.mp hv).1
          · exact False.elim (g7_dir_from_6 hy.2.2)
      have h1LM : 1 ∈ L ∪ M := (hInv_parents hX1_sub hp1').2.1 hmX1
      have h1M : 1 ∈ M := (Finset.mem_union.mp h1LM).resolve_left fun h1L =>
        hp4_not015.2.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h1L, 4, hmM, by decide⟩)))
      have h6X2 : 6 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrR, h6XT⟩)
      have h1anc2 : 1 ∈ G7_L10_conf.ancIn (M ∪ R) X2 :=
        G7_L10_conf.ancIn_closed (Finset.mem_union_left _ h1M)
          (G7_L10_conf.ancIn_closed (Finset.mem_union_left _ hmM)
            (G7_L10_conf.subset_ancIn hX2_sub h6X2) (by decide)) (by decide)
      -- In hp2', 6 ∈ X2 and 1 ∈ ancIn (M ∪ R) X2 → ancIn (M ∪ R) X2 = {1, 3, 4, 6}!
      have hp2_A : G7_L10_conf.ancIn (M ∪ R) X2 = {1, 3, 4, 6} := by
        rcases hp2' with h1' | ⟨h6n, _⟩ | hE
        · rw [h1'] at h6X2; exact False.elim (Finset.notMem_empty _ h6X2)
        · exact False.elim (h6n (G7_L10_conf.subset_ancIn hX2_sub h6X2))
        · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · rw [hA] at h1anc2; exact absurd h1anc2 (by decide)
          · rw [hA] at h1anc2; exact absurd h1anc2 (by decide)
          · exact hA
          · rw [hA] at h1anc2; exact absurd h1anc2 (by decide)
          · rw [hA] at h1anc2; exact absurd h1anc2 (by decide)
          · rw [hA] at h1anc2; exact absurd h1anc2 (by decide)
          · exact hA
      have h3MR : 3 ∈ M ∪ R := G7_L10_conf.ancIn_subset _ _ (by rw [hp2_A]; decide)
      have h0nP : 0 ∉ P_T := fun h0P => by
        have h0M : 0 ∈ M := hA_in_M h1M h0P (Or.inr (Or.inl rfl)) (Or.inl rfl)
        have h0anc2 : 0 ∈ G7_L10_conf.ancIn (M ∪ R) X2 :=
          G7_L10_conf.ancIn_closed (Finset.mem_union_left _ h0M)
            (G7_L10_conf.ancIn_closed h3MR (G7_L10_conf.subset_ancIn hX2_sub h6X2) (by decide)) (by decide)
        rw [hp2_A] at h0anc2; exact absurd h0anc2 (by decide)
      have h3R : 3 ∈ R := (Finset.mem_union.mp h3MR).resolve_left fun h3M => by
        have h0LM := (hInv_parents hX1_sub hp1').1 (Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h3M, 6, hrR, by decide⟩))
        exact h0nP (Finset.union_subset hL hM h0LM)
      -- In hp4' (on P_T \ M): 6 ∈ X4, 3 ∈ R ⊆ P_T \ M, 4 ∈ M (∉ P_T \ M)!
      -- So (X4, ancIn (P_T \ M) X4) = ({6}, {3, 6})!
      have h6X4 : 6 ∈ X4 := hXT_sub_X4 h6XT
      have h4nanc4 : 4 ∉ G7_L10_conf.ancIn (P_T \ M) X4 := fun h =>
        (Finset.mem_sdiff.mp (G7_L10_conf.ancIn_subset _ _ h)).2 hmM
      have hp4_eq : X4 = {6} ∧ G7_L10_conf.ancIn (P_T \ M) X4 = {3, 6} := by
        rcases hp4' with h1' | ⟨h6n, _⟩ | hE
        · rw [h1'] at h6X4; exact False.elim (Finset.notMem_empty _ h6X4)
        · exact False.elim (h6n (G7_L10_conf.subset_ancIn hX4_sub h6X4))
        · simp only [E10_pairs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hE
          rcases hE with ⟨hX', hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩
          · exact ⟨hX', hA⟩
          · exact False.elim (h4nanc4 (by rw [hA]; decide))
          · exact False.elim (h4nanc4 (by rw [hA]; decide))
          · exact False.elim (h4nanc4 (by rw [hA]; decide))
          · exact False.elim (h4nanc4 (by rw [hA]; decide))
          · exact False.elim (h4nanc4 (by rw [hA]; decide))
          · exact False.elim (h4nanc4 (by rw [hA]; decide))
      have h5nP : 5 ∉ P_T := fun h5P => by
        by_cases h5M : 5 ∈ M
        · exact hp1_not015.2.2 (Finset.mem_union_right _ (mem_interToU_iff.mpr ⟨h5M, 6, hrR, by decide⟩))
        · have h5anc4 : 5 ∈ G7_L10_conf.ancIn (P_T \ M) X4 :=
            G7_L10_conf.ancIn_closed (Finset.mem_sdiff.mpr ⟨h5P, h5M⟩)
              (G7_L10_conf.subset_ancIn hX4_sub h6X4) (by decide)
          rw [hp4_eq.2] at h5anc4; exact absurd h5anc4 (by decide)
      have hXTeq : X_T = {6} := Finset.Subset.antisymm (hp4_eq.1 ▸ hXT_sub_X4) (Finset.singleton_subset_iff.mpr h6XT)
      have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
        rcases G7_L10_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
        · have : (2 : Fin 7) ∈ ({6} : Finset (Fin 7)) := hXTeq ▸ (Finset.mem_inter.mp hv).1
          exact absurd this (by decide)
        · have hw5 : w = 5 := g7_dir_from_2 hw.2.2
          exact h5nP (hw5 ▸ hw.2.1)
      have hP0eq : P₀ = {1, 3, 4, 6} := by
        apply Finset.Subset.antisymm
        · intro v hv
          have hvP := G7_L10_conf.ancIn_subset _ _ hv
          fin_cases v
          · exact False.elim (h0nP hvP)
          · decide
          · exact False.elim (h2nP0 hv)
          · decide
          · decide
          · exact False.elim (h5nP hvP)
          · decide
        · intro v hv
          have h6P0 : 6 ∈ P₀ := G7_L10_conf.subset_ancIn hX h6XT
          have h4P0' : 4 ∈ P₀ := G7_L10_conf.ancIn_closed (hM hmM) h6P0 (by decide)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact G7_L10_conf.ancIn_closed (hM h1M) h4P0' (by decide)
          · exact G7_L10_conf.ancIn_closed (hR h3R) h6P0 (by decide)
          · exact h4P0'
          · exact h6P0
      unfold Inv10; rw [Finset.inter_eq_left.mpr hX]; right; right; change (X_T, P₀) ∈ E10_pairs; rw [hXTeq, hP0eq]; decide

/-! #### 4H. Master Induction Across ALL 13 Constructors of `TNGenInvL9Derivable` & Headline Separation Theorems -/

/-- **HEADLINE THEOREM 6 — Exact Preservation of `Inv10` Across ALL 13 Constructors of `TNGenInvL9Derivable`:**
Every statement `(X, P)` derivable in the entire Levels 1–9 calculus `TNGenInvL9` on `(G7_L10_conf, 𝒟10)`
satisfies `Inv10 X P`! -/
theorem TNGenInvL9Derivable_preserves_Inv10 {X P : Finset (Fin 7)}
    (h : TNGenInvL9Derivable G7_L10_conf 𝒟10 X P) : Inv10 X P := by
  induction h with
  | @input p hp _ =>
    rw [Inv10_iff_g7AncIn]
    simp only [𝒟10, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  | empty P =>
    unfold Inv10; exact Or.inl (by simp)
  | @canon_down X P hXP _ ih =>
    unfold Inv10 at ih ⊢
    rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (G7_L10_conf.subset_ancIn hXP), g7_ancIn_ancIn_sub Finset.Subset.rfl]
    exact ih
  | @canon_up X P hXP _ ih =>
    unfold Inv10 at ih ⊢
    rw [Finset.inter_eq_left.mpr (G7_L10_conf.subset_ancIn hXP), g7_ancIn_ancIn_sub Finset.Subset.rfl] at ih
    rw [Finset.inter_eq_left.mpr hXP]; exact ih
  | @r1 X P X' hXP hX'X _ ih =>
    exact inv10_r1 hXP hX'X ih
  | @r2 X P C hXP hanc _ ih =>
    exact inv10_r2 hXP hanc ih
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT _ =>
    exact inv10_r4 hdisj hlat h12 h21 ihT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact inv10_r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact inv10_hg hP ih hr
  | @tnMultiSplitLFS _ _ _ X_T P_T _ _ I_A _ F I _ J ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hDanc hdepFA hdepFi hdepFW _ _ hpath ihK ihX =>
    have hdepFi' : ∀ i, (F i ∪ paSet G7_L10_conf (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i := fun i =>
      (hdepFi i).trans (Finset.union_subset_union_left (hDanc i))
    have hne : ℱ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_multiSplitLFS_empty hpath
    exact inv10_of_blockSwap_core hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi' hdepFW ihK ihX hne (fun i₀ hall => not_multiSplitLFS_of_common_mem i₀ hall hpath)
  | tnCyclicTNGenInv hL F I 𝒜 hX hFp hFd hFl hIp hId hIs hdep ha _ hpath ih =>
    exact inv10_cyclic hL hX hFp hFd hFl hIp hId hIs hdep ha ih hpath
  | tnGenMCT hX hL hM hR hdLM hdLR hdMR hlLM hlLR hlMR hlWL hlWM hlWR hS hMX
      h1 h2 h3 h4 h5 h6 _ _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact inv10_genMCT hX hL hM hR hdLM hdLR hdMR hlLM hlLR hlMR hlWL hlWM hlWR hS hMX
      h1 h2 h3 h4 h5 h6 ih1 ih2 ih3 ih4
  | tnDynBlockOpSwap ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi hdepFW _ _ hpath ihK ihX =>
    have hne : ℱ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_dynBlockOpSwap_empty hpath
    exact inv10_of_blockSwap_core hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi hdepFW ihK ihX hne (fun i₀ hall => not_dynBlockOpSwap_of_common_mem i₀ hall hpath)

/-- **HEADLINE COROLLARY 1 (`g7_l10_conf_not_TNGenInvL9Identifies`):**
`P(E)` on `(G7_L10_conf, 𝒟10)` is **NOT** identifiable by the entire Levels 1–9 calculus `TNGenInvL9`! -/
theorem g7_l10_conf_not_TNGenInvL9Identifies :
    ¬ TNGenInvL9Identifies G7_L10_conf 𝒟10 {6} ∅ := by
  intro h
  have hinv := TNGenInvL9Derivable_preserves_Inv10 h
  rw [Inv10_iff_g7AncIn] at hinv
  exact absurd hinv (by decide)

/-- **HEADLINE COROLLARY 2 (`tngeninvL9_incomplete_general`):**
The Levels 1–9 `TNGenInvL9` calculus is strictly incomplete for general all-finite-domain
`PGIdentifiable` on finite semi-Markovian ADMGs! -/
theorem tngeninvL9_incomplete_general :
    ∃ (V U : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype U) (_ : DecidableEq U)
      (G : SemiMarkovianGraph V U)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TNGenInvL9Identifies G 𝒟 X Y :=
  ⟨Fin 7, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    G7_L10_conf, 𝒟10, {6}, ∅,
    g7_l10_conf_PGIdentifiable, g7_l10_conf_not_TNGenInvL9Identifies⟩

/-- **HEADLINE THEOREM 7 — 10th Formal Strict Separation (`tngeninvL10_strictly_stronger_than_tngeninvL9`):**
`TNGenInvL9 ⊊ TNGenInvL10`, establishing the **10-level strict hierarchy** of all-finite-domain
partial-scope causal identifiability:
`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TNGenInv (L7) ⊊ TNGenInvL8 ⊊ TNGenInvL9 ⊊ TNGenInvL10`! -/
theorem tngeninvL10_strictly_stronger_than_tngeninvL9 :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        TNGenInvL9Identifies G 𝒟 X Y → TNGenInvL10Identifies G 𝒟 X Y) ∧
    (∃ (V U : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype U) (_ : DecidableEq U)
      (G : SemiMarkovianGraph V U)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      TNGenInvL10Identifies G 𝒟 X Y ∧ ¬ TNGenInvL9Identifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TNGenInvL9Derivable.toTNGenInvL10 h,
    Fin 7, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    G7_L10_conf, 𝒟10, {6}, ∅,
    g7_l10_conf_TNGenInvL10Identifies, g7_l10_conf_not_TNGenInvL9Identifies⟩

end Level10Separation

end TCTNGenInvL10
end Causality
