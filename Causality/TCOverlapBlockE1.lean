import Causality.TCTNGenInvL9
import Causality.TCGroupGaugeObstruction

/-!
# Overlapping / Nested / Partial-Block Generalized-Inverse Layers: Rule `E1` (`TCOverlapBlockE1`)

This module formalizes the rule family **E1** of `research/opalg_1A/SPEC.md` (§1.1–§1.2) as a
step relation `E1Step ℱ` on an extended state `E1State`, proves it **sound** for every finite
signed tensor twin, proves that it **contains Level 9** (`DynBlockOpSwapStep`), and replays the
20-step E1 certificate for `k = 10`, `ℱ = {S : |S| ∈ {1, 6, 10}}`.

## State and evaluator
* A layer `E1Layer K = (S, ν, μ)` carries a support `S`, a constant generalized-inverse model
  `ν : Bool` and a per-wire body model `μ : K → Bool` (only `μ` on `S` is read). Its operator is
  `Op(x, y) = ∑_c G_ν(S)(x, c) · ∏_{i ∈ S} B_{μ i} i c y_i`, where `G_ν(S)` is an *arbitrary*
  `{1}`-inverse of the Khatri–Rao block `blockMatS B_ν S` (only `B G B = B` is used).
  `false` = model 1 and `true` = model 2, as in `TCTNGenInvL9`.
* `E1State K = (sK, sW, mask, layers)` is `DynBlockOpState` with `BlockOpKind` replaced by
  `E1Layer`; layers may **overlap and nest** (no disjointness invariant), and `μ` may be **mixed**.
  `evalE1State` is `evalDynBlockOpState` with this operator (head of `layers` = outermost).
  The four Level-9 kinds are the constant layers `proj1 = (S,1,1)`, `proj2 = (S,2,2)`,
  `leftFact = (S,1,2)`, `rightFact = (S,2,1)`; `free` layers are dropped by the embedding.

## Rule set `E1Step ℱ` (all proved sound in `evalE1State_step`)
* `swapK`      (R-K): all root cores have model `sK`; flip `sK` and the root mask. Layers arbitrary.
* `swapAdj`    (R-C): commute two adjacent layers with disjoint supports.
* `rxRoot`     (R-X, root class): `S ∈ ℱ`, no layer touches `S`, root mask `= sW` on `S`;
                flip the root mask on `S` and flip `sW`.
* `rxLayer`    (R-X, layer class, **partial block**): `layers = pre ++ (T, ν, μ) :: post`,
                `S ∈ ℱ`, `S ⊆ T`, no layer of `post` touches `S`, `μ = sW` on `S`; flip `μ` on `S`
                and flip `sW`. `pre` is arbitrary (it may overlap `S`).
* `insRoot`/`remRoot` (R-G, root feeder): insert/remove a constant layer `(S, g, g)` at any list
                position whose preceding layers avoid `S`, when the root mask is `g` on `S`.
* `insNested`/`remNested` (R-G, **nested**, layer feeder): insert/remove `(S, g, g)` after a layer
                `(T, ν, μ)` with `S ⊆ T`, `μ = g` on `S`, and the layers in between avoiding `S`.
Side conditions on new masks / `μ` are stated relationally (`∀ i, mask' i = …`), so that
concrete instances reduce to per-wire checks.

Nothing of the SPEC's E1 was cut. Not formalized here (they are *not* E1): E2 (mixed `ν`),
E3 (K-duplication `DUP`/`UNDUP`) and LB (linear-combination bodies).

## Main results
* `evalE1State_step`, `evalE1State_reflTransGen`, `tensorE1_eq`: soundness.
* `diamond_PGIdentifiable_of_E1Path`: an E1 path from `⟨K₁, W₁, 1̄, []⟩` to `⟨K₂, W₂, 2̄, []⟩`
  gives `PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅`.
* `dynBlockOpSwap_to_E1`, `dynBlockOpSwapPath_to_E1`: Level 9 ⊆ E1 (step simulation).
* `evalE1State_embedState`: on embedded Level-9 states, `evalE1State = evalDynBlockOpState`.
* `diamond10_1610_E1_path`, `diamond10_1610_PGIdentifiable_viaE1`: the 20-step certificate.

## Honest framing
`k = 10, {1, 6, 10}` is **already** Lean-proved (`diamond_1mk_PGIdentifiable_iff`, via
`OpSwap ⊆ Level 8 ⊆ Level 9`). The E1 derivation below is a new derivation with fewer
simultaneous layers than the per-wire `OpSwap` proof: it uses only **one** layer at any time,
and it exercises the new partial-block R-X (singletons inside a 6-wire layer).
It is **not** a new identifiability result and **not** a strict separation: no claim
`E1 ⊋ Level 9` is made. (The bounded search of `research/opalg_1A` did not find it in the
base fragment at `L_max = 3`; that is a bounded fact only.)
The path is the certificate `cert_10_P_10_1610_d5081e0904.jsonl` (rules `A:E1`, 20 relations:
RK, RGI, RK, RX×5, RK, RX×8, RGR, RX×2). The certificate `cdf8350bee` (found with E1+E2+E3
enabled, 19 relations) uses the E3 moves `DUP`/`UNDUP` and is not the E1 derivation.
The worked example uses only one layer, so `swapAdj`, overlapping layers and
`insNested`/`remNested` are proved sound here but not exercised by it.
-/

open scoped BigOperators Matrix

namespace Causality
namespace TCOverlapBlockE1

open CausalModel GeneralizedQ PartialScope TCSwapProj TCCyclicLRProj TCFourierObstruction
open TCGroupGaugeObstruction TCTNGenInvL8 TCTNGenInvL9

set_option linter.unusedSectionVars false

/-! ### Part 1: State, layers, step relation -/

section E1Defs

/-- A generalized-inverse layer `(S, ν, μ)`: support `S`, constant GI model `ν`, per-wire body
model `μ` (only read on `S`). -/
structure E1Layer (K : Type) where
  S : Finset K
  nu : Bool
  mu : K → Bool

/-- E1 state: `DynBlockOpState` with possibly overlapping / nested / mixed-body layers. -/
structure E1State (K : Type) where
  sK : Bool
  sW : Bool
  mask : K → Bool
  layers : List (E1Layer K)

/-- **Rule E1**: single-step relation of the overlapping / nested / partial-block calculus. -/
inductive E1Step {K : Type} [Fintype K] [DecidableEq K]
    (ℱ : Finset (Finset K)) : E1State K → E1State K → Prop where
  /-- R-K: all root cores agree with `sK`; flip the root copy. Layers arbitrary. -/
  | swapK (sK sW : Bool) (mask mask' : K → Bool) (ls : List (E1Layer K))
      (hmask : ∀ i, mask i = sK) (hmask' : ∀ i, mask' i = !sK) :
      E1Step ℱ ⟨sK, sW, mask, ls⟩ ⟨!sK, sW, mask', ls⟩
  /-- R-C: commute adjacent layers with disjoint supports. -/
  | swapAdj (sK sW : Bool) (mask : K → Bool) (pre : List (E1Layer K)) (L M : E1Layer K)
      (post : List (E1Layer K)) (hdisj : Disjoint L.S M.S) :
      E1Step ℱ ⟨sK, sW, mask, pre ++ L :: M :: post⟩ ⟨sK, sW, mask, pre ++ M :: L :: post⟩
  /-- R-X with root class: `S ∈ ℱ` untouched by every layer, root model `sW` on `S`. -/
  | rxRoot (sK sW : Bool) (mask mask' : K → Bool) (ls : List (E1Layer K)) (S : Finset K)
      (hS : S ∈ ℱ) (hdisj : ∀ l ∈ ls, Disjoint S l.S)
      (hmask : ∀ i ∈ S, mask i = sW)
      (hmask' : ∀ i, mask' i = if i ∈ S then !sW else mask i) :
      E1Step ℱ ⟨sK, sW, mask, ls⟩ ⟨sK, !sW, mask', ls⟩
  /-- R-X with layer class (partial block): `S ⊆ T`, `S ∈ ℱ`, later layers avoid `S`. -/
  | rxLayer (sK sW : Bool) (mask : K → Bool) (pre post : List (E1Layer K))
      (T : Finset K) (ν : Bool) (μ μ' : K → Bool) (S : Finset K)
      (hS : S ∈ ℱ) (hsub : S ⊆ T) (hpost : ∀ l ∈ post, Disjoint S l.S)
      (hμ : ∀ i ∈ S, μ i = sW)
      (hμ' : ∀ i ∈ T, μ' i = if i ∈ S then !sW else μ i) :
      E1Step ℱ ⟨sK, sW, mask, pre ++ E1Layer.mk T ν μ :: post⟩
        ⟨sK, !sW, mask, pre ++ E1Layer.mk T ν μ' :: post⟩
  /-- R-G insertion with the root as feeder. -/
  | insRoot (sK sW : Bool) (mask : K → Bool) (pre post : List (E1Layer K)) (L : E1Layer K)
      (hpre : ∀ l ∈ pre, Disjoint L.S l.S) (hL : ∀ i ∈ L.S, L.mu i = L.nu)
      (hmask : ∀ i ∈ L.S, mask i = L.nu) :
      E1Step ℱ ⟨sK, sW, mask, pre ++ post⟩ ⟨sK, sW, mask, pre ++ L :: post⟩
  /-- R-G removal with the root as feeder. -/
  | remRoot (sK sW : Bool) (mask : K → Bool) (pre post : List (E1Layer K)) (L : E1Layer K)
      (hpre : ∀ l ∈ pre, Disjoint L.S l.S) (hL : ∀ i ∈ L.S, L.mu i = L.nu)
      (hmask : ∀ i ∈ L.S, mask i = L.nu) :
      E1Step ℱ ⟨sK, sW, mask, pre ++ L :: post⟩ ⟨sK, sW, mask, pre ++ post⟩
  /-- R-G insertion with a layer `(T, ν, μ)` as feeder (nested layer). -/
  | insNested (sK sW : Bool) (mask : K → Bool) (pre₁ : List (E1Layer K))
      (T : Finset K) (ν : Bool) (μ : K → Bool) (pre₂ post : List (E1Layer K)) (L : E1Layer K)
      (hsub : L.S ⊆ T) (hpre : ∀ l ∈ pre₂, Disjoint L.S l.S) (hL : ∀ i ∈ L.S, L.mu i = L.nu)
      (hμ : ∀ i ∈ L.S, μ i = L.nu) :
      E1Step ℱ ⟨sK, sW, mask, pre₁ ++ E1Layer.mk T ν μ :: (pre₂ ++ post)⟩
        ⟨sK, sW, mask, pre₁ ++ E1Layer.mk T ν μ :: (pre₂ ++ L :: post)⟩
  /-- R-G removal with a layer `(T, ν, μ)` as feeder (nested layer). -/
  | remNested (sK sW : Bool) (mask : K → Bool) (pre₁ : List (E1Layer K))
      (T : Finset K) (ν : Bool) (μ : K → Bool) (pre₂ post : List (E1Layer K)) (L : E1Layer K)
      (hsub : L.S ⊆ T) (hpre : ∀ l ∈ pre₂, Disjoint L.S l.S) (hL : ∀ i ∈ L.S, L.mu i = L.nu)
      (hμ : ∀ i ∈ L.S, μ i = L.nu) :
      E1Step ℱ ⟨sK, sW, mask, pre₁ ++ E1Layer.mk T ν μ :: (pre₂ ++ L :: post)⟩
        ⟨sK, sW, mask, pre₁ ++ E1Layer.mk T ν μ :: (pre₂ ++ post)⟩

end E1Defs

/-! ### Part 2: Tensor evaluator -/

section E1Eval

variable {K : Type} [Fintype K] [DecidableEq K]
variable {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- Model selector `B_ν` (`false` = model 1). -/
def selBlk (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (ν : Bool) : ∀ i : K, I_A → I i → ℝ :=
  if ν then B₂ else B₁

/-- Generalized-inverse selector `G_ν(S)`. -/
def selG (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ) (ν : Bool) (S : Finset K) :
    Matrix (∀ i : S, I i) I_A ℝ :=
  if ν then G₂ S else G₁ S

/-- Mixed-model Khatri–Rao row `B_μ(S)(c, y) = ∏_{i ∈ S} B_{μ i} i c y_i`. -/
def mixRow (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (μ : K → Bool) (S : Finset K) (c : I_A)
    (y : ∀ i : S, I i) : ℝ :=
  ∏ i : S, selBlk B₁ B₂ (μ i.val) i.val c (y i)

/-- Operator matrix of a layer: `Op(x, y) = ∑_c G_ν(S)(x, c) · B_μ(S)(c, y)`. -/
def e1OpMat (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (L : E1Layer K) (x y : ∀ i : L.S, I i) : ℝ :=
  ∑ c : I_A, selG G₁ G₂ L.nu L.S x c * mixRow B₁ B₂ L.mu L.S c y

/-- Apply one layer to a tensor (as `applyOneBlockOp`). -/
def applyE1Layer (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (L : E1Layer K) (V : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) : ℝ :=
  ∑ y : (∀ i : L.S, I i), e1OpMat B₁ B₂ G₁ G₂ L (fun i => b i.val) y * V (patchS L.S y b)

/-- Apply a list of layers (head = outermost), as `applyDynOps`. -/
def applyE1Ops (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ) :
    List (E1Layer K) → ((∀ i : K, I i) → ℝ) → ((∀ i : K, I i) → ℝ)
  | [], V => V
  | L :: rest, V => applyE1Layer B₁ B₂ G₁ G₂ L (applyE1Ops B₁ B₂ G₁ G₂ rest V)

/-- Scalar contraction value of an `E1State` (as `evalDynBlockOpState`). -/
def evalE1State (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st : E1State K) : ℝ :=
  ∑ a : I_A, (if st.sK then p₂ a else p₁ a) *
    ∑ b : (∀ i : K, I i),
      (∏ i : K, selBlk B₁ B₂ (st.mask i) i a (b i)) *
      applyE1Ops B₁ B₂ G₁ G₂ st.layers (if st.sW then W₂ else W₁) b

/-- Contraction of a tensor `V` on the block `S` against a weight `w`, at the point `b`. -/
def e1Contr (S : Finset K) (w : (∀ i : S, I i) → ℝ) (V : (∀ i : K, I i) → ℝ)
    (b : ∀ i : K, I i) : ℝ :=
  ∑ y : (∀ i : S, I i), w y * V (patchS S y b)

/-! #### Patch bookkeeping -/

private lemma patchS_comm' {S T : Finset K} (hdisj : Disjoint S T)
    (yS : ∀ i : S, I i) (yT : ∀ i : T, I i) (b : ∀ i : K, I i) :
    patchS T yT (patchS S yS b) = patchS S yS (patchS T yT b) := by
  funext j
  unfold patchS
  by_cases hjS : j ∈ S
  · have hjT : j ∉ T := Finset.disjoint_left.mp hdisj hjS
    simp [hjS, hjT]
  · by_cases hjT : j ∈ T <;> simp [hjS, hjT]

private lemma restrict_patchS_disj' {S T : Finset K} (hdisj : Disjoint S T)
    (yS : ∀ i : S, I i) (b : ∀ i : K, I i) :
    (fun i : T => patchS S yS b i.val) = (fun i : T => b i.val) := by
  funext i
  have hi : i.val ∉ S := Finset.disjoint_right.mp hdisj i.2
  simp [patchS, hi]

private lemma patchS_apply_mem (S : Finset K) (u : ∀ i : S, I i) (b : ∀ i : K, I i) (i : S) :
    patchS S u b i.val = u i := by
  simp [patchS, i.2]

private lemma patchS_patchS_same (S : Finset K) (y u : ∀ i : S, I i) (b : ∀ i : K, I i) :
    patchS S y (patchS S u b) = patchS S y b := by
  funext j; unfold patchS; by_cases hj : j ∈ S <;> simp [hj]

/-- Splitting a block `T` into a sub-block `S ⊆ T` and its rest `T \ S`. -/
private def subSplitEquiv (S T : Finset K) (hST : S ⊆ T) :
    (∀ i : T, I i) ≃ (∀ i : S, I i) × (∀ i : (T \ S : Finset K), I i) where
  toFun y := (fun i => y ⟨i.val, hST i.2⟩, fun i => y ⟨i.val, (Finset.mem_sdiff.mp i.2).1⟩)
  invFun p i := if h : i.val ∈ S then p.1 ⟨i.val, h⟩
    else p.2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
  left_inv y := by
    funext i; by_cases h : i.val ∈ S <;> simp [h]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      simp [hi]

private lemma patchS_subSplit {S T : Finset K} (hST : S ⊆ T)
    (u : ∀ i : S, I i) (v : ∀ i : (T \ S : Finset K), I i) (b : ∀ i : K, I i) :
    patchS T ((subSplitEquiv S T hST).symm (u, v)) b = patchS S u (patchS (T \ S) v b) := by
  funext j
  by_cases hjS : j ∈ S
  · have hjT := hST hjS
    simp [patchS, subSplitEquiv, hjS, hjT]
  · by_cases hjT : j ∈ T
    · simp [patchS, subSplitEquiv, hjS, hjT]
    · simp [patchS, hjS, hjT]

private lemma mixRow_subSplit (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (μ : K → Bool) (c : I_A)
    {S T : Finset K} (hST : S ⊆ T)
    (u : ∀ i : S, I i) (v : ∀ i : (T \ S : Finset K), I i) (b : ∀ i : K, I i) :
    mixRow B₁ B₂ μ T c ((subSplitEquiv S T hST).symm (u, v)) =
    mixRow B₁ B₂ μ S c u * mixRow B₁ B₂ μ (T \ S) c v := by
  have hz : ∀ i : T, (subSplitEquiv S T hST).symm (u, v) i =
      patchS T ((subSplitEquiv S T hST).symm (u, v)) b i.val := fun i => by
    rw [patchS_apply_mem]
  have h1 : mixRow B₁ B₂ μ T c ((subSplitEquiv S T hST).symm (u, v)) =
      ∏ i ∈ T, selBlk B₁ B₂ (μ i) i c (patchS S u (patchS (T \ S) v b) i) := by
    unfold mixRow
    rw [← Finset.prod_coe_sort T]
    apply Finset.prod_congr rfl; intro i _
    rw [hz i, patchS_subSplit hST u v b]
  have h2 : mixRow B₁ B₂ μ S c u =
      ∏ i ∈ S, selBlk B₁ B₂ (μ i) i c (patchS S u (patchS (T \ S) v b) i) := by
    unfold mixRow
    rw [← Finset.prod_coe_sort S]
    apply Finset.prod_congr rfl; intro i _
    rw [patchS_apply_mem]
  have h3 : mixRow B₁ B₂ μ (T \ S) c v =
      ∏ i ∈ T \ S, selBlk B₁ B₂ (μ i) i c (patchS S u (patchS (T \ S) v b) i) := by
    unfold mixRow
    rw [← Finset.prod_coe_sort (T \ S)]
    apply Finset.prod_congr rfl; intro i _
    have hiS : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
    have hpS : patchS S u (patchS (T \ S) v b) i.val = patchS (T \ S) v b i.val := by
      simp [patchS, hiS]
    rw [hpS, patchS_apply_mem]
  rw [h1, h2, h3, mul_comm, Finset.prod_sdiff hST]

/-- **Sub-block splitting** of a mixed-row contraction. -/
private lemma e1Contr_split (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (μ : K → Bool) (c : I_A)
    {S T : Finset K} (hST : S ⊆ T) (V : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    e1Contr T (mixRow B₁ B₂ μ T c) V b =
    e1Contr (T \ S) (mixRow B₁ B₂ μ (T \ S) c)
      (fun z => e1Contr S (mixRow B₁ B₂ μ S c) V z) b := by
  simp only [e1Contr]
  conv_lhs =>
    rw [← Equiv.sum_comp (subSplitEquiv S T hST).symm, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  rw [mixRow_subSplit B₁ B₂ μ c hST u v b, patchS_subSplit hST u v b]
  ring

private lemma applyE1Ops_append (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (l₁ l₂ : List (E1Layer K)) (V : (∀ i : K, I i) → ℝ) :
    applyE1Ops B₁ B₂ G₁ G₂ (l₁ ++ l₂) V =
    applyE1Ops B₁ B₂ G₁ G₂ l₁ (applyE1Ops B₁ B₂ G₁ G₂ l₂ V) := by
  induction l₁ with
  | nil => rfl
  | cons L tl ih => simp only [List.cons_append, applyE1Ops, ih]

private lemma applyE1Layer_eq (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (L : E1Layer K) (V : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    applyE1Layer B₁ B₂ G₁ G₂ L V b =
    ∑ c : I_A, selG G₁ G₂ L.nu L.S (fun i => b i.val) c *
      e1Contr L.S (mixRow B₁ B₂ L.mu L.S c) V b := by
  unfold applyE1Layer e1OpMat e1Contr
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro y _
  ring

private lemma applyE1Layer_comm (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    {L M : E1Layer K} (hdisj : Disjoint L.S M.S)
    (V : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    applyE1Layer B₁ B₂ G₁ G₂ L (applyE1Layer B₁ B₂ G₁ G₂ M V) b =
    applyE1Layer B₁ B₂ G₁ G₂ M (applyE1Layer B₁ B₂ G₁ G₂ L V) b := by
  unfold applyE1Layer
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yM _
  apply Finset.sum_congr rfl; intro yL _
  rw [restrict_patchS_disj' hdisj yL b, restrict_patchS_disj' hdisj.symm yM b,
    patchS_comm' hdisj yL yM b]
  ring

/-- Contraction on `S` commutes with any list of layers that avoid `S`. -/
private lemma e1Contr_transport (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (post : List (E1Layer K)) (hdisj : ∀ l ∈ post, Disjoint S l.S)
    (w w' : (∀ i : S, I i) → ℝ) (V V' : (∀ i : K, I i) → ℝ)
    (hV : ∀ b, e1Contr S w V b = e1Contr S w' V' b) :
    ∀ b, e1Contr S w (applyE1Ops B₁ B₂ G₁ G₂ post V) b =
      e1Contr S w' (applyE1Ops B₁ B₂ G₁ G₂ post V') b := by
  induction post with
  | nil => exact hV
  | cons L tl ih =>
    have hST : Disjoint S L.S := hdisj L List.mem_cons_self
    have htl : ∀ l ∈ tl, Disjoint S l.S := fun l hl => hdisj l (List.mem_cons_of_mem _ hl)
    intro b
    have key : ∀ (w₀ : (∀ i : S, I i) → ℝ) (F : (∀ i : K, I i) → ℝ),
        e1Contr S w₀ (applyE1Layer B₁ B₂ G₁ G₂ L F) b =
        ∑ z : (∀ i : L.S, I i), e1OpMat B₁ B₂ G₁ G₂ L (fun i => b i.val) z *
          e1Contr S w₀ F (patchS L.S z b) := by
      intro w₀ F
      simp only [e1Contr, applyE1Layer, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      apply Finset.sum_congr rfl; intro y _
      rw [restrict_patchS_disj' hST y b, patchS_comm' hST y z b]; ring
    simp only [applyE1Ops]
    rw [key, key]
    apply Finset.sum_congr rfl; intro z _
    rw [ih htl (patchS L.S z b)]

/-- `B G B = B`, row form. -/
private lemma sum_row_proj (B : ∀ i : K, I_A → I i → ℝ) (S : Finset K)
    (G : Matrix (∀ i : S, I i) I_A ℝ)
    (hG : Matrix.of (blockMatS B S) * G * Matrix.of (blockMatS B S) = Matrix.of (blockMatS B S))
    (c : I_A) (y : ∀ i : S, I i) :
    (∑ x : (∀ i : S, I i), blockMatS B S c x * (∑ a' : I_A, G x a' * blockMatS B S a' y)) =
    blockMatS B S c y := by
  have h := congrFun (congrFun hG c) y
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  calc (∑ x : (∀ i : S, I i), blockMatS B S c x * (∑ a' : I_A, G x a' * blockMatS B S a' y))
      = ∑ a' : I_A, (∑ x : (∀ i : S, I i), blockMatS B S c x * G x a') * blockMatS B S a' y := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro x _; ring
    _ = blockMatS B S c y := h

/-- **Absorption** of a constant layer `(S, g, g)` by a feeder row of model `g` on `S`. -/
private lemma e1Contr_absorb (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (hGsel : ∀ (ν : Bool) (S : Finset K),
      Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) * selG G₁ G₂ ν S *
        Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) = Matrix.of (blockMatS (selBlk B₁ B₂ ν) S))
    (L : E1Layer K) (hL : ∀ i ∈ L.S, L.mu i = L.nu)
    (μ : K → Bool) (hμ : ∀ i ∈ L.S, μ i = L.nu) (c : I_A)
    (V : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    e1Contr L.S (mixRow B₁ B₂ μ L.S c) (applyE1Layer B₁ B₂ G₁ G₂ L V) b =
    e1Contr L.S (mixRow B₁ B₂ μ L.S c) V b := by
  have hrow : ∀ μ₀ : K → Bool, (∀ i ∈ L.S, μ₀ i = L.nu) →
      mixRow B₁ B₂ μ₀ L.S = blockMatS (selBlk B₁ B₂ L.nu) L.S := by
    intro μ₀ h; funext c' y; unfold mixRow blockMatS
    apply Finset.prod_congr rfl; intro i _; rw [h i.val i.2]
  have hop : ∀ x y, e1OpMat B₁ B₂ G₁ G₂ L x y =
      ∑ c' : I_A, selG G₁ G₂ L.nu L.S x c' * blockMatS (selBlk B₁ B₂ L.nu) L.S c' y := by
    intro x y; unfold e1OpMat; rw [hrow L.mu hL]
  have hproj : ∀ y : (∀ i : L.S, I i), blockMatS (selBlk B₁ B₂ L.nu) L.S c y =
      ∑ u : (∀ i : L.S, I i), blockMatS (selBlk B₁ B₂ L.nu) L.S c u *
        (∑ c' : I_A, selG G₁ G₂ L.nu L.S u c' * blockMatS (selBlk B₁ B₂ L.nu) L.S c' y) :=
    fun y => (sum_row_proj (selBlk B₁ B₂ L.nu) L.S (selG G₁ G₂ L.nu L.S)
      (hGsel L.nu L.S) c y).symm
  rw [hrow μ hμ]
  simp only [e1Contr, applyE1Layer, patchS_apply_mem, patchS_patchS_same, hop]
  conv_rhs => enter [2, y]; rw [hproj y]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro c' _
  ring

/-- **R-X core**: flipping a model-`m` sub-block `S ⊆ T` of a position together with `sW`. -/
private lemma rx_core (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) {S T : Finset K} (hST : S ⊆ T)
    (hXS : ∀ (c : I_A) (b : ∀ i : K, I i),
      e1Contr S (blockMatS B₁ S c) W₁ b = e1Contr S (blockMatS B₂ S c) W₂ b)
    (post : List (E1Layer K)) (hpost : ∀ l ∈ post, Disjoint S l.S)
    (m : Bool) (μ μ' : K → Bool) (hμ : ∀ i ∈ S, μ i = m)
    (hμ' : ∀ i ∈ T, μ' i = if i ∈ S then !m else μ i) (c : I_A) (b : ∀ i : K, I i) :
    e1Contr T (mixRow B₁ B₂ μ T c) (applyE1Ops B₁ B₂ G₁ G₂ post (if m then W₂ else W₁)) b =
    e1Contr T (mixRow B₁ B₂ μ' T c) (applyE1Ops B₁ B₂ G₁ G₂ post (if !m then W₂ else W₁)) b := by
  have hrest : mixRow B₁ B₂ μ (T \ S) c = mixRow B₁ B₂ μ' (T \ S) c := by
    funext y; unfold mixRow; apply Finset.prod_congr rfl; intro i _
    have hiT := (Finset.mem_sdiff.mp i.2).1
    have hiS := (Finset.mem_sdiff.mp i.2).2
    rw [hμ' i.val hiT]; simp [hiS]
  have hS1 : mixRow B₁ B₂ μ S c = blockMatS (selBlk B₁ B₂ m) S c := by
    funext y; unfold mixRow blockMatS; apply Finset.prod_congr rfl; intro i _
    rw [hμ i.val i.2]
  have hS2 : mixRow B₁ B₂ μ' S c = blockMatS (selBlk B₁ B₂ (!m)) S c := by
    funext y; unfold mixRow blockMatS; apply Finset.prod_congr rfl; intro i _
    rw [hμ' i.val (hST i.2)]; simp [i.2]
  have hinner : ∀ z,
      e1Contr S (mixRow B₁ B₂ μ S c) (applyE1Ops B₁ B₂ G₁ G₂ post (if m then W₂ else W₁)) z =
      e1Contr S (mixRow B₁ B₂ μ' S c) (applyE1Ops B₁ B₂ G₁ G₂ post (if !m then W₂ else W₁)) z := by
    rw [hS1, hS2]
    refine e1Contr_transport B₁ B₂ G₁ G₂ S post hpost _ _ _ _ ?_
    intro z
    cases m
    · simpa [selBlk] using hXS c z
    · simpa [selBlk] using (hXS c z).symm
  rw [e1Contr_split B₁ B₂ μ c hST, e1Contr_split B₁ B₂ μ' c hST, hrest,
    show (fun z => e1Contr S (mixRow B₁ B₂ μ S c)
        (applyE1Ops B₁ B₂ G₁ G₂ post (if m then W₂ else W₁)) z) =
      (fun z => e1Contr S (mixRow B₁ B₂ μ' S c)
        (applyE1Ops B₁ B₂ G₁ G₂ post (if !m then W₂ else W₁)) z) from funext hinner]

/-- **R-G core**: inserting `(S, g, g)` behind a position whose cores on `S` have model `g`. -/
private lemma rg_core (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (hGsel : ∀ (ν : Bool) (S : Finset K),
      Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) * selG G₁ G₂ ν S *
        Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) = Matrix.of (blockMatS (selBlk B₁ B₂ ν) S))
    (T : Finset K) (μ : K → Bool) (pre₂ post : List (E1Layer K)) (L : E1Layer K)
    (hsub : L.S ⊆ T) (hpre : ∀ l ∈ pre₂, Disjoint L.S l.S) (hL : ∀ i ∈ L.S, L.mu i = L.nu)
    (hμ : ∀ i ∈ L.S, μ i = L.nu) (V : (∀ i : K, I i) → ℝ) (c : I_A) (b : ∀ i : K, I i) :
    e1Contr T (mixRow B₁ B₂ μ T c) (applyE1Ops B₁ B₂ G₁ G₂ (pre₂ ++ L :: post) V) b =
    e1Contr T (mixRow B₁ B₂ μ T c) (applyE1Ops B₁ B₂ G₁ G₂ (pre₂ ++ post) V) b := by
  have hinner : ∀ z,
      e1Contr L.S (mixRow B₁ B₂ μ L.S c) (applyE1Ops B₁ B₂ G₁ G₂ (pre₂ ++ L :: post) V) z =
      e1Contr L.S (mixRow B₁ B₂ μ L.S c) (applyE1Ops B₁ B₂ G₁ G₂ (pre₂ ++ post) V) z := by
    rw [applyE1Ops_append, applyE1Ops_append]
    refine e1Contr_transport B₁ B₂ G₁ G₂ L.S pre₂ hpre _ _ _ _ ?_
    intro z
    exact e1Contr_absorb B₁ B₂ G₁ G₂ hGsel L hL μ hμ c _ z
  rw [e1Contr_split B₁ B₂ μ c hsub, e1Contr_split B₁ B₂ μ c hsub,
    show (fun z => e1Contr L.S (mixRow B₁ B₂ μ L.S c)
        (applyE1Ops B₁ B₂ G₁ G₂ (pre₂ ++ L :: post) V) z) =
      (fun z => e1Contr L.S (mixRow B₁ B₂ μ L.S c)
        (applyE1Ops B₁ B₂ G₁ G₂ (pre₂ ++ post) V) z) from funext hinner]

/-- The root contraction as a block contraction on `univ`. -/
private lemma sum_root_eq_e1Contr (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (mask : K → Bool) (a : I_A)
    (F : (∀ i : K, I i) → ℝ) (b₀ : ∀ i : K, I i) :
    (∑ b : (∀ i : K, I i), (∏ i : K, selBlk B₁ B₂ (mask i) i a (b i)) * F b) =
    e1Contr (Finset.univ : Finset K) (mixRow B₁ B₂ mask Finset.univ a) F b₀ := by
  let e : (∀ i : (Finset.univ : Finset K), I i) ≃ (∀ i : K, I i) :=
    { toFun := fun y j => y ⟨j, Finset.mem_univ j⟩
      invFun := fun b i => b i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold e1Contr
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro y _
  have hp : patchS Finset.univ y b₀ = e y := by
    funext j; simp [patchS, e]
  rw [hp]
  congr 1
  unfold mixRow
  exact (Finset.prod_coe_sort Finset.univ (fun i => selBlk B₁ B₂ (mask i) i a (e y i))).symm

/-- Root-level congruence: equal root contractions at every `a` give equal values. -/
private lemma evalE1_root_congr (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st st' : E1State K) (hsK : st.sK = st'.sK)
    (h : ∀ (a : I_A) (b₀ : ∀ i : K, I i),
      e1Contr Finset.univ (mixRow B₁ B₂ st.mask Finset.univ a)
        (applyE1Ops B₁ B₂ G₁ G₂ st.layers (if st.sW then W₂ else W₁)) b₀ =
      e1Contr Finset.univ (mixRow B₁ B₂ st'.mask Finset.univ a)
        (applyE1Ops B₁ B₂ G₁ G₂ st'.layers (if st'.sW then W₂ else W₁)) b₀) :
    evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st = evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st' := by
  unfold evalE1State
  rw [hsK]
  apply Finset.sum_congr rfl; intro a _
  congr 1
  rcases isEmpty_or_nonempty (∀ i : K, I i) with hE | ⟨⟨b₀⟩⟩
  · simp [Finset.univ_eq_empty]
  · rw [sum_root_eq_e1Contr B₁ B₂ st.mask a _ b₀, sum_root_eq_e1Contr B₁ B₂ st'.mask a _ b₀]
    exact h a b₀

/-- Layer-level congruence: equal layer tensors give equal values. -/
private lemma evalE1_layers_congr (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st st' : E1State K) (hsK : st.sK = st'.sK)
    (hmask : st.mask = st'.mask)
    (h : applyE1Ops B₁ B₂ G₁ G₂ st.layers (if st.sW then W₂ else W₁) =
      applyE1Ops B₁ B₂ G₁ G₂ st'.layers (if st'.sW then W₂ else W₁)) :
    evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st = evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st' := by
  unfold evalE1State
  rw [hsK, hmask, h]

/-- Changing one layer `(T, ν, μ)` inside an arbitrary prefix. -/
private lemma applyE1Ops_layer_congr (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (pre rest rest' : List (E1Layer K)) (T : Finset K) (ν : Bool) (μ μ' : K → Bool)
    (V V' : (∀ i : K, I i) → ℝ)
    (h : ∀ (c : I_A) (b : ∀ i : K, I i),
      e1Contr T (mixRow B₁ B₂ μ T c) (applyE1Ops B₁ B₂ G₁ G₂ rest V) b =
      e1Contr T (mixRow B₁ B₂ μ' T c) (applyE1Ops B₁ B₂ G₁ G₂ rest' V') b) :
    applyE1Ops B₁ B₂ G₁ G₂ (pre ++ E1Layer.mk T ν μ :: rest) V =
    applyE1Ops B₁ B₂ G₁ G₂ (pre ++ E1Layer.mk T ν μ' :: rest') V' := by
  rw [applyE1Ops_append, applyE1Ops_append]
  congr 1
  funext b
  simp only [applyE1Ops]
  rw [applyE1Layer_eq, applyE1Layer_eq]
  apply Finset.sum_congr rfl; intro c _
  exact congrArg _ (h c b)

/-- **Core soundness lemma for `E1Step`:** every single E1 step preserves `evalE1State`, for
every finite signed tensor twin satisfying `hK`, `hX` (on `ℱ`), and every choice of
`{1}`-inverses `G₁ G₂` (`B G B = B`). Same hypotheses as `evalDynBlockOpState_step`. -/
theorem evalE1State_step {ℱ : Finset (Finset K)}
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) =
      Matrix.of (blockMatS B₁ S))
    (hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) =
      Matrix.of (blockMatS B₂ S))
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    {st₁ st₂ : E1State K} (hstep : E1Step ℱ st₁ st₂) :
    evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ = evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
  have hGsel : ∀ (ν : Bool) (S : Finset K),
      Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) * selG G₁ G₂ ν S *
        Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) = Matrix.of (blockMatS (selBlk B₁ B₂ ν) S) := by
    intro ν S
    cases ν
    · simpa [selBlk, selG] using hG₁ S
    · simpa [selBlk, selG] using hG₂ S
  have hXc : ∀ S ∈ ℱ, ∀ (c : I_A) (b : ∀ i : K, I i),
      e1Contr S (blockMatS B₁ S c) W₁ b = e1Contr S (blockMatS B₂ S c) W₂ b := by
    intro S hS c b
    let bR : ∀ i : (Finset.univ \ S : Finset K), I i := fun i => b i.val
    have h := hX S hS c bR
    have hm : ∀ y : (∀ i : S, I i), mergeSub (I := I) S y bR = patchS S y b := by
      intro y; funext j; unfold mergeSub patchS; by_cases hj : j ∈ S <;> simp [hj, bR]
    simpa [e1Contr, blockMatS, hm] using h
  cases hstep with
  | swapK sK sW mask mask' ls hmask hmask' =>
    have key : ∀ (s : Bool) (m : K → Bool), (∀ i, m i = s) → ∀ F : (∀ i : K, I i) → ℝ,
        (∑ a : I_A, (if s then p₂ a else p₁ a) *
          ∑ b : (∀ i : K, I i), (∏ i : K, selBlk B₁ B₂ (m i) i a (b i)) * F b) =
        ∑ b : (∀ i : K, I i),
          (if s then (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i))
            else (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i))) * F b := by
      intro s m hm F
      simp only [hm, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte, selBlk, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      · simp only [↓reduceIte, selBlk, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
    unfold evalE1State
    rw [key sK mask hmask, key (!sK) mask' hmask']
    apply Finset.sum_congr rfl; intro b _
    cases sK
    · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rw [hK b]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rw [hK b]
  | swapAdj sK sW mask pre L M post hdisj =>
    refine evalE1_layers_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_ ?_
    · rfl
    · rfl
    show applyE1Ops B₁ B₂ G₁ G₂ (pre ++ L :: M :: post) (if sW then W₂ else W₁) =
      applyE1Ops B₁ B₂ G₁ G₂ (pre ++ M :: L :: post) (if sW then W₂ else W₁)
    rw [applyE1Ops_append, applyE1Ops_append]
    congr 1
    funext b
    exact applyE1Layer_comm B₁ B₂ G₁ G₂ hdisj _ b
  | rxRoot sK sW mask mask' ls S hS hdisj hmask hmask' =>
    refine evalE1_root_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_
    · rfl
    intro a b₀
    exact rx_core B₁ B₂ G₁ G₂ W₁ W₂ (Finset.subset_univ S) (hXc S hS) ls hdisj sW mask mask'
      hmask (fun i _ => hmask' i) a b₀
  | rxLayer sK sW mask pre post T ν μ μ' S hS hsub hpost hμ hμ' =>
    refine evalE1_layers_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_ ?_
    · rfl
    · rfl
    exact applyE1Ops_layer_congr B₁ B₂ G₁ G₂ pre post post T ν μ μ' _ _
      (fun c b => rx_core B₁ B₂ G₁ G₂ W₁ W₂ hsub (hXc S hS) post hpost sW μ μ' hμ hμ' c b)
  | insRoot sK sW mask pre post L hpre hL hmask =>
    refine evalE1_root_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_
    · rfl
    intro a b₀
    exact (rg_core B₁ B₂ G₁ G₂ hGsel Finset.univ mask pre post L (Finset.subset_univ _)
      hpre hL hmask _ a b₀).symm
  | remRoot sK sW mask pre post L hpre hL hmask =>
    refine evalE1_root_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_
    · rfl
    intro a b₀
    exact rg_core B₁ B₂ G₁ G₂ hGsel Finset.univ mask pre post L (Finset.subset_univ _)
      hpre hL hmask _ a b₀
  | insNested sK sW mask pre₁ T ν μ pre₂ post L hsub hpre hL hμ =>
    refine evalE1_layers_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_ ?_
    · rfl
    · rfl
    exact (applyE1Ops_layer_congr B₁ B₂ G₁ G₂ pre₁ (pre₂ ++ L :: post) (pre₂ ++ post) T ν μ μ
      _ _ (fun c b => rg_core B₁ B₂ G₁ G₂ hGsel T μ pre₂ post L hsub hpre hL hμ _ c b)).symm
  | remNested sK sW mask pre₁ T ν μ pre₂ post L hsub hpre hL hμ =>
    refine evalE1_layers_congr p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ _ _ ?_ ?_ ?_
    · rfl
    · rfl
    exact applyE1Ops_layer_congr B₁ B₂ G₁ G₂ pre₁ (pre₂ ++ L :: post) (pre₂ ++ post) T ν μ μ
      _ _ (fun c b => rg_core B₁ B₂ G₁ G₂ hGsel T μ pre₂ post L hsub hpre hL hμ _ c b)

/-- **Path soundness (`ReflTransGen`)** for `E1Step`. -/
theorem evalE1State_reflTransGen {ℱ : Finset (Finset K)}
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) =
      Matrix.of (blockMatS B₁ S))
    (hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) =
      Matrix.of (blockMatS B₂ S))
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    {st₁ st₂ : E1State K} (hpath : Relation.ReflTransGen (E1Step ℱ) st₁ st₂) :
    evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₁ = evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st₂ := by
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    exact ih.trans (evalE1State_step p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hstep)

/-- **HEADLINE THEOREM 1 — Soundness of rule E1 (`tensorE1_eq`):** for every finite signed
tensor twin satisfying `hK` and `hX` on `ℱ`, an `E1Step` path from `⟨K₁, W₁, 1̄, []⟩` to
`⟨K₂, W₂, 2̄, []⟩` forces `T₁ = T₂`. No rank, positivity or stochasticity assumption; the
generalized inverses are arbitrary `{1}`-inverses chosen internally. -/
theorem tensorE1_eq (ℱ : Finset (Finset K))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    (hpath : Relation.ReflTransGen (E1Step ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) :
    (∑ a : I_A, p₁ a * ∑ b : (∀ i : K, I i), (∏ i : K, B₁ i a (b i)) * W₁ b) =
    (∑ a : I_A, p₂ a * ∑ b : (∀ i : K, I i), (∏ i : K, B₂ i a (b i)) * W₂ b) := by
  let G₁ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₁ S))).choose
  let G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₂ S))).choose
  have hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) =
      Matrix.of (blockMatS B₁ S) :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₁ S))).choose_spec
  have hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) =
      Matrix.of (blockMatS B₂ S) :=
    fun S => (exists_generalized_inverse (Matrix.of (blockMatS B₂ S))).choose_spec
  have h := evalE1State_reflTransGen p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX hpath
  simpa [evalE1State, applyE1Ops, selBlk] using h

end E1Eval

/-! ### Part 3: Lift to `PGIdentifiable` on `diamondGraph k` -/

section DiamondLift

/-- **HEADLINE THEOREM 2 — Diamond identifiability from an E1 path
(`diamond_PGIdentifiable_of_E1Path`):** for every `k ≥ 1` and every premise hypergraph `ℱ` on
`Fin k`, an `E1Step ℱ` path from `⟨K₁, W₁, 1̄, []⟩` to `⟨K₂, W₂, 2̄, []⟩` yields
`PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅`. -/
theorem diamond_PGIdentifiable_of_E1Path {k : ℕ} (hk : 1 ≤ k) (ℱ : Finset (Finset (Fin k)))
    (hpath : Relation.ReflTransGen (E1Step ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  rw [diamond_PGIdentifiable_iff_signedTensorID hk ℱ]
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  have h := tensorE1_eq ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hpath
  unfold signedT
  calc (∑ a : I_A, ∑ b : (∀ i : Fin k, I i), p₁ a * (∏ i : Fin k, B₁ i a (b i)) * W₁ b)
      = ∑ a : I_A, p₁ a * ∑ b : (∀ i : Fin k, I i), (∏ i : Fin k, B₁ i a (b i)) * W₁ b := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    _ = ∑ a : I_A, p₂ a * ∑ b : (∀ i : Fin k, I i), (∏ i : Fin k, B₂ i a (b i)) * W₂ b := h
    _ = ∑ a : I_A, ∑ b : (∀ i : Fin k, I i), p₂ a * (∏ i : Fin k, B₂ i a (b i)) * W₂ b := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring

end DiamondLift

/-! ### Part 4: Level 9 ⊆ E1 -/

section Embed

variable {K : Type} [Fintype K] [DecidableEq K]

/-- Level-9 kinds as constant E1 layers (`free` is the identity and is dropped). -/
def embedKind (S : Finset K) : BlockOpKind → Option (E1Layer K)
  | .free => none
  | .proj1 => some ⟨S, false, fun _ => false⟩
  | .proj2 => some ⟨S, true, fun _ => true⟩
  | .leftFact => some ⟨S, false, fun _ => true⟩
  | .rightFact => some ⟨S, true, fun _ => false⟩

/-- Embedding of a Level-9 active list. -/
def embedAct (act : List (Finset K × BlockOpKind)) : List (E1Layer K) :=
  act.filterMap (fun p => embedKind p.1 p.2)

/-- Embedding of a Level-9 state. -/
def embedState (st : DynBlockOpState K) : E1State K :=
  ⟨st.sK, st.sW, st.mask, embedAct st.active⟩

private lemma embedKind_S {S : Finset K} {k : BlockOpKind} {L : E1Layer K}
    (h : embedKind S k = some L) : L.S = S := by
  cases k <;> simp [embedKind] at h <;> subst h <;> rfl

private lemma embedAct_disj {S : Finset K} {act : List (Finset K × BlockOpKind)}
    (h : ActiveDisjointFrom S act) : ∀ l ∈ embedAct act, Disjoint S l.S := by
  intro l hl
  obtain ⟨p, hp, hpl⟩ := List.mem_filterMap.mp hl
  rw [embedKind_S hpl]
  exact h p hp

/-- **HEADLINE THEOREM 3 — Level 9 ⊆ E1 (`dynBlockOpSwap_to_E1`):** every
`DynBlockOpSwapStep` is simulated by (zero or one) `E1Step`s on the embedded states. -/
theorem dynBlockOpSwap_to_E1 {ℱ : Finset (Finset K)} {st₁ st₂ : DynBlockOpState K}
    (h : DynBlockOpSwapStep ℱ st₁ st₂) :
    Relation.ReflTransGen (E1Step ℱ) (embedState st₁) (embedState st₂) := by
  cases h with
  | swapK12 sW act =>
    exact .single (E1Step.swapK false sW (fun _ => false) (fun _ => true) (embedAct act)
      (fun _ => rfl) (fun _ => rfl))
  | swapK21 sW act =>
    exact .single (E1Step.swapK true sW (fun _ => true) (fun _ => false) (embedAct act)
      (fun _ => rfl) (fun _ => rfl))
  | swapAdj sK sW mask pre S T k₁ k₂ rest hdisj =>
    cases k₁ <;> cases k₂ <;>
      simp only [embedState, embedAct, embedKind, List.filterMap_append, List.filterMap_cons] <;>
      first
        | exact Relation.ReflTransGen.refl
        | exact .single (E1Step.swapAdj _ _ _ _ _ _ _ hdisj)
  | swapSet sK sW mask act S hS hdisj hmask =>
    exact .single (E1Step.rxRoot sK sW mask _ (embedAct act) S hS (embedAct_disj hdisj) hmask
      (fun _ => rfl))
  | insProj1 sK sW mask act S _hdisj hmask =>
    exact .single (E1Step.insRoot sK sW mask [] (embedAct act) ⟨S, false, fun _ => false⟩
      (fun _ hl => by cases hl) (fun _ _ => rfl) hmask)
  | remProj1 sK sW mask act S _hdisj hmask =>
    exact .single (E1Step.remRoot sK sW mask [] (embedAct act) ⟨S, false, fun _ => false⟩
      (fun _ hl => by cases hl) (fun _ _ => rfl) hmask)
  | insProj2 sK sW mask act S _hdisj hmask =>
    exact .single (E1Step.insRoot sK sW mask [] (embedAct act) ⟨S, true, fun _ => true⟩
      (fun _ hl => by cases hl) (fun _ _ => rfl) hmask)
  | remProj2 sK sW mask act S _hdisj hmask =>
    exact .single (E1Step.remRoot sK sW mask [] (embedAct act) ⟨S, true, fun _ => true⟩
      (fun _ hl => by cases hl) (fun _ _ => rfl) hmask)
  | swapP1L sK mask act S hS hdisj =>
    exact .single (E1Step.rxLayer sK false mask [] (embedAct act) S false (fun _ => false)
      (fun _ => true) S hS (Finset.Subset.refl S) (embedAct_disj hdisj) (fun _ _ => rfl)
      (fun i hi => by simp [hi]))
  | swapLP1 sK mask act S hS hdisj =>
    exact .single (E1Step.rxLayer sK true mask [] (embedAct act) S false (fun _ => true)
      (fun _ => false) S hS (Finset.Subset.refl S) (embedAct_disj hdisj) (fun _ _ => rfl)
      (fun i hi => by simp [hi]))
  | swapQ2R sK mask act S hS hdisj =>
    exact .single (E1Step.rxLayer sK true mask [] (embedAct act) S true (fun _ => true)
      (fun _ => false) S hS (Finset.Subset.refl S) (embedAct_disj hdisj) (fun _ _ => rfl)
      (fun i hi => by simp [hi]))
  | swapRQ2 sK mask act S hS hdisj =>
    exact .single (E1Step.rxLayer sK false mask [] (embedAct act) S true (fun _ => false)
      (fun _ => true) S hS (Finset.Subset.refl S) (embedAct_disj hdisj) (fun _ _ => rfl)
      (fun i hi => by simp [hi]))

/-- Level-9 paths lift to E1 paths on the embedded states. -/
theorem dynBlockOpSwapPath_to_E1 {ℱ : Finset (Finset K)} {st₁ st₂ : DynBlockOpState K}
    (h : Relation.ReflTransGen (DynBlockOpSwapStep ℱ) st₁ st₂) :
    Relation.ReflTransGen (E1Step ℱ) (embedState st₁) (embedState st₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (dynBlockOpSwap_to_E1 hs)

/-- Every Level-9 derivation `⟨K₁, W₁, 1̄, []⟩ →* ⟨K₂, W₂, 2̄, []⟩` is an E1 derivation. -/
theorem dynBlockOpSwap_reach_to_E1 {ℱ : Finset (Finset K)}
    (h : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) :
    Relation.ReflTransGen (E1Step ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ :=
  dynBlockOpSwapPath_to_E1 h

end Embed

/-! ### Part 4B: The E1 evaluator extends the Level-9 evaluator -/

section EmbedEval

variable {K : Type} [Fintype K] [DecidableEq K]
variable {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

private lemma patchS_restrict_self (S : Finset K) (b : ∀ i : K, I i) :
    patchS S (fun i => b i.val) b = b := by
  funext j; unfold patchS; by_cases hj : j ∈ S <;> simp [hj]

private lemma applyE1Ops_embed (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (act : List (Finset K × BlockOpKind)) (V : (∀ i : K, I i) → ℝ) :
    applyE1Ops B₁ B₂ G₁ G₂ (embedAct act) V = applyDynOps B₁ B₂ G₁ G₂ act V := by
  induction act with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨S, k⟩ := p
    funext b
    cases k
    · show applyE1Ops B₁ B₂ G₁ G₂ (embedAct rest) V b =
        applyOneBlockOp B₁ B₂ G₁ G₂ S .free (applyDynOps B₁ B₂ G₁ G₂ rest V) b
      rw [ih]
      simp [applyOneBlockOp, dynOpMat, patchS_restrict_self]
    · show applyE1Layer B₁ B₂ G₁ G₂ ⟨S, false, fun _ => false⟩
          (applyE1Ops B₁ B₂ G₁ G₂ (embedAct rest) V) b =
        applyOneBlockOp B₁ B₂ G₁ G₂ S .proj1 (applyDynOps B₁ B₂ G₁ G₂ rest V) b
      rw [ih]
      simp [applyE1Layer, applyOneBlockOp, e1OpMat, dynOpMat, selG, mixRow, selBlk, blockMatS]
    · show applyE1Layer B₁ B₂ G₁ G₂ ⟨S, true, fun _ => true⟩
          (applyE1Ops B₁ B₂ G₁ G₂ (embedAct rest) V) b =
        applyOneBlockOp B₁ B₂ G₁ G₂ S .proj2 (applyDynOps B₁ B₂ G₁ G₂ rest V) b
      rw [ih]
      simp [applyE1Layer, applyOneBlockOp, e1OpMat, dynOpMat, selG, mixRow, selBlk, blockMatS]
    · show applyE1Layer B₁ B₂ G₁ G₂ ⟨S, false, fun _ => true⟩
          (applyE1Ops B₁ B₂ G₁ G₂ (embedAct rest) V) b =
        applyOneBlockOp B₁ B₂ G₁ G₂ S .leftFact (applyDynOps B₁ B₂ G₁ G₂ rest V) b
      rw [ih]
      simp [applyE1Layer, applyOneBlockOp, e1OpMat, dynOpMat, selG, mixRow, selBlk, blockMatS]
    · show applyE1Layer B₁ B₂ G₁ G₂ ⟨S, true, fun _ => false⟩
          (applyE1Ops B₁ B₂ G₁ G₂ (embedAct rest) V) b =
        applyOneBlockOp B₁ B₂ G₁ G₂ S .rightFact (applyDynOps B₁ B₂ G₁ G₂ rest V) b
      rw [ih]
      simp [applyE1Layer, applyOneBlockOp, e1OpMat, dynOpMat, selG, mixRow, selBlk, blockMatS]

/-- **Semantic compatibility:** on embedded Level-9 states the E1 evaluator *is*
`evalDynBlockOpState` (same `G₁ G₂`), so `E1` is a conservative semantic extension of Level 9. -/
theorem evalE1State_embedState (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st : DynBlockOpState K) :
    evalE1State p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ (embedState st) =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st := by
  unfold evalE1State evalDynBlockOpState embedState
  simp only [applyE1Ops_embed]
  apply Finset.sum_congr rfl; intro a _
  congr 1
  apply Finset.sum_congr rfl; intro b _
  congr 1
  apply Finset.prod_congr rfl; intro i _
  rcases Bool.eq_false_or_eq_true (st.mask i) with h | h <;> simp [selBlk, h]

end EmbedEval

/-! ### Part 5: The 20-step E1 certificate for `k = 10`, `ℱ = {|S| ∈ {1, 6, 10}}` -/

section K10

/-- `ℱ = {S ⊆ Fin 10 : |S| ∈ {1, 6, 10}}`. -/
def F10_1610 : Finset (Finset (Fin 10)) :=
  Finset.univ.filter (fun S => S.card = 1 ∨ S.card = 6 ∨ S.card = 10)

/-- The 6-wire block `{0, …, 5}` of the certificate. -/
def S6_1610 : Finset (Fin 10) := {0, 1, 2, 3, 4, 5}

/-- The single layer `(S6, 2, μ)` used by the certificate. -/
def lay1610 (μ : Fin 10 → Bool) : E1Layer (Fin 10) := ⟨S6_1610, true, μ⟩

/-- `μ` true exactly on the wires `< n`. -/
def ltMask (n : ℕ) : Fin 10 → Bool := fun i => decide (i.val < n)

/-- The 20-step E1 path for any `ℱ` containing the ten singletons, `{0,…,5}` and `univ`. -/
theorem E1_path_10_1610_of_mem (ℱ : Finset (Finset (Fin 10)))
    (hSingle : ∀ i : Fin 10, ({i} : Finset (Fin 10)) ∈ ℱ) (hA : S6_1610 ∈ ℱ)
    (hU : (Finset.univ : Finset (Fin 10)) ∈ ℱ) :
    Relation.ReflTransGen (E1Step ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ := by
  -- rel 0: R-K
  have s0 : E1Step ℱ ⟨false, false, fun _ => false, []⟩ ⟨true, false, fun _ => true, []⟩ :=
    E1Step.swapK false false _ _ [] (fun _ => rfl) (fun _ => rfl)
  -- rel 1: R-G insert `(S6, 2, 2)` at the root
  have s1 : E1Step ℱ ⟨true, false, fun _ => true, []⟩
      ⟨true, false, fun _ => true, [lay1610 (fun _ => true)]⟩ :=
    E1Step.insRoot true false _ [] [] (lay1610 (fun _ => true))
      (fun _ hl => by cases hl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- rel 2: R-K (layer carried across)
  have s2 : E1Step ℱ ⟨true, false, fun _ => true, [lay1610 (fun _ => true)]⟩
      ⟨false, false, fun _ => false, [lay1610 (fun _ => true)]⟩ :=
    E1Step.swapK true false _ _ _ (fun _ => rfl) (fun _ => rfl)
  -- rel 3: R-X root `{6}`
  have s3 : E1Step ℱ ⟨false, false, fun _ => false, [lay1610 (fun _ => true)]⟩
      ⟨false, true, fun i => decide (i.val = 6), [lay1610 (fun _ => true)]⟩ :=
    E1Step.rxRoot false false _ _ _ {6} (hSingle 6) (by decide) (by decide) (by decide)
  -- rel 4: R-X layer, whole block `S6`
  have s4 : E1Step ℱ ⟨false, true, fun i => decide (i.val = 6), [lay1610 (fun _ => true)]⟩
      ⟨false, false, fun i => decide (i.val = 6), [lay1610 (fun _ => false)]⟩ :=
    E1Step.rxLayer false true _ [] [] S6_1610 true _ _ S6_1610 hA (Finset.Subset.refl _)
      (by decide) (by decide) (by decide)
  -- rel 5: R-X layer, partial block `{0}`
  have s5 : E1Step ℱ ⟨false, false, fun i => decide (i.val = 6), [lay1610 (fun _ => false)]⟩
      ⟨false, true, fun i => decide (i.val = 6), [lay1610 (ltMask 1)]⟩ :=
    E1Step.rxLayer false false _ [] [] S6_1610 true _ _ {0} (hSingle 0) (by decide)
      (by decide) (by decide) (by decide)
  -- rel 6: R-X root `{6}`
  have s6 : E1Step ℱ ⟨false, true, fun i => decide (i.val = 6), [lay1610 (ltMask 1)]⟩
      ⟨false, false, fun _ => false, [lay1610 (ltMask 1)]⟩ :=
    E1Step.rxRoot false true _ _ _ {6} (hSingle 6) (by decide) (by decide) (by decide)
  -- rel 7: R-X layer `{1}`
  have s7 : E1Step ℱ ⟨false, false, fun _ => false, [lay1610 (ltMask 1)]⟩
      ⟨false, true, fun _ => false, [lay1610 (ltMask 2)]⟩ :=
    E1Step.rxLayer false false _ [] [] S6_1610 true _ _ {1} (hSingle 1) (by decide)
      (by decide) (by decide) (by decide)
  -- rel 8: R-K with a mixed-body layer present
  have s8 : E1Step ℱ ⟨false, true, fun _ => false, [lay1610 (ltMask 2)]⟩
      ⟨true, true, fun _ => true, [lay1610 (ltMask 2)]⟩ :=
    E1Step.swapK false true _ _ _ (fun _ => rfl) (fun _ => rfl)
  -- rel 9: R-X root `{6}`
  have s9 : E1Step ℱ ⟨true, true, fun _ => true, [lay1610 (ltMask 2)]⟩
      ⟨true, false, fun i => decide (i.val ≠ 6), [lay1610 (ltMask 2)]⟩ :=
    E1Step.rxRoot true true _ _ _ {6} (hSingle 6) (by decide) (by decide) (by decide)
  -- rel 10: R-X layer `{2}`
  have s10 : E1Step ℱ ⟨true, false, fun i => decide (i.val ≠ 6), [lay1610 (ltMask 2)]⟩
      ⟨true, true, fun i => decide (i.val ≠ 6), [lay1610 (ltMask 3)]⟩ :=
    E1Step.rxLayer true false _ [] [] S6_1610 true _ _ {2} (hSingle 2) (by decide)
      (by decide) (by decide) (by decide)
  -- rel 11: R-X root `{7}`
  have s11 : E1Step ℱ ⟨true, true, fun i => decide (i.val ≠ 6), [lay1610 (ltMask 3)]⟩
      ⟨true, false, fun i => decide (i.val < 6 ∨ 8 ≤ i.val), [lay1610 (ltMask 3)]⟩ :=
    E1Step.rxRoot true true _ _ _ {7} (hSingle 7) (by decide) (by decide) (by decide)
  -- rel 12: R-X layer `{3}`
  have s12 : E1Step ℱ ⟨true, false, fun i => decide (i.val < 6 ∨ 8 ≤ i.val), [lay1610 (ltMask 3)]⟩
      ⟨true, true, fun i => decide (i.val < 6 ∨ 8 ≤ i.val), [lay1610 (ltMask 4)]⟩ :=
    E1Step.rxLayer true false _ [] [] S6_1610 true _ _ {3} (hSingle 3) (by decide)
      (by decide) (by decide) (by decide)
  -- rel 13: R-X root `{8}`
  have s13 : E1Step ℱ ⟨true, true, fun i => decide (i.val < 6 ∨ 8 ≤ i.val), [lay1610 (ltMask 4)]⟩
      ⟨true, false, fun i => decide (i.val < 6 ∨ 9 ≤ i.val), [lay1610 (ltMask 4)]⟩ :=
    E1Step.rxRoot true true _ _ _ {8} (hSingle 8) (by decide) (by decide) (by decide)
  -- rel 14: R-X layer `{4}`
  have s14 : E1Step ℱ ⟨true, false, fun i => decide (i.val < 6 ∨ 9 ≤ i.val), [lay1610 (ltMask 4)]⟩
      ⟨true, true, fun i => decide (i.val < 6 ∨ 9 ≤ i.val), [lay1610 (ltMask 5)]⟩ :=
    E1Step.rxLayer true false _ [] [] S6_1610 true _ _ {4} (hSingle 4) (by decide)
      (by decide) (by decide) (by decide)
  -- rel 15: R-X root `{9}`
  have s15 : E1Step ℱ ⟨true, true, fun i => decide (i.val < 6 ∨ 9 ≤ i.val), [lay1610 (ltMask 5)]⟩
      ⟨true, false, ltMask 6, [lay1610 (ltMask 5)]⟩ :=
    E1Step.rxRoot true true _ _ _ {9} (hSingle 9) (by decide) (by decide) (by decide)
  -- rel 16: R-X layer `{5}` (the layer is now the constant `(S6, 2, 2)`)
  have s16 : E1Step ℱ ⟨true, false, ltMask 6, [lay1610 (ltMask 5)]⟩
      ⟨true, true, ltMask 6, [lay1610 (ltMask 6)]⟩ :=
    E1Step.rxLayer true false _ [] [] S6_1610 true _ _ {5} (hSingle 5) (by decide)
      (by decide) (by decide) (by decide)
  -- rel 17: R-G removal of `(S6, 2, 2)` against root cores of model 2
  have s17 : E1Step ℱ ⟨true, true, ltMask 6, [lay1610 (ltMask 6)]⟩
      ⟨true, true, ltMask 6, []⟩ :=
    E1Step.remRoot true true _ [] [] (lay1610 (ltMask 6))
      (fun _ hl => by cases hl) (by decide) (by decide)
  -- rel 18: R-X root `S6`
  have s18 : E1Step ℱ ⟨true, true, ltMask 6, []⟩ ⟨true, false, fun _ => false, []⟩ :=
    E1Step.rxRoot true true _ _ [] S6_1610 hA (fun _ hl => by cases hl) (by decide) (by decide)
  -- rel 19: R-X root `univ`
  have s19 : E1Step ℱ ⟨true, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ :=
    E1Step.rxRoot true false _ _ [] Finset.univ hU (fun _ hl => by cases hl) (by decide)
      (by decide)
  exact .head s0 (.head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7
    (.head s8 (.head s9 (.head s10 (.head s11 (.head s12 (.head s13 (.head s14 (.head s15
    (.head s16 (.head s17 (.head s18 (.single s19)))))))))))))))))))

/-- **HEADLINE THEOREM 4 — The 20-step E1 certificate (`diamond10_1610_E1_path`):**
`⟨K₁, W₁, 1̄, []⟩ →²⁰ ⟨K₂, W₂, 2̄, []⟩` in `E1Step F10_1610`, with at most one layer at any time
(replay of `cert_10_P_10_1610_d5081e0904.jsonl`: one whole-block and six partial-block (singleton)
R-X steps inside the layer on `{0,…,5}`). -/
theorem diamond10_1610_E1_path :
    Relation.ReflTransGen (E1Step F10_1610)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ :=
  E1_path_10_1610_of_mem F10_1610
    (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.card_singleton i)⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by decide))⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (by simp))⟩)

/-- **HEADLINE THEOREM 5 (`diamond10_1610_PGIdentifiable_viaE1`):** `k = 10, ℱ = {1, 6, 10}` is
identifiable, re-derived through rule E1. (Already known via `diamond_1mk_PGIdentifiable_iff`;
this is a new derivation, not a new result.) -/
theorem diamond10_1610_PGIdentifiable_viaE1 :
    PGIdentifiable (diamondGraph 10) (diamondPremises 10 F10_1610) {vE 10} ∅ :=
  diamond_PGIdentifiable_of_E1Path (by norm_num) F10_1610 diamond10_1610_E1_path

end K10

end TCOverlapBlockE1
end Causality
