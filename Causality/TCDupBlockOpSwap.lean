import Causality.TCK10Frontier

/-!
# K-Duplication Block Operator-Swap (`DupBlockOpSwap`) & the `k = 10, {2, 7, 10}` / `k = 12, {3, 7, 12}` Diamonds

This module (Module #103) adds a `K`-duplication rule (`E3`) to the Level-9 dynamic block
operator-swap calculus (`TCTNGenInvL9.DynBlockOpSwapStep`). With it, the module proves
identifiability of the two symmetric missing-singleton diamonds `F10_2710` and `F12_3712`.
`TCK10Frontier` proves that Level 9 cannot derive either of them.

## The new ingredient (`E3`, `K`-duplication)
For a cut `U`, let `M_U[x_U ; x_{Uᶜ}] = K₁(x)` be the flattening of the model-1 root tensor, and
let `G_K^U` be any `{1}`-inverse of it (`M G M = M`, from `exists_generalized_inverse`). Then
`K(x) = ∑_z ∑_y K(x_U, z) G_K^U(z, y) K(y, x_{Uᶜ})`.

A *dup root* (`DupRoot.dup U sKa mA sKb mB`) has two copies. Each copy has its own hidden model
and its own full per-wire mask:
* copy `a` is W-facing on `U` and `G_K`-facing on `Uᶜ`;
* copy `b` is W-facing on `Uᶜ` and `G_K`-facing on `U`.

The root tensor is
`R(b) = ∑_z ∑_y C_a(b|_U, z) · G_K^U(z, y) · C_b(y, b|_{Uᶜ})` (`rootT`), and the state value is
`∑_b R(b) · (applyDynOps act W_{sW})(b)` (`evalDupState`).

## Rules (`DupBlockOpSwapStep ℱ`)
* `lift`: every Level-9 step on a single root, including `swapK12` and `swapK21`.
* `swapAdj`, `swapP1L`, `swapLP1`, `swapQ2R`, `swapRQ2`: the layer-only moves, for any root.
* `swapSetA` / `swapSetB` (`RX` on a copy): need `S ∈ ℱ`, `S` disjoint from all active layers,
  and the copy's cores on `S` equal to `sW`. Copy `a` needs `S ⊆ U`; copy `b` needs
  `Disjoint S U`.
* `insProjA/B`, `remProjA/B`: projector `G_m B_m` on `S`, against copy `a` (`S ⊆ U`) or
  copy `b` (`S ⊆ Uᶜ`).
* `dupIntro` (`DUP`): a uniform single root becomes a dup root along any cut `U`, with copies of
  any models.
* `dupElim` (`UNDUP`): a dup root whose copies are both uniform becomes a uniform single root of
  any model.
* `rkA` / `rkB` (`RK`): a copy whose whole mask is uniform and equal to its own model switches
  model.

## What is proved in Lean (no placeholders or native evaluation; axioms: `propext`, `Classical.choice`, `Quot.sound`)
1. `evalDupState_step`: every step preserves `evalDupState`, for arbitrary `{1}`-inverses
   `G₁ G₂ G_K`, given `hK` and `hX` on `ℱ`.
   * `RX` and projector moves on a dup root go through `rootT_dup_expand`, the product-form
     expansion of `R(b)` over `(z, y, a, a')`, plus per-hidden-index lemmas.
   * `DUP`, `UNDUP` and `RK` are pointwise identities of `R(b)`, using `M G M = M` and `hK`.
2. `tensorDupBlockOpSwap_eq` (soundness): a derivation from `T₁ = ofDyn ⟨false, false, 0, []⟩`
   to `T₂ = ofDyn ⟨true, true, 1, []⟩` proves the signed tensor identity for all twins. There
   are no rank, positivity or stochasticity assumptions.
3. `signedDiamondIdentifiable_of_dupPath` and `diamond_PGIdentifiable_of_dupPath` (via
   `diamond_PGIdentifiable_iff_signedTensorID`).
4. `dynBlockOpSwap_to_dupBlockOpSwap`: every Level-9 derivation embeds.
5. `dupBlockOpSwapPath_10_2710` (39 steps) and `dupBlockOpSwapPath_12_3712` (35 steps): explicit
   derivations, checked step by step by the Lean kernel.
6. **Headline theorems:** `diamond10_2710_PGIdentifiable`, `diamond12_3712_PGIdentifiable`
   (and their signed forms `diamond10_2710_signedTensorID`, `diamond12_3712_signedTensorID`).
7. Strict separation: `dupBlockOpSwap_strictly_stronger_10_2710` and
   `dupBlockOpSwap_strictly_stronger_12_3712`. Each states that Level 9 fails (by the existing
   `diamond10_2710_not_DynBlockOpSwap` / `diamond12_3712_not_DynBlockOpSwap`) and that
   `DupBlockOpSwap` succeeds.

## What is NOT proved in Lean
* How the derivations were found. The two paths come from the E3 search certificates
  `research/goal1_grammar4/certs/cert_10_T_10_2710_8b01a535ed.jsonl` and
  `cert_12_T_12_3712_eb0129c062.jsonl`.
  * The script `research/goal1_grammar4/lean_gen/gen_dup_paths.py` turned them into Lean terms,
    inserting the `swapAdj` reorderings.
  * Lean re-checks every generated step, so the certificates and the script are untrusted.
* Any completeness, minimality or search-bound statement about `E3` or about the certificates.
* Any numerical twin experiments used to validate the rules.

## Deviations from the informal rule set
None of these narrows the calculus, and soundness covers all of them.
* `DUP` does not require `∅ ≠ U ≠ univ`, because `M G M = M` holds for every cut.
* `rkA` and `rkB` allow any target model `t`, not only the other model.
* `DUP`, `UNDUP` and `RK` take uniformity as hypotheses (`∀ i, mask i = m`) rather than as
  literal constant masks.
* Level-9 single-root moves enter through the single constructor `lift`.
* Projector moves on a dup root are parametrised by the model `m` through `projKind m`.
-/

open scoped BigOperators Matrix

namespace Causality
namespace TCDupBlockOpSwap

open CausalModel GeneralizedQ PartialScope TCSwapProj TCCyclicLRProj TCGroupGaugeObstruction
open TCTNGenInvL8 TCTNGenInvL9 TCK10Frontier TCFourierObstruction

set_option linter.unusedSectionVars false

/-! ### Part 1: States and the step relation -/

section Calculus

/-- Root of a `DupBlockOpSwap` state.
* `single sK mask`: one copy of `K`, hidden model `sK`, per-wire core model `mask`, all cores W-facing.
* `dup U sKa mA sKb mB`: a `K`-duplicated root along the cut `U`. Copy `a` (model `sKa`, mask `mA`)
  is W-facing on `U` and `G_K`-facing on `Uᶜ`; copy `b` (model `sKb`, mask `mB`) is W-facing on
  `Uᶜ` and `G_K`-facing on `U`. -/
inductive DupRoot (K : Type) where
  | single (sK : Bool) (mask : K → Bool)
  | dup (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)

/-- State of a `DupBlockOpSwap` derivation: root, `W`-model `sW`, and the active block-operator
list (head = outermost, adjacent to the root cores; last = adjacent to `W`). -/
structure DupState (K : Type) where
  root : DupRoot K
  sW : Bool
  active : List (Finset K × BlockOpKind)

/-- Embedding of Level-9 states as single-root states. -/
def ofDyn {K : Type} (st : DynBlockOpState K) : DupState K :=
  ⟨.single st.sK st.mask, st.sW, st.active⟩

/-- Projector kind for model `m` (`false ↦ proj1 = G₁B₁`, `true ↦ proj2 = G₂B₂`). -/
def projKind : Bool → BlockOpKind
  | false => .proj1
  | true => .proj2

/-- Single-step relation of the `K`-duplication block operator-swap calculus. -/
inductive DupBlockOpSwapStep {K : Type} [Fintype K] [DecidableEq K]
    (ℱ : Finset (Finset K)) : DupState K → DupState K → Prop where
  /-- Every Level-9 move on a single root. -/
  | lift {st₁ st₂ : DynBlockOpState K} (h : DynBlockOpSwapStep ℱ st₁ st₂) :
      DupBlockOpSwapStep ℱ (ofDyn st₁) (ofDyn st₂)
  /-- Layer-only moves, for an arbitrary root. -/
  | swapAdj (r : DupRoot K) (sW : Bool) (pre : List (Finset K × BlockOpKind))
      (S T : Finset K) (k₁ k₂ : BlockOpKind) (rest : List (Finset K × BlockOpKind))
      (hdisj : Disjoint S T) :
      DupBlockOpSwapStep ℱ ⟨r, sW, pre ++ (S, k₁) :: (T, k₂) :: rest⟩
        ⟨r, sW, pre ++ (T, k₂) :: (S, k₁) :: rest⟩
  | swapP1L (r : DupRoot K) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DupBlockOpSwapStep ℱ ⟨r, false, (S, .proj1) :: act⟩ ⟨r, true, (S, .leftFact) :: act⟩
  | swapLP1 (r : DupRoot K) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DupBlockOpSwapStep ℱ ⟨r, true, (S, .leftFact) :: act⟩ ⟨r, false, (S, .proj1) :: act⟩
  | swapQ2R (r : DupRoot K) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DupBlockOpSwapStep ℱ ⟨r, true, (S, .proj2) :: act⟩ ⟨r, false, (S, .rightFact) :: act⟩
  | swapRQ2 (r : DupRoot K) (act : List (Finset K × BlockOpKind))
      (S : Finset K) (hS : S ∈ ℱ) (hdisj : ActiveDisjointFrom S act) :
      DupBlockOpSwapStep ℱ ⟨r, false, (S, .rightFact) :: act⟩ ⟨r, true, (S, .proj2) :: act⟩
  /-- Root swap (`RX`) on the W-facing cores of copy `a` (`S ⊆ U`). -/
  | swapSetA (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (sW : Bool) (act : List (Finset K × BlockOpKind)) (S : Finset K) (hS : S ∈ ℱ)
      (hSU : S ⊆ U) (hdisj : ActiveDisjointFrom S act) (hmask : ∀ i ∈ S, mA i = sW) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩
        ⟨.dup U sKa (fun i => if i ∈ S then !sW else mA i) sKb mB, !sW, act⟩
  /-- Root swap (`RX`) on the W-facing cores of copy `b` (`S ⊆ Uᶜ`). -/
  | swapSetB (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (sW : Bool) (act : List (Finset K × BlockOpKind)) (S : Finset K) (hS : S ∈ ℱ)
      (hSU : Disjoint S U) (hdisj : ActiveDisjointFrom S act) (hmask : ∀ i ∈ S, mB i = sW) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩
        ⟨.dup U sKa mA sKb (fun i => if i ∈ S then !sW else mB i), !sW, act⟩
  /-- Insert / remove a projector `G_m B_m` on `S ⊆ U` against copy `a`. -/
  | insProjA (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (sW : Bool) (act : List (Finset K × BlockOpKind)) (S : Finset K) (m : Bool)
      (hSU : S ⊆ U) (hdisj : ActiveDisjointFrom S act) (hmask : ∀ i ∈ S, mA i = m) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩
        ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩
  | remProjA (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (sW : Bool) (act : List (Finset K × BlockOpKind)) (S : Finset K) (m : Bool)
      (hSU : S ⊆ U) (hdisj : ActiveDisjointFrom S act) (hmask : ∀ i ∈ S, mA i = m) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩
        ⟨.dup U sKa mA sKb mB, sW, act⟩
  /-- Insert / remove a projector `G_m B_m` on `S ⊆ Uᶜ` against copy `b`. -/
  | insProjB (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (sW : Bool) (act : List (Finset K × BlockOpKind)) (S : Finset K) (m : Bool)
      (hSU : Disjoint S U) (hdisj : ActiveDisjointFrom S act) (hmask : ∀ i ∈ S, mB i = m) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩
        ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩
  | remProjB (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (sW : Bool) (act : List (Finset K × BlockOpKind)) (S : Finset K) (m : Bool)
      (hSU : Disjoint S U) (hdisj : ActiveDisjointFrom S act) (hmask : ∀ i ∈ S, mB i = m) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩
        ⟨.dup U sKa mA sKb mB, sW, act⟩
  /-- `DUP`: duplicate a uniform single root along any cut `U` (copies uniform, any models). -/
  | dupIntro (sK : Bool) (mask : K → Bool) (U : Finset K) (ma : Bool) (mA : K → Bool)
      (mb : Bool) (mB : K → Bool) (sW : Bool) (act : List (Finset K × BlockOpKind))
      (hmask : ∀ i, mask i = sK) (hA : ∀ i, mA i = ma) (hB : ∀ i, mB i = mb) :
      DupBlockOpSwapStep ℱ ⟨.single sK mask, sW, act⟩ ⟨.dup U ma mA mb mB, sW, act⟩
  /-- `UNDUP`: merge a dup root with both copies uniform into a uniform single root. -/
  | dupElim (U : Finset K) (ma : Bool) (mA : K → Bool) (mb : Bool) (mB : K → Bool)
      (t : Bool) (mask : K → Bool) (sW : Bool) (act : List (Finset K × BlockOpKind))
      (hA : ∀ i, mA i = ma) (hB : ∀ i, mB i = mb) (hmask : ∀ i, mask i = t) :
      DupBlockOpSwapStep ℱ ⟨.dup U ma mA mb mB, sW, act⟩ ⟨.single t mask, sW, act⟩
  /-- `RK` on copy `a`: a uniform copy switches model. -/
  | rkA (U : Finset K) (ma : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
      (t : Bool) (mA' : K → Bool) (sW : Bool) (act : List (Finset K × BlockOpKind))
      (hA : ∀ i, mA i = ma) (hA' : ∀ i, mA' i = t) :
      DupBlockOpSwapStep ℱ ⟨.dup U ma mA sKb mB, sW, act⟩ ⟨.dup U t mA' sKb mB, sW, act⟩
  /-- `RK` on copy `b`: a uniform copy switches model. -/
  | rkB (U : Finset K) (sKa : Bool) (mA : K → Bool) (mb : Bool) (mB : K → Bool)
      (t : Bool) (mB' : K → Bool) (sW : Bool) (act : List (Finset K × BlockOpKind))
      (hB : ∀ i, mB i = mb) (hB' : ∀ i, mB' i = t) :
      DupBlockOpSwapStep ℱ ⟨.dup U sKa mA mb mB, sW, act⟩ ⟨.dup U sKa mA t mB', sW, act⟩

/-- Every Level-9 derivation embeds as a single-root `DupBlockOpSwap` derivation. -/
theorem dynBlockOpSwap_to_dupBlockOpSwap {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)} {st₁ st₂ : DynBlockOpState K}
    (h : Relation.ReflTransGen (DynBlockOpSwapStep ℱ) st₁ st₂) :
    Relation.ReflTransGen (DupBlockOpSwapStep ℱ) (ofDyn st₁) (ofDyn st₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (DupBlockOpSwapStep.lift hs)

end Calculus

/-! ### Part 2: Contraction semantics and soundness -/

section Eval

variable {K : Type} [Fintype K] [DecidableEq K]
variable {I_A : Type} [Fintype I_A] [DecidableEq I_A]
variable {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

/-- One root copy `C(x) = ∑_a p_{sK}(a) ∏_i B_{mask i, i}(a, x_i)`. -/
def copyT (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (sK : Bool) (mask : K → Bool)
    (x : ∀ i : K, I i) : ℝ :=
  ∑ a : I_A, (if sK then p₂ a else p₁ a) * ∏ i : K, (if mask i then B₂ i else B₁ i) a (x i)

/-- Flattening `M_U[x_U ; x_{Uᶜ}] = K₁(x)` of the model-1 root tensor along the cut `U`. -/
def flatK (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (U : Finset K) :
    Matrix (∀ i : U, I i) (∀ i : (Finset.univ \ U : Finset K), I i) ℝ :=
  Matrix.of fun xU xR => copyT p₁ p₂ B₁ B₂ false (fun _ => false) (mergeSub (I := I) U xU xR)

/-- Root tensor `R(b)`. For a dup root,
`R(b) = ∑_z ∑_y C_a(b|_U, z) · G_K^U(z, y) · C_b(y, b|_{Uᶜ})`. -/
def rootT (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ) :
    DupRoot K → (∀ i : K, I i) → ℝ
  | .single sK mask, b => copyT p₁ p₂ B₁ B₂ sK mask b
  | .dup U sKa mA sKb mB, b =>
      ∑ z : (∀ i : (Finset.univ \ U : Finset K), I i), ∑ y : (∀ i : U, I i),
        copyT p₁ p₂ B₁ B₂ sKa mA (mergeSub (I := I) U (fun i => b i.val) z) * GK U z y *
        copyT p₁ p₂ B₁ B₂ sKb mB (mergeSub (I := I) U y (fun i => b i.val))

/-- Scalar value of a `DupState`: `∑_b R(b) · (applyDynOps act W_{sW})(b)`. -/
def evalDupState (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st : DupState K) : ℝ :=
  ∑ b : (∀ i : K, I i), rootT p₁ p₂ B₁ B₂ GK st.root b *
    applyDynOps B₁ B₂ G₁ G₂ st.active (if st.sW then W₂ else W₁) b

/-! #### Copies of the private Level-9 helpers -/

private lemma dPatchS_comm {S T : Finset K} (hdisj : Disjoint S T)
    (yS : ∀ i : S, I i) (yT : ∀ i : T, I i) (b : ∀ i : K, I i) :
    patchS T yT (patchS S yS b) = patchS S yS (patchS T yT b) := by
  funext j
  unfold patchS
  by_cases hjS : j ∈ S
  · have hjT : j ∉ T := Finset.disjoint_left.mp hdisj hjS
    simp [hjS, hjT]
  · by_cases hjT : j ∈ T <;> simp [hjS, hjT]

private lemma dRestrict_patchS_disj {S T : Finset K} (hdisj : Disjoint S T)
    (yS : ∀ i : S, I i) (b : ∀ i : K, I i) :
    (fun i : T => patchS S yS b i.val) = (fun i : T => b i.val) := by
  funext i
  have hi : i.val ∉ S := Finset.disjoint_right.mp hdisj i.2
  simp [patchS, hi]

private lemma dApplyOneBlockOp_comm (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    {S T : Finset K} (hdisj : Disjoint S T) (k₁ k₂ : BlockOpKind)
    (W : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    applyOneBlockOp B₁ B₂ G₁ G₂ S k₁ (applyOneBlockOp B₁ B₂ G₁ G₂ T k₂ W) b =
    applyOneBlockOp B₁ B₂ G₁ G₂ T k₂ (applyOneBlockOp B₁ B₂ G₁ G₂ S k₁ W) b := by
  unfold applyOneBlockOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro yT _
  apply Finset.sum_congr rfl; intro yS _
  rw [dRestrict_patchS_disj hdisj yS b, dRestrict_patchS_disj hdisj.symm yT b,
      dPatchS_comm hdisj yS yT b]
  ring

private def dSplitEquivS (S : Finset K) :
    (∀ i : K, I i) ≃ (∀ i : S, I i) × (∀ i : (Finset.univ \ S : Finset K), I i) where
  toFun b := (fun i => b i.val, fun i => b i.val)
  invFun p j :=
    if hj : j ∈ S then p.1 ⟨j, hj⟩
    else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  left_inv b := by
    funext j; by_cases hj : j ∈ S <;> simp [hj]
  right_inv p := by
    ext i
    · simp [i.2]
    · have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      simp [hi]

private lemma dSum_splitS (S : Finset K) (f : (∀ i : K, I i) → ℝ) :
    (∑ b : (∀ i : K, I i), f b) =
    ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), f ((dSplitEquivS S).symm (bS, bR)) := by
  rw [← Equiv.sum_comp (dSplitEquivS S).symm]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private lemma dPatchS_splitEquivS_symm (S : Finset K)
    (y bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset K), I i) :
    patchS S y ((dSplitEquivS S).symm (bS, bR)) = (dSplitEquivS S).symm (y, bR) := by
  funext j
  unfold patchS dSplitEquivS
  by_cases hj : j ∈ S <;> simp [hj]

private lemma dRestrict_splitEquivS_symm (S : Finset K)
    (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset K), I i) :
    (fun i : S => (dSplitEquivS S).symm (bS, bR) i.val) = bS := by
  funext i; simp [dSplitEquivS, i.2]

private lemma dProd_splitS (S : Finset K) (g : ∀ i : K, I i → ℝ)
    (bS : ∀ i : S, I i) (bR : ∀ i : (Finset.univ \ S : Finset K), I i) :
    (∏ i : K, g i ((dSplitEquivS S).symm (bS, bR) i)) =
    (∏ i : S, g i.val (bS i)) *
      (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) := by
  have h1 : (∏ i : K, g i ((dSplitEquivS S).symm (bS, bR) i)) =
      (∏ i ∈ S, g i ((dSplitEquivS S).symm (bS, bR) i)) *
      (∏ i ∈ (Finset.univ \ S : Finset K), g i ((dSplitEquivS S).symm (bS, bR) i)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    have hu : S ∪ (Finset.univ \ S : Finset K) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [hu]
  rw [h1]
  congr 1
  · rw [← Finset.prod_coe_sort S]
    apply Finset.prod_congr rfl; intro i _; simp [dSplitEquivS, i.2]
  · rw [← Finset.prod_coe_sort (Finset.univ \ S)]
    apply Finset.prod_congr rfl; intro i _
    have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
    simp [dSplitEquivS, hi]

private lemma dSum_blockMat_applyDynOps_eq (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (hdisj : ActiveDisjointFrom S act)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hX : ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * W₁ (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * W₂ (patchS S y b))) :
    ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) := by
  induction act with
  | nil => exact hX
  | cons hd tl ih =>
    rcases hd with ⟨T, kind⟩
    have hST : Disjoint S T := hdisj (T, kind) (List.mem_cons_self ..)
    have htl : ActiveDisjointFrom S tl := fun p hp => hdisj p (List.mem_cons_of_mem _ hp)
    intro a b
    simp only [applyDynOps, applyOneBlockOp, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro yT _
    have hL : (∑ y : (∀ i : S, I i),
        blockMatS B₁ S a y * (dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => patchS S y b i.val) yT *
          applyDynOps B₁ B₂ G₁ G₂ tl W₁ (patchS T yT (patchS S y b)))) =
      dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => b i.val) yT *
        ∑ y : (∀ i : S, I i),
          blockMatS B₁ S a y * applyDynOps B₁ B₂ G₁ G₂ tl W₁ (patchS S y (patchS T yT b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [dRestrict_patchS_disj hST y b, dPatchS_comm hST y yT b]; ring
    have hR : (∑ y : (∀ i : S, I i),
        blockMatS B₂ S a y * (dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => patchS S y b i.val) yT *
          applyDynOps B₁ B₂ G₁ G₂ tl W₂ (patchS T yT (patchS S y b)))) =
      dynOpMat B₁ B₂ G₁ G₂ kind T (fun i => b i.val) yT *
        ∑ y : (∀ i : S, I i),
          blockMatS B₂ S a y * applyDynOps B₁ B₂ G₁ G₂ tl W₂ (patchS S y (patchS T yT b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [dRestrict_patchS_disj hST y b, dPatchS_comm hST y yT b]; ring
    rw [hL, hR, ih htl a (patchS T yT b)]

private lemma dSum_blockMat_proj (B : ∀ i : K, I_A → I i → ℝ) (S : Finset K)
    (G : Matrix (∀ i : S, I i) I_A ℝ)
    (hG : Matrix.of (blockMatS B S) * G * Matrix.of (blockMatS B S) = Matrix.of (blockMatS B S))
    (a : I_A) (y : ∀ i : S, I i) :
    (∑ x : (∀ i : S, I i), blockMatS B S a x * (∑ a' : I_A, G x a' * blockMatS B S a' y)) =
    blockMatS B S a y := by
  have h := congrFun (congrFun hG a) y
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  calc (∑ x : (∀ i : S, I i), blockMatS B S a x * (∑ a' : I_A, G x a' * blockMatS B S a' y))
      = ∑ a' : I_A, (∑ x : (∀ i : S, I i), blockMatS B S a x * G x a') * blockMatS B S a' y := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a' _
          apply Finset.sum_congr rfl; intro x _; ring
    _ = blockMatS B S a y := h

/-- `hX` in `patchS` form. -/
private lemma dHX_patch (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (S : Finset K)
    (hXS : ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    (a : I_A) (b : ∀ i : K, I i) :
    (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * W₁ (patchS S y b)) =
    (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * W₂ (patchS S y b)) := by
  let bR : ∀ i : (Finset.univ \ S : Finset K), I i := fun i => b i.val
  have h := hXS a bR
  have hm : ∀ y : (∀ i : S, I i), mergeSub (I := I) S y bR = patchS S y b := by
    intro y; funext j; unfold mergeSub patchS; by_cases hj : j ∈ S <;> simp [hj, bR]
  simpa [blockMatS, hm] using h

/-! #### Layer-only moves are pointwise identities -/

private lemma dApplyDynOps_congr (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ) :
    ∀ (l : List (Finset K × BlockOpKind)) (W₁' W₂' : (∀ i : K, I i) → ℝ),
      (∀ x, W₁' x = W₂' x) → ∀ x,
        applyDynOps B₁ B₂ G₁ G₂ l W₁' x = applyDynOps B₁ B₂ G₁ G₂ l W₂' x := by
  intro l
  induction l with
  | nil => intro W₁' W₂' hW x; exact hW x
  | cons hd tl ih =>
    rcases hd with ⟨U, kU⟩
    intro W₁' W₂' hW x
    simp only [applyDynOps, applyOneBlockOp]
    apply Finset.sum_congr rfl; intro y _
    rw [ih W₁' W₂' hW]

private lemma dApplyDynOps_append (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ) :
    ∀ (l₁ l₂ : List (Finset K × BlockOpKind)) (W : (∀ i : K, I i) → ℝ) (x : ∀ i : K, I i),
      applyDynOps B₁ B₂ G₁ G₂ (l₁ ++ l₂) W x =
      applyDynOps B₁ B₂ G₁ G₂ l₁ (applyDynOps B₁ B₂ G₁ G₂ l₂ W) x := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ W x; rfl
  | cons hd tl ih =>
    rcases hd with ⟨U, kU⟩
    intro l₂ W x
    simp only [List.cons_append, applyDynOps, applyOneBlockOp]
    apply Finset.sum_congr rfl; intro y _
    rw [ih l₂ W]

private lemma dPw_swapAdj (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (pre : List (Finset K × BlockOpKind)) (S T : Finset K) (k₁ k₂ : BlockOpKind)
    (rest : List (Finset K × BlockOpKind)) (hdisj : Disjoint S T)
    (W : (∀ i : K, I i) → ℝ) (b : ∀ i : K, I i) :
    applyDynOps B₁ B₂ G₁ G₂ (pre ++ (S, k₁) :: (T, k₂) :: rest) W b =
    applyDynOps B₁ B₂ G₁ G₂ (pre ++ (T, k₂) :: (S, k₁) :: rest) W b := by
  rw [dApplyDynOps_append, dApplyDynOps_append]
  exact dApplyDynOps_congr B₁ B₂ G₁ G₂ pre _ _
    (fun x => dApplyOneBlockOp_comm B₁ B₂ G₁ G₂ hdisj k₁ k₂ (applyDynOps B₁ B₂ G₁ G₂ rest W) x) b

/-- Generic pointwise flip of the head operator `(S, kx) ↦ (S, ky)` with `W`-swap `Wx ↦ Wy`. -/
private lemma dPw_flip (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (G : Matrix (∀ i : S, I i) I_A ℝ) (Bx By : ∀ i : K, I_A → I i → ℝ)
    (Wx Wy : (∀ i : K, I i) → ℝ) (kx ky : BlockOpKind)
    (hkx : ∀ x y, dynOpMat B₁ B₂ G₁ G₂ kx S x y = ∑ a' : I_A, G x a' * blockMatS Bx S a' y)
    (hky : ∀ x y, dynOpMat B₁ B₂ G₁ G₂ ky S x y = ∑ a' : I_A, G x a' * blockMatS By S a' y)
    (hc : ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS Bx S a y * applyDynOps B₁ B₂ G₁ G₂ act Wx (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS By S a y * applyDynOps B₁ B₂ G₁ G₂ act Wy (patchS S y b)))
    (b : ∀ i : K, I i) :
    applyDynOps B₁ B₂ G₁ G₂ ((S, kx) :: act) Wx b =
    applyDynOps B₁ B₂ G₁ G₂ ((S, ky) :: act) Wy b := by
  simp only [applyDynOps, applyOneBlockOp, hkx, hky]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a' _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hc a' b]

/-! #### Per-hidden-index root lemmas -/

/-- Directional root swap on `S` for a fixed product-form root `∏_i g_i(b_i)`. -/
private lemma dCore_swap_dir (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (Bx By : ∀ i : K, I_A → I i → ℝ) (Wx Wy : (∀ i : K, I i) → ℝ)
    (hc : ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS Bx S a y * applyDynOps B₁ B₂ G₁ G₂ act Wx (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS By S a y * applyDynOps B₁ B₂ G₁ G₂ act Wy (patchS S y b)))
    (a : I_A) (g g' : ∀ i : K, I i → ℝ)
    (hg : ∀ i ∈ S, g i = Bx i a) (hg' : ∀ i ∈ S, g' i = By i a) (hgg : ∀ i ∉ S, g' i = g i) :
    (∑ b : (∀ i : K, I i), (∏ i : K, g i (b i)) * applyDynOps B₁ B₂ G₁ G₂ act Wx b) =
    (∑ b : (∀ i : K, I i), (∏ i : K, g' i (b i)) * applyDynOps B₁ B₂ G₁ G₂ act Wy b) := by
  rw [dSum_splitS S, dSum_splitS S]
  apply Finset.sum_congr rfl; intro bR _
  have h_l : ∀ bS : (∀ i : S, I i),
      (∏ i : K, g i ((dSplitEquivS S).symm (bS, bR) i)) =
      blockMatS Bx S a bS * (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) := by
    intro bS
    rw [dProd_splitS S g bS bR]
    congr 1; unfold blockMatS; apply Finset.prod_congr rfl; intro i _; rw [hg i.val i.2]
  have h_r : ∀ bS : (∀ i : S, I i),
      (∏ i : K, g' i ((dSplitEquivS S).symm (bS, bR) i)) =
      blockMatS By S a bS * (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) := by
    intro bS
    rw [dProd_splitS S g' bS bR]
    congr 1
    · unfold blockMatS; apply Finset.prod_congr rfl; intro i _; rw [hg' i.val i.2]
    · apply Finset.prod_congr rfl; intro i _; rw [hgg i.val (Finset.mem_sdiff.mp i.2).2]
  simp_rw [h_l, h_r]
  have hpull : ∀ (Bz : ∀ i : K, I_A → I i → ℝ) (Wz : (∀ i : K, I i) → ℝ),
      (∑ bS : (∀ i : S, I i), blockMatS Bz S a bS *
          (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) *
          applyDynOps B₁ B₂ G₁ G₂ act Wz ((dSplitEquivS S).symm (bS, bR))) =
      (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) *
        ∑ bS : (∀ i : S, I i), blockMatS Bz S a bS *
          applyDynOps B₁ B₂ G₁ G₂ act Wz ((dSplitEquivS S).symm (bS, bR)) := by
    intro Bz Wz
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bS _; ring
  rw [hpull, hpull]
  congr 1
  by_cases hne : Nonempty (∀ i : S, I i)
  · obtain ⟨y₀⟩ := hne
    have hpe : ∀ bS : (∀ i : S, I i),
        (dSplitEquivS S).symm (bS, bR) = patchS S bS ((dSplitEquivS S).symm (y₀, bR)) :=
      fun bS => (dPatchS_splitEquivS_symm S bS y₀ bR).symm
    calc (∑ bS : (∀ i : S, I i), blockMatS Bx S a bS *
            applyDynOps B₁ B₂ G₁ G₂ act Wx ((dSplitEquivS S).symm (bS, bR)))
        = ∑ bS : (∀ i : S, I i), blockMatS Bx S a bS *
            applyDynOps B₁ B₂ G₁ G₂ act Wx (patchS S bS ((dSplitEquivS S).symm (y₀, bR))) :=
          Finset.sum_congr rfl fun bS _ => by rw [← hpe bS]
      _ = ∑ bS : (∀ i : S, I i), blockMatS By S a bS *
            applyDynOps B₁ B₂ G₁ G₂ act Wy (patchS S bS ((dSplitEquivS S).symm (y₀, bR))) :=
          hc a _
      _ = ∑ bS : (∀ i : S, I i), blockMatS By S a bS *
            applyDynOps B₁ B₂ G₁ G₂ act Wy ((dSplitEquivS S).symm (bS, bR)) :=
          Finset.sum_congr rfl fun bS _ => by rw [← hpe bS]
  · have : IsEmpty (∀ i : S, I i) := not_nonempty_iff.mp hne
    rw [Fintype.sum_empty, Fintype.sum_empty]

/-- Projector absorption on `S` for a fixed product-form root `∏_i g_i(b_i)` with `g = B(a)` on `S`. -/
private lemma dCore_proj (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (B : ∀ i : K, I_A → I i → ℝ) (G : Matrix (∀ i : S, I i) I_A ℝ)
    (hG : Matrix.of (blockMatS B S) * G * Matrix.of (blockMatS B S) = Matrix.of (blockMatS B S))
    (kind : BlockOpKind)
    (hkind : ∀ x y, dynOpMat B₁ B₂ G₁ G₂ kind S x y = ∑ a' : I_A, G x a' * blockMatS B S a' y)
    (W : (∀ i : K, I i) → ℝ) (a : I_A) (g : ∀ i : K, I i → ℝ) (hg : ∀ i ∈ S, g i = B i a) :
    (∑ b : (∀ i : K, I i), (∏ i : K, g i (b i)) * applyDynOps B₁ B₂ G₁ G₂ act W b) =
    (∑ b : (∀ i : K, I i), (∏ i : K, g i (b i)) *
      applyDynOps B₁ B₂ G₁ G₂ ((S, kind) :: act) W b) := by
  rw [dSum_splitS S, dSum_splitS S]
  apply Finset.sum_congr rfl; intro bR _
  have hfac : ∀ bS : (∀ i : S, I i),
      (∏ i : K, g i ((dSplitEquivS S).symm (bS, bR) i)) =
      blockMatS B S a bS * (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) := by
    intro bS
    rw [dProd_splitS S g bS bR]
    congr 1; unfold blockMatS; apply Finset.prod_congr rfl; intro i _; rw [hg i.val i.2]
  simp_rw [hfac, applyDynOps, applyOneBlockOp, dRestrict_splitEquivS_symm,
    dPatchS_splitEquivS_symm]
  symm
  calc (∑ bS : (∀ i : S, I i),
          blockMatS B S a bS * (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) *
          ∑ y : (∀ i : S, I i), dynOpMat B₁ B₂ G₁ G₂ kind S bS y *
            applyDynOps B₁ B₂ G₁ G₂ act W ((dSplitEquivS S).symm (y, bR)))
      = ∑ y : (∀ i : S, I i),
          (∑ bS : (∀ i : S, I i), blockMatS B S a bS * dynOpMat B₁ B₂ G₁ G₂ kind S bS y) *
          (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) *
          applyDynOps B₁ B₂ G₁ G₂ act W ((dSplitEquivS S).symm (y, bR)) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro bS _; ring
    _ = ∑ y : (∀ i : S, I i),
          blockMatS B S a y * (∏ i : (Finset.univ \ S : Finset K), g i.val (bR i)) *
          applyDynOps B₁ B₂ G₁ G₂ act W ((dSplitEquivS S).symm (y, bR)) := by
          apply Finset.sum_congr rfl; intro y _
          rw [show (∑ bS : (∀ i : S, I i), blockMatS B S a bS * dynOpMat B₁ B₂ G₁ G₂ kind S bS y) =
              blockMatS B S a y by simp_rw [hkind]; exact dSum_blockMat_proj B S G hG a y]

/-- Generic root swap for any root with a finite product-form expansion. -/
private lemma dGen_swap (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (Bx By : ∀ i : K, I_A → I i → ℝ) (Wx Wy : (∀ i : K, I i) → ℝ)
    (hc : ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS Bx S a y * applyDynOps B₁ B₂ G₁ G₂ act Wx (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS By S a y * applyDynOps B₁ B₂ G₁ G₂ act Wy (patchS S y b)))
    {H : Type} [Fintype H] (c : H → ℝ) (g g' : H → ∀ i : K, I i → ℝ) (α : H → I_A)
    (R R' : (∀ i : K, I i) → ℝ)
    (hR : ∀ b, R b = ∑ h : H, c h * ∏ i : K, g h i (b i))
    (hR' : ∀ b, R' b = ∑ h : H, c h * ∏ i : K, g' h i (b i))
    (hg : ∀ h, ∀ i ∈ S, g h i = Bx i (α h)) (hg' : ∀ h, ∀ i ∈ S, g' h i = By i (α h))
    (hgg : ∀ h, ∀ i ∉ S, g' h i = g h i) :
    (∑ b : (∀ i : K, I i), R b * applyDynOps B₁ B₂ G₁ G₂ act Wx b) =
    (∑ b : (∀ i : K, I i), R' b * applyDynOps B₁ B₂ G₁ G₂ act Wy b) := by
  simp_rw [hR, hR', Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    dCore_swap_dir B₁ B₂ G₁ G₂ S act Bx By Wx Wy hc (α h) (g h) (g' h) (hg h) (hg' h) (hgg h)]

/-- Generic projector insertion for any root with a finite product-form expansion. -/
private lemma dGen_proj (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (S : Finset K) (act : List (Finset K × BlockOpKind))
    (B : ∀ i : K, I_A → I i → ℝ) (G : Matrix (∀ i : S, I i) I_A ℝ)
    (hG : Matrix.of (blockMatS B S) * G * Matrix.of (blockMatS B S) = Matrix.of (blockMatS B S))
    (kind : BlockOpKind)
    (hkind : ∀ x y, dynOpMat B₁ B₂ G₁ G₂ kind S x y = ∑ a' : I_A, G x a' * blockMatS B S a' y)
    (W : (∀ i : K, I i) → ℝ)
    {H : Type} [Fintype H] (c : H → ℝ) (g : H → ∀ i : K, I i → ℝ) (α : H → I_A)
    (R : (∀ i : K, I i) → ℝ)
    (hR : ∀ b, R b = ∑ h : H, c h * ∏ i : K, g h i (b i))
    (hg : ∀ h, ∀ i ∈ S, g h i = B i (α h)) :
    (∑ b : (∀ i : K, I i), R b * applyDynOps B₁ B₂ G₁ G₂ act W b) =
    (∑ b : (∀ i : K, I i), R b * applyDynOps B₁ B₂ G₁ G₂ ((S, kind) :: act) W b) := by
  simp_rw [hR, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro h _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    dCore_proj B₁ B₂ G₁ G₂ S act B G hG kind hkind W (α h) (g h) (hg h)]

/-! #### Product-form expansion of the dup root -/

/-- Coefficient of the dup-root expansion, indexed by `h = (z, y, a, a')`. -/
def dupC (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
    (h : (∀ i : (Finset.univ \ U : Finset K), I i) × (∀ i : U, I i) × I_A × I_A) : ℝ :=
  (if sKa then p₂ h.2.2.1 else p₁ h.2.2.1) * (if sKb then p₂ h.2.2.2 else p₁ h.2.2.2) *
    GK U h.1 h.2.1 *
    (∏ i : (Finset.univ \ U : Finset K), (if mA i.val then B₂ i.val else B₁ i.val) h.2.2.1 (h.1 i)) *
    (∏ i : U, (if mB i.val then B₂ i.val else B₁ i.val) h.2.2.2 (h.2.1 i))

/-- W-facing core of the dup-root expansion on wire `i`. -/
def dupG (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (U : Finset K) (mA mB : K → Bool)
    (h : (∀ i : (Finset.univ \ U : Finset K), I i) × (∀ i : U, I i) × I_A × I_A)
    (i : K) : I i → ℝ :=
  if i ∈ U then (if mA i then B₂ i else B₁ i) h.2.2.1 else (if mB i then B₂ i else B₁ i) h.2.2.2

private lemma dProd_merge (U : Finset K) (f : ∀ i : K, I i → ℝ) (xU : ∀ i : U, I i)
    (xR : ∀ i : (Finset.univ \ U : Finset K), I i) :
    (∏ i : K, f i (mergeSub (I := I) U xU xR i)) =
    (∏ i : U, f i.val (xU i)) * ∏ i : (Finset.univ \ U : Finset K), f i.val (xR i) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ U), mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort U]
    apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
  · rw [← Finset.prod_coe_sort (Finset.univ \ U)]
    apply Finset.prod_congr rfl; intro i _
    have hi : i.val ∉ U := (Finset.mem_sdiff.mp i.2).2
    simp [mergeSub, hi]

private lemma dProd_split_b (U : Finset K) (f : ∀ i : K, I i → ℝ) (b : ∀ i : K, I i) :
    (∏ i : K, f i (b i)) =
    (∏ i : U, f i.val (b i.val)) * ∏ i : (Finset.univ \ U : Finset K), f i.val (b i.val) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ U), mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort U]
  · rw [← Finset.prod_coe_sort (Finset.univ \ U)]

private lemma dCopy_merge (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (m : K → Bool) (a : I_A)
    (U : Finset K) (xU : ∀ i : U, I i) (xR : ∀ i : (Finset.univ \ U : Finset K), I i) :
    (∏ i : K, (if m i then B₂ i else B₁ i) a (mergeSub (I := I) U xU xR i)) =
    (∏ i : U, (if m i.val then B₂ i.val else B₁ i.val) a (xU i)) *
      ∏ i : (Finset.univ \ U : Finset K), (if m i.val then B₂ i.val else B₁ i.val) a (xR i) :=
  dProd_merge U (fun i x => (if m i then B₂ i else B₁ i) a x) xU xR

private lemma dDupG_split (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (U : Finset K) (mA mB : K → Bool)
    (h : (∀ i : (Finset.univ \ U : Finset K), I i) × (∀ i : U, I i) × I_A × I_A)
    (b : ∀ i : K, I i) :
    (∏ i : K, dupG B₁ B₂ U mA mB h i (b i)) =
    (∏ i : U, (if mA i.val then B₂ i.val else B₁ i.val) h.2.2.1 (b i.val)) *
      ∏ i : (Finset.univ \ U : Finset K), (if mB i.val then B₂ i.val else B₁ i.val) h.2.2.2 (b i.val) := by
  rw [dProd_split_b U (fun i x => dupG B₁ B₂ U mA mB h i x) b]
  congr 1
  · apply Finset.prod_congr rfl; intro i _; simp [dupG, i.2]
  · apply Finset.prod_congr rfl; intro i _
    have hi : i.val ∉ U := (Finset.mem_sdiff.mp i.2).2
    simp [dupG, hi]

/-- **Dup-root expansion:** `R(b) = ∑_{(z, y, a, a')} c(z, y, a, a') ∏_i g_{(z,y,a,a'), i}(b_i)`. -/
lemma rootT_dup_expand (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (U : Finset K) (sKa : Bool) (mA : K → Bool) (sKb : Bool) (mB : K → Bool)
    (b : ∀ i : K, I i) :
    rootT p₁ p₂ B₁ B₂ GK (.dup U sKa mA sKb mB) b =
    ∑ h : (∀ i : (Finset.univ \ U : Finset K), I i) × (∀ i : U, I i) × I_A × I_A,
      dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB h * ∏ i : K, dupG B₁ B₂ U mA mB h i (b i) := by
  simp only [Fintype.sum_prod_type]
  simp only [rootT, copyT]
  apply Finset.sum_congr rfl; intro z _
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a' _
  rw [dCopy_merge, dCopy_merge, dDupG_split]
  simp only [dupC]
  ring

private lemma dDupC_congr (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (U : Finset K) (sKa : Bool) (mA mA' : K → Bool) (sKb : Bool) (mB mB' : K → Bool)
    (hA : ∀ i ∉ U, mA' i = mA i) (hB : ∀ i ∈ U, mB' i = mB i) :
    dupC p₁ p₂ B₁ B₂ GK U sKa mA' sKb mB' = dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB := by
  funext h
  unfold dupC
  congr 1
  · congr 1
    apply Finset.prod_congr rfl; intro i _
    rw [hA i.val (Finset.mem_sdiff.mp i.2).2]
  · apply Finset.prod_congr rfl; intro i _
    rw [hB i.val i.2]

/-! #### Root-changing moves (`DUP`, `UNDUP`, `RK`) -/

private lemma dMerge_restrict (U : Finset K) (b : ∀ i : K, I i) :
    mergeSub (I := I) U (fun i => b i.val) (fun i => b i.val) = b := by
  funext i; by_cases hi : i ∈ U <;> simp [mergeSub, hi]

private lemma dCopyT_uniform (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (sK : Bool) (mask : K → Bool) (hmask : ∀ i, mask i = sK) (x : ∀ i : K, I i) :
    copyT p₁ p₂ B₁ B₂ sK mask x = copyT p₁ p₂ B₁ B₂ false (fun _ => false) x := by
  have hm : mask = fun _ => sK := funext hmask
  subst hm
  cases sK
  · rfl
  · show (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (x i)) = ∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (x i)
    exact (hK x).symm

private lemma dMGM (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ) (U : Finset K)
    (G : Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (hG : flatK p₁ p₂ B₁ B₂ U * G * flatK p₁ p₂ B₁ B₂ U = flatK p₁ p₂ B₁ B₂ U)
    (b : ∀ i : K, I i) :
    (∑ z : (∀ i : (Finset.univ \ U : Finset K), I i), ∑ y : (∀ i : U, I i),
      copyT p₁ p₂ B₁ B₂ false (fun _ => false) (mergeSub (I := I) U (fun i => b i.val) z) * G z y *
      copyT p₁ p₂ B₁ B₂ false (fun _ => false) (mergeSub (I := I) U y (fun i => b i.val))) =
    copyT p₁ p₂ B₁ B₂ false (fun _ => false) b := by
  have h := congrFun (congrFun hG (fun i => b i.val)) (fun i => b i.val)
  simp only [Matrix.mul_apply, flatK, Matrix.of_apply] at h
  rw [dMerge_restrict] at h
  rw [← h, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_mul]

private lemma dRootT_uniform_dup (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (hGK : ∀ U, flatK p₁ p₂ B₁ B₂ U * GK U * flatK p₁ p₂ B₁ B₂ U = flatK p₁ p₂ B₁ B₂ U)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (U : Finset K) (ma : Bool) (mA : K → Bool) (mb : Bool) (mB : K → Bool)
    (hA : ∀ i, mA i = ma) (hB : ∀ i, mB i = mb) (b : ∀ i : K, I i) :
    rootT p₁ p₂ B₁ B₂ GK (.dup U ma mA mb mB) b = copyT p₁ p₂ B₁ B₂ false (fun _ => false) b := by
  simp only [rootT]
  simp_rw [dCopyT_uniform p₁ p₂ B₁ B₂ hK ma mA hA, dCopyT_uniform p₁ p₂ B₁ B₂ hK mb mB hB]
  exact dMGM p₁ p₂ B₁ B₂ U (GK U) (hGK U) b

/-! #### The evaluation is invariant under every step -/

private lemma dEval_ofDyn (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ) (st : DynBlockOpState K) :
    evalDupState p₁ p₂ B₁ B₂ G₁ G₂ GK W₁ W₂ (ofDyn st) =
    evalDynBlockOpState p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ st := by
  simp only [evalDupState, evalDynBlockOpState, ofDyn, rootT, copyT, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  exact mul_assoc _ _ _

/-- **Core soundness lemma:** every `DupBlockOpSwapStep` preserves `evalDupState`. -/
theorem evalDupState_step {ℱ : Finset (Finset K)}
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (G₁ G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ)
    (GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hG₁ : ∀ S, Matrix.of (blockMatS B₁ S) * G₁ S * Matrix.of (blockMatS B₁ S) = Matrix.of (blockMatS B₁ S))
    (hG₂ : ∀ S, Matrix.of (blockMatS B₂ S) * G₂ S * Matrix.of (blockMatS B₂ S) = Matrix.of (blockMatS B₂ S))
    (hGK : ∀ U, flatK p₁ p₂ B₁ B₂ U * GK U * flatK p₁ p₂ B₁ B₂ U = flatK p₁ p₂ B₁ B₂ U)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    {st₁ st₂ : DupState K} (hstep : DupBlockOpSwapStep ℱ st₁ st₂) :
    evalDupState p₁ p₂ B₁ B₂ G₁ G₂ GK W₁ W₂ st₁ =
    evalDupState p₁ p₂ B₁ B₂ G₁ G₂ GK W₁ W₂ st₂ := by
  -- commuted `hX` through any disjoint active list
  have hcomm : ∀ S ∈ ℱ, ∀ act, ActiveDisjointFrom S act → ∀ (a : I_A) (b : ∀ i : K, I i),
      (∑ y : (∀ i : S, I i), blockMatS B₁ S a y * applyDynOps B₁ B₂ G₁ G₂ act W₁ (patchS S y b)) =
      (∑ y : (∀ i : S, I i), blockMatS B₂ S a y * applyDynOps B₁ B₂ G₁ G₂ act W₂ (patchS S y b)) :=
    fun S hS act hdisj => dSum_blockMat_applyDynOps_eq B₁ B₂ G₁ G₂ S act hdisj W₁ W₂
      (dHX_patch B₁ B₂ W₁ W₂ S (hX S hS))
  -- generic root swap with an arbitrary `sW`
  have hswap : ∀ (S : Finset K), S ∈ ℱ → ∀ act, ActiveDisjointFrom S act → ∀ (sW : Bool)
      {H : Type} [Fintype H] (c : H → ℝ) (g g' : H → ∀ i : K, I i → ℝ) (α : H → I_A)
      (R R' : (∀ i : K, I i) → ℝ),
      (∀ b, R b = ∑ h : H, c h * ∏ i : K, g h i (b i)) →
      (∀ b, R' b = ∑ h : H, c h * ∏ i : K, g' h i (b i)) →
      (∀ h, ∀ i ∈ S, g h i = (if sW then B₂ i else B₁ i) (α h)) →
      (∀ h, ∀ i ∈ S, g' h i = (if !sW then B₂ i else B₁ i) (α h)) →
      (∀ h, ∀ i ∉ S, g' h i = g h i) →
      (∑ b : (∀ i : K, I i), R b * applyDynOps B₁ B₂ G₁ G₂ act (if sW then W₂ else W₁) b) =
      (∑ b : (∀ i : K, I i), R' b * applyDynOps B₁ B₂ G₁ G₂ act (if !sW then W₂ else W₁) b) := by
    intro S hS act hdisj sW H _ c g g' α R R' hR hR' hg hg' hgg
    cases sW
    · exact dGen_swap B₁ B₂ G₁ G₂ S act B₁ B₂ W₁ W₂ (hcomm S hS act hdisj) c g g' α R R' hR hR'
        hg hg' hgg
    · exact dGen_swap B₁ B₂ G₁ G₂ S act B₂ B₁ W₂ W₁
        (fun a b => (hcomm S hS act hdisj a b).symm) c g g' α R R' hR hR' hg hg' hgg
  -- generic projector insertion with an arbitrary model `m`
  have hproj : ∀ (S : Finset K) (act : List (Finset K × BlockOpKind)) (m : Bool)
      (W : (∀ i : K, I i) → ℝ)
      {H : Type} [Fintype H] (c : H → ℝ) (g : H → ∀ i : K, I i → ℝ) (α : H → I_A)
      (R : (∀ i : K, I i) → ℝ),
      (∀ b, R b = ∑ h : H, c h * ∏ i : K, g h i (b i)) →
      (∀ h, ∀ i ∈ S, g h i = (if m then B₂ i else B₁ i) (α h)) →
      (∑ b : (∀ i : K, I i), R b * applyDynOps B₁ B₂ G₁ G₂ act W b) =
      (∑ b : (∀ i : K, I i), R b * applyDynOps B₁ B₂ G₁ G₂ ((S, projKind m) :: act) W b) := by
    intro S act m W H _ c g α R hR hg
    cases m
    · exact dGen_proj B₁ B₂ G₁ G₂ S act B₁ (G₁ S) (hG₁ S) .proj1 (fun _ _ => rfl) W c g α R hR hg
    · exact dGen_proj B₁ B₂ G₁ G₂ S act B₂ (G₂ S) (hG₂ S) .proj2 (fun _ _ => rfl) W c g α R hR hg
  cases hstep with
  | lift h =>
    rw [dEval_ofDyn, dEval_ofDyn]
    exact evalDynBlockOpState_step p₁ p₂ B₁ B₂ G₁ G₂ W₁ W₂ hG₁ hG₂ hK hX h
  | swapAdj r sW pre S T k₁ k₂ rest hdisj =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    rw [dPw_swapAdj B₁ B₂ G₁ G₂ pre S T k₁ k₂ rest hdisj]
  | swapP1L r act S hS hdisj =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    exact dPw_flip B₁ B₂ G₁ G₂ S act (G₁ S) B₁ B₂ W₁ W₂ .proj1 .leftFact (fun _ _ => rfl)
      (fun _ _ => rfl) (hcomm S hS act hdisj) b
  | swapLP1 r act S hS hdisj =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    exact dPw_flip B₁ B₂ G₁ G₂ S act (G₁ S) B₂ B₁ W₂ W₁ .leftFact .proj1 (fun _ _ => rfl)
      (fun _ _ => rfl) (fun a b => (hcomm S hS act hdisj a b).symm) b
  | swapQ2R r act S hS hdisj =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    exact dPw_flip B₁ B₂ G₁ G₂ S act (G₂ S) B₂ B₁ W₂ W₁ .proj2 .rightFact (fun _ _ => rfl)
      (fun _ _ => rfl) (fun a b => (hcomm S hS act hdisj a b).symm) b
  | swapRQ2 r act S hS hdisj =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    exact dPw_flip B₁ B₂ G₁ G₂ S act (G₂ S) B₁ B₂ W₁ W₂ .rightFact .proj2 (fun _ _ => rfl)
      (fun _ _ => rfl) (hcomm S hS act hdisj) b
  | swapSetA U sKa mA sKb mB sW act S hS hSU hdisj hmask =>
    simp only [evalDupState]
    refine hswap S hS act hdisj sW (dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) (dupG B₁ B₂ U mA mB)
      (dupG B₁ B₂ U (fun i => if i ∈ S then !sW else mA i) mB) (fun h => h.2.2.1) _ _
      (rootT_dup_expand p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) ?_ ?_ ?_ ?_
    · intro b
      rw [rootT_dup_expand, dDupC_congr p₁ p₂ B₁ B₂ GK U sKa mA _ sKb mB mB ?_ (fun _ _ => rfl)]
      intro i hi
      have hiS : i ∉ S := fun h => hi (hSU h)
      simp [hiS]
    · intro h i hi
      simp [dupG, hSU hi, hmask i hi]
    · intro h i hi
      simp [dupG, hSU hi, hi]
    · intro h i hi
      simp [dupG, hi]
  | swapSetB U sKa mA sKb mB sW act S hS hSU hdisj hmask =>
    simp only [evalDupState]
    refine hswap S hS act hdisj sW (dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) (dupG B₁ B₂ U mA mB)
      (dupG B₁ B₂ U mA (fun i => if i ∈ S then !sW else mB i)) (fun h => h.2.2.2) _ _
      (rootT_dup_expand p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) ?_ ?_ ?_ ?_
    · intro b
      rw [rootT_dup_expand, dDupC_congr p₁ p₂ B₁ B₂ GK U sKa mA mA sKb mB _ (fun _ _ => rfl) ?_]
      intro i hi
      have hiS : i ∉ S := fun h => Finset.disjoint_left.mp hSU h hi
      simp [hiS]
    · intro h i hi
      have hiU : i ∉ U := Finset.disjoint_left.mp hSU hi
      simp [dupG, hiU, hmask i hi]
    · intro h i hi
      have hiU : i ∉ U := Finset.disjoint_left.mp hSU hi
      simp [dupG, hiU, hi]
    · intro h i hi
      simp [dupG, hi]
  | insProjA U sKa mA sKb mB sW act S m hSU hdisj hmask =>
    simp only [evalDupState]
    refine hproj S act m _ (dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) (dupG B₁ B₂ U mA mB)
      (fun h => h.2.2.1) _ (rootT_dup_expand p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) ?_
    intro h i hi
    simp [dupG, hSU hi, hmask i hi]
  | remProjA U sKa mA sKb mB sW act S m hSU hdisj hmask =>
    simp only [evalDupState]
    refine (hproj S act m _ (dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) (dupG B₁ B₂ U mA mB)
      (fun h => h.2.2.1) _ (rootT_dup_expand p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) ?_).symm
    intro h i hi
    simp [dupG, hSU hi, hmask i hi]
  | insProjB U sKa mA sKb mB sW act S m hSU hdisj hmask =>
    simp only [evalDupState]
    refine hproj S act m _ (dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) (dupG B₁ B₂ U mA mB)
      (fun h => h.2.2.2) _ (rootT_dup_expand p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) ?_
    intro h i hi
    have hiU : i ∉ U := Finset.disjoint_left.mp hSU hi
    simp [dupG, hiU, hmask i hi]
  | remProjB U sKa mA sKb mB sW act S m hSU hdisj hmask =>
    simp only [evalDupState]
    refine (hproj S act m _ (dupC p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) (dupG B₁ B₂ U mA mB)
      (fun h => h.2.2.2) _ (rootT_dup_expand p₁ p₂ B₁ B₂ GK U sKa mA sKb mB) ?_).symm
    intro h i hi
    have hiU : i ∉ U := Finset.disjoint_left.mp hSU hi
    simp [dupG, hiU, hmask i hi]
  | dupIntro sK mask U ma mA mb mB sW act hmask hA hB =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    rw [dRootT_uniform_dup p₁ p₂ B₁ B₂ GK hGK hK U ma mA mb mB hA hB b]
    exact dCopyT_uniform p₁ p₂ B₁ B₂ hK sK mask hmask b
  | dupElim U ma mA mb mB t mask sW act hA hB hmask =>
    simp only [evalDupState]
    apply Finset.sum_congr rfl; intro b _
    congr 1
    rw [dRootT_uniform_dup p₁ p₂ B₁ B₂ GK hGK hK U ma mA mb mB hA hB b]
    exact (dCopyT_uniform p₁ p₂ B₁ B₂ hK t mask hmask b).symm
  | rkA U ma mA sKb mB t mA' sW act hA hA' =>
    simp only [evalDupState, rootT]
    simp_rw [dCopyT_uniform p₁ p₂ B₁ B₂ hK ma mA hA, dCopyT_uniform p₁ p₂ B₁ B₂ hK t mA' hA']
  | rkB U sKa mA mb mB t mB' sW act hB hB' =>
    simp only [evalDupState, rootT]
    simp_rw [dCopyT_uniform p₁ p₂ B₁ B₂ hK mb mB hB, dCopyT_uniform p₁ p₂ B₁ B₂ hK t mB' hB']

/-- **HEADLINE (soundness) — `tensorDupBlockOpSwap_eq`:** a `DupBlockOpSwapStep` derivation from
`T₁` (single root, model 1, `W₁`, no layers) to `T₂` (single root, model 2, `W₂`, no layers) proves
the signed tensor identity for ALL twins satisfying `hK` and `hX` on `ℱ` (no rank, positivity or
stochasticity assumptions). -/
theorem tensorDupBlockOpSwap_eq (ℱ : Finset (Finset K))
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : K, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      (∑ a : I_A, p₁ a * ∏ i : K, B₁ i a (b i)) =
      (∑ a : I_A, p₂ a * ∏ i : K, B₂ i a (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₁ i.val a (bS i)) * W₁ (mergeSub (I := I) S bS bR)) =
      (∑ bS : (∀ i : S, I i), (∏ i : S, B₂ i.val a (bS i)) * W₂ (mergeSub (I := I) S bS bR)))
    (hpath : Relation.ReflTransGen (DupBlockOpSwapStep ℱ)
      (ofDyn ⟨false, false, fun _ => false, []⟩)
      (ofDyn ⟨true, true, fun _ => true, []⟩)) :
    (∑ a : I_A, p₁ a * ∑ b : (∀ i : K, I i), (∏ i : K, B₁ i a (b i)) * W₁ b) =
    (∑ a : I_A, p₂ a * ∑ b : (∀ i : K, I i), (∏ i : K, B₂ i a (b i)) * W₂ b) := by
  have hG₁_ex : ∀ S : Finset K, ∃ G : Matrix (∀ i : S, I i) I_A ℝ,
      Matrix.of (blockMatS B₁ S) * G * Matrix.of (blockMatS B₁ S) = Matrix.of (blockMatS B₁ S) :=
    fun S => exists_generalized_inverse (Matrix.of (blockMatS B₁ S))
  have hG₂_ex : ∀ S : Finset K, ∃ G : Matrix (∀ i : S, I i) I_A ℝ,
      Matrix.of (blockMatS B₂ S) * G * Matrix.of (blockMatS B₂ S) = Matrix.of (blockMatS B₂ S) :=
    fun S => exists_generalized_inverse (Matrix.of (blockMatS B₂ S))
  have hGK_ex : ∀ U : Finset K,
      ∃ G : Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ,
        flatK p₁ p₂ B₁ B₂ U * G * flatK p₁ p₂ B₁ B₂ U = flatK p₁ p₂ B₁ B₂ U :=
    fun U => exists_generalized_inverse (flatK p₁ p₂ B₁ B₂ U)
  let G₁ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ := fun S => (hG₁_ex S).choose
  let G₂ : ∀ S : Finset K, Matrix (∀ i : S, I i) I_A ℝ := fun S => (hG₂_ex S).choose
  let GK : ∀ U : Finset K, Matrix (∀ i : (Finset.univ \ U : Finset K), I i) (∀ i : U, I i) ℝ :=
    fun U => (hGK_ex U).choose
  have hev : ∀ {s₁ s₂ : DupState K},
      Relation.ReflTransGen (DupBlockOpSwapStep ℱ) s₁ s₂ →
      evalDupState p₁ p₂ B₁ B₂ G₁ G₂ GK W₁ W₂ s₁ =
      evalDupState p₁ p₂ B₁ B₂ G₁ G₂ GK W₁ W₂ s₂ := by
    intro s₁ s₂ hp
    induction hp with
    | refl => rfl
    | tail _ hstep ih =>
      exact ih.trans (evalDupState_step p₁ p₂ B₁ B₂ G₁ G₂ GK W₁ W₂
        (fun S => (hG₁_ex S).choose_spec) (fun S => (hG₂_ex S).choose_spec)
        (fun U => (hGK_ex U).choose_spec) hK hX hstep)
  have h := hev hpath
  rw [dEval_ofDyn, dEval_ofDyn] at h
  simpa [evalDynBlockOpState, applyDynOps] using h

end Eval

/-! ### Part 3: Signed diamond identifiability from a `DupBlockOpSwap` derivation -/

section Diamond

/-- A `DupBlockOpSwap` derivation `T₁ ⟶ T₂` on `Fin k` yields `SignedDiamondIdentifiable k ℱ`. -/
theorem signedDiamondIdentifiable_of_dupPath {k : ℕ} (ℱ : Finset (Finset (Fin k)))
    (hpath : Relation.ReflTransGen (DupBlockOpSwapStep ℱ)
      (ofDyn ⟨false, false, fun _ => false, []⟩)
      (ofDyn ⟨true, true, fun _ => true, []⟩)) :
    SignedDiamondIdentifiable k ℱ := by
  intro I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
  have h := tensorDupBlockOpSwap_eq ℱ p₁ p₂ B₁ B₂ W₁ W₂ (fun b => hK b)
    (fun S hS a bR => hX S hS a bR) hpath
  unfold signedT
  simpa [Finset.mul_sum, mul_assoc] using h

/-- `PGIdentifiable` on `diamondGraph k` from a `DupBlockOpSwap` derivation. -/
theorem diamond_PGIdentifiable_of_dupPath {k : ℕ} (hk : 1 ≤ k) (ℱ : Finset (Finset (Fin k)))
    (hpath : Relation.ReflTransGen (DupBlockOpSwapStep ℱ)
      (ofDyn ⟨false, false, fun _ => false, []⟩)
      (ofDyn ⟨true, true, fun _ => true, []⟩)) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  (diamond_PGIdentifiable_iff_signedTensorID hk ℱ).mpr (signedDiamondIdentifiable_of_dupPath ℱ hpath)

end Diamond

/-! ### Part 4: Concrete derivations on `k = 10, {2, 7, 10}` and `k = 12, {3, 7, 12}` -/

section PathHelpers

variable {K : Type} [Fintype K] [DecidableEq K] {ℱ : Finset (Finset K)}

/-- Boolean mask from an explicit list (index `i` ↦ `l[i]`, default `false`). -/
def bm {k : ℕ} (l : List Bool) : Fin k → Bool := fun i => l.getD i.val false

lemma actDisj_of_all (S : Finset K) (act : List (Finset K × BlockOpKind))
    (h : act.all (fun p => decide (Disjoint S p.1)) = true) : ActiveDisjointFrom S act := by
  intro p hp
  exact of_decide_eq_true ((List.all_eq_true.mp h) p hp)

lemma stepRXr {sK sW : Bool} {mask mask' : K → Bool} {act : List (Finset K × BlockOpKind)}
    {S : Finset K} {sW' : Bool} (hS : S ∈ ℱ)
    (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mask i = sW) (hmask' : ∀ i, mask' i = if i ∈ S then !sW else mask i)
    (hsW : sW' = !sW) :
    DupBlockOpSwapStep ℱ ⟨.single sK mask, sW, act⟩ ⟨.single sK mask', sW', act⟩ := by
  have e : mask' = fun i => if i ∈ S then !sW else mask i := funext hmask'
  subst e hsW
  exact DupBlockOpSwapStep.lift
    (DynBlockOpSwapStep.swapSet sK sW mask act S hS (actDisj_of_all S act hdisj) hmask)

lemma stepRXa {U : Finset K} {sKa : Bool} {mA mA' : K → Bool} {sKb : Bool} {mB : K → Bool}
    {sW : Bool} {act : List (Finset K × BlockOpKind)} {S : Finset K} {sW' : Bool}
    (hS : S ∈ ℱ) (hSU : S ⊆ U) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mA i = sW) (hA' : ∀ i, mA' i = if i ∈ S then !sW else mA i)
    (hsW : sW' = !sW) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩ ⟨.dup U sKa mA' sKb mB, sW', act⟩ := by
  have e : mA' = fun i => if i ∈ S then !sW else mA i := funext hA'
  subst e hsW
  exact DupBlockOpSwapStep.swapSetA U sKa mA sKb mB sW act S hS hSU
    (actDisj_of_all S act hdisj) hmask

lemma stepRXb {U : Finset K} {sKa : Bool} {mA : K → Bool} {sKb : Bool} {mB mB' : K → Bool}
    {sW : Bool} {act : List (Finset K × BlockOpKind)} {S : Finset K} {sW' : Bool}
    (hS : S ∈ ℱ) (hSU : Disjoint S U) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mB i = sW) (hB' : ∀ i, mB' i = if i ∈ S then !sW else mB i)
    (hsW : sW' = !sW) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩ ⟨.dup U sKa mA sKb mB', sW', act⟩ := by
  have e : mB' = fun i => if i ∈ S then !sW else mB i := funext hB'
  subst e hsW
  exact DupBlockOpSwapStep.swapSetB U sKa mA sKb mB sW act S hS hSU
    (actDisj_of_all S act hdisj) hmask

lemma stepInsR (m : Bool) {sK sW : Bool} {mask : K → Bool} {act : List (Finset K × BlockOpKind)}
    {S : Finset K} (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mask i = m) :
    DupBlockOpSwapStep ℱ ⟨.single sK mask, sW, act⟩
      ⟨.single sK mask, sW, (S, projKind m) :: act⟩ := by
  cases m
  · exact DupBlockOpSwapStep.lift
      (DynBlockOpSwapStep.insProj1 sK sW mask act S (actDisj_of_all S act hdisj) hmask)
  · exact DupBlockOpSwapStep.lift
      (DynBlockOpSwapStep.insProj2 sK sW mask act S (actDisj_of_all S act hdisj) hmask)

lemma stepRemR (m : Bool) {sK sW : Bool} {mask : K → Bool} {act : List (Finset K × BlockOpKind)}
    {S : Finset K} (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mask i = m) :
    DupBlockOpSwapStep ℱ ⟨.single sK mask, sW, (S, projKind m) :: act⟩
      ⟨.single sK mask, sW, act⟩ := by
  cases m
  · exact DupBlockOpSwapStep.lift
      (DynBlockOpSwapStep.remProj1 sK sW mask act S (actDisj_of_all S act hdisj) hmask)
  · exact DupBlockOpSwapStep.lift
      (DynBlockOpSwapStep.remProj2 sK sW mask act S (actDisj_of_all S act hdisj) hmask)

lemma stepInsA (m : Bool) {U : Finset K} {sKa : Bool} {mA : K → Bool} {sKb : Bool}
    {mB : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hSU : S ⊆ U) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mA i = m) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩
      ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩ :=
  DupBlockOpSwapStep.insProjA U sKa mA sKb mB sW act S m hSU (actDisj_of_all S act hdisj) hmask

lemma stepRemA (m : Bool) {U : Finset K} {sKa : Bool} {mA : K → Bool} {sKb : Bool}
    {mB : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hSU : S ⊆ U) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mA i = m) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩
      ⟨.dup U sKa mA sKb mB, sW, act⟩ :=
  DupBlockOpSwapStep.remProjA U sKa mA sKb mB sW act S m hSU (actDisj_of_all S act hdisj) hmask

lemma stepInsB (m : Bool) {U : Finset K} {sKa : Bool} {mA : K → Bool} {sKb : Bool}
    {mB : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hSU : Disjoint S U) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mB i = m) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, act⟩
      ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩ :=
  DupBlockOpSwapStep.insProjB U sKa mA sKb mB sW act S m hSU (actDisj_of_all S act hdisj) hmask

lemma stepRemB (m : Bool) {U : Finset K} {sKa : Bool} {mA : K → Bool} {sKb : Bool}
    {mB : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hSU : Disjoint S U) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true)
    (hmask : ∀ i ∈ S, mB i = m) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA sKb mB, sW, (S, projKind m) :: act⟩
      ⟨.dup U sKa mA sKb mB, sW, act⟩ :=
  DupBlockOpSwapStep.remProjB U sKa mA sKb mB sW act S m hSU (actDisj_of_all S act hdisj) hmask

lemma stepP1L {r : DupRoot K} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hS : S ∈ ℱ) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true) :
    DupBlockOpSwapStep ℱ ⟨r, false, (S, .proj1) :: act⟩ ⟨r, true, (S, .leftFact) :: act⟩ :=
  DupBlockOpSwapStep.swapP1L r act S hS (actDisj_of_all S act hdisj)

lemma stepLP1 {r : DupRoot K} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hS : S ∈ ℱ) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true) :
    DupBlockOpSwapStep ℱ ⟨r, true, (S, .leftFact) :: act⟩ ⟨r, false, (S, .proj1) :: act⟩ :=
  DupBlockOpSwapStep.swapLP1 r act S hS (actDisj_of_all S act hdisj)

lemma stepQ2R {r : DupRoot K} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hS : S ∈ ℱ) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true) :
    DupBlockOpSwapStep ℱ ⟨r, true, (S, .proj2) :: act⟩ ⟨r, false, (S, .rightFact) :: act⟩ :=
  DupBlockOpSwapStep.swapQ2R r act S hS (actDisj_of_all S act hdisj)

lemma stepRQ2 {r : DupRoot K} {act : List (Finset K × BlockOpKind)} {S : Finset K}
    (hS : S ∈ ℱ) (hdisj : act.all (fun p => decide (Disjoint S p.1)) = true) :
    DupBlockOpSwapStep ℱ ⟨r, false, (S, .rightFact) :: act⟩ ⟨r, true, (S, .proj2) :: act⟩ :=
  DupBlockOpSwapStep.swapRQ2 r act S hS (actDisj_of_all S act hdisj)

lemma stepDup {sK : Bool} {mask : K → Bool} {U : Finset K} {ma : Bool} {mA : K → Bool}
    {mb : Bool} {mB : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)}
    (hmask : ∀ i, mask i = sK) (hA : ∀ i, mA i = ma) (hB : ∀ i, mB i = mb) :
    DupBlockOpSwapStep ℱ ⟨.single sK mask, sW, act⟩ ⟨.dup U ma mA mb mB, sW, act⟩ :=
  DupBlockOpSwapStep.dupIntro sK mask U ma mA mb mB sW act hmask hA hB

lemma stepUndup {U : Finset K} {ma : Bool} {mA : K → Bool} {mb : Bool} {mB : K → Bool}
    {t : Bool} {mask : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)}
    (hA : ∀ i, mA i = ma) (hB : ∀ i, mB i = mb) (hmask : ∀ i, mask i = t) :
    DupBlockOpSwapStep ℱ ⟨.dup U ma mA mb mB, sW, act⟩ ⟨.single t mask, sW, act⟩ :=
  DupBlockOpSwapStep.dupElim U ma mA mb mB t mask sW act hA hB hmask

lemma stepRKa {U : Finset K} {ma : Bool} {mA : K → Bool} {sKb : Bool} {mB : K → Bool}
    {t : Bool} {mA' : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)}
    (hA : ∀ i, mA i = ma) (hA' : ∀ i, mA' i = t) :
    DupBlockOpSwapStep ℱ ⟨.dup U ma mA sKb mB, sW, act⟩ ⟨.dup U t mA' sKb mB, sW, act⟩ :=
  DupBlockOpSwapStep.rkA U ma mA sKb mB t mA' sW act hA hA'

lemma stepRKb {U : Finset K} {sKa : Bool} {mA : K → Bool} {mb : Bool} {mB : K → Bool}
    {t : Bool} {mB' : K → Bool} {sW : Bool} {act : List (Finset K × BlockOpKind)}
    (hB : ∀ i, mB i = mb) (hB' : ∀ i, mB' i = t) :
    DupBlockOpSwapStep ℱ ⟨.dup U sKa mA mb mB, sW, act⟩ ⟨.dup U sKa mA t mB', sW, act⟩ :=
  DupBlockOpSwapStep.rkB U sKa mA mb mB t mB' sW act hB hB'

lemma mem10 (S : Finset (Fin 10)) (h : S.card = 2 ∨ S.card = 7 ∨ S.card = 10) :
    S ∈ F10_2710 :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

lemma mem12 (S : Finset (Fin 12)) (h : S.card = 3 ∨ S.card = 7 ∨ S.card = 12) :
    S ∈ F12_3712 :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

end PathHelpers

section Paths

/-- Explicit `DupBlockOpSwapStep F10_2710` derivation `T₁ ⟶ T₂` (39 steps, generated from
`cert_10_T_10_2710_8b01a535ed.jsonl`). -/
theorem dupBlockOpSwapPath_10_2710 :
    Relation.ReflTransGen (DupBlockOpSwapStep F10_2710)
      (ofDyn ⟨false, false, fun _ => false, []⟩) (ofDyn ⟨true, true, fun _ => true, []⟩) := by
  have s0 : DupBlockOpSwapStep F10_2710
      ⟨.single false (fun _ => false), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (fun _ => true) false (fun _ => false), false, []⟩ :=
    stepDup (by decide) (by decide) (by decide)
  have s1 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (fun _ => true) false (fun _ => false), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (fun _ => true) false (bm [false, false, false, false, false, false, false, false, true, true]), true, []⟩ :=
    stepRXb (S := ({8, 9} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s2 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (fun _ => true) false (bm [false, false, false, false, false, false, false, false, true, true]), true, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [false, false, false, false, false, false, false, true, true, true]) false (bm [false, false, false, false, false, false, false, false, true, true]), false, []⟩ :=
    stepRXa (S := ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s3 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [false, false, false, false, false, false, false, true, true, true]) false (bm [false, false, false, false, false, false, false, false, true, true]), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) false (bm [false, false, false, false, false, false, false, false, true, true]), true, []⟩ :=
    stepRXa (S := ({0, 1} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s4 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) false (bm [false, false, false, false, false, false, false, false, true, true]), true, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) false (fun _ => false), false, []⟩ :=
    stepRXb (S := ({8, 9} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s5 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) false (fun _ => false), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) true (fun _ => true), false, []⟩ :=
    stepRKb (by decide) (by decide)
  have s6 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) true (fun _ => true), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) true (fun _ => true), false, [(({8, 9} : Finset (Fin 10)), .proj2)]⟩ :=
    stepInsB true (by decide) (by decide) (by decide)
  have s7 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, true, true, true]) true (fun _ => true), false, [(({8, 9} : Finset (Fin 10)), .proj2)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, true, true, true]) true (fun _ => true), true, [(({8, 9} : Finset (Fin 10)), .proj2)]⟩ :=
    stepRXa (S := ({2, 3} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s8 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, true, true, true]) true (fun _ => true), true, [(({8, 9} : Finset (Fin 10)), .proj2)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, true, true, true]) true (fun _ => true), false, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepQ2R (mem10 _ (by decide)) (by decide)
  have s9 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, true, true, true]) true (fun _ => true), false, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, true, true, true]) true (fun _ => true), true, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXa (S := ({4, 5} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s10 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, true, true, true]) true (fun _ => true), true, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [false, false, false, false, false, false, false, false, true, true]) true (fun _ => true), false, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXa (S := ({0, 1, 2, 3, 4, 5, 7} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s11 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [false, false, false, false, false, false, false, false, true, true]) true (fun _ => true), false, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, false, true, true]) true (fun _ => true), true, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXa (S := ({0, 1} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s12 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, false, true, true]) true (fun _ => true), true, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, false, true, true]) true (fun _ => true), true, [(({0, 1} : Finset (Fin 10)), .proj2), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepInsA true (by decide) (by decide) (by decide)
  have s13 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, false, true, true]) true (fun _ => true), true, [(({0, 1} : Finset (Fin 10)), .proj2), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, false, true, true]) true (fun _ => true), false, [(({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepQ2R (mem10 _ (by decide)) (by decide)
  have s14 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, false, false, false, false, false, false, true, true]) true (fun _ => true), false, [(({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, false, true, true]) true (fun _ => true), true, [(({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXa (S := ({2, 3} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s15 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, false, true, true]) true (fun _ => true), true, [(({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, false, true, true]) true (fun _ => true), true, [(({2, 3} : Finset (Fin 10)), .proj2), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepInsA true (by decide) (by decide) (by decide)
  have s16 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, false, true, true]) true (fun _ => true), true, [(({2, 3} : Finset (Fin 10)), .proj2), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, false, true, true]) true (fun _ => true), false, [(({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepQ2R (mem10 _ (by decide)) (by decide)
  have s17 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, false, false, false, false, true, true]) true (fun _ => true), false, [(({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, false, true, true]) true (fun _ => true), true, [(({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXa (S := ({4, 5} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s18 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, false, true, true]) true (fun _ => true), true, [(({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, false, true, true]) true (fun _ => true), true, [(({4, 5} : Finset (Fin 10)), .proj2), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepInsA true (by decide) (by decide) (by decide)
  have s19 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, false, true, true]) true (fun _ => true), true, [(({4, 5} : Finset (Fin 10)), .proj2), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, false, true, true]) true (fun _ => true), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepQ2R (mem10 _ (by decide)) (by decide)
  have s20 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (bm [true, true, true, true, true, true, false, false, true, true]) true (fun _ => true), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (fun _ => true) true (fun _ => true), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXa (S := ({6, 7} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s21 : DupBlockOpSwapStep F10_2710
      ⟨.dup ({0, 1, 2, 3, 4, 5, 6, 7} : Finset (Fin 10)) true (fun _ => true) true (fun _ => true), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (fun _ => true), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepUndup (by decide) (by decide) (by decide)
  have s22 : DupBlockOpSwapStep F10_2710
      ⟨.single true (fun _ => true), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXr (S := ({6, 7} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s23 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    DupBlockOpSwapStep.swapAdj _ _ [(({4, 5} : Finset (Fin 10)), .rightFact)] ({2, 3} : Finset (Fin 10)) ({0, 1} : Finset (Fin 10)) .rightFact .rightFact [(({8, 9} : Finset (Fin 10)), .rightFact)] (by decide)
  have s24 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({0, 1} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), false, [(({0, 1} : Finset (Fin 10)), .rightFact), (({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    DupBlockOpSwapStep.swapAdj _ _ [] ({4, 5} : Finset (Fin 10)) ({0, 1} : Finset (Fin 10)) .rightFact .rightFact [(({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)] (by decide)
  have s25 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), false, [(({0, 1} : Finset (Fin 10)), .rightFact), (({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), true, [(({0, 1} : Finset (Fin 10)), .proj2), (({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRQ2 (mem10 _ (by decide)) (by decide)
  have s26 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), true, [(({0, 1} : Finset (Fin 10)), .proj2), (({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRemR true (by decide) (by decide)
  have s27 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [true, true, true, true, true, true, false, false, true, true]), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXr (S := ({0, 1} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s28 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({2, 3} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), false, [(({2, 3} : Finset (Fin 10)), .rightFact), (({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    DupBlockOpSwapStep.swapAdj _ _ [] ({4, 5} : Finset (Fin 10)) ({2, 3} : Finset (Fin 10)) .rightFact .rightFact [(({8, 9} : Finset (Fin 10)), .rightFact)] (by decide)
  have s29 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), false, [(({2, 3} : Finset (Fin 10)), .rightFact), (({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), true, [(({2, 3} : Finset (Fin 10)), .proj2), (({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRQ2 (mem10 _ (by decide)) (by decide)
  have s30 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), true, [(({2, 3} : Finset (Fin 10)), .proj2), (({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRemR true (by decide) (by decide)
  have s31 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, true, true, true, true, false, false, true, true]), true, [(({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, false, false, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXr (S := ({2, 3} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s32 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, false, false, true, true, false, false, true, true]), false, [(({4, 5} : Finset (Fin 10)), .rightFact), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, false, false, true, true, false, false, true, true]), true, [(({4, 5} : Finset (Fin 10)), .proj2), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRQ2 (mem10 _ (by decide)) (by decide)
  have s33 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, false, false, true, true, false, false, true, true]), true, [(({4, 5} : Finset (Fin 10)), .proj2), (({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, false, false, true, true, false, false, true, true]), true, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRemR true (by decide) (by decide)
  have s34 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, false, false, true, true, false, false, true, true]), true, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, false, false, false, false, false, false, true, true]), false, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩ :=
    stepRXr (S := ({4, 5} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s35 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, false, false, false, false, false, false, true, true]), false, [(({8, 9} : Finset (Fin 10)), .rightFact)]⟩
      ⟨.single true (bm [false, false, false, false, false, false, false, false, true, true]), true, [(({8, 9} : Finset (Fin 10)), .proj2)]⟩ :=
    stepRQ2 (mem10 _ (by decide)) (by decide)
  have s36 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, false, false, false, false, false, false, true, true]), true, [(({8, 9} : Finset (Fin 10)), .proj2)]⟩
      ⟨.single true (bm [false, false, false, false, false, false, false, false, true, true]), true, []⟩ :=
    stepRemR true (by decide) (by decide)
  have s37 : DupBlockOpSwapStep F10_2710
      ⟨.single true (bm [false, false, false, false, false, false, false, false, true, true]), true, []⟩
      ⟨.single true (fun _ => false), false, []⟩ :=
    stepRXr (S := ({8, 9} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s38 : DupBlockOpSwapStep F10_2710
      ⟨.single true (fun _ => false), false, []⟩
      ⟨.single true (fun _ => true), true, []⟩ :=
    stepRXr (S := ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))) (mem10 _ (by decide)) (by decide) (by decide) (by decide) rfl
  exact
    (((((((((((((((((((((((((((((((((((((((Relation.ReflTransGen.single s0).tail s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail s11).tail s12).tail s13).tail s14).tail s15).tail s16).tail s17).tail s18).tail s19).tail s20).tail s21).tail s22).tail s23).tail s24).tail s25).tail s26).tail s27).tail s28).tail s29).tail s30).tail s31).tail s32).tail s33).tail s34).tail s35).tail s36).tail s37).tail s38)

/-- Explicit `DupBlockOpSwapStep F12_3712` derivation `T₁ ⟶ T₂` (35 steps, generated from
`cert_12_T_12_3712_eb0129c062.jsonl`). -/
theorem dupBlockOpSwapPath_12_3712 :
    Relation.ReflTransGen (DupBlockOpSwapStep F12_3712)
      (ofDyn ⟨false, false, fun _ => false, []⟩) (ofDyn ⟨true, true, fun _ => true, []⟩) := by
  have s0 : DupBlockOpSwapStep F12_3712
      ⟨.single false (fun _ => false), false, []⟩
      ⟨.single false (fun _ => true), true, []⟩ :=
    stepRXr (S := ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s1 : DupBlockOpSwapStep F12_3712
      ⟨.single false (fun _ => true), true, []⟩
      ⟨.single false (bm [false, false, false, true, true, true, true, true, true, true, true, true]), false, []⟩ :=
    stepRXr (S := ({0, 1, 2} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s2 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, true, true, true, true, true, true, true, true, true]), false, []⟩
      ⟨.single false (bm [false, false, false, true, true, true, true, true, true, true, true, true]), false, [(({0, 1, 2} : Finset (Fin 12)), .proj1)]⟩ :=
    stepInsR false (by decide) (by decide)
  have s3 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, true, true, true, true, true, true, true, true, true]), false, [(({0, 1, 2} : Finset (Fin 12)), .proj1)]⟩
      ⟨.single false (bm [false, false, false, true, true, true, true, true, true, true, true, true]), true, [(({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepP1L (mem12 _ (by decide)) (by decide)
  have s4 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, true, true, true, true, true, true, true, true, true]), true, [(({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (bm [false, false, false, false, false, false, true, true, true, true, true, true]), false, [(({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXr (S := ({3, 4, 5} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s5 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, false, false, false, true, true, true, true, true, true]), false, [(({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (bm [false, false, false, false, false, false, true, true, true, true, true, true]), false, [(({3, 4, 5} : Finset (Fin 12)), .proj1), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepInsR false (by decide) (by decide)
  have s6 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, false, false, false, true, true, true, true, true, true]), false, [(({3, 4, 5} : Finset (Fin 12)), .proj1), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (bm [false, false, false, false, false, false, true, true, true, true, true, true]), true, [(({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepP1L (mem12 _ (by decide)) (by decide)
  have s7 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, false, false, false, true, true, true, true, true, true]), true, [(({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (bm [false, false, false, false, false, false, false, false, false, true, true, true]), false, [(({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXr (S := ({6, 7, 8} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s8 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, false, false, false, false, false, false, true, true, true]), false, [(({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (bm [false, false, false, false, false, false, false, false, false, true, true, true]), false, [(({6, 7, 8} : Finset (Fin 12)), .proj1), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepInsR false (by decide) (by decide)
  have s9 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, false, false, false, false, false, false, true, true, true]), false, [(({6, 7, 8} : Finset (Fin 12)), .proj1), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (bm [false, false, false, false, false, false, false, false, false, true, true, true]), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepP1L (mem12 _ (by decide)) (by decide)
  have s10 : DupBlockOpSwapStep F12_3712
      ⟨.single false (bm [false, false, false, false, false, false, false, false, false, true, true, true]), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.single false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXr (S := ({9, 10, 11} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) rfl
  have s11 : DupBlockOpSwapStep F12_3712
      ⟨.single false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (fun _ => false) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepDup (by decide) (by decide) (by decide)
  have s12 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (fun _ => false) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXa (S := ({9, 10, 11} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s13 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩ :=
    DupBlockOpSwapStep.swapAdj _ _ [(({6, 7, 8} : Finset (Fin 12)), .leftFact)] ({3, 4, 5} : Finset (Fin 12)) ({0, 1, 2} : Finset (Fin 12)) .leftFact .leftFact [] (by decide)
  have s14 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({0, 1, 2} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({0, 1, 2} : Finset (Fin 12)), .leftFact), (({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩ :=
    DupBlockOpSwapStep.swapAdj _ _ [] ({6, 7, 8} : Finset (Fin 12)) ({0, 1, 2} : Finset (Fin 12)) .leftFact .leftFact [(({3, 4, 5} : Finset (Fin 12)), .leftFact)] (by decide)
  have s15 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({0, 1, 2} : Finset (Fin 12)), .leftFact), (({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({0, 1, 2} : Finset (Fin 12)), .proj1), (({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepLP1 (mem12 _ (by decide)) (by decide)
  have s16 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({0, 1, 2} : Finset (Fin 12)), .proj1), (({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRemA false (by decide) (by decide) (by decide)
  have s17 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXa (S := ({0, 1, 2} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s18 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact), (({3, 4, 5} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({3, 4, 5} : Finset (Fin 12)), .leftFact), (({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩ :=
    DupBlockOpSwapStep.swapAdj _ _ [] ({6, 7, 8} : Finset (Fin 12)) ({3, 4, 5} : Finset (Fin 12)) .leftFact .leftFact [] (by decide)
  have s19 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), true, [(({3, 4, 5} : Finset (Fin 12)), .leftFact), (({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({3, 4, 5} : Finset (Fin 12)), .proj1), (({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepLP1 (mem12 _ (by decide)) (by decide)
  have s20 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({3, 4, 5} : Finset (Fin 12)), .proj1), (({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRemA false (by decide) (by decide) (by decide)
  have s21 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, true, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, true, true, true, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXa (S := ({3, 4, 5} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s22 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, true, true, true, false, false, false, true, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, false, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXa (S := ({0, 1, 2, 3, 4, 5, 9} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s23 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, false, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩ :=
    stepRXa (S := ({0, 1, 2} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s24 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .leftFact)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩ :=
    stepLP1 (mem12 _ (by decide)) (by decide)
  have s25 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, true, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, true, true, true, false, false, false, false, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩ :=
    stepRXa (S := ({3, 4, 5} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s26 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, true, true, true, false, false, false, false, true, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, false, false, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩ :=
    stepRXa (S := ({0, 1, 2, 3, 4, 5, 10} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s27 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [false, false, false, false, false, false, false, false, false, false, false, true]) false (fun _ => false), false, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩ :=
    stepRXa (S := ({0, 1, 2} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s28 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) false (fun _ => false), true, [(({6, 7, 8} : Finset (Fin 12)), .proj1)]⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) false (fun _ => false), true, []⟩ :=
    stepRemB false (by decide) (by decide) (by decide)
  have s29 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) false (fun _ => false), true, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) true (fun _ => true), true, []⟩ :=
    stepRKb (by decide) (by decide)
  have s30 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) true (fun _ => true), true, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) true (bm [true, true, true, true, true, true, false, false, false, true, true, true]), false, []⟩ :=
    stepRXb (S := ({6, 7, 8} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s31 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, false, false, false, false, false, false, false, false, true]) true (bm [true, true, true, true, true, true, false, false, false, true, true, true]), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, true, true, true, false, false, false, false, false, true]) true (bm [true, true, true, true, true, true, false, false, false, true, true, true]), true, []⟩ :=
    stepRXa (S := ({3, 4, 5} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s32 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (bm [true, true, true, true, true, true, false, false, false, false, false, true]) true (bm [true, true, true, true, true, true, false, false, false, true, true, true]), true, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (fun _ => false) true (bm [true, true, true, true, true, true, false, false, false, true, true, true]), false, []⟩ :=
    stepRXa (S := ({0, 1, 2, 3, 4, 5, 11} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s33 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (fun _ => false) true (bm [true, true, true, true, true, true, false, false, false, true, true, true]), false, []⟩
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (fun _ => false) true (fun _ => true), true, []⟩ :=
    stepRXb (S := ({6, 7, 8} : Finset (Fin 12))) (mem12 _ (by decide)) (by decide) (by decide) (by decide) (by decide) rfl
  have s34 : DupBlockOpSwapStep F12_3712
      ⟨.dup ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Finset (Fin 12)) false (fun _ => false) true (fun _ => true), true, []⟩
      ⟨.single true (fun _ => true), true, []⟩ :=
    stepUndup (by decide) (by decide) (by decide)
  exact
    (((((((((((((((((((((((((((((((((((Relation.ReflTransGen.single s0).tail s1).tail s2).tail s3).tail s4).tail s5).tail s6).tail s7).tail s8).tail s9).tail s10).tail s11).tail s12).tail s13).tail s14).tail s15).tail s16).tail s17).tail s18).tail s19).tail s20).tail s21).tail s22).tail s23).tail s24).tail s25).tail s26).tail s27).tail s28).tail s29).tail s30).tail s31).tail s32).tail s33).tail s34)

end Paths

/-! ### Part 5: Headline theorems -/

section Headline

/-- **HEADLINE THEOREM A:** `k = 10, {2, 7, 10}` is identifiable on `diamondGraph 10`. -/
theorem diamond10_2710_PGIdentifiable :
    PGIdentifiable (diamondGraph 10) (diamondPremises 10 F10_2710) {vE 10} ∅ :=
  diamond_PGIdentifiable_of_dupPath (by norm_num) F10_2710 dupBlockOpSwapPath_10_2710

/-- **HEADLINE THEOREM B:** `k = 12, {3, 7, 12}` is identifiable on `diamondGraph 12`. -/
theorem diamond12_3712_PGIdentifiable :
    PGIdentifiable (diamondGraph 12) (diamondPremises 12 F12_3712) {vE 12} ∅ :=
  diamond_PGIdentifiable_of_dupPath (by norm_num) F12_3712 dupBlockOpSwapPath_12_3712

/-- Signed-tensor form for `k = 10, {2, 7, 10}`. -/
theorem diamond10_2710_signedTensorID : SignedDiamondIdentifiable 10 F10_2710 :=
  signedDiamondIdentifiable_of_dupPath F10_2710 dupBlockOpSwapPath_10_2710

/-- Signed-tensor form for `k = 12, {3, 7, 12}`. -/
theorem diamond12_3712_signedTensorID : SignedDiamondIdentifiable 12 F12_3712 :=
  signedDiamondIdentifiable_of_dupPath F12_3712 dupBlockOpSwapPath_12_3712

/-- **Strict separation on `k = 10, {2, 7, 10}`:** Level-9 `DynBlockOpSwap` cannot derive the
target, while `DupBlockOpSwap` can. -/
theorem dupBlockOpSwap_strictly_stronger_10_2710 :
    ¬ Relation.ReflTransGen (DynBlockOpSwapStep F10_2710)
        ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ ∧
      Relation.ReflTransGen (DupBlockOpSwapStep F10_2710)
        (ofDyn ⟨false, false, fun _ => false, []⟩) (ofDyn ⟨true, true, fun _ => true, []⟩) :=
  ⟨diamond10_2710_not_DynBlockOpSwap, dupBlockOpSwapPath_10_2710⟩

/-- **Strict separation on `k = 12, {3, 7, 12}`:** Level-9 `DynBlockOpSwap` cannot derive the
target, while `DupBlockOpSwap` can. -/
theorem dupBlockOpSwap_strictly_stronger_12_3712 :
    ¬ Relation.ReflTransGen (DynBlockOpSwapStep F12_3712)
        ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩ ∧
      Relation.ReflTransGen (DupBlockOpSwapStep F12_3712)
        (ofDyn ⟨false, false, fun _ => false, []⟩) (ofDyn ⟨true, true, fun _ => true, []⟩) :=
  ⟨diamond12_3712_not_DynBlockOpSwap, dupBlockOpSwapPath_12_3712⟩

end Headline

end TCDupBlockOpSwap
end Causality
