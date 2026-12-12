import Causality.TCBoxShiftGeneral

/-!
# Grand Unified Level-11 Bipartite Fork Two-Sided Operator-Swap Calculus (`TNGenInvL11`), Arbitrary-Depth Two-Sided Wire-Stack Collapse, & Strict 11-Level Separation (`TNGenInvL10 ⊊ TNGenInvL11`)

This module establishes **three major advances** toward general all-finite-domain partial-scope
identifiability:

## Headline Results

### Part 1: Arbitrary-Depth Two-Sided Wire-Stack Collapse & Universal `GF(2)` Parity Obstruction for `TwoSidedOpSwap` (Level 10)
- **`TwoSidedOpWord`**: Arbitrary-length alternating wire chains `B_{b₀} G_{g₁} B_{b₁} ⋯ G_{gₙ} B_{bₙ}`
  with generalized-inverse reduction `WordReduce` (`B_g G_g B_g ↔ B_g`) and arbitrary-depth left/right
  swaps `LeftWordStep`, `RightWordStep`, `TwoSidedWordStep`.
- **`collapseWord`** (`Φ(w) := encWireOp (wordLeft w) (wordLeft w ⊕ wordTotalXOR w ⊕ wordRight w) (wordRight w)`):
  Exact homomorphism collapsing arbitrary-depth wire stacks onto the 8-state `TwoSidedOpKind`.
- **`twoSidedWord_reachable_iff_twoSidedOpSwap_reachable`**: Arbitrary-depth two-sided wire-stack
  rewriting has the **exact same reachability** as 8-state `TwoSidedOpSwap`!
- **`not_twoSidedOpSwap_of_parity`**: Universal `GF(2)` linear parity obstruction for `TwoSidedOpSwap`
  (any `(cK, cE, A)` annihilating all `T ∈ 𝒢` and `S ∈ ℱ` mod 2 with odd target parity kills reachability!),
  with immediate corollaries **`not_twoSidedOpSwap_of_common_mem`**, **`not_twoSidedOpSwap_empty_G`**,
  and **`not_twoSidedOpSwap_empty_F`**.

### Part 2: General Level-11 Bipartite Fork Two-Sided Operator-Swap Calculus (`TwoSidedForkOpSwap` & `TNGenInvL11`)
- **`TwoSidedForkOpSwapStep par 𝒢 ℱ`**: Generalizes `TwoSidedOpSwap` from `par = id` to an arbitrary
  bipartite fan-out map `par : K → L` allowing multiple wires to share a parent root `par i = par j`
  while right premises `S ∈ ℱ` split forks!
- **`tensorTwoSidedForkOpSwap_eq`**: Unconditional soundness over ALL finite dimensions and ALL
  unconstrained signed real tensors (zero positivity, zero rank, zero SVD).
- **`admgTwoSidedForkOpSwap_PGIdentifiable`**: General semi-Markovian ADMG lifting of
  `TwoSidedForkOpSwap`.
- **`TNGenInvL11Derivable`**, **`TNGenInvL11Identifies`**, **`TNGenInvL11Derivable.sound`**,
  **`TNGenInvL11Identifies.sound`**, **`TNGenInvL10Derivable.toTNGenInvL11`**, and finite-state
  decidability **`twoSidedForkOpSwap_reachable_iff_reachN`** (bounded by `4 * 8 ^ |K|`).

### Part 3: Minimal 8-Node, 5-Premise Level-11 Witnesses (`G8_L11_conf` & `G8_L11_markov`)
- **`G8_L11_conf`** (8-vertex semi-Markovian ADMG with fork `0 → {3, 4}`, single wires `1 → 5`,
  `2 → 6`, sink `7`, bidirected clique `{0, 1, 2}`) and purely Markovian **`G8_L11_markov`** (`U = Empty`),
  with ONLY **5 premises `𝒟11`**: `Y({0,1})`, `X({0})`, `X({2})`, `X({0,1})`, `X({1,3})`.
- **`twoSidedForkOpSwapPath_L11`**: Explicit **8-step** Level-11 derivation using ONLY ONE generalized
  inverse `G₂` on wire `2`!
- **`g8_l11_conf_TNGenInvL11Identifies`**, **`g8_l11_conf_PGIdentifiable`**,
  **`g8_l11_markov_TNGenInvL11Identifies`**, **`g8_l11_markov_PGIdentifiable`**.

### Part 4: Formal 11th Strict Separation (`TNGenInvL10 ⊊ TNGenInvL11`)
- **`TNGenInvL9Derivable_preserves_Inv11`** & **`TNGenInvL10Derivable_preserves_Inv11`**: Exact
  preservation of the 28-pair invariant `Inv11` across ALL constructors of `TNGenInvL9Derivable` and
  `TNGenInvL10Derivable` (including `tnTwoSidedOpSwap` via `not_twoSidedOpSwap_of_parity`!).
- **`g8_l11_conf_not_TNGenInvL10Identifies`**, **`tngeninvL10_incomplete_general`**, and
  **`tngeninvL11_strictly_stronger_than_tngeninvL10`** (establishing the **Strict 11-Level Hierarchy
  `TC ⊊ ... ⊊ TNGenInvL10 ⊊ TNGenInvL11`**!).
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCTNGenInvL11

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCGenMCT TCPlus
open TCSwapProj TCFactorSwapProj TCMultiSplitSwap TCFourierObstruction
open TCGroupGaugeObstruction TCDiamondFrontier TCCyclicLRProj
open TCTNGenInv TCTNGenInvL8 TCTNGenInvL9 TCTNGenInvL10 TCBoxShiftGeneral

set_option linter.unusedSectionVars false

/-! ### Part 1: Arbitrary-Depth Two-Sided Wire-Stack Collapse & Universal `GF(2)` Parity Obstruction -/

section WireStackCollapseAndParity

/-- Arbitrary-length alternating wire operator word `B_{b₀} G_{g₁} B_{b₁} ⋯ G_{gₙ} B_{bₙ}`. -/
inductive TwoSidedOpWord : Type where
  | base (b : Bool)
  | cons (b g : Bool) (rest : TwoSidedOpWord)
  deriving DecidableEq, Repr

/-- Leftmost `B`-tag of a wire word. -/
def wordLeft : TwoSidedOpWord → Bool
  | .base b => b
  | .cons b _ _ => b

/-- Rightmost `B`-tag of a wire word. -/
def wordRight : TwoSidedOpWord → Bool
  | .base b => b
  | .cons _ _ w => wordRight w

/-- Total XOR of all `B`-tags and `G`-tags in a wire word. -/
def wordTotalXOR : TwoSidedOpWord → Bool
  | .base b => b
  | .cons b g w => xor b (xor g (wordTotalXOR w))

/-- Exact 3-bit XOR collapse homomorphism `Φ : TwoSidedOpWord → TwoSidedOpKind`. -/
def collapseWord (w : TwoSidedOpWord) : TwoSidedOpKind :=
  encWireOp (wordLeft w) (xor (wordLeft w) (xor (wordTotalXOR w) (wordRight w))) (wordRight w)

/-- Embed any 8-state `TwoSidedOpKind` as a canonical length-1 or length-3 `TwoSidedOpWord`. -/
def embedKind : TwoSidedOpKind → TwoSidedOpWord
  | .f0    => .base false
  | .f1    => .base true
  | .op001 => .cons false false (.base true)
  | .op110 => .cons true  true  (.base false)
  | .op100 => .cons true  false (.base false)
  | .op011 => .cons false true  (.base true)
  | .op101 => .cons true  false (.base true)
  | .op010 => .cons false true  (.base false)

@[simp] lemma collapseWord_embedKind (k : TwoSidedOpKind) : collapseWord (embedKind k) = k := by
  cases k <;> rfl

/-- Single generalized-inverse expansion/contraction `B_g G_g B_g ↔ B_g` anywhere in a wire word. -/
inductive WordReduce : TwoSidedOpWord → TwoSidedOpWord → Prop where
  | expand_head (b : Bool) : WordReduce (.base b) (.cons b b (.base b))
  | contract_head (b : Bool) : WordReduce (.cons b b (.base b)) (.base b)
  | expand_cons (b g : Bool) (w : TwoSidedOpWord) :
      WordReduce (.cons b g w) (.cons b b (.cons b g w))
  | contract_cons (b g : Bool) (w : TwoSidedOpWord) :
      WordReduce (.cons b b (.cons b g w)) (.cons b g w)
  | tail (b g : Bool) {w₁ w₂ : TwoSidedOpWord} :
      WordReduce w₁ w₂ → WordReduce (.cons b g w₁) (.cons b g w₂)

lemma wordReduce_preserves_invariants {w₁ w₂ : TwoSidedOpWord} (h : WordReduce w₁ w₂) :
    wordLeft w₁ = wordLeft w₂ ∧ wordRight w₁ = wordRight w₂ ∧ wordTotalXOR w₁ = wordTotalXOR w₂ := by
  induction h with
  | expand_head b => cases b <;> simp [wordLeft, wordRight, wordTotalXOR]
  | contract_head b => cases b <;> simp [wordLeft, wordRight, wordTotalXOR]
  | expand_cons b g w =>
    cases b <;> cases g <;> cases wordTotalXOR w <;> simp [wordLeft, wordRight, wordTotalXOR]
  | contract_cons b g w =>
    cases b <;> cases g <;> cases wordTotalXOR w <;> simp [wordLeft, wordRight, wordTotalXOR]
  | tail b g _ ih =>
    rcases ih with ⟨_, hR, hX⟩
    exact ⟨rfl, hR, by simp [wordTotalXOR, hX]⟩

lemma collapseWord_of_wordReduce {w₁ w₂ : TwoSidedOpWord} (h : WordReduce w₁ w₂) :
    collapseWord w₁ = collapseWord w₂ := by
  rcases wordReduce_preserves_invariants h with ⟨hL, hR, hX⟩
  simp only [collapseWord, hL, hR, hX]

lemma collapseWord_of_wordReduce_rtc {w₁ w₂ : TwoSidedOpWord}
    (h : Relation.ReflTransGen WordReduce w₁ w₂) : collapseWord w₁ = collapseWord w₂ := by
  induction h with
  | refl => rfl
  | tail _ hr ih => exact ih.trans (collapseWord_of_wordReduce hr)

/-- Flip leftmost `B`-tag of a wire word. -/
def flipWordLeft : TwoSidedOpWord → TwoSidedOpWord
  | .base b => .base (!b)
  | .cons b g w => .cons (!b) g w

/-- Flip rightmost `B`-tag of a wire word. -/
def flipWordRight : TwoSidedOpWord → TwoSidedOpWord
  | .base b => .base (!b)
  | .cons b g w => .cons b g (flipWordRight w)

/-- Valid arbitrary-depth left-side wire step: reduce/expand via `B_g G_g B_g ↔ B_g`, then flip leftmost `B_c → B_{!c}`. -/
def LeftWordStep (c : Bool) (w₁ w₂ : TwoSidedOpWord) : Prop :=
  ∃ w₁' w₂', Relation.ReflTransGen WordReduce w₁ w₁' ∧
    wordLeft w₁' = c ∧ w₂' = flipWordLeft w₁' ∧
    Relation.ReflTransGen WordReduce w₂' w₂

/-- Valid arbitrary-depth right-side wire step: reduce/expand via `B_g G_g B_g ↔ B_g`, then flip rightmost `B_c → B_{!c}`. -/
def RightWordStep (c : Bool) (w₁ w₂ : TwoSidedOpWord) : Prop :=
  ∃ w₁' w₂', Relation.ReflTransGen WordReduce w₁ w₁' ∧
    wordRight w₁' = c ∧ w₂' = flipWordRight w₁' ∧
    Relation.ReflTransGen WordReduce w₂' w₂

private lemma leftWireStep_of_enc_flip (c g r : Bool) :
    LeftWireStep c (encWireOp c g r) (encWireOp (!c) g r) := by
  by_cases h : c = g ∧ r = g
  · rcases h with ⟨hc, hr⟩
    subst hc; subst hr
    cases r
    · exact .expand0
    · exact .expand1
  · exact .flip c g r h

private lemma rightWireStep_of_enc_flip (c l g : Bool) :
    RightWireStep c (encWireOp l g c) (encWireOp l g (!c)) := by
  by_cases h : l = g ∧ c = g
  · rcases h with ⟨hl, hc⟩
    subst hl; subst hc
    cases c
    · exact .expand0
    · exact .expand1
  · exact .flip c l g h

private lemma flipWordLeft_base (c : Bool) :
    LeftWireStep c (collapseWord (.base c)) (collapseWord (flipWordLeft (.base c))) := by
  cases c
  · exact .direct0
  · exact .direct1

private lemma flipWordRight_base (c : Bool) :
    RightWireStep c (collapseWord (.base c)) (collapseWord (flipWordRight (.base c))) := by
  cases c
  · exact .direct0
  · exact .direct1

private lemma flipWordLeft_invariants (b g : Bool) (w : TwoSidedOpWord) :
    wordLeft (flipWordLeft (.cons b g w)) = !b ∧
    wordRight (flipWordLeft (.cons b g w)) = wordRight w ∧
    wordTotalXOR (flipWordLeft (.cons b g w)) = !(wordTotalXOR (.cons b g w)) := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [flipWordLeft, wordTotalXOR]
  cases b <;> cases g <;> cases wordTotalXOR w <;> rfl

private lemma flipWordRight_invariants (w : TwoSidedOpWord) :
    wordRight (flipWordRight w) = !(wordRight w) ∧
    wordTotalXOR (flipWordRight w) = !(wordTotalXOR w) := by
  induction w with
  | base b => cases b <;> simp [flipWordRight, wordRight, wordTotalXOR]
  | cons b g rest ih =>
    rcases ih with ⟨hR, hX⟩
    refine ⟨hR, ?_⟩
    simp only [flipWordRight, wordTotalXOR, hX]
    cases b <;> cases g <;> cases wordTotalXOR rest <;> rfl

private lemma flipWordRight_cons_left (b g : Bool) (w : TwoSidedOpWord) :
    wordLeft (flipWordRight (.cons b g w)) = b := rfl

lemma leftWordStep_collapse {c : Bool} {w₁ w₂ : TwoSidedOpWord} (h : LeftWordStep c w₁ w₂) :
    LeftWireStep c (collapseWord w₁) (collapseWord w₂) := by
  rcases h with ⟨w₁', w₂', hr1, hL, rfl, hr2⟩
  rw [collapseWord_of_wordReduce_rtc hr1, ← collapseWord_of_wordReduce_rtc hr2]
  cases w₁' with
  | base b =>
    dsimp only [wordLeft] at hL; subst b
    exact flipWordLeft_base c
  | cons b g rest =>
    dsimp only [wordLeft] at hL; subst b
    have hinv := flipWordLeft_invariants c g rest
    have hmid : xor (!c) (xor (!(wordTotalXOR (.cons c g rest))) (wordRight rest)) =
        xor c (xor (wordTotalXOR (.cons c g rest)) (wordRight rest)) := by
      generalize wordTotalXOR (.cons c g rest) = x
      generalize wordRight rest = y
      cases c <;> cases x <;> cases y <;> rfl
    dsimp only [collapseWord]
    rw [hinv.1, hinv.2.1, hinv.2.2, hmid]
    exact leftWireStep_of_enc_flip c _ _

lemma rightWordStep_collapse {c : Bool} {w₁ w₂ : TwoSidedOpWord} (h : RightWordStep c w₁ w₂) :
    RightWireStep c (collapseWord w₁) (collapseWord w₂) := by
  rcases h with ⟨w₁', w₂', hr1, hR, rfl, hr2⟩
  rw [collapseWord_of_wordReduce_rtc hr1, ← collapseWord_of_wordReduce_rtc hr2]
  cases w₁' with
  | base b =>
    dsimp only [wordRight] at hR; subst b
    exact flipWordRight_base c
  | cons b g rest =>
    dsimp only [wordRight] at hR
    have hinv := flipWordRight_invariants (.cons b g rest)
    have hL : wordLeft (flipWordRight (.cons b g rest)) = b := rfl
    have hR1 : wordRight (.cons b g rest) = c := hR
    have hmid : xor b (xor (!(wordTotalXOR (.cons b g rest))) (!c)) =
        xor b (xor (wordTotalXOR (.cons b g rest)) c) := by
      generalize wordTotalXOR (.cons b g rest) = x
      cases b <;> cases x <;> cases c <;> rfl
    dsimp only [collapseWord]
    rw [hL, hinv.1, hinv.2, hR1, hmid]
    exact rightWireStep_of_enc_flip c _ _

/-- Lift any 8-state `LeftWireStep` to a `LeftWordStep` on `embedKind`. -/
lemma leftWireStep_to_word {c : Bool} {k₁ k₂ : TwoSidedOpKind} (h : LeftWireStep c k₁ k₂) :
    LeftWordStep c (embedKind k₁) (embedKind k₂) := by
  cases h with
  | direct0 => exact ⟨.base false, .base true, .refl, rfl, rfl, .refl⟩
  | direct1 => exact ⟨.base true, .base false, .refl, rfl, rfl, .refl⟩
  | expand0 =>
    exact ⟨.cons false false (.base false), .cons true false (.base false),
      .single (.expand_head false), rfl, rfl, .refl⟩
  | expand1 =>
    exact ⟨.cons true true (.base true), .cons false true (.base true),
      .single (.expand_head true), rfl, rfl, .refl⟩
  | flip c g r hne =>
    cases c <;> cases g <;> cases r
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact ⟨.cons false false (.base true), .cons true false (.base true), .refl, rfl, rfl, .refl⟩
    · exact ⟨.cons false true (.base false), .cons true true (.base false), .refl, rfl, rfl, .refl⟩
    · exact ⟨.cons false true (.base true), .cons true true (.base true), .refl, rfl, rfl,
        .single (.contract_head true)⟩
    · exact ⟨.cons true false (.base false), .cons false false (.base false), .refl, rfl, rfl,
        .single (.contract_head false)⟩
    · exact ⟨.cons true false (.base true), .cons false false (.base true), .refl, rfl, rfl, .refl⟩
    · exact ⟨.cons true true (.base false), .cons false true (.base false), .refl, rfl, rfl, .refl⟩
    · exact absurd ⟨rfl, rfl⟩ hne

/-- Lift any 8-state `RightWireStep` to a `RightWordStep` on `embedKind`. -/
lemma rightWireStep_to_word {c : Bool} {k₁ k₂ : TwoSidedOpKind} (h : RightWireStep c k₁ k₂) :
    RightWordStep c (embedKind k₁) (embedKind k₂) := by
  cases h with
  | direct0 => exact ⟨.base false, .base true, .refl, rfl, rfl, .refl⟩
  | direct1 => exact ⟨.base true, .base false, .refl, rfl, rfl, .refl⟩
  | expand0 =>
    exact ⟨.cons false false (.base false), .cons false false (.base true),
      .single (.expand_head false), rfl, rfl, .refl⟩
  | expand1 =>
    exact ⟨.cons true true (.base true), .cons true true (.base false),
      .single (.expand_head true), rfl, rfl, .refl⟩
  | flip c l g hne =>
    cases c <;> cases l <;> cases g
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact ⟨.cons false true (.base false), .cons false true (.base true), .refl, rfl, rfl, .refl⟩
    · exact ⟨.cons true false (.base false), .cons true false (.base true), .refl, rfl, rfl, .refl⟩
    · exact ⟨.cons true true (.base false), .cons true true (.base true), .refl, rfl, rfl,
        .single (.contract_head true)⟩
    · exact ⟨.cons false false (.base true), .cons false false (.base false), .refl, rfl, rfl,
        .single (.contract_head false)⟩
    · exact ⟨.cons false true (.base true), .cons false true (.base false), .refl, rfl, rfl, .refl⟩
    · exact ⟨.cons true false (.base true), .cons true false (.base false), .refl, rfl, rfl, .refl⟩
    · exact absurd ⟨rfl, rfl⟩ hne

/-- State of the arbitrary-depth two-sided wire-stack calculus on `K`. -/
structure TwoSidedWordState (K : Type) where
  sK : Bool
  sE : Bool
  wire : K → TwoSidedOpWord

/-- Single-step relation `TwoSidedWordStep 𝒢 ℱ` for arbitrary-depth wire stacks. -/
inductive TwoSidedWordStep {K : Type} [DecidableEq K]
    (𝒢 ℱ : Finset (Finset K)) : TwoSidedWordState K → TwoSidedWordState K → Prop where
  | swapY (T : Finset K) (hT : T ∈ 𝒢) (st₁ st₂ : TwoSidedWordState K)
      (hsK : st₂.sK = !st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i, i ∉ T → st₂.wire i = st₁.wire i)
      (hin : ∀ i, i ∈ T → LeftWordStep st₁.sK (st₁.wire i) (st₂.wire i)) :
      TwoSidedWordStep 𝒢 ℱ st₁ st₂
  | swapX (S : Finset K) (hS : S ∈ ℱ) (st₁ st₂ : TwoSidedWordState K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = !st₁.sE)
      (hout : ∀ i, i ∉ S → st₂.wire i = st₁.wire i)
      (hin : ∀ i, i ∈ S → RightWordStep st₁.sE (st₁.wire i) (st₂.wire i)) :
      TwoSidedWordStep 𝒢 ℱ st₁ st₂

/-- **HEADLINE THEOREM 1 — Exact Arbitrary-Depth Two-Sided Wire-Stack Collapse
(`twoSidedWord_reachable_iff_twoSidedOpSwap_reachable`):**
Arbitrary-depth generalized-inverse wire stacks (`B G B G ... B`) have the **EXACT SAME reachability**
as the 8-state `TwoSidedOpSwap` calculus! -/
theorem twoSidedWord_reachable_iff_twoSidedOpSwap_reachable {K : Type} [DecidableEq K]
    (𝒢 ℱ : Finset (Finset K)) :
    Relation.ReflTransGen (TwoSidedWordStep 𝒢 ℱ)
      ⟨false, false, fun _ => .base false⟩ ⟨true, true, fun _ => .base true⟩ ↔
    Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ := by
  constructor
  · intro hp
    have hmap : ∀ st₁ st₂, Relation.ReflTransGen (TwoSidedWordStep 𝒢 ℱ) st₁ st₂ →
        Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
          ⟨st₁.sK, st₁.sE, fun i => collapseWord (st₁.wire i)⟩
          ⟨st₂.sK, st₂.sE, fun i => collapseWord (st₂.wire i)⟩ := by
      intro st₁ st₂ h; induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hstep with
        | swapY T hT a b hsK hsE hout hin =>
          exact .swapY T hT _ _ hsK hsE (fun i hi => by simp [hout i hi])
            (fun i hi => leftWordStep_collapse (hin i hi))
        | swapX S hS a b hsK hsE hout hin =>
          exact .swapX S hS _ _ hsK hsE (fun i hi => by simp [hout i hi])
            (fun i hi => rightWordStep_collapse (hin i hi))
    exact hmap _ _ hp
  · intro hp
    have hlift : ∀ st₁ st₂, Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ) st₁ st₂ →
        Relation.ReflTransGen (TwoSidedWordStep 𝒢 ℱ)
          ⟨st₁.sK, st₁.sE, fun i => embedKind (st₁.wire i)⟩
          ⟨st₂.sK, st₂.sE, fun i => embedKind (st₂.wire i)⟩ := by
      intro st₁ st₂ h; induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        cases hstep with
        | swapY T hT a b hsK hsE hout hin =>
          exact .swapY T hT _ _ hsK hsE (fun i hi => by simp [hout i hi])
            (fun i hi => leftWireStep_to_word (hin i hi))
        | swapX S hS a b hsK hsE hout hin =>
          exact .swapX S hS _ _ hsK hsE (fun i hi => by simp [hout i hi])
            (fun i hi => rightWireStep_to_word (hin i hi))
    exact hlift _ _ hp

/-! #### Universal `GF(2)` Parity Obstruction for `TwoSidedOpSwap` (Level 10) -/

/-- Total 3-tag XOR parity of a `TwoSidedOpKind` (`l ⊕ g ⊕ r`). -/
def opTotalXOR : TwoSidedOpKind → Bool
  | .f0    => false
  | .f1    => true
  | .op001 => true
  | .op110 => false
  | .op100 => true
  | .op011 => false
  | .op101 => false
  | .op010 => true

lemma opTotalXOR_enc (l g r : Bool) : opTotalXOR (encWireOp l g r) = xor l (xor g r) := by
  cases l <;> cases g <;> cases r <;> rfl

lemma opTotalXOR_leftWireStep {c : Bool} {k₁ k₂ : TwoSidedOpKind} (h : LeftWireStep c k₁ k₂) :
    opTotalXOR k₂ = !(opTotalXOR k₁) := by
  cases h with
  | direct0 => rfl
  | direct1 => rfl
  | expand0 => rfl
  | expand1 => rfl
  | flip c g r _ =>
    rw [opTotalXOR_enc, opTotalXOR_enc]
    cases c <;> cases g <;> cases r <;> rfl

lemma opTotalXOR_rightWireStep {c : Bool} {k₁ k₂ : TwoSidedOpKind} (h : RightWireStep c k₁ k₂) :
    opTotalXOR k₂ = !(opTotalXOR k₁) := by
  cases h with
  | direct0 => rfl
  | direct1 => rfl
  | expand0 => rfl
  | expand1 => rfl
  | flip c l g _ =>
    rw [opTotalXOR_enc, opTotalXOR_enc]
    cases c <;> cases l <;> cases g <;> rfl

private lemma sum_nat_mod2_flip {K : Type} [DecidableEq K] (A S : Finset K) (f g : K → Bool)
    (hout : ∀ i, i ∉ S → g i = f i) (hin : ∀ i, i ∈ S → g i = !(f i)) :
    (∑ i ∈ A, (g i).toNat) % 2 = ((∑ i ∈ A, (f i).toNat) + (S ∩ A).card) % 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    by_cases haS : a ∈ S
    · have hcard : (S ∩ insert a s).card = (S ∩ s).card + 1 := by
        have h1 : S ∩ insert a s = insert a (S ∩ s) := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxS, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hxS, hxs⟩
          · rintro (rfl | ⟨hxS, hxs⟩); exact ⟨haS, Or.inl rfl⟩; exact ⟨hxS, Or.inr hxs⟩
        rw [h1, Finset.card_insert_of_notMem (fun h => has (Finset.mem_inter.mp h).2)]
      rw [hcard, hin a haS]
      have hga : (!(f a)).toNat % 2 = ((f a).toNat + 1) % 2 := by cases f a <;> rfl
      omega
    · have hcard : (S ∩ insert a s).card = (S ∩ s).card := by
        congr 1; ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxS, rfl | hxs⟩; exact False.elim (haS hxS); exact ⟨hxS, hxs⟩
        · rintro ⟨hxS, hxs⟩; exact ⟨hxS, Or.inr hxs⟩
      rw [hcard, hout a haS]
      omega

/-- **HEADLINE THEOREM 2 — Universal `GF(2)` Parity Obstruction for `TwoSidedOpSwap`
(`not_twoSidedOpSwap_of_parity`):**
If `(cK, cE, A)` annihilates every `T ∈ 𝒢` and every `S ∈ ℱ` modulo 2, while having odd parity on the
goal state, then NO `TwoSidedOpSwap` derivation exists! -/
theorem not_twoSidedOpSwap_of_parity {K : Type} [DecidableEq K]
    {𝒢 ℱ : Finset (Finset K)} (cK cE : Bool) (A : Finset K)
    (hG : ∀ T ∈ 𝒢, (cK.toNat + (T ∩ A).card) % 2 = 0)
    (hF : ∀ S ∈ ℱ, (cE.toNat + (S ∩ A).card) % 2 = 0)
    (hodd : (cK.toNat + cE.toNat + A.card) % 2 = 1)
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False := by
  let inv (st : TwoSidedOpState K) : ℕ :=
    ((if cK then st.sK.toNat else 0) + (if cE then st.sE.toNat else 0) +
      ∑ i ∈ A, (opTotalXOR (st.wire i)).toNat) % 2
  have hstep : ∀ st₁ st₂, TwoSidedOpSwapStep 𝒢 ℱ st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hs
    cases hs with
    | swapY T hT st₁ st₂ hsK hsE hout hin =>
      have hA := sum_nat_mod2_flip A T (fun i => opTotalXOR (st₁.wire i)) (fun i => opTotalXOR (st₂.wire i))
        (fun i hi => by rw [hout i hi]) (fun i hi => opTotalXOR_leftWireStep (hin i hi))
      have hT0 := hG T hT
      dsimp only [inv]; rw [hsK, hsE]
      cases cK <;> cases st₁.sK <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,
        Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hT0 ⊢ <;> omega
    | swapX S hS st₁ st₂ hsK hsE hout hin =>
      have hA := sum_nat_mod2_flip A S (fun i => opTotalXOR (st₁.wire i)) (fun i => opTotalXOR (st₂.wire i))
        (fun i hi => by rw [hout i hi]) (fun i hi => opTotalXOR_rightWireStep (hin i hi))
      have hS0 := hF S hS
      dsimp only [inv]; rw [hsK, hsE]
      cases cE <;> cases st₁.sE <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false,
        Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hS0 ⊢ <;> omega
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ) st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hpres _ _ hpath
  have h0 : inv ⟨false, false, fun _ => .f0⟩ = 0 := by
    dsimp only [inv]; simp [opTotalXOR]
  have h1 : inv ⟨true, true, fun _ => .f1⟩ = 1 := by
    dsimp only [inv]
    have hsum : ∑ _i ∈ A, (opTotalXOR .f1).toNat = A.card := by simp [opTotalXOR]
    rw [hsum]
    cases cK <;> cases cE <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte] at hodd ⊢ <;> omega
  omega

/-- Immediate 5-line corollary: if a wire `i₀` appears in EVERY `T ∈ 𝒢` and EVERY `S ∈ ℱ`,
`TwoSidedOpSwap` cannot reach the goal! -/
theorem not_twoSidedOpSwap_of_common_mem {K : Type} [DecidableEq K]
    {𝒢 ℱ : Finset (Finset K)} (i₀ : K)
    (hG : ∀ T ∈ 𝒢, i₀ ∈ T) (hF : ∀ S ∈ ℱ, i₀ ∈ S)
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False :=
  not_twoSidedOpSwap_of_parity true true {i₀}
    (fun T hT => by
      have : T ∩ {i₀} = {i₀} := by ext x; simp; exact fun h => h ▸ hG T hT
      simp [this])
    (fun S hS => by
      have : S ∩ {i₀} = {i₀} := by ext x; simp; exact fun h => h ▸ hF S hS
      simp [this])
    (by simp) hpath

/-- Empty left hypergraph impossibility for `TwoSidedOpSwap`. -/
theorem not_twoSidedOpSwap_empty_G {K : Type} [DecidableEq K] {ℱ : Finset (Finset K)}
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep (∅ : Finset (Finset K)) ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False :=
  not_twoSidedOpSwap_of_parity true false ∅
    (fun T hT => False.elim (Finset.notMem_empty T hT))
    (fun _ _ => by simp) (by simp) hpath

/-- Empty right hypergraph impossibility for `TwoSidedOpSwap`. -/
theorem not_twoSidedOpSwap_empty_F {K : Type} [DecidableEq K] {𝒢 : Finset (Finset K)}
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 (∅ : Finset (Finset K)))
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False :=
  not_twoSidedOpSwap_of_parity false true ∅
    (fun _ _ => by simp)
    (fun S hS => False.elim (Finset.notMem_empty S hS)) (by simp) hpath

/-- Every wire `i : K` must appear in at least one `T ∈ 𝒢` or `S ∈ ℱ` for `TwoSidedOpSwap` to succeed! -/
theorem exists_mem_of_twoSidedOpSwap {K : Type} [DecidableEq K]
    {𝒢 ℱ : Finset (Finset K)}
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) (i₀ : K) :
    (∃ T ∈ 𝒢, i₀ ∈ T) ∨ (∃ S ∈ ℱ, i₀ ∈ S) := by
  by_contra hno; push Not at hno
  exact not_twoSidedOpSwap_of_parity false false {i₀}
    (fun T hT => by
      have : T ∩ {i₀} = ∅ := by ext x; simp; intro hx hxeq; subst hxeq; exact hno.1 T hT hx
      simp [this])
    (fun S hS => by
      have : S ∩ {i₀} = ∅ := by ext x; simp; intro hx hxeq; subst hxeq; exact hno.2 S hS hx
      simp [this])
    (by simp) hpath

end WireStackCollapseAndParity

/-! ### Part 2: General Level-11 Bipartite Fork Two-Sided Operator-Swap (`TwoSidedForkOpSwap`) & `TNGenInvL11` -/

section TwoSidedForkOpSwap

/-- Wires in `K` whose parent root lies in `T ⊆ L`. -/
def wiresOf {K L : Type} [Fintype K] [DecidableEq L] (par : K → L) (T : Finset L) : Finset K :=
  Finset.univ.filter (fun i => par i ∈ T)

/-- Distinct parent roots in `L` touched by wire subset `S ⊆ K`. -/
def rootsOf {K L : Type} [DecidableEq L] (par : K → L) (S : Finset K) : Finset L :=
  S.image par

/-- Wire `i ∈ S` is the unique wire in `S` with parent root `par i`. -/
def isUniqueIn {K L : Type} (par : K → L) (S : Finset K) (i : K) : Prop :=
  ∀ j ∈ S, par j = par i → j = i

/-- Single-step relation **`TwoSidedForkOpSwapStep par 𝒢 ℱ`** for bipartite fan-out `par : K → L`,
left root-hypergraph `𝒢` on `L`, and right wire-hypergraph `ℱ` on `K`.
- `swapY T` (`T ∈ 𝒢`): flips `sK` and applies any `LeftWireStep` on every wire `i ∈ wiresOf par T`.
- `swapX S` (`S ∈ ℱ`): flips `sE`; on every wire `i ∈ S`:
  - if `isUniqueIn par S i` (singleton fiber over `par i`), any `RightWireStep` applies;
  - otherwise (shared fork root in `S`), direct flip `f_{sE} → f_{!sE}` applies! -/
inductive TwoSidedForkOpSwapStep {K L : Type} [Fintype K] [DecidableEq K] [DecidableEq L]
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K)) :
    TwoSidedOpState K → TwoSidedOpState K → Prop where
  | swapY (T : Finset L) (hT : T ∈ 𝒢) (st₁ st₂ : TwoSidedOpState K)
      (hsK : st₂.sK = !st₁.sK) (hsE : st₂.sE = st₁.sE)
      (hout : ∀ i, i ∉ wiresOf par T → st₂.wire i = st₁.wire i)
      (hin : ∀ i, i ∈ wiresOf par T → LeftWireStep st₁.sK (st₁.wire i) (st₂.wire i)) :
      TwoSidedForkOpSwapStep par 𝒢 ℱ st₁ st₂
  | swapX (S : Finset K) (hS : S ∈ ℱ) (st₁ st₂ : TwoSidedOpState K)
      (hsK : st₂.sK = st₁.sK) (hsE : st₂.sE = !st₁.sE)
      (hout : ∀ i, i ∉ S → st₂.wire i = st₁.wire i)
      (hin_uniq : ∀ i, i ∈ S → isUniqueIn par S i → RightWireStep st₁.sE (st₁.wire i) (st₂.wire i))
      (hin_shared : ∀ i, i ∈ S → ¬ isUniqueIn par S i →
        st₁.wire i = (if st₁.sE then .f1 else .f0) ∧
        st₂.wire i = (if !st₁.sE then .f1 else .f0)) :
      TwoSidedForkOpSwapStep par 𝒢 ℱ st₁ st₂

section EvalForkTwoSided

variable {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
variable {Ix : L → Type} {Iy : K → Type}
variable [∀ r, Fintype (Ix r)] [∀ r, DecidableEq (Ix r)]
variable [∀ i, Fintype (Iy i)] [∀ i, DecidableEq (Iy i)]

private lemma leftWireStep_factor11 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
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

private lemma rightWireStep_factor11 {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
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

/-- Scalar contraction value of a `TwoSidedOpState K` under bipartite fan-out `par : K → L`. -/
def evalForkTwoSidedState (par : K → L)
    (K₁ K₂ : (∀ r : L, Ix r) → ℝ)
    (B₁ B₂ : ∀ i : K, Ix (par i) → Iy i → ℝ)
    (G₁ G₂ : ∀ i : K, Iy i → Ix (par i) → ℝ)
    (E₁ E₂ : (∀ i : K, Iy i) → ℝ)
    (st : TwoSidedOpState K) : ℝ :=
  ∑ x : (∀ r : L, Ix r), ∑ y : (∀ i : K, Iy i),
    (if st.sK then K₂ x else K₁ x) *
    (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (st.wire i) (x (par i)) (y i)) *
    (if st.sE then E₂ y else E₁ y)

/-- **HEADLINE THEOREM 3 — Unconditional Soundness of Level-11 `TwoSidedForkOpSwap` over ALL Finite
Dimensions (`tensorTwoSidedForkOpSwap_eq`):** Zero positivity, zero rank, zero SVD! -/
theorem tensorTwoSidedForkOpSwap_eq
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K))
    (K₁ K₂ : (∀ r : L, Ix r) → ℝ)
    (B₁ B₂ : ∀ i : K, Ix (par i) → Iy i → ℝ)
    (E₁ E₂ : (∀ i : K, Iy i) → ℝ)
    (hY : ∀ T ∈ 𝒢, ∀ (xR : ∀ r : (Finset.univ \ T : Finset L), Ix r)
        (yT : ∀ i : wiresOf par T, Iy i),
      ∑ xT : (∀ r : T, Ix r),
        K₁ (mergeSub T xT xR) * (∏ i : wiresOf par T, B₁ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)) =
      ∑ xT : (∀ r : T, Ix r),
        K₂ (mergeSub T xT xR) * (∏ i : wiresOf par T, B₂ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)))
    (hX : ∀ S ∈ ℱ, ∀ (xS : ∀ r : rootsOf par S, Ix r)
        (yR : ∀ i : (Finset.univ \ S : Finset K), Iy i),
      ∑ yS : (∀ i : S, Iy i),
        (∏ i : S, B₁ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) * E₁ (mergeSub S yS yR) =
      ∑ yS : (∀ i : S, Iy i),
        (∏ i : S, B₂ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) * E₂ (mergeSub S yS yR))
    (hpath : Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    (∑ x : (∀ r : L, Ix r), ∑ y : (∀ i : K, Iy i), K₁ x * (∏ i : K, B₁ i (x (par i)) (y i)) * E₁ y) =
    (∑ x : (∀ r : L, Ix r), ∑ y : (∀ i : K, Iy i), K₂ x * (∏ i : K, B₂ i (x (par i)) (y i)) * E₂ y) := by
  have hG₁_ex : ∀ i : K, ∃ G : Matrix (Iy i) (Ix (par i)) ℝ,
      Matrix.of (B₁ i) * G * Matrix.of (B₁ i) = Matrix.of (B₁ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₁ i))
  have hG₂_ex : ∀ i : K, ∃ G : Matrix (Iy i) (Ix (par i)) ℝ,
      Matrix.of (B₂ i) * G * Matrix.of (B₂ i) = Matrix.of (B₂ i) :=
    fun i => exists_generalized_inverse (Matrix.of (B₂ i))
  let G₁ : ∀ i : K, Iy i → Ix (par i) → ℝ := fun i => Classical.choose (hG₁_ex i)
  let G₂ : ∀ i : K, Iy i → Ix (par i) → ℝ := fun i => Classical.choose (hG₂_ex i)
  have hG₁ : ∀ i x y, (∑ y' : Iy i, ∑ x' : Ix (par i), B₁ i x y' * G₁ i y' x' * B₁ i x' y) = B₁ i x y := by
    intro i x y
    have hm := congrFun (congrFun (Classical.choose_spec (hG₁_ex i)) x) y
    change (∑ x' : Ix (par i), (∑ y' : Iy i, B₁ i x y' * G₁ i y' x') * B₁ i x' y) = B₁ i x y at hm
    rw [← hm, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  have hG₂ : ∀ i x y, (∑ y' : Iy i, ∑ x' : Ix (par i), B₂ i x y' * G₂ i y' x' * B₂ i x' y) = B₂ i x y := by
    intro i x y
    have hm := congrFun (congrFun (Classical.choose_spec (hG₂_ex i)) x) y
    change (∑ x' : Ix (par i), (∑ y' : Iy i, B₂ i x y' * G₂ i y' x') * B₂ i x' y) = B₂ i x y at hm
    rw [← hm, Finset.sum_comm]; apply Finset.sum_congr rfl; intro x' _; rw [Finset.sum_mul]
  have hstep : ∀ st₁ st₂, TwoSidedForkOpSwapStep par 𝒢 ℱ st₁ st₂ →
      evalForkTwoSidedState par K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₁ =
      evalForkTwoSidedState par K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₂ := by
    intro st₁ st₂ hst
    cases hst with
    | swapY T hT st₁ st₂ hsK hsE hout hin =>
      set W : Finset K := wiresOf par T
      have hR_ex : ∀ i : W, ∃ R : Iy i.val → Iy i.val → ℝ,
          (∀ x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) x y =
            ∑ y' : Iy i.val, (if st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R y' y) ∧
          (∀ x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) x y =
            ∑ y' : Iy i.val, (if !st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R y' y) :=
        fun i => leftWireStep_factor11 (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (hG₁ i.val) (hG₂ i.val) (hin i.val i.2)
      let R : ∀ i : W, Iy i.val → Iy i.val → ℝ := fun i => Classical.choose (hR_ex i)
      have hR₁ : ∀ (i : W) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) x y =
          ∑ y' : Iy i.val, (if st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R i y' y :=
        fun i => (Classical.choose_spec (hR_ex i)).1
      have hR₂ : ∀ (i : W) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) x y =
          ∑ y' : Iy i.val, (if !st₁.sK then B₂ i.val x y' else B₁ i.val x y') * R i y' y :=
        fun i => (Classical.choose_spec (hR_ex i)).2
      have hrew : ∀ (c : Bool) (w : K → TwoSidedOpKind)
          (hw_in : ∀ (i : W) x y, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) x y =
            ∑ y' : Iy i.val, (if c then B₂ i.val x y' else B₁ i.val x y') * R i y' y)
          (hw_out : ∀ i, i ∉ W → w i = st₁.wire i),
          evalForkTwoSidedState par K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨c, st₁.sE, w⟩ =
          ∑ xR : (∀ r : (Finset.univ \ T : Finset L), Ix r),
          ∑ y : (∀ i : K, Iy i),
          ∑ yT : (∀ i : W, Iy i),
            (∑ xT : (∀ r : T, Ix r),
              (if c then K₂ (mergeSub T xT xR) else K₁ (mergeSub T xT xR)) *
              (∏ i : W, if c then B₂ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)
                         else B₁ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i))) *
            (∏ i : W, R i (yT i) (y i.val)) *
            (∏ i : (Finset.univ \ W : Finset K),
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val)
                (xR ⟨par i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩⟩)
                (y i.val)) *
            (if st₁.sE then E₂ y else E₁ y) := by
        intro c w hw_in hw_out
        dsimp only [evalForkTwoSidedState]
        rw [← Equiv.sum_comp (splitPi (I := Ix) T).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro xR _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro y _
        have hinner : ∀ xT : (∀ r : T, Ix r),
            (if c then K₂ ((splitPi (I := Ix) T).symm (xT, xR)) else K₁ ((splitPi (I := Ix) T).symm (xT, xR))) *
            (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) ((splitPi (I := Ix) T).symm (xT, xR) (par i)) (y i)) *
            (if st₁.sE then E₂ y else E₁ y) =
            ∑ yT : (∀ i : W, Iy i),
              ((if c then K₂ (mergeSub T xT xR) else K₁ (mergeSub T xT xR)) *
               (∏ i : W, if c then B₂ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)
                          else B₁ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i))) *
              (∏ i : W, R i (yT i) (y i.val)) *
              (∏ i : (Finset.univ \ W : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val)
                  (xR ⟨par i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩⟩)
                  (y i.val)) *
              (if st₁.sE then E₂ y else E₁ y) := by
          intro xT
          have hsp : (splitPi (I := Ix) T).symm (xT, xR) = mergeSub T xT xR := rfl
          rw [hsp]
          have hprod :
              (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) (mergeSub T xT xR (par i)) (y i)) =
              (∏ i : (Finset.univ \ W : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val)
                  (xR ⟨par i.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp => (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩⟩)
                  (y i.val)) *
              (∏ i : W, ∑ y' : Iy i.val,
                (if c then B₂ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) y'
                 else B₁ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) y') * R i y' (y i.val)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ W)]
            congr 1
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ W := (Finset.mem_sdiff.mp i.2).2
              have hp : par i.val ∉ T := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              rw [hw_out i.val hi]; simp only [mergeSub, hp, ↓reduceDIte]
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hp : par i.val ∈ T := (Finset.mem_filter.mp i.2).2
              simp only [mergeSub, hp, ↓reduceDIte]
              exact hw_in i (xT ⟨par i.val, hp⟩) (y i.val)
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
    | swapX S hS st₁ st₂ hsK hsE hout hin_uniq hin_shared =>
      -- Build root-level factor matrix `Lroot r : Ix r → Ix r → ℝ` for each `r : rootsOf par S`!
      set RS : Finset L := rootsOf par S
      have hroot_ex : ∀ r : RS, ∃ Lf : Ix r.val → Ix r.val → ℝ,
          (∀ (x : ∀ r' : L, Ix r') (yS : ∀ i : S, Iy i),
            (∏ i : S with par i.val = r.val,
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x (par i.val)) (yS i)) =
            ∑ x' : Ix r.val, Lf (x r.val) x' *
              (∏ i : S with par i.val = r.val,
                (if st₁.sE then B₂ i.val (Function.update x r.val x' (par i.val)) (yS i)
                 else B₁ i.val (Function.update x r.val x' (par i.val)) (yS i)))) ∧
          (∀ (x : ∀ r' : L, Ix r') (yS : ∀ i : S, Iy i),
            (∏ i : S with par i.val = r.val,
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) (x (par i.val)) (yS i)) =
            ∑ x' : Ix r.val, Lf (x r.val) x' *
              (∏ i : S with par i.val = r.val,
                (if !st₁.sE then B₂ i.val (Function.update x r.val x' (par i.val)) (yS i)
                 else B₁ i.val (Function.update x r.val x' (par i.val)) (yS i)))) := by
        intro ⟨r, hrRS⟩
        rcases Finset.mem_image.mp hrRS with ⟨i₀, hi₀S, hpi₀⟩
        by_cases huniq : isUniqueIn par S i₀
        · -- Singleton fiber `{⟨i₀, hi₀S⟩}`!
          have hfib : (Finset.univ.filter (fun i : S => par i.val = r)) = {⟨i₀, hi₀S⟩} := by
            ext ⟨j, hjS⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.mk.injEq]
            constructor
            · intro hpj; exact huniq j hjS (hpj.trans hpi₀.symm)
            · rintro rfl; exact hpi₀
          obtain ⟨Lf0, hLf1, hLf2⟩ := rightWireStep_factor11 (B₁ i₀) (B₂ i₀) (G₁ i₀) (G₂ i₀)
            (hG₁ i₀) (hG₂ i₀) (hin_uniq i₀ hi₀S huniq)
          subst hpi₀
          refine ⟨Lf0, fun x yS => ?_, fun x yS => ?_⟩
          · rw [hfib, Finset.prod_singleton]
            simp only [Finset.prod_singleton, Function.update_self]
            exact hLf1 (x (par i₀)) (yS ⟨i₀, hi₀S⟩)
          · rw [hfib, Finset.prod_singleton]
            simp only [Finset.prod_singleton, Function.update_self]
            exact hLf2 (x (par i₀)) (yS ⟨i₀, hi₀S⟩)
        · -- Multi-wire fiber over `r`: every wire in the fiber does a direct flip!
          refine ⟨fun a b => if a = b then 1 else 0, fun x yS => ?_, fun x yS => ?_⟩
          · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.update_eq_self]
            apply Finset.prod_congr rfl; intro ⟨j, hjS⟩ hjf
            have hpj : par j = r := (Finset.mem_filter.mp hjf).2
            have hnotu : ¬ isUniqueIn par S j := fun huj => huniq fun k hkS hpk =>
              huj k hkS (hpk.trans (hpi₀.trans hpj.symm)) ▸ (huj i₀ hi₀S (hpi₀.trans hpj.symm)).symm
            have hdir := (hin_shared j hjS hnotu).1
            rw [hdir]; cases st₁.sE <;> simp [wireOpMat]
          · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.update_eq_self]
            apply Finset.prod_congr rfl; intro ⟨j, hjS⟩ hjf
            have hpj : par j = r := (Finset.mem_filter.mp hjf).2
            have hnotu : ¬ isUniqueIn par S j := fun huj => huniq fun k hkS hpk =>
              huj k hkS (hpk.trans (hpi₀.trans hpj.symm)) ▸ (huj i₀ hi₀S (hpi₀.trans hpj.symm)).symm
            have hdir := (hin_shared j hjS hnotu).2
            rw [hdir]; cases st₁.sE <;> simp [wireOpMat]
      let Lroot : ∀ r : RS, Ix r.val → Ix r.val → ℝ := fun r => Classical.choose (hroot_ex r)
      have hLr1 : ∀ (r : RS) (x : ∀ r' : L, Ix r') (yS : ∀ i : S, Iy i),
          (∏ i : S with par i.val = r.val,
            wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x (par i.val)) (yS i)) =
          ∑ x' : Ix r.val, Lroot r (x r.val) x' *
            (∏ i : S with par i.val = r.val,
              (if st₁.sE then B₂ i.val (Function.update x r.val x' (par i.val)) (yS i)
               else B₁ i.val (Function.update x r.val x' (par i.val)) (yS i))) :=
        fun r => (Classical.choose_spec (hroot_ex r)).1
      have hLr2 : ∀ (r : RS) (x : ∀ r' : L, Ix r') (yS : ∀ i : S, Iy i),
          (∏ i : S with par i.val = r.val,
            wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₂.wire i.val) (x (par i.val)) (yS i)) =
          ∑ x' : Ix r.val, Lroot r (x r.val) x' *
            (∏ i : S with par i.val = r.val,
              (if !st₁.sE then B₂ i.val (Function.update x r.val x' (par i.val)) (yS i)
               else B₁ i.val (Function.update x r.val x' (par i.val)) (yS i))) :=
        fun r => (Classical.choose_spec (hroot_ex r)).2
      have hrew : ∀ (c : Bool) (w : K → TwoSidedOpKind)
          (hw_fib : ∀ (r : RS) (x : ∀ r' : L, Ix r') (yS : ∀ i : S, Iy i),
            (∏ i : S with par i.val = r.val,
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) (x (par i.val)) (yS i)) =
            ∑ x' : Ix r.val, Lroot r (x r.val) x' *
              (∏ i : S with par i.val = r.val,
                (if c then B₂ i.val (Function.update x r.val x' (par i.val)) (yS i)
                 else B₁ i.val (Function.update x r.val x' (par i.val)) (yS i))))
          (hw_out : ∀ i, i ∉ S → w i = st₁.wire i),
          evalForkTwoSidedState par K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ ⟨st₁.sK, c, w⟩ =
          ∑ x : (∀ r : L, Ix r),
          ∑ yR : (∀ i : (Finset.univ \ S : Finset K), Iy i),
          ∑ xS : (∀ r : RS, Ix r),
            (if st₁.sK then K₂ x else K₁ x) *
            (∏ r : RS, Lroot r (x r.val) (xS r)) *
            (∏ i : (Finset.univ \ S : Finset K),
              wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x (par i.val)) (yR i)) *
            (∑ yS : (∀ i : S, Iy i),
              (∏ i : S, if c then B₂ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)
                        else B₁ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) *
              (if c then E₂ (mergeSub S yS yR) else E₁ (mergeSub S yS yR))) := by
        intro c w hw_fib hw_out
        dsimp only [evalForkTwoSidedState]
        apply Finset.sum_congr rfl; intro x _
        rw [← Equiv.sum_comp (splitPi (I := Iy) S).symm, Fintype.sum_prod_type_right]
        apply Finset.sum_congr rfl; intro yR _
        have hinner : ∀ yS : (∀ i : S, Iy i),
            (if st₁.sK then K₂ x else K₁ x) *
            (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) (x (par i)) ((splitPi (I := Iy) S).symm (yS, yR) i)) *
            (if c then E₂ ((splitPi (I := Iy) S).symm (yS, yR)) else E₁ ((splitPi (I := Iy) S).symm (yS, yR))) =
            ∑ xS : (∀ r : RS, Ix r),
              (if st₁.sK then K₂ x else K₁ x) *
              (∏ r : RS, Lroot r (x r.val) (xS r)) *
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x (par i.val)) (yR i)) *
              ((∏ i : S, if c then B₂ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)
                         else B₁ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) *
               (if c then E₂ (mergeSub S yS yR) else E₁ (mergeSub S yS yR))) := by
          intro yS
          have hsp : (splitPi (I := Iy) S).symm (yS, yR) = mergeSub S yS yR := rfl
          rw [hsp]
          have hprodS :
              (∏ i : S, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) (x (par i.val)) (yS i)) =
              ∑ xS : (∀ r : RS, Ix r),
                (∏ r : RS, Lroot r (x r.val) (xS r)) *
                (∏ i : S, if c then B₂ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)
                          else B₁ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) := by
            have hfib_split :
                (∏ i : S, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) (x (par i.val)) (yS i)) =
                ∏ r : RS, ∏ i : S with par i.val = r.val,
                  wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) (x (par i.val)) (yS i) := by
              rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : S => (⟨par i.val, Finset.mem_image_of_mem par i.2⟩ : RS))
                (fun _ _ => Finset.mem_univ _)]
              apply Finset.prod_congr rfl; intro r _
              apply Finset.prod_congr (by ext i; simp [Subtype.ext_iff]) (fun _ _ => rfl)
            rw [hfib_split]
            simp_rw [hw_fib _ x yS]
            rw [Fintype.prod_sum]
            apply Finset.sum_congr rfl; intro xS _
            rw [Finset.prod_mul_distrib]
            congr 1
            rw [← Finset.prod_fiberwise_of_maps_to (g := fun i : S => (⟨par i.val, Finset.mem_image_of_mem par i.2⟩ : RS))
              (fun _ _ => Finset.mem_univ _)]
            apply Finset.prod_congr rfl; intro r _
            refine Finset.prod_congr (by ext i; simp [Subtype.ext_iff]) ?_
            intro i hi
            have hpi : par i.val = r.val := congrArg Subtype.val (Finset.mem_filter.mp hi).2
            have harg : Function.update x r.val (xS r) (par i.val) =
                xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩ := by
              have hsub : (⟨par i.val, Finset.mem_image_of_mem par i.2⟩ : RS) = r := Subtype.ext hpi
              rcases r with ⟨rv, hrv⟩
              dsimp only at hpi hsub ⊢
              have haux : ∀ (r' : L) (hr' : r' ∈ RS) (heq : r' = rv),
                  Function.update x rv (xS ⟨rv, hrv⟩) r' = xS ⟨r', hr'⟩ := by
                intro r' hr' heq; subst heq; simp
              exact haux (par i.val) (Finset.mem_image_of_mem par i.2) hpi
            rw [harg]
          have hprod :
              (∏ i : K, wireOpMat (B₁ i) (B₂ i) (G₁ i) (G₂ i) (w i) (x (par i)) (mergeSub S yS yR i)) =
              (∏ i : (Finset.univ \ S : Finset K),
                wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (st₁.wire i.val) (x (par i.val)) (yR i)) *
              (∏ i : S, wireOpMat (B₁ i.val) (B₂ i.val) (G₁ i.val) (G₂ i.val) (w i.val) (x (par i.val)) (yS i)) := by
            rw [← Finset.prod_sdiff (Finset.subset_univ S)]
            congr 1
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
              rw [hw_out i.val hi]; simp only [mergeSub, hi, ↓reduceDIte]
            · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
              simp only [mergeSub, i.2, ↓reduceDIte]
          rw [hprod, hprodS, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro xS _; ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro xS _
        rw [← Finset.mul_sum]
      have hst₁_eq : st₁ = ⟨st₁.sK, st₁.sE, st₁.wire⟩ := rfl
      have hst₂_eq : st₂ = ⟨st₁.sK, !st₁.sE, st₂.wire⟩ := by
        cases st₂; dsimp only at hsK hsE; subst hsK; subst hsE; rfl
      rw [hst₁_eq, hrew st₁.sE st₁.wire hLr1 (fun _ _ => rfl),
        hst₂_eq, hrew (!st₁.sE) st₂.wire hLr2 hout]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro yR _
      apply Finset.sum_congr rfl; intro xS _
      congr 1
      cases st₁.sE
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; exact hX S hS xS yR
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; exact (hX S hS xS yR).symm
  have hgen : ∀ st₁ st₂, Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ) st₁ st₂ →
      evalForkTwoSidedState par K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₁ =
      evalForkTwoSidedState par K₁ K₂ B₁ B₂ G₁ G₂ E₁ E₂ st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hgen _ _ hpath
  simpa only [evalForkTwoSidedState, wireOpMat, Bool.false_eq_true, ↓reduceIte] using heq

/-- **Finite-State Decidability of Level-11 `TwoSidedForkOpSwap` (`twoSidedForkOpSwap_reachable_iff_reachN`):**
Reachability in `TwoSidedForkOpSwapStep par 𝒢 ℱ` is equivalent to bounded reachability in strictly
fewer than `4 * 8 ^ Fintype.card K` steps! -/
theorem twoSidedForkOpSwap_reachable_iff_reachN {K L : Type} [Fintype K] [DecidableEq K] [DecidableEq L]
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K))
    (st₁ st₂ : TwoSidedOpState K) :
    Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ) st₁ st₂ ↔
    ∃ n < 4 * 8 ^ Fintype.card K, ReachN (TwoSidedForkOpSwapStep par 𝒢 ℱ) n st₁ st₂ := by
  rw [reflTransGen_iff_exists_reachN_lt_card, card_twoSidedOpState]

end EvalForkTwoSided

end TwoSidedForkOpSwap

section ADMGTwoSidedForkOpSwap

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def patchL11 {Dom : ObsDomain V} (A : Finset V) (a : ∀ v : A, Dom.Dom v.val)
    (base : ObsAssign Dom) : ObsAssign Dom :=
  fun v => if hv : v ∈ A then a ⟨v, hv⟩ else base v

private lemma patchL11_mem {Dom : ObsDomain V} {A : Finset V} (a : ∀ v : A, Dom.Dom v.val)
    (base : ObsAssign Dom) {v : V} (hv : v ∈ A) : patchL11 A a base v = a ⟨v, hv⟩ := by
  simp [patchL11, hv]

private lemma patchL11_notMem {Dom : ObsDomain V} {A : Finset V} (a : ∀ v : A, Dom.Dom v.val)
    (base : ObsAssign Dom) {v : V} (hv : v ∉ A) : patchL11 A a base v = base v := by
  simp [patchL11, hv]

private def splitDisjL11 {Dom : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), Dom.Dom v.val) ≃
      ((∀ v : A, Dom.Dom v.val) × (∀ v : B, Dom.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v :=
    if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
    else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by funext ⟨v, hv⟩; by_cases hvA : v ∈ A <;> simp [hvA]
  right_inv p := by
    rcases p with ⟨a, b⟩; ext ⟨v, hv⟩
    · simp [hv]
    · have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv; simp [hvA]

private lemma patchL11_union {Dom : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (a : ∀ v : A, Dom.Dom v.val) (b : ∀ v : B, Dom.Dom v.val) (base : ObsAssign Dom) :
    patchL11 (A ∪ B) ((splitDisjL11 hAB).symm (a, b)) base = patchL11 A a (patchL11 B b base) := by
  funext v; simp only [patchL11, splitDisjL11, Equiv.coe_fn_symm_mk]
  by_cases hvA : v ∈ A
  · simp [hvA]
  · by_cases hvB : v ∈ B <;> simp [hvA, hvB]

private noncomputable def splitBiUnionL11 {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    (S : Finset K) (I : K → Finset V) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j)) :
    (∀ v : S.biUnion I, Dom.Dom v.val) ≃ (∀ i : S, ∀ v : I i.val, Dom.Dom v.val) where
  toFun f i v := f ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun g v :=
    let i := Classical.choose (Finset.mem_biUnion.mp v.2)
    let hi := Classical.choose_spec (Finset.mem_biUnion.mp v.2)
    g ⟨i, hi.1⟩ ⟨v.val, hi.2⟩
  left_inv f := by funext ⟨v, hv⟩; dsimp only
  right_inv g := by
    funext ⟨i, hiS⟩ ⟨v, hvI⟩; dsimp only
    generalize_proofs h1
    set j := Classical.choose h1
    have hj := Classical.choose_spec h1
    have hij : j = i := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj j hj.1 i hiS hne) hj.2 hvI
    subst hij; rfl

private noncomputable def patchBiUnionL11 {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    (S : Finset K) (I : K → Finset V) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (g : ∀ i : S, ∀ v : I i.val, Dom.Dom v.val) (base : ObsAssign Dom) : ObsAssign Dom :=
  patchL11 (S.biUnion I) ((splitBiUnionL11 S I hdisj).symm g) base

private def equivUnivPiL11 {K : Type} [Fintype K] (A : K → Type) :
    (∀ i : (Finset.univ : Finset K), A i.val) ≃ (∀ i : K, A i) where
  toFun f i := f ⟨i, Finset.mem_univ i⟩
  invFun g i := g i.val
  left_inv _ := rfl
  right_inv _ := rfl

private lemma patchBiUnionL11_mem {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    {S : Finset K} {I : K → Finset V} (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (g : ∀ i : S, ∀ v : I i.val, Dom.Dom v.val) (base : ObsAssign Dom)
    {i : K} (hiS : i ∈ S) {v : V} (hvI : v ∈ I i) :
    patchBiUnionL11 S I hdisj g base v = g ⟨i, hiS⟩ ⟨v, hvI⟩ := by
  have hvU : v ∈ S.biUnion I := Finset.mem_biUnion.mpr ⟨i, hiS, hvI⟩
  dsimp only [patchBiUnionL11, patchL11, splitBiUnionL11, Equiv.coe_fn_symm_mk]
  simp only [hvU, ↓reduceDIte]
  generalize_proofs h1
  set j := Classical.choose h1
  have hj := Classical.choose_spec h1
  have hij : j = i := by
    by_contra hne; exact Finset.disjoint_left.mp (hdisj j hj.1 i hiS hne) hj.2 hvI
  subst hij; rfl

private lemma patchBiUnionL11_notMem {K : Type} [DecidableEq K] {Dom : ObsDomain V}
    {S : Finset K} {I : K → Finset V} (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j))
    (g : ∀ i : S, ∀ v : I i.val, Dom.Dom v.val) (base : ObsAssign Dom)
    {v : V} (hv : v ∉ S.biUnion I) :
    patchBiUnionL11 S I hdisj g base v = base v := by
  dsimp only [patchBiUnionL11]; exact patchL11_notMem _ _ hv

private def equivSubL11 (Dom : ObsDomain V) {A B : Finset V} (h : A = B) :
    (∀ v : A, Dom.Dom v.val) ≃ (∀ v : B, Dom.Dom v.val) where
  toFun f v := f ⟨v.val, h ▸ v.2⟩
  invFun g v := g ⟨v.val, h.symm ▸ v.2⟩
  left_inv f := by funext ⟨v, hv⟩; rfl
  right_inv g := by funext ⟨v, hv⟩; rfl

private lemma patchL11_equivSub {Dom : ObsDomain V} {A B : Finset V} (h : A = B)
    (g : ∀ v : B, Dom.Dom v.val) (base : ObsAssign Dom) :
    patchL11 A ((equivSubL11 Dom h).symm g) base = patchL11 B g base := by
  subst h; rfl

private lemma QXY_sum_patchL11 {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) (X Y : Finset V) (obs : ObsAssign Dom) :
    M.QXY X Y obs =
      ∑ a : (∀ v : (Finset.univ \ (X ∪ Y) : Finset V), Dom.Dom v.val),
        M.Q (Finset.univ \ Y) (patchL11 (Finset.univ \ (X ∪ Y)) a obs) := by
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
    refine ⟨patchL11 (Finset.univ \ (X ∪ Y)) a obs, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      exact patchL11_notMem a obs (by simp [hv])
    · funext ⟨v, hv⟩; exact patchL11_mem a obs hv
  · intro o ho
    have ho_ag := (Finset.mem_filter.mp ho).2
    congr 1; funext v
    by_cases hv : v ∈ X ∪ Y
    · rw [patchL11_notMem _ obs (by simp [hv])]; exact ho_ag v hv
    · rw [patchL11_mem _ obs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)]

private lemma sdiff_sdiff_union_complL11 {A B : Finset V} (hAB : B ⊆ A) :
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

private lemma Q_dep_interL11 {G : SemiMarkovianGraph V U} {Dom : ObsDomain V}
    (M : CausalModel G Dom) {F D Msum : Finset V}
    (hdep : (F ∪ paSet G F) ∩ Msum ⊆ D)
    {o₁ o₂ : ObsAssign Dom} (hag : ∀ v ∈ D ∪ (Finset.univ \ Msum), o₁ v = o₂ v) :
    M.Q F o₁ = M.Q F o₂ := by
  apply Q_dep M F o₁ o₂
  intro v hv
  by_cases hvM : v ∈ Msum
  · exact hag v (Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨hv, hvM⟩)))
  · exact hag v (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvM⟩))

private lemma Q_biUnion_factorL11 {K : Type} [DecidableEq K]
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

/-- **HEADLINE THEOREM 4 — General Semi-Markovian ADMG Bipartite Fork Two-Sided Operator-Swap Rule
(`admgTwoSidedForkOpSwap_PGIdentifiable`):**
For ANY semi-Markovian ADMG `G`, ANY two-anchor factor partition `P_T = F_K ∪ (⋃_{i : K} F_B i) ∪ F_E`,
ANY bipartite fan-out `par : K → L`, ANY pairwise-disjoint marginalized partition
`P_T \ X_T = I_K ∪ (⋃_{r : L} I_x r) ∪ (⋃_{i : K} I_B i) ∪ (⋃_{i : K} I_y i) ∪ I_E`,
and ANY `TwoSidedForkOpSwapStep par 𝒢 ℱ` derivation from start to goal,
`Q(X_T, V \ P_T)` is unconditionally `PGIdentifiable`! -/
theorem admgTwoSidedForkOpSwap_PGIdentifiable {K L : Type} [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L]
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T P_T F_K F_E I_K I_E : Finset V}
    {I_x : L → Finset V} {F_B I_B I_y : K → Finset V}
    (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K))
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
    (hIK_Ix : ∀ r, Disjoint I_K (I_x r))
    (hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (hIK_Iy : ∀ i, Disjoint I_K (I_y i))
    (hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂))
    (hIx_IB : ∀ r j, Disjoint (I_x r) (I_B j))
    (hIx_Iy : ∀ r j, Disjoint (I_x r) (I_y j))
    (hIx_IE : ∀ r, Disjoint (I_x r) I_E)
    (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j))
    (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j))
    (hIB_IE : ∀ i, Disjoint (I_B i) I_E)
    (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j))
    (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K)
    (hIx_sub : ∀ r, I_x r ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i)
    (hIy_sub : ∀ i, I_y i ⊆ F_B i)
    (hIE_sub : I_E ⊆ F_E)
    (hdep_FK : (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdep_FB : ∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x (par i) ∪ I_B i ∪ I_y i)
    (hdep_FE : (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E)
    (hY_id : ∀ T ∈ 𝒢,
      PGIdentifiable G 𝒟
        ((F_K ∪ (wiresOf par T).biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B))
        (Finset.univ \ (F_K ∪ (wiresOf par T).biUnion F_B)))
    (hX_id : ∀ S ∈ ℱ,
      PGIdentifiable G 𝒟
        ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
        (Finset.univ \ (S.biUnion F_B ∪ F_E)))
    (hpath : Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  intro Dom M₁ M₂ hpos₁ hpos₂ heq obs
  set Msum : Finset V := P_T \ X_T
  set IxU : Finset V := Finset.univ.biUnion I_x
  set IBU : Finset V := Finset.univ.biUnion I_B
  set IyU : Finset V := Finset.univ.biUnion I_y
  let Tx : L → Type := fun r => ∀ v : I_x r, Dom.Dom v.val
  let Ty : K → Type := fun i => ∀ v : I_y i, Dom.Dom v.val
  let TB : K → Type := fun i => ∀ v : I_B i, Dom.Dom v.val
  let TK : Type := ∀ v : I_K, Dom.Dom v.val
  let TE : Type := ∀ v : I_E, Dom.Dom v.val
  have hIx_d : ∀ r₁ ∈ (Finset.univ : Finset L), ∀ r₂ ∈ (Finset.univ : Finset L), r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂) :=
    fun r₁ _ r₂ _ h => hIx_Ix r₁ r₂ h
  have hIB_d : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K), i ≠ j → Disjoint (I_B i) (I_B j) :=
    fun i _ j _ h => hIB_IB i j h
  have hIy_d : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K), i ≠ j → Disjoint (I_y i) (I_y j) :=
    fun i _ j _ h => hIy_Iy i j h
  have hIK_M : I_K ⊆ Msum := fun v hv => by rw [← hI_part]; simp [hv]
  have hIx_M : ∀ r, I_x r ⊆ Msum := fun r v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hv⟩))))
  have hIB_M : ∀ i, I_B i ⊆ Msum := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)))
  have hIy_M : ∀ i, I_y i ⊆ Msum := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  have hIE_M : I_E ⊆ Msum := fun v hv => by rw [← hI_part]; simp [hv]
  have hd_IK_IxU : Disjoint I_K IxU := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_biUnion.mp hv2 with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIK_Ix r) hv1 hr
  have hd_IKIx_IBU : Disjoint (I_K ∪ IxU) IBU := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
    rcases Finset.mem_union.mp hv1 with h1 | h2
    · exact Finset.disjoint_left.mp (hIK_IB j) h1 hj
    · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_IB r j) hr hj
  have hd_3_IyU : Disjoint (I_K ∪ IxU ∪ IBU) IyU := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
    rcases Finset.mem_union.mp hv1 with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.disjoint_left.mp (hIK_Iy j) h1 hj
      · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_Iy r j) hr hj
    · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIB_Iy i j) hi hj
  have hd_4_IE : Disjoint (I_K ∪ IxU ∪ IBU ∪ IyU) I_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases Finset.mem_union.mp hv1 with h123 | h4
    · rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.disjoint_left.mp hIK_IE h1 hv2
        · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_IE r) hr hv2
      · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIB_IE i) hi hv2
    · rcases Finset.mem_biUnion.mp h4 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIy_IE i) hi hv2
  let patchX (x : ∀ r : L, Tx r) (o : ObsAssign Dom) : ObsAssign Dom :=
    patchBiUnionL11 Finset.univ I_x hIx_d (fun r => x r.val) o
  let patchY (y : ∀ i : K, Ty i) (o : ObsAssign Dom) : ObsAssign Dom :=
    patchBiUnionL11 Finset.univ I_y hIy_d (fun i => y i.val) o
  let K_fn (M' : CausalModel G Dom) (x : ∀ r : L, Tx r) : ℝ :=
    ∑ ak : TK, M'.Q F_K (patchL11 I_K ak (patchX x obs))
  let B_fn (M' : CausalModel G Dom) (i : K) (xi : Tx (par i)) (yi : Ty i) : ℝ :=
    ∑ bi : TB i, M'.Q (F_B i) (patchL11 (I_x (par i)) xi (patchL11 (I_B i) bi (patchL11 (I_y i) yi obs)))
  let E_fn (M' : CausalModel G Dom) (y : ∀ i : K, Ty i) : ℝ :=
    ∑ ae : TE, M'.Q F_E (patchL11 I_E ae (patchY y obs))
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
      Q_biUnion_factorL11 M' Finset.univ F_B (fun i _ j _ h => hFB_FB i j h) (fun i _ j _ h => hlFB_FB i j h)]
  have hQ_Y : ∀ (M' : CausalModel G Dom) (W : Finset K) (o : ObsAssign Dom),
      M'.Q (F_K ∪ W.biUnion F_B) o = M'.Q F_K o * (∏ i ∈ W, M'.Q (F_B i) o) := by
    intro M' W o
    have hdisj : Disjoint F_K (W.biUnion F_B) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_biUnion.mp hv2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) hv1 hi
    have hlat : NoCrossLatent G F_K (W.biUnion F_B) := by
      rintro u ⟨h1, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩; exact hlFK_FB i u ⟨h1, w, hi, huw⟩
    rw [M'.Q_union_of_no_cross_confounder hdisj hlat,
      Q_biUnion_factorL11 M' W F_B (fun i _ j _ h => hFB_FB i j h) (fun i _ j _ h => hlFB_FB i j h)]
  have hQ_X : ∀ (M' : CausalModel G Dom) (S : Finset K) (o : ObsAssign Dom),
      M'.Q (S.biUnion F_B ∪ F_E) o = (∏ i ∈ S, M'.Q (F_B i) o) * M'.Q F_E o := by
    intro M' S o
    have hdisj : Disjoint (S.biUnion F_B) F_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rcases Finset.mem_biUnion.mp hv1 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi hv2
    have hlat : NoCrossLatent G (S.biUnion F_B) F_E := by
      rintro u ⟨⟨a, ha, hua⟩, w, hw, huw⟩
      rcases Finset.mem_biUnion.mp ha with ⟨i, _, hi⟩; exact hlFB_FE i u ⟨⟨a, hi, hua⟩, w, hw, huw⟩
    rw [M'.Q_union_of_no_cross_confounder hdisj hlat,
      Q_biUnion_factorL11 M' S F_B (fun i _ j _ h => hFB_FB i j h) (fun i _ j _ h => hlFB_FB i j h)]
  -- Step 1: Target QXY as bipartite fork tensor contraction
  have hTarget_eq : ∀ (M' : CausalModel G Dom),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ x : (∀ r : L, Tx r), ∑ y : (∀ i : K, Ty i),
        K_fn M' x * (∏ i : K, B_fn M' i (x (par i)) (y i)) * E_fn M' y := by
    intro M'
    rw [QXY_sum_patchL11]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_K ∪ IxU ∪ IBU ∪ IyU ∪ I_E := by
      rw [hI_part]; dsimp only [Msum]; ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
      constructor
      · intro h; exact ⟨by by_contra hn; exact h (Or.inr hn), fun hx => h (Or.inl hx)⟩
      · rintro ⟨hp, hx⟩ (h1 | h2); exact hx h1; exact h2 hp
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    rw [hset2, ← Equiv.sum_comp (equivSubL11 Dom hset1).symm,
      ← Equiv.sum_comp (splitDisjL11 hd_4_IE).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL11 hd_3_IyU).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL11 hd_IKIx_IBU).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjL11 hd_IK_IxU).symm, Fintype.sum_prod_type]
    have h_inner : ∀ (ak : TK) (xU : ∀ v : IxU, Dom.Dom v.val) (bU : ∀ v : IBU, Dom.Dom v.val)
        (yU : ∀ v : IyU, Dom.Dom v.val) (ae : TE),
        let oFull := patchL11 I_K ak (patchL11 IxU xU (patchL11 IBU bU (patchL11 IyU yU (patchL11 I_E ae obs))))
        M'.Q P_T oFull =
          M'.Q F_K (patchL11 I_K ak (patchX (fun r => splitBiUnionL11 Finset.univ I_x hIx_d xU ⟨r, Finset.mem_univ r⟩) obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL11 (I_x (par i)) (splitBiUnionL11 Finset.univ I_x hIx_d xU ⟨par i, Finset.mem_univ _⟩)
            (patchL11 (I_B i) (splitBiUnionL11 Finset.univ I_B hIB_d bU ⟨i, Finset.mem_univ i⟩)
              (patchL11 (I_y i) (splitBiUnionL11 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs)))) *
          M'.Q F_E (patchL11 I_E ae (patchY (fun i => splitBiUnionL11 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs)) := by
      intro ak xU bU yU ae oFull
      rw [hQ_PT]
      have hK_e : M'.Q F_K oFull = M'.Q F_K (patchL11 I_K ak
          (patchX (fun r => splitBiUnionL11 Finset.univ I_x hIx_d xU ⟨r, Finset.mem_univ r⟩) obs)) := by
        apply Q_dep_interL11 M' hdep_FK; intro v hv
        rcases Finset.mem_union.mp hv with hvK | hvOut
        · rcases Finset.mem_union.mp hvK with hvIK | hvIxU
          · simp [oFull, patchL11, hvIK]
          · have hvNotIK : v ∉ I_K := Finset.disjoint_right.mp hd_IK_IxU hvIxU
            rcases Finset.mem_biUnion.mp hvIxU with ⟨r, _, hvr⟩
            simp only [oFull, patchL11, hvNotIK, ↓reduceDIte, hvIxU, patchX]
            rw [patchBiUnionL11_mem hIx_d _ obs (Finset.mem_univ r) hvr]; rfl
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
          have h2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
          have h3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIB_M i hi)
          have h4 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hvNotM (hIy_M i hi)
          have h5 : v ∉ I_E := fun h => hvNotM (hIE_M h)
          simp [oFull, patchX, patchBiUnionL11_notMem hIx_d _ obs h2, patchL11, h1, h2, h3, h4, h5]
      have hB_e : ∀ i : K, M'.Q (F_B i) oFull =
          M'.Q (F_B i) (patchL11 (I_x (par i)) (splitBiUnionL11 Finset.univ I_x hIx_d xU ⟨par i, Finset.mem_univ _⟩)
            (patchL11 (I_B i) (splitBiUnionL11 Finset.univ I_B hIB_d bU ⟨i, Finset.mem_univ i⟩)
              (patchL11 (I_y i) (splitBiUnionL11 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs))) := by
        intro i; apply Q_dep_interL11 M' (hdep_FB i); intro v hv
        rcases Finset.mem_union.mp hv with hvB | hvOut
        · rcases Finset.mem_union.mp hvB with hvxB | hvy
          · rcases Finset.mem_union.mp hvxB with hvx | hvb
            · have hv1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Ix (par i)) hvx
              have hv2 : v ∈ IxU := Finset.mem_biUnion.mpr ⟨par i, Finset.mem_univ _, hvx⟩
              simp [oFull, patchL11, hv1, hv2, hvx, splitBiUnionL11]
            · have hv1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_IB i) hvb
              have hv2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_IB r i) hr hvb
              have hv3 : v ∈ IBU := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvb⟩
              have hvx : v ∉ I_x (par i) := Finset.disjoint_right.mp (hIx_IB (par i) i) hvb
              simp [oFull, patchL11, hv1, hv2, hv3, hvx, hvb, splitBiUnionL11]
          · have hv1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Iy i) hvy
            have hv2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_Iy r i) hr hvy
            have hv3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy j i) hj hvy
            have hv4 : v ∈ IyU := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvy⟩
            have hvx : v ∉ I_x (par i) := Finset.disjoint_right.mp (hIx_Iy (par i) i) hvy
            have hvb : v ∉ I_B i := Finset.disjoint_right.mp (hIB_Iy i i) hvy
            simp [oFull, patchL11, hv1, hv2, hv3, hv4, hvx, hvb, hvy, splitBiUnionL11]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
          have h2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
          have h3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
          have h4 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
          have h5 : v ∉ I_E := fun h => hvNotM (hIE_M h)
          have h6 : v ∉ I_x (par i) := fun h => hvNotM (hIx_M (par i) h)
          have h7 : v ∉ I_B i := fun h => hvNotM (hIB_M i h)
          have h8 : v ∉ I_y i := fun h => hvNotM (hIy_M i h)
          simp [oFull, patchL11, h1, h2, h3, h4, h5, h6, h7, h8]
      have hE_e : M'.Q F_E oFull = M'.Q F_E (patchL11 I_E ae
          (patchY (fun i => splitBiUnionL11 Finset.univ I_y hIy_d yU ⟨i, Finset.mem_univ i⟩) obs)) := by
        apply Q_dep_interL11 M' hdep_FE; intro v hv
        rcases Finset.mem_union.mp hv with hvE | hvOut
        · rcases Finset.mem_union.mp hvE with hvIyU | hvIE
          · have h1 : v ∉ I_K := fun h => Finset.disjoint_left.mp hd_3_IyU (Finset.mem_union_left _ (Finset.mem_union_left _ h)) hvIyU
            have h2 : v ∉ IxU := fun h => Finset.disjoint_left.mp hd_3_IyU (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hvIyU
            have h3 : v ∉ IBU := fun h => Finset.disjoint_left.mp hd_3_IyU (Finset.mem_union_right _ h) hvIyU
            have h5 : v ∉ I_E := Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_right _ hvIyU)
            rcases Finset.mem_biUnion.mp hvIyU with ⟨i, _, hvi⟩
            simp only [oFull, patchL11, h1, h2, h3, h5, ↓reduceDIte, hvIyU, patchY]
            rw [patchBiUnionL11_mem hIy_d _ obs (Finset.mem_univ i) hvi]; rfl
          · have h1 : v ∉ I_K := Finset.disjoint_right.mp hIK_IE hvIE
            have h2 : v ∉ IxU := fun h => Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))) hvIE
            have h3 : v ∉ IBU := fun h => Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_left _ (Finset.mem_union_right _ h)) hvIE
            have h4 : v ∉ IyU := fun h => Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_right _ h) hvIE
            simp [oFull, patchL11, h1, h2, h3, h4, hvIE]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
          have h2 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
          have h3 : v ∉ IBU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
          have h4 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
          have h5 : v ∉ I_E := fun h => hvNotM (hIE_M h)
          simp [oFull, patchY, patchBiUnionL11_notMem hIy_d _ obs h4, patchL11, h1, h2, h3, h4, h5]
      rw [hK_e, hE_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    have hrew_sum :
        (∑ ak : TK, ∑ xU : (∀ v : IxU, Dom.Dom v.val), ∑ bU : (∀ v : IBU, Dom.Dom v.val),
          ∑ yU : (∀ v : IyU, Dom.Dom v.val), ∑ ae : TE,
            M'.Q P_T (patchL11 (Finset.univ \ (X_T ∪ (Finset.univ \ P_T)))
              ((equivSubL11 Dom hset1).symm
                ((splitDisjL11 hd_4_IE).symm
                  ((splitDisjL11 hd_3_IyU).symm
                    ((splitDisjL11 hd_IKIx_IBU).symm
                      ((splitDisjL11 hd_IK_IxU).symm (ak, xU), bU), yU), ae))) obs)) =
        ∑ ak : TK, ∑ x : (∀ r : L, Tx r), ∑ b : (∀ i : K, TB i), ∑ y : (∀ i : K, Ty i), ∑ ae : TE,
          M'.Q F_K (patchL11 I_K ak (patchX x obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL11 (I_x (par i)) (x (par i)) (patchL11 (I_B i) (b i) (patchL11 (I_y i) (y i) obs)))) *
          M'.Q F_E (patchL11 I_E ae (patchY y obs)) := by
      apply Finset.sum_congr rfl; intro ak _
      rw [← Equiv.sum_comp (splitBiUnionL11 Finset.univ I_x hIx_d).symm,
        ← Equiv.sum_comp (equivUnivPiL11 Tx).symm]
      apply Finset.sum_congr rfl; intro x _
      rw [← Equiv.sum_comp (splitBiUnionL11 Finset.univ I_B hIB_d).symm,
        ← Equiv.sum_comp (equivUnivPiL11 TB).symm]
      apply Finset.sum_congr rfl; intro b _
      rw [← Equiv.sum_comp (splitBiUnionL11 Finset.univ I_y hIy_d).symm,
        ← Equiv.sum_comp (equivUnivPiL11 Ty).symm]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro ae _
      rw [patchL11_equivSub hset1, patchL11_union hd_4_IE, patchL11_union hd_3_IyU,
        patchL11_union hd_IKIx_IBU, patchL11_union hd_IK_IxU]
      rw [h_inner]
      simp only [Equiv.apply_symm_apply, equivUnivPiL11, Equiv.coe_fn_symm_mk]
    rw [hrew_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    trans (∑ y : (∀ i : K, Ty i), ∑ ak : TK, ∑ b : (∀ i : K, TB i), ∑ ae : TE,
        M'.Q F_K (patchL11 I_K ak (patchX x obs)) *
        (∏ i : K, M'.Q (F_B i) (patchL11 (I_x (par i)) (x (par i)) (patchL11 (I_B i) (b i) (patchL11 (I_y i) (y i) obs)))) *
        M'.Q F_E (patchL11 I_E ae (patchY y obs)))
    · trans (∑ b : (∀ i : K, TB i), ∑ ak : TK, ∑ y : (∀ i : K, Ty i), ∑ ae : TE,
          M'.Q F_K (patchL11 I_K ak (patchX x obs)) *
          (∏ i : K, M'.Q (F_B i) (patchL11 (I_x (par i)) (x (par i)) (patchL11 (I_B i) (b i) (patchL11 (I_y i) (y i) obs)))) *
          M'.Q F_E (patchL11 I_E ae (patchY y obs)))
      · rw [Finset.sum_comm]
      · trans (∑ b : (∀ i : K, TB i), ∑ y : (∀ i : K, Ty i), ∑ ak : TK, ∑ ae : TE,
            M'.Q F_K (patchL11 I_K ak (patchX x obs)) *
            (∏ i : K, M'.Q (F_B i) (patchL11 (I_x (par i)) (x (par i)) (patchL11 (I_B i) (b i) (patchL11 (I_y i) (y i) obs)))) *
            M'.Q F_E (patchL11 I_E ae (patchY y obs)))
        · apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _; rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl; intro y _
      dsimp only [K_fn, B_fn, E_fn]
      rw [Fintype.prod_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ak _
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ae _
      rw [Finset.mul_sum, Finset.sum_mul]
  -- Step 2: Left premises hY_eq
  have hY_eq : ∀ T ∈ 𝒢, ∀ (xR : ∀ r : (Finset.univ \ T : Finset L), Tx r) (yT : ∀ i : wiresOf par T, Ty i),
      ∑ xT : (∀ r : T, Tx r),
        K_fn M₁ (mergeSub T xT xR) * (∏ i : wiresOf par T, B_fn M₁ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)) =
      ∑ xT : (∀ r : T, Tx r),
        K_fn M₂ (mergeSub T xT xR) * (∏ i : wiresOf par T, B_fn M₂ i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)) := by
    intro T hT xR yT
    let W : Finset K := wiresOf par T
    have hY_sem := hY_id T hT Dom M₁ M₂ hpos₁ hpos₂ heq
    have hR_x : ∀ r₁ ∈ (Finset.univ \ T : Finset L), ∀ r₂ ∈ (Finset.univ \ T : Finset L), r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂) :=
      fun r₁ _ r₂ _ h => hIx_Ix r₁ r₂ h
    have hW_y : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (I_y i) (I_y j) := fun i _ j _ h => hIy_Iy i j h
    have hT_x : ∀ r₁ ∈ T, ∀ r₂ ∈ T, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂) := fun r₁ _ r₂ _ h => hIx_Ix r₁ r₂ h
    have hW_B : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (I_B i) (I_B j) := fun i _ j _ h => hIB_IB i j h
    let o0 : ObsAssign Dom := patchBiUnionL11 (Finset.univ \ T) I_x hR_x xR (patchBiUnionL11 W I_y hW_y yT obs)
    have hY_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((F_K ∪ W.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ W.biUnion I_B))
          (Finset.univ \ (F_K ∪ W.biUnion F_B)) o0 =
        ∑ xT : (∀ r : T, Tx r),
          K_fn M' (mergeSub T xT xR) * (∏ i : W, B_fn M' i.val (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩) (yT i)) := by
      intro M'
      rw [QXY_sum_patchL11]
      have hI_sub_Y : I_K ∪ T.biUnion I_x ∪ W.biUnion I_B ⊆ F_K ∪ W.biUnion F_B :=
        Finset.union_subset
          (Finset.union_subset (hIK_sub.trans Finset.subset_union_left)
            ((Finset.biUnion_subset.mpr fun r _ => hIx_sub r).trans Finset.subset_union_left))
          (Finset.biUnion_subset.mpr fun i hi => (hIB_sub i).trans ((Finset.subset_biUnion_of_mem F_B hi).trans Finset.subset_union_right))
      have hset1 : Finset.univ \ (((F_K ∪ W.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ W.biUnion I_B)) ∪
          (Finset.univ \ (F_K ∪ W.biUnion F_B))) = I_K ∪ T.biUnion I_x ∪ W.biUnion I_B :=
        sdiff_sdiff_union_complL11 hI_sub_Y
      have hset2 : Finset.univ \ (Finset.univ \ (F_K ∪ W.biUnion F_B)) = F_K ∪ W.biUnion F_B := by ext v; simp
      have hd1 : Disjoint I_K (T.biUnion I_x) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIK_Ix r) hv1 hr
      have hd2 : Disjoint (I_K ∪ T.biUnion I_x) (W.biUnion I_B) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
        rcases Finset.mem_union.mp hv1 with h1 | h2
        · exact Finset.disjoint_left.mp (hIK_IB j) h1 hj
        · rcases Finset.mem_biUnion.mp h2 with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_IB r j) hr hj
      rw [hset2, ← Equiv.sum_comp (equivSubL11 Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjL11 hd2).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitDisjL11 hd1).symm, Fintype.sum_prod_type]
      have hinner : ∀ (ak : TK) (xT : ∀ r : T, Tx r) (bW : ∀ i : W, TB i.val),
          let oP := patchL11 I_K ak (patchBiUnionL11 T I_x hT_x xT (patchBiUnionL11 W I_B hW_B bW o0))
          M'.Q (F_K ∪ W.biUnion F_B) oP =
            M'.Q F_K (patchL11 I_K ak (patchX (mergeSub T xT xR) obs)) *
            (∏ i : W, M'.Q (F_B i.val) (patchL11 (I_x (par i.val)) (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩)
              (patchL11 (I_B i.val) (bW i) (patchL11 (I_y i.val) (yT i) obs)))) := by
        intro ak xT bW oP
        rw [hQ_Y, ← Finset.prod_coe_sort]
        have hKe : M'.Q F_K oP = M'.Q F_K (patchL11 I_K ak (patchX (mergeSub T xT xR) obs)) := by
          apply Q_dep_interL11 M' hdep_FK; intro v hv
          rcases Finset.mem_union.mp hv with hvK | hvOut
          · rcases Finset.mem_union.mp hvK with hvIK | hvIxU
            · simp [oP, patchL11, hvIK]
            · have hvNotIK : v ∉ I_K := Finset.disjoint_right.mp hd_IK_IxU hvIxU
              rcases Finset.mem_biUnion.mp hvIxU with ⟨r, _, hvr⟩
              simp only [oP, patchL11, hvNotIK, ↓reduceDIte, patchX]
              rw [patchBiUnionL11_mem hIx_d _ obs (Finset.mem_univ r) hvr]
              by_cases hrT : r ∈ T
              · rw [patchBiUnionL11_mem hT_x xT _ hrT hvr]; simp [mergeSub, hrT]
              · have hnotTx : v ∉ T.biUnion I_x := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨r', hr'T, hvr'⟩
                  exact hrT ((by_contra fun hne => Finset.disjoint_left.mp (hIx_Ix r r' hne) hvr hvr') ▸ hr'T)
                have hnotWB : v ∉ W.biUnion I_B := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩; exact Finset.disjoint_left.mp (hIx_IB r j) hvr hvj
                rw [patchBiUnionL11_notMem hT_x xT _ hnotTx, patchBiUnionL11_notMem hW_B bW _ hnotWB]
                dsimp only [o0]
                rw [patchBiUnionL11_mem hR_x xR _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrT⟩) hvr]
                simp [mergeSub, hrT]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
            have h2 : v ∉ T.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            have h3 : v ∉ W.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h4 : v ∉ (Finset.univ \ T).biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            have h5 : v ∉ W.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h6 : v ∉ IxU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            simp only [oP, o0, patchX]
            rw [patchL11_notMem _ _ h1, patchBiUnionL11_notMem hT_x xT _ h2, patchBiUnionL11_notMem hW_B bW _ h3,
              patchBiUnionL11_notMem hR_x xR _ h4, patchBiUnionL11_notMem hW_y yT _ h5,
              patchL11_notMem _ _ h1, patchBiUnionL11_notMem hIx_d _ obs h6]
        have hBe : ∀ i : W, M'.Q (F_B i.val) oP =
            M'.Q (F_B i.val) (patchL11 (I_x (par i.val)) (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩)
              (patchL11 (I_B i.val) (bW i) (patchL11 (I_y i.val) (yT i) obs))) := by
          intro i; apply Q_dep_interL11 M' (hdep_FB i.val); intro v hv
          have hpT : par i.val ∈ T := (Finset.mem_filter.mp i.2).2
          rcases Finset.mem_union.mp hv with hvB | hvOut
          · rcases Finset.mem_union.mp hvB with hvxB | hvy
            · rcases Finset.mem_union.mp hvxB with hvx | hvb
              · have h1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Ix (par i.val)) hvx
                simp only [oP]
                rw [patchL11_notMem _ _ h1, patchBiUnionL11_mem hT_x xT _ hpT hvx, patchL11_mem _ _ hvx]
              · have h1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_IB i.val) hvb
                have h2 : v ∉ T.biUnion I_x := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_IB r i.val) hr hvb
                have hvx : v ∉ I_x (par i.val) := Finset.disjoint_right.mp (hIx_IB (par i.val) i.val) hvb
                simp only [oP]
                rw [patchL11_notMem _ _ h1, patchBiUnionL11_notMem hT_x xT _ h2,
                  patchBiUnionL11_mem hW_B bW _ i.2 hvb, patchL11_notMem _ _ hvx, patchL11_mem _ _ hvb]
            · have h1 : v ∉ I_K := Finset.disjoint_right.mp (hIK_Iy i.val) hvy
              have h2 : v ∉ T.biUnion I_x := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_Iy r i.val) hr hvy
              have h3 : v ∉ W.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy j i.val) hj hvy
              have h4 : v ∉ (Finset.univ \ T).biUnion I_x := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact Finset.disjoint_left.mp (hIx_Iy r i.val) hr hvy
              have hvx : v ∉ I_x (par i.val) := Finset.disjoint_right.mp (hIx_Iy (par i.val) i.val) hvy
              have hvb : v ∉ I_B i.val := Finset.disjoint_right.mp (hIB_Iy i.val i.val) hvy
              simp only [oP, o0]
              rw [patchL11_notMem _ _ h1, patchBiUnionL11_notMem hT_x xT _ h2, patchBiUnionL11_notMem hW_B bW _ h3,
                patchBiUnionL11_notMem hR_x xR _ h4, patchBiUnionL11_mem hW_y yT _ i.2 hvy,
                patchL11_notMem _ _ hvx, patchL11_notMem _ _ hvb, patchL11_mem _ _ hvy]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ I_K := fun h => hvNotM (hIK_M h)
            have h2 : v ∉ T.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            have h3 : v ∉ W.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h4 : v ∉ (Finset.univ \ T).biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            have h5 : v ∉ W.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have hvx : v ∉ I_x (par i.val) := fun h => hvNotM (hIx_M (par i.val) h)
            have hvb : v ∉ I_B i.val := fun h => hvNotM (hIB_M i.val h)
            have hvy : v ∉ I_y i.val := fun h => hvNotM (hIy_M i.val h)
            simp only [oP, o0]
            rw [patchL11_notMem _ _ h1, patchBiUnionL11_notMem hT_x xT _ h2, patchBiUnionL11_notMem hW_B bW _ h3,
              patchBiUnionL11_notMem hR_x xR _ h4, patchBiUnionL11_notMem hW_y yT _ h5,
              patchL11_notMem _ _ hvx, patchL11_notMem _ _ hvb, patchL11_notMem _ _ hvy]
        rw [hKe]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hBe i
      have hsum_eq :
          (∑ ak : TK, ∑ xU : (∀ v : T.biUnion I_x, Dom.Dom v.val), ∑ bU : (∀ v : W.biUnion I_B, Dom.Dom v.val),
            M'.Q (F_K ∪ W.biUnion F_B) (patchL11 (Finset.univ \ (((F_K ∪ W.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ W.biUnion I_B)) ∪ (Finset.univ \ (F_K ∪ W.biUnion F_B))))
              ((equivSubL11 Dom hset1).symm ((splitDisjL11 hd2).symm ((splitDisjL11 hd1).symm (ak, xU), bU))) o0)) =
          ∑ ak : TK, ∑ xT : (∀ r : T, Tx r), ∑ bW : (∀ i : W, TB i.val),
            M'.Q F_K (patchL11 I_K ak (patchX (mergeSub T xT xR) obs)) *
            (∏ i : W, M'.Q (F_B i.val) (patchL11 (I_x (par i.val)) (xT ⟨par i.val, (Finset.mem_filter.mp i.2).2⟩)
              (patchL11 (I_B i.val) (bW i) (patchL11 (I_y i.val) (yT i) obs)))) := by
        apply Finset.sum_congr rfl; intro ak _
        rw [← Equiv.sum_comp (splitBiUnionL11 T I_x hT_x).symm]
        apply Finset.sum_congr rfl; intro xT _
        rw [← Equiv.sum_comp (splitBiUnionL11 W I_B hW_B).symm]
        apply Finset.sum_congr rfl; intro bW _
        rw [patchL11_equivSub hset1, patchL11_union hd2, patchL11_union hd1]
        exact hinner ak xT bW
      rw [hsum_eq, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xT _
      dsimp only [K_fn, B_fn]
      rw [Fintype.prod_sum]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hY_ev := (hY_eval M₁).symm.trans ((hY_sem o0).trans (hY_eval M₂))
    exact hY_ev
  -- Step 3: Right premises hX_eq
  have hX_eq : ∀ S ∈ ℱ, ∀ (xS : ∀ r : rootsOf par S, Tx r) (yR : ∀ i : (Finset.univ \ S : Finset K), Ty i),
      ∑ yS : (∀ i : S, Ty i),
        (∏ i : S, B_fn M₁ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) * E_fn M₁ (mergeSub S yS yR) =
      ∑ yS : (∀ i : S, Ty i),
        (∏ i : S, B_fn M₂ i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) * E_fn M₂ (mergeSub S yS yR) := by
    intro S hS xS yR
    let RS : Finset L := rootsOf par S
    have hX_sem := hX_id S hS Dom M₁ M₂ hpos₁ hpos₂ heq
    have hRS_x : ∀ r₁ ∈ RS, ∀ r₂ ∈ RS, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂) := fun r₁ _ r₂ _ h => hIx_Ix r₁ r₂ h
    have hR_y : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K), i ≠ j → Disjoint (I_y i) (I_y j) :=
      fun i _ j _ h => hIy_Iy i j h
    have hS_B : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I_B i) (I_B j) := fun i _ j _ h => hIB_IB i j h
    have hS_y : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I_y i) (I_y j) := fun i _ j _ h => hIy_Iy i j h
    let o0 : ObsAssign Dom := patchBiUnionL11 RS I_x hRS_x xS (patchBiUnionL11 (Finset.univ \ S) I_y hR_y yR obs)
    have hX_eval : ∀ (M' : CausalModel G Dom),
        M'.QXY ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
          (Finset.univ \ (S.biUnion F_B ∪ F_E)) o0 =
        ∑ yS : (∀ i : S, Ty i),
          (∏ i : S, B_fn M' i.val (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩) (yS i)) * E_fn M' (mergeSub S yS yR) := by
      intro M'
      rw [QXY_sum_patchL11]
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
        sdiff_sdiff_union_complL11 hI_sub_X
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F_B ∪ F_E)) = S.biUnion F_B ∪ F_E := by ext v; simp
      have hd1 : Disjoint (S.biUnion I_B) (S.biUnion I_y) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_biUnion.mp hv1 with ⟨i, _, hi⟩
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, _, hj⟩
        exact Finset.disjoint_left.mp (hIB_Iy i j) hi hj
      have hd2 : Disjoint (S.biUnion I_B ∪ S.biUnion I_y) I_E := Finset.disjoint_left.mpr fun v hv1 hv2 => by
        rcases Finset.mem_union.mp hv1 with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIB_IE i) hi hv2
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hIy_IE i) hi hv2
      rw [hset2, ← Equiv.sum_comp (equivSubL11 Dom hset1).symm,
        ← Equiv.sum_comp (splitDisjL11 hd2).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitDisjL11 hd1).symm, Fintype.sum_prod_type]
      have hinner : ∀ (bS : ∀ i : S, TB i.val) (yS : ∀ i : S, Ty i) (ae : TE),
          let oP := patchBiUnionL11 S I_B hS_B bS (patchBiUnionL11 S I_y hS_y yS (patchL11 I_E ae o0))
          M'.Q (S.biUnion F_B ∪ F_E) oP =
            (∏ i : S, M'.Q (F_B i.val) (patchL11 (I_x (par i.val)) (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩)
              (patchL11 (I_B i.val) (bS i) (patchL11 (I_y i.val) (yS i) obs)))) *
            M'.Q F_E (patchL11 I_E ae (patchY (mergeSub S yS yR) obs)) := by
        intro bS yS ae oP
        rw [hQ_X, ← Finset.prod_coe_sort]
        have hBe : ∀ i : S, M'.Q (F_B i.val) oP =
            M'.Q (F_B i.val) (patchL11 (I_x (par i.val)) (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩)
              (patchL11 (I_B i.val) (bS i) (patchL11 (I_y i.val) (yS i) obs))) := by
          intro i; apply Q_dep_interL11 M' (hdep_FB i.val); intro v hv
          rcases Finset.mem_union.mp hv with hvB | hvOut
          · rcases Finset.mem_union.mp hvB with hvxB | hvy
            · rcases Finset.mem_union.mp hvxB with hvx | hvb
              · have h1 : v ∉ S.biUnion I_B := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_IB (par i.val) j) hvx hj
                have h2 : v ∉ S.biUnion I_y := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_Iy (par i.val) j) hvx hj
                have h3 : v ∉ I_E := Finset.disjoint_left.mp (hIx_IE (par i.val)) hvx
                simp only [oP, o0]
                rw [patchBiUnionL11_notMem hS_B bS _ h1, patchBiUnionL11_notMem hS_y yS _ h2,
                  patchL11_notMem _ _ h3, patchBiUnionL11_mem hRS_x xS _ (Finset.mem_image_of_mem par i.2) hvx,
                  patchL11_mem _ _ hvx]
              · have hvx : v ∉ I_x (par i.val) := Finset.disjoint_right.mp (hIx_IB (par i.val) i.val) hvb
                simp only [oP]
                rw [patchBiUnionL11_mem hS_B bS _ i.2 hvb, patchL11_notMem _ _ hvx, patchL11_mem _ _ hvb]
            · have h1 : v ∉ S.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy j i.val) hj hvy
              have hvx : v ∉ I_x (par i.val) := Finset.disjoint_right.mp (hIx_Iy (par i.val) i.val) hvy
              have hvb : v ∉ I_B i.val := Finset.disjoint_right.mp (hIB_Iy i.val i.val) hvy
              simp only [oP]
              rw [patchBiUnionL11_notMem hS_B bS _ h1, patchBiUnionL11_mem hS_y yS _ i.2 hvy,
                patchL11_notMem _ _ hvx, patchL11_notMem _ _ hvb, patchL11_mem _ _ hvy]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ S.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h2 : v ∉ S.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h3 : v ∉ I_E := fun h => hvNotM (hIE_M h)
            have h4 : v ∉ RS.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            have h5 : v ∉ (Finset.univ \ S).biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have hvx : v ∉ I_x (par i.val) := fun h => hvNotM (hIx_M (par i.val) h)
            have hvb : v ∉ I_B i.val := fun h => hvNotM (hIB_M i.val h)
            have hvy : v ∉ I_y i.val := fun h => hvNotM (hIy_M i.val h)
            simp only [oP, o0]
            rw [patchBiUnionL11_notMem hS_B bS _ h1, patchBiUnionL11_notMem hS_y yS _ h2,
              patchL11_notMem _ _ h3, patchBiUnionL11_notMem hRS_x xS _ h4, patchBiUnionL11_notMem hR_y yR _ h5,
              patchL11_notMem _ _ hvx, patchL11_notMem _ _ hvb, patchL11_notMem _ _ hvy]
        have hEe : M'.Q F_E oP = M'.Q F_E (patchL11 I_E ae (patchY (mergeSub S yS yR) obs)) := by
          apply Q_dep_interL11 M' hdep_FE; intro v hv
          rcases Finset.mem_union.mp hv with hvE | hvOut
          · rcases Finset.mem_union.mp hvE with hvIyU | hvIE
            · have h1 : v ∉ S.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
                rcases Finset.mem_biUnion.mp hvIyU with ⟨i, _, hi⟩
                exact Finset.disjoint_left.mp (hIB_Iy j i) hj hi
              have h3 : v ∉ I_E := Finset.disjoint_left.mp hd_4_IE (Finset.mem_union_right _ hvIyU)
              rcases Finset.mem_biUnion.mp hvIyU with ⟨i, _, hvi⟩
              simp only [oP, patchY]
              rw [patchBiUnionL11_notMem hS_B bS _ h1, patchL11_notMem _ _ h3,
                patchBiUnionL11_mem hIy_d _ obs (Finset.mem_univ i) hvi]
              by_cases hiS : i ∈ S
              · rw [patchBiUnionL11_mem hS_y yS _ hiS hvi]; simp [mergeSub, hiS]
              · have hnotSy : v ∉ S.biUnion I_y := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                  exact hiS ((by_contra fun hne => Finset.disjoint_left.mp (hIy_Iy i j hne) hvi hvj) ▸ hjS)
                have hnotRSx : v ∉ RS.biUnion I_x := fun h => by
                  rcases Finset.mem_biUnion.mp h with ⟨r, _, hvr⟩; exact Finset.disjoint_left.mp (hIx_Iy r i) hvr hvi
                rw [patchBiUnionL11_notMem hS_y yS _ hnotSy, patchL11_notMem _ _ h3]
                dsimp only [o0]
                rw [patchBiUnionL11_notMem hRS_x xS _ hnotRSx,
                  patchBiUnionL11_mem hR_y yR _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) hvi]
                simp [mergeSub, hiS]
            · have h1 : v ∉ S.biUnion I_B := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_IE j) hj hvIE
              have h2 : v ∉ S.biUnion I_y := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIy_IE j) hj hvIE
              simp only [oP]
              rw [patchBiUnionL11_notMem hS_B bS _ h1, patchBiUnionL11_notMem hS_y yS _ h2,
                patchL11_mem _ _ hvIE, patchL11_mem _ _ hvIE]
          · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
            have h1 : v ∉ S.biUnion I_B := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIB_M j hj)
            have h2 : v ∉ S.biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h3 : v ∉ I_E := fun h => hvNotM (hIE_M h)
            have h4 : v ∉ RS.biUnion I_x := fun h => by rcases Finset.mem_biUnion.mp h with ⟨r, _, hr⟩; exact hvNotM (hIx_M r hr)
            have h5 : v ∉ (Finset.univ \ S).biUnion I_y := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            have h6 : v ∉ IyU := fun h => by rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hIy_M j hj)
            simp only [oP, o0, patchY]
            rw [patchBiUnionL11_notMem hS_B bS _ h1, patchBiUnionL11_notMem hS_y yS _ h2,
              patchL11_notMem _ _ h3, patchBiUnionL11_notMem hRS_x xS _ h4, patchBiUnionL11_notMem hR_y yR _ h5,
              patchL11_notMem _ _ h3, patchBiUnionL11_notMem hIy_d _ obs h6]
        rw [hEe]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hBe i
      have hsum_eq :
          (∑ bU : (∀ v : S.biUnion I_B, Dom.Dom v.val), ∑ yU : (∀ v : S.biUnion I_y, Dom.Dom v.val), ∑ ae : TE,
            M'.Q (S.biUnion F_B ∪ F_E) (patchL11 (Finset.univ \ (((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) ∪ (Finset.univ \ (S.biUnion F_B ∪ F_E))))
              ((equivSubL11 Dom hset1).symm ((splitDisjL11 hd2).symm ((splitDisjL11 hd1).symm (bU, yU), ae))) o0)) =
          ∑ bS : (∀ i : S, TB i.val), ∑ yS : (∀ i : S, Ty i), ∑ ae : TE,
            (∏ i : S, M'.Q (F_B i.val) (patchL11 (I_x (par i.val)) (xS ⟨par i.val, Finset.mem_image_of_mem par i.2⟩)
              (patchL11 (I_B i.val) (bS i) (patchL11 (I_y i.val) (yS i) obs)))) *
            M'.Q F_E (patchL11 I_E ae (patchY (mergeSub S yS yR) obs)) := by
        rw [← Equiv.sum_comp (splitBiUnionL11 S I_B hS_B).symm]
        apply Finset.sum_congr rfl; intro bS _
        rw [← Equiv.sum_comp (splitBiUnionL11 S I_y hS_y).symm]
        apply Finset.sum_congr rfl; intro yS _
        apply Finset.sum_congr rfl; intro ae _
        rw [patchL11_equivSub hset1, patchL11_union hd2, patchL11_union hd1]
        exact hinner bS yS ae
      rw [hsum_eq, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro yS _
      dsimp only [B_fn, E_fn]
      rw [Fintype.prod_sum]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hX_ev := (hX_eval M₁).symm.trans ((hX_sem o0).trans (hX_eval M₂))
    exact hX_ev
  rw [hTarget_eq M₁, hTarget_eq M₂]
  exact tensorTwoSidedForkOpSwap_eq par 𝒢 ℱ (K_fn M₁) (K_fn M₂) (B_fn M₁) (B_fn M₂) (E_fn M₁) (E_fn M₂)
    hY_eq hX_eq hpath

/-- **Grand Unified Level-11 Calculus (`TNGenInvL11Derivable`):**
Extends `TNGenInvL10Derivable` (all Levels 1–10) with `tnTwoSidedForkOpSwap` (bipartite fork
two-sided wire operator swap on arbitrary semi-Markovian ADMGs)! -/
inductive TNGenInvL11Derivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | ofL10 {X P : Finset V} : TNGenInvL10Derivable G 𝒟 X P → TNGenInvL11Derivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TNGenInvL11Derivable G 𝒟 X P →
      TNGenInvL11Derivable G 𝒟 X' P
  | canon_down {X P : Finset V} : X ⊆ P → TNGenInvL11Derivable G 𝒟 X P →
      TNGenInvL11Derivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TNGenInvL11Derivable G 𝒟 X (G.ancIn P X) →
      TNGenInvL11Derivable G 𝒟 X P
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TNGenInvL11Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TNGenInvL11Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TNGenInvL11Derivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TNGenInvL11Derivable G 𝒟 X (A ∪ Mid ∪ L)
  /-- **Level-11 Bipartite Fork Two-Sided Wire Operator-Swap (`tnTwoSidedForkOpSwap`).** -/
  | tnTwoSidedForkOpSwap {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
      {X_T P_T F_K F_E I_K I_E : Finset V}
      {I_x : L → Finset V} {F_B I_B I_y : K → Finset V}
      (par : K → L) (𝒢 : Finset (Finset L)) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T → F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T →
      (∀ i, Disjoint F_K (F_B i)) → Disjoint F_K F_E →
      (∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) → (∀ i, Disjoint (F_B i) F_E) →
      (∀ i, NoCrossLatent G F_K (F_B i)) → NoCrossLatent G F_K F_E →
      (∀ i j, i ≠ j → NoCrossLatent G (F_B i) (F_B j)) → (∀ i, NoCrossLatent G (F_B i) F_E) →
      I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T →
      (∀ r, Disjoint I_K (I_x r)) → (∀ i, Disjoint I_K (I_B i)) → (∀ i, Disjoint I_K (I_y i)) →
      Disjoint I_K I_E →
      (∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (I_x r₁) (I_x r₂)) → (∀ r j, Disjoint (I_x r) (I_B j)) →
      (∀ r j, Disjoint (I_x r) (I_y j)) → (∀ r, Disjoint (I_x r) I_E) →
      (∀ i j, i ≠ j → Disjoint (I_B i) (I_B j)) → (∀ i j, Disjoint (I_B i) (I_y j)) →
      (∀ i, Disjoint (I_B i) I_E) → (∀ i j, i ≠ j → Disjoint (I_y i) (I_y j)) →
      (∀ i, Disjoint (I_y i) I_E) →
      I_K ⊆ F_K → (∀ r, I_x r ⊆ F_K) → (∀ i, I_B i ⊆ F_B i) → (∀ i, I_y i ⊆ F_B i) → I_E ⊆ F_E →
      (F_K ∪ paSet G F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x →
      (∀ i, (F_B i ∪ paSet G (F_B i)) ∩ (P_T \ X_T) ⊆ I_x (par i) ∪ I_B i ∪ I_y i) →
      (F_E ∪ paSet G F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E →
      (∀ T ∈ 𝒢, TNGenInvL11Derivable G 𝒟
        ((F_K ∪ (wiresOf par T).biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ (wiresOf par T).biUnion I_B))
        (F_K ∪ (wiresOf par T).biUnion F_B)) →
      (∀ S ∈ ℱ, TNGenInvL11Derivable G 𝒟
        ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
        (S.biUnion F_B ∪ F_E)) →
      Relation.ReflTransGen (TwoSidedForkOpSwapStep par 𝒢 ℱ)
        ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ →
      TNGenInvL11Derivable G 𝒟 X_T P_T

/-- `TNGenInvL11` identifies target `(X, Y)`. -/
def TNGenInvL11Identifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TNGenInvL11Derivable G 𝒟 X (Finset.univ \ Y)

/-- **HEADLINE THEOREM 5 — Full Soundness of `TNGenInvL11` on ALL Semi-Markovian ADMGs:** -/
theorem TNGenInvL11Derivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TNGenInvL11Derivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | ofL10 h10 => exact h10.sound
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
  | tnTwoSidedForkOpSwap par 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 _ _ hpath ihY ihX =>
    exact admgTwoSidedForkOpSwap_PGIdentifiable par 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 ihY ihX hpath

theorem TNGenInvL11Identifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TNGenInvL11Identifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have h1 := TNGenInvL11Derivable.sound h
  have hcc : Finset.univ \ (Finset.univ \ Y) = Y := by ext v; simp
  rwa [hcc] at h1

/-- Full subsumption: every `TNGenInvL10` derivation embeds directly into `TNGenInvL11` (Levels 1–10 ⊆ Level 11)! -/
theorem TNGenInvL10Derivable.toTNGenInvL11 {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X P : Finset V}
    (h : TNGenInvL10Derivable G 𝒟 X P) : TNGenInvL11Derivable G 𝒟 X P :=
  .ofL10 h

end ADMGTwoSidedForkOpSwap

/-! ### Part 3: Minimal 8-Node, 5-Premise Level-11 Witnesses (`G8_L11_conf` & `G8_L11_markov`) -/

section Level11Witnesses

/-- **8-Node Confounded ADMG Witness `G8_L11_conf`** (`0=A₀, 1=A₁, 2=A₂, 3=B₀, 4=B₁, 5=B₂, 6=B₃, 7=E`):
- Directed edges: `0→1, 0→2, 1→2, 0→3, 0→4, 1→5, 2→6, 3→7, 4→7, 5→7, 6→7` (fork `0 → {3, 4}`!)
- Bidirected clique on `{0, 1, 2}`: `u=0: 0↔1`, `u=1: 1↔2`, `u=2: 0↔2`. -/
def G8_L11_conf : SemiMarkovianGraph (Fin 8) (Fin 3) where
  dir u v :=
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
    (u = 3 ∧ v = 7) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7)
  decDir := inferInstance
  acyclic := by
    have hlt : ∀ u v : Fin 8,
        ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
         (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
         (u = 3 ∧ v = 7) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7)) → u.val < v.val := by
      intro u v h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have htr : ∀ u v : Fin 8,
        Relation.TransGen (fun u v : Fin 8 =>
          (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
          (u = 3 ∧ v = 7) ∨ (u = 4 ∧ v = 7) ∨ (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 7)) u v → u.val < v.val := by
      intro u v hp; induction hp with
      | single h => exact hlt _ _ h
      | tail _ h ih => exact lt_trans ih (hlt _ _ h)
    intro v hv; exact lt_irrefl _ (htr v v hv)
  uChild₁ u := match u with | 0 => 0 | 1 => 1 | 2 => 0
  uChild₂ u := match u with | 0 => 1 | 1 => 2 | 2 => 2
  uChild_ne u := by fin_cases u <;> decide

/-- **8-Node Purely Markovian DAG Witness `G8_L11_markov`** (`U = Empty`, ZERO confounders!): -/
def G8_L11_markov : SemiMarkovianGraph (Fin 8) Empty where
  dir := G8_L11_conf.dir
  decDir := inferInstance
  acyclic := G8_L11_conf.acyclic
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim

/-- The **5 partial-scope premises** `𝒟11` (1 LEFT + 4 RIGHT):
1. `Y({0, 1}) = P(A₂, B₀, B₁, B₂)` (`X = {2, 3, 4, 5}`, `Y = {6, 7}`)
2. `X({0}) = P(E | do(A₀, A₁, A₂, B₁, B₂, B₃))` (`X = {7}`, `Y = {0, 1, 2, 4, 5, 6}`)
3. `X({2}) = P(E | do(A₀, A₁, A₂, B₀, B₁, B₃))` (`X = {7}`, `Y = {0, 1, 2, 3, 4, 6}`)
4. `X({0, 1}) = P(E | do(A₀, A₁, A₂, B₂, B₃))` (`X = {7}`, `Y = {0, 1, 2, 5, 6}`)
5. `X({1, 3}) = P(E | do(A₀, A₁, A₂, B₀, B₂))` (`X = {7}`, `Y = {0, 1, 2, 3, 5}`). -/
def 𝒟11 : Finset (Finset (Fin 8) × Finset (Fin 8)) :=
  { ({2, 3, 4, 5}, {6, 7}),
    ({7}, {0, 1, 2, 4, 5, 6}),
    ({7}, {0, 1, 2, 3, 4, 6}),
    ({7}, {0, 1, 2, 5, 6}),
    ({7}, {0, 1, 2, 3, 5}) }

/-- Bipartite fan-out map `par11 : Fin 4 → Fin 3`: `0 ↦ 0, 1 ↦ 0, 2 ↦ 1, 3 ↦ 2` (fork on root `0`!). -/
def par11 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

/-- Left root-hypergraph `𝒢11 = {{0, 1}}` on `Fin 3` and right wire-hypergraph `ℱ11 = {{0}, {2}, {0, 1}, {1, 3}}` on `Fin 4`. -/
def 𝒢11 : Finset (Finset (Fin 3)) := {{0, 1}}
def ℱ11 : Finset (Finset (Fin 4)) := {{0}, {2}, {0, 1}, {1, 3}}

/-- **Explicit 8-Step Level-11 Derivation (`twoSidedForkOpSwapPath_L11`):**
Uses ONLY ONE generalized inverse `G₂` on wire `2`, while splitting and re-aligning fork `{0, 1}`! -/
theorem twoSidedForkOpSwapPath_L11 :
    Relation.ReflTransGen (TwoSidedForkOpSwapStep par11 𝒢11 ℱ11)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩ := by
  let st0 : TwoSidedOpState (Fin 4) := ⟨false, false, fun _ => .f0⟩
  let st1 : TwoSidedOpState (Fin 4) := ⟨true,  false, fun i => match i with | 0 => .f1 | 1 => .f1 | 2 => .f1    | 3 => .f0⟩
  let st2 : TwoSidedOpState (Fin 4) := ⟨false, false, fun i => match i with | 0 => .f0 | 1 => .f0 | 2 => .op011 | 3 => .f0⟩
  let st3 : TwoSidedOpState (Fin 4) := ⟨false, true,  fun i => match i with | 0 => .f1 | 1 => .f0 | 2 => .op011 | 3 => .f0⟩
  let st4 : TwoSidedOpState (Fin 4) := ⟨false, false, fun i => match i with | 0 => .f1 | 1 => .f0 | 2 => .op010 | 3 => .f0⟩
  let st5 : TwoSidedOpState (Fin 4) := ⟨false, true,  fun i => match i with | 0 => .f1 | 1 => .f1 | 2 => .op010 | 3 => .f1⟩
  let st6 : TwoSidedOpState (Fin 4) := ⟨false, false, fun i => match i with | 0 => .f0 | 1 => .f0 | 2 => .op010 | 3 => .f1⟩
  let st7 : TwoSidedOpState (Fin 4) := ⟨true,  false, fun i => match i with | 0 => .f1 | 1 => .f1 | 2 => .op110 | 3 => .f1⟩
  let st8 : TwoSidedOpState (Fin 4) := ⟨true,  true,  fun _ => .f1⟩
  have h1 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st0 st1 := by
    refine .swapY {0, 1} (by decide) st0 st1 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [wiresOf, par11, st0, st1]
    · fin_cases i <;> simp_all [wiresOf, par11, st0, st1] <;> exact .direct0
  have h2 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st1 st2 := by
    refine .swapY {0, 1} (by decide) st1 st2 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [wiresOf, par11, st1, st2]
    · fin_cases i <;> simp_all [wiresOf, par11, st1, st2]
      · exact .direct1
      · exact .direct1
      · exact .expand1
  have h3 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st2 st3 := by
    refine .swapX {0} (by decide) st2 st3 rfl rfl (fun i hi => ?_) (fun i hi _ => ?_) (fun i hi hnu => ?_)
    · fin_cases i <;> simp_all [st2, st3]
    · fin_cases i <;> simp_all [st2, st3]; exact .direct0
    · fin_cases i <;> simp_all [isUniqueIn, par11]
  have h4 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st3 st4 := by
    refine .swapX {2} (by decide) st3 st4 rfl rfl (fun i hi => ?_) (fun i hi _ => ?_) (fun i hi hnu => ?_)
    · fin_cases i <;> simp_all [st3, st4]
    · fin_cases i <;> simp_all [st3, st4]; exact .flip true false true (by decide)
    · fin_cases i <;> simp_all [isUniqueIn, par11]
  have h5 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st4 st5 := by
    refine .swapX {1, 3} (by decide) st4 st5 rfl rfl (fun i hi => ?_) (fun i hi _ => ?_) (fun i hi hnu => ?_)
    · fin_cases i <;> simp_all [st4, st5]
    · fin_cases i <;> simp_all [st4, st5] <;> exact .direct0
    · exfalso; fin_cases i <;> simp_all [isUniqueIn, par11]
  have h6 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st5 st6 := by
    refine .swapX {0, 1} (by decide) st5 st6 rfl rfl (fun i hi => ?_) (fun i hi hu => ?_) (fun i hi _ => ?_)
    · fin_cases i <;> simp_all [st5, st6]
    · exfalso; fin_cases i <;> simp_all [isUniqueIn, par11]
    · fin_cases i <;> simp_all [st5, st6]
  have h7 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st6 st7 := by
    refine .swapY {0, 1} (by decide) st6 st7 rfl rfl (fun i hi => ?_) (fun i hi => ?_)
    · fin_cases i <;> simp_all [wiresOf, par11, st6, st7]
    · fin_cases i <;> simp_all [wiresOf, par11, st6, st7]
      · exact .direct0
      · exact .direct0
      · exact .flip false true false (by decide)
  have h8 : TwoSidedForkOpSwapStep par11 𝒢11 ℱ11 st7 st8 := by
    refine .swapX {2} (by decide) st7 st8 rfl rfl (fun i hi => ?_) (fun i hi _ => ?_) (fun i hi hnu => ?_)
    · fin_cases i <;> simp_all [st7, st8]
    · fin_cases i <;> simp_all [st7, st8]; exact .flip false true true (by decide)
    · fin_cases i <;> simp_all [isUniqueIn, par11]
  exact Relation.ReflTransGen.head h1
    (Relation.ReflTransGen.head h2
      (Relation.ReflTransGen.head h3
        (Relation.ReflTransGen.head h4
          (Relation.ReflTransGen.head h5
            (Relation.ReflTransGen.head h6
              (Relation.ReflTransGen.head h7
                (Relation.ReflTransGen.single h8)))))))

private lemma g8_l11_uHasChild_lt3 {u : Fin 3} {v : Fin 8} (h : G8_L11_conf.uHasChild u v) :
    v = 0 ∨ v = 1 ∨ v = 2 := by
  fin_cases u <;> simp only [G8_L11_conf, SemiMarkovianGraph.uHasChild] at h <;>
    rcases h with rfl | rfl <;> simp

/-- **HEADLINE THEOREM 6 — `TNGenInvL11` Identifies `P(E)` on the 8-Node Confounded ADMG `G8_L11_conf`:** -/
theorem g8_l11_conf_TNGenInvL11Identifies :
    TNGenInvL11Identifies G8_L11_conf 𝒟11 {7} ∅ := by
  unfold TNGenInvL11Identifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 8))) = Finset.univ := by simp
  rw [hU]
  let F_K : Finset (Fin 8) := {0, 1, 2}
  let F_E : Finset (Fin 8) := {7}
  let F_B : Fin 4 → Finset (Fin 8) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5} | 3 => {6}
  let I_K : Finset (Fin 8) := ∅
  let I_E : Finset (Fin 8) := ∅
  let I_x : Fin 3 → Finset (Fin 8) := fun r => match r with | 0 => {0} | 1 => {1} | 2 => {2}
  let I_B : Fin 4 → Finset (Fin 8) := fun _ => ∅
  let I_y : Fin 4 → Finset (Fin 8) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5} | 3 => {6}
  refine TNGenInvL11Derivable.tnTwoSidedForkOpSwap (K := Fin 4) (L := Fin 3)
    (F_K := F_K) (F_E := F_E) (I_K := I_K) (I_E := I_E)
    (I_x := I_x) (F_B := F_B) (I_B := I_B) (I_y := I_y)
    par11 𝒢11 ℱ11
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [F_B])
    (fun i => by fin_cases i <;> decide)
    (fun i => by
      rintro u ⟨_, w, hw, huw⟩
      rcases g8_l11_uHasChild_lt3 huw with rfl | rfl | rfl <;>
        fin_cases i <;> simp [F_B] at hw)
    (by
      rintro u ⟨_, w, hw, huw⟩
      rcases g8_l11_uHasChild_lt3 huw with rfl | rfl | rfl <;> simp [F_E] at hw)
    (fun i j _ => by
      rintro u ⟨_, w, hw, huw⟩
      rcases g8_l11_uHasChild_lt3 huw with rfl | rfl | rfl <;>
        fin_cases j <;> simp [F_B] at hw)
    (fun i => by
      rintro u ⟨_, w, hw, huw⟩
      rcases g8_l11_uHasChild_lt3 huw with rfl | rfl | rfl <;> simp [F_E] at hw)
    (by decide)
    (fun r => by fin_cases r <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun r₁ r₂ h => by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [I_x])
    (fun r j => by fin_cases r <;> fin_cases j <;> decide)
    (fun r j => by fin_cases r <;> fin_cases j <;> decide)
    (fun r => by fin_cases r <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [I_B])
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [I_y])
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun r => by fin_cases r <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (by intro v hv; fin_cases v <;> simp_all [F_K, I_K, I_x, paSet, G8_L11_conf] <;> decide)
    (fun i => by fin_cases i <;> intro v hv <;> fin_cases v <;> simp_all [F_B, I_x, I_B, I_y, par11, paSet, G8_L11_conf])
    (by intro v hv; fin_cases v <;> simp_all [F_E, I_y, I_E, paSet, G8_L11_conf] <;> decide)
    (fun T hT => by
      simp only [𝒢11, Finset.mem_singleton] at hT; subst hT
      have h1 : ((F_K ∪ (wiresOf par11 {0, 1}).biUnion F_B) \
          (I_K ∪ ({0, 1} : Finset (Fin 3)).biUnion I_x ∪ (wiresOf par11 {0, 1}).biUnion I_B)) = {2, 3, 4, 5} := by decide
      have h2 : (F_K ∪ (wiresOf par11 {0, 1}).biUnion F_B) = Finset.univ \ {6, 7} := by decide
      rw [h1, h2]
      exact .ofL10 (.ofL9 (.input (p := ({2, 3, 4, 5}, {6, 7})) (by decide) (by decide))))
    (fun S hS => by
      simp only [ℱ11, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · have h1 : ((({0} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({0} : Finset (Fin 4)).biUnion I_B ∪ ({0} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({0} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 4, 5, 6} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 4, 5, 6})) (by decide) (by decide)))
      · have h1 : ((({2} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({2} : Finset (Fin 4)).biUnion I_B ∪ ({2} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({2} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 3, 4, 6} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 3, 4, 6})) (by decide) (by decide)))
      · have h1 : ((({0, 1} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({0, 1} : Finset (Fin 4)).biUnion I_B ∪ ({0, 1} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({0, 1} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 5, 6} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 5, 6})) (by decide) (by decide)))
      · have h1 : ((({1, 3} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({1, 3} : Finset (Fin 4)).biUnion I_B ∪ ({1, 3} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({1, 3} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 3, 5} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 3, 5})) (by decide) (by decide))))
    twoSidedForkOpSwapPath_L11

theorem g8_l11_conf_PGIdentifiable :
    PGIdentifiable G8_L11_conf 𝒟11 {7} ∅ :=
  g8_l11_conf_TNGenInvL11Identifies.sound

/-- **HEADLINE THEOREM 7 — `TNGenInvL11` Identifies `P(E)` on the 8-Node Purely Markovian DAG `G8_L11_markov`:** -/
theorem g8_l11_markov_TNGenInvL11Identifies :
    TNGenInvL11Identifies G8_L11_markov 𝒟11 {7} ∅ := by
  unfold TNGenInvL11Identifies
  have hU : (Finset.univ \ (∅ : Finset (Fin 8))) = Finset.univ := by simp
  rw [hU]
  let F_K : Finset (Fin 8) := {0, 1, 2}
  let F_E : Finset (Fin 8) := {7}
  let F_B : Fin 4 → Finset (Fin 8) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5} | 3 => {6}
  let I_K : Finset (Fin 8) := ∅
  let I_E : Finset (Fin 8) := ∅
  let I_x : Fin 3 → Finset (Fin 8) := fun r => match r with | 0 => {0} | 1 => {1} | 2 => {2}
  let I_B : Fin 4 → Finset (Fin 8) := fun _ => ∅
  let I_y : Fin 4 → Finset (Fin 8) := fun i => match i with | 0 => {3} | 1 => {4} | 2 => {5} | 3 => {6}
  refine TNGenInvL11Derivable.tnTwoSidedForkOpSwap (K := Fin 4) (L := Fin 3)
    (F_K := F_K) (F_E := F_E) (I_K := I_K) (I_E := I_E)
    (I_x := I_x) (F_B := F_B) (I_B := I_B) (I_y := I_y)
    par11 𝒢11 ℱ11
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [F_B])
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide)
    (fun r => by fin_cases r <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun r₁ r₂ h => by fin_cases r₁ <;> fin_cases r₂ <;> simp_all [I_x])
    (fun r j => by fin_cases r <;> fin_cases j <;> decide)
    (fun r j => by fin_cases r <;> fin_cases j <;> decide)
    (fun r => by fin_cases r <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [I_B])
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> decide)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [I_y])
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun r => by fin_cases r <;> decide) (fun i => by fin_cases i <;> decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (by intro v hv; fin_cases v <;> simp_all [F_K, I_K, I_x, paSet, G8_L11_markov, G8_L11_conf] <;> decide)
    (fun i => by fin_cases i <;> intro v hv <;> fin_cases v <;> simp_all [F_B, I_x, I_B, I_y, par11, paSet, G8_L11_markov, G8_L11_conf])
    (by intro v hv; fin_cases v <;> simp_all [F_E, I_y, I_E, paSet, G8_L11_markov, G8_L11_conf] <;> decide)
    (fun T hT => by
      simp only [𝒢11, Finset.mem_singleton] at hT; subst hT
      have h1 : ((F_K ∪ (wiresOf par11 {0, 1}).biUnion F_B) \
          (I_K ∪ ({0, 1} : Finset (Fin 3)).biUnion I_x ∪ (wiresOf par11 {0, 1}).biUnion I_B)) = {2, 3, 4, 5} := by decide
      have h2 : (F_K ∪ (wiresOf par11 {0, 1}).biUnion F_B) = Finset.univ \ {6, 7} := by decide
      rw [h1, h2]
      exact .ofL10 (.ofL9 (.input (p := ({2, 3, 4, 5}, {6, 7})) (by decide) (by decide))))
    (fun S hS => by
      simp only [ℱ11, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · have h1 : ((({0} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({0} : Finset (Fin 4)).biUnion I_B ∪ ({0} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({0} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 4, 5, 6} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 4, 5, 6})) (by decide) (by decide)))
      · have h1 : ((({2} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({2} : Finset (Fin 4)).biUnion I_B ∪ ({2} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({2} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 3, 4, 6} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 3, 4, 6})) (by decide) (by decide)))
      · have h1 : ((({0, 1} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({0, 1} : Finset (Fin 4)).biUnion I_B ∪ ({0, 1} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({0, 1} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 5, 6} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 5, 6})) (by decide) (by decide)))
      · have h1 : ((({1, 3} : Finset (Fin 4)).biUnion F_B ∪ F_E) \
            (({1, 3} : Finset (Fin 4)).biUnion I_B ∪ ({1, 3} : Finset (Fin 4)).biUnion I_y ∪ I_E)) = {7} := by decide
        have h2 : (({1, 3} : Finset (Fin 4)).biUnion F_B ∪ F_E) = Finset.univ \ {0, 1, 2, 3, 5} := by decide
        rw [h1, h2]; exact .ofL10 (.ofL9 (.input (p := ({7}, {0, 1, 2, 3, 5})) (by decide) (by decide))))
    twoSidedForkOpSwapPath_L11

theorem g8_l11_markov_PGIdentifiable :
    PGIdentifiable G8_L11_markov 𝒟11 {7} ∅ :=
  g8_l11_markov_TNGenInvL11Identifies.sound

end Level11Witnesses

/-! ### Part 4: Formal 11th Strict Separation (`TNGenInvL10 ⊊ TNGenInvL11`) -/

section Level11Separation

/-! #### 4A. Universal `FlipStep` Obstructions (`not_flipPath_of_int_weight` & `not_flipPath_of_barrier_inv`) -/

private lemma exists_mem_of_flipPath11 {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) (i : ι) :
    ∃ J ∈ 𝒥, i ∈ J := by
  by_contra hno; push Not at hno
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → st₁ i = false → st₂ i = false := by
    intro st₁ st₂ hp; induction hp with
    | refl => exact id
    | tail _ hstep ih =>
      intro h0; rcases hstep with ⟨J, _, hJ, _, rfl⟩
      simp [flipOn, hno J hJ, ih h0]
  exact absurd (hpres _ _ hr rfl) (by decide)

/-- **Universal 1D `ℤ`-Weight Obstruction for `FlipStep` (`not_flipPath_of_int_weight`):** -/
private lemma not_flipPath_of_int_weight {ι : Type} [Fintype ι] [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (w : ι → ℤ) (hJ : ∀ J ∈ 𝒥, ∑ i ∈ J, w i = 0) (htot : ∑ i : ι, w i ≠ 0)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  let inv (st : ι → Bool) : ℤ := ∑ i : ι, if st i then w i else 0
  have hstep : ∀ st₁ st₂, FlipStep (· ∈ 𝒥) st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hs; rcases hs with ⟨J, b, hJm, hunif, rfl⟩
    dsimp only [inv]
    have hsplit : ∀ f : ι → ℤ, ∑ i : ι, f i = (∑ i ∈ Finset.univ \ J, f i) + ∑ i ∈ J, f i := fun f => by
      rw [Finset.sum_sdiff (Finset.subset_univ J)]
    rw [hsplit, hsplit]
    have hout : (∑ i ∈ Finset.univ \ J, if st₁ i then w i else 0) =
        ∑ i ∈ Finset.univ \ J, if flipOn st₁ J i then w i else 0 := by
      apply Finset.sum_congr rfl; intro i hi
      have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
      simp [flipOn, hni]
    rw [hout]
    have hin1 : (∑ i ∈ J, if st₁ i then w i else 0) = if b then ∑ i ∈ J, w i else 0 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by simp [hunif i hi]
      · simp only [↓reduceIte]; apply Finset.sum_congr rfl; intro i hi; simp [hunif i hi]
    have hin2 : (∑ i ∈ J, if flipOn st₁ J i then w i else 0) = if !b then ∑ i ∈ J, w i else 0 := by
      cases b
      · simp only [Bool.not_false, ↓reduceIte]
        apply Finset.sum_congr rfl; intro i hi; simp [flipOn, hi, hunif i hi]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Finset.sum_eq_zero fun i hi => by simp [flipOn, hi, hunif i hi]
    rw [hin1, hin2, hJ J hJm]; cases b <;> simp
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → inv st₁ = inv st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (hstep _ _ hs)
  have heq := hpres _ _ hr
  dsimp only [inv] at heq
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero] at heq
  exact htot heq.symm

/-- **Universal Barrier Invariant for `FlipStep` (`not_flipPath_of_barrier_inv`):**
If `B` is nonempty, `iA` locks all of `B` and excludes `iE`, `iE` excludes `iA` and touches some `b ∈ B`,
and every `b ∈ B` requires `iA` or `iE`, then no `FlipStep` path exists! -/
private lemma not_flipPath_of_barrier_inv {ι : Type} [DecidableEq ι] {𝒥 : Finset (Finset ι)}
    (iA iE : ι) (B : Finset ι) (hBne : B.Nonempty)
    (hA : ∀ J ∈ 𝒥, iA ∈ J → (∀ b ∈ B, b ∈ J) ∧ iE ∉ J)
    (hE : ∀ J ∈ 𝒥, iE ∈ J → iA ∉ J ∧ ∃ b ∈ B, b ∈ J)
    (hB : ∀ b ∈ B, ∀ J ∈ 𝒥, b ∈ J → iA ∈ J ∨ iE ∈ J)
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) : False := by
  let Inv (st : ι → Bool) : Prop :=
    (st iA = false ∧ (st iE = false ∨ ∃ b ∈ B, st b = true)) ∨
    (st iE = false ∧ ∀ b ∈ B, st b = true)
  have hpres : ∀ st₁ st₂, Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) st₁ st₂ → Inv st₁ → Inv st₂ := by
    intro st₁ st₂ hp; induction hp with
    | refl => exact id
    | @tail st _ _ hstep ih =>
      intro h0; have hst := ih h0
      rcases hstep with ⟨J, c, hJ, hunif, rfl⟩
      by_cases hiA : iA ∈ J
      · rcases hA J hJ hiA with ⟨hBJ, hiEn⟩
        have hcA := hunif iA hiA
        rcases hst with ⟨hAf, hEor⟩ | ⟨hEf, hBt⟩
        · have hcf : c = false := hcA.symm.trans hAf
          have hEf' : st iE = false := hEor.resolve_right fun ⟨b, hbB, hbt⟩ =>
            absurd ((hunif b (hBJ b hbB)).symm.trans hbt) (by simp [hcf])
          right; refine ⟨by simp [flipOn, hiEn, hEf'], fun b hbB => ?_⟩
          simp [flipOn, hBJ b hbB, hunif b (hBJ b hbB), hcf]
        · obtain ⟨b₀, hb₀B⟩ := hBne
          have hct : c = true := (hunif b₀ (hBJ b₀ hb₀B)).symm.trans (hBt b₀ hb₀B)
          left; refine ⟨by simp [flipOn, hiA, hcA, hct], Or.inl (by simp [flipOn, hiEn, hEf])⟩
      · by_cases hiE : iE ∈ J
        · rcases hE J hJ hiE with ⟨_, b₀, hb₀B, hb₀J⟩
          have hcE := hunif iE hiE
          rcases hst with ⟨hAf, _⟩ | ⟨hEf, hBt⟩
          · left; refine ⟨by simp [flipOn, hiA, hAf], ?_⟩
            cases c
            · right; exact ⟨b₀, hb₀B, by simp [flipOn, hb₀J, hunif b₀ hb₀J]⟩
            · left; simp [flipOn, hiE, hcE]
          · have hcf : c = false := hcE.symm.trans hEf
            exact absurd ((hunif b₀ hb₀J).symm.trans (hBt b₀ hb₀B)) (by simp [hcf])
        · have hBn : ∀ b ∈ B, b ∉ J := fun b hbB hbJ => (hB b hbB J hJ hbJ).elim hiA hiE
          rcases hst with ⟨hAf, hEor⟩ | ⟨hEf, hBt⟩
          · left; refine ⟨by simp [flipOn, hiA, hAf], ?_⟩
            rcases hEor with hEf | ⟨b, hbB, hbt⟩
            · exact Or.inl (by simp [flipOn, hiE, hEf])
            · exact Or.inr ⟨b, hbB, by simp [flipOn, hBn b hbB, hbt]⟩
          · right; exact ⟨by simp [flipOn, hiE, hEf], fun b hbB => by simp [flipOn, hBn b hbB, hBt b hbB]⟩
  have hfin := hpres _ _ hr (Or.inl ⟨rfl, Or.inl rfl⟩)
  rcases hfin with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h

/-! #### 4B. Structural Properties of `G8_L11_conf` and Exact 28-Pair Invariant `Inv11` -/

private def g8Step (P S : Finset (Fin 8)) : Finset (Fin 8) :=
  S ∪ P.filter (fun u => ∃ v ∈ S, G8_L11_conf.dir u v)

private def g8AncIn (P X : Finset (Fin 8)) : Finset (Fin 8) :=
  g8Step P (g8Step P (g8Step P (g8Step P (X ∩ P))))

private def g8Rank : Fin 8 → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4

private lemma g8_dir_rank_lt {u v : Fin 8} (h : G8_L11_conf.dir u v) : g8Rank u < g8Rank v := by
  fin_cases u <;> fin_cases v <;> simp_all [G8_L11_conf, g8Rank]

private lemma g8_rank_le_4 (v : Fin 8) : g8Rank v ≤ 4 := by
  fin_cases v <;> decide

private lemma g8Step_sub_ancIn {P X S : Finset (Fin 8)} (hS : S ⊆ G8_L11_conf.ancIn P X) :
    g8Step P S ⊆ G8_L11_conf.ancIn P X := by
  intro u hu
  simp only [g8Step, Finset.mem_union, Finset.mem_filter] at hu
  rcases hu with huS | ⟨huP, v, hvS, huv⟩
  · exact hS huS
  · exact G8_L11_conf.ancIn_closed huP (hS hvS) huv

private lemma g8_path_mem_iter {P X : Finset (Fin 8)} {u v : Fin 8}
    (hp : Relation.ReflTransGen (G8_L11_conf.dirIn P) u v) (hv : v ∈ X ∩ P) :
    u ∈ (g8Step P)^[g8Rank v - g8Rank u] (X ∩ P) := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl => simp [hv]
  | @head a b hab hbv ih =>
    have hlt : g8Rank a < g8Rank b := g8_dir_rank_lt hab.2.2
    have hle : g8Rank b ≤ g8Rank v := by
      clear hab ih hlt a
      induction hbv using Relation.ReflTransGen.head_induction_on with
      | refl => exact le_refl _
      | @head c d hcd _ ih' => exact le_trans (le_of_lt (g8_dir_rank_lt hcd.2.2)) ih'
    have hstep1 : a ∈ g8Step P ((g8Step P)^[g8Rank v - g8Rank b] (X ∩ P)) := by
      simp only [g8Step, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨hab.1, b, ih, hab.2.2⟩
    have hmono_iter : ∀ n m S, n ≤ m → (g8Step P)^[n] S ⊆ (g8Step P)^[m] S := by
      intro n m S hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        intro x hx; simp only [g8Step, Finset.mem_union]; exact Or.inl (ihk hx)
    have h1 : g8Rank v - g8Rank b + 1 ≤ g8Rank v - g8Rank a := by omega
    have hmem' : a ∈ (g8Step P)^[g8Rank v - g8Rank b + 1] (X ∩ P) := by
      rw [Function.iterate_succ_apply']; exact hstep1
    exact hmono_iter _ _ _ h1 hmem'

private lemma g8_ancIn_eq (P X : Finset (Fin 8)) : G8_L11_conf.ancIn P X = g8AncIn P X := by
  apply Finset.Subset.antisymm
  · intro u hu
    rcases G8_L11_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
    have hmem := g8_path_mem_iter hp hv
    have hle : g8Rank v - g8Rank u ≤ 4 := by have := g8_rank_le_4 v; omega
    have hmono_iter : ∀ n m S, n ≤ m → (g8Step P)^[n] S ⊆ (g8Step P)^[m] S := by
      intro n m S hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      clear hnm
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        intro x hx; simp only [g8Step, Finset.mem_union]; exact Or.inl (ihk hx)
    simpa [g8AncIn] using hmono_iter _ 4 _ hle hmem
  · exact g8Step_sub_ancIn (g8Step_sub_ancIn (g8Step_sub_ancIn (g8Step_sub_ancIn (G8_L11_conf.inter_subset_ancIn P X))))

private lemma g8_ancIn_empty (P : Finset (Fin 8)) : G8_L11_conf.ancIn P ∅ = ∅ := by
  rw [g8_ancIn_eq]; simp [g8AncIn, g8Step]

private lemma mem_paSet8_of_dir {S : Finset (Fin 8)} {u w : Fin 8} (hw : w ∈ S) (h : G8_L11_conf.dir u w) :
    u ∈ paSet G8_L11_conf S := by
  simp only [paSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, h⟩

private lemma mem_openIdx8_iff {X P B : Finset (Fin 8)} {v : Fin 8} :
    v ∈ openIdx G8_L11_conf X P B ↔ v ∈ B ∧ (v ∈ X ∨ ∃ w ∈ P \ B, G8_L11_conf.dir v w) := by
  simp [openIdx, paSet]

private lemma openIdx8_sub_self (X P B : Finset (Fin 8)) :
    openIdx G8_L11_conf X P B ⊆ B := fun _ hv => (mem_openIdx8_iff.mp hv).1

private lemma g8_noCrossLatent_A {A B : Finset (Fin 8)} (h : NoCrossLatent G8_L11_conf A B) :
    (∀ a ∈ A, a = 0 ∨ a = 1 ∨ a = 2 → ∀ b ∈ B, b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 2) := by
  intro a ha ha3 b hb
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rcases ha3 with rfl | rfl | rfl
    · exact h 0 ⟨⟨0, ha, Or.inl rfl⟩, 0, hb, Or.inl rfl⟩
    · exact h 0 ⟨⟨1, ha, Or.inr rfl⟩, 0, hb, Or.inl rfl⟩
    · exact h 2 ⟨⟨2, ha, Or.inr rfl⟩, 0, hb, Or.inl rfl⟩
  · rintro rfl; rcases ha3 with rfl | rfl | rfl
    · exact h 0 ⟨⟨0, ha, Or.inl rfl⟩, 1, hb, Or.inr rfl⟩
    · exact h 0 ⟨⟨1, ha, Or.inr rfl⟩, 1, hb, Or.inr rfl⟩
    · exact h 1 ⟨⟨2, ha, Or.inr rfl⟩, 1, hb, Or.inl rfl⟩
  · rintro rfl; rcases ha3 with rfl | rfl | rfl
    · exact h 2 ⟨⟨0, ha, Or.inl rfl⟩, 2, hb, Or.inr rfl⟩
    · exact h 1 ⟨⟨1, ha, Or.inl rfl⟩, 2, hb, Or.inr rfl⟩
    · exact h 1 ⟨⟨2, ha, Or.inr rfl⟩, 2, hb, Or.inr rfl⟩

private lemma g8_dir_from_0 {w : Fin 8} (h : G8_L11_conf.dir 0 w) : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_1 {w : Fin 8} (h : G8_L11_conf.dir 1 w) : w = 2 ∨ w = 5 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_2 {w : Fin 8} (h : G8_L11_conf.dir 2 w) : w = 6 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_3 {w : Fin 8} (h : G8_L11_conf.dir 3 w) : w = 7 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_4 {w : Fin 8} (h : G8_L11_conf.dir 4 w) : w = 7 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_5 {w : Fin 8} (h : G8_L11_conf.dir 5 w) : w = 7 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_6 {w : Fin 8} (h : G8_L11_conf.dir 6 w) : w = 7 := by
  fin_cases w <;> simp [G8_L11_conf] at h ⊢
private lemma g8_dir_from_7 {w : Fin 8} (h : G8_L11_conf.dir 7 w) : False := by
  fin_cases w <;> simp [G8_L11_conf] at h

private lemma g8_ancIn_sub_of_sub {P X' X : Finset (Fin 8)} (hX' : X' ⊆ X) :
    G8_L11_conf.ancIn P X' ⊆ G8_L11_conf.ancIn P X := by
  intro u hu
  rcases G8_L11_conf.mem_ancIn_iff.mp hu with ⟨v, hv, huP, hp⟩
  exact G8_L11_conf.mem_ancIn_iff.mpr
    ⟨v, Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩, huP, hp⟩

private lemma g8_ancIn_mono_P {P₁ P₂ X : Finset (Fin 8)} (hP : P₁ ⊆ P₂) :
    G8_L11_conf.ancIn P₁ X ⊆ G8_L11_conf.ancIn P₂ X := by
  have hlift : ∀ a b, Relation.ReflTransGen (G8_L11_conf.dirIn P₁) a b →
      Relation.ReflTransGen (G8_L11_conf.dirIn P₂) a b := by
    intro a b hp; induction hp with
    | refl => exact .refl
    | tail _ hbc ih => exact .tail ih ⟨hP hbc.1, hP hbc.2.1, hbc.2.2⟩
  intro u hu
  rcases G8_L11_conf.mem_ancIn_iff.mp hu with ⟨v, hv, huP, hp⟩
  exact G8_L11_conf.mem_ancIn_iff.mpr
    ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hP (Finset.mem_inter.mp hv).2⟩, hP huP, hlift u v hp⟩

private lemma g8_ancIn_ancIn_sub {P X' X : Finset (Fin 8)} (hX' : X' ⊆ X) :
    G8_L11_conf.ancIn (G8_L11_conf.ancIn P X) X' = G8_L11_conf.ancIn P X' := by
  apply Finset.Subset.antisymm
  · exact g8_ancIn_mono_P (G8_L11_conf.ancIn_subset P X)
  · intro u hu
    rcases G8_L11_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
    have hlift : ∀ a, Relation.ReflTransGen (G8_L11_conf.dirIn P) a v →
        a ∈ G8_L11_conf.ancIn P X ∧
        Relation.ReflTransGen (G8_L11_conf.dirIn (G8_L11_conf.ancIn P X)) a v := by
      intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
      | refl =>
        exact ⟨G8_L11_conf.inter_subset_ancIn P X
          (Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩), .refl⟩
      | @head p q hpq _ ih =>
        have hpA : p ∈ G8_L11_conf.ancIn P X := G8_L11_conf.ancIn_closed hpq.1 ih.1 hpq.2.2
        exact ⟨hpA, .head ⟨hpA, ih.1, hpq.2.2⟩ ih.2⟩
    rcases hlift u hp with ⟨huA, hpA⟩
    have hvA : v ∈ X' ∩ G8_L11_conf.ancIn P X :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
        G8_L11_conf.inter_subset_ancIn P X
          (Finset.mem_inter.mpr ⟨hX' (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩)⟩
    exact G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hvA, huA, hpA⟩

private lemma g8_mem_ancIn_7_iff {P X : Finset (Fin 8)} :
    7 ∈ G8_L11_conf.ancIn P (X ∩ P) ↔ 7 ∈ X ∩ P := by
  constructor
  · intro h
    rcases G8_L11_conf.mem_ancIn_iff.mp h with ⟨v, hv, _, hp⟩
    rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
    · exact (Finset.mem_inter.mp hv).1
    · exact False.elim (g8_dir_from_7 hw.2.2)
  · intro h; exact G8_L11_conf.subset_ancIn Finset.inter_subset_right h

private lemma g8_mem_ancIn_6_imp {P X : Finset (Fin 8)} (h6 : 6 ∈ G8_L11_conf.ancIn P (X ∩ P)) :
    6 ∈ X ∩ P ∨ 7 ∈ X ∩ P := by
  rcases G8_L11_conf.mem_ancIn_iff.mp h6 with ⟨v, hv, _, hp⟩
  rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
  · exact Or.inl (Finset.mem_inter.mp hv).1
  · have hw7 : w = 7 := g8_dir_from_6 hw.2.2; subst hw7
    rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
    · exact Or.inr (Finset.mem_inter.mp hv).1
    · exact False.elim (g8_dir_from_7 hz.2.2)

private lemma mem_ancIn8_openIdx_of_mem_ancIn {X P B : Finset (Fin 8)} (_hBP : B ⊆ P) {v : Fin 8}
    (hvA : v ∈ G8_L11_conf.ancIn P (X ∩ P)) (hvB : v ∈ B) :
    v ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B ∩ B) := by
  rcases G8_L11_conf.mem_ancIn_iff.mp hvA with ⟨x, hx, _, hp⟩
  have hxXP : x ∈ X ∩ P := (Finset.mem_inter.mp hx).1
  have hwalk : ∀ a, Relation.ReflTransGen (G8_L11_conf.dirIn P) a x → a ∈ B →
      a ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B ∩ B) := by
    intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hxB
      exact G8_L11_conf.subset_ancIn Finset.inter_subset_right
        (Finset.mem_inter.mpr ⟨mem_openIdx8_iff.mpr ⟨hxB, Or.inl (Finset.mem_inter.mp hxXP).1⟩, hxB⟩)
    | @head p q hpq _ ih =>
      intro hpB
      by_cases hqB : q ∈ B
      · exact G8_L11_conf.ancIn_closed hpB (ih hqB) hpq.2.2
      · exact G8_L11_conf.subset_ancIn Finset.inter_subset_right
          (Finset.mem_inter.mpr ⟨mem_openIdx8_iff.mpr ⟨hpB, Or.inr ⟨q, Finset.mem_sdiff.mpr ⟨hpq.2.1, hqB⟩, hpq.2.2⟩⟩, hpB⟩)
  exact hwalk v hp hvB

/-- The exact 12 canonical `7 ∈ P` pairs of `Inv11` on `(G8_L11_conf, 𝒟11)`. -/
private def E11_pairs : Finset (Finset (Fin 8) × Finset (Fin 8)) :=
  { ({7}, {3, 7}),
    ({7}, {5, 7}),
    ({7}, {3, 4, 7}),
    ({7}, {4, 6, 7}),
    ({7}, {0, 3, 5, 7}),
    ({3, 7}, {0, 3, 5, 7}),
    ({7}, {0, 4, 5, 7}),
    ({4, 7}, {0, 4, 5, 7}),
    ({7}, {0, 3, 4, 5, 7}),
    ({3, 7}, {0, 3, 4, 5, 7}),
    ({4, 7}, {0, 3, 4, 5, 7}),
    ({3, 4, 7}, {0, 3, 4, 5, 7}) }

/-- Exact 3-clause canonical invariant core `Inv11Core X₀ P₀`. -/
private def Inv11Core (X₀ P₀ : Finset (Fin 8)) : Prop :=
  X₀ = ∅ ∨
  (7 ∉ P₀ ∧ 6 ∉ P₀ ∧ 0 ∉ X₀ ∧ 1 ∉ X₀ ∧
   (3 ∈ P₀ → 0 ∈ P₀) ∧ (4 ∈ P₀ → 0 ∈ P₀) ∧
   (2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀) ∧ (5 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀) ∧
   (1 ∈ P₀ → 0 ∈ P₀) ∧ 0 ∈ P₀) ∨
  (X₀, P₀) ∈ E11_pairs

private instance (X₀ P₀ : Finset (Fin 8)) : Decidable (Inv11Core X₀ P₀) := by
  unfold Inv11Core; infer_instance

/-- **Exact Level-10 Invariant `Inv11` on `(G8_L11_conf, 𝒟11)`.** -/
private def Inv11 (X P : Finset (Fin 8)) : Prop :=
  Inv11Core (X ∩ P) (G8_L11_conf.ancIn P (X ∩ P))

private lemma Inv11_iff_g8AncIn (X P : Finset (Fin 8)) :
    Inv11 X P ↔ Inv11Core (X ∩ P) (g8AncIn P (X ∩ P)) := by
  unfold Inv11; rw [g8_ancIn_eq]

private lemma e11_props {X₀ P₀ : Finset (Fin 8)} (h : (X₀, P₀) ∈ E11_pairs) :
    0 ∉ X₀ ∧ 1 ∉ X₀ ∧ 2 ∉ X₀ ∧ 5 ∉ X₀ ∧ 6 ∉ X₀ ∧ 7 ∈ X₀ ∧
    1 ∉ P₀ ∧ 2 ∉ P₀ ∧ 7 ∈ P₀ ∧
    (6 ∈ P₀ → X₀ = {7} ∧ P₀ = {4, 6, 7}) ∧
    (0 ∈ P₀ → 5 ∈ P₀ ∧ (3 ∈ P₀ ∨ 4 ∈ P₀) ∧ 6 ∉ P₀) ∧
    (3 ∈ X₀ → 0 ∈ P₀) ∧ (4 ∈ X₀ → 0 ∈ P₀) ∧
    (3 ∈ P₀ ∨ 4 ∈ P₀ ∨ 5 ∈ P₀) ∧
    (4 ∈ P₀ → 0 ∈ P₀ ∨ 3 ∈ P₀ ∨ 6 ∈ P₀) := by
  have hall : ∀ p ∈ E11_pairs,
      0 ∉ p.1 ∧ 1 ∉ p.1 ∧ 2 ∉ p.1 ∧ 5 ∉ p.1 ∧ 6 ∉ p.1 ∧ 7 ∈ p.1 ∧
      1 ∉ p.2 ∧ 2 ∉ p.2 ∧ 7 ∈ p.2 ∧
      (6 ∈ p.2 → p.1 = {7} ∧ p.2 = {4, 6, 7}) ∧
      (0 ∈ p.2 → 5 ∈ p.2 ∧ (3 ∈ p.2 ∨ 4 ∈ p.2) ∧ 6 ∉ p.2) ∧
      (3 ∈ p.1 → 0 ∈ p.2) ∧ (4 ∈ p.1 → 0 ∈ p.2) ∧
      (3 ∈ p.2 ∨ 4 ∈ p.2 ∨ 5 ∈ p.2) ∧
      (4 ∈ p.2 → 0 ∈ p.2 ∨ 3 ∈ p.2 ∨ 6 ∈ p.2) := by
    intro p hp
    simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hall (X₀, P₀) h

private lemma inv11_not_mem_X {X P : Finset (Fin 8)} (h : Inv11 X P) :
    0 ∉ X ∩ P ∧ 1 ∉ X ∩ P ∧ 6 ∉ X ∩ P := by
  have hsub : X ∩ P ⊆ G8_L11_conf.ancIn P (X ∩ P) :=
    G8_L11_conf.subset_ancIn Finset.inter_subset_right
  rcases h with h1 | ⟨_, h6, h0, h1', _⟩ | hE
  · rw [h1]; simp
  · exact ⟨h0, h1', fun h6X => h6 (hsub h6X)⟩
  · have hp := e11_props hE; exact ⟨hp.1, hp.2.1, hp.2.2.2.2.1⟩

private lemma inv11Core_parents {X' P' : Finset (Fin 8)} (hsub : X' ⊆ P')
    (hi : Inv11Core X' (G8_L11_conf.ancIn P' X')) :
    (3 ∈ X' → 0 ∈ P') ∧ (4 ∈ X' → 0 ∈ P') ∧
    (2 ∈ X' → 0 ∈ P' ∧ 1 ∈ P') ∧ (5 ∈ X' → 0 ∈ P' ∧ 1 ∈ P') := by
  have hAsub := G8_L11_conf.ancIn_subset P' X'
  rcases hi with rfl | ⟨_, _, _, _, h30, h40, h201, h501, _⟩ | hE
  · simp
  · exact ⟨fun h3 => hAsub (h30 (G8_L11_conf.subset_ancIn hsub h3)),
           fun h4 => hAsub (h40 (G8_L11_conf.subset_ancIn hsub h4)),
           fun h2 => ⟨hAsub (h201 (G8_L11_conf.subset_ancIn hsub h2)).1,
                      hAsub (h201 (G8_L11_conf.subset_ancIn hsub h2)).2⟩,
           fun h5 => ⟨hAsub (h501 (G8_L11_conf.subset_ancIn hsub h5)).1,
                      hAsub (h501 (G8_L11_conf.subset_ancIn hsub h5)).2⟩⟩
  · have hp := e11_props hE
    exact ⟨fun h3 => hAsub (hp.2.2.2.2.2.2.2.2.2.2.2.1 h3),
           fun h4 => hAsub (hp.2.2.2.2.2.2.2.2.2.2.2.2.1 h4),
           fun h2 => False.elim (hp.2.2.1 h2),
           fun h5 => False.elim (hp.2.2.2.1 h5)⟩

/-! #### 4C. Preservation of `Inv11` under `r1`, `r2`, and `r4` -/

set_option maxRecDepth 200000 in
private lemma inv11_r1 {X P X' : Finset (Fin 8)} (hXP : X ⊆ P) (hX'X : X' ⊆ X)
    (h : Inv11 X P) : Inv11 X' P := by
  have hX'P : X' ⊆ P := hX'X.trans hXP
  unfold Inv11 at h ⊢
  rw [Finset.inter_eq_left.mpr hXP] at h; rw [Finset.inter_eq_left.mpr hX'P]
  by_cases hE0 : X' = ∅
  · exact Or.inl hE0
  rcases h with h1 | ⟨h7, h6, h0, h1', h30, h40, h201, h501, h10, _⟩ | hE
  · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX'X))
  · right; left
    have hsub : G8_L11_conf.ancIn P X' ⊆ G8_L11_conf.ancIn P X := g8_ancIn_sub_of_sub hX'X
    have hPsub : G8_L11_conf.ancIn P X ⊆ P := G8_L11_conf.ancIn_subset P X
    have h30' : 3 ∈ G8_L11_conf.ancIn P X' → 0 ∈ G8_L11_conf.ancIn P X' := fun h3 =>
      G8_L11_conf.ancIn_closed (hPsub (h30 (hsub h3))) h3 (by decide)
    have h40' : 4 ∈ G8_L11_conf.ancIn P X' → 0 ∈ G8_L11_conf.ancIn P X' := fun h4 =>
      G8_L11_conf.ancIn_closed (hPsub (h40 (hsub h4))) h4 (by decide)
    have h10' : 1 ∈ G8_L11_conf.ancIn P X' → 0 ∈ G8_L11_conf.ancIn P X' := fun h1m =>
      G8_L11_conf.ancIn_closed (hPsub (h10 (hsub h1m))) h1m (by decide)
    have h201' : 2 ∈ G8_L11_conf.ancIn P X' →
        0 ∈ G8_L11_conf.ancIn P X' ∧ 1 ∈ G8_L11_conf.ancIn P X' := fun h2 =>
      ⟨G8_L11_conf.ancIn_closed (hPsub (h201 (hsub h2)).1) h2 (by decide),
       G8_L11_conf.ancIn_closed (hPsub (h201 (hsub h2)).2) h2 (by decide)⟩
    have h501' : 5 ∈ G8_L11_conf.ancIn P X' →
        0 ∈ G8_L11_conf.ancIn P X' ∧ 1 ∈ G8_L11_conf.ancIn P X' := fun h5 =>
      let h1m := G8_L11_conf.ancIn_closed (hPsub (h501 (hsub h5)).2) h5 (by decide)
      ⟨h10' h1m, h1m⟩
    have h0' : 0 ∈ G8_L11_conf.ancIn P X' := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hxA : x ∈ G8_L11_conf.ancIn P X' := G8_L11_conf.subset_ancIn hX'P hx
      have hxX : x ∈ X := hX'X hx
      fin_cases x
      · exact False.elim (h0 hxX)
      · exact False.elim (h1' hxX)
      · exact (h201' hxA).1
      · exact h30' hxA
      · exact h40' hxA
      · exact (h501' hxA).1
      · exact False.elim (h6 (hsub hxA))
      · exact False.elim (h7 (hsub hxA))
    exact ⟨fun hc => h7 (hsub hc), fun hc => h6 (hsub hc), fun hc => h0 (hX'X hc),
      fun hc => h1' (hX'X hc), h30', h40', h201', h501', h10', h0'⟩
  · have hanc_eq : G8_L11_conf.ancIn P X' = g8AncIn (G8_L11_conf.ancIn P X) X' := by
      rw [← g8_ancIn_eq, g8_ancIn_ancIn_sub hX'X]
    rw [hanc_eq]
    have hX'_mem : X' ∈ X.powerset := Finset.mem_powerset.mpr hX'X
    revert hX'_mem hE
    generalize G8_L11_conf.ancIn P X = P₀
    intro hE hX'_mem
    have hcheck : ∀ p ∈ E11_pairs, ∀ Y ∈ p.1.powerset, Inv11Core Y (g8AncIn p.2 Y) := by
      intro p hp
      simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hcheck (X, P₀) hE X' hX'_mem

set_option maxRecDepth 200000 in
private lemma inv11_r2 {X P C : Finset (Fin 8)} (hXP : X ⊆ P) (hanc : G8_L11_conf.ancIn P X = P)
    (h : Inv11 X P) :
    Inv11 (PGIDHorizon.latProjCCompOfSet G8_L11_conf (P \ X) X C)
      (latProjBlock G8_L11_conf (P \ X) (PGIDHorizon.latProjCCompOfSet G8_L11_conf (P \ X) X C)) := by
  set X' := PGIDHorizon.latProjCCompOfSet G8_L11_conf (P \ X) X C
  set P' := latProjBlock G8_L11_conf (P \ X) X'
  have hX'X : X' ⊆ X := PGIDHorizon.latProjCCompOfSet_subset G8_L11_conf (P \ X) X C
  have hX'P' : X' ⊆ P' := PGIDHorizon.subset_latProjBlock G8_L11_conf (P \ X) X'
  have hanc' : G8_L11_conf.ancIn P' X' = P' := PGIDHorizon.ancIn_latProjBlock_eq_self G8_L11_conf (P \ X) X'
  have hP'P : P' ⊆ P := by
    intro v hv; simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hv | ⟨hv, _⟩
    · exact hXP (hX'X hv)
    · exact (Finset.mem_sdiff.mp hv).1
  unfold Inv11 at h ⊢
  rw [Finset.inter_eq_left.mpr hXP, hanc] at h
  rw [Finset.inter_eq_left.mpr hX'P', hanc']
  by_cases hE0 : X' = ∅
  · exact Or.inl hE0
  rcases h with rfl | ⟨h7, h6, h0, h1, h30, h40, h201, h501, h10, _⟩ | hE
  · exact Or.inl (Finset.subset_empty.mp hX'X)
  · right; left
    have hstep : ∀ {u v : Fin 8}, u ∈ P \ X → v ∈ P' → G8_L11_conf.dir u v → u ∈ P' := by
      intro u v huW hvP' huv
      simp only [P', latProjBlock, Finset.mem_union, Finset.mem_filter] at hvP' ⊢
      rcases hvP' with hvX' | ⟨_, c, hcX', hvc⟩
      · exact Or.inr ⟨huW, v, hvX', .single ⟨huW, huv⟩⟩
      · exact Or.inr ⟨huW, c, hcX', .head ⟨huW, huv⟩ hvc⟩
    have h30' : 3 ∈ P' → 0 ∈ P' := fun h3 => hstep (Finset.mem_sdiff.mpr ⟨h30 (hP'P h3), h0⟩) h3 (by decide)
    have h40' : 4 ∈ P' → 0 ∈ P' := fun h4 => hstep (Finset.mem_sdiff.mpr ⟨h40 (hP'P h4), h0⟩) h4 (by decide)
    have h10' : 1 ∈ P' → 0 ∈ P' := fun h1m => hstep (Finset.mem_sdiff.mpr ⟨h10 (hP'P h1m), h0⟩) h1m (by decide)
    have h201' : 2 ∈ P' → 0 ∈ P' ∧ 1 ∈ P' := fun h2 =>
      ⟨hstep (Finset.mem_sdiff.mpr ⟨(h201 (hP'P h2)).1, h0⟩) h2 (by decide),
       hstep (Finset.mem_sdiff.mpr ⟨(h201 (hP'P h2)).2, h1⟩) h2 (by decide)⟩
    have h501' : 5 ∈ P' → 0 ∈ P' ∧ 1 ∈ P' := fun h5 =>
      let h1m := hstep (Finset.mem_sdiff.mpr ⟨(h501 (hP'P h5)).2, h1⟩) h5 (by decide)
      ⟨h10' h1m, h1m⟩
    have h0' : 0 ∈ P' := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hxX : x ∈ X := hX'X hx; have hxP' : x ∈ P' := hX'P' hx
      fin_cases x
      · exact False.elim (h0 hxX)
      · exact False.elim (h1 hxX)
      · exact (h201' hxP').1
      · exact h30' hxP'
      · exact h40' hxP'
      · exact (h501' hxP').1
      · exact False.elim (h6 (hP'P hxP'))
      · exact False.elim (h7 (hP'P hxP'))
    exact ⟨fun hc => h7 (hP'P hc), fun hc => h6 (hP'P hc), fun hc => h0 (hX'X hc),
      fun hc => h1 (hX'X hc), h30', h40', h201', h501', h10', h0'⟩
  · have hP'eq : P' = PGIDHorizon.latProjBlockB G8_L11_conf (P \ X) X' :=
      (PGIDHorizon.latProjBlockB_eq G8_L11_conf (P \ X) X').symm
    rw [hP'eq]
    have hcheck : ∀ p ∈ E11_pairs, ∀ Y ∈ p.1.powerset, Inv11Core Y (PGIDHorizon.latProjBlockB G8_L11_conf (p.2 \ p.1) Y) := by
      intro p hp
      simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hcheck (X, P) hE X' (Finset.mem_powerset.mpr hX'X)

set_option maxRecDepth 400000 in
set_option maxHeartbeats 2000000 in
private lemma inv11_r4 {X S₁ S₂ : Finset (Fin 8)} (_hdisj : Disjoint S₁ S₂)
    (_hlat : NoCrossLatent G8_L11_conf S₁ S₂)
    (h12 : ∀ v ∈ S₁, ∀ w ∈ S₂, G8_L11_conf.dir w v → w ∈ X)
    (h21 : ∀ v ∈ S₂, ∀ w ∈ S₁, G8_L11_conf.dir w v → w ∈ X)
    (hT : Inv11 X (S₁ ∪ S₂)) :
    Inv11 (openIdx G8_L11_conf X (S₁ ∪ S₂) S₂) S₂ := by
  have hopen : openIdx G8_L11_conf X (S₁ ∪ S₂) S₂ = X ∩ S₂ := by
    ext v; rw [mem_openIdx8_iff, Finset.mem_inter]
    constructor
    · rintro ⟨hvS₂, hvX | ⟨w, hw, hvw⟩⟩
      · exact ⟨hvX, hvS₂⟩
      · have hwS₁ : w ∈ S₁ := (Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1).resolve_right (Finset.mem_sdiff.mp hw).2
        exact ⟨h12 w hwS₁ v hvS₂ hvw, hvS₂⟩
    · rintro ⟨hvX, hvS₂⟩; exact ⟨hvS₂, Or.inl hvX⟩
  rw [hopen]
  have hI2 : (X ∩ S₂) ∩ S₂ = X ∩ S₂ := by ext v; simp
  unfold Inv11 at hT ⊢; rw [hI2]
  by_cases hE0 : X ∩ S₂ = ∅
  · exact Or.inl hE0
  have hX2_sub : X ∩ S₂ ⊆ X ∩ (S₁ ∪ S₂) := fun v hv =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, Finset.mem_union_right S₁ (Finset.mem_inter.mp hv).2⟩
  have hP2_sub : G8_L11_conf.ancIn S₂ (X ∩ S₂) ⊆ G8_L11_conf.ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂)) :=
    (g8_ancIn_mono_P Finset.subset_union_right).trans (g8_ancIn_sub_of_sub hX2_sub)
  have hPsub : G8_L11_conf.ancIn (S₁ ∪ S₂) (X ∩ (S₁ ∪ S₂)) ⊆ S₁ ∪ S₂ := G8_L11_conf.ancIn_subset _ _
  have hpull : ∀ {u v : Fin 8}, u ∈ S₁ ∪ S₂ → u ∉ X ∩ (S₁ ∪ S₂) →
      v ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) → G8_L11_conf.dir u v → u ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := by
    intro u v huU huNotX hvA huv
    have hvS₂ : v ∈ S₂ := G8_L11_conf.ancIn_subset _ _ hvA
    have huS₂ : u ∈ S₂ := (Finset.mem_union.mp huU).resolve_left fun huS₁ =>
      huNotX (Finset.mem_inter.mpr ⟨h21 v hvS₂ u huS₁ huv, huU⟩)
    exact G8_L11_conf.ancIn_closed huS₂ hvA huv
  rcases hT with h1 | ⟨h7, h6, h0, h1', h30, h40, h201, h501, h10, _⟩ | hE
  · exact Or.inl (Finset.subset_empty.mp (h1 ▸ hX2_sub))
  · right; left
    have h30' : 3 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) → 0 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := fun h3 =>
      hpull (hPsub (h30 (hP2_sub h3))) h0 h3 (by decide)
    have h40' : 4 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) → 0 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := fun h4 =>
      hpull (hPsub (h40 (hP2_sub h4))) h0 h4 (by decide)
    have h10' : 1 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) → 0 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := fun h1m =>
      hpull (hPsub (h10 (hP2_sub h1m))) h0 h1m (by decide)
    have h201' : 2 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) →
        0 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) ∧ 1 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := fun h2 =>
      ⟨hpull (hPsub (h201 (hP2_sub h2)).1) h0 h2 (by decide),
       hpull (hPsub (h201 (hP2_sub h2)).2) h1' h2 (by decide)⟩
    have h501' : 5 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) →
        0 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) ∧ 1 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := fun h5 =>
      let h1m := hpull (hPsub (h501 (hP2_sub h5)).2) h1' h5 (by decide)
      ⟨h10' h1m, h1m⟩
    have h0' : 0 ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
      have hxA : x ∈ G8_L11_conf.ancIn S₂ (X ∩ S₂) := G8_L11_conf.inter_subset_ancIn S₂ (X ∩ S₂) (by simpa using hx)
      have hxX : x ∈ X ∩ (S₁ ∪ S₂) := hX2_sub hx
      fin_cases x
      · exact False.elim (h0 hxX)
      · exact False.elim (h1' hxX)
      · exact (h201' hxA).1
      · exact h30' hxA
      · exact h40' hxA
      · exact (h501' hxA).1
      · exact False.elim (h6 (hP2_sub hxA))
      · exact False.elim (h7 (hP2_sub hxA))
    exact ⟨fun hc => h7 (hP2_sub hc), fun hc => h6 (hP2_sub hc), fun hc => h0 (hX2_sub hc),
      fun hc => h1' (hX2_sub hc), h30', h40', h201', h501', h10', h0'⟩
  · -- Clause 3: finite check using `hpull` (every non-X₀ parent in P₀ of a vertex in P₂ is pulled into P₂)!
    set X₀ := X ∩ (S₁ ∪ S₂)
    set P₀ := G8_L11_conf.ancIn (S₁ ∪ S₂) X₀
    set X₂ := X ∩ S₂
    set P₂ := G8_L11_conf.ancIn S₂ X₂
    have hcl : ∀ u ∈ P₀, u ∉ X₀ → ∀ v ∈ P₂, G8_L11_conf.dir u v → u ∈ P₂ :=
      fun u huP0 huNotX v hvP2 huv => hpull (hPsub huP0) huNotX hvP2 huv
    have hX2_pow : X₂ ∈ X₀.powerset := Finset.mem_powerset.mpr hX2_sub
    have hP2_pow : P₂ ∈ P₀.powerset := Finset.mem_powerset.mpr hP2_sub
    have hP2_anc : P₂ = g8AncIn P₂ X₂ := by
      rw [← g8_ancIn_eq]; exact (g8_ancIn_ancIn_sub Finset.Subset.rfl).symm
    have hX2_sub_P2 : X₂ ⊆ P₂ := fun v hv =>
      G8_L11_conf.inter_subset_ancIn S₂ X₂ (Finset.mem_inter.mpr ⟨hv, (Finset.mem_inter.mp hv).2⟩)
    -- Finite decision over all (X₀, P₀) ∈ E11_pairs and all (X₂, P₂) closed under `hcl`!
    have hfin : ∀ p ∈ E11_pairs, ∀ X₂ ∈ p.1.powerset, ∀ P₂ ∈ p.2.powerset,
        X₂ ⊆ P₂ → P₂ = g8AncIn P₂ X₂ →
        (∀ u ∈ p.2, u ∉ p.1 → ∀ v ∈ P₂, G8_L11_conf.dir u v → u ∈ P₂) →
        Inv11Core X₂ P₂ := by
      intro p hp
      simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hfin (X₀, P₀) hE X₂ hX2_pow P₂ hP2_pow hX2_sub_P2 hP2_anc hcl

/-! #### 4D. Preservation of `Inv11` under `hg` (and `r3` as a 12-line corollary!) -/

set_option maxHeartbeats 600000 in
private lemma inv11_hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset (Fin 8)}
    {X : Finset (Fin 8)} {𝒥 : Finset (Finset ι)} (hP : BlockPartition G8_L11_conf S)
    (hJ_inv : ∀ J ∈ 𝒥, Inv11 (openIdx G8_L11_conf X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S))
    (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true)) :
    Inv11 X (Finset.univ.biUnion S) := by
  set P := Finset.univ.biUnion S
  set X₀ := X ∩ P
  set P₀ := G8_L11_conf.ancIn P X₀
  by_cases hX0 : X₀ = ∅
  · exact Or.inl hX0
  have hblk : ∀ v ∈ P, ∃ i : ι, v ∈ S i := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact ⟨i, hvi⟩
  have hblk_uniq : ∀ {i j : ι} {v : Fin 8}, v ∈ S i → v ∈ S j → i = j := fun hi hj => by
    by_contra hne; exact Finset.disjoint_left.mp (hP.disj _ _ hne) hi hj
  have hA_same : ∀ {i j : ι} {a b : Fin 8}, a ∈ S i → b ∈ S j →
      (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) → i = j := fun ha hb ha3 hb3 => by
    by_contra hne
    have hnb := g8_noCrossLatent_A (hP.noLat _ _ hne) _ ha ha3 _ hb
    rcases hb3 with rfl | rfl | rfl
    · exact hnb.1 rfl
    · exact hnb.2.1 rfl
    · exact hnb.2.2 rfl
  have hJ_sub : ∀ J : Finset ι, J.biUnion S ⊆ P := fun J =>
    Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J)
  have hJ_anc : ∀ {J : Finset ι} {v : Fin 8}, v ∈ P₀ → v ∈ J.biUnion S →
      v ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) :=
    fun hvP0 hvJ => mem_ancIn8_openIdx_of_mem_ancIn (hJ_sub _) hvP0 hvJ
  have hJ_not016 : ∀ J ∈ 𝒥,
      0 ∉ openIdx G8_L11_conf X P (J.biUnion S) ∧
      1 ∉ openIdx G8_L11_conf X P (J.biUnion S) ∧
      6 ∉ openIdx G8_L11_conf X P (J.biUnion S) := fun J hJ => by
    have h := inv11_not_mem_X (hJ_inv J hJ)
    rwa [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at h
  have hX0_not016 : 0 ∉ X₀ ∧ 1 ∉ X₀ ∧ 6 ∉ X₀ := by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi⟩ := hblk 0 (Finset.mem_inter.mp h).2
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      exact (hJ_not016 J hJ).1 (mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩, Or.inl (Finset.mem_inter.mp h).1⟩)
    · obtain ⟨i, hi⟩ := hblk 1 (Finset.mem_inter.mp h).2
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      exact (hJ_not016 J hJ).2.1 (mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩, Or.inl (Finset.mem_inter.mp h).1⟩)
    · obtain ⟨i, hi⟩ := hblk 6 (Finset.mem_inter.mp h).2
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      exact (hJ_not016 J hJ).2.2 (mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩, Or.inl (Finset.mem_inter.mp h).1⟩)
  have hlock : ∀ {J : Finset ι} (hJ : J ∈ 𝒥) {u w : Fin 8}, (u = 0 ∨ u = 1 ∨ u = 6) →
      u ∈ J.biUnion S → w ∈ P → G8_L11_conf.dir u w → w ∈ J.biUnion S := by
    intro J hJ u w hu3 huJ hwP huw
    by_contra hwNot
    have huo : u ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
      mem_openIdx8_iff.mpr ⟨huJ, Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hwP, hwNot⟩, huw⟩⟩
    rcases hu3 with rfl | rfl | rfl
    · exact (hJ_not016 J hJ).1 huo
    · exact (hJ_not016 J hJ).2.1 huo
    · exact (hJ_not016 J hJ).2.2 huo
  have h7_in_J : ∀ {J : Finset ι},
      7 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) ↔
      7 ∈ X₀ ∧ 7 ∈ J.biUnion S := by
    intro J
    rw [g8_mem_ancIn_7_iff, Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S)), mem_openIdx8_iff]
    constructor
    · rintro ⟨h7J, h7X | ⟨w, _, h7w⟩⟩
      · exact ⟨Finset.mem_inter.mpr ⟨h7X, hJ_sub J h7J⟩, h7J⟩
      · exact False.elim (g8_dir_from_7 h7w)
    · rintro ⟨h7X0, h7J⟩; exact ⟨h7J, Or.inl (Finset.mem_inter.mp h7X0).1⟩
  -- Vertex-weight lifting helper: any `w : Fin 8 → ℤ` vanishing on every `J ∈ 𝒥` and nonzero on `P` kills `hr`!
  have hkill_w : ∀ w : Fin 8 → ℤ,
      (∀ J ∈ 𝒥, ∑ v ∈ J.biUnion S, w v = 0) → (∑ v ∈ P, w v ≠ 0) → False := by
    intro w hJw hPw
    refine not_flipPath_of_int_weight (fun i => ∑ v ∈ S i, w v) (fun J hJm => ?_) ?_ hr
    · rw [← Finset.sum_biUnion (fun i _ j _ h => hP.disj i j h)]; exact hJw J hJm
    · rw [← Finset.sum_biUnion (fun i _ j _ h => hP.disj i j h)]; exact hPw
  by_cases h7P0 : 7 ∈ P₀
  · -- Case 2: 7 ∈ P₀ (hence 7 ∈ X₀)
    have h7X0 : 7 ∈ X₀ := g8_mem_ancIn_7_iff.mp h7P0
    have h7P : 7 ∈ P := (Finset.mem_inter.mp h7X0).2
    obtain ⟨iE, h7iE⟩ := hblk 7 h7P
    have hJ_E11 : ∀ J ∈ 𝒥, iE ∈ J →
        (openIdx G8_L11_conf X P (J.biUnion S),
          G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S))) ∈ E11_pairs := by
      intro J hJ hiEJ
      have hinv := hJ_inv J hJ; unfold Inv11 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv
      have h7J : 7 ∈ J.biUnion S := Finset.mem_biUnion.mpr ⟨iE, hiEJ, h7iE⟩
      have h7A : 7 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S)) := by
        have := (h7_in_J (J := J)).mpr ⟨h7X0, h7J⟩
        rwa [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at this
      rcases hinv with h1 | ⟨h7n, _⟩ | hE
      · rw [h1] at h7A; simp [g8_ancIn_empty] at h7A
      · exact False.elim (h7n h7A)
      · exact hE
    -- Step 2.1: Prove `1 ∉ P₀` via `not_flipPath_of_barrier_inv`!
    have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
      obtain ⟨i1, h1i1⟩ := hblk 1 (G8_L11_conf.ancIn_subset _ _ h1P0)
      -- First deduce 0 ∈ P₀ (from any J containing i1!)
      have h0P : 0 ∈ P := by
        obtain ⟨J, hJ, hi1J⟩ := exists_mem_of_flipPath11 hr i1
        have h1A := hJ_anc h1P0 (Finset.mem_biUnion.mpr ⟨i1, hi1J, h1i1⟩)
        have hinv := hJ_inv J hJ; unfold Inv11 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv h1A
        rcases hinv with h1 | ⟨_, _, _, _, _, _, _, _, h10, _⟩ | hE
        · rw [h1] at h1A; simp [g8_ancIn_empty] at h1A
        · exact hJ_sub J (G8_L11_conf.ancIn_subset _ _ (h10 h1A))
        · exact False.elim ((e11_props hE).2.2.2.2.2.2.1 h1A)
      obtain ⟨i0, h0i0⟩ := hblk 0 h0P
      have hi0eq : i0 = i1 := hA_same h0i0 h1i1 (Or.inl rfl) (Or.inr (Or.inl rfl))
      subst i0
      -- Barrier B = {i : ι | 3 ∈ S i ∨ 4 ∈ S i ∨ 5 ∈ S i}
      let B : Finset ι := Finset.univ.filter (fun i => 3 ∈ S i ∨ 4 ∈ S i ∨ 5 ∈ S i)
      have hBne : B.Nonempty := by
        obtain ⟨J, hJ, hiEJ⟩ := exists_mem_of_flipPath11 hr iE
        have h345 := (e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsub := G8_L11_conf.ancIn_subset (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S))
        rcases h345 with h3 | h4 | h5
        · rcases Finset.mem_biUnion.mp (hsub h3) with ⟨i, _, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩⟩
        · rcases Finset.mem_biUnion.mp (hsub h4) with ⟨i, _, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl hi)⟩⟩
        · rcases Finset.mem_biUnion.mp (hsub h5) with ⟨i, _, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr hi)⟩⟩
      have hi1_not_E : ∀ J ∈ 𝒥, i1 ∈ J → iE ∉ J := fun J hJ hi1J hiEJ =>
        (e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.1
          (by have := hJ_anc h1P0 (Finset.mem_biUnion.mpr ⟨i1, hi1J, h1i1⟩); rwa [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at this)
      refine not_flipPath_of_barrier_inv i1 iE B hBne ?_ ?_ ?_ hr
      · intro J hJ hi1J
        refine ⟨fun b hbB => ?_, hi1_not_E J hJ hi1J⟩
        rcases (Finset.mem_filter.mp hbB).2 with h3b | h4b | h5b
        · have h3J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨i1, hi1J, h0i0⟩) (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h3b⟩) (by decide)
          rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩; exact (hblk_uniq h3b h3j) ▸ hj
        · have h4J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨i1, hi1J, h0i0⟩) (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h4b⟩) (by decide)
          rcases Finset.mem_biUnion.mp h4J with ⟨j, hj, h4j⟩; exact (hblk_uniq h4b h4j) ▸ hj
        · have h5J := hlock hJ (Or.inr (Or.inl rfl)) (Finset.mem_biUnion.mpr ⟨i1, hi1J, h1i1⟩) (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h5b⟩) (by decide)
          rcases Finset.mem_biUnion.mp h5J with ⟨j, hj, h5j⟩; exact (hblk_uniq h5b h5j) ▸ hj
      · intro J hJ hiEJ
        refine ⟨fun hi1J => hi1_not_E J hJ hi1J hiEJ, ?_⟩
        have h345 := (e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsub := G8_L11_conf.ancIn_subset (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S))
        rcases h345 with h3 | h4 | h5
        · rcases Finset.mem_biUnion.mp (hsub h3) with ⟨j, hj, h3j⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h3j⟩, hj⟩
        · rcases Finset.mem_biUnion.mp (hsub h4) with ⟨j, hj, h4j⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl h4j)⟩, hj⟩
        · rcases Finset.mem_biUnion.mp (hsub h5) with ⟨j, hj, h5j⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr h5j)⟩, hj⟩
      · intro b hbB J hJ hbJ
        by_contra hno; push Not at hno
        have h7nJ : 7 ∉ J.biUnion S := fun h7J => by
          rcases Finset.mem_biUnion.mp h7J with ⟨j, hj, h7j⟩; exact hno.2 ((hblk_uniq h7iE h7j) ▸ hj)
        have hinv := hJ_inv J hJ; unfold Inv11 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv
        have hpar := inv11Core_parents (openIdx8_sub_self X P (J.biUnion S)) hinv
        rcases (Finset.mem_filter.mp hbB).2 with h3b | h4b | h5b
        · have h3o : 3 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
            mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hbJ, h3b⟩, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7nJ⟩, by decide⟩⟩
          rcases Finset.mem_biUnion.mp (hpar.1 h3o) with ⟨j, hj, h0j⟩; exact hno.1 ((hblk_uniq h0i0 h0j) ▸ hj)
        · have h4o : 4 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
            mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hbJ, h4b⟩, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7nJ⟩, by decide⟩⟩
          rcases Finset.mem_biUnion.mp (hpar.2.1 h4o) with ⟨j, hj, h0j⟩; exact hno.1 ((hblk_uniq h0i0 h0j) ▸ hj)
        · have h5o : 5 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
            mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hbJ, h5b⟩, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7nJ⟩, by decide⟩⟩
          rcases Finset.mem_biUnion.mp (hpar.2.2.2 h5o).2 with ⟨j, hj, h1j⟩; exact hno.1 ((hblk_uniq h1i1 h1j) ▸ hj)
    -- Step 2.2: `2 ∉ P₀` (since `2 ∈ P₀ → 1 ∈ P₀`!)
    have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
      obtain ⟨i2, h2i2⟩ := hblk 2 (G8_L11_conf.ancIn_subset _ _ h2P0)
      obtain ⟨J, hJ, hi2J⟩ := exists_mem_of_flipPath11 hr i2
      have h2A := hJ_anc h2P0 (Finset.mem_biUnion.mpr ⟨i2, hi2J, h2i2⟩)
      have hinv := hJ_inv J hJ; unfold Inv11 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv h2A
      rcases hinv with h1 | ⟨_, _, _, _, _, _, h201, _⟩ | hE
      · rw [h1] at h2A; simp [g8_ancIn_empty] at h2A
      · exact h1nP0 (G8_L11_conf.ancIn_closed (hJ_sub J (G8_L11_conf.ancIn_subset _ _ (h201 h2A).2)) h2P0 (by decide))
      · exact (e11_props hE).2.2.2.2.2.2.2.1 h2A
    -- Step 2.3: `5 ∉ X₀` (since `5 ∈ X₀ → 1 ∈ P₀`!)
    have h5nX0 : 5 ∉ X₀ := fun h5X0 => by
      obtain ⟨i5, h5i5⟩ := hblk 5 (Finset.mem_inter.mp h5X0).2
      obtain ⟨J, hJ, hi5J⟩ := exists_mem_of_flipPath11 hr i5
      have h5o : 5 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
        mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i5, hi5J, h5i5⟩, Or.inl (Finset.mem_inter.mp h5X0).1⟩
      have hinv := hJ_inv J hJ; unfold Inv11 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv
      have h1J := (inv11Core_parents (openIdx8_sub_self X P (J.biUnion S)) hinv).2.2.2 h5o
      exact h1nP0 (G8_L11_conf.ancIn_closed (hJ_sub J h1J.2) (G8_L11_conf.subset_ancIn Finset.inter_subset_right h5X0) (by decide))
    -- Step 2.4: `0 ∈ P₀ → 5 ∈ P₀` (via `not_flipPath_of_barrier_inv`!)
    have h0_imp_5 : 0 ∈ P₀ → 5 ∈ P₀ := fun h0P0 => by
      by_contra h5nP0
      have h5nP : 5 ∉ P := fun h5P => h5nP0 (G8_L11_conf.ancIn_closed h5P h7P0 (by decide))
      obtain ⟨i0, h0i0⟩ := hblk 0 (G8_L11_conf.ancIn_subset _ _ h0P0)
      let B : Finset ι := Finset.univ.filter (fun i => 3 ∈ S i ∨ 4 ∈ S i)
      have hBne : B.Nonempty := by
        obtain ⟨J, hJ, hiEJ⟩ := exists_mem_of_flipPath11 hr iE
        have h345 := (e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsub := G8_L11_conf.ancIn_subset (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S))
        rcases h345 with h3 | h4 | h5
        · rcases Finset.mem_biUnion.mp (hsub h3) with ⟨i, _, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hi⟩⟩
        · rcases Finset.mem_biUnion.mp (hsub h4) with ⟨i, _, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hi⟩⟩
        · exact False.elim (h5nP (hJ_sub J (hsub h5)))
      have hi0_not_E : ∀ J ∈ 𝒥, i0 ∈ J → iE ∉ J := fun J hJ hi0J hiEJ => by
        have h0A := hJ_anc h0P0 (Finset.mem_biUnion.mpr ⟨i0, hi0J, h0i0⟩)
        rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at h0A
        exact h5nP (hJ_sub J (G8_L11_conf.ancIn_subset _ _ ((e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.2.1 h0A).1))
      refine not_flipPath_of_barrier_inv i0 iE B hBne ?_ ?_ ?_ hr
      · intro J hJ hi0J
        refine ⟨fun b hbB => ?_, hi0_not_E J hJ hi0J⟩
        rcases (Finset.mem_filter.mp hbB).2 with h3b | h4b
        · have h3J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨i0, hi0J, h0i0⟩) (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h3b⟩) (by decide)
          rcases Finset.mem_biUnion.mp h3J with ⟨j, hj, h3j⟩; exact (hblk_uniq h3b h3j) ▸ hj
        · have h4J := hlock hJ (Or.inl rfl) (Finset.mem_biUnion.mpr ⟨i0, hi0J, h0i0⟩) (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, h4b⟩) (by decide)
          rcases Finset.mem_biUnion.mp h4J with ⟨j, hj, h4j⟩; exact (hblk_uniq h4b h4j) ▸ hj
      · intro J hJ hiEJ
        refine ⟨fun hi0J => hi0_not_E J hJ hi0J hiEJ, ?_⟩
        have h345 := (e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hsub := G8_L11_conf.ancIn_subset (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S))
        rcases h345 with h3 | h4 | h5
        · rcases Finset.mem_biUnion.mp (hsub h3) with ⟨j, hj, h3j⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h3j⟩, hj⟩
        · rcases Finset.mem_biUnion.mp (hsub h4) with ⟨j, hj, h4j⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h4j⟩, hj⟩
        · exact False.elim (h5nP (hJ_sub J (hsub h5)))
      · intro b hbB J hJ hbJ
        by_contra hno; push Not at hno
        have h7nJ : 7 ∉ J.biUnion S := fun h7J => by
          rcases Finset.mem_biUnion.mp h7J with ⟨j, hj, h7j⟩; exact hno.2 ((hblk_uniq h7iE h7j) ▸ hj)
        have hinv := hJ_inv J hJ; unfold Inv11 at hinv
        rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv
        have hpar := inv11Core_parents (openIdx8_sub_self X P (J.biUnion S)) hinv
        rcases (Finset.mem_filter.mp hbB).2 with h3b | h4b
        · have h3o : 3 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
            mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hbJ, h3b⟩, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7nJ⟩, by decide⟩⟩
          rcases Finset.mem_biUnion.mp (hpar.1 h3o) with ⟨j, hj, h0j⟩; exact hno.1 ((hblk_uniq h0i0 h0j) ▸ hj)
        · have h4o : 4 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
            mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hbJ, h4b⟩, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7nJ⟩, by decide⟩⟩
          rcases Finset.mem_biUnion.mp (hpar.2.1 h4o) with ⟨j, hj, h0j⟩; exact hno.1 ((hblk_uniq h0i0 h0j) ▸ hj)
    -- Step 2.5: Key weight vanishing helper on EVERY `J ∈ 𝒥` (note: `1 ∉ P₀` and `2 ∉ P₀`!)
    -- Notice: if `v ∈ {3, 4, 5, 6}` is in `P`, then `v → 7 ∈ P₀` puts `v ∈ P₀`!
    have hv_in_P0 : ∀ v : Fin 8, (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → v ∈ P → v ∈ P₀ := fun v hv hvP => by
      rcases hv with rfl | rfl | rfl | rfl <;> exact G8_L11_conf.ancIn_closed hvP h7P0 (by decide)
    have h0_imp_34 : 0 ∈ P₀ → 3 ∈ P₀ ∨ 4 ∈ P₀ := fun h0P0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hX0_not016.1 (Finset.mem_inter.mp hv).1)
      · rcases g8_dir_from_0 hw.2.2 with rfl | rfl | rfl | rfl
        · exact False.elim (h1nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact False.elim (h2nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact Or.inl (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
        · exact Or.inr (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
    -- Master weight `w_master`: 0 ↦ 1, 3 ↦ -1, 5 ↦ -1, 6 ↦ -1, 7 ↦ 1 (valid whenever `3 ∈ P` or `0 ∉ P`!)
    have hw_master : (3 ∈ P ∨ 0 ∉ P) → (if 0 ∈ P then (1 : ℤ) else 0) + (if 3 ∈ P then -1 else 0) +
        (if 5 ∈ P then -1 else 0) + (if 6 ∈ P then -1 else 0) + 1 = 0 := fun h3or0 => by
      by_contra hne
      let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 3 => -1 | 5 => -1 | 6 => -1 | 7 => 1 | _ => 0
      refine hkill_w w (fun J hJm => ?_) ?_
      · set B := J.biUnion S
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 3 ∈ B then -1 else 0) +
            (if 5 ∈ B then -1 else 0) + (if 6 ∈ B then -1 else 0) + (if 7 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]
        by_cases h7B : 7 ∈ B
        · have hiEJ : iE ∈ J := by
            rcases Finset.mem_biUnion.mp h7B with ⟨j, hj, h7j⟩; exact (hblk_uniq h7iE h7j) ▸ hj
          have hE := hJ_E11 J hJm hiEJ
          have hAsub := G8_L11_conf.ancIn_subset B (openIdx G8_L11_conf X P B)
          -- For any v ∈ {3,5,6}, v ∈ B → v ∈ ancIn B (openIdx...) (since v → 7 ∈ X_J)!
          have h7X : 7 ∈ openIdx G8_L11_conf X P B := mem_openIdx8_iff.mpr ⟨h7B, Or.inl (Finset.mem_inter.mp h7X0).1⟩
          have hvA : ∀ v : Fin 8, (v = 3 ∨ v = 5 ∨ v = 6) → v ∈ B →
              v ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B) := fun v hv hvB => by
            rcases hv with rfl | rfl | rfl <;>
              exact G8_L11_conf.ancIn_closed hvB (G8_L11_conf.subset_ancIn (openIdx8_sub_self X P B) h7X) (by decide)
          have h0_3 : 0 ∈ B → 3 ∈ B := fun h0B =>
            h3or0.elim (fun h3P => hlock hJm (Or.inl rfl) h0B h3P (by decide))
              (fun h0nP => False.elim (h0nP (hJ_sub J h0B)))
          have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B) := fun h0B =>
            G8_L11_conf.ancIn_closed h0B (hvA 3 (Or.inl rfl) (h0_3 h0B)) (by decide)
          have hcheck : ∀ p ∈ E11_pairs,
              (∀ b0 b3 b5 b6 : Bool,
                (b0 = true → b3 = true ∧ 0 ∈ p.2) → (0 ∈ p.2 → b0 = true) →
                (b3 = true ↔ 3 ∈ p.2) → (b5 = true ↔ 5 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                (if b0 then (1 : ℤ) else 0) + (if b3 then -1 else 0) +
                (if b5 then -1 else 0) + (if b6 then -1 else 0) + 1 = 0) := by
            intro p hp
            simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE (decide (0 ∈ B)) (decide (3 ∈ B)) (decide (5 ∈ B)) (decide (6 ∈ B))
            (fun h => ⟨by simp [h0_3 (of_decide_eq_true h)], h0A (of_decide_eq_true h)⟩)
            (fun h => decide_eq_true (hAsub h))
            ⟨fun h => hvA 3 (Or.inl rfl) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => hvA 5 (Or.inr (Or.inl rfl)) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => hvA 6 (Or.inr (Or.inr rfl)) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
          simpa [h7B] using hc
        · -- 7 ∉ B: then 6 ∉ B (6 → 7 locks 7!), 5 ∉ B (since 5 → 7 puts 5 ∈ openIdx → 1 ∈ B → 1 ∈ P₀, impossible!),
          -- and 0 ∈ B ↔ 3 ∈ B!
          have h6nB : 6 ∉ B := fun h6B => h7B (hlock hJm (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          have hinv := hJ_inv J hJm; unfold Inv11 at hinv
          rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P B)] at hinv
          have hpar := inv11Core_parents (openIdx8_sub_self X P B) hinv
          have h5nB : 5 ∉ B := fun h5B => by
            have h5o : 5 ∈ openIdx G8_L11_conf X P B :=
              mem_openIdx8_iff.mpr ⟨h5B, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7B⟩, by decide⟩⟩
            exact h1nP0 (G8_L11_conf.ancIn_closed (hJ_sub J (hpar.2.2.2 h5o).2) (hv_in_P0 5 (Or.inr (Or.inr (Or.inl rfl))) (hJ_sub J h5B)) (by decide))
          have h0iff3 : 0 ∈ B ↔ 3 ∈ B :=
            ⟨fun h0B => h3or0.elim (fun h3P => hlock hJm (Or.inl rfl) h0B h3P (by decide)) (fun h0nP => False.elim (h0nP (hJ_sub J h0B))),
             fun h3B => hpar.1 (mem_openIdx8_iff.mpr ⟨h3B, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7B⟩, by decide⟩⟩)⟩
          by_cases h0B : 0 ∈ B
          · simp [h0B, h0iff3.mp h0B, h5nB, h6nB, h7B]
          · simp [h0B, mt h0iff3.mpr h0B, h5nB, h6nB, h7B]
      · have hsum : ∑ v ∈ P, w v = (if 0 ∈ P then 1 else 0) + (if 3 ∈ P then -1 else 0) +
            (if 5 ∈ P then -1 else 0) + (if 6 ∈ P then -1 else 0) + (if 7 ∈ P then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum, if_pos h7P]; exact hne
    -- Second weight `w_no3`: 0 ↦ 1, 4 ↦ -1, 6 ↦ 1 (valid whenever `3 ∉ P` and `4 ∈ P ∨ 0 ∉ P`!)
    have hw_no3 : 3 ∉ P → (4 ∈ P ∨ 0 ∉ P) →
        (if 0 ∈ P then (1 : ℤ) else 0) + (if 4 ∈ P then -1 else 0) + (if 6 ∈ P then 1 else 0) = 0 := fun h3nP h4or0 => by
      by_contra hne
      let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
      refine hkill_w w (fun J hJm => ?_) ?_
      · set B := J.biUnion S
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]
        have h3nB : 3 ∉ B := fun h => h3nP (hJ_sub J h)
        by_cases h7B : 7 ∈ B
        · have hiEJ : iE ∈ J := by
            rcases Finset.mem_biUnion.mp h7B with ⟨j, hj, h7j⟩; exact (hblk_uniq h7iE h7j) ▸ hj
          have hE := hJ_E11 J hJm hiEJ
          have hAsub := G8_L11_conf.ancIn_subset B (openIdx G8_L11_conf X P B)
          have h7X : 7 ∈ openIdx G8_L11_conf X P B := mem_openIdx8_iff.mpr ⟨h7B, Or.inl (Finset.mem_inter.mp h7X0).1⟩
          have h4A : 4 ∈ B → 4 ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B) := fun h =>
            G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn (openIdx8_sub_self X P B) h7X) (by decide)
          have h6A : 6 ∈ B → 6 ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B) := fun h =>
            G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn (openIdx8_sub_self X P B) h7X) (by decide)
          have h0_4 : 0 ∈ B → 4 ∈ B := fun h0B =>
            h4or0.elim (fun h4P => hlock hJm (Or.inl rfl) h0B h4P (by decide)) (fun h0nP => False.elim (h0nP (hJ_sub J h0B)))
          have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B) := fun h0B =>
            G8_L11_conf.ancIn_closed h0B (h4A (h0_4 h0B)) (by decide)
          have h3nA : 3 ∉ G8_L11_conf.ancIn B (openIdx G8_L11_conf X P B) := fun h => h3nB (hAsub h)
          have hcheck : ∀ p ∈ E11_pairs, 3 ∉ p.2 →
              (∀ b0 b4 b6 : Bool,
                (b0 = true → b4 = true ∧ 0 ∈ p.2) → (0 ∈ p.2 → b0 = true) →
                (b4 = true ↔ 4 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                (if b0 then (1 : ℤ) else 0) + (if b4 then -1 else 0) + (if b6 then 1 else 0) = 0) := by
            intro p hp
            simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE h3nA (decide (0 ∈ B)) (decide (4 ∈ B)) (decide (6 ∈ B))
            (fun h => ⟨by simp [h0_4 (of_decide_eq_true h)], h0A (of_decide_eq_true h)⟩)
            (fun h => decide_eq_true (hAsub h))
            ⟨fun h => h4A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => h6A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
          simpa using hc
        · have h6nB : 6 ∉ B := fun h6B => h7B (hlock hJm (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          have hinv := hJ_inv J hJm; unfold Inv11 at hinv
          rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P B)] at hinv
          have hpar := inv11Core_parents (openIdx8_sub_self X P B) hinv
          have h0iff4 : 0 ∈ B ↔ 4 ∈ B :=
            ⟨fun h0B => h4or0.elim (fun h4P => hlock hJm (Or.inl rfl) h0B h4P (by decide)) (fun h0nP => False.elim (h0nP (hJ_sub J h0B))),
             fun h4B => hpar.2.1 (mem_openIdx8_iff.mpr ⟨h4B, Or.inr ⟨7, Finset.mem_sdiff.mpr ⟨h7P, h7B⟩, by decide⟩⟩)⟩
          by_cases h0B : 0 ∈ B
          · simp [h0B, h0iff4.mp h0B, h6nB]
          · simp [h0B, mt h0iff4.mpr h0B, h6nB]
      · have hsum : ∑ v ∈ P, w v = (if 0 ∈ P then 1 else 0) + (if 4 ∈ P then -1 else 0) + (if 6 ∈ P then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]; exact hne
    -- Step 2.6: `3 ∈ X₀ → 0 ∈ P₀`, `4 ∈ X₀ → 0 ∈ P₀`, and conclude `(X₀, P₀) ∈ E11_pairs`!
    have h3X_imp_0 : 3 ∈ X₀ → 0 ∈ P₀ := fun h3X0 => by
      obtain ⟨i3, h3i3⟩ := hblk 3 (Finset.mem_inter.mp h3X0).2
      obtain ⟨J, hJ, hi3J⟩ := exists_mem_of_flipPath11 hr i3
      have h3o : 3 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
        mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i3, hi3J, h3i3⟩, Or.inl (Finset.mem_inter.mp h3X0).1⟩
      have hinv := hJ_inv J hJ; unfold Inv11 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv
      exact G8_L11_conf.ancIn_closed (hJ_sub J ((inv11Core_parents (openIdx8_sub_self X P (J.biUnion S)) hinv).1 h3o))
        (G8_L11_conf.subset_ancIn Finset.inter_subset_right h3X0) (by decide)
    have h4X_imp_0 : 4 ∈ X₀ → 0 ∈ P₀ := fun h4X0 => by
      obtain ⟨i4, h4i4⟩ := hblk 4 (Finset.mem_inter.mp h4X0).2
      obtain ⟨J, hJ, hi4J⟩ := exists_mem_of_flipPath11 hr i4
      have h4o : 4 ∈ openIdx G8_L11_conf X P (J.biUnion S) :=
        mem_openIdx8_iff.mpr ⟨Finset.mem_biUnion.mpr ⟨i4, hi4J, h4i4⟩, Or.inl (Finset.mem_inter.mp h4X0).1⟩
      have hinv := hJ_inv J hJ; unfold Inv11 at hinv
      rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at hinv
      exact G8_L11_conf.ancIn_closed (hJ_sub J ((inv11Core_parents (openIdx8_sub_self X P (J.biUnion S)) hinv).2.1 h4o))
        (G8_L11_conf.subset_ancIn Finset.inter_subset_right h4X0) (by decide)
    have hX0_sub_P0 : X₀ ⊆ P₀ := G8_L11_conf.subset_ancIn Finset.inter_subset_right
    have h2nX0 : 2 ∉ X₀ := fun h => h2nP0 (hX0_sub_P0 h)
    have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔
        (v = 0 ∧ 0 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨
        (v = 5 ∧ 5 ∈ P₀) ∨ (v = 6 ∧ 6 ∈ P₀) ∨ v = 7 := fun v => by
      fin_cases v <;> simp [h1nP0, h2nP0, h7P0]
    have hmemX0 : ∀ v : Fin 8, v ∈ X₀ ↔ (v = 3 ∧ 3 ∈ X₀) ∨ (v = 4 ∧ 4 ∈ X₀) ∨ v = 7 := fun v => by
      fin_cases v <;> simp [hX0_not016.1, hX0_not016.2.1, hX0_not016.2.2, h2nX0, h5nX0, h7X0]
    -- Also note: `v ∈ {3, 4, 5, 6} → (v ∈ P ↔ v ∈ P₀)` and `0 ∈ P → (3 ∈ P₀ ∨ 4 ∈ P₀) → 0 ∈ P₀`!
    have hP_iff_P0 : ∀ v : Fin 8, (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → (v ∈ P ↔ v ∈ P₀) := fun v hv =>
      ⟨hv_in_P0 v hv, fun h => G8_L11_conf.ancIn_subset _ _ h⟩
    have h345_P0 : 3 ∈ P₀ ∨ 4 ∈ P₀ ∨ 5 ∈ P₀ := by
      obtain ⟨J, hJ, hiEJ⟩ := exists_mem_of_flipPath11 hr iE
      have hsub := G8_L11_conf.ancIn_subset (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S))
      rcases (e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h3 | h4 | h5
      · exact Or.inl (hv_in_P0 3 (Or.inl rfl) (hJ_sub J (hsub h3)))
      · exact Or.inr (Or.inl (hv_in_P0 4 (Or.inr (Or.inl rfl)) (hJ_sub J (hsub h4))))
      · exact Or.inr (Or.inr (hv_in_P0 5 (Or.inr (Or.inr (Or.inl rfl))) (hJ_sub J (hsub h5))))
    have h0P_iff : (3 ∈ P₀ ∨ 4 ∈ P₀) → (0 ∈ P ↔ 0 ∈ P₀) := fun h34 =>
      ⟨fun h0P => h34.elim (fun h3 => G8_L11_conf.ancIn_closed h0P h3 (by decide))
        (fun h4 => G8_L11_conf.ancIn_closed h0P h4 (by decide)),
       fun h0P0 => G8_L11_conf.ancIn_subset _ _ h0P0⟩
    unfold Inv11; right; right; change (X₀, P₀) ∈ E11_pairs
    by_cases h0 : 0 ∈ P₀
    · have h5 : 5 ∈ P₀ := h0_imp_5 h0
      have h34 := h0_imp_34 h0
      have h0P : 0 ∈ P := G8_L11_conf.ancIn_subset _ _ h0
      have h5P : 5 ∈ P := G8_L11_conf.ancIn_subset _ _ h5
      by_cases h3 : 3 ∈ P₀
      · have h3P : 3 ∈ P := G8_L11_conf.ancIn_subset _ _ h3
        have hm := hw_master (Or.inl h3P)
        have h6n : 6 ∉ P₀ := fun h6 => by
          have h6P : 6 ∈ P := G8_L11_conf.ancIn_subset _ _ h6
          simp [h0P, h3P, h5P, h6P] at hm
        by_cases h4 : 4 ∈ P₀
        · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
          by_cases h3X : 3 ∈ X₀ <;> by_cases h4X : 4 ∈ X₀
          · have hX0eq : X₀ = {3, 4, 7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
          · have hX0eq : X₀ = {3, 7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
          · have hX0eq : X₀ = {4, 7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
          · have hX0eq : X₀ = {7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
        · have h4X : 4 ∉ X₀ := fun h => h4 (hX0_sub_P0 h)
          have hP0eq : P₀ = {0, 3, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
          by_cases h3X : 3 ∈ X₀
          · have hX0eq : X₀ = {3, 7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
          · have hX0eq : X₀ = {7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
            rw [hX0eq, hP0eq]; decide
      · have h4 : 4 ∈ P₀ := h34.resolve_left h3
        have h3nP : 3 ∉ P := mt (hP_iff_P0 3 (Or.inl rfl)).mp h3
        have h4P : 4 ∈ P := G8_L11_conf.ancIn_subset _ _ h4
        have hm := hw_no3 h3nP (Or.inl h4P)
        have h6n : 6 ∉ P₀ := fun h6 => by
          have h6P : 6 ∈ P := G8_L11_conf.ancIn_subset _ _ h6
          simp [h0P, h4P, h6P] at hm
        have h3X : 3 ∉ X₀ := fun h => h3 (hX0_sub_P0 h)
        have hP0eq : P₀ = {0, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
        by_cases h4X : 4 ∈ X₀
        · have hX0eq : X₀ = {4, 7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
          rw [hX0eq, hP0eq]; decide
        · have hX0eq : X₀ = {7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
          rw [hX0eq, hP0eq]; decide
    · -- 0 ∉ P₀
      have h3X : 3 ∉ X₀ := fun h => h0 (h3X_imp_0 h)
      have h4X : 4 ∉ X₀ := fun h => h0 (h4X_imp_0 h)
      have hX0eq : X₀ = {7} := by ext v; rw [hmemX0 v]; fin_cases v <;> simp [h3X, h4X]
      by_cases h34 : 3 ∈ P₀ ∨ 4 ∈ P₀
      · have h0nP : 0 ∉ P := mt (h0P_iff h34).mp h0
        have hm := hw_master (Or.inr h0nP)
        by_cases h3 : 3 ∈ P₀
        · have h3P : 3 ∈ P := G8_L11_conf.ancIn_subset _ _ h3
          have h5n : 5 ∉ P₀ := fun h5 => by
            have h5P : 5 ∈ P := G8_L11_conf.ancIn_subset _ _ h5
            by_cases h6P : 6 ∈ P <;> simp [h0nP, h3P, h5P, h6P] at hm
          have h6n : 6 ∉ P₀ := fun h6 => by
            have h6P : 6 ∈ P := G8_L11_conf.ancIn_subset _ _ h6
            have h5nP : 5 ∉ P := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
            simp [h0nP, h3P, h5nP, h6P] at hm
          by_cases h4 : 4 ∈ P₀
          · have hP0eq : P₀ = {3, 4, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6n]
            rw [hX0eq, hP0eq]; decide
          · have hP0eq : P₀ = {3, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6n]
            rw [hX0eq, hP0eq]; decide
        · have h4 : 4 ∈ P₀ := h34.resolve_left h3
          have h3nP : 3 ∉ P := mt (hP_iff_P0 3 (Or.inl rfl)).mp h3
          have h4P : 4 ∈ P := G8_L11_conf.ancIn_subset _ _ h4
          have hn3 := hw_no3 h3nP (Or.inr h0nP)
          have h6 : 6 ∈ P₀ := by
            by_contra h6n; have h6nP : 6 ∉ P := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
            simp [h0nP, h4P, h6nP] at hn3
          have h6P : 6 ∈ P := G8_L11_conf.ancIn_subset _ _ h6
          have h5n : 5 ∉ P₀ := fun h5 => by
            have h5P : 5 ∈ P := G8_L11_conf.ancIn_subset _ _ h5
            simp [h0nP, h3nP, h5P, h6P] at hm
          have hP0eq : P₀ = {4, 6, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6]
          rw [hX0eq, hP0eq]; decide
      · push Not at h34
        have h5 : 5 ∈ P₀ := h345_P0.elim (fun h => False.elim (h34.1 h)) (fun h => h.resolve_left h34.2)
        have h3nP : 3 ∉ P := mt (hP_iff_P0 3 (Or.inl rfl)).mp h34.1
        have h4nP : 4 ∉ P := mt (hP_iff_P0 4 (Or.inr (Or.inl rfl))).mp h34.2
        have h6n : 6 ∉ P₀ := fun h6 => by
          obtain ⟨i6, h6i6⟩ := hblk 6 (G8_L11_conf.ancIn_subset _ _ h6)
          obtain ⟨J, hJ, hi6J⟩ := exists_mem_of_flipPath11 hr i6
          have h7J := hlock hJ (Or.inr (Or.inr rfl)) (Finset.mem_biUnion.mpr ⟨i6, hi6J, h6i6⟩) h7P (by decide)
          rcases Finset.mem_biUnion.mp h7J with ⟨j, hj, h7j⟩
          have hiEJ : iE ∈ J := (hblk_uniq h7iE h7j) ▸ hj
          have h6A := hJ_anc h6 (Finset.mem_biUnion.mpr ⟨i6, hi6J, h6i6⟩)
          rw [Finset.inter_eq_left.mpr (openIdx8_sub_self X P (J.biUnion S))] at h6A
          have hPeq := ((e11_props (hJ_E11 J hJ hiEJ)).2.2.2.2.2.2.2.2.2.1 h6A).2
          exact h4nP (hJ_sub J (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
        have hP0eq : P₀ = {5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h34.1, h34.2, h5, h6n]
        rw [hX0eq, hP0eq]; decide
  · -- Case 1: 7 ∉ P₀ → Clause 2!
    have h7nX0 : 7 ∉ X₀ := fun h => h7P0 (g8_mem_ancIn_7_iff.mpr h)
    have h6nP0 : 6 ∉ P₀ := fun h6 => (g8_mem_ancIn_6_imp h6).elim hX0_not016.2.2 h7nX0
    have hJ_cl2 : ∀ J ∈ 𝒥,
        (3 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) → 0 ∈ J.biUnion S) ∧
        (4 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) → 0 ∈ J.biUnion S) ∧
        (2 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) → 0 ∈ J.biUnion S ∧ 1 ∈ J.biUnion S) ∧
        (5 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) → 0 ∈ J.biUnion S ∧ 1 ∈ J.biUnion S) ∧
        (1 ∈ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) → 0 ∈ J.biUnion S) := by
      intro J hJ
      have h7nJ : 7 ∉ G8_L11_conf.ancIn (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S) :=
        fun h => h7nX0 ((h7_in_J (J := J)).mp h).1
      have hinv := hJ_inv J hJ; unfold Inv11 at hinv
      have hsub := G8_L11_conf.ancIn_subset (J.biUnion S) (openIdx G8_L11_conf X P (J.biUnion S) ∩ J.biUnion S)
      rcases hinv with h1 | ⟨_, _, _, _, h30, h40, h201, h501, h10, _⟩ | hE
      · rw [h1] at *; simp [g8_ancIn_empty]
      · exact ⟨fun h => hsub (h30 h), fun h => hsub (h40 h),
               fun h => ⟨hsub (h201 h).1, hsub (h201 h).2⟩,
               fun h => ⟨hsub (h501 h).1, hsub (h501 h).2⟩,
               fun h => hsub (h10 h)⟩
      · exact False.elim (h7nJ (e11_props hE).2.2.2.2.2.2.2.2.1)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      obtain ⟨i, hi⟩ := hblk 3 (G8_L11_conf.ancIn_subset _ _ h3)
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      exact G8_L11_conf.ancIn_closed (hJ_sub J ((hJ_cl2 J hJ).1 (hJ_anc h3 (Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩)))) h3 (by decide)
    have h40 : 4 ∈ P₀ → 0 ∈ P₀ := fun h4 => by
      obtain ⟨i, hi⟩ := hblk 4 (G8_L11_conf.ancIn_subset _ _ h4)
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      exact G8_L11_conf.ancIn_closed (hJ_sub J ((hJ_cl2 J hJ).2.1 (hJ_anc h4 (Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩)))) h4 (by decide)
    have h10 : 1 ∈ P₀ → 0 ∈ P₀ := fun h1m => by
      obtain ⟨i, hi⟩ := hblk 1 (G8_L11_conf.ancIn_subset _ _ h1m)
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      exact G8_L11_conf.ancIn_closed (hJ_sub J ((hJ_cl2 J hJ).2.2.2.2 (hJ_anc h1m (Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩)))) h1m (by decide)
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      obtain ⟨i, hi⟩ := hblk 2 (G8_L11_conf.ancIn_subset _ _ h2)
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      have h01 := (hJ_cl2 J hJ).2.2.1 (hJ_anc h2 (Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩))
      exact ⟨G8_L11_conf.ancIn_closed (hJ_sub J h01.1) h2 (by decide),
             G8_L11_conf.ancIn_closed (hJ_sub J h01.2) h2 (by decide)⟩
    have h501 : 5 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h5 => by
      obtain ⟨i, hi⟩ := hblk 5 (G8_L11_conf.ancIn_subset _ _ h5)
      obtain ⟨J, hJ, hiJ⟩ := exists_mem_of_flipPath11 hr i
      have h01 := (hJ_cl2 J hJ).2.2.2.1 (hJ_anc h5 (Finset.mem_biUnion.mpr ⟨i, hiJ, hi⟩))
      have h1m := G8_L11_conf.ancIn_closed (hJ_sub J h01.2) h5 (by decide)
      exact ⟨h10 h1m, h1m⟩
    have h0P0 : 0 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      have hxA : x ∈ P₀ := G8_L11_conf.subset_ancIn Finset.inter_subset_right hx
      fin_cases x
      · exact False.elim (hX0_not016.1 hx)
      · exact False.elim (hX0_not016.2.1 hx)
      · exact (h201 hxA).1
      · exact h30 hxA
      · exact h40 hxA
      · exact (h501 hxA).1
      · exact False.elim (h6nP0 hxA)
      · exact False.elim (h7P0 hxA)
    right; left
    exact ⟨h7P0, h6nP0, hX0_not016.1, hX0_not016.2.1, h30, h40, h201, h501, h10, h0P0⟩

/-- `r3` is an immediate 12-line corollary of `inv11_hg`! -/
private lemma inv11_r3 {A Mid L X : Finset (Fin 8)}
    (hAM : Disjoint A Mid) (hAL : Disjoint A L) (hML : Disjoint Mid L)
    (lAM : NoCrossLatent G8_L11_conf A Mid) (lAL : NoCrossLatent G8_L11_conf A L)
    (lML : NoCrossLatent G8_L11_conf Mid L)
    (h1 : Inv11 (openIdx G8_L11_conf X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid))
    (h2 : Inv11 (openIdx G8_L11_conf X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L))
    (h3 : Inv11 (openIdx G8_L11_conf X (A ∪ Mid ∪ L) Mid) Mid) :
    Inv11 X (A ∪ Mid ∪ L) := by
  let S : Fin 3 → Finset (Fin 8) := fun i => match i with | 0 => A | 1 => Mid | 2 => L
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
  have hP : BlockPartition G8_L11_conf S :=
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
  have hJ : ∀ J ∈ 𝒥, Inv11 (openIdx G8_L11_conf X (Finset.univ.biUnion S) (J.biUnion S)) (J.biUnion S) := by
    intro J hJ; rw [hU]; simp only [𝒥, Finset.mem_insert, Finset.mem_singleton] at hJ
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
    exact .head s1 (.head s2 (.single s3))
  rw [← hU]; exact inv11_hg hP hJ hpath

/-! #### 4E. Universal 1D `ℤ`-Weight Obstructions for `DynBlockOpSwap`, `MultiSplitLFS`, and `TwoSidedOpSwap` -/

private lemma prod_two_zpow {K : Type} [DecidableEq K] (S : Finset K) (w : K → ℤ) :
    (∏ i ∈ S, (2 : ℝ) ^ (w i)) = (2 : ℝ) ^ (∑ i ∈ S, w i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Universal 1D `ℤ`-Weight Obstruction for `DynBlockOpSwap` (`not_dynBlockOpSwap_of_weight`):**
If `w : K → ℤ` satisfies `∑ i ∈ S, w i = -1` for every `S ∈ ℱ`, no `DynBlockOpSwap` path exists! -/
theorem not_dynBlockOpSwap_of_weight {K : Type} [Fintype K] [DecidableEq K]
    {ℱ : Finset (Finset K)} (w : K → ℤ) (hS : ∀ S ∈ ℱ, ∑ i ∈ S, w i = -1)
    (hpath : Relation.ReflTransGen (DynBlockOpSwapStep ℱ)
      ⟨false, false, fun _ => false, []⟩ ⟨true, true, fun _ => true, []⟩) : False := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have heq := tensorDynBlockOpSwap_eq (I_A := Unit) (I := fun _ => Unit) ℱ
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ) ^ (-(∑ i : K, w i)))
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (2 : ℝ) ^ (w i))
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ))
    (fun _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [prod_two_zpow Finset.univ w, ← zpow_add₀ h2, neg_add_cancel, zpow_zero])
    (fun S hSm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (2 : ℝ) ^ (w i)), prod_two_zpow S w, hS S hSm]
      norm_num)
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_two_zpow Finset.univ w, ← mul_assoc, ← zpow_add₀ h2, neg_add_cancel, zpow_zero] at heq
  norm_num at heq

/-- **Universal 1D `ℤ`-Weight Obstruction for `MultiSplitLFS` (`not_multiSplitLFS_of_weight`):** -/
theorem not_multiSplitLFS_of_weight {K R : Type} [Fintype K] [DecidableEq K]
    [Fintype R] [DecidableEq R] {D : K → Finset R} {J : Finset K} {ℱ : Finset (Finset K)}
    (w : K → ℤ) (hS : ∀ S ∈ ℱ, ∑ i ∈ S, w i = -1) (hpath : MultiSplitLFSPath D J ℱ) : False := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have heq := tensorMultiSplitLFS_eq (I_A := fun _ : R => Unit) (I := fun _ => Unit) D J ℱ
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ) ^ (-(∑ i : K, w i)))
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (2 : ℝ) ^ (w i))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ))
    (fun _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [prod_two_zpow Finset.univ w, ← zpow_add₀ h2, neg_add_cancel, zpow_zero])
    (fun S hSm _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (2 : ℝ) ^ (w i)), prod_two_zpow S w, hS S hSm]
      norm_num)
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_two_zpow Finset.univ w, ← zpow_add₀ h2, neg_add_cancel, zpow_zero] at heq
  norm_num at heq

/-- **Universal 1D `ℤ`-Weight Obstruction for `TwoSidedOpSwap` (`not_twoSidedOpSwap_of_int_weight`):** -/
theorem not_twoSidedOpSwap_of_int_weight {K : Type} [Fintype K] [DecidableEq K]
    {𝒢 ℱ : Finset (Finset K)} (wK wE : ℤ) (w : K → ℤ)
    (hG : ∀ T ∈ 𝒢, wK + ∑ i ∈ T, w i = 0)
    (hF : ∀ S ∈ ℱ, (∑ i ∈ S, w i) + wE = 0)
    (htot : wK + (∑ i : K, w i) + wE ≠ 0)
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) : False := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have heq := tensorTwoSidedOpSwap_eq (Ix := fun _ => Unit) (Iy := fun _ => Unit) 𝒢 ℱ
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ) ^ wK)
    (fun _ _ _ => (1 : ℝ)) (fun i _ _ => (2 : ℝ) ^ (w i))
    (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ) ^ wE)
    (fun T hT _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, mul_one]
      rw [Finset.prod_coe_sort T (fun i => (2 : ℝ) ^ (w i)), prod_two_zpow T w,
        ← zpow_add₀ h2, hG T hT, zpow_zero])
    (fun S hS _ _ => by
      simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul]
      rw [Finset.prod_coe_sort S (fun i => (2 : ℝ) ^ (w i)), prod_two_zpow S w,
        ← zpow_add₀ h2, hF S hS, zpow_zero])
    hpath
  simp only [Fintype.sum_unique, Finset.prod_const_one, one_mul] at heq
  rw [prod_two_zpow Finset.univ w, ← zpow_add₀ h2, ← zpow_add₀ h2] at heq
  set n : ℤ := wK + (∑ i : K, w i) + wE
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have hlt : (2 : ℝ) ^ n < (2 : ℝ) ^ (0 : ℤ) := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hn
    rw [zpow_zero] at hlt; linarith
  · exact htot hn
  · have hgt : (2 : ℝ) ^ (0 : ℤ) < (2 : ℝ) ^ n := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hn
    rw [zpow_zero] at hgt; linarith

/-! #### 4F. Shared Structural Preservation for BOTH `tnMultiSplitLFS` (L7) & `tnDynBlockOpSwap` (L9) -/

set_option maxHeartbeats 600000 in
private lemma inv11_of_blockSwap_core {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset (Fin 8)} {F I : K → Finset (Fin 8)}
    {ℱ : Finset (Finset K)}
    (hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i, Disjoint F_A (F i)) (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (hF_FW : ∀ i, Disjoint (F i) F_W)
    (_hlFA_F : ∀ i, NoCrossLatent G8_L11_conf F_A (F i))
    (hlFA_FW : NoCrossLatent G8_L11_conf F_A F_W)
    (_hlF_F : ∀ i j, i ≠ j → NoCrossLatent G8_L11_conf (F i) (F j))
    (hlF_FW : ∀ i, NoCrossLatent G8_L11_conf (F i) F_W)
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i, Disjoint I_A (I i)) (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hI_IW : ∀ i, Disjoint (I i) I_W)
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (_hI_sub_PS : ∀ i, I i ⊆ F i ∪ F_W) (_hIW_sub_FW : I_W ⊆ F_W)
    (hdep_FA : (F_A ∪ paSet G8_L11_conf F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i, (F i ∪ paSet G8_L11_conf (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_FW : (F_W ∪ paSet G8_L11_conf F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK : Inv11 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F))
    (hS : ∀ S ∈ ℱ, Inv11 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W))
    (hne : ℱ.Nonempty)
    (hno_weight : ∀ w : K → ℤ, ¬ (∀ S ∈ ℱ, ∑ i ∈ S, w i = -1)) :
    Inv11 X_T P_T := by
  have hno_common : ∀ i₀ : K, ¬ (∀ S ∈ ℱ, i₀ ∈ S) := fun i₀ hall =>
    hno_weight (fun i => if i = i₀ then -1 else 0) fun S hSm => by
      simp [hall S hSm]
  set PK := F_A ∪ Finset.univ.biUnion F
  set Fall := Finset.univ.biUnion F
  set Iall := Finset.univ.biUnion I
  set M := P_T \ X_T
  have hPK_disj_FW : Disjoint PK F_W :=
    Finset.disjoint_union_left.mpr ⟨hFA_FW, Finset.disjoint_left.mpr fun v hv hvW => by
      rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩; exact Finset.disjoint_left.mp (hF_FW i) hvi hvW⟩
  have hPK_noLat_FW : NoCrossLatent G8_L11_conf PK F_W := by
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
  have hK' : Inv11Core (PK \ I_A) (G8_L11_conf.ancIn PK (PK \ I_A)) := by
    simpa [Inv11, Finset.inter_eq_left.mpr Finset.sdiff_subset] using hK
  have hS' : ∀ S ∈ ℱ, Inv11Core ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))) := fun S hSm => by
    simpa [Inv11, Finset.inter_eq_left.mpr Finset.sdiff_subset] using hS S hSm
  have hK_not016 := inv11_not_mem_X hK
  rw [Finset.inter_eq_left.mpr Finset.sdiff_subset] at hK_not016
  have hS_not016 : ∀ S ∈ ℱ, 0 ∉ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) ∧
      1 ∉ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) ∧
      6 ∉ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := fun S hSm => by
    have h := inv11_not_mem_X (hS S hSm)
    rwa [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h
  have hXT_not016 : 0 ∉ X_T ∧ 1 ∉ X_T ∧ 6 ∉ X_T := by
    have hmem : ∀ v ∈ X_T, v ∈ PK \ I_A ∨ v ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) := fun v hv => by
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub hv) with hPKv | hFWv
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hPKv, hXT_not_IA v hv⟩)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hFWv, hXT_not_IS S₀ v hv⟩)
    exact ⟨fun h => (hmem 0 h).elim hK_not016.1 (hS_not016 S₀ hS₀).1,
           fun h => (hmem 1 h).elim hK_not016.2.1 (hS_not016 S₀ hS₀).2.1,
           fun h => (hmem 6 h).elim hK_not016.2.2 (hS_not016 S₀ hS₀).2.2⟩
  have hFW_Ii_mem_XS : ∀ {v : Fin 8} {i₀ : K} {S : Finset K},
      v ∈ F_W → v ∈ I i₀ → i₀ ∉ S → v ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := by
    intro v i₀ S hvFW hvIi hiNotS
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hvFW, fun hIS => ?_⟩
    rcases Finset.mem_union.mp hIS with hSI | hIW
    · rcases Finset.mem_biUnion.mp hSI with ⟨j, hjS, hvIj⟩
      exact Finset.disjoint_left.mp (hI_I i₀ j (fun h => hiNotS (h ▸ hjS))) hvIi hvIj
    · exact Finset.disjoint_left.mp (hI_IW i₀) hvIi hIW
  have hFW_edge_PK : ∀ {u w : Fin 8}, u ∈ F_W → u ∈ M → w ∈ PK → G8_L11_conf.dir u w →
      ∃ i₀ : K, w ∈ F i₀ ∧ u ∈ I i₀ := by
    intro u w huFW huM hwPK huw
    rcases Finset.mem_union.mp hwPK with hwFA | hwFall
    · exfalso
      have huIA : u ∈ I_A := hdep_FA (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFA huw), huM⟩)
      exact Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK huIA) huFW
    · rcases Finset.mem_biUnion.mp hwFall with ⟨i₀, _, hwFi⟩
      have huAI := hdep_Fi i₀ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFi huw), huM⟩)
      have huIi : u ∈ I i₀ := (Finset.mem_union.mp huAI).resolve_left fun hIA =>
        Finset.disjoint_left.mp hPK_disj_FW (hIA_sub_PK hIA) huFW
      exact ⟨i₀, hwFi, huIi⟩
  have hnot_016_FW_to_PK : ∀ {u w : Fin 8}, (u = 0 ∨ u = 1 ∨ u = 6) →
      u ∈ F_W → w ∈ PK → G8_L11_conf.dir u w → False := by
    intro u w hu3 huFW hwPK huw
    have huM : u ∈ M := Finset.mem_sdiff.mpr ⟨hFW_sub_P huFW, by
      rcases hu3 with rfl | rfl | rfl; exact hXT_not016.1; exact hXT_not016.2.1; exact hXT_not016.2.2⟩
    obtain ⟨i₀, _, huIi⟩ := hFW_edge_PK huFW huM hwPK huw
    apply hno_common i₀; intro S hSm; by_contra hiNotS
    have huXS := hFW_Ii_mem_XS huFW huIi hiNotS
    rcases hu3 with rfl | rfl | rfl
    · exact (hS_not016 S hSm).1 huXS
    · exact (hS_not016 S hSm).2.1 huXS
    · exact (hS_not016 S hSm).2.2 huXS
  have hPK_edge_FW_mem_XK : ∀ {u w : Fin 8}, u ∈ PK → w ∈ F_W → G8_L11_conf.dir u w → u ∈ PK \ I_A := by
    intro u w huPK hwFW huw
    refine Finset.mem_sdiff.mpr ⟨huPK, fun huIA => ?_⟩
    have hmem := hdep_FW (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFW huw), hIA_sub_M huIA⟩)
    rcases Finset.mem_union.mp hmem with hIall | hIW
    · exact Finset.disjoint_left.mp hIA_disj_Iall huIA hIall
    · exact Finset.disjoint_left.mp hIA_IW huIA hIW
  -- Helper: if u ∈ F_W and u → w ∈ PK, then ∃ S ∈ ℱ, u ∈ X_S!
  have hFW_edge_PK_in_XS : ∀ {u w : Fin 8}, u ∈ F_W → w ∈ PK → G8_L11_conf.dir u w →
      ∃ S ∈ ℱ, u ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) := by
    intro u w huFW hwPK huw
    by_cases huXT : u ∈ X_T
    · exact ⟨S₀, hS₀, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ huFW, hXT_not_IS S₀ u huXT⟩⟩
    · obtain ⟨i₀, _, huIi⟩ := hFW_edge_PK huFW (Finset.mem_sdiff.mpr ⟨hFW_sub_P huFW, huXT⟩) hwPK huw
      have hex : ∃ S ∈ ℱ, i₀ ∉ S := by by_contra hall; push Not at hall; exact hno_common i₀ hall
      obtain ⟨S, hSm, hiNotS⟩ := hex
      exact ⟨S, hSm, hFW_Ii_mem_XS huFW huIi hiNotS⟩
  unfold Inv11; rw [Finset.inter_eq_left.mpr hX_sub]
  set P₀ := G8_L11_conf.ancIn P_T X_T
  by_cases hX0 : X_T = ∅
  · exact Or.inl hX0
  by_cases h7P0 : 7 ∈ P₀
  · have h7XT : 7 ∈ X_T := by
      have := g8_mem_ancIn_7_iff (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX_sub] at this; exact this.mp h7P0
    have h7P : 7 ∈ P_T := hX_sub h7XT
    rcases Finset.mem_union.mp (hF_part.symm ▸ h7P) with h7PK | h7FW
    · -- Subcase 2A: `7 ∈ PK`!
      have h7XK : 7 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨h7PK, hXT_not_IA 7 h7XT⟩
      have hK_E11 : (PK \ I_A, G8_L11_conf.ancIn PK (PK \ I_A)) ∈ E11_pairs := by
        rcases hK' with h1 | ⟨h7n, _⟩ | hE
        · rw [h1] at h7XK; exact False.elim (Finset.notMem_empty _ h7XK)
        · exact False.elim (h7n (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XK))
        · exact hE
      have hKp := e11_props hK_E11
      have h6nFW : 6 ∉ F_W := fun h6FW => hnot_016_FW_to_PK (Or.inr (Or.inr rfl)) h6FW h7PK (by decide)
      -- Helpers: u ∈ {3, 4} ∩ F_W → 0 ∈ F_W; 5 ∈ F_W → 0, 1 ∈ F_W
      have h3FW_0FW : 3 ∈ F_W → 0 ∈ F_W := fun h3FW => by
        obtain ⟨S, hSm, h3XS⟩ := hFW_edge_PK_in_XS h3FW h7PK (by decide)
        have h0PS := (inv11Core_parents Finset.sdiff_subset (hS' S hSm)).1 h3XS
        exact (Finset.mem_union.mp h0PS).resolve_left fun h0SF =>
          hK_not016.1 (hPK_edge_FW_mem_XK (Finset.mem_union_right _
            (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h0SF)) h3FW (by decide))
      have h4FW_0FW : 4 ∈ F_W → 0 ∈ F_W := fun h4FW => by
        obtain ⟨S, hSm, h4XS⟩ := hFW_edge_PK_in_XS h4FW h7PK (by decide)
        have h0PS := (inv11Core_parents Finset.sdiff_subset (hS' S hSm)).2.1 h4XS
        exact (Finset.mem_union.mp h0PS).resolve_left fun h0SF =>
          hK_not016.1 (hPK_edge_FW_mem_XK (Finset.mem_union_right _
            (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h0SF)) h4FW (by decide))
      have h5nFW : 5 ∉ F_W := fun h5FW => by
        obtain ⟨S, hSm, h5XS⟩ := hFW_edge_PK_in_XS h5FW h7PK (by decide)
        have ⟨h0PS, h1PS⟩ := (inv11Core_parents Finset.sdiff_subset (hS' S hSm)).2.2.2 h5XS
        have h1FW : 1 ∈ F_W := (Finset.mem_union.mp h1PS).resolve_left fun h1SF =>
          hK_not016.2.1 (hPK_edge_FW_mem_XK (Finset.mem_union_right _
            (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h1SF)) h5FW (by decide))
        have h0FW : 0 ∈ F_W := (Finset.mem_union.mp h0PS).resolve_left fun h0SF =>
          (g8_noCrossLatent_A hPK_noLat_FW 0 (Finset.mem_union_right _
            (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h0SF)) (Or.inl rfl) 1 h1FW).2.1 rfl
        have hsub := G8_L11_conf.ancIn_subset PK (PK \ I_A)
        rcases hKp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h3 | h4 | h5
        · exact hnot_016_FW_to_PK (Or.inl rfl) h0FW (hsub h3) (by decide)
        · exact hnot_016_FW_to_PK (Or.inl rfl) h0FW (hsub h4) (by decide)
        · exact hnot_016_FW_to_PK (Or.inr (Or.inl rfl)) h1FW (hsub h5) (by decide)
      -- Also `2 ∉ P₀` and `1 ∉ P₀`!
      have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
        have h2P : 2 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h2P0
        rcases Finset.mem_union.mp (hF_part.symm ▸ h2P) with h2PK | h2FW
        · by_cases h6PK : 6 ∈ PK
          · exact hKp.2.2.2.2.2.2.2.1 (G8_L11_conf.ancIn_closed h2PK
              (G8_L11_conf.ancIn_closed h6PK (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XK) (by decide)) (by decide))
          · have h6nP : 6 ∉ P_T := fun h6P => (Finset.mem_union.mp (hF_part.symm ▸ h6P)).elim h6PK h6nFW
            have h2XT : 2 ∈ X_T := by
              rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact (Finset.mem_inter.mp hv).1
              · exact False.elim (h6nP (g8_dir_from_2 hw.2.2 ▸ hw.2.1))
            exact hKp.2.2.1 (Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 h2XT⟩)
        · have h01nPK : 0 ∉ PK ∧ 1 ∉ PK :=
            ⟨fun h => (g8_noCrossLatent_A hPK_noLat_FW 0 h (Or.inl rfl) 2 h2FW).2.2 rfl,
             fun h => (g8_noCrossLatent_A hPK_noLat_FW 1 h (Or.inr (Or.inl rfl)) 2 h2FW).2.2 rfl⟩
          have h01FW : 0 ∈ F_W ∧ 1 ∈ F_W := by
            by_cases h2XT : 2 ∈ X_T
            · have h2XS : 2 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 h2XT⟩
              have ⟨h0PS, h1PS⟩ := (inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.2.1 h2XS
              exact ⟨(Finset.mem_union.mp h0PS).resolve_left fun h => h01nPK.1 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) h)),
                (Finset.mem_union.mp h1PS).resolve_left fun h => h01nPK.2 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S₀) h))⟩
            · have h6P : 6 ∈ P_T := by
                rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
                rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
                · exact False.elim (h2XT (Finset.mem_inter.mp hv).1)
                · exact g8_dir_from_2 hw.2.2 ▸ hw.2.1
              have h6PK : 6 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ h6P)).resolve_right h6nFW
              obtain ⟨S, hSm, h2XS⟩ := hFW_edge_PK_in_XS h2FW h6PK (by decide)
              have ⟨h0PS, h1PS⟩ := (inv11Core_parents Finset.sdiff_subset (hS' S hSm)).2.2.1 h2XS
              exact ⟨(Finset.mem_union.mp h0PS).resolve_left fun h => h01nPK.1 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h)),
                (Finset.mem_union.mp h1PS).resolve_left fun h => h01nPK.2 (Finset.mem_union_right _
                  (Finset.biUnion_subset_biUnion_of_subset_left F (Finset.subset_univ S) h))⟩
          have hsub := G8_L11_conf.ancIn_subset PK (PK \ I_A)
          rcases hKp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h3 | h4 | h5
          · exact hnot_016_FW_to_PK (Or.inl rfl) h01FW.1 (hsub h3) (by decide)
          · exact hnot_016_FW_to_PK (Or.inl rfl) h01FW.1 (hsub h4) (by decide)
          · exact hnot_016_FW_to_PK (Or.inr (Or.inl rfl)) h01FW.2 (hsub h5) (by decide)
      have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
        have h5P : 5 ∈ P_T := by
          rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
          · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
          · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
            · exact False.elim (h2nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
            · exact hw.2.1
        have h5PK : 5 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ h5P)).resolve_right h5nFW
        rcases Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h1P0) with h1PK | h1FW
        · exact hKp.2.2.2.2.2.2.1 (G8_L11_conf.ancIn_closed h1PK
            (G8_L11_conf.ancIn_closed h5PK (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XK) (by decide)) (by decide))
        · exact hnot_016_FW_to_PK (Or.inr (Or.inl rfl)) h1FW h5PK (by decide)
      -- Now split on whether `3 ∈ F_W ∨ 4 ∈ F_W`!
      by_cases h34FW : 3 ∈ F_W ∨ 4 ∈ F_W
      · have h0FW : 0 ∈ F_W := h34FW.elim h3FW_0FW h4FW_0FW
        have h3nPK : 3 ∉ PK := fun h => hnot_016_FW_to_PK (Or.inl rfl) h0FW h (by decide)
        have h4nPK : 4 ∉ PK := fun h => hnot_016_FW_to_PK (Or.inl rfl) h0FW h (by decide)
        have h5PK : 5 ∈ PK := by
          have hsub := G8_L11_conf.ancIn_subset PK (PK \ I_A)
          rcases hKp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h3 | h4 | h5
          · exact False.elim (h3nPK (hsub h3))
          · exact False.elim (h4nPK (hsub h4))
          · exact hsub h5
        have h6nPK : 6 ∉ PK := fun h6PK => by
          have h6A := G8_L11_conf.ancIn_closed h6PK (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XK) (by decide)
          have hPeq := (hKp.2.2.2.2.2.2.2.2.2.1 h6A).2
          exact h4nPK (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide))
        have h6nP0 : 6 ∉ P₀ := fun h => (Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h)).elim h6nPK h6nFW
        have h5P0 : 5 ∈ P₀ := G8_L11_conf.ancIn_closed (hPK_sub_P h5PK) h7P0 (by decide)
        have h34P0 : 3 ∈ P₀ ∨ 4 ∈ P₀ := h34FW.elim
          (fun h => Or.inl (G8_L11_conf.ancIn_closed (hFW_sub_P h) h7P0 (by decide)))
          (fun h => Or.inr (G8_L11_conf.ancIn_closed (hFW_sub_P h) h7P0 (by decide)))
        have h0P0 : 0 ∈ P₀ := h34P0.elim (fun h => G8_L11_conf.ancIn_closed (hFW_sub_P h0FW) h (by decide))
          (fun h => G8_L11_conf.ancIn_closed (hFW_sub_P h0FW) h (by decide))
        have h5nXT : 5 ∉ X_T := fun h5XT => hKp.2.2.2.1 (Finset.mem_sdiff.mpr ⟨h5PK, hXT_not_IA 5 h5XT⟩)
        have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G8_L11_conf.subset_ancIn hX_sub h)
        have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔
            v = 0 ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨ v = 5 ∨ v = 7 := fun v => by
          fin_cases v <;> simp [h0P0, h1nP0, h2nP0, h5P0, h6nP0, h7P0]
        have hmemXT : ∀ v : Fin 8, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 7 := fun v => by
          fin_cases v <;> simp [hXT_not016.1, hXT_not016.2.1, hXT_not016.2.2, h2nXT, h5nXT, h7XT]
        right; right; change (X_T, P₀) ∈ E11_pairs
        by_cases h3 : 3 ∈ P₀ <;> by_cases h4 : 4 ∈ P₀
        · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h3, h4]
          by_cases h3X : 3 ∈ X_T <;> by_cases h4X : 4 ∈ X_T
          · have : X_T = {3, 4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
        · have h4X : 4 ∉ X_T := fun h => h4 (G8_L11_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {0, 3, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h3, h4]
          by_cases h3X : 3 ∈ X_T
          · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
        · have h3X : 3 ∉ X_T := fun h => h3 (G8_L11_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {0, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h3, h4]
          by_cases h4X : 4 ∈ X_T
          · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
        · exact False.elim (h34P0.elim h3 h4)
      · -- Neither `3` nor `4` is in `F_W` → ALL of `P₀` lies in `PK`, so `(X_T, P₀) = (PK \ I_A, ancIn PK (PK \ I_A))`!
        push Not at h34FW
        have hP0_sub_PK : P₀ ⊆ PK := fun v hv => by
          have hvP := G8_L11_conf.ancIn_subset _ _ hv
          rcases Finset.mem_union.mp (hF_part.symm ▸ hvP) with hvPK | hvFW
          · exact hvPK
          · exfalso; fin_cases v
            · rcases G8_L11_conf.mem_ancIn_iff.mp hv with ⟨x, hx, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
              · exact hXT_not016.1 (Finset.mem_inter.mp hx).1
              · rcases g8_dir_from_0 hw.2.2 with rfl | rfl | rfl | rfl
                · exact h1nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨x, hx, hw.2.1, hp'⟩)
                · exact h2nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨x, hx, hw.2.1, hp'⟩)
                · exact hnot_016_FW_to_PK (Or.inl rfl) hvFW ((Finset.mem_union.mp (hF_part.symm ▸ hw.2.1)).resolve_right h34FW.1) (by decide)
                · exact hnot_016_FW_to_PK (Or.inl rfl) hvFW ((Finset.mem_union.mp (hF_part.symm ▸ hw.2.1)).resolve_right h34FW.2) (by decide)
            · exact h1nP0 hv
            · exact h2nP0 hv
            · exact h34FW.1 hvFW
            · exact h34FW.2 hvFW
            · exact h5nFW hvFW
            · exact h6nFW hvFW
            · exact Finset.disjoint_left.mp hPK_disj_FW h7PK hvFW
        have hXT_sub_XK : X_T ⊆ PK \ I_A := fun v hv =>
          Finset.mem_sdiff.mpr ⟨hP0_sub_PK (G8_L11_conf.subset_ancIn hX_sub hv), hXT_not_IA v hv⟩
        have hP0_eq : P₀ = G8_L11_conf.ancIn PK X_T := by
          apply Finset.Subset.antisymm
          · intro u hu; rcases G8_L11_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
            have hlift : ∀ a, Relation.ReflTransGen (G8_L11_conf.dirIn P_T) a v →
                a ∈ PK ∧ Relation.ReflTransGen (G8_L11_conf.dirIn PK) a v := by
              intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
              | refl => exact ⟨hP0_sub_PK (G8_L11_conf.inter_subset_ancIn P_T X_T hv), .refl⟩
              | @head p q hpq hqv ih =>
                have hpPK := hP0_sub_PK (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hpq.1, .head hpq hqv⟩)
                exact ⟨hpPK, .head ⟨hpPK, ih.1, hpq.2.2⟩ ih.2⟩
            rcases hlift u hp with ⟨huPK, hpPK⟩
            exact G8_L11_conf.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
              hP0_sub_PK (G8_L11_conf.inter_subset_ancIn P_T X_T hv)⟩, huPK, hpPK⟩
          · exact g8_ancIn_mono_P hPK_sub_P
        have hr1 := inv11_r1 Finset.sdiff_subset hXT_sub_XK hK
        unfold Inv11 at hr1
        rw [Finset.inter_eq_left.mpr (hXT_sub_XK.trans Finset.sdiff_subset), ← hP0_eq] at hr1
        exact hr1
    · -- Subcase 2B: `7 ∈ F_W`!
      have hS_E11 : ∀ S ∈ ℱ, ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W),
          G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))) ∈ E11_pairs := by
        intro S hSm
        have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
        rcases hS' S hSm with h1 | ⟨h7n, _⟩ | hE
        · rw [h1] at h7XS; exact False.elim (Finset.notMem_empty _ h7XS)
        · exact False.elim (h7n (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS))
        · exact hE
      -- First check `6 ∈ P_T`: `6 ∉ PK` (since `6 → 7 ∈ F_W` puts `6 ∈ PK \ I_A`, impossible!)
      have h6nPK : 6 ∉ PK := fun h6PK => hK_not016.2.2 (hPK_edge_FW_mem_XK h6PK h7FW (by decide))
      by_cases h6FW : 6 ∈ F_W
      · -- Every `S ∈ ℱ` has `6 ∈ ancIn` → `({7}, {4, 6, 7})`!
        have hS_467 : ∀ S ∈ ℱ,
            ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) = {7} ∧
            G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) = {4, 6, 7} := by
          intro S hSm
          have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
          have h6A : 6 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
            G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h6FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide)
          exact (e11_props (hS_E11 S hSm)).2.2.2.2.2.2.2.2.2.1 h6A
        have h4FW : 4 ∈ F_W := by
          have h4PS0 : 4 ∈ S₀.biUnion F ∪ F_W := G8_L11_conf.ancIn_subset _ _ (by rw [(hS_467 S₀ hS₀).2]; decide)
          rcases Finset.mem_union.mp h4PS0 with h4SF | h4FW
          · exfalso; rcases Finset.mem_biUnion.mp h4SF with ⟨i₄, _, h4i₄⟩
            apply hno_common i₄; intro S hSm
            have h4PS : 4 ∈ S.biUnion F ∪ F_W := G8_L11_conf.ancIn_subset _ _ (by rw [(hS_467 S hSm).2]; decide)
            rcases Finset.mem_union.mp h4PS with h4S | h4W
            · rcases Finset.mem_biUnion.mp h4S with ⟨j, hjS, h4j⟩
              have hij : j = i₄ := by by_contra hne; exact Finset.disjoint_left.mp (hF_F j i₄ hne) h4j h4i₄
              exact hij ▸ hjS
            · exact False.elim (Finset.disjoint_left.mp (hF_FW i₄) h4i₄ h4W)
          · exact h4FW
        -- Now `0 ∉ PK` (`0 → 4 ∈ F_W`), `2 ∉ PK` (`2 → 6 ∈ F_W → 0 ∈ PK`), `3, 5 ∉ PK` (`3/5 → 7 ∈ F_W → 0 ∈ PK`),
        -- and `0, 1, 2, 3, 5 ∉ F_W` (else in `ancIn P_{S₀} = {4, 6, 7}`)!
        have h0nPK : 0 ∉ PK := fun h0PK => hK_not016.1 (hPK_edge_FW_mem_XK h0PK h4FW (by decide))
        have h2nPK : 2 ∉ PK := fun h2PK => h0nPK ((inv11Core_parents Finset.sdiff_subset hK').2.2.1 (hPK_edge_FW_mem_XK h2PK h6FW (by decide))).1
        have h3nPK : 3 ∉ PK := fun h3PK => h0nPK ((inv11Core_parents Finset.sdiff_subset hK').1 (hPK_edge_FW_mem_XK h3PK h7FW (by decide)))
        have h5nPK : 5 ∉ PK := fun h5PK => h0nPK ((inv11Core_parents Finset.sdiff_subset hK').2.2.2 (hPK_edge_FW_mem_XK h5PK h7FW (by decide))).1
        have h7XS0 : 7 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S₀ 7 h7XT⟩
        have h0nFW : 0 ∉ F_W := fun h => absurd (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h4FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by decide))
          (by rw [(hS_467 S₀ hS₀).2]; decide)
        have h2nFW : 2 ∉ F_W := fun h => absurd (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h6FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by decide))
          (by rw [(hS_467 S₀ hS₀).2]; decide)
        have h3nFW : 3 ∉ F_W := fun h => absurd (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h)
          (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by rw [(hS_467 S₀ hS₀).2]; decide)
        have h5nFW : 5 ∉ F_W := fun h => absurd (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h)
          (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by rw [(hS_467 S₀ hS₀).2]; decide)
        have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
          rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
          · exact hXT_not016.2.1 (Finset.mem_inter.mp hv).1
          · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
            · exact (Finset.mem_union.mp (hF_part.symm ▸ hw.2.1)).elim h2nPK h2nFW
            · exact (Finset.mem_union.mp (hF_part.symm ▸ hw.2.1)).elim h5nPK h5nFW
        have h4nXT : 4 ∉ X_T := fun h4XT => absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩)
          (by rw [(hS_467 S₀ hS₀).1]; decide)
        have hXTeq : X_T = {7} := by
          ext v; constructor
          · intro hv; have hvP := hX_sub hv
            fin_cases v
            · exact False.elim (hXT_not016.1 hv)
            · exact False.elim (hXT_not016.2.1 hv)
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h2nPK h2nFW)
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h3nPK h3nFW)
            · exact False.elim (h4nXT hv)
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h5nPK h5nFW)
            · exact False.elim (hXT_not016.2.2 hv)
            · decide
          · intro hv; rw [Finset.mem_singleton.mp hv]; exact h7XT
        have hP0eq : P₀ = {4, 6, 7} := by
          apply Finset.Subset.antisymm
          · intro v hv; have hvP := G8_L11_conf.ancIn_subset _ _ hv
            fin_cases v
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h0nPK h0nFW)
            · exact False.elim (h1nP0 hv)
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h2nPK h2nFW)
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h3nPK h3nFW)
            · decide
            · exact False.elim ((Finset.mem_union.mp (hF_part.symm ▸ hvP)).elim h5nPK h5nFW)
            · decide
            · decide
          · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact G8_L11_conf.ancIn_closed (hFW_sub_P h4FW) h7P0 (by decide)
            · exact G8_L11_conf.ancIn_closed (hFW_sub_P h6FW) h7P0 (by decide)
            · exact h7P0
        right; right; change (X_T, P₀) ∈ E11_pairs; rw [hXTeq, hP0eq]; decide
      · -- `6 ∉ P_T` (so `6 ∉ P₀`!)!
        have h6nP : 6 ∉ P_T := fun h => (Finset.mem_union.mp (hF_part.symm ▸ h)).elim h6nPK h6FW
        have h6nP0 : 6 ∉ P₀ := fun h => h6nP (G8_L11_conf.ancIn_subset _ _ h)
        -- Key weight kill: if `0 ∉ S.biUnion F ∪ F_W` for ALL `S ∈ ℱ` (i.e., `0 ∈ F_A ∨ 0 ∉ P_T`),
        -- AND `3, 5 ∉ F_W`, then `w(i) = -(if 3 ∈ F i then 1 else 0) - (if 5 ∈ F i then 1 else 0)` kills `ℱ`!
        have hnot_0FA_35nFW : (0 ∉ F_W ∧ ∀ i, 0 ∉ F i) → 3 ∉ F_W → 5 ∉ F_W → False := fun h0n h3n h5n => by
          refine hno_weight (fun i => (if 3 ∈ F i then (-1 : ℤ) else 0) + (if 5 ∈ F i then -1 else 0)) fun S hSm => ?_
          have hE := hS_E11 S hSm
          have h0nPS : 0 ∉ S.biUnion F ∪ F_W := fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact h0n.2 i hi
            · exact h0n.1 h2
          have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
          have h0nA : 0 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
            fun h => h0nPS (G8_L11_conf.ancIn_subset _ _ h)
          have h6nA : 6 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
            fun h => h6nP (hPS_sub_P S (G8_L11_conf.ancIn_subset _ _ h))
          have h3iff : 3 ∈ S.biUnion F ↔ 3 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
            ⟨fun h => G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide),
             fun h => (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h)).resolve_right h3n⟩
          have h5iff : 5 ∈ S.biUnion F ↔ 5 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
            ⟨fun h => G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide),
             fun h => (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h)).resolve_right h5n⟩
          have hsum3 : (∑ i ∈ S, if 3 ∈ F i then (-1 : ℤ) else 0) = if 3 ∈ S.biUnion F then -1 else 0 := by
            by_cases h3S : 3 ∈ S.biUnion F
            · rcases Finset.mem_biUnion.mp h3S with ⟨i₀, hi₀S, h3i₀⟩
              rw [if_pos h3S, Finset.sum_eq_single i₀]
              · simp [h3i₀]
              · intro j _ hjne; exact if_neg fun h3j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h3j h3i₀
              · intro h; exact False.elim (h hi₀S)
            · rw [if_neg h3S]; exact Finset.sum_eq_zero fun i hiS => if_neg fun h => h3S (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
          have hsum5 : (∑ i ∈ S, if 5 ∈ F i then (-1 : ℤ) else 0) = if 5 ∈ S.biUnion F then -1 else 0 := by
            by_cases h5S : 5 ∈ S.biUnion F
            · rcases Finset.mem_biUnion.mp h5S with ⟨i₀, hi₀S, h5i₀⟩
              rw [if_pos h5S, Finset.sum_eq_single i₀]
              · simp [h5i₀]
              · intro j _ hjne; exact if_neg fun h5j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h5j h5i₀
              · intro h; exact False.elim (h hi₀S)
            · rw [if_neg h5S]; exact Finset.sum_eq_zero fun i hiS => if_neg fun h => h5S (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
          rw [Finset.sum_add_distrib, hsum3, hsum5]
          have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 6 ∉ p.2 →
              (if 3 ∈ p.2 then (-1 : ℤ) else 0) + (if 5 ∈ p.2 then -1 else 0) = -1 := by
            intro p hp
            simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE h0nA h6nA
          by_cases h3 : 3 ∈ S.biUnion F <;> by_cases h5 : 5 ∈ S.biUnion F <;>
            simp [h3, h5, h3iff.mp, h5iff.mp, mt h3iff.mpr, mt h5iff.mpr] at hc ⊢
        -- Check `0 ∈ F_A ∨ 0 ∉ P_T` vs `0 ∈ F i₀` vs `0 ∈ F_W`!
        have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
          have h5P : 5 ∈ P_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
            · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
            · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
              · exfalso
                rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
                · -- 2 ∈ X_T: if 2 ∈ F_W, impossible in E11_pairs (2 ∉ P); if 2 ∈ PK, then 1 ∈ PK (NoCrossLatent)!
                  have h2P := (Finset.mem_inter.mp hv).2
                  rcases Finset.mem_union.mp (hF_part.symm ▸ h2P) with h2PK | h2FW
                  · have h2XK : 2 ∈ PK \ I_A := Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 (Finset.mem_inter.mp hv).1⟩
                    have h01PK := (inv11Core_parents Finset.sdiff_subset hK').2.2.1 h2XK
                    -- 0 ∈ PK, so if 0 ∈ F i₀ then i₀ ∈ S ⇒ 1 ∈ F i₀ ⇒ 1 ∈ P_S impossible? Wait: check 1 ∈ P_S!
                    -- Actually if 0, 1, 2 ∈ PK, then 3, 4, 5 ∉ F_W (else 0/1 → 3/4/5 puts 0/1 ∈ PK \ I_A)!
                    have h3nFW : 3 ∉ F_W := fun h => hK_not016.1 (hPK_edge_FW_mem_XK h01PK.1 h (by decide))
                    have h5nFW : 5 ∉ F_W := fun h => hK_not016.2.1 (hPK_edge_FW_mem_XK h01PK.2 h (by decide))
                    have h0nFW : 0 ∉ F_W := fun h => Finset.disjoint_left.mp hPK_disj_FW h01PK.1 h
                    -- Also 0 ∉ F i (else 1 ∈ F i by NoCrossLatent; wait: what if 0 ∈ F i₀ and 5 ∈ F_W? Already h5nFW!)
                    -- If 0 ∈ F i₀: any S with i₀ ∈ S has 0, 2 ∈ P_S, and 2 ∈ X_T puts 2 ∈ X_S, impossible in E11_pairs!
                    -- So i₀ ∉ S for ALL S ∈ ℱ → 0 ∉ S.biUnion F ∪ F_W for ALL S ∈ ℱ → weight kill!
                    refine hno_weight (fun i => (if 3 ∈ F i then (-1 : ℤ) else 0) + (if 5 ∈ F i then -1 else 0)) fun S hSm => ?_
                    have h0nPS : 0 ∉ S.biUnion F ∪ F_W := fun h => by
                      rcases Finset.mem_union.mp h with hS | hW
                      · rcases Finset.mem_biUnion.mp hS with ⟨i₀, hi₀S, h0i₀⟩
                        have h2i₀ : 2 ∈ F i₀ := by
                          rcases Finset.mem_union.mp h2PK with h2FA | h2Fall
                          · exact False.elim ((g8_noCrossLatent_A (_hlFA_F i₀) 2 h2FA (Or.inr (Or.inr rfl)) 0 h0i₀).1 rfl)
                          · rcases Finset.mem_biUnion.mp h2Fall with ⟨j, _, h2j⟩
                            have hij : j = i₀ := by by_contra hne; exact (g8_noCrossLatent_A (_hlF_F j i₀ hne) 2 h2j (Or.inr (Or.inr rfl)) 0 h0i₀).1 rfl
                            exact hij ▸ h2j
                        have h2XS : 2 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, hi₀S, h2i₀⟩), hXT_not_IS S 2 (Finset.mem_inter.mp hv).1⟩
                        exact (e11_props (hS_E11 S hSm)).2.2.1 h2XS
                      · exact h0nFW hW
                    have hE := hS_E11 S hSm
                    have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
                    have h0nA : 0 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                      fun h => h0nPS (G8_L11_conf.ancIn_subset _ _ h)
                    have h6nA : 6 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                      fun h => h6nP (hPS_sub_P S (G8_L11_conf.ancIn_subset _ _ h))
                    have h3iff : 3 ∈ S.biUnion F ↔ 3 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                      ⟨fun h => G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide),
                       fun h => (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h)).resolve_right h3nFW⟩
                    have h5iff : 5 ∈ S.biUnion F ↔ 5 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                      ⟨fun h => G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide),
                       fun h => (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h)).resolve_right h5nFW⟩
                    have hsum3 : (∑ i ∈ S, if 3 ∈ F i then (-1 : ℤ) else 0) = if 3 ∈ S.biUnion F then -1 else 0 := by
                      by_cases h3S : 3 ∈ S.biUnion F
                      · rcases Finset.mem_biUnion.mp h3S with ⟨i₀, hi₀S, h3i₀⟩
                        rw [if_pos h3S, Finset.sum_eq_single i₀]
                        · simp [h3i₀]
                        · intro j _ hjne; exact if_neg fun h3j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h3j h3i₀
                        · intro h; exact False.elim (h hi₀S)
                      · rw [if_neg h3S]; exact Finset.sum_eq_zero fun i hiS => if_neg fun h => h3S (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
                    have hsum5 : (∑ i ∈ S, if 5 ∈ F i then (-1 : ℤ) else 0) = if 5 ∈ S.biUnion F then -1 else 0 := by
                      by_cases h5S : 5 ∈ S.biUnion F
                      · rcases Finset.mem_biUnion.mp h5S with ⟨i₀, hi₀S, h5i₀⟩
                        rw [if_pos h5S, Finset.sum_eq_single i₀]
                        · simp [h5i₀]
                        · intro j _ hjne; exact if_neg fun h5j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h5j h5i₀
                        · intro h; exact False.elim (h hi₀S)
                      · rw [if_neg h5S]; exact Finset.sum_eq_zero fun i hiS => if_neg fun h => h5S (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
                    rw [Finset.sum_add_distrib, hsum3, hsum5]
                    have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 6 ∉ p.2 →
                        (if 3 ∈ p.2 then (-1 : ℤ) else 0) + (if 5 ∈ p.2 then -1 else 0) = -1 := by
                      intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
                      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    have hc := hcheck _ hE h0nA h6nA
                    by_cases h3 : 3 ∈ S.biUnion F <;> by_cases h5 : 5 ∈ S.biUnion F <;>
                      simp [h3, h5, h3iff.mp, h5iff.mp, mt h3iff.mpr, mt h5iff.mpr] at hc ⊢
                  · exact (e11_props (hS_E11 S₀ hS₀)).2.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 (Finset.mem_inter.mp hv).1⟩)
                · exact h6nP (g8_dir_from_2 hz.2.2 ▸ hz.2.1)
              · exact hw.2.1
          -- Now `1 ∈ P₀` and `5 ∈ P_T`!
          have h1P : 1 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h1P0
          rcases Finset.mem_union.mp (hF_part.symm ▸ h1P) with h1PK | h1FW
          · have h5nFW : 5 ∉ F_W := fun h5FW => hK_not016.2.1 (hPK_edge_FW_mem_XK h1PK h5FW (by decide))
            have h5PK : 5 ∈ PK := (Finset.mem_union.mp (hF_part.symm ▸ h5P)).resolve_right h5nFW
            have h0PK : 0 ∈ PK := ((inv11Core_parents Finset.sdiff_subset hK').2.2.2 (hPK_edge_FW_mem_XK h5PK h7FW (by decide))).1
            have h3nFW : 3 ∉ F_W := fun h3FW => hK_not016.1 (hPK_edge_FW_mem_XK h0PK h3FW (by decide))
            have h0nFW : 0 ∉ F_W := fun h => Finset.disjoint_left.mp hPK_disj_FW h0PK h
            -- `0` cannot be in `S.biUnion F` for any `S ∈ ℱ` (because `1` would be in the same `F i` by NoCrossLatent,
            -- and `5` would either be in `S.biUnion F` giving `1 → 5 → 7` in `ancIn P_S`, impossible, or `5 ∉ S.biUnion F`
            -- so `0 ∈ P_S` without `5`, impossible in `E11_pairs`!)
            refine hno_weight (fun i => (if 3 ∈ F i then (-1 : ℤ) else 0) + (if 5 ∈ F i then -1 else 0)) fun S hSm => ?_
            have h0nPS : 0 ∉ S.biUnion F ∪ F_W := fun h => by
              rcases Finset.mem_union.mp h with hS | hW
              · rcases Finset.mem_biUnion.mp hS with ⟨i₀, hi₀S, h0i₀⟩
                have h1i₀ : 1 ∈ F i₀ := by
                  rcases Finset.mem_union.mp h1PK with h1FA | h1Fall
                  · exact False.elim ((g8_noCrossLatent_A (_hlFA_F i₀) 1 h1FA (Or.inr (Or.inl rfl)) 0 h0i₀).1 rfl)
                  · rcases Finset.mem_biUnion.mp h1Fall with ⟨j, _, h1j⟩
                    have hij : j = i₀ := by by_contra hne; exact (g8_noCrossLatent_A (_hlF_F j i₀ hne) 1 h1j (Or.inr (Or.inl rfl)) 0 h0i₀).1 rfl
                    exact hij ▸ h1j
                have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
                have h5nS : 5 ∉ S.biUnion F := fun h5S =>
                  (e11_props (hS_E11 S hSm)).2.2.2.2.2.2.1
                    (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, hi₀S, h1i₀⟩))
                      (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h5S)
                        (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide)) (by decide))
                -- Since 5 ∉ S.biUnion F ∪ F_W, 0 ∉ ancIn P_S (else E11_pairs forces 5 ∈ ancIn P_S!)
                -- Wait: 0 ∈ F i₀ and 3 ∈ S.biUnion F ∨ 4 ∈ S.biUnion F? Wait: if 0 ∉ ancIn P_S, then 3,4 ∉ S.biUnion F!
                -- Since 5, 6 ∉ S.biUnion F ∪ F_W too, P_S has NO 3, 4, 5, contradicting E11_pairs!
                have h0nA : 0 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) := fun h0A =>
                  (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ ((e11_props (hS_E11 S hSm)).2.2.2.2.2.2.2.2.2.2.1 h0A).1)).elim h5nS h5nFW
                have h3nA : 3 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) := fun h3A =>
                  h0nA (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, hi₀S, h0i₀⟩)) h3A (by decide))
                have h4nA : 4 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) := fun h4A =>
                  h0nA (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₀, hi₀S, h0i₀⟩)) h4A (by decide))
                have h5nA : 5 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) := fun h5A =>
                  (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h5A)).elim h5nS h5nFW
                rcases (e11_props (hS_E11 S hSm)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h3 | h4 | h5
                · exact h3nA h3
                · exact h4nA h4
                · exact h5nA h5
              · exact h0nFW hW
            have hE := hS_E11 S hSm
            have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
            have h0nA : 0 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
              fun h => h0nPS (G8_L11_conf.ancIn_subset _ _ h)
            have h6nA : 6 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
              fun h => h6nP (hPS_sub_P S (G8_L11_conf.ancIn_subset _ _ h))
            have h3iff : 3 ∈ S.biUnion F ↔ 3 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
              ⟨fun h => G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide),
               fun h => (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h)).resolve_right h3nFW⟩
            have h5iff : 5 ∈ S.biUnion F ↔ 5 ∈ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
              ⟨fun h => G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS) (by decide),
               fun h => (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ h)).resolve_right h5nFW⟩
            have hsum3 : (∑ i ∈ S, if 3 ∈ F i then (-1 : ℤ) else 0) = if 3 ∈ S.biUnion F then -1 else 0 := by
              by_cases h3S : 3 ∈ S.biUnion F
              · rcases Finset.mem_biUnion.mp h3S with ⟨i₀, hi₀S, h3i₀⟩
                rw [if_pos h3S, Finset.sum_eq_single i₀]
                · simp [h3i₀]
                · intro j _ hjne; exact if_neg fun h3j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h3j h3i₀
                · intro h; exact False.elim (h hi₀S)
              · rw [if_neg h3S]; exact Finset.sum_eq_zero fun i hiS => if_neg fun h => h3S (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
            have hsum5 : (∑ i ∈ S, if 5 ∈ F i then (-1 : ℤ) else 0) = if 5 ∈ S.biUnion F then -1 else 0 := by
              by_cases h5S : 5 ∈ S.biUnion F
              · rcases Finset.mem_biUnion.mp h5S with ⟨i₀, hi₀S, h5i₀⟩
                rw [if_pos h5S, Finset.sum_eq_single i₀]
                · simp [h5i₀]
                · intro j _ hjne; exact if_neg fun h5j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h5j h5i₀
                · intro h; exact False.elim (h hi₀S)
              · rw [if_neg h5S]; exact Finset.sum_eq_zero fun i hiS => if_neg fun h => h5S (Finset.mem_biUnion.mpr ⟨i, hiS, h⟩)
            rw [Finset.sum_add_distrib, hsum3, hsum5]
            have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 6 ∉ p.2 →
                (if 3 ∈ p.2 then (-1 : ℤ) else 0) + (if 5 ∈ p.2 then -1 else 0) = -1 := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hc := hcheck _ hE h0nA h6nA
            by_cases h3 : 3 ∈ S.biUnion F <;> by_cases h5 : 5 ∈ S.biUnion F <;>
              simp [h3, h5, h3iff.mp, h5iff.mp, mt h3iff.mpr, mt h5iff.mpr] at hc ⊢
          · -- `1 ∈ F_W`: `5 ∉ PK` (`hnot_016_FW_to_PK`), so `5 ∈ F_W` → `1 → 5 → 7` puts `1 ∈ ancIn P_{S₀}`, impossible!
            have h5FW : 5 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ h5P)).resolve_left fun h5PK =>
              hnot_016_FW_to_PK (Or.inr (Or.inl rfl)) h1FW h5PK (by decide)
            have h7XS0 : 7 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S₀ 7 h7XT⟩
            exact (e11_props (hS_E11 S₀ hS₀)).2.2.2.2.2.2.1
              (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h1FW)
                (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h5FW)
                  (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by decide))
        -- Now `1 ∉ P₀`, `6 ∉ P₀`, hence `2 ∉ P₀` (since `2 → 6` impossible, and `2 ∈ X_T` gives `1 ∈ P₀`!) and `5 ∉ X_T`!
        have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
          have h2XT : 2 ∈ X_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · exact (Finset.mem_inter.mp hv).1
            · exact False.elim (h6nP (g8_dir_from_2 hw.2.2 ▸ hw.2.1))
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h2XT) with h2PK | h2FW
          · have h1PK := ((inv11Core_parents Finset.sdiff_subset hK').2.2.1 (Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 h2XT⟩)).2
            exact h1nP0 (G8_L11_conf.ancIn_closed (hPK_sub_P h1PK) h2P0 (by decide))
          · exact (e11_props (hS_E11 S₀ hS₀)).2.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 h2XT⟩)
        have h5nXT : 5 ∉ X_T := fun h5XT => by
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h5XT) with h5PK | h5FW
          · have h1PK := ((inv11Core_parents Finset.sdiff_subset hK').2.2.2 (Finset.mem_sdiff.mpr ⟨h5PK, hXT_not_IA 5 h5XT⟩)).2
            exact h1nP0 (G8_L11_conf.ancIn_closed (hPK_sub_P h1PK) (G8_L11_conf.subset_ancIn hX_sub h5XT) (by decide))
          · exact (e11_props (hS_E11 S₀ hS₀)).2.2.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h5FW, hXT_not_IS S₀ 5 h5XT⟩)
        -- Also `5 ∉ PK` (since `5 → 7 ∈ F_W` puts `5 ∈ PK \ I_A`, forcing `1 ∈ PK` → `1 ∈ P₀`, impossible!)!
        have h5nPK : 5 ∉ PK := fun h5PK => by
          have h1PK := ((inv11Core_parents Finset.sdiff_subset hK').2.2.2 (hPK_edge_FW_mem_XK h5PK h7FW (by decide))).2
          exact h1nP0 (G8_L11_conf.ancIn_closed (hPK_sub_P h1PK) (G8_L11_conf.ancIn_closed (hPK_sub_P h5PK) h7P0 (by decide)) (by decide))
        -- Look how tiny what remains is!! `1, 2, 6 ∉ P₀`, `5 ∉ PK`, `7 ∈ F_W`!
        -- Any `3 ∈ PK` or `4 ∈ PK` puts `3/4 ∈ PK \ I_A` → `0 ∈ PK`!
        have h3PK_0PK : 3 ∈ PK → 0 ∈ PK := fun h => (inv11Core_parents Finset.sdiff_subset hK').1 (hPK_edge_FW_mem_XK h h7FW (by decide))
        have h4PK_0PK : 4 ∈ PK → 0 ∈ PK := fun h => (inv11Core_parents Finset.sdiff_subset hK').2.1 (hPK_edge_FW_mem_XK h h7FW (by decide))
        have h3X_imp_0 : 3 ∈ X_T → 0 ∈ P₀ := fun h3XT => by
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h3XT) with h3PK | h3FW
          · exact G8_L11_conf.ancIn_closed (hPK_sub_P (h3PK_0PK h3PK)) (G8_L11_conf.subset_ancIn hX_sub h3XT) (by decide)
          · have h0PS := (inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h3FW, hXT_not_IS S₀ 3 h3XT⟩)
            exact G8_L11_conf.ancIn_closed (hPS_sub_P S₀ h0PS) (G8_L11_conf.subset_ancIn hX_sub h3XT) (by decide)
        have h4X_imp_0 : 4 ∈ X_T → 0 ∈ P₀ := fun h4XT => by
          rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h4XT) with h4PK | h4FW
          · exact G8_L11_conf.ancIn_closed (hPK_sub_P (h4PK_0PK h4PK)) (G8_L11_conf.subset_ancIn hX_sub h4XT) (by decide)
          · have h0PS := (inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩)
            exact G8_L11_conf.ancIn_closed (hPS_sub_P S₀ h0PS) (G8_L11_conf.subset_ancIn hX_sub h4XT) (by decide)
        have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔
            (v = 0 ∧ 0 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨ (v = 5 ∧ 5 ∈ P₀) ∨ v = 7 := fun v => by
          fin_cases v <;> simp [h1nP0, h2nP0, h6nP0, h7P0]
        have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G8_L11_conf.subset_ancIn hX_sub h)
        have hmemXT : ∀ v : Fin 8, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 7 := fun v => by
          fin_cases v <;> simp [hXT_not016.1, hXT_not016.2.1, hXT_not016.2.2, h2nXT, h5nXT, h7XT]
        have h0_imp_34 : 0 ∈ P₀ → 3 ∈ P₀ ∨ 4 ∈ P₀ := fun h0P0 => by
          rcases G8_L11_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
          · exact False.elim (hXT_not016.1 (Finset.mem_inter.mp hv).1)
          · rcases g8_dir_from_0 hw.2.2 with rfl | rfl | rfl | rfl
            · exact False.elim (h1nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
            · exact False.elim (h2nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
            · exact Or.inl (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
            · exact Or.inr (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
        right; right; change (X_T, P₀) ∈ E11_pairs
        by_cases h5 : 5 ∈ P₀
        · -- `5 ∈ P₀` → `5 ∈ F_W` (since `5 ∉ PK`)!
          have h5FW : 5 ∈ F_W := (Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h5)).resolve_left h5nPK
          have h7XS0 : 7 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S₀ 7 h7XT⟩
          by_cases h0 : 0 ∈ P₀
          · have h34 := h0_imp_34 h0
            by_cases h3 : 3 ∈ P₀ <;> by_cases h4 : 4 ∈ P₀
            · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5]
              by_cases h3X : 3 ∈ X_T <;> by_cases h4X : 4 ∈ X_T
              · have : X_T = {3, 4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
              · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
              · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
              · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
            · have h4X : 4 ∉ X_T := fun h => h4 (G8_L11_conf.subset_ancIn hX_sub h)
              have hP0eq : P₀ = {0, 3, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5]
              by_cases h3X : 3 ∈ X_T
              · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
              · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
            · have h3X : 3 ∉ X_T := fun h => h3 (G8_L11_conf.subset_ancIn hX_sub h)
              have hP0eq : P₀ = {0, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5]
              by_cases h4X : 4 ∈ X_T
              · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
              · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
                rw [this, hP0eq]; decide
            · exact False.elim (h34.elim h3 h4)
          · -- `5 ∈ F_W` and `0 ∉ P₀` → `3, 4 ∉ P₀` (since `3/4 ∈ PK → 0 ∈ PK → 0 ∈ P₀`, and `3/4 ∈ F_W` with `5 ∈ F_W` puts `3/4, 5 ∈ ancIn P_{S₀}`, forcing `0 ∈ P_{S₀} → 0 ∈ P₀`!)
            have h3n : 3 ∉ P₀ := fun h3 => by
              rcases Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h3) with h3PK | h3FW
              · exact h0 (G8_L11_conf.ancIn_closed (hPK_sub_P (h3PK_0PK h3PK)) h3 (by decide))
              · have h3A := G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h3FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)
                have h5A := G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h5FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)
                have hcheck : ∀ p ∈ E11_pairs, 3 ∈ p.2 → 5 ∈ p.2 → 0 ∈ p.2 := by
                  intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                exact h0 (G8_L11_conf.ancIn_closed (hPS_sub_P S₀ (G8_L11_conf.ancIn_subset _ _ (hcheck _ (hS_E11 S₀ hS₀) h3A h5A))) h3 (by decide))
            have h4n : 4 ∉ P₀ := fun h4 => by
              rcases Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h4) with h4PK | h4FW
              · exact h0 (G8_L11_conf.ancIn_closed (hPK_sub_P (h4PK_0PK h4PK)) h4 (by decide))
              · have h4A := G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h4FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)
                have h5A := G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h5FW) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)
                have hcheck : ∀ p ∈ E11_pairs, 4 ∈ p.2 → 5 ∈ p.2 → 0 ∈ p.2 := by
                  intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                exact h0 (G8_L11_conf.ancIn_closed (hPS_sub_P S₀ (G8_L11_conf.ancIn_subset _ _ (hcheck _ (hS_E11 S₀ hS₀) h4A h5A))) h4 (by decide))
            have h3X : 3 ∉ X_T := fun h => h3n (G8_L11_conf.subset_ancIn hX_sub h)
            have h4X : 4 ∉ X_T := fun h => h4n (G8_L11_conf.subset_ancIn hX_sub h)
            have hP0eq : P₀ = {5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3n, h4n, h5]
            have hXTeq : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [hXTeq, hP0eq]; decide
        · -- `5 ∉ P₀` (so `5 ∉ P_T`!): then `0 ∉ P₀` (because if `0 ∈ P_W` then `0 ∈ ancIn P_{S₀}` forces `5 ∈ P_T`!
          -- And if `0 ∈ F_A`, then `3, 4 ∉ F_W` so `hnot_0FA_35nFW` kills it! And if `0 ∈ F i₀`, then `i₀ ∉ S` for all `S`
          -- since `5 ∉ P_T` forbids `0 ∈ ancIn P_S`, and `3, 4 ∉ F_W` again kills by `w = δ_3`!)
          have h5nP : 5 ∉ P_T := fun h5P => h5 (G8_L11_conf.ancIn_closed h5P h7P0 (by decide))
          have h5nFW : 5 ∉ F_W := fun h => h5nP (hFW_sub_P h)
          have h0n : 0 ∉ P₀ := fun h0P0 => by
            have h0P := G8_L11_conf.ancIn_subset _ _ h0P0
            have h34 := h0_imp_34 h0P0
            rcases Finset.mem_union.mp (hF_part.symm ▸ h0P) with h0PK | h0FW
            · have h3nFW : 3 ∉ F_W := fun h => hK_not016.1 (hPK_edge_FW_mem_XK h0PK h (by decide))
              -- For EVERY `S ∈ ℱ`, `0 ∉ ancIn P_S` (since `5 ∉ P_T`!), so `3 ∈ S.biUnion F` uniquely satisfies `w(i) = -(if 3 ∈ F i then 1 else 0)`!
              refine hno_weight (fun i => if 3 ∈ F i then (-1 : ℤ) else 0) fun S hSm => ?_
              have h7XS : 7 ∈ (S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S 7 h7XT⟩
              have h5nA : 5 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                fun h => h5nP (hPS_sub_P S (G8_L11_conf.ancIn_subset _ _ h))
              have h6nA : 6 ∉ G8_L11_conf.ancIn (S.biUnion F ∪ F_W) ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) :=
                fun h => h6nP (hPS_sub_P S (G8_L11_conf.ancIn_subset _ _ h))
              have hcheck : ∀ p ∈ E11_pairs, 5 ∉ p.2 → 6 ∉ p.2 → 3 ∈ p.2 := by
                intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              have h3S : 3 ∈ S.biUnion F :=
                (Finset.mem_union.mp (G8_L11_conf.ancIn_subset _ _ (hcheck _ (hS_E11 S hSm) h5nA h6nA))).resolve_right h3nFW
              rcases Finset.mem_biUnion.mp h3S with ⟨i₀, hi₀S, h3i₀⟩
              rw [Finset.sum_eq_single i₀]
              · simp [h3i₀]
              · intro j _ hjne; exact if_neg fun h3j => Finset.disjoint_left.mp (hF_F j i₀ hjne) h3j h3i₀
              · intro h; exact False.elim (h hi₀S)
            · -- `0 ∈ F_W`: `3, 4 ∉ PK` (`hnot_016_FW_to_PK`), so `3 ∈ F_W ∨ 4 ∈ F_W` → `0 ∈ ancIn P_{S₀}` → `5 ∈ P_T`, impossible!
              have h34FW : 3 ∈ F_W ∨ 4 ∈ F_W := h34.elim
                (fun h3 => Or.inl ((Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h3)).resolve_left
                  fun h3PK => hnot_016_FW_to_PK (Or.inl rfl) h0FW h3PK (by decide)))
                (fun h4 => Or.inr ((Finset.mem_union.mp (hF_part.symm ▸ G8_L11_conf.ancIn_subset _ _ h4)).resolve_left
                  fun h4PK => hnot_016_FW_to_PK (Or.inl rfl) h0FW h4PK (by decide)))
              have h7XS0 : 7 ∈ (S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h7FW, hXT_not_IS S₀ 7 h7XT⟩
              have h0A : 0 ∈ G8_L11_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
                h34FW.elim
                  (fun h3 => G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h0FW)
                    (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h3) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by decide))
                  (fun h4 => G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h0FW)
                    (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ h4) (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7XS0) (by decide)) (by decide))
              exact h5nP (hPS_sub_P S₀ (G8_L11_conf.ancIn_subset _ _ ((e11_props (hS_E11 S₀ hS₀)).2.2.2.2.2.2.2.2.2.2.1 h0A).1))
          -- Now `0 ∉ P₀`, `5 ∉ P₀`, `6 ∉ P₀`: must have `3 ∈ P₀` (since `5, 6 ∉ P_{S₀}` forces `3 ∈ P_{S₀}`)!
          have h3P0 : 3 ∈ P₀ := by
            have h5nA : 5 ∉ G8_L11_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
              fun h => h5nP (hPS_sub_P S₀ (G8_L11_conf.ancIn_subset _ _ h))
            have h6nA : 6 ∉ G8_L11_conf.ancIn (S₀.biUnion F ∪ F_W) ((S₀.biUnion F ∪ F_W) \ (S₀.biUnion I ∪ I_W)) :=
              fun h => h6nP (hPS_sub_P S₀ (G8_L11_conf.ancIn_subset _ _ h))
            have hcheck : ∀ p ∈ E11_pairs, 5 ∉ p.2 → 6 ∉ p.2 → 3 ∈ p.2 := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            exact G8_L11_conf.ancIn_closed (hPS_sub_P S₀ (G8_L11_conf.ancIn_subset _ _ (hcheck _ (hS_E11 S₀ hS₀) h5nA h6nA))) h7P0 (by decide)
          have h3X : 3 ∉ X_T := fun h => h0n (h3X_imp_0 h)
          have h4X : 4 ∉ X_T := fun h => h0n (h4X_imp_0 h)
          have hXTeq : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          by_cases h4 : 4 ∈ P₀
          · have hP0eq : P₀ = {3, 4, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0n, h3P0, h4, h5]
            rw [hXTeq, hP0eq]; decide
          · have hP0eq : P₀ = {3, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0n, h3P0, h4, h5]
            rw [hXTeq, hP0eq]; decide
  · -- Case 1: `7 ∉ P₀` → Clause 2!
    have h7nXT : 7 ∉ X_T := fun h => h7P0 (G8_L11_conf.subset_ancIn hX_sub h)
    have h6nP0 : 6 ∉ P₀ := fun h6 => by
      have := g8_mem_ancIn_6_imp (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX_sub] at this
      exact (this h6).elim hXT_not016.2.2 h7nXT
    have hv_in_XT : ∀ u : Fin 8, (u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) → u ∈ P₀ → u ∈ X_T := fun u hu4 huP0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp huP0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact (Finset.mem_inter.mp hv).1
      · exfalso; have hwA : w ∈ P₀ := G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
        rcases hu4 with rfl | rfl | rfl | rfl
        · exact h6nP0 (g8_dir_from_2 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_3 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_4 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_5 hw.2.2 ▸ hwA)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      have h3XT := hv_in_XT 3 (Or.inr (Or.inl rfl)) h3
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h3XT) with h3PK | h3FW
      · exact G8_L11_conf.ancIn_closed (hPK_sub_P ((inv11Core_parents Finset.sdiff_subset hK').1 (Finset.mem_sdiff.mpr ⟨h3PK, hXT_not_IA 3 h3XT⟩))) h3 (by decide)
      · exact G8_L11_conf.ancIn_closed (hPS_sub_P S₀ ((inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h3FW, hXT_not_IS S₀ 3 h3XT⟩))) h3 (by decide)
    have h40 : 4 ∈ P₀ → 0 ∈ P₀ := fun h4 => by
      have h4XT := hv_in_XT 4 (Or.inr (Or.inr (Or.inl rfl))) h4
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h4XT) with h4PK | h4FW
      · exact G8_L11_conf.ancIn_closed (hPK_sub_P ((inv11Core_parents Finset.sdiff_subset hK').2.1 (Finset.mem_sdiff.mpr ⟨h4PK, hXT_not_IA 4 h4XT⟩))) h4 (by decide)
      · exact G8_L11_conf.ancIn_closed (hPS_sub_P S₀ ((inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h4FW, hXT_not_IS S₀ 4 h4XT⟩))) h4 (by decide)
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      have h2XT := hv_in_XT 2 (Or.inl rfl) h2
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h2XT) with h2PK | h2FW
      · have h01 := (inv11Core_parents Finset.sdiff_subset hK').2.2.1 (Finset.mem_sdiff.mpr ⟨h2PK, hXT_not_IA 2 h2XT⟩)
        exact ⟨G8_L11_conf.ancIn_closed (hPK_sub_P h01.1) h2 (by decide), G8_L11_conf.ancIn_closed (hPK_sub_P h01.2) h2 (by decide)⟩
      · have h01 := (inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.2.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h2FW, hXT_not_IS S₀ 2 h2XT⟩)
        exact ⟨G8_L11_conf.ancIn_closed (hPS_sub_P S₀ h01.1) h2 (by decide), G8_L11_conf.ancIn_closed (hPS_sub_P S₀ h01.2) h2 (by decide)⟩
    have h501 : 5 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h5 => by
      have h5XT := hv_in_XT 5 (Or.inr (Or.inr (Or.inr rfl))) h5
      rcases Finset.mem_union.mp (hF_part.symm ▸ hX_sub h5XT) with h5PK | h5FW
      · have h01 := (inv11Core_parents Finset.sdiff_subset hK').2.2.2 (Finset.mem_sdiff.mpr ⟨h5PK, hXT_not_IA 5 h5XT⟩)
        have h1P0 := G8_L11_conf.ancIn_closed (hPK_sub_P h01.2) h5 (by decide)
        exact ⟨G8_L11_conf.ancIn_closed (hPK_sub_P h01.1) h1P0 (by decide), h1P0⟩
      · have h01 := (inv11Core_parents Finset.sdiff_subset (hS' S₀ hS₀)).2.2.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h5FW, hXT_not_IS S₀ 5 h5XT⟩)
        have h1P0 := G8_L11_conf.ancIn_closed (hPS_sub_P S₀ h01.2) h5 (by decide)
        exact ⟨G8_L11_conf.ancIn_closed (hPS_sub_P S₀ h01.1) h1P0 (by decide), h1P0⟩
    have h10 : 1 ∈ P₀ → 0 ∈ P₀ := fun h1P0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
      · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
        · exact (h201 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)).1
        · exact (h501 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)).1
    have h0P0 : 0 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
      have hxA : x ∈ P₀ := G8_L11_conf.subset_ancIn hX_sub hx
      fin_cases x
      · exact False.elim (hXT_not016.1 hx)
      · exact False.elim (hXT_not016.2.1 hx)
      · exact (h201 hxA).1
      · exact h30 hxA
      · exact h40 hxA
      · exact (h501 hxA).1
      · exact False.elim (h6nP0 hxA)
      · exact False.elim (h7P0 hxA)
    right; left
    exact ⟨h7P0, h6nP0, hXT_not016.1, hXT_not016.2.1, h30, h40, h201, h501, h10, h0P0⟩

/-! #### 4G. Preservation of `Inv11` under `tnCyclicTNGenInv` (L8) via Fork-Boundary Lemma + 2 Weights -/

set_option maxHeartbeats 600000 in
private lemma inv11_cyclic {L : ℕ} (hL : 1 ≤ L)
    {X_T P_T : Finset (Fin 8)} (F I : Fin (L + 1) → Finset (Fin 8))
    (𝒜 : Finset (Fin (L + 1) × ℕ))
    (hX : X_T ⊆ P_T) (hFp : Finset.univ.biUnion F = P_T)
    (hFd : ∀ r s, r ≠ s → Disjoint (F r) (F s))
    (hFl : ∀ r s, r ≠ s → NoCrossLatent G8_L11_conf (F r) (F s))
    (hIp : Finset.univ.biUnion I = P_T \ X_T)
    (hId : ∀ r s, r ≠ s → Disjoint (I r) (I s))
    (hIs : ∀ r, I (r + 1) ⊆ F r ∪ F (r + 1))
    (hdep : ∀ r, (F r ∪ paSet G8_L11_conf (F r)) ∩ (P_T \ X_T) ⊆ I r ∪ I (r + 1))
    (ha_len : ∀ a ∈ 𝒜, 1 ≤ a.2 ∧ a.2 ≤ L)
    (ha_inv : ∀ a ∈ 𝒜, Inv11 (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2) (cyclicArcF F a.1 a.2))
    (hpath : QuiverTNGenInvDerivable { w | ∃ a ∈ 𝒜, w = cycleWord L a.1 a.2 } (cycleWord L 0 (L + 1))) :
    Inv11 X_T P_T := by
  by_contra hnotInv
  have hXne : X_T ≠ ∅ := fun h => hnotInv (by unfold Inv11; rw [Finset.inter_eq_left.mpr hX]; exact Or.inl h)
  -- Vertex-weight lifting to `not_quiverTNGenInv_of_int_weight`!
  have hkill : ∀ w : Fin 8 → ℤ,
      (∀ a ∈ 𝒜, ∑ v ∈ cyclicArcF F a.1 a.2, w v = 0) → (∑ v ∈ P_T, w v ≠ 0) → False := by
    intro w ha0 hPne
    let wb : Fin (L + 1) → ℤ := fun r => ∑ v ∈ F r, w v
    have hcycle_sum : ∀ (r : Fin (L + 1)) (len : ℕ),
        ((cycleWord L r len).map wb).sum = ∑ t ∈ Finset.range len, wb (r + finNat L t) := by
      intro r len; induction len with
      | zero => simp [cycleWord]
      | succ n ih => simp [cycleWord, ih, Finset.sum_range_succ]
    refine not_quiverTNGenInv_of_int_weight wb (fun u hu => ?_) ?_ hpath
    · rcases hu with ⟨a, ha, rfl⟩
      have hlen := ha_len a ha
      have hmap : ((cycleWord L a.1 a.2).map wb).sum = ∑ r ∈ (Finset.range a.2).image (fun t => a.1 + finNat L t), wb r := by
        rw [hcycle_sum]
        have hinj : Set.InjOn (fun t : ℕ => a.1 + finNat L t) (↑(Finset.range a.2)) := by
          intro t1 ht1 t2 ht2 heq
          have h1 : t1 < L + 1 := lt_of_lt_of_le (Finset.mem_range.mp ht1) (by omega)
          have h2 : t2 < L + 1 := lt_of_lt_of_le (Finset.mem_range.mp ht2) (by omega)
          have heq' : finNat L t1 = finNat L t2 := add_left_cancel heq
          have hv := congrArg Fin.val heq'
          simpa [finNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using hv
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      rw [hmap, ← Finset.sum_biUnion (fun r _ s _ h => hFd r s h)]
      exact ha0 a ha
    · have hmap : ((cycleWord L 0 (L + 1)).map wb).sum = ∑ r : Fin (L + 1), wb r := by
        rw [hcycle_sum]
        refine Finset.sum_bij (fun t ht => (⟨t, Finset.mem_range.mp ht⟩ : Fin (L + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Fin.val h)
          (fun r _ => ⟨r.val, Finset.mem_range.mpr r.isLt, rfl⟩)
          (fun t ht => by congr 1; ext; simp [finNat, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)])
      rw [hmap, ← Finset.sum_biUnion (fun r _ s _ h => hFd r s h), hFp]; exact hPne
  have hkill_single : ∀ v ∈ P_T, (∀ a ∈ 𝒜, v ∉ cyclicArcF F a.1 a.2) → False := fun v hvP hall =>
    hkill (fun u => if u = v then 1 else 0)
      (fun a ha => Finset.sum_eq_zero fun u hu => if_neg (fun (h : u = v) => hall a ha (h ▸ hu)))
      (by rw [Finset.sum_ite_eq' P_T v (fun _ => (1 : ℤ)), if_pos hvP]; decide)
  -- Helper: arc subset of `P_T`, `X_T ∩ arc ⊆ X_arc`, `0, 1, 6 ∉ X_arc`, edge-locking, and FORK-BOUNDARY lemma!
  have harc_sub_P : ∀ a : Fin (L + 1) × ℕ, cyclicArcF F a.1 a.2 ⊆ P_T := fun a v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨r, _, hvr⟩; rw [← hFp]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hvr⟩
  have hI_sub_M : ∀ r, I r ⊆ P_T \ X_T := fun r v hv => by rw [← hIp]; exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hv⟩
  have hXT_in_Xarc : ∀ {a : Fin (L + 1) × ℕ} {v : Fin 8}, v ∈ X_T → v ∈ cyclicArcF F a.1 a.2 →
      v ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := fun hvXT hvB =>
    Finset.mem_sdiff.mpr ⟨hvB, fun hI => by
      rcases Finset.mem_biUnion.mp hI with ⟨r, _, hvr⟩; exact (Finset.mem_sdiff.mp (hI_sub_M r hvr)).2 hvXT⟩
  have ha_core : ∀ a ∈ 𝒜, Inv11Core (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)
      (G8_L11_conf.ancIn (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) := fun a ha => by
    simpa [Inv11, Finset.inter_eq_left.mpr Finset.sdiff_subset] using ha_inv a ha
  have ha_not016 : ∀ a ∈ 𝒜, 0 ∉ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 ∧
      1 ∉ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 ∧
      6 ∉ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := fun a ha => by
    have h := inv11_not_mem_X (ha_inv a ha); rwa [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h
  have hXT_not016 : 0 ∉ X_T ∧ 1 ∉ X_T ∧ 6 ∉ X_T :=
    ⟨fun h => hkill_single 0 (hX h) fun a ha hB => (ha_not016 a ha).1 (hXT_in_Xarc h hB),
     fun h => hkill_single 1 (hX h) fun a ha hB => (ha_not016 a ha).2.1 (hXT_in_Xarc h hB),
     fun h => hkill_single 6 (hX h) fun a ha hB => (ha_not016 a ha).2.2 (hXT_in_Xarc h hB)⟩
  -- Exiting edge helper: if `u ∈ B` and `w ∈ P_T \ B` and `u → w`, then `u ∈ X_arc`!
  have hexit_in_Xarc : ∀ {a : Fin (L + 1) × ℕ} (_ha : a ∈ 𝒜) {u w : Fin 8},
      u ∈ cyclicArcF F a.1 a.2 → w ∈ P_T → w ∉ cyclicArcF F a.1 a.2 → G8_L11_conf.dir u w →
      u ∈ cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2 := by
    intro a _ha u w huB hwP hwNotB huw
    refine Finset.mem_sdiff.mpr ⟨huB, fun huI => ?_⟩
    rcases Finset.mem_biUnion.mp huI with ⟨r, hr, huIr⟩
    rcases Finset.mem_biUnion.mp (hFp.symm ▸ hwP) with ⟨s, _, hws⟩
    have huM : u ∈ P_T \ X_T := hI_sub_M r huIr
    have hmem := hdep s (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hws huw), huM⟩)
    rcases Finset.mem_union.mp hmem with huIs | huIsp1
    · have hreq : r = s := by by_contra hne; exact Finset.disjoint_left.mp (hId _ _ hne) huIr huIs
      rcases Finset.mem_image.mp hr with ⟨t, ht, hrt⟩
      have ht' : t + 1 < a.2 := by have := Finset.mem_range.mp ht; omega
      exact hwNotB (Finset.mem_biUnion.mpr ⟨s, Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr ht', hreq ▸ hrt⟩, hws⟩)
    · have hreq : r = s + 1 := by by_contra hne; exact Finset.disjoint_left.mp (hId _ _ hne) huIr huIsp1
      rcases Finset.mem_image.mp hr with ⟨t, ht, hrt⟩
      have ht' : t < a.2 := by have := Finset.mem_range.mp ht; omega
      have hs_eq : a.1 + finNat L t = s := by
        have h1 : a.1 + finNat L t + 1 = s + 1 := by rw [← hreq, ← hrt, add_assoc, finNat_succ]
        exact add_right_cancel h1
      exact hwNotB (Finset.mem_biUnion.mpr ⟨s, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht', hs_eq⟩, hws⟩)
  have hlock : ∀ {a : Fin (L + 1) × ℕ} (ha : a ∈ 𝒜) {u w : Fin 8}, (u = 0 ∨ u = 1 ∨ u = 6) →
      u ∈ cyclicArcF F a.1 a.2 → w ∈ P_T → G8_L11_conf.dir u w → w ∈ cyclicArcF F a.1 a.2 := by
    intro a ha u w hu3 huB hwP huw
    by_contra hwNotB
    have huX := hexit_in_Xarc ha huB hwP hwNotB huw
    rcases hu3 with rfl | rfl | rfl
    · exact (ha_not016 a ha).1 huX
    · exact (ha_not016 a ha).2.1 huX
    · exact (ha_not016 a ha).2.2 huX
  -- **KILLER FORK-BOUNDARY LEMMA (8 lines!):** If `0, 3, 4 ∈ P_T` (with `0 ∉ X_T`), then EITHER
  -- `3` is in `0`'s block, OR `4` is in `0`'s block, OR `3` and `4` are in the SAME block!
  have hfork_034 : 0 ∈ P_T → 3 ∈ P_T → 4 ∈ P_T →
      ∀ r0 r3 r4 : Fin (L + 1), 0 ∈ F r0 → 3 ∈ F r3 → 4 ∈ F r4 → r3 = r0 ∨ r4 = r0 ∨ r3 = r4 := by
    intro h0P _ _ r0 r3 r4 h0r0 h3r3 h4r4
    have h0M : 0 ∈ P_T \ X_T := Finset.mem_sdiff.mpr ⟨h0P, hXT_not016.1⟩
    rcases Finset.mem_biUnion.mp (hIp.symm ▸ h0M) with ⟨rI, _, h0Ir⟩
    have h0in : 0 ∈ F (rI - 1) ∪ F rI := by
      have hsub := hIs (rI - 1)
      have hsub' : (rI - 1) + 1 = rI := sub_add_cancel rI 1
      rw [hsub'] at hsub; exact hsub h0Ir
    have hr0_eq : r0 = rI - 1 ∨ r0 = rI := by
      rcases Finset.mem_union.mp h0in with h | h
      · left; by_contra hne; exact Finset.disjoint_left.mp (hFd r0 _ hne) h0r0 h
      · right; by_contra hne; exact Finset.disjoint_left.mp (hFd r0 rI hne) h0r0 h
    have hr_of_child : ∀ {w : Fin 8} {rw_ : Fin (L + 1)}, w ∈ F rw_ → G8_L11_conf.dir 0 w →
        rw_ = rI - 1 ∨ rw_ = rI := by
      intro w rw_ hwF h0w
      have hmem := hdep rw_ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwF h0w), h0M⟩)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · right; by_contra hne; exact Finset.disjoint_left.mp (hId _ _ hne) h1 h0Ir
      · left; have heq : rI = rw_ + 1 := by by_contra hne; exact Finset.disjoint_left.mp (hId _ _ hne) h0Ir h2
        rw [heq]; abel
    have hr3 := hr_of_child h3r3 (by decide)
    have hr4 := hr_of_child h4r4 (by decide)
    rcases hr0_eq with rfl | rfl <;> rcases hr3 with rfl | rfl <;> rcases hr4 with rfl | rfl <;> simp
  have hA_same : ∀ {r s : Fin (L + 1)} {a b : Fin 8}, a ∈ F r → b ∈ F s →
      (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) → r = s := by
    intro r s a b ha hb ha3 hb3
    by_contra hne
    have hnb := g8_noCrossLatent_A (hFl r s hne) a ha ha3 b hb
    rcases hb3 with rfl | rfl | rfl; exact hnb.1 rfl; exact hnb.2.1 rfl; exact hnb.2.2 rfl
  set P₀ := G8_L11_conf.ancIn P_T X_T
  by_cases h7P0 : 7 ∈ P₀
  · -- Case 2: `7 ∈ P₀` (`7 ∈ X_T`)!
    have h7XT : 7 ∈ X_T := by
      have := g8_mem_ancIn_7_iff (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX] at this; exact this.mp h7P0
    have h7P : 7 ∈ P_T := hX h7XT
    have ha_E11 : ∀ a ∈ 𝒜, 7 ∈ cyclicArcF F a.1 a.2 →
        (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2,
          G8_L11_conf.ancIn (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) ∈ E11_pairs := by
      intro a ha h7B
      have h7X := hXT_in_Xarc h7XT h7B
      rcases ha_core a ha with h1 | ⟨h7n, _⟩ | hE
      · rw [h1] at h7X; exact False.elim (Finset.notMem_empty _ h7X)
      · exact False.elim (h7n (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X))
      · exact hE
    -- First: if `0, 3, 4, 6 ∈ P_T`, kill IMMEDIATELY via `hfork_034` + our 2 tiny weights (`δ_6` and `δ_0 - δ_4 + δ_6`)!
    have hnot_0346 : ¬ (0 ∈ P_T ∧ 3 ∈ P_T ∧ 4 ∈ P_T ∧ 6 ∈ P_T) := by
      rintro ⟨h0P, h3P, h4P, h6P⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h0P) with ⟨r0, _, h0r0⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h3P) with ⟨r3, _, h3r3⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h4P) with ⟨r4, _, h4r4⟩
      have hsame : ∀ {u v : Fin 8} {r : Fin (L + 1)}, u ∈ F r → v ∈ F r →
          ∀ a : Fin (L + 1) × ℕ, u ∈ cyclicArcF F a.1 a.2 ↔ v ∈ cyclicArcF F a.1 a.2 := by
        intro u v r hu hv a
        exact ⟨fun huA => by
          rcases Finset.mem_biUnion.mp huA with ⟨s, hs, hus⟩
          have hrs : s = r := by by_contra hne; exact Finset.disjoint_left.mp (hFd s r hne) hus hu
          exact Finset.mem_biUnion.mpr ⟨r, hrs ▸ hs, hv⟩,
         fun hvA => by
          rcases Finset.mem_biUnion.mp hvA with ⟨s, hs, hvs⟩
          have hrs : s = r := by by_contra hne; exact Finset.disjoint_left.mp (hFd s r hne) hvs hv
          exact Finset.mem_biUnion.mpr ⟨r, hrs ▸ hs, hu⟩⟩
      rcases hfork_034 h0P h3P h4P r0 r3 r4 h0r0 h3r3 h4r4 with h30 | h40 | h34
      · -- `r3 = r0` (`0 ∈ B ↔ 3 ∈ B`): weight `w = (0 ↦ 1, 4 ↦ -1, 6 ↦ 1)` vanishes on ALL `a ∈ 𝒜`!
        let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
        refine hkill w (fun a ha => ?_) ?_
        · set B := cyclicArcF F a.1 a.2
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]
          have h0iff3 : 0 ∈ B ↔ 3 ∈ B := hsame h0r0 (h30 ▸ h3r3) a
          by_cases h7B : 7 ∈ B
          · have hE := ha_E11 a ha h7B
            have hAsub := G8_L11_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)
            have h7X := hXT_in_Xarc h7XT h7B
            have h3A : 3 ∈ B → 3 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h =>
              G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide)
            have h4A : 4 ∈ B → 4 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h =>
              G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide)
            have h6A : 6 ∈ B → 6 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h =>
              G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide)
            have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h =>
              G8_L11_conf.ancIn_closed h (h3A (h0iff3.mp h)) (by decide)
            have h0_4 : 0 ∈ B → 4 ∈ B := fun h => hlock ha (Or.inl rfl) h h4P (by decide)
            have hcheck : ∀ p ∈ E11_pairs,
                (∀ b0 b4 b6 : Bool,
                  (b0 = true ↔ 0 ∈ p.2) → (b0 = true ↔ 3 ∈ p.2) → (b0 = true → b4 = true) →
                  (b4 = true ↔ 4 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                  (if b0 then (1 : ℤ) else 0) + (if b4 then -1 else 0) + (if b6 then 1 else 0) = 0) := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hc := hcheck _ hE (decide (0 ∈ B)) (decide (4 ∈ B)) (decide (6 ∈ B))
              ⟨fun h => h0A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
              ⟨fun h => h3A (h0iff3.mp (of_decide_eq_true h)), fun h => decide_eq_true (h0iff3.mpr (hAsub h))⟩
              (fun h => decide_eq_true (h0_4 (of_decide_eq_true h)))
              ⟨fun h => h4A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
              ⟨fun h => h6A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            simpa using hc
          · have h6nB : 6 ∉ B := fun h6B => h7B (hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide))
            have h0iff4 : 0 ∈ B ↔ 4 ∈ B :=
              ⟨fun h0B => hlock ha (Or.inl rfl) h0B h4P (by decide),
               fun h4B => (inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hexit_in_Xarc ha h4B h7P h7B (by decide))⟩
            by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff4.mp, mt h0iff4.mpr, h6nB]
        · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]; simp [h0P, h4P, h6P]
      · -- `r4 = r0` (`0 ∈ B ↔ 4 ∈ B`): NO arc contains `6` (`w = δ_6` kills it!)
        refine hkill_single 6 h6P fun a ha h6B => ?_
        have h7B := hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide)
        have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)
        have hPeq := ((e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
        have h4B : 4 ∈ cyclicArcF F a.1 a.2 := G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)
        have h0B : 0 ∈ cyclicArcF F a.1 a.2 := (hsame h0r0 (h40 ▸ h4r4) a).mpr h4B
        have h0A := G8_L11_conf.ancIn_closed h0B (y := (4 : Fin 8)) (by rw [hPeq]; decide) (by decide)
        rw [hPeq] at h0A; exact absurd h0A (by decide)
      · -- `r3 = r4` (`3 ∈ B ↔ 4 ∈ B`): NO arc contains `6` (`w = δ_6` kills it!)
        refine hkill_single 6 h6P fun a ha h6B => ?_
        have h7B := hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide)
        have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)
        have hPeq := ((e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
        have h4B : 4 ∈ cyclicArcF F a.1 a.2 := G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)
        have h3B : 3 ∈ cyclicArcF F a.1 a.2 := (hsame h3r3 (h34 ▸ h4r4) a).mpr h4B
        have h3A := G8_L11_conf.ancIn_closed h3B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)
        rw [hPeq] at h3A; exact absurd h3A (by decide)
    -- Second: `1 ∉ P₀` (since if `1 ∈ P₀`, then `0 ∈ P_T` and `{0,1}` same block, so `w(0)=[3]+[5], w(3)=-1, w(5)=-1, w(6)=-1, w(7)=1` kills it!)
    have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
      have h1P : 1 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h1P0
      have h0P : 0 ∈ P_T := by
        by_contra h0nP
        refine hkill_single 1 h1P fun a ha h1B => ?_
        by_cases h7B : 7 ∈ cyclicArcF F a.1 a.2
        · -- `1` cannot be in `ancIn`, so `5, 2 ∉ B`; wait: `1 ∈ P₀` has a child `2` or `5` in `P_T`, so `hlock` puts `2` or `5` in `B`!
          have h25P : 2 ∈ P_T ∨ 5 ∈ P_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
            · rcases g8_dir_from_1 hw.2.2 with rfl | rfl; exact Or.inl hw.2.1; exact Or.inr hw.2.1
          rcases h25P with h2P | h5P
          · have h2B := hlock ha (Or.inr (Or.inl rfl)) h1B h2P (by decide)
            -- `2 ∈ P₀`? Either `2 ∈ X_T` (`2 ∈ X_arc`, impossible in `E11`) or `6 ∈ P_T` (`2 → 6 → 7` puts `2 ∈ ancIn`, impossible!)
            by_cases h6P : 6 ∈ P_T
            · by_cases h6B : 6 ∈ cyclicArcF F a.1 a.2
              · exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.1
                  (G8_L11_conf.ancIn_closed h2B (G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
              · exact (e11_props (ha_E11 a ha h7B)).2.2.1 (hexit_in_Xarc ha h2B h6P h6B (by decide))
            · have h2XT : 2 ∈ X_T := by
                rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
                rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
                · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
                · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
                  · rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
                    · exact (Finset.mem_inter.mp hv).1
                    · exact False.elim (h6P (g8_dir_from_2 hz.2.2 ▸ hz.2.1))
                  · exfalso
                    have h5B := hlock ha (Or.inr (Or.inl rfl)) h1B hw.2.1 (by decide)
                    exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.1
                      (G8_L11_conf.ancIn_closed h1B (G8_L11_conf.ancIn_closed h5B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
              exact (e11_props (ha_E11 a ha h7B)).2.2.1 (hXT_in_Xarc h2XT h2B)
          · have h5B := hlock ha (Or.inr (Or.inl rfl)) h1B h5P (by decide)
            exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.1
              (G8_L11_conf.ancIn_closed h1B (G8_L11_conf.ancIn_closed h5B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
        · -- `7 ∉ B`: `1 ∈ P₀` reaches `2` or `5`; `hlock` puts `2` or `5` in `B`, and since `7 ∉ B`, `5 → 7` or `2 → 6` puts `5/2 ∈ X_arc`, forcing `0 ∈ B`!
          have h25P : 2 ∈ P_T ∨ 5 ∈ P_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
            · rcases g8_dir_from_1 hw.2.2 with rfl | rfl; exact Or.inl hw.2.1; exact Or.inr hw.2.1
          rcases h25P with h2P | h5P
          · have h2B := hlock ha (Or.inr (Or.inl rfl)) h1B h2P (by decide)
            have h6nB : 6 ∉ cyclicArcF F a.1 a.2 := fun h6B => h7B (hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide))
            by_cases h6P : 6 ∈ P_T
            · exact h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.1 (hexit_in_Xarc ha h2B h6P h6nB (by decide))).1)
            · have h2XT : 2 ∈ X_T := by
                rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
                rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
                · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
                · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
                  · rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
                    · exact (Finset.mem_inter.mp hv).1
                    · exact False.elim (h6P (g8_dir_from_2 hz.2.2 ▸ hz.2.1))
                  · exfalso
                    have h5B := hlock ha (Or.inr (Or.inl rfl)) h1B hw.2.1 (by decide)
                    exact h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.2 (hexit_in_Xarc ha h5B h7P h7B (by decide))).1)
              exact h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.1 (hXT_in_Xarc h2XT h2B)).1)
          · have h5B := hlock ha (Or.inr (Or.inl rfl)) h1B h5P (by decide)
            exact h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.2 (hexit_in_Xarc ha h5B h7P h7B (by decide))).1)
      -- Now `0 ∈ P_T` and `1 ∈ P_T` (same block `rA` by `NoCrossLatent`!):
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h0P) with ⟨r0, _, h0r0⟩
      rcases Finset.mem_biUnion.mp (hFp.symm ▸ h1P) with ⟨r1, _, h1r1⟩
      have hr01 : r0 = r1 := hA_same h0r0 h1r1 (Or.inl rfl) (Or.inr (Or.inl rfl))
      subst hr01
      have h0iff1 : ∀ a : Fin (L + 1) × ℕ, 0 ∈ cyclicArcF F a.1 a.2 ↔ 1 ∈ cyclicArcF F a.1 a.2 := fun a =>
        ⟨fun h => by rcases Finset.mem_biUnion.mp h with ⟨s, hs, h0s⟩
                     have : s = r0 := by by_contra hne; exact Finset.disjoint_left.mp (hFd s r0 hne) h0s h0r0
                     exact Finset.mem_biUnion.mpr ⟨r0, this ▸ hs, h1r1⟩,
         fun h => by rcases Finset.mem_biUnion.mp h with ⟨s, hs, h1s⟩
                     have : s = r0 := by by_contra hne; exact Finset.disjoint_left.mp (hFd s r0 hne) h1s h1r1
                     exact Finset.mem_biUnion.mpr ⟨r0, this ▸ hs, h0r0⟩⟩
      -- Notice NO arc can contain BOTH `0` and `7` (because `0 ∈ B ⇒ 1 ∈ B`, and if `7 ∈ B` then `5 ∈ B` or `2 ∈ B` contradicts `E11`!)
      have h0not7 : ∀ a ∈ 𝒜, 0 ∈ cyclicArcF F a.1 a.2 → 7 ∉ cyclicArcF F a.1 a.2 := fun a ha h0B h7B => by
        have h1B := (h0iff1 a).mp h0B
        have h25P : 2 ∈ P_T ∨ 5 ∈ P_T := by
          rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
          rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
          · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
          · rcases g8_dir_from_1 hw.2.2 with rfl | rfl; exact Or.inl hw.2.1; exact Or.inr hw.2.1
        rcases h25P with h2P | h5P
        · have h2B := hlock ha (Or.inr (Or.inl rfl)) h1B h2P (by decide)
          by_cases h6P : 6 ∈ P_T
          · by_cases h6B : 6 ∈ cyclicArcF F a.1 a.2
            · exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.1
                (G8_L11_conf.ancIn_closed h2B (G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
            · exact (e11_props (ha_E11 a ha h7B)).2.2.1 (hexit_in_Xarc ha h2B h6P h6B (by decide))
          · have h2XT : 2 ∈ X_T := by
              rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
              · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
              · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
                · rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
                  · exact (Finset.mem_inter.mp hv).1
                  · exact False.elim (h6P (g8_dir_from_2 hz.2.2 ▸ hz.2.1))
                · exfalso; have h5B := hlock ha (Or.inr (Or.inl rfl)) h1B hw.2.1 (by decide)
                  exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.1
                    (G8_L11_conf.ancIn_closed h1B (G8_L11_conf.ancIn_closed h5B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
            exact (e11_props (ha_E11 a ha h7B)).2.2.1 (hXT_in_Xarc h2XT h2B)
        · have h5B := hlock ha (Or.inr (Or.inl rfl)) h1B h5P (by decide)
          exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.1
            (G8_L11_conf.ancIn_closed h1B (G8_L11_conf.ancIn_closed h5B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
      -- Now use `w(0) = [3∈P_T] + [5∈P_T], w(3) = -1, w(5) = -1, w(6) = -1, w(7) = 1`!
      -- If `6 ∉ P_T`, `∑_{P_T} w = 1 ≠ 0`! If `6 ∈ P_T`: since `6 ∈ P_T` forces `4 ∈ P_T` (from any arc containing `6`),
      -- by `hnot_0346` we must have `3 ∉ P_T`! Then `w_no3 = (0 ↦ 1, 4 ↦ -1, 6 ↦ 1)` gives `∑_{P_T} w = 1 ≠ 0`!!
      by_cases h6P : 6 ∈ P_T
      · have h4P : 4 ∈ P_T := by
          by_contra h4nP
          refine hkill_single 6 h6P fun a ha h6B => ?_
          have h7B := hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide)
          have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)
          have hPeq := ((e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
          exact h4nP (harc_sub_P a (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
        have h3nP : 3 ∉ P_T := fun h3P => hnot_0346 ⟨h0P, h3P, h4P, h6P⟩
        let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
        refine hkill w (fun a ha => ?_) ?_
        · set B := cyclicArcF F a.1 a.2
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]
          by_cases h7B : 7 ∈ B
          · have h0nB : 0 ∉ B := fun h0B => h0not7 a ha h0B h7B
            have h3nB : 3 ∉ B := fun h3B => h3nP (harc_sub_P a h3B)
            have hE := ha_E11 a ha h7B
            have h7X := hXT_in_Xarc h7XT h7B
            have hAsub := G8_L11_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)
            have h0nA : 0 ∉ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h => h0nB (hAsub h)
            have h3nA : 3 ∉ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h => h3nB (hAsub h)
            have h4iff : 4 ∈ B ↔ 4 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide), fun h => hAsub h⟩
            have h6iff : 6 ∈ B ↔ 6 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide), fun h => hAsub h⟩
            have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 3 ∉ p.2 → (4 ∈ p.2 ↔ 6 ∈ p.2) := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h46 : 4 ∈ B ↔ 6 ∈ B := h4iff.trans ((hcheck _ hE h0nA h3nA).trans h6iff.symm)
            by_cases h4B : 4 ∈ B <;> simp [h0nB, h4B, h46.mp, mt h46.mpr]
          · have h6nB : 6 ∉ B := fun h6B => h7B (hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide))
            have h0iff4 : 0 ∈ B ↔ 4 ∈ B :=
              ⟨fun h0B => hlock ha (Or.inl rfl) h0B h4P (by decide),
               fun h4B => (inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hexit_in_Xarc ha h4B h7P h7B (by decide))⟩
            by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff4.mp, mt h0iff4.mpr, h6nB]
        · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]; simp [h0P, h4P, h6P]
      · -- `6 ∉ P_T`: use `w(0) = [3∈P_T] + [5∈P_T], w(3) = -1, w(5) = -1, w(7) = 1`!
        let c0 : ℤ := (if 3 ∈ P_T then 1 else 0) + (if 5 ∈ P_T then 1 else 0)
        let w : Fin 8 → ℤ := fun v => match v with | 0 => c0 | 3 => -1 | 5 => -1 | 7 => 1 | _ => 0
        refine hkill w (fun a ha => ?_) ?_
        · set B := cyclicArcF F a.1 a.2
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then c0 else 0) + (if 3 ∈ B then -1 else 0) +
              (if 5 ∈ B then -1 else 0) + (if 7 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]
          by_cases h7B : 7 ∈ B
          · have h0nB : 0 ∉ B := fun h0B => h0not7 a ha h0B h7B
            have hE := ha_E11 a ha h7B
            have h7X := hXT_in_Xarc h7XT h7B
            have hAsub := G8_L11_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)
            have h0nA : 0 ∉ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h => h0nB (hAsub h)
            have h6nA : 6 ∉ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h => h6P (harc_sub_P a (hAsub h))
            have h3iff : 3 ∈ B ↔ 3 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide), fun h => hAsub h⟩
            have h5iff : 5 ∈ B ↔ 5 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide), fun h => hAsub h⟩
            have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 6 ∉ p.2 →
                (if 3 ∈ p.2 then (-1 : ℤ) else 0) + (if 5 ∈ p.2 then -1 else 0) + 1 = 0 := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hc := hcheck _ hE h0nA h6nA
            change ((if 3 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) then (-1 : ℤ) else 0) +
              (if 5 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) then -1 else 0)) + 1 = 0 at hc
            simp only [← h3iff, ← h5iff] at hc
            by_cases h3B : 3 ∈ B <;> by_cases h5B : 5 ∈ B <;>
              (simp [h0nB, h7B, h3B, h5B] at hc ⊢; try linarith)
          · have h3iff : 3 ∈ B ↔ 0 ∈ B ∧ 3 ∈ P_T :=
              ⟨fun h3B => ⟨(inv11Core_parents Finset.sdiff_subset (ha_core a ha)).1 (hexit_in_Xarc ha h3B h7P h7B (by decide)), harc_sub_P a h3B⟩,
               fun ⟨h0B, h3P⟩ => hlock ha (Or.inl rfl) h0B h3P (by decide)⟩
            have h5iff : 5 ∈ B ↔ 0 ∈ B ∧ 5 ∈ P_T :=
              ⟨fun h5B => ⟨((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.2 (hexit_in_Xarc ha h5B h7P h7B (by decide))).1, harc_sub_P a h5B⟩,
               fun ⟨h0B, h5P⟩ => hlock ha (Or.inr (Or.inl rfl)) ((h0iff1 a).mp h0B) h5P (by decide)⟩
            by_cases h0B : 0 ∈ B <;> by_cases h3P : 3 ∈ P_T <;> by_cases h5P : 5 ∈ P_T <;>
              simp [c0, h0B, h7B, h3iff, h5iff, h3P, h5P]
        · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then c0 else 0) + (if 3 ∈ P_T then -1 else 0) +
              (if 5 ∈ P_T then -1 else 0) + (if 7 ∈ P_T then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]; by_cases h3P : 3 ∈ P_T <;> by_cases h5P : 5 ∈ P_T <;> simp [c0, h0P, h3P, h5P, h7P]
    -- Third: now `1 ∉ P₀` (hence `2 ∉ P₀`, `5 ∉ X_T`)! Apply our EXACT SAME `w_master`, `w_no3`, and `w_no5`!
    have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
      have h2P : 2 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h2P0
      refine hkill_single 2 h2P fun a ha h2B => ?_
      by_cases h7B : 7 ∈ cyclicArcF F a.1 a.2
      · by_cases h6P : 6 ∈ P_T
        · by_cases h6B : 6 ∈ cyclicArcF F a.1 a.2
          · exact (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.1
              (G8_L11_conf.ancIn_closed h2B (G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)) (by decide))
          · exact (e11_props (ha_E11 a ha h7B)).2.2.1 (hexit_in_Xarc ha h2B h6P h6B (by decide))
        · have h2XT : 2 ∈ X_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · exact (Finset.mem_inter.mp hv).1
            · exact False.elim (h6P (g8_dir_from_2 hw.2.2 ▸ hw.2.1))
          exact (e11_props (ha_E11 a ha h7B)).2.2.1 (hXT_in_Xarc h2XT h2B)
      · have h6nB : 6 ∉ cyclicArcF F a.1 a.2 := fun h6B => h7B (hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide))
        by_cases h6P : 6 ∈ P_T
        · exact h1nP0 (G8_L11_conf.ancIn_closed (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.1 (hexit_in_Xarc ha h2B h6P h6nB (by decide))).2) h2P0 (by decide))
        · have h2XT : 2 ∈ X_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
            · exact (Finset.mem_inter.mp hv).1
            · exact False.elim (h6P (g8_dir_from_2 hw.2.2 ▸ hw.2.1))
          exact h1nP0 (G8_L11_conf.ancIn_closed (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.1 (hXT_in_Xarc h2XT h2B)).2) h2P0 (by decide))
    have h5nXT : 5 ∉ X_T := fun h5XT =>
      hkill_single 5 (hX h5XT) fun a ha h5B =>
        h1nP0 (G8_L11_conf.ancIn_closed (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.2 (hXT_in_Xarc h5XT h5B)).2)
          (G8_L11_conf.subset_ancIn hX h5XT) (by decide))
    have hv_in_P0 : ∀ v : Fin 8, (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → v ∈ P_T → v ∈ P₀ := fun v hv hvP => by
      rcases hv with rfl | rfl | rfl | rfl <;> exact G8_L11_conf.ancIn_closed hvP h7P0 (by decide)
    have h0_imp_34 : 0 ∈ P₀ → 3 ∈ P₀ ∨ 4 ∈ P₀ := fun h0P0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hXT_not016.1 (Finset.mem_inter.mp hv).1)
      · rcases g8_dir_from_0 hw.2.2 with rfl | rfl | rfl | rfl
        · exact False.elim (h1nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact False.elim (h2nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact Or.inl (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
        · exact Or.inr (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
    -- `w_master` and `w_no3` on `tnCyclicTNGenInv`!
    have hw_master : (3 ∈ P_T ∨ 0 ∉ P_T) → (if 0 ∈ P_T then (1 : ℤ) else 0) + (if 3 ∈ P_T then -1 else 0) +
        (if 5 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then -1 else 0) + 1 = 0 := fun h3or0 => by
      by_contra hne
      let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 3 => -1 | 5 => -1 | 6 => -1 | 7 => 1 | _ => 0
      refine hkill w (fun a ha => ?_) ?_
      · set B := cyclicArcF F a.1 a.2
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 3 ∈ B then -1 else 0) +
            (if 5 ∈ B then -1 else 0) + (if 6 ∈ B then -1 else 0) + (if 7 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]
        by_cases h7B : 7 ∈ B
        · have hE := ha_E11 a ha h7B
          have hAsub := G8_L11_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)
          have h7X := hXT_in_Xarc h7XT h7B
          have hvA : ∀ v : Fin 8, (v = 3 ∨ v = 5 ∨ v = 6) → v ∈ B → v ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun v hv hvB => by
            rcases hv with rfl | rfl | rfl <;> exact G8_L11_conf.ancIn_closed hvB (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide)
          have h0_3 : 0 ∈ B → 3 ∈ B := fun h0B =>
            h3or0.elim (fun h3P => hlock ha (Or.inl rfl) h0B h3P (by decide)) (fun h0nP => False.elim (h0nP (harc_sub_P a h0B)))
          have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h0B =>
            G8_L11_conf.ancIn_closed h0B (hvA 3 (Or.inl rfl) (h0_3 h0B)) (by decide)
          have hcheck : ∀ p ∈ E11_pairs,
              (∀ b0 b3 b5 b6 : Bool,
                (b0 = true → b3 = true ∧ 0 ∈ p.2) → (0 ∈ p.2 → b0 = true) →
                (b3 = true ↔ 3 ∈ p.2) → (b5 = true ↔ 5 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                (if b0 then (1 : ℤ) else 0) + (if b3 then -1 else 0) +
                (if b5 then -1 else 0) + (if b6 then -1 else 0) + 1 = 0) := by
            intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE (decide (0 ∈ B)) (decide (3 ∈ B)) (decide (5 ∈ B)) (decide (6 ∈ B))
            (fun h => ⟨by simp [h0_3 (of_decide_eq_true h)], h0A (of_decide_eq_true h)⟩)
            (fun h => decide_eq_true (hAsub h))
            ⟨fun h => hvA 3 (Or.inl rfl) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => hvA 5 (Or.inr (Or.inl rfl)) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => hvA 6 (Or.inr (Or.inr rfl)) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
          simpa [h7B] using hc
        · have h6nB : 6 ∉ B := fun h6B => h7B (hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          have hpar := inv11Core_parents Finset.sdiff_subset (ha_core a ha)
          have h5nB : 5 ∉ B := fun h5B =>
            h1nP0 (G8_L11_conf.ancIn_closed (harc_sub_P a (hpar.2.2.2 (hexit_in_Xarc ha h5B h7P h7B (by decide))).2)
              (hv_in_P0 5 (Or.inr (Or.inr (Or.inl rfl))) (harc_sub_P a h5B)) (by decide))
          have h0iff3 : 0 ∈ B ↔ 3 ∈ B :=
            ⟨fun h0B => h3or0.elim (fun h3P => hlock ha (Or.inl rfl) h0B h3P (by decide)) (fun h0nP => False.elim (h0nP (harc_sub_P a h0B))),
             fun h3B => hpar.1 (hexit_in_Xarc ha h3B h7P h7B (by decide))⟩
          by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff3.mp, mt h0iff3.mpr, h5nB, h6nB, h7B]
      · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 3 ∈ P_T then -1 else 0) +
            (if 5 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then -1 else 0) + (if 7 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum, if_pos h7P]; exact hne
    have hw_no3 : 3 ∉ P_T → (4 ∈ P_T ∨ 0 ∉ P_T) →
        (if 0 ∈ P_T then (1 : ℤ) else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) = 0 := fun h3nP h4or0 => by
      by_contra hne
      let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
      refine hkill w (fun a ha => ?_) ?_
      · set B := cyclicArcF F a.1 a.2
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]
        have h3nB : 3 ∉ B := fun h => h3nP (harc_sub_P a h)
        by_cases h7B : 7 ∈ B
        · have hE := ha_E11 a ha h7B
          have hAsub := G8_L11_conf.ancIn_subset B (B \ cyclicArcI I a.1 a.2)
          have h7X := hXT_in_Xarc h7XT h7B
          have h4A : 4 ∈ B → 4 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h =>
            G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide)
          have h6A : 6 ∈ B → 6 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h =>
            G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X) (by decide)
          have h0_4 : 0 ∈ B → 4 ∈ B := fun h0B =>
            h4or0.elim (fun h4P => hlock ha (Or.inl rfl) h0B h4P (by decide)) (fun h0nP => False.elim (h0nP (harc_sub_P a h0B)))
          have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h0B =>
            G8_L11_conf.ancIn_closed h0B (h4A (h0_4 h0B)) (by decide)
          have h3nA : 3 ∉ G8_L11_conf.ancIn B (B \ cyclicArcI I a.1 a.2) := fun h => h3nB (hAsub h)
          have hcheck : ∀ p ∈ E11_pairs, 3 ∉ p.2 →
              (∀ b0 b4 b6 : Bool,
                (b0 = true → b4 = true ∧ 0 ∈ p.2) → (0 ∈ p.2 → b0 = true) →
                (b4 = true ↔ 4 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                (if b0 then (1 : ℤ) else 0) + (if b4 then -1 else 0) + (if b6 then 1 else 0) = 0) := by
            intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE h3nA (decide (0 ∈ B)) (decide (4 ∈ B)) (decide (6 ∈ B))
            (fun h => ⟨by simp [h0_4 (of_decide_eq_true h)], h0A (of_decide_eq_true h)⟩)
            (fun h => decide_eq_true (hAsub h))
            ⟨fun h => h4A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => h6A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
          simpa using hc
        · have h6nB : 6 ∉ B := fun h6B => h7B (hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          have hpar := inv11Core_parents Finset.sdiff_subset (ha_core a ha)
          have h0iff4 : 0 ∈ B ↔ 4 ∈ B :=
            ⟨fun h0B => h4or0.elim (fun h4P => hlock ha (Or.inl rfl) h0B h4P (by decide)) (fun h0nP => False.elim (h0nP (harc_sub_P a h0B))),
             fun h4B => hpar.2.1 (hexit_in_Xarc ha h4B h7P h7B (by decide))⟩
          by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff4.mp, mt h0iff4.mpr, h6nB]
      · have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]; exact hne
    have h3X_imp_0 : 3 ∈ X_T → 0 ∈ P₀ := fun h3XT => by
      by_contra h0nP0
      have h0nP : 0 ∉ P_T := fun h => h0nP0 (G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hX h3XT) (by decide))
      exact hkill_single 3 (hX h3XT) fun a ha h3B => h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).1 (hXT_in_Xarc h3XT h3B)))
    have h4X_imp_0 : 4 ∈ X_T → 0 ∈ P₀ := fun h4XT => by
      by_contra h0nP0
      have h0nP : 0 ∉ P_T := fun h => h0nP0 (G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hX h4XT) (by decide))
      exact hkill_single 4 (hX h4XT) fun a ha h4B => h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hXT_in_Xarc h4XT h4B)))
    have hP_iff_P0 : ∀ v : Fin 8, (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → (v ∈ P_T ↔ v ∈ P₀) := fun v hv =>
      ⟨hv_in_P0 v hv, fun h => G8_L11_conf.ancIn_subset _ _ h⟩
    have h0P_iff : (3 ∈ P₀ ∨ 4 ∈ P₀) → (0 ∈ P_T ↔ 0 ∈ P₀) := fun h34 =>
      ⟨fun h0P => h34.elim (fun h3 => G8_L11_conf.ancIn_closed h0P h3 (by decide)) (fun h4 => G8_L11_conf.ancIn_closed h0P h4 (by decide)),
       fun h0P0 => G8_L11_conf.ancIn_subset _ _ h0P0⟩
    have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G8_L11_conf.subset_ancIn hX h)
    have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔
        (v = 0 ∧ 0 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨
        (v = 5 ∧ 5 ∈ P₀) ∨ (v = 6 ∧ 6 ∈ P₀) ∨ v = 7 := fun v => by
      fin_cases v <;> simp [h1nP0, h2nP0, h7P0]
    have hmemXT : ∀ v : Fin 8, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 7 := fun v => by
      fin_cases v <;> simp [hXT_not016.1, hXT_not016.2.1, hXT_not016.2.2, h2nXT, h5nXT, h7XT]
    -- Conclude `(X_T, P₀) ∈ E11_pairs`, contradicting `hnotInv`!
    apply hnotInv; unfold Inv11; rw [Finset.inter_eq_left.mpr hX]; right; right; change (X_T, P₀) ∈ E11_pairs
    by_cases h0 : 0 ∈ P₀
    · have h0P : 0 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h0
      have h34 := h0_imp_34 h0
      by_cases h3 : 3 ∈ P₀
      · have h3P : 3 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h3
        have hm := hw_master (Or.inl h3P)
        have h6n : 6 ∉ P₀ := fun h6 => by
          have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
          -- `6 ∈ P_T` forces `4 ∈ P_T` (from any arc containing `6`), contradicting `hnot_0346`!
          have h4P : 4 ∈ P_T := by
            by_contra h4nP
            refine hkill_single 6 h6P fun a ha h6B => ?_
            have h7B := hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide)
            have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)
            have hPeq := ((e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
            exact h4nP (harc_sub_P a (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
          exact hnot_0346 ⟨h0P, h3P, h4P, h6P⟩
        have h6nP : 6 ∉ P_T := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
        have h5 : 5 ∈ P₀ := by
          by_contra h5n; have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
          simp [h0P, h3P, h5nP, h6nP] at hm
        by_cases h4 : 4 ∈ P₀
        · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
          by_cases h3X : 3 ∈ X_T <;> by_cases h4X : 4 ∈ X_T
          · have : X_T = {3, 4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
        · have h4X : 4 ∉ X_T := fun h => h4 (G8_L11_conf.subset_ancIn hX h)
          have hP0eq : P₀ = {0, 3, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
          by_cases h3X : 3 ∈ X_T
          · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
      · have h4 : 4 ∈ P₀ := h34.resolve_left h3
        have h3nP : 3 ∉ P_T := mt (hP_iff_P0 3 (Or.inl rfl)).mp h3
        have h4P : 4 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h4
        have hn3 := hw_no3 h3nP (Or.inl h4P)
        have h6n : 6 ∉ P₀ := fun h6 => by have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6; simp [h0P, h4P, h6P] at hn3
        have h6nP : 6 ∉ P_T := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
        have h5 : 5 ∈ P₀ := by
          by_contra h5n; have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
          refine hkill_single 7 h7P fun a ha h7B => ?_
          have hE := ha_E11 a ha h7B
          have hsub := Finset.Subset.trans (G8_L11_conf.ancIn_subset (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
          have hcheck : ∀ p ∈ E11_pairs, 3 ∈ p.2 ∨ 5 ∈ p.2 ∨ 6 ∈ p.2 := by
            intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rcases hcheck _ hE with h3a | h5a | h6a
          · exact h3nP (hsub h3a)
          · exact h5nP (hsub h5a)
          · exact h6nP (hsub h6a)
        have h3X : 3 ∉ X_T := fun h => h3 (G8_L11_conf.subset_ancIn hX h)
        have hP0eq : P₀ = {0, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
        by_cases h4X : 4 ∈ X_T
        · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
    · -- `0 ∉ P₀`
      have h3X : 3 ∉ X_T := fun h => h0 (h3X_imp_0 h)
      have h4X : 4 ∉ X_T := fun h => h0 (h4X_imp_0 h)
      have hXTeq : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
      by_cases h34 : 3 ∈ P₀ ∨ 4 ∈ P₀
      · have h0nP : 0 ∉ P_T := mt (h0P_iff h34).mp h0
        have hm := hw_master (Or.inr h0nP)
        by_cases h3 : 3 ∈ P₀
        · have h3P : 3 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h3
          have h5n : 5 ∉ P₀ := fun h5 => by
            have h5P : 5 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h5
            by_cases h6P : 6 ∈ P_T <;> simp [h0nP, h3P, h5P, h6P] at hm
          have h6n : 6 ∉ P₀ := fun h6 => by
            have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
            have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
            simp [h0nP, h3P, h5nP, h6P] at hm
          by_cases h4 : 4 ∈ P₀
          · have hP0eq : P₀ = {3, 4, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6n]
            rw [hXTeq, hP0eq]; decide
          · have hP0eq : P₀ = {3, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6n]
            rw [hXTeq, hP0eq]; decide
        · have h4 : 4 ∈ P₀ := h34.resolve_left h3
          have h3nP : 3 ∉ P_T := mt (hP_iff_P0 3 (Or.inl rfl)).mp h3
          have h4P : 4 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h4
          have hn3 := hw_no3 h3nP (Or.inr h0nP)
          have h6 : 6 ∈ P₀ := by
            by_contra h6n; have h6nP : 6 ∉ P_T := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
            simp [h0nP, h4P, h6nP] at hn3
          have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
          have h5n : 5 ∉ P₀ := fun h5 => by
            have h5P : 5 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h5
            simp [h0nP, h3nP, h5P, h6P] at hm
          have hP0eq : P₀ = {4, 6, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6]
          rw [hXTeq, hP0eq]; decide
      · push Not at h34
        have h3nP : 3 ∉ P_T := mt (hP_iff_P0 3 (Or.inl rfl)).mp h34.1
        have h4nP : 4 ∉ P_T := mt (hP_iff_P0 4 (Or.inr (Or.inl rfl))).mp h34.2
        have h6n : 6 ∉ P₀ := fun h6 => by
          have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
          refine hkill_single 6 h6P fun a ha h6B => ?_
          have h7B := hlock ha (Or.inr (Or.inr rfl)) h6B h7P (by decide)
          have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_Xarc h7XT h7B)) (by decide)
          have hPeq := ((e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
          exact h4nP (harc_sub_P a (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
        have h5 : 5 ∈ P₀ := by
          by_contra h5n; have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
          refine hkill_single 7 h7P fun a ha h7B => ?_
          have hsub := Finset.Subset.trans (G8_L11_conf.ancIn_subset (cyclicArcF F a.1 a.2) (cyclicArcF F a.1 a.2 \ cyclicArcI I a.1 a.2)) (harc_sub_P a)
          rcases (e11_props (ha_E11 a ha h7B)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h3a | h4a | h5a
          · exact h3nP (hsub h3a)
          · exact h4nP (hsub h4a)
          · exact h5nP (hsub h5a)
        have hP0eq : P₀ = {5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h34.1, h34.2, h5, h6n]
        rw [hXTeq, hP0eq]; decide
  · -- Case 1: `7 ∉ P₀` → Clause 2!
    have h7nXT : 7 ∉ X_T := fun h => h7P0 (G8_L11_conf.subset_ancIn hX h)
    have h6nP0 : 6 ∉ P₀ := fun h6 => by
      have := g8_mem_ancIn_6_imp (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX] at this
      exact (this h6).elim hXT_not016.2.2 h7nXT
    have hv_in_XT : ∀ u : Fin 8, (u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) → u ∈ P₀ → u ∈ X_T := fun u hu4 huP0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp huP0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact (Finset.mem_inter.mp hv).1
      · exfalso; have hwA : w ∈ P₀ := G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
        rcases hu4 with rfl | rfl | rfl | rfl
        · exact h6nP0 (g8_dir_from_2 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_3 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_4 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_5 hw.2.2 ▸ hwA)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      by_contra h0n; have h0nP : 0 ∉ P_T := fun h => h0n (G8_L11_conf.ancIn_closed h h3 (by decide))
      have h3XT := hv_in_XT 3 (Or.inr (Or.inl rfl)) h3
      exact hkill_single 3 (hX h3XT) fun a ha h3B => h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).1 (hXT_in_Xarc h3XT h3B)))
    have h40 : 4 ∈ P₀ → 0 ∈ P₀ := fun h4 => by
      by_contra h0n; have h0nP : 0 ∉ P_T := fun h => h0n (G8_L11_conf.ancIn_closed h h4 (by decide))
      have h4XT := hv_in_XT 4 (Or.inr (Or.inr (Or.inl rfl))) h4
      exact hkill_single 4 (hX h4XT) fun a ha h4B => h0nP (harc_sub_P a ((inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.1 (hXT_in_Xarc h4XT h4B)))
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      by_contra hno; have h2XT := hv_in_XT 2 (Or.inl rfl) h2
      exact hkill_single 2 (hX h2XT) fun a ha h2B => by
        have ⟨h0B, h1B⟩ := (inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.1 (hXT_in_Xarc h2XT h2B)
        exact hno ⟨G8_L11_conf.ancIn_closed (harc_sub_P a h0B) h2 (by decide), G8_L11_conf.ancIn_closed (harc_sub_P a h1B) h2 (by decide)⟩
    have h501 : 5 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h5 => by
      by_contra hno; have h5XT := hv_in_XT 5 (Or.inr (Or.inr (Or.inr rfl))) h5
      exact hkill_single 5 (hX h5XT) fun a ha h5B => by
        have ⟨h0B, h1B⟩ := (inv11Core_parents Finset.sdiff_subset (ha_core a ha)).2.2.2 (hXT_in_Xarc h5XT h5B)
        have h1P0 := G8_L11_conf.ancIn_closed (harc_sub_P a h1B) h5 (by decide)
        exact hno ⟨G8_L11_conf.ancIn_closed (harc_sub_P a h0B) h1P0 (by decide), h1P0⟩
    have h10 : 1 ∈ P₀ → 0 ∈ P₀ := fun h1P0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
      · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
        · exact (h201 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)).1
        · exact (h501 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)).1
    have h0P0 : 0 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
      have hxA : x ∈ P₀ := G8_L11_conf.subset_ancIn hX hx
      fin_cases x
      · exact False.elim (hXT_not016.1 hx)
      · exact False.elim (hXT_not016.2.1 hx)
      · exact (h201 hxA).1
      · exact h30 hxA
      · exact h40 hxA
      · exact (h501 hxA).1
      · exact False.elim (h6nP0 hxA)
      · exact False.elim (h7P0 hxA)
    apply hnotInv; unfold Inv11; rw [Finset.inter_eq_left.mpr hX]; right; left
    exact ⟨h7P0, h6nP0, hXT_not016.1, hXT_not016.2.1, h30, h40, h201, h501, h10, h0P0⟩

/-! #### 4H. Preservation of `Inv11` under `tnGenMCT` and `tnTwoSidedOpSwap` (L10!) -/

private lemma mem_interToU8_iff {A B : Finset (Fin 8)} {v : Fin 8} :
    v ∈ interToU G8_L11_conf A B ↔ v ∈ A ∧ ∃ w ∈ B, G8_L11_conf.dir v w := by
  simp [interToU]

private lemma inv11_genMCT {X_T P_T L M R S : Finset (Fin 8)}
    (hX : X_T ⊆ P_T) (hL : L ⊆ P_T) (hM : M ⊆ P_T) (hR : R ⊆ P_T)
    (hdLM : Disjoint L M) (_hdLR : Disjoint L R) (hdMR : Disjoint M R)
    (hlLM : NoCrossLatent G8_L11_conf L M) (_hlLR : NoCrossLatent G8_L11_conf L R)
    (hlMR : NoCrossLatent G8_L11_conf M R)
    (_hlWL : NoCrossLatent G8_L11_conf (P_T \ (L ∪ M ∪ R)) L)
    (hlWM : NoCrossLatent G8_L11_conf (P_T \ (L ∪ M ∪ R)) M)
    (_hlWR : NoCrossLatent G8_L11_conf (P_T \ (L ∪ M ∪ R)) R)
    (hS : S ⊆ P_T \ (L ∪ M ∪ R)) (hMX : Disjoint M X_T)
    (_h1 : ∀ u ∈ L, ∀ w ∈ R, ¬ G8_L11_conf.dir u w)
    (_h2 : ∀ u ∈ R, ∀ w ∈ L, ¬ G8_L11_conf.dir u w)
    (h3 : ∀ u ∈ M, ∀ w ∈ L, ¬ G8_L11_conf.dir u w)
    (_h4 : ∀ u ∈ R, ∀ w ∈ M, ¬ G8_L11_conf.dir u w)
    (h5 : ∀ u ∈ M, ∀ w ∈ P_T \ (L ∪ M ∪ R), ¬ G8_L11_conf.dir u w)
    (_h6 : ∀ p ∈ (P_T \ (L ∪ M ∪ R)) \ S, ∀ u ∈ M, ¬ G8_L11_conf.dir p u)
    (hp1 : Inv11 ((interToU G8_L11_conf L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪ interToU G8_L11_conf M R) (L ∪ M))
    (hp2 : Inv11 (interToU G8_L11_conf R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T)) (M ∪ R))
    (_hp3 : Inv11 ((interToU G8_L11_conf L (P_T \ (L ∪ M ∪ R)) ∪ (L ∩ X_T)) ∪
      (interToU G8_L11_conf R (P_T \ (L ∪ M ∪ R)) ∪ (R ∩ X_T))) (L ∪ M ∪ R))
    (hp4 : Inv11 (X_T ∪ interToU G8_L11_conf L M ∪ S) (P_T \ M)) :
    Inv11 X_T P_T := by
  set W := P_T \ (L ∪ M ∪ R)
  set X1 := (interToU G8_L11_conf L W ∪ (L ∩ X_T)) ∪ interToU G8_L11_conf M R
  set X2 := interToU G8_L11_conf R W ∪ (R ∩ X_T)
  set X4 := X_T ∪ interToU G8_L11_conf L M ∪ S
  have hX4_sub : X4 ⊆ P_T \ M := by
    intro v hv; simp only [X4, Finset.mem_union] at hv
    rcases hv with (hvX | hvLM) | hvS
    · exact Finset.mem_sdiff.mpr ⟨hX hvX, Finset.disjoint_right.mp hMX hvX⟩
    · have hvL := (mem_interToU8_iff.mp hvLM).1
      exact Finset.mem_sdiff.mpr ⟨hL hvL, Finset.disjoint_left.mp hdLM hvL⟩
    · have hvW := hS hvS
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvW).1, fun hvM =>
        (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvM))⟩
  have hXT_sub_X4 : X_T ⊆ X4 := Finset.subset_union_left.trans Finset.subset_union_left
  have hp4_XT : Inv11 X_T (P_T \ M) := inv11_r1 hX4_sub hXT_sub_X4 hp4
  have hX1_sub : X1 ⊆ L ∪ M := by
    intro v hv; simp only [X1, Finset.mem_union, Finset.mem_inter] at hv
    rcases hv with (h | ⟨h, _⟩) | h
    · exact Finset.mem_union_left _ (mem_interToU8_iff.mp h).1
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (mem_interToU8_iff.mp h).1
  have hX2_sub : X2 ⊆ M ∪ R := by
    intro v hv; simp only [X2, Finset.mem_union, Finset.mem_inter] at hv
    rcases hv with h | ⟨h, _⟩
    · exact Finset.mem_union_right _ (mem_interToU8_iff.mp h).1
    · exact Finset.mem_union_right _ h
  have hp1_not016 := inv11_not_mem_X hp1; rw [Finset.inter_eq_left.mpr hX1_sub] at hp1_not016
  have hp4_not016 := inv11_not_mem_X hp4; rw [Finset.inter_eq_left.mpr hX4_sub] at hp4_not016
  set P₀ := G8_L11_conf.ancIn P_T X_T
  by_cases hM0 : Disjoint M P₀
  · have hanc_eq : G8_L11_conf.ancIn P_T X_T = G8_L11_conf.ancIn (P_T \ M) X_T := by
      apply Finset.Subset.antisymm
      · intro u hu; rcases G8_L11_conf.mem_ancIn_iff.mp hu with ⟨v, hv, _, hp⟩
        have hlift : ∀ a, Relation.ReflTransGen (G8_L11_conf.dirIn P_T) a v →
            a ∈ P_T \ M ∧ Relation.ReflTransGen (G8_L11_conf.dirIn (P_T \ M)) a v := by
          intro a hp'; induction hp' using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2, Finset.disjoint_right.mp hMX (Finset.mem_inter.mp hv).1⟩, .refl⟩
          | @head p q hpq hqv ih =>
            have hpPM : p ∈ P_T \ M := Finset.mem_sdiff.mpr ⟨hpq.1, Finset.disjoint_right.mp hM0
              (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hpq.1, .head hpq hqv⟩)⟩
            exact ⟨hpPM, .head ⟨hpPM, ih.1, hpq.2.2⟩ ih.2⟩
        rcases hlift u hp with ⟨huPM, hpPM⟩
        exact G8_L11_conf.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1,
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv).2, Finset.disjoint_right.mp hMX (Finset.mem_inter.mp hv).1⟩⟩, huPM, hpPM⟩
      · exact g8_ancIn_mono_P Finset.sdiff_subset
    unfold Inv11 at hp4_XT ⊢
    rw [Finset.inter_eq_left.mpr (hXT_sub_X4.trans hX4_sub)] at hp4_XT
    rw [Finset.inter_eq_left.mpr hX, hanc_eq]; exact hp4_XT
  · have hex_m : ∃ m ∈ M ∩ P₀, ∃ r ∈ R, G8_L11_conf.dir m r := by
      rw [Finset.not_disjoint_iff] at hM0
      obtain ⟨m₀, hm₀M, hm₀P0⟩ := hM0
      rcases G8_L11_conf.mem_ancIn_iff.mp hm₀P0 with ⟨v, hv, _, hp⟩
      have hwalk : ∀ a, Relation.ReflTransGen (G8_L11_conf.dirIn P_T) a v → a ∈ M →
          ∃ m ∈ M ∩ P₀, ∃ r ∈ R, G8_L11_conf.dir m r := by
        intro a hp' haM; induction hp' using Relation.ReflTransGen.head_induction_on with
        | refl => exact False.elim (Finset.disjoint_left.mp hMX haM (Finset.mem_inter.mp hv).1)
        | @head p q hpq hqv ih =>
          by_cases hqM : q ∈ M
          · exact ih hqM
          · have hqR : q ∈ R := by
              by_contra hqNotR
              by_cases hqL : q ∈ L
              · exact h3 p haM q hqL hpq.2.2
              · exact h5 p haM q (Finset.mem_sdiff.mpr ⟨hpq.2.1, fun hU => by
                  simp only [Finset.mem_union] at hU; rcases hU with (h | h) | h; exact hqL h; exact hqM h; exact hqNotR h⟩) hpq.2.2
            exact ⟨p, Finset.mem_inter.mpr ⟨haM, G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hpq.1, .head hpq hqv⟩⟩, q, hqR, hpq.2.2⟩
      exact hwalk m₀ hp hm₀M
    obtain ⟨m, hmMP0, r, hrR, hmr⟩ := hex_m
    have hmM : m ∈ M := (Finset.mem_inter.mp hmMP0).1
    have hmP0 : m ∈ P₀ := (Finset.mem_inter.mp hmMP0).2
    have hmX1 : m ∈ X1 := Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨hmM, r, hrR, hmr⟩)
    have hA_in_M : ∀ {u v : Fin 8}, u ∈ M → v ∈ P_T → (u = 0 ∨ u = 1 ∨ u = 2) → (v = 0 ∨ v = 1 ∨ v = 2) → v ∈ M := by
      intro u v huM hvP hu3 hv3; by_contra hvNotM
      have hdis : ∀ B : Finset (Fin 8), NoCrossLatent G8_L11_conf B M → v ∈ B → False := fun B hl hvB => by
        have hnb := g8_noCrossLatent_A hl v hvB hv3 u huM
        rcases hu3 with rfl | rfl | rfl; exact hnb.1 rfl; exact hnb.2.1 rfl; exact hnb.2.2 rfl
      by_cases hvL : v ∈ L
      · exact hdis L hlLM hvL
      · by_cases hvR : v ∈ R
        · exact hdis R (fun u' ⟨h1', h2'⟩ => hlMR u' ⟨h2', h1'⟩) hvR
        · exact hdis W hlWM (Finset.mem_sdiff.mpr ⟨hvP, fun hU => by
            simp only [Finset.mem_union] at hU; rcases hU with (h | h) | h; exact hvL h; exact hvNotM h; exact hvR h⟩)
    have hp1' : Inv11Core X1 (G8_L11_conf.ancIn (L ∪ M) X1) := by simpa [Inv11, Finset.inter_eq_left.mpr hX1_sub] using hp1
    have hp2' : Inv11Core X2 (G8_L11_conf.ancIn (M ∪ R) X2) := by simpa [Inv11, Finset.inter_eq_left.mpr hX2_sub] using hp2
    have hp4' : Inv11Core X4 (G8_L11_conf.ancIn (P_T \ M) X4) := by simpa [Inv11, Finset.inter_eq_left.mpr hX4_sub] using hp4
    have hm2345 : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
      fin_cases m
      · exact False.elim (hp1_not016.1 hmX1)
      · exact False.elim (hp1_not016.2.1 hmX1)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact False.elim (hp1_not016.2.2 hmX1)
      · exact False.elim (g8_dir_from_7 hmr)
    rcases hm2345 with rfl | rfl | rfl | rfl
    · -- `m = 2`: `r = 6 ∈ R`, `7 ∈ X_T`, `7 ∈ R`, puts `2 ∈ ancIn (M ∪ R) X2` → impossible in `E11_pairs`!
      exfalso
      have hr6 : r = 6 := g8_dir_from_2 hmr; subst hr6
      have h6nXT : 6 ∉ X_T := fun h => hp4_not016.2.2 (hXT_sub_X4 h)
      have h7XT : 7 ∈ X_T := by
        rcases G8_L11_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw6 : w = 6 := g8_dir_from_2 hw.2.2; subst hw6
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, hp''⟩
          · exact False.elim (h6nXT (Finset.mem_inter.mp hv).1)
          · have hz7 : z = 7 := g8_dir_from_6 hz.2.2; subst hz7
            rcases Relation.ReflTransGen.cases_head hp'' with rfl | ⟨y, hy, _⟩
            · exact (Finset.mem_inter.mp hv).1
            · exact False.elim (g8_dir_from_7 hy.2.2)
      have h7R : 7 ∈ R := by
        by_contra h7nR
        have h7W : 7 ∈ W := Finset.mem_sdiff.mpr ⟨hX h7XT, fun hU => by
          simp only [Finset.mem_union] at hU; rcases hU with (h | h) | h
          · exact _h2 6 hrR 7 h (by decide)
          · exact Finset.disjoint_right.mp hMX h7XT h
          · exact h7nR h⟩
        have h2n := inv11_not_mem_X hp2; rw [Finset.inter_eq_left.mpr hX2_sub] at h2n
        exact h2n.2.2 (Finset.mem_union_left _ (mem_interToU8_iff.mpr ⟨hrR, 7, h7W, by decide⟩))
      have h7X2 : 7 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h7R, h7XT⟩)
      have h2anc2 : 2 ∈ G8_L11_conf.ancIn (M ∪ R) X2 :=
        G8_L11_conf.ancIn_closed (Finset.mem_union_left _ hmM)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_right _ hrR) (G8_L11_conf.subset_ancIn hX2_sub h7X2) (by decide)) (by decide)
      rcases hp2' with h1' | ⟨h7n, _⟩ | hE
      · rw [h1'] at h7X2; exact Finset.notMem_empty _ h7X2
      · exact h7n (G8_L11_conf.subset_ancIn hX2_sub h7X2)
      · exact (e11_props hE).2.2.2.2.2.2.2.1 h2anc2
    · -- `m = 3` (symmetric to `m = 4`): `r = 7 ∈ R ∩ X_T`!
      have hr7 : r = 7 := g8_dir_from_3 hmr; subst hr7
      have h7XT : 7 ∈ X_T := by
        rcases G8_L11_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw7 : w = 7 := g8_dir_from_3 hw.2.2; subst hw7
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨y, hy, _⟩
          · exact (Finset.mem_inter.mp hv).1
          · exact False.elim (g8_dir_from_7 hy.2.2)
      have h0LM : 0 ∈ L ∪ M := (inv11Core_parents hX1_sub hp1').1 hmX1
      have h0M : 0 ∈ M := (Finset.mem_union.mp h0LM).resolve_left fun h0L =>
        hp4_not016.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h0L, 3, hmM, by decide⟩)))
      have h7X2 : 7 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrR, h7XT⟩)
      have h0anc2 : 0 ∈ G8_L11_conf.ancIn (M ∪ R) X2 :=
        G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h0M)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ hmM) (G8_L11_conf.subset_ancIn hX2_sub h7X2) (by decide)) (by decide)
      have hp2_E11 : (X2, G8_L11_conf.ancIn (M ∪ R) X2) ∈ E11_pairs := by
        rcases hp2' with h1' | ⟨h7n, _⟩ | hE
        · rw [h1'] at h7X2; exact False.elim (Finset.notMem_empty _ h7X2)
        · exact False.elim (h7n (G8_L11_conf.subset_ancIn hX2_sub h7X2))
        · exact hE
      have h5MR : 5 ∈ M ∪ R := G8_L11_conf.ancIn_subset _ _ ((e11_props hp2_E11).2.2.2.2.2.2.2.2.2.2.1 h0anc2).1
      have h5R : 5 ∈ R := (Finset.mem_union.mp h5MR).resolve_left fun h5M => by
        have h1LM := ((inv11Core_parents hX1_sub hp1').2.2.2 (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h5M, 7, hrR, by decide⟩))).2
        have h1M : 1 ∈ M := hA_in_M h0M (Finset.union_subset hL hM h1LM) (Or.inl rfl) (Or.inr (Or.inl rfl))
        exact (e11_props hp2_E11).2.2.2.2.2.2.1 (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h1M)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h5M) (G8_L11_conf.subset_ancIn hX2_sub h7X2) (by decide)) (by decide))
      have h1nP : 1 ∉ P_T := fun h1P =>
        hp1_not016.2.1 (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨hA_in_M h0M h1P (Or.inl rfl) (Or.inr (Or.inl rfl)), 5, h5R, by decide⟩))
      have h6nP : 6 ∉ P_T := fun h6P => by
        by_cases h6M : 6 ∈ M
        · exact hp1_not016.2.2 (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h6M, 7, hrR, by decide⟩))
        · have h7X4 : 7 ∈ X4 := hXT_sub_X4 h7XT
          have h6anc4 : 6 ∈ G8_L11_conf.ancIn (P_T \ M) X4 :=
            G8_L11_conf.ancIn_closed (Finset.mem_sdiff.mpr ⟨h6P, h6M⟩) (G8_L11_conf.subset_ancIn hX4_sub h7X4) (by decide)
          have h5anc4 : 5 ∈ G8_L11_conf.ancIn (P_T \ M) X4 :=
            G8_L11_conf.ancIn_closed (Finset.mem_sdiff.mpr ⟨hR h5R, Finset.disjoint_right.mp hdMR h5R⟩)
              (G8_L11_conf.subset_ancIn hX4_sub h7X4) (by decide)
          rcases hp4' with h1' | ⟨h7n, _⟩ | hE
          · rw [h1'] at h7X4; exact Finset.notMem_empty _ h7X4
          · exact h7n (G8_L11_conf.subset_ancIn hX4_sub h7X4)
          · have hPeq := ((e11_props hE).2.2.2.2.2.2.2.2.2.1 h6anc4).2
            rw [hPeq] at h5anc4; exact absurd h5anc4 (by decide)
      have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
        rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
        · exact Finset.disjoint_left.mp hMX (hA_in_M h0M (Finset.mem_inter.mp hv).2 (Or.inl rfl) (Or.inr (Or.inr rfl))) (Finset.mem_inter.mp hv).1
        · exact h6nP (g8_dir_from_2 hw.2.2 ▸ hw.2.1)
      have h5nXT : 5 ∉ X_T := fun h5XT => h1nP (Finset.sdiff_subset ((inv11Core_parents hX4_sub hp4').2.2.2 (hXT_sub_X4 h5XT)).2)
      have h0P0 : 0 ∈ P₀ := G8_L11_conf.ancIn_closed (hM h0M) hmP0 (by decide)
      have h7P0 : 7 ∈ P₀ := G8_L11_conf.subset_ancIn hX h7XT
      have h5P0 : 5 ∈ P₀ := G8_L11_conf.ancIn_closed (hR h5R) h7P0 (by decide)
      have h1nP0 : 1 ∉ P₀ := fun h => h1nP (G8_L11_conf.ancIn_subset _ _ h)
      have h6nP0 : 6 ∉ P₀ := fun h => h6nP (G8_L11_conf.ancIn_subset _ _ h)
      have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔ v = 0 ∨ v = 3 ∨ (v = 4 ∧ 4 ∈ P₀) ∨ v = 5 ∨ v = 7 := fun v => by
        fin_cases v <;> simp [h0P0, h1nP0, h2nP0, hmP0, h5P0, h6nP0, h7P0]
      have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G8_L11_conf.subset_ancIn hX h)
      have hmemXT : ∀ v : Fin 8, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 7 := fun v => by
        have h0nXT : 0 ∉ X_T := fun h => hp4_not016.1 (hXT_sub_X4 h)
        have h1nXT : 1 ∉ X_T := fun h => hp4_not016.2.1 (hXT_sub_X4 h)
        have h6nXT : 6 ∉ X_T := fun h => hp4_not016.2.2 (hXT_sub_X4 h)
        fin_cases v <;> simp [h0nXT, h1nXT, h6nXT, h2nXT, h5nXT, h7XT]
      unfold Inv11; rw [Finset.inter_eq_left.mpr hX]; right; right; change (X_T, P₀) ∈ E11_pairs
      by_cases h4 : 4 ∈ P₀
      · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h4]
        by_cases h3X : 3 ∈ X_T <;> by_cases h4X : 4 ∈ X_T
        · have : X_T = {3, 4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
      · have h4X : 4 ∉ X_T := fun h => h4 (G8_L11_conf.subset_ancIn hX h)
        have hP0eq : P₀ = {0, 3, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h4]
        by_cases h3X : 3 ∈ X_T
        · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
    · -- `m = 4`: identical to `m = 3`!
      have hr7 : r = 7 := g8_dir_from_4 hmr; subst hr7
      have h7XT : 7 ∈ X_T := by
        rcases G8_L11_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw7 : w = 7 := g8_dir_from_4 hw.2.2; subst hw7
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨y, hy, _⟩
          · exact (Finset.mem_inter.mp hv).1
          · exact False.elim (g8_dir_from_7 hy.2.2)
      have h0LM : 0 ∈ L ∪ M := (inv11Core_parents hX1_sub hp1').2.1 hmX1
      have h0M : 0 ∈ M := (Finset.mem_union.mp h0LM).resolve_left fun h0L =>
        hp4_not016.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h0L, 4, hmM, by decide⟩)))
      have h7X2 : 7 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrR, h7XT⟩)
      have h0anc2 : 0 ∈ G8_L11_conf.ancIn (M ∪ R) X2 :=
        G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h0M)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ hmM) (G8_L11_conf.subset_ancIn hX2_sub h7X2) (by decide)) (by decide)
      have hp2_E11 : (X2, G8_L11_conf.ancIn (M ∪ R) X2) ∈ E11_pairs := by
        rcases hp2' with h1' | ⟨h7n, _⟩ | hE
        · rw [h1'] at h7X2; exact False.elim (Finset.notMem_empty _ h7X2)
        · exact False.elim (h7n (G8_L11_conf.subset_ancIn hX2_sub h7X2))
        · exact hE
      have h5MR : 5 ∈ M ∪ R := G8_L11_conf.ancIn_subset _ _ ((e11_props hp2_E11).2.2.2.2.2.2.2.2.2.2.1 h0anc2).1
      have h5R : 5 ∈ R := (Finset.mem_union.mp h5MR).resolve_left fun h5M => by
        have h1LM := ((inv11Core_parents hX1_sub hp1').2.2.2 (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h5M, 7, hrR, by decide⟩))).2
        have h1M : 1 ∈ M := hA_in_M h0M (Finset.union_subset hL hM h1LM) (Or.inl rfl) (Or.inr (Or.inl rfl))
        exact (e11_props hp2_E11).2.2.2.2.2.2.1 (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h1M)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h5M) (G8_L11_conf.subset_ancIn hX2_sub h7X2) (by decide)) (by decide))
      have h1nP : 1 ∉ P_T := fun h1P =>
        hp1_not016.2.1 (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨hA_in_M h0M h1P (Or.inl rfl) (Or.inr (Or.inl rfl)), 5, h5R, by decide⟩))
      have h6nP : 6 ∉ P_T := fun h6P => by
        by_cases h6M : 6 ∈ M
        · exact hp1_not016.2.2 (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h6M, 7, hrR, by decide⟩))
        · have h7X4 : 7 ∈ X4 := hXT_sub_X4 h7XT
          have h6anc4 : 6 ∈ G8_L11_conf.ancIn (P_T \ M) X4 :=
            G8_L11_conf.ancIn_closed (Finset.mem_sdiff.mpr ⟨h6P, h6M⟩) (G8_L11_conf.subset_ancIn hX4_sub h7X4) (by decide)
          have h5anc4 : 5 ∈ G8_L11_conf.ancIn (P_T \ M) X4 :=
            G8_L11_conf.ancIn_closed (Finset.mem_sdiff.mpr ⟨hR h5R, Finset.disjoint_right.mp hdMR h5R⟩)
              (G8_L11_conf.subset_ancIn hX4_sub h7X4) (by decide)
          rcases hp4' with h1' | ⟨h7n, _⟩ | hE
          · rw [h1'] at h7X4; exact Finset.notMem_empty _ h7X4
          · exact h7n (G8_L11_conf.subset_ancIn hX4_sub h7X4)
          · have hPeq := ((e11_props hE).2.2.2.2.2.2.2.2.2.1 h6anc4).2
            rw [hPeq] at h5anc4; exact absurd h5anc4 (by decide)
      have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
        rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
        · exact Finset.disjoint_left.mp hMX (hA_in_M h0M (Finset.mem_inter.mp hv).2 (Or.inl rfl) (Or.inr (Or.inr rfl))) (Finset.mem_inter.mp hv).1
        · exact h6nP (g8_dir_from_2 hw.2.2 ▸ hw.2.1)
      have h5nXT : 5 ∉ X_T := fun h5XT => h1nP (Finset.sdiff_subset ((inv11Core_parents hX4_sub hp4').2.2.2 (hXT_sub_X4 h5XT)).2)
      have h0P0 : 0 ∈ P₀ := G8_L11_conf.ancIn_closed (hM h0M) hmP0 (by decide)
      have h7P0 : 7 ∈ P₀ := G8_L11_conf.subset_ancIn hX h7XT
      have h5P0 : 5 ∈ P₀ := G8_L11_conf.ancIn_closed (hR h5R) h7P0 (by decide)
      have h1nP0 : 1 ∉ P₀ := fun h => h1nP (G8_L11_conf.ancIn_subset _ _ h)
      have h6nP0 : 6 ∉ P₀ := fun h => h6nP (G8_L11_conf.ancIn_subset _ _ h)
      have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔ v = 0 ∨ (v = 3 ∧ 3 ∈ P₀) ∨ v = 4 ∨ v = 5 ∨ v = 7 := fun v => by
        fin_cases v <;> simp [h0P0, h1nP0, h2nP0, hmP0, h5P0, h6nP0, h7P0]
      have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G8_L11_conf.subset_ancIn hX h)
      have hmemXT : ∀ v : Fin 8, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 7 := fun v => by
        have h0nXT : 0 ∉ X_T := fun h => hp4_not016.1 (hXT_sub_X4 h)
        have h1nXT : 1 ∉ X_T := fun h => hp4_not016.2.1 (hXT_sub_X4 h)
        have h6nXT : 6 ∉ X_T := fun h => hp4_not016.2.2 (hXT_sub_X4 h)
        fin_cases v <;> simp [h0nXT, h1nXT, h6nXT, h2nXT, h5nXT, h7XT]
      unfold Inv11; rw [Finset.inter_eq_left.mpr hX]; right; right; change (X_T, P₀) ∈ E11_pairs
      by_cases h3 : 3 ∈ P₀
      · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h3]
        by_cases h3X : 3 ∈ X_T <;> by_cases h4X : 4 ∈ X_T
        · have : X_T = {3, 4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
      · have h3X : 3 ∉ X_T := fun h => h3 (G8_L11_conf.subset_ancIn hX h)
        have hP0eq : P₀ = {0, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h3]
        by_cases h4X : 4 ∈ X_T
        · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
    · -- `m = 5`: `r = 7 ∈ R`, `5 ∈ X1 → 1 ∈ L ∪ M → 1 ∈ M → 1 ∈ ancIn (M ∪ R) X2`, impossible in `E11_pairs`!
      exfalso
      have hr7 : r = 7 := g8_dir_from_5 hmr; subst hr7
      have h7XT : 7 ∈ X_T := by
        rcases G8_L11_conf.mem_ancIn_iff.mp hmP0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
        · exact False.elim (Finset.disjoint_left.mp hMX hmM (Finset.mem_inter.mp hv).1)
        · have hw7 : w = 7 := g8_dir_from_5 hw.2.2; subst hw7
          rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨y, hy, _⟩
          · exact (Finset.mem_inter.mp hv).1
          · exact False.elim (g8_dir_from_7 hy.2.2)
      have h1LM : 1 ∈ L ∪ M := ((inv11Core_parents hX1_sub hp1').2.2.2 hmX1).2
      have h1M : 1 ∈ M := (Finset.mem_union.mp h1LM).resolve_left fun h1L =>
        hp4_not016.2.1 (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_interToU8_iff.mpr ⟨h1L, 5, hmM, by decide⟩)))
      have h7X2 : 7 ∈ X2 := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hrR, h7XT⟩)
      have h1anc2 : 1 ∈ G8_L11_conf.ancIn (M ∪ R) X2 :=
        G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h1M)
          (G8_L11_conf.ancIn_closed (Finset.mem_union_left _ hmM) (G8_L11_conf.subset_ancIn hX2_sub h7X2) (by decide)) (by decide)
      rcases hp2' with h1' | ⟨h7n, _⟩ | hE
      · rw [h1'] at h7X2; exact Finset.notMem_empty _ h7X2
      · exact h7n (G8_L11_conf.subset_ancIn hX2_sub h7X2)
      · exact (e11_props hE).2.2.2.2.2.2.1 h1anc2

set_option maxHeartbeats 800000 in
/-- **Preservation of `Inv11` under Level-10 `tnTwoSidedOpSwap` (`inv11_twoSidedOpSwap`):**
Combines `not_twoSidedOpSwap_of_int_weight` (1D `ℤ`-weights `w_master`, `w_no3`, `w_0FK`) with
`not_twoSidedOpSwap_of_parity` (the `GF(2)` parity invariant `sK ⊕ wire(i₄) ⊕ wire(i₆)`)! -/
private lemma inv11_twoSidedOpSwap {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_K F_E I_K I_E : Finset (Fin 8)} {F_B I_x I_B I_y : K → Finset (Fin 8)}
    {𝒢 ℱ : Finset (Finset K)}
    (hX_sub : X_T ⊆ P_T) (hF_part : F_K ∪ Finset.univ.biUnion F_B ∪ F_E = P_T)
    (hFK_FB : ∀ i, Disjoint F_K (F_B i)) (hFK_FE : Disjoint F_K F_E)
    (hFB_FB : ∀ i j, i ≠ j → Disjoint (F_B i) (F_B j)) (hFB_FE : ∀ i, Disjoint (F_B i) F_E)
    (hlFK_FB : ∀ i, NoCrossLatent G8_L11_conf F_K (F_B i)) (hlFK_FE : NoCrossLatent G8_L11_conf F_K F_E)
    (hlFB_FB : ∀ i j, i ≠ j → NoCrossLatent G8_L11_conf (F_B i) (F_B j))
    (hlFB_FE : ∀ i, NoCrossLatent G8_L11_conf (F_B i) F_E)
    (hI_part : I_K ∪ Finset.univ.biUnion I_x ∪ Finset.univ.biUnion I_B ∪ Finset.univ.biUnion I_y ∪ I_E = P_T \ X_T)
    (_hIK_Ix : ∀ i, Disjoint I_K (I_x i)) (_hIK_IB : ∀ i, Disjoint I_K (I_B i))
    (_hIK_Iy : ∀ i, Disjoint I_K (I_y i)) (_hIK_IE : Disjoint I_K I_E)
    (hIx_Ix : ∀ i j, i ≠ j → Disjoint (I_x i) (I_x j))
    (hIx_IB : ∀ i j, Disjoint (I_x i) (I_B j)) (hIx_Iy : ∀ i j, Disjoint (I_x i) (I_y j))
    (hIx_IE : ∀ i, Disjoint (I_x i) I_E)
    (hIB_IB : ∀ i j, i ≠ j → Disjoint (I_B i) (I_B j)) (hIB_Iy : ∀ i j, Disjoint (I_B i) (I_y j))
    (hIB_IE : ∀ i, Disjoint (I_B i) I_E) (hIy_Iy : ∀ i j, i ≠ j → Disjoint (I_y i) (I_y j))
    (hIy_IE : ∀ i, Disjoint (I_y i) I_E)
    (hIK_sub : I_K ⊆ F_K) (hIx_sub : ∀ i, I_x i ⊆ F_K)
    (hIB_sub : ∀ i, I_B i ⊆ F_B i) (hIy_sub : ∀ i, I_y i ⊆ F_B i) (hIE_sub : I_E ⊆ F_E)
    (hdep_FK : (F_K ∪ paSet G8_L11_conf F_K) ∩ (P_T \ X_T) ⊆ I_K ∪ Finset.univ.biUnion I_x)
    (hdep_FB : ∀ i, (F_B i ∪ paSet G8_L11_conf (F_B i)) ∩ (P_T \ X_T) ⊆ I_x i ∪ I_B i ∪ I_y i)
    (hdep_FE : (F_E ∪ paSet G8_L11_conf F_E) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I_y ∪ I_E)
    (hY : ∀ T ∈ 𝒢, Inv11 ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B)) (F_K ∪ T.biUnion F_B))
    (hX : ∀ S ∈ ℱ, Inv11 ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E)) (S.biUnion F_B ∪ F_E))
    (hpath : Relation.ReflTransGen (TwoSidedOpSwapStep 𝒢 ℱ)
      ⟨false, false, fun _ => .f0⟩ ⟨true, true, fun _ => .f1⟩) :
    Inv11 X_T P_T := by
  by_contra hnotInv
  have hXne : X_T ≠ ∅ := fun h => hnotInv (by unfold Inv11; rw [Finset.inter_eq_left.mpr hX_sub]; exact Or.inl h)
  have hGne : 𝒢.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_twoSidedOpSwap_empty_G hpath
  have hFne : ℱ.Nonempty := by rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_twoSidedOpSwap_empty_F hpath
  obtain ⟨T₀, hT₀⟩ := hGne; obtain ⟨S₀, hS₀⟩ := hFne
  set M := P_T \ X_T
  -- Vertex-weight lifting to `not_twoSidedOpSwap_of_int_weight`!
  have hkill_w : ∀ w : Fin 8 → ℤ,
      (∀ T ∈ 𝒢, ∑ v ∈ F_K ∪ T.biUnion F_B, w v = 0) →
      (∀ S ∈ ℱ, ∑ v ∈ S.biUnion F_B ∪ F_E, w v = 0) →
      (∑ v ∈ P_T, w v ≠ 0) → False := by
    intro w hGw hFw hPw
    refine not_twoSidedOpSwap_of_int_weight (∑ v ∈ F_K, w v) (∑ v ∈ F_E, w v) (fun i => ∑ v ∈ F_B i, w v)
      (fun T hT => ?_) (fun S hS => ?_) ?_ hpath
    · have hd : Disjoint F_K (T.biUnion F_B) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) h1 hi
      rw [← Finset.sum_biUnion (fun i _ j _ h => hFB_FB i j h), ← Finset.sum_union hd]; exact hGw T hT
    · have hd : Disjoint (S.biUnion F_B) F_E := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi h2
      rw [← Finset.sum_biUnion (fun i _ j _ h => hFB_FB i j h), ← Finset.sum_union hd]; exact hFw S hS
    · have hd1 : Disjoint F_K (Finset.univ.biUnion F_B) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) h1 hi
      have hd2 : Disjoint (F_K ∪ Finset.univ.biUnion F_B) F_E := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_union.mp h1 with h | h
        · exact Finset.disjoint_left.mp hFK_FE h h2
        · rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi h2
      rw [← Finset.sum_biUnion (fun i _ j _ h => hFB_FB i j h), ← Finset.sum_union hd1, ← Finset.sum_union hd2, hF_part]
      exact hPw
  have hkill_single : ∀ v ∈ P_T, (∀ T ∈ 𝒢, v ∉ F_K ∪ T.biUnion F_B) →
      (∀ S ∈ ℱ, v ∉ S.biUnion F_B ∪ F_E) → False := fun v hvP hG hF =>
    hkill_w (fun u => if u = v then 1 else 0)
      (fun T hT => Finset.sum_eq_zero fun u hu => if_neg (fun (h : u = v) => hG T hT (h ▸ hu)))
      (fun S hS => Finset.sum_eq_zero fun u hu => if_neg (fun (h : u = v) => hF S hS (h ▸ hu)))
      (by rw [Finset.sum_ite_eq' P_T v (fun _ => (1 : ℤ)), if_pos hvP]; decide)
  -- Subsets & X membership helpers
  have hPY_sub : ∀ T : Finset K, F_K ∪ T.biUnion F_B ⊆ P_T := fun T =>
    hF_part ▸ (Finset.union_subset_union_right (Finset.biUnion_subset_biUnion_of_subset_left F_B (Finset.subset_univ T))).trans Finset.subset_union_left
  have hPX_sub : ∀ S : Finset K, S.biUnion F_B ∪ F_E ⊆ P_T := fun S =>
    hF_part ▸ Finset.union_subset ((Finset.biUnion_subset_biUnion_of_subset_left F_B (Finset.subset_univ S)).trans Finset.subset_union_right |>.trans Finset.subset_union_left) Finset.subset_union_right
  have hIK_M : I_K ⊆ M := fun v hv => by rw [← hI_part]; simp [hv]
  have hIx_M : ∀ i, I_x i ⊆ M := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))))
  have hIB_M : ∀ i, I_B i ⊆ M := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)))
  have hIy_M : ∀ i, I_y i ⊆ M := fun i v hv => by
    rw [← hI_part]; exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))
  have hIE_M : I_E ⊆ M := fun v hv => by rw [← hI_part]; simp [hv]
  have hXT_in_XY : ∀ {T : Finset K} {v : Fin 8}, v ∈ X_T → v ∈ F_K ∪ T.biUnion F_B →
      v ∈ (F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B) := fun hvXT hvP =>
    Finset.mem_sdiff.mpr ⟨hvP, fun hI => by
      rcases Finset.mem_union.mp hI with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact (Finset.mem_sdiff.mp (hIK_M h1)).2 hvXT
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact (Finset.mem_sdiff.mp (hIx_M i hi)).2 hvXT
      · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩; exact (Finset.mem_sdiff.mp (hIB_M i hi)).2 hvXT⟩
  have hXT_in_XX : ∀ {S : Finset K} {v : Fin 8}, v ∈ X_T → v ∈ S.biUnion F_B ∪ F_E →
      v ∈ (S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E) := fun hvXT hvP =>
    Finset.mem_sdiff.mpr ⟨hvP, fun hI => by
      rcases Finset.mem_union.mp hI with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact (Finset.mem_sdiff.mp (hIB_M i hi)).2 hvXT
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact (Finset.mem_sdiff.mp (hIy_M i hi)).2 hvXT
      · exact (Finset.mem_sdiff.mp (hIE_M h3)).2 hvXT⟩
  have hY_core : ∀ T ∈ 𝒢, Inv11Core ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B))
      (G8_L11_conf.ancIn (F_K ∪ T.biUnion F_B) ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B))) := fun T hT => by
    simpa [Inv11, Finset.inter_eq_left.mpr Finset.sdiff_subset] using hY T hT
  have hX_core : ∀ S ∈ ℱ, Inv11Core ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
      (G8_L11_conf.ancIn (S.biUnion F_B ∪ F_E) ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))) := fun S hS => by
    simpa [Inv11, Finset.inter_eq_left.mpr Finset.sdiff_subset] using hX S hS
  have hY_not016 : ∀ T ∈ 𝒢, 0 ∉ (F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B) ∧
      1 ∉ (F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B) ∧
      6 ∉ (F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B) := fun T hT => by
    have h := inv11_not_mem_X (hY T hT); rwa [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h
  have hX_not016 : ∀ S ∈ ℱ, 0 ∉ (S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E) ∧
      1 ∉ (S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E) ∧
      6 ∉ (S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E) := fun S hS => by
    have h := inv11_not_mem_X (hX S hS); rwa [Finset.inter_eq_left.mpr Finset.sdiff_subset] at h
  -- Every `v ∈ P_T` lies in SOME `Y(T)` or `X(S)`!
  have hv_in_prem : ∀ v ∈ P_T, (∃ T ∈ 𝒢, v ∈ F_K ∪ T.biUnion F_B) ∨ (∃ S ∈ ℱ, v ∈ S.biUnion F_B ∪ F_E) := fun v hvP => by
    rcases Finset.mem_union.mp (hF_part.symm ▸ hvP) with hKB | hFE
    · rcases Finset.mem_union.mp hKB with hFK | hFB
      · exact Or.inl ⟨T₀, hT₀, Finset.mem_union_left _ hFK⟩
      · rcases Finset.mem_biUnion.mp hFB with ⟨i, _, hvi⟩
        rcases exists_mem_of_twoSidedOpSwap hpath i with ⟨T, hT, hiT⟩ | ⟨S, hS, hiS⟩
        · exact Or.inl ⟨T, hT, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiT, hvi⟩)⟩
        · exact Or.inr ⟨S, hS, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiS, hvi⟩)⟩
    · exact Or.inr ⟨S₀, hS₀, Finset.mem_union_right _ hFE⟩
  have hXT_not016 : 0 ∉ X_T ∧ 1 ∉ X_T ∧ 6 ∉ X_T :=
    ⟨fun h => (hv_in_prem 0 (hX_sub h)).elim (fun ⟨T, hT, hp⟩ => (hY_not016 T hT).1 (hXT_in_XY h hp))
       (fun ⟨S, hS, hp⟩ => (hX_not016 S hS).1 (hXT_in_XX h hp)),
     fun h => (hv_in_prem 1 (hX_sub h)).elim (fun ⟨T, hT, hp⟩ => (hY_not016 T hT).2.1 (hXT_in_XY h hp))
       (fun ⟨S, hS, hp⟩ => (hX_not016 S hS).2.1 (hXT_in_XX h hp)),
     fun h => (hv_in_prem 6 (hX_sub h)).elim (fun ⟨T, hT, hp⟩ => (hY_not016 T hT).2.2 (hXT_in_XY h hp))
       (fun ⟨S, hS, hp⟩ => (hX_not016 S hS).2.2 (hXT_in_XX h hp))⟩
  -- Exiting edge helpers for `Y(T)` and `X(S)`!
  have hexit_Y : ∀ {T : Finset K} {u w : Fin 8}, u ∈ F_K ∪ T.biUnion F_B → w ∈ P_T →
      w ∉ F_K ∪ T.biUnion F_B → G8_L11_conf.dir u w →
      u ∈ (F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B) := by
    intro T u w huB hwP hwNotB huw
    refine Finset.mem_sdiff.mpr ⟨huB, fun huI => ?_⟩
    have huM : u ∈ M := by
      rcases Finset.mem_union.mp huI with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hIK_M h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact hIx_M i hi
      · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩; exact hIB_M i hi
    rcases Finset.mem_union.mp (hF_part.symm ▸ hwP) with hwKB | hwFE
    · rcases Finset.mem_union.mp hwKB with hwFK | hwFB
      · exact hwNotB (Finset.mem_union_left _ hwFK)
      · rcases Finset.mem_biUnion.mp hwFB with ⟨j, _, hwj⟩
        have hjNotT : j ∉ T := fun hjT => hwNotB (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjT, hwj⟩))
        have hmem := hdep_FB j (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwj huw), huM⟩)
        rcases Finset.mem_union.mp huI with h12 | h3
        · rcases Finset.mem_union.mp h12 with hIK | hTx
          · rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · exact Finset.disjoint_left.mp (_hIK_Ix j) hIK h1a
              · exact Finset.disjoint_left.mp (_hIK_IB j) hIK h1b
            · exact Finset.disjoint_left.mp (_hIK_Iy j) hIK h2
          · rcases Finset.mem_biUnion.mp hTx with ⟨i, hiT, huIxi⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · exact Finset.disjoint_left.mp (hIx_Ix i j (fun h => hjNotT (h ▸ hiT))) huIxi h1a
              · exact Finset.disjoint_left.mp (hIx_IB i j) huIxi h1b
            · exact Finset.disjoint_left.mp (hIx_Iy i j) huIxi h2
        · rcases Finset.mem_biUnion.mp h3 with ⟨i, hiT, huIBi⟩
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact Finset.disjoint_right.mp (hIx_IB j i) huIBi h1a
            · exact Finset.disjoint_left.mp (hIB_IB i j (fun h => hjNotT (h ▸ hiT))) huIBi h1b
          · exact Finset.disjoint_left.mp (hIB_Iy i j) huIBi h2
    · have hmem := hdep_FE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFE huw), huM⟩)
      rcases Finset.mem_union.mp huI with h12 | h3
      · rcases Finset.mem_union.mp h12 with hIK | hTx
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (_hIK_Iy j) hIK hj
          · exact Finset.disjoint_left.mp _hIK_IE hIK h2
        · rcases Finset.mem_biUnion.mp hTx with ⟨i, _, hi⟩
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIx_Iy i j) hi hj
          · exact Finset.disjoint_left.mp (hIx_IE i) hi h2
      · rcases Finset.mem_biUnion.mp h3 with ⟨i, _, hi⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hIB_Iy i j) hi hj
        · exact Finset.disjoint_left.mp (hIB_IE i) hi h2
  have hexit_X : ∀ {S : Finset K} {u w : Fin 8}, u ∈ S.biUnion F_B ∪ F_E → w ∈ P_T →
      w ∉ S.biUnion F_B ∪ F_E → G8_L11_conf.dir u w →
      u ∈ (S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E) := by
    intro S u w huB hwP hwNotB huw
    refine Finset.mem_sdiff.mpr ⟨huB, fun huI => ?_⟩
    have huM : u ∈ M := by
      rcases Finset.mem_union.mp huI with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact hIB_M i hi
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hi⟩; exact hIy_M i hi
      · exact hIE_M h3
    rcases Finset.mem_union.mp (hF_part.symm ▸ hwP) with hwKB | hwFE
    · rcases Finset.mem_union.mp hwKB with hwFK | hwFB
      · have hmem := hdep_FK (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFK huw), huM⟩)
        rcases Finset.mem_union.mp huI with h12 | hIE
        · rcases Finset.mem_union.mp h12 with hSB | hSy
          · rcases Finset.mem_biUnion.mp hSB with ⟨i, _, hi⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact Finset.disjoint_right.mp (_hIK_IB i) hi h1
            · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩; exact Finset.disjoint_right.mp (hIx_IB j i) hi hj
          · rcases Finset.mem_biUnion.mp hSy with ⟨i, _, hi⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact Finset.disjoint_right.mp (_hIK_Iy i) hi h1
            · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩; exact Finset.disjoint_right.mp (hIx_Iy j i) hi hj
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · exact Finset.disjoint_right.mp _hIK_IE hIE h1
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩; exact Finset.disjoint_right.mp (hIx_IE j) hIE hj
      · rcases Finset.mem_biUnion.mp hwFB with ⟨j, _, hwj⟩
        have hjNotS : j ∉ S := fun hjS => hwNotB (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hjS, hwj⟩))
        have hmem := hdep_FB j (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwj huw), huM⟩)
        rcases Finset.mem_union.mp huI with h12 | hIE
        · rcases Finset.mem_union.mp h12 with hSB | hSy
          · rcases Finset.mem_biUnion.mp hSB with ⟨i, hiS, hi⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · exact Finset.disjoint_right.mp (hIx_IB j i) hi h1a
              · exact Finset.disjoint_left.mp (hIB_IB i j (fun h => hjNotS (h ▸ hiS))) hi h1b
            · exact Finset.disjoint_left.mp (hIB_Iy i j) hi h2
          · rcases Finset.mem_biUnion.mp hSy with ⟨i, hiS, hi⟩
            rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_union.mp h1 with h1a | h1b
              · exact Finset.disjoint_right.mp (hIx_Iy j i) hi h1a
              · exact Finset.disjoint_right.mp (hIB_Iy j i) hi h1b
            · exact Finset.disjoint_left.mp (hIy_Iy i j (fun h => hjNotS (h ▸ hiS))) hi h2
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_union.mp h1 with h1a | h1b
            · exact Finset.disjoint_right.mp (hIx_IE j) hIE h1a
            · exact Finset.disjoint_right.mp (hIB_IE j) hIE h1b
          · exact Finset.disjoint_right.mp (hIy_IE j) hIE h2
    · exact hwNotB (Finset.mem_union_right _ hwFE)
  have hlock_Y : ∀ {T : Finset K} (hT : T ∈ 𝒢) {u w : Fin 8}, (u = 0 ∨ u = 1 ∨ u = 6) →
      u ∈ F_K ∪ T.biUnion F_B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ F_K ∪ T.biUnion F_B := by
    intro T hT u w hu3 huB hwP huw
    by_contra hwNot; have huX := hexit_Y huB hwP hwNot huw
    rcases hu3 with rfl | rfl | rfl
    · exact (hY_not016 _ hT).1 huX
    · exact (hY_not016 _ hT).2.1 huX
    · exact (hY_not016 _ hT).2.2 huX
  have hlock_X : ∀ {S : Finset K} (hS : S ∈ ℱ) {u w : Fin 8}, (u = 0 ∨ u = 1 ∨ u = 6) →
      u ∈ S.biUnion F_B ∪ F_E → w ∈ P_T → G8_L11_conf.dir u w → w ∈ S.biUnion F_B ∪ F_E := by
    intro S hS u w hu3 huB hwP huw
    by_contra hwNot; have huX := hexit_X huB hwP hwNot huw
    rcases hu3 with rfl | rfl | rfl
    · exact (hX_not016 _ hS).1 huX
    · exact (hX_not016 _ hS).2.1 huX
    · exact (hX_not016 _ hS).2.2 huX
  -- Edge-direction helpers for marginalized `u ∈ M`:
  -- `u ∈ M, u → w ∈ F_K ⇒ u ∈ F_K`; `u ∈ M, u → w ∈ F_B i ⇒ u ∈ F_K ∪ F_B i`; `u ∈ M, u → w ∈ F_E ⇒ u ∉ F_K`!
  have hedge_FK : ∀ {u w : Fin 8}, u ∈ M → w ∈ F_K → G8_L11_conf.dir u w → u ∈ F_K := fun huM hwFK huw => by
    rcases Finset.mem_union.mp (hdep_FK (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFK huw), huM⟩)) with h | h
    · exact hIK_sub h
    · rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact hIx_sub i hi
  have hedge_FB : ∀ {i : K} {u w : Fin 8}, u ∈ M → w ∈ F_B i → G8_L11_conf.dir u w → u ∈ I_x i ∨ u ∈ F_B i := fun huM hwFB huw => by
    rcases Finset.mem_union.mp (hdep_FB _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFB huw), huM⟩)) with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hIB_sub _ h2)
    · exact Or.inr (hIy_sub _ h3)
  have hedge_FE : ∀ {u w : Fin 8}, u ∈ M → w ∈ F_E → G8_L11_conf.dir u w → u ∉ F_K := fun huM hwFE huw huFK => by
    rcases Finset.mem_union.mp (hdep_FE (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (mem_paSet8_of_dir hwFE huw), huM⟩)) with h1 | h2
    · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) huFK (hIy_sub i hi)
    · exact Finset.disjoint_left.mp hFK_FE huFK (hIE_sub h2)
  set P₀ := G8_L11_conf.ancIn P_T X_T
  by_cases h7P0 : 7 ∈ P₀
  · -- Case 2: `7 ∈ P₀` (`7 ∈ X_T`)!
    have h7XT : 7 ∈ X_T := by
      have := g8_mem_ancIn_7_iff (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX_sub] at this; exact this.mp h7P0
    have h7P : 7 ∈ P_T := hX_sub h7XT
    have hY_E11 : ∀ T ∈ 𝒢, 7 ∈ F_K ∪ T.biUnion F_B →
        ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B),
          G8_L11_conf.ancIn (F_K ∪ T.biUnion F_B) ((F_K ∪ T.biUnion F_B) \ (I_K ∪ T.biUnion I_x ∪ T.biUnion I_B))) ∈ E11_pairs := by
      intro T hT h7B; have h7X := hXT_in_XY h7XT h7B
      rcases hY_core T hT with h1 | ⟨h7n, _⟩ | hE
      · rw [h1] at h7X; exact False.elim (Finset.notMem_empty _ h7X)
      · exact False.elim (h7n (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X))
      · exact hE
    have hX_E11 : ∀ S ∈ ℱ, 7 ∈ S.biUnion F_B ∪ F_E →
        ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E),
          G8_L11_conf.ancIn (S.biUnion F_B ∪ F_E) ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))) ∈ E11_pairs := by
      intro S hS h7B; have h7X := hXT_in_XX h7XT h7B
      rcases hX_core S hS with h1 | ⟨h7n, _⟩ | hE
      · rw [h1] at h7X; exact False.elim (Finset.notMem_empty _ h7X)
      · exact False.elim (h7n (G8_L11_conf.subset_ancIn Finset.sdiff_subset h7X))
      · exact hE
    -- **KEY FORK-DISJOINTNESS IN `TwoSidedOpSwap`:**
    -- If `0, 3, 4, 6 ∈ P_T` (with `7 ∈ P_T`), kill IMMEDIATELY via `hkill_w` OR `not_twoSidedOpSwap_of_parity`!!
    have hnot_0346 : ¬ (0 ∈ P_T ∧ 3 ∈ P_T ∧ 4 ∈ P_T ∧ 6 ∈ P_T) := by
      rintro ⟨h0P, h3P, h4P, h6P⟩
      have h0M : 0 ∈ M := Finset.mem_sdiff.mpr ⟨h0P, hXT_not016.1⟩
      have h6M : 6 ∈ M := Finset.mem_sdiff.mpr ⟨h6P, hXT_not016.2.2⟩
      -- Helper: if `0` and `v` are in the same component (`F_K`, `F_E`, or same `F_B i`), then `0 ∈ B ↔ v ∈ B` for all premises!
      have hkill_03_same : (∀ T ∈ 𝒢, 0 ∈ F_K ∪ T.biUnion F_B ↔ 3 ∈ F_K ∪ T.biUnion F_B) →
          (∀ S ∈ ℱ, 0 ∈ S.biUnion F_B ∪ F_E ↔ 3 ∈ S.biUnion F_B ∪ F_E) → False := by
        intro hG03 hF03
        -- Weight `w = (0 ↦ 1, 4 ↦ -1, 6 ↦ 1)` vanishes on ALL `Y(T)` and ALL `X(S)`!
        let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
        have hw_eval : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
            (7 ∈ B → 7 ∈ X_B) → (0 ∈ B ↔ 3 ∈ B) → (0 ∈ B → 4 ∈ B) → (6 ∈ B → 7 ∈ B) →
            (4 ∈ B → 7 ∉ B → 4 ∈ X_B) → ∑ v ∈ B, w v = 0 := by
          intro B X_B _hBP hXB hcore h7X h03 h04 h67 h4exit
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]
          by_cases h7B : 7 ∈ B
          · have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
              rcases hcore with h1 | ⟨h7n, _⟩ | hE
              · rw [h1] at h7X; exact False.elim (Finset.notMem_empty _ (h7X h7B))
              · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (h7X h7B)))
              · exact hE
            have hAsub := G8_L11_conf.ancIn_subset B X_B
            have h3A : 3 ∈ B → 3 ∈ G8_L11_conf.ancIn B X_B := fun h =>
              G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (h7X h7B)) (by decide)
            have h4A : 4 ∈ B → 4 ∈ G8_L11_conf.ancIn B X_B := fun h =>
              G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (h7X h7B)) (by decide)
            have h6A : 6 ∈ B → 6 ∈ G8_L11_conf.ancIn B X_B := fun h =>
              G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (h7X h7B)) (by decide)
            have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B X_B := fun h => G8_L11_conf.ancIn_closed h (h3A (h03.mp h)) (by decide)
            have hcheck : ∀ p ∈ E11_pairs,
                (∀ b0 b4 b6 : Bool,
                  (b0 = true ↔ 0 ∈ p.2) → (b0 = true ↔ 3 ∈ p.2) → (b0 = true → b4 = true) →
                  (b4 = true ↔ 4 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                  (if b0 then (1 : ℤ) else 0) + (if b4 then -1 else 0) + (if b6 then 1 else 0) = 0) := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hc := hcheck _ hE (decide (0 ∈ B)) (decide (4 ∈ B)) (decide (6 ∈ B))
              ⟨fun h => h0A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
              ⟨fun h => h3A (h03.mp (of_decide_eq_true h)), fun h => decide_eq_true (h03.mpr (hAsub h))⟩
              (fun h => decide_eq_true (h04 (of_decide_eq_true h)))
              ⟨fun h => h4A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
              ⟨fun h => h6A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            simpa using hc
          · have h6nB : 6 ∉ B := fun h => h7B (h67 h)
            have h0iff4 : 0 ∈ B ↔ 4 ∈ B := ⟨h04, fun h4B => (inv11Core_parents hXB hcore).2.1 (h4exit h4B h7B)⟩
            by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff4.mp, mt h0iff4.mpr, h6nB]
        refine hkill_w w
          (fun T hT => hw_eval _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (hXT_in_XY h7XT)
            (hG03 T hT) (fun h => hlock_Y hT (Or.inl rfl) h h4P (by decide))
            (fun h => hlock_Y hT (Or.inr (Or.inr rfl)) h h7P (by decide))
            (fun h4B h7nB => hexit_Y h4B h7P h7nB (by decide)))
          (fun S hS => hw_eval _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (hXT_in_XX h7XT)
            (hF03 S hS) (fun h => hlock_X hS (Or.inl rfl) h h4P (by decide))
            (fun h => hlock_X hS (Or.inr (Or.inr rfl)) h h7P (by decide))
            (fun h4B h7nB => hexit_X h4B h7P h7nB (by decide))) ?_
        have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]; simp [h0P, h4P, h6P]
      -- Helper: if `4 ∈ B → (0 ∈ B ∨ 3 ∈ B)` on ALL `Y(T)` and `X(S)`, then NO premise contains `6` (`hkill_single 6`)!
      have hkill_4_imp_03 : (∀ T ∈ 𝒢, 4 ∈ F_K ∪ T.biUnion F_B → 0 ∈ F_K ∪ T.biUnion F_B ∨ 3 ∈ F_K ∪ T.biUnion F_B) →
          (∀ S ∈ ℱ, 4 ∈ S.biUnion F_B ∪ F_E → 0 ∈ S.biUnion F_B ∪ F_E ∨ 3 ∈ S.biUnion F_B ∪ F_E) → False := by
        intro hG4 hF4
        refine hkill_single 6 h6P (fun T hT h6B => ?_) (fun S hS h6B => ?_)
        · have h7B := hlock_Y hT (Or.inr (Or.inr rfl)) h6B h7P (by decide)
          have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
          have hPeq := ((e11_props (hY_E11 T hT h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
          have h4B : 4 ∈ F_K ∪ T.biUnion F_B := G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)
          rcases hG4 T hT h4B with h0B | h3B
          · have h0A := G8_L11_conf.ancIn_closed h0B (y := (4 : Fin 8)) (by rw [hPeq]; decide) (by decide)
            rw [hPeq] at h0A; exact absurd h0A (by decide)
          · have h3A := G8_L11_conf.ancIn_closed h3B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
            rw [hPeq] at h3A; exact absurd h3A (by decide)
        · have h7B := hlock_X hS (Or.inr (Or.inr rfl)) h6B h7P (by decide)
          have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
          have hPeq := ((e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
          have h4B : 4 ∈ S.biUnion F_B ∪ F_E := G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)
          rcases hF4 S hS h4B with h0B | h3B
          · have h0A := G8_L11_conf.ancIn_closed h0B (y := (4 : Fin 8)) (by rw [hPeq]; decide) (by decide)
            rw [hPeq] at h0A; exact absurd h0A (by decide)
          · have h3A := G8_L11_conf.ancIn_closed h3B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
            rw [hPeq] at h3A; exact absurd h3A (by decide)
      -- Now split on where `0` lives (`F_K`, `F_B i₀`, or `F_E`)!
      rcases Finset.mem_union.mp (hF_part.symm ▸ h0P) with h0KB | h0FE
      · rcases Finset.mem_union.mp h0KB with h0FK | h0FB
        · -- **`0 ∈ F_K`**! Then `3 ∉ F_E` and `4 ∉ F_E` (`hedge_FE`)!
          have h3nFE : 3 ∉ F_E := fun h => hedge_FE h0M h (by decide) h0FK
          have h4nFE : 4 ∉ F_E := fun h => hedge_FE h0M h (by decide) h0FK
          rcases Finset.mem_union.mp ((Finset.mem_union.mp (hF_part.symm ▸ h3P)).resolve_right h3nFE) with h3FK | h3FB
          · -- `3 ∈ F_K` too!
            rcases Finset.mem_union.mp ((Finset.mem_union.mp (hF_part.symm ▸ h4P)).resolve_right h4nFE) with h4FK | h4FB
            · -- `4 ∈ F_K`: `4 ∈ B → 0 ∈ B` on all `Y(T)` and `X(S)` (`4 ∉ X(S)`!)!
              exact hkill_4_imp_03 (fun T _ _ => Or.inl (Finset.mem_union_left _ h0FK))
                (fun S _ h4B => False.elim ((Finset.mem_union.mp h4B).elim
                  (fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) h4FK hi)
                  (fun h => Finset.disjoint_left.mp hFK_FE h4FK h)))
            · -- `0, 3 ∈ F_K` and `4 ∈ F_B i₄`!
              rcases Finset.mem_biUnion.mp h4FB with ⟨i₄, _, h4i₄⟩
              -- `0 → 4` puts `0 ∈ I_x i₄`, so `i₄ ∈ T` for ALL `T ∈ 𝒢`!
              have hi4_G : ∀ T ∈ 𝒢, i₄ ∈ T := fun T hT => by
                have h4B := hlock_Y hT (Or.inl rfl) (Finset.mem_union_left _ h0FK) h4P (by decide)
                rcases (Finset.mem_union.mp h4B).resolve_left (fun h => Finset.disjoint_left.mp (hFK_FB i₄) h h4i₄) |> Finset.mem_biUnion.mp with ⟨j, hjT, h4j⟩
                have hij : j = i₄ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₄ hne) h4j h4i₄
                exact hij ▸ hjT
              -- `6 ∉ F_K`: if `6 ∈ F_K`, then `7 ∈ P_{Y(T₀)}` (`6 → 7`), putting `3, 6, 7 ∈ P_{Y(T₀)}`, impossible!
              have h6nFK : 6 ∉ F_K := fun h6FK => by
                have h7B := hlock_Y hT₀ (Or.inr (Or.inr rfl)) (Finset.mem_union_left _ h6FK) h7P (by decide)
                have h6A := G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h6FK)
                  (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
                have h3A := G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h3FK)
                  (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
                have hPeq := ((e11_props (hY_E11 T₀ hT₀ h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
                rw [hPeq] at h3A; exact absurd h3A (by decide)
              -- Now `6 ∉ F_K`! And `6 ∉ F_K ∪ T.biUnion F_B` for ALL `T ∈ 𝒢` (else `3, 6, 7 ∈ P_{Y(T)}`, impossible!)!
              have h6nY : ∀ T ∈ 𝒢, 6 ∉ F_K ∪ T.biUnion F_B := fun T hT h6B => by
                have h7B := hlock_Y hT (Or.inr (Or.inr rfl)) h6B h7P (by decide)
                have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
                have h3A := G8_L11_conf.ancIn_closed (Finset.mem_union_left _ h3FK)
                  (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
                have hPeq := ((e11_props (hY_E11 T hT h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
                rw [hPeq] at h3A; exact absurd h3A (by decide)
              -- Split on `6 ∈ F_E` vs `6 ∈ F_B i₆`!
              rcases Finset.mem_union.mp (hF_part.symm ▸ h6P) with h6KB | h6FE
              · rcases (Finset.mem_union.mp h6KB).resolve_left h6nFK |> Finset.mem_biUnion.mp with ⟨i₆, _, h6i₆⟩
                -- **`i₆ ∉ T` for ALL `T ∈ 𝒢`** (since `h6nY`) AND **`i₄ ∈ T` for ALL `T ∈ 𝒢`**!
                have hi6_nG : ∀ T ∈ 𝒢, i₆ ∉ T := fun T hT hi6T => h6nY T hT (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i₆, hi6T, h6i₆⟩))
                have hi4_ne_i6 : i₄ ≠ i₆ := fun h => hi6_nG T₀ hT₀ (h ▸ hi4_G T₀ hT₀)
                -- For EVERY `S ∈ ℱ`: `i₄ ∈ S ↔ i₆ ∈ S`!!
                have hF_iff : ∀ S ∈ ℱ, i₄ ∈ S ↔ i₆ ∈ S := fun S hS => by
                  have h0nPS : 0 ∉ S.biUnion F_B ∪ F_E := fun h => (Finset.mem_union.mp h).elim
                    (fun hB => by rcases Finset.mem_biUnion.mp hB with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hFK_FB j) h0FK hj)
                    (fun hE => Finset.disjoint_left.mp hFK_FE h0FK hE)
                  have h3nPS : 3 ∉ S.biUnion F_B ∪ F_E := fun h => (Finset.mem_union.mp h).elim
                    (fun hB => by rcases Finset.mem_biUnion.mp hB with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hFK_FB j) h3FK hj)
                    (fun hE => Finset.disjoint_left.mp hFK_FE h3FK hE)
                  constructor
                  · intro hi4S
                    have h4B : 4 ∈ S.biUnion F_B ∪ F_E := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₄, hi4S, h4i₄⟩)
                    by_cases h7B : 7 ∈ S.biUnion F_B ∪ F_E
                    · have h4A := G8_L11_conf.ancIn_closed h4B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
                      have hAsub := G8_L11_conf.ancIn_subset (S.biUnion F_B ∪ F_E) ((S.biUnion F_B ∪ F_E) \ (S.biUnion I_B ∪ S.biUnion I_y ∪ I_E))
                      rcases (e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4A with h0A | h3A | h6A
                      · exact False.elim (h0nPS (hAsub h0A))
                      · exact False.elim (h3nPS (hAsub h3A))
                      · rcases (Finset.mem_union.mp (hAsub h6A)).resolve_right (fun h6FE => Finset.disjoint_left.mp (hFB_FE i₆) h6i₆ h6FE) |> Finset.mem_biUnion.mp with ⟨j, hjS, h6j⟩
                        have hij : j = i₆ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₆ hne) h6j h6i₆
                        exact hij ▸ hjS
                    · exact False.elim (h0nPS ((inv11Core_parents Finset.sdiff_subset (hX_core S hS)).2.1 (hexit_X h4B h7P h7B (by decide))))
                  · intro hi6S
                    have h6B : 6 ∈ S.biUnion F_B ∪ F_E := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i₆, hi6S, h6i₆⟩)
                    have h7B := hlock_X hS (Or.inr (Or.inr rfl)) h6B h7P (by decide)
                    have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
                    have hPeq := ((e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
                    have h4B : 4 ∈ S.biUnion F_B ∪ F_E := G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)
                    rcases (Finset.mem_union.mp h4B).resolve_right h4nFE |> Finset.mem_biUnion.mp with ⟨j, hjS, h4j⟩
                    have hij : j = i₄ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₄ hne) h4j h4i₄
                    exact hij ▸ hjS
                -- **KILLED IN 4 LINES BY `not_twoSidedOpSwap_of_parity true false {i₄, i₆}`!!**
                exact not_twoSidedOpSwap_of_parity true false {i₄, i₆}
                  (fun T hT => by
                    have : T ∩ {i₄, i₆} = {i₄} := by
                      ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                      constructor
                      · rintro ⟨hjT, rfl | rfl⟩; rfl; exact False.elim (hi6_nG T hT hjT)
                      · rintro rfl; exact ⟨hi4_G T hT, Or.inl rfl⟩
                    simp [this])
                  (fun S hS => by
                    by_cases hi4S : i₄ ∈ S
                    · have : S ∩ {i₄, i₆} = {i₄, i₆} := by
                        ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                        constructor
                        · rintro ⟨_, h⟩; exact h
                        · rintro (rfl | rfl); exact ⟨hi4S, Or.inl rfl⟩; exact ⟨(hF_iff S hS).mp hi4S, Or.inr rfl⟩
                      rw [this, Finset.card_pair hi4_ne_i6]; rfl
                    · have : S ∩ {i₄, i₆} = ∅ := by
                        ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                        rintro ⟨hjS, rfl | rfl⟩; exact hi4S hjS; exact hi4S ((hF_iff S hS).mpr hjS)
                      simp [this])
                  (by rw [Finset.card_pair hi4_ne_i6]; decide) hpath
              · -- `6 ∈ F_E`: then EVERY `S ∈ ℱ` has `6 ∈ P_{X(S)} → P_{X(S)} = {4, 6, 7} → i₄ ∈ S`!
                -- Together with `i₄ ∈ T` for ALL `T ∈ 𝒢` → **`not_twoSidedOpSwap_of_common_mem i₄`**!
                exact not_twoSidedOpSwap_of_common_mem i₄ hi4_G (fun S hS => by
                  have h6B : 6 ∈ S.biUnion F_B ∪ F_E := Finset.mem_union_right _ h6FE
                  have h7B := hlock_X hS (Or.inr (Or.inr rfl)) h6B h7P (by decide)
                  have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
                  have hPeq := ((e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
                  have h4B : 4 ∈ S.biUnion F_B ∪ F_E := G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)
                  rcases (Finset.mem_union.mp h4B).resolve_right h4nFE |> Finset.mem_biUnion.mp with ⟨j, hjS, h4j⟩
                  have hij : j = i₄ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₄ hne) h4j h4i₄
                  exact hij ▸ hjS) hpath
          · -- `0 ∈ F_K` and `3 ∈ F_B i₃`: then `0 ∈ I_x i₃` (`hedge_FB`), so `4` MUST be in `F_K` OR `F_B i₃` (by `hIx_Ix`!)!
            rcases Finset.mem_biUnion.mp h3FB with ⟨i₃, _, h3i₃⟩
            have h0I3 : 0 ∈ I_x i₃ := (hedge_FB h0M h3i₃ (by decide)).resolve_right (fun h => Finset.disjoint_left.mp (hFK_FB i₃) h0FK h)
            rcases Finset.mem_union.mp ((Finset.mem_union.mp (hF_part.symm ▸ h4P)).resolve_right h4nFE) with h4FK | h4FB
            · -- `4 ∈ F_K`: `4 ∈ B → 0 ∈ B` on all `Y(T)` and `X(S)`!
              exact hkill_4_imp_03 (fun T _ _ => Or.inl (Finset.mem_union_left _ h0FK))
                (fun S _ h4B => False.elim ((Finset.mem_union.mp h4B).elim
                  (fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFK_FB i) h4FK hi)
                  (fun h => Finset.disjoint_left.mp hFK_FE h4FK h)))
            · -- `4 ∈ F_B i₄` → `0 ∈ I_x i₄` → **`i₄ = i₃`** (by `hIx_Ix`!) → `4 ∈ B → 3 ∈ B` on ALL premises!
              rcases Finset.mem_biUnion.mp h4FB with ⟨i₄, _, h4i₄⟩
              have h0I4 : 0 ∈ I_x i₄ := (hedge_FB h0M h4i₄ (by decide)).resolve_right (fun h => Finset.disjoint_left.mp (hFK_FB i₄) h0FK h)
              have hi43 : i₄ = i₃ := by by_contra hne; exact Finset.disjoint_left.mp (hIx_Ix i₄ i₃ hne) h0I4 h0I3
              subst hi43
              exact hkill_4_imp_03
                (fun T _ h4B => Or.inr (Finset.mem_union_right _ (by
                  rcases (Finset.mem_union.mp h4B).resolve_left (fun h => Finset.disjoint_left.mp (hFK_FB i₄) h h4i₄) |> Finset.mem_biUnion.mp with ⟨j, hjT, h4j⟩
                  have hij : j = i₄ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₄ hne) h4j h4i₄
                  exact Finset.mem_biUnion.mpr ⟨i₄, hij ▸ hjT, h3i₃⟩)))
                (fun S _ h4B => Or.inr (Finset.mem_union_left _ (by
                  rcases (Finset.mem_union.mp h4B).resolve_right h4nFE |> Finset.mem_biUnion.mp with ⟨j, hjS, h4j⟩
                  have hij : j = i₄ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₄ hne) h4j h4i₄
                  exact Finset.mem_biUnion.mpr ⟨i₄, hij ▸ hjS, h3i₃⟩)))
        · -- **`0 ∈ F_B i₀`**: `0 → 3, 0 → 4` puts `3, 4 ∈ F_B i₀ ∪ F_E` (since `0 ∉ F_K`, `hedge_FK` & `hedge_FB` forbid `F_K` and `F_B j` (`j ≠ i₀`)!)
          rcases Finset.mem_biUnion.mp h0FB with ⟨i₀, _, h0i₀⟩
          have h0nFK : 0 ∉ F_K := Finset.disjoint_right.mp (hFK_FB i₀) h0i₀
          have h34_in : ∀ w : Fin 8, (w = 3 ∨ w = 4) → w ∈ P_T → w ∈ F_B i₀ ∨ w ∈ F_E := fun w hw hwP => by
            have h0w : G8_L11_conf.dir 0 w := by rcases hw with rfl | rfl <;> decide
            rcases Finset.mem_union.mp (hF_part.symm ▸ hwP) with hwKB | hwFE
            · rcases Finset.mem_union.mp hwKB with hwFK | hwFB
              · exact False.elim (h0nFK (hedge_FK h0M hwFK h0w))
              · rcases Finset.mem_biUnion.mp hwFB with ⟨j, _, hwj⟩
                have h0j : 0 ∈ F_B j := (hedge_FB h0M hwj h0w).resolve_left (fun h => h0nFK (hIx_sub j h))
                have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h0j h0i₀
                exact Or.inl (hij ▸ hwj)
            · exact Or.inr hwFE
          rcases h34_in 3 (Or.inl rfl) h3P with h3i₀ | h3FE
          · -- `0, 3 ∈ F_B i₀`: `0 ∈ B ↔ 3 ∈ B` on ALL premises!
            exact hkill_03_same
              (fun T _ => ⟨fun h0B => Finset.mem_union_right _ (by
                  rcases (Finset.mem_union.mp h0B).resolve_left h0nFK |> Finset.mem_biUnion.mp with ⟨j, hjT, h0j⟩
                  have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h0j h0i₀
                  exact Finset.mem_biUnion.mpr ⟨i₀, hij ▸ hjT, h3i₀⟩),
                fun h3B => Finset.mem_union_right _ (by
                  rcases (Finset.mem_union.mp h3B).resolve_left (Finset.disjoint_right.mp (hFK_FB i₀) h3i₀) |> Finset.mem_biUnion.mp with ⟨j, hjT, h3j⟩
                  have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h3j h3i₀
                  exact Finset.mem_biUnion.mpr ⟨i₀, hij ▸ hjT, h0i₀⟩)⟩)
              (fun S _ => ⟨fun h0B => Finset.mem_union_left _ (by
                  rcases (Finset.mem_union.mp h0B).resolve_right (Finset.disjoint_left.mp (hFB_FE i₀) h0i₀) |> Finset.mem_biUnion.mp with ⟨j, hjS, h0j⟩
                  have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h0j h0i₀
                  exact Finset.mem_biUnion.mpr ⟨i₀, hij ▸ hjS, h3i₀⟩),
                fun h3B => Finset.mem_union_left _ (by
                  rcases (Finset.mem_union.mp h3B).resolve_right (Finset.disjoint_left.mp (hFB_FE i₀) h3i₀) |> Finset.mem_biUnion.mp with ⟨j, hjS, h3j⟩
                  have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h3j h3i₀
                  exact Finset.mem_biUnion.mpr ⟨i₀, hij ▸ hjS, h0i₀⟩)⟩)
          · -- `3 ∈ F_E`!
            rcases h34_in 4 (Or.inr rfl) h4P with h4i₀ | h4FE
            · -- `0, 4 ∈ F_B i₀`: `4 ∈ B → 0 ∈ B` on ALL premises!
              exact hkill_4_imp_03
                (fun T _ h4B => Or.inl (Finset.mem_union_right _ (by
                  rcases (Finset.mem_union.mp h4B).resolve_left (Finset.disjoint_right.mp (hFK_FB i₀) h4i₀) |> Finset.mem_biUnion.mp with ⟨j, hjT, h4j⟩
                  have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h4j h4i₀
                  exact Finset.mem_biUnion.mpr ⟨i₀, hij ▸ hjT, h0i₀⟩)))
                (fun S _ h4B => Or.inl (Finset.mem_union_left _ (by
                  rcases (Finset.mem_union.mp h4B).resolve_right (Finset.disjoint_left.mp (hFB_FE i₀) h4i₀) |> Finset.mem_biUnion.mp with ⟨j, hjS, h4j⟩
                  have hij : j = i₀ := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i₀ hne) h4j h4i₀
                  exact Finset.mem_biUnion.mpr ⟨i₀, hij ▸ hjS, h0i₀⟩)))
            · -- `3, 4 ∈ F_E`: `4 ∈ B → 3 ∈ B` on ALL premises (`4 ∉ Y(T)`)!
              exact hkill_4_imp_03
                (fun T _ h4B => False.elim ((Finset.mem_union.mp h4B).elim
                  (fun h => Finset.disjoint_left.mp hFK_FE h h4FE)
                  (fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi h4FE)))
                (fun S _ _ => Or.inr (Finset.mem_union_right _ h3FE))
      · -- **`0 ∈ F_E`**: `0 → 3, 0 → 4` forces `3, 4 ∈ F_E` (since `0 ∉ F_K` and `0 ∉ F_B i`), so `4 ∈ B → 0 ∈ B`!
        have h0nFK : 0 ∉ F_K := Finset.disjoint_right.mp hFK_FE h0FE
        have h4FE : 4 ∈ F_E := by
          rcases Finset.mem_union.mp (hF_part.symm ▸ h4P) with h4KB | h4FE
          · rcases Finset.mem_union.mp h4KB with h4FK | h4FB
            · exact False.elim (h0nFK (hedge_FK h0M h4FK (by decide)))
            · rcases Finset.mem_biUnion.mp h4FB with ⟨i, _, h4i⟩
              exact False.elim ((hedge_FB h0M h4i (by decide)).elim (fun h => h0nFK (hIx_sub i h))
                (fun h => Finset.disjoint_left.mp (hFB_FE i) h h0FE))
          · exact h4FE
        exact hkill_4_imp_03
          (fun T _ h4B => False.elim ((Finset.mem_union.mp h4B).elim
            (fun h => Finset.disjoint_left.mp hFK_FE h h4FE)
            (fun h => by rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩; exact Finset.disjoint_left.mp (hFB_FE i) hi h4FE)))
          (fun S _ _ => Or.inl (Finset.mem_union_right _ h0FE))
    -- Now the REST of Case 2 (`1 ∉ P₀`, `2 ∉ P₀`, `w_master`, `w_no3`) is IDENTICAL to `inv11_cyclic`!
    have hA_same_prem : ∀ {a b : Fin 8}, a ∈ P_T → b ∈ P_T → (a = 0 ∨ a = 1 ∨ a = 2) → (b = 0 ∨ b = 1 ∨ b = 2) →
        (∀ T ∈ 𝒢, a ∈ F_K ∪ T.biUnion F_B ↔ b ∈ F_K ∪ T.biUnion F_B) ∧
        (∀ S ∈ ℱ, a ∈ S.biUnion F_B ∪ F_E ↔ b ∈ S.biUnion F_B ∪ F_E) := by
      intro a b haP hbP ha3 hb3
      have hsame_comp : (a ∈ F_K ∧ b ∈ F_K) ∨ (a ∈ F_E ∧ b ∈ F_E) ∨ (∃ i : K, a ∈ F_B i ∧ b ∈ F_B i) := by
        rcases Finset.mem_union.mp (hF_part.symm ▸ haP) with haKB | haFE
        · rcases Finset.mem_union.mp haKB with haFK | haFB
          · left; refine ⟨haFK, ?_⟩
            rcases Finset.mem_union.mp (hF_part.symm ▸ hbP) with hbKB | hbFE
            · rcases Finset.mem_union.mp hbKB with hbFK | hbFB
              · exact hbFK
              · rcases Finset.mem_biUnion.mp hbFB with ⟨i, _, hbi⟩
                have hnb := g8_noCrossLatent_A (hlFK_FB i) a haFK ha3 b hbi
                rcases hb3 with rfl | rfl | rfl; exact False.elim (hnb.1 rfl); exact False.elim (hnb.2.1 rfl); exact False.elim (hnb.2.2 rfl)
            · have hnb := g8_noCrossLatent_A hlFK_FE a haFK ha3 b hbFE
              rcases hb3 with rfl | rfl | rfl; exact False.elim (hnb.1 rfl); exact False.elim (hnb.2.1 rfl); exact False.elim (hnb.2.2 rfl)
          · rcases Finset.mem_biUnion.mp haFB with ⟨i, _, hai⟩
            right; right; refine ⟨i, hai, ?_⟩
            rcases Finset.mem_union.mp (hF_part.symm ▸ hbP) with hbKB | hbFE
            · rcases Finset.mem_union.mp hbKB with hbFK | hbFB
              · have hnb := g8_noCrossLatent_A (hlFK_FB i) b hbFK hb3 a hai
                rcases ha3 with rfl | rfl | rfl; exact False.elim (hnb.1 rfl); exact False.elim (hnb.2.1 rfl); exact False.elim (hnb.2.2 rfl)
              · rcases Finset.mem_biUnion.mp hbFB with ⟨j, _, hbj⟩
                have hij : j = i := by
                  by_contra hne; have hnb := g8_noCrossLatent_A (hlFB_FB i j (Ne.symm hne)) a hai ha3 b hbj
                  rcases hb3 with rfl | rfl | rfl; exact hnb.1 rfl; exact hnb.2.1 rfl; exact hnb.2.2 rfl
                exact hij ▸ hbj
            · have hnb := g8_noCrossLatent_A (hlFB_FE i) a hai ha3 b hbFE
              rcases hb3 with rfl | rfl | rfl; exact False.elim (hnb.1 rfl); exact False.elim (hnb.2.1 rfl); exact False.elim (hnb.2.2 rfl)
        · right; left; refine ⟨haFE, ?_⟩
          rcases Finset.mem_union.mp (hF_part.symm ▸ hbP) with hbKB | hbFE
          · rcases Finset.mem_union.mp hbKB with hbFK | hbFB
            · have hnb := g8_noCrossLatent_A hlFK_FE b hbFK hb3 a haFE
              rcases ha3 with rfl | rfl | rfl; exact False.elim (hnb.1 rfl); exact False.elim (hnb.2.1 rfl); exact False.elim (hnb.2.2 rfl)
            · rcases Finset.mem_biUnion.mp hbFB with ⟨i, _, hbi⟩
              have hnb := g8_noCrossLatent_A (hlFB_FE i) b hbi hb3 a haFE
              rcases ha3 with rfl | rfl | rfl; exact False.elim (hnb.1 rfl); exact False.elim (hnb.2.1 rfl); exact False.elim (hnb.2.2 rfl)
          · exact hbFE
      rcases hsame_comp with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨i, ha, hb⟩
      · refine ⟨fun T _ => by simp [ha, hb], fun S _ => ?_⟩
        have han : a ∉ S.biUnion F_B ∪ F_E := fun h => (Finset.mem_union.mp h).elim
          (fun hB => by rcases Finset.mem_biUnion.mp hB with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hFK_FB j) ha hj)
          (fun hE => Finset.disjoint_left.mp hFK_FE ha hE)
        have hbn : b ∉ S.biUnion F_B ∪ F_E := fun h => (Finset.mem_union.mp h).elim
          (fun hB => by rcases Finset.mem_biUnion.mp hB with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hFK_FB j) hb hj)
          (fun hE => Finset.disjoint_left.mp hFK_FE hb hE)
        simp [han, hbn]
      · refine ⟨fun T _ => ?_, fun S _ => by simp [ha, hb]⟩
        have han : a ∉ F_K ∪ T.biUnion F_B := fun h => (Finset.mem_union.mp h).elim
          (fun hK => Finset.disjoint_left.mp hFK_FE hK ha)
          (fun hB => by rcases Finset.mem_biUnion.mp hB with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hFB_FE j) hj ha)
        have hbn : b ∉ F_K ∪ T.biUnion F_B := fun h => (Finset.mem_union.mp h).elim
          (fun hK => Finset.disjoint_left.mp hFK_FE hK hb)
          (fun hB => by rcases Finset.mem_biUnion.mp hB with ⟨j, _, hj⟩; exact Finset.disjoint_left.mp (hFB_FE j) hj hb)
        simp [han, hbn]
      · refine ⟨fun T _ => ⟨fun h => Finset.mem_union_right _ (by
            rcases (Finset.mem_union.mp h).resolve_left (Finset.disjoint_right.mp (hFK_FB i) ha) |> Finset.mem_biUnion.mp with ⟨j, hj, haj⟩
            have hij : j = i := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i hne) haj ha
            exact Finset.mem_biUnion.mpr ⟨i, hij ▸ hj, hb⟩),
          fun h => Finset.mem_union_right _ (by
            rcases (Finset.mem_union.mp h).resolve_left (Finset.disjoint_right.mp (hFK_FB i) hb) |> Finset.mem_biUnion.mp with ⟨j, hj, hbj⟩
            have hij : j = i := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i hne) hbj hb
            exact Finset.mem_biUnion.mpr ⟨i, hij ▸ hj, ha⟩)⟩,
          fun S _ => ⟨fun h => Finset.mem_union_left _ (by
            rcases (Finset.mem_union.mp h).resolve_right (Finset.disjoint_left.mp (hFB_FE i) ha) |> Finset.mem_biUnion.mp with ⟨j, hj, haj⟩
            have hij : j = i := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i hne) haj ha
            exact Finset.mem_biUnion.mpr ⟨i, hij ▸ hj, hb⟩),
          fun h => Finset.mem_union_left _ (by
            rcases (Finset.mem_union.mp h).resolve_right (Finset.disjoint_left.mp (hFB_FE i) hb) |> Finset.mem_biUnion.mp with ⟨j, hj, hbj⟩
            have hij : j = i := by by_contra hne; exact Finset.disjoint_left.mp (hFB_FB j i hne) hbj hb
            exact Finset.mem_biUnion.mpr ⟨i, hij ▸ hj, ha⟩)⟩⟩
    -- Unified premise-checker: kills `1 ∈ P₀` just like in `inv11_cyclic`!
    have hprem_not1_with_7 : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
        (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
        (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) →
        1 ∈ P₀ → 1 ∈ B → 7 ∈ B → False := by
      intro B X_B _hBP hXB hcore hXTin hlk hexit h1P0 h1B h7B
      have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
        rcases hcore with h1 | ⟨h7n, _⟩ | hE
        · rw [h1] at hXTin; exact False.elim (Finset.notMem_empty _ (hXTin 7 h7XT h7B))
        · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)))
        · exact hE
      have h25P : 2 ∈ P_T ∨ 5 ∈ P_T := by
        rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
        rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
        · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
        · rcases g8_dir_from_1 hw.2.2 with rfl | rfl; exact Or.inl hw.2.1; exact Or.inr hw.2.1
      rcases h25P with h2P | h5P
      · have h2B := hlk 1 2 (Or.inr (Or.inl rfl)) h1B h2P (by decide)
        by_cases h6P : 6 ∈ P_T
        · by_cases h6B : 6 ∈ B
          · exact (e11_props hE).2.2.2.2.2.2.2.1
              (G8_L11_conf.ancIn_closed h2B (G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)) (by decide))
          · exact (e11_props hE).2.2.1 (hexit 2 6 h2B h6P h6B (by decide))
        · have h2XT : 2 ∈ X_T := by
            rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
            rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
            · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
            · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
              · rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
                · exact (Finset.mem_inter.mp hv).1
                · exact False.elim (h6P (g8_dir_from_2 hz.2.2 ▸ hz.2.1))
              · exfalso; have h5B := hlk 1 5 (Or.inr (Or.inl rfl)) h1B hw.2.1 (by decide)
                exact (e11_props hE).2.2.2.2.2.2.1
                  (G8_L11_conf.ancIn_closed h1B (G8_L11_conf.ancIn_closed h5B (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)) (by decide))
          exact (e11_props hE).2.2.1 (hXTin 2 h2XT h2B)
      · have h5B := hlk 1 5 (Or.inr (Or.inl rfl)) h1B h5P (by decide)
        exact (e11_props hE).2.2.2.2.2.2.1
          (G8_L11_conf.ancIn_closed h1B (G8_L11_conf.ancIn_closed h5B (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)) (by decide))
    have h1nP0 : 1 ∉ P₀ := fun h1P0 => by
      have h1P : 1 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h1P0
      have h0P : 0 ∈ P_T := by
        by_contra h0nP
        have hstep1 : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
            (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
            (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) → 1 ∈ B → False := by
          intro B X_B hBP hXB hcore hXTin hlk hexit h1B
          by_cases h7B : 7 ∈ B
          · exact hprem_not1_with_7 B X_B hBP hXB hcore hXTin hlk hexit h1P0 h1B h7B
          · have h25P : 2 ∈ P_T ∨ 5 ∈ P_T := by
              rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
              · rcases g8_dir_from_1 hw.2.2 with rfl | rfl; exact Or.inl hw.2.1; exact Or.inr hw.2.1
            rcases h25P with h2P | h5P
            · have h2B := hlk 1 2 (Or.inr (Or.inl rfl)) h1B h2P (by decide)
              have h6nB : 6 ∉ B := fun h6B => h7B (hlk 6 7 (Or.inr (Or.inr rfl)) h6B h7P (by decide))
              by_cases h6P : 6 ∈ P_T
              · exact h0nP (hBP ((inv11Core_parents hXB hcore).2.2.1 (hexit 2 6 h2B h6P h6nB (by decide))).1)
              · have h2XT : 2 ∈ X_T := by
                  rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
                  rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
                  · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
                  · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
                    · rcases Relation.ReflTransGen.cases_head hp' with rfl | ⟨z, hz, _⟩
                      · exact (Finset.mem_inter.mp hv).1
                      · exact False.elim (h6P (g8_dir_from_2 hz.2.2 ▸ hz.2.1))
                    · exfalso; have h5B := hlk 1 5 (Or.inr (Or.inl rfl)) h1B hw.2.1 (by decide)
                      exact h0nP (hBP ((inv11Core_parents hXB hcore).2.2.2 (hexit 5 7 h5B h7P h7B (by decide))).1)
                exact h0nP (hBP ((inv11Core_parents hXB hcore).2.2.1 (hXTin 2 h2XT h2B)).1)
            · have h5B := hlk 1 5 (Or.inr (Or.inl rfl)) h1B h5P (by decide)
              exact h0nP (hBP ((inv11Core_parents hXB hcore).2.2.2 (hexit 5 7 h5B h7P h7B (by decide))).1)
        exact hkill_single 1 h1P
          (fun T hT h1B => hstep1 _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (fun _ => hXT_in_XY) (fun _ _ => hlock_Y hT) (fun _ _ => hexit_Y) h1B)
          (fun S hS h1B => hstep1 _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (fun _ => hXT_in_XX) (fun _ _ => hlock_X hS) (fun _ _ => hexit_X) h1B)
      have ⟨hG01, hF01⟩ := hA_same_prem h0P h1P (Or.inl rfl) (Or.inr (Or.inl rfl))
      by_cases h6P : 6 ∈ P_T
      · have h4P : 4 ∈ P_T := by
          by_contra h4nP
          refine hkill_single 6 h6P (fun T hT h6B => ?_) (fun S hS h6B => ?_)
          · have h7B := hlock_Y hT (Or.inr (Or.inr rfl)) h6B h7P (by decide)
            have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
            have hPeq := ((e11_props (hY_E11 T hT h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
            exact h4nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
          · have h7B := hlock_X hS (Or.inr (Or.inr rfl)) h6B h7P (by decide)
            have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
            have hPeq := ((e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
            exact h4nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
        have h3nP : 3 ∉ P_T := fun h3P => hnot_0346 ⟨h0P, h3P, h4P, h6P⟩
        let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
        have hw_eval : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
            (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
            (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) → (0 ∈ B ↔ 1 ∈ B) → ∑ v ∈ B, w v = 0 := by
          intro B X_B hBP hXB hcore hXTin hlk hexit h01
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]
          by_cases h7B : 7 ∈ B
          · have h0nB : 0 ∉ B := fun h0B => hprem_not1_with_7 B X_B hBP hXB hcore hXTin hlk hexit h1P0 (h01.mp h0B) h7B
            have h3nB : 3 ∉ B := fun h => h3nP (hBP h)
            have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
              rcases hcore with h1 | ⟨h7n, _⟩ | hE
              · rw [h1] at hXTin; exact False.elim (Finset.notMem_empty _ (hXTin 7 h7XT h7B))
              · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)))
              · exact hE
            have hAsub := G8_L11_conf.ancIn_subset B X_B
            have h0nA : 0 ∉ G8_L11_conf.ancIn B X_B := fun h => h0nB (hAsub h)
            have h3nA : 3 ∉ G8_L11_conf.ancIn B X_B := fun h => h3nB (hAsub h)
            have h4iff : 4 ∈ B ↔ 4 ∈ G8_L11_conf.ancIn B X_B :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide), fun h => hAsub h⟩
            have h6iff : 6 ∈ B ↔ 6 ∈ G8_L11_conf.ancIn B X_B :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide), fun h => hAsub h⟩
            have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 3 ∉ p.2 → (4 ∈ p.2 ↔ 6 ∈ p.2) := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have h46 : 4 ∈ B ↔ 6 ∈ B := h4iff.trans ((hcheck _ hE h0nA h3nA).trans h6iff.symm)
            by_cases h4B : 4 ∈ B <;> simp [h0nB, h4B, h46.mp, mt h46.mpr]
          · have h6nB : 6 ∉ B := fun h6B => h7B (hlk 6 7 (Or.inr (Or.inr rfl)) h6B h7P (by decide))
            have h0iff4 : 0 ∈ B ↔ 4 ∈ B :=
              ⟨fun h0B => hlk 0 4 (Or.inl rfl) h0B h4P (by decide),
               fun h4B => (inv11Core_parents hXB hcore).2.1 (hexit 4 7 h4B h7P h7B (by decide))⟩
            by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff4.mp, mt h0iff4.mpr, h6nB]
        refine hkill_w w
          (fun T hT => hw_eval _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (fun _ => hXT_in_XY) (fun _ _ => hlock_Y hT) (fun _ _ => hexit_Y) (hG01 T hT))
          (fun S hS => hw_eval _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (fun _ => hXT_in_XX) (fun _ _ => hlock_X hS) (fun _ _ => hexit_X) (hF01 S hS)) ?_
        have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]; simp [h0P, h4P, h6P]
      · -- `6 ∉ P_T`: `w(0) = [3∈P_T] + [5∈P_T], w(3) = -1, w(5) = -1, w(7) = 1`!
        let c0 : ℤ := (if 3 ∈ P_T then 1 else 0) + (if 5 ∈ P_T then 1 else 0)
        let w : Fin 8 → ℤ := fun v => match v with | 0 => c0 | 3 => -1 | 5 => -1 | 7 => 1 | _ => 0
        have hw_eval : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
            (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
            (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) → (0 ∈ B ↔ 1 ∈ B) → ∑ v ∈ B, w v = 0 := by
          intro B X_B hBP hXB hcore hXTin hlk hexit h01
          have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then c0 else 0) + (if 3 ∈ B then -1 else 0) +
              (if 5 ∈ B then -1 else 0) + (if 7 ∈ B then 1 else 0) := by
            have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
            rw [← this, Fin.sum_univ_eight]; simp [w]
          rw [hsum]
          by_cases h7B : 7 ∈ B
          · have h0nB : 0 ∉ B := fun h0B => hprem_not1_with_7 B X_B hBP hXB hcore hXTin hlk hexit h1P0 (h01.mp h0B) h7B
            have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
              rcases hcore with h1 | ⟨h7n, _⟩ | hE
              · rw [h1] at hXTin; exact False.elim (Finset.notMem_empty _ (hXTin 7 h7XT h7B))
              · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)))
              · exact hE
            have hAsub := G8_L11_conf.ancIn_subset B X_B
            have h0nA : 0 ∉ G8_L11_conf.ancIn B X_B := fun h => h0nB (hAsub h)
            have h6nA : 6 ∉ G8_L11_conf.ancIn B X_B := fun h => h6P (hBP (hAsub h))
            have h3iff : 3 ∈ B ↔ 3 ∈ G8_L11_conf.ancIn B X_B :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide), fun h => hAsub h⟩
            have h5iff : 5 ∈ B ↔ 5 ∈ G8_L11_conf.ancIn B X_B :=
              ⟨fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide), fun h => hAsub h⟩
            have hcheck : ∀ p ∈ E11_pairs, 0 ∉ p.2 → 6 ∉ p.2 →
                (if 3 ∈ p.2 then (-1 : ℤ) else 0) + (if 5 ∈ p.2 then -1 else 0) + 1 = 0 := by
              intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            have hc := hcheck _ hE h0nA h6nA
            dsimp only at hc
            simp only [← h3iff, ← h5iff] at hc
            by_cases h3B : 3 ∈ B <;> by_cases h5B : 5 ∈ B <;>
              (simp [h0nB, h7B, h3B, h5B] at hc ⊢; try linarith)
          · have h3iff : 3 ∈ B ↔ 0 ∈ B ∧ 3 ∈ P_T :=
              ⟨fun h3B => ⟨(inv11Core_parents hXB hcore).1 (hexit 3 7 h3B h7P h7B (by decide)), hBP h3B⟩,
               fun ⟨h0B, h3P⟩ => hlk 0 3 (Or.inl rfl) h0B h3P (by decide)⟩
            have h5iff : 5 ∈ B ↔ 0 ∈ B ∧ 5 ∈ P_T :=
              ⟨fun h5B => ⟨((inv11Core_parents hXB hcore).2.2.2 (hexit 5 7 h5B h7P h7B (by decide))).1, hBP h5B⟩,
               fun ⟨h0B, h5P⟩ => hlk 1 5 (Or.inr (Or.inl rfl)) (h01.mp h0B) h5P (by decide)⟩
            by_cases h0B : 0 ∈ B <;> by_cases h3P : 3 ∈ P_T <;> by_cases h5P : 5 ∈ P_T <;>
              simp [c0, h0B, h7B, h3iff, h5iff, h3P, h5P]
        refine hkill_w w
          (fun T hT => hw_eval _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (fun _ => hXT_in_XY) (fun _ _ => hlock_Y hT) (fun _ _ => hexit_Y) (hG01 T hT))
          (fun S hS => hw_eval _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (fun _ => hXT_in_XX) (fun _ _ => hlock_X hS) (fun _ _ => hexit_X) (hF01 S hS)) ?_
        have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then c0 else 0) + (if 3 ∈ P_T then -1 else 0) +
            (if 5 ∈ P_T then -1 else 0) + (if 7 ∈ P_T then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]; by_cases h3P : 3 ∈ P_T <;> by_cases h5P : 5 ∈ P_T <;> simp [c0, h0P, h3P, h5P, h7P]
    -- Now `1 ∉ P₀`, hence `2 ∉ P₀`, `5 ∉ X_T`, and `w_master`, `w_no3` finish Case 2!
    have h2nP0 : 2 ∉ P₀ := fun h2P0 => by
      have h2P : 2 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h2P0
      have hstep2 : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
          (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
          (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) → 2 ∈ B → False := by
        intro B X_B hBP hXB hcore hXTin hlk hexit h2B
        by_cases h7B : 7 ∈ B
        · have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
            rcases hcore with h1 | ⟨h7n, _⟩ | hE
            · rw [h1] at hXTin; exact False.elim (Finset.notMem_empty _ (hXTin 7 h7XT h7B))
            · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)))
            · exact hE
          by_cases h6P : 6 ∈ P_T
          · by_cases h6B : 6 ∈ B
            · exact (e11_props hE).2.2.2.2.2.2.2.1
                (G8_L11_conf.ancIn_closed h2B (G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)) (by decide))
            · exact (e11_props hE).2.2.1 (hexit 2 6 h2B h6P h6B (by decide))
          · have h2XT : 2 ∈ X_T := by
              rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact (Finset.mem_inter.mp hv).1
              · exact False.elim (h6P (g8_dir_from_2 hw.2.2 ▸ hw.2.1))
            exact (e11_props hE).2.2.1 (hXTin 2 h2XT h2B)
        · have h6nB : 6 ∉ B := fun h6B => h7B (hlk 6 7 (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          by_cases h6P : 6 ∈ P_T
          · exact h1nP0 (G8_L11_conf.ancIn_closed (hBP ((inv11Core_parents hXB hcore).2.2.1 (hexit 2 6 h2B h6P h6nB (by decide))).2) h2P0 (by decide))
          · have h2XT : 2 ∈ X_T := by
              rcases G8_L11_conf.mem_ancIn_iff.mp h2P0 with ⟨v, hv, _, hp⟩
              rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, _⟩
              · exact (Finset.mem_inter.mp hv).1
              · exact False.elim (h6P (g8_dir_from_2 hw.2.2 ▸ hw.2.1))
            exact h1nP0 (G8_L11_conf.ancIn_closed (hBP ((inv11Core_parents hXB hcore).2.2.1 (hXTin 2 h2XT h2B)).2) h2P0 (by decide))
      exact hkill_single 2 h2P
        (fun T hT h2B => hstep2 _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (fun _ => hXT_in_XY) (fun _ _ => hlock_Y hT) (fun _ _ => hexit_Y) h2B)
        (fun S hS h2B => hstep2 _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (fun _ => hXT_in_XX) (fun _ _ => hlock_X hS) (fun _ _ => hexit_X) h2B)
    have h5nXT : 5 ∉ X_T := fun h5XT =>
      hkill_single 5 (hX_sub h5XT)
        (fun T hT h5B => h1nP0 (G8_L11_conf.ancIn_closed (hPY_sub T ((inv11Core_parents Finset.sdiff_subset (hY_core T hT)).2.2.2 (hXT_in_XY h5XT h5B)).2) (G8_L11_conf.subset_ancIn hX_sub h5XT) (by decide)))
        (fun S hS h5B => h1nP0 (G8_L11_conf.ancIn_closed (hPX_sub S ((inv11Core_parents Finset.sdiff_subset (hX_core S hS)).2.2.2 (hXT_in_XX h5XT h5B)).2) (G8_L11_conf.subset_ancIn hX_sub h5XT) (by decide)))
    have hv_in_P0 : ∀ v : Fin 8, (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → v ∈ P_T → v ∈ P₀ := fun v hv hvP => by
      rcases hv with rfl | rfl | rfl | rfl <;> exact G8_L11_conf.ancIn_closed hvP h7P0 (by decide)
    have h0_imp_34 : 0 ∈ P₀ → 3 ∈ P₀ ∨ 4 ∈ P₀ := fun h0P0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp h0P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hXT_not016.1 (Finset.mem_inter.mp hv).1)
      · rcases g8_dir_from_0 hw.2.2 with rfl | rfl | rfl | rfl
        · exact False.elim (h1nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact False.elim (h2nP0 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩))
        · exact Or.inl (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
        · exact Or.inr (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)
    have hw_master : (3 ∈ P_T ∨ 0 ∉ P_T) → (if 0 ∈ P_T then (1 : ℤ) else 0) + (if 3 ∈ P_T then -1 else 0) +
        (if 5 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then -1 else 0) + 1 = 0 := fun h3or0 => by
      by_contra hne
      let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 3 => -1 | 5 => -1 | 6 => -1 | 7 => 1 | _ => 0
      have hw_eval : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
          (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
          (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) → ∑ v ∈ B, w v = 0 := by
        intro B X_B hBP hXB hcore hXTin hlk hexit
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 3 ∈ B then -1 else 0) +
            (if 5 ∈ B then -1 else 0) + (if 6 ∈ B then -1 else 0) + (if 7 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]
        by_cases h7B : 7 ∈ B
        · have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
            rcases hcore with h1 | ⟨h7n, _⟩ | hE
            · rw [h1] at hXTin; exact False.elim (Finset.notMem_empty _ (hXTin 7 h7XT h7B))
            · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)))
            · exact hE
          have hAsub := G8_L11_conf.ancIn_subset B X_B
          have hvA : ∀ v : Fin 8, (v = 3 ∨ v = 5 ∨ v = 6) → v ∈ B → v ∈ G8_L11_conf.ancIn B X_B := fun v hv hvB => by
            rcases hv with rfl | rfl | rfl <;> exact G8_L11_conf.ancIn_closed hvB (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)
          have h0_3 : 0 ∈ B → 3 ∈ B := fun h0B =>
            h3or0.elim (fun h3P => hlk 0 3 (Or.inl rfl) h0B h3P (by decide)) (fun h0nP => False.elim (h0nP (hBP h0B)))
          have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B X_B := fun h0B => G8_L11_conf.ancIn_closed h0B (hvA 3 (Or.inl rfl) (h0_3 h0B)) (by decide)
          have hcheck : ∀ p ∈ E11_pairs,
              (∀ b0 b3 b5 b6 : Bool,
                (b0 = true → b3 = true ∧ 0 ∈ p.2) → (0 ∈ p.2 → b0 = true) →
                (b3 = true ↔ 3 ∈ p.2) → (b5 = true ↔ 5 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                (if b0 then (1 : ℤ) else 0) + (if b3 then -1 else 0) +
                (if b5 then -1 else 0) + (if b6 then -1 else 0) + 1 = 0) := by
            intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE (decide (0 ∈ B)) (decide (3 ∈ B)) (decide (5 ∈ B)) (decide (6 ∈ B))
            (fun h => ⟨by simp [h0_3 (of_decide_eq_true h)], h0A (of_decide_eq_true h)⟩)
            (fun h => decide_eq_true (hAsub h))
            ⟨fun h => hvA 3 (Or.inl rfl) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => hvA 5 (Or.inr (Or.inl rfl)) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => hvA 6 (Or.inr (Or.inr rfl)) (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
          simpa [h7B] using hc
        · have h6nB : 6 ∉ B := fun h6B => h7B (hlk 6 7 (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          have hpar := inv11Core_parents hXB hcore
          have h5nB : 5 ∉ B := fun h5B =>
            h1nP0 (G8_L11_conf.ancIn_closed (hBP (hpar.2.2.2 (hexit 5 7 h5B h7P h7B (by decide))).2)
              (hv_in_P0 5 (Or.inr (Or.inr (Or.inl rfl))) (hBP h5B)) (by decide))
          have h0iff3 : 0 ∈ B ↔ 3 ∈ B :=
            ⟨fun h0B => h3or0.elim (fun h3P => hlk 0 3 (Or.inl rfl) h0B h3P (by decide)) (fun h0nP => False.elim (h0nP (hBP h0B))),
             fun h3B => hpar.1 (hexit 3 7 h3B h7P h7B (by decide))⟩
          by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff3.mp, mt h0iff3.mpr, h5nB, h6nB, h7B]
      refine hkill_w w
        (fun T hT => hw_eval _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (fun _ => hXT_in_XY) (fun _ _ => hlock_Y hT) (fun _ _ => hexit_Y))
        (fun S hS => hw_eval _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (fun _ => hXT_in_XX) (fun _ _ => hlock_X hS) (fun _ _ => hexit_X)) ?_
      have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 3 ∈ P_T then -1 else 0) +
          (if 5 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then -1 else 0) + (if 7 ∈ P_T then 1 else 0) := by
        have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
        rw [← this, Fin.sum_univ_eight]; simp [w]
      rw [hsum, if_pos h7P]; exact hne
    have hw_no3 : 3 ∉ P_T → (4 ∈ P_T ∨ 0 ∉ P_T) →
        (if 0 ∈ P_T then (1 : ℤ) else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) = 0 := fun h3nP h4or0 => by
      by_contra hne
      let w : Fin 8 → ℤ := fun v => match v with | 0 => 1 | 4 => -1 | 6 => 1 | _ => 0
      have hw_eval : ∀ (B X_B : Finset (Fin 8)), B ⊆ P_T → X_B ⊆ B → Inv11Core X_B (G8_L11_conf.ancIn B X_B) →
          (∀ v ∈ X_T, v ∈ B → v ∈ X_B) → (∀ u w, (u = 0 ∨ u = 1 ∨ u = 6) → u ∈ B → w ∈ P_T → G8_L11_conf.dir u w → w ∈ B) →
          (∀ u w, u ∈ B → w ∈ P_T → w ∉ B → G8_L11_conf.dir u w → u ∈ X_B) → ∑ v ∈ B, w v = 0 := by
        intro B X_B hBP hXB hcore hXTin hlk hexit
        have hsum : ∑ v ∈ B, w v = (if 0 ∈ B then 1 else 0) + (if 4 ∈ B then -1 else 0) + (if 6 ∈ B then 1 else 0) := by
          have := Finset.sum_ite_mem Finset.univ B w; simp only [Finset.univ_inter] at this
          rw [← this, Fin.sum_univ_eight]; simp [w]
        rw [hsum]
        have h3nB : 3 ∉ B := fun h => h3nP (hBP h)
        by_cases h7B : 7 ∈ B
        · have hE : (X_B, G8_L11_conf.ancIn B X_B) ∈ E11_pairs := by
            rcases hcore with h1 | ⟨h7n, _⟩ | hE
            · rw [h1] at hXTin; exact False.elim (Finset.notMem_empty _ (hXTin 7 h7XT h7B))
            · exact False.elim (h7n (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)))
            · exact hE
          have hAsub := G8_L11_conf.ancIn_subset B X_B
          have h4A : 4 ∈ B → 4 ∈ G8_L11_conf.ancIn B X_B := fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)
          have h6A : 6 ∈ B → 6 ∈ G8_L11_conf.ancIn B X_B := fun h => G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hXB (hXTin 7 h7XT h7B)) (by decide)
          have h0_4 : 0 ∈ B → 4 ∈ B := fun h0B =>
            h4or0.elim (fun h4P => hlk 0 4 (Or.inl rfl) h0B h4P (by decide)) (fun h0nP => False.elim (h0nP (hBP h0B)))
          have h0A : 0 ∈ B → 0 ∈ G8_L11_conf.ancIn B X_B := fun h0B => G8_L11_conf.ancIn_closed h0B (h4A (h0_4 h0B)) (by decide)
          have h3nA : 3 ∉ G8_L11_conf.ancIn B X_B := fun h => h3nB (hAsub h)
          have hcheck : ∀ p ∈ E11_pairs, 3 ∉ p.2 →
              (∀ b0 b4 b6 : Bool,
                (b0 = true → b4 = true ∧ 0 ∈ p.2) → (0 ∈ p.2 → b0 = true) →
                (b4 = true ↔ 4 ∈ p.2) → (b6 = true ↔ 6 ∈ p.2) →
                (if b0 then (1 : ℤ) else 0) + (if b4 then -1 else 0) + (if b6 then 1 else 0) = 0) := by
            intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hc := hcheck _ hE h3nA (decide (0 ∈ B)) (decide (4 ∈ B)) (decide (6 ∈ B))
            (fun h => ⟨by simp [h0_4 (of_decide_eq_true h)], h0A (of_decide_eq_true h)⟩)
            (fun h => decide_eq_true (hAsub h))
            ⟨fun h => h4A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
            ⟨fun h => h6A (of_decide_eq_true h), fun h => decide_eq_true (hAsub h)⟩
          simpa using hc
        · have h6nB : 6 ∉ B := fun h6B => h7B (hlk 6 7 (Or.inr (Or.inr rfl)) h6B h7P (by decide))
          have hpar := inv11Core_parents hXB hcore
          have h0iff4 : 0 ∈ B ↔ 4 ∈ B :=
            ⟨fun h0B => h4or0.elim (fun h4P => hlk 0 4 (Or.inl rfl) h0B h4P (by decide)) (fun h0nP => False.elim (h0nP (hBP h0B))),
             fun h4B => hpar.2.1 (hexit 4 7 h4B h7P h7B (by decide))⟩
          by_cases h0B : 0 ∈ B <;> simp [h0B, h0iff4.mp, mt h0iff4.mpr, h6nB]
      refine hkill_w w
        (fun T hT => hw_eval _ _ (hPY_sub T) Finset.sdiff_subset (hY_core T hT) (fun _ => hXT_in_XY) (fun _ _ => hlock_Y hT) (fun _ _ => hexit_Y))
        (fun S hS => hw_eval _ _ (hPX_sub S) Finset.sdiff_subset (hX_core S hS) (fun _ => hXT_in_XX) (fun _ _ => hlock_X hS) (fun _ _ => hexit_X)) ?_
      have hsum : ∑ v ∈ P_T, w v = (if 0 ∈ P_T then 1 else 0) + (if 4 ∈ P_T then -1 else 0) + (if 6 ∈ P_T then 1 else 0) := by
        have := Finset.sum_ite_mem Finset.univ P_T w; simp only [Finset.univ_inter] at this
        rw [← this, Fin.sum_univ_eight]; simp [w]
      rw [hsum]; exact hne
    have h3X_imp_0 : 3 ∈ X_T → 0 ∈ P₀ := fun h3XT => by
      by_contra h0nP0; have h0nP : 0 ∉ P_T := fun h => h0nP0 (G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hX_sub h3XT) (by decide))
      exact hkill_single 3 (hX_sub h3XT)
        (fun T hT h3B => h0nP (hPY_sub T ((inv11Core_parents Finset.sdiff_subset (hY_core T hT)).1 (hXT_in_XY h3XT h3B))))
        (fun S hS h3B => h0nP (hPX_sub S ((inv11Core_parents Finset.sdiff_subset (hX_core S hS)).1 (hXT_in_XX h3XT h3B))))
    have h4X_imp_0 : 4 ∈ X_T → 0 ∈ P₀ := fun h4XT => by
      by_contra h0nP0; have h0nP : 0 ∉ P_T := fun h => h0nP0 (G8_L11_conf.ancIn_closed h (G8_L11_conf.subset_ancIn hX_sub h4XT) (by decide))
      exact hkill_single 4 (hX_sub h4XT)
        (fun T hT h4B => h0nP (hPY_sub T ((inv11Core_parents Finset.sdiff_subset (hY_core T hT)).2.1 (hXT_in_XY h4XT h4B))))
        (fun S hS h4B => h0nP (hPX_sub S ((inv11Core_parents Finset.sdiff_subset (hX_core S hS)).2.1 (hXT_in_XX h4XT h4B))))
    have hP_iff_P0 : ∀ v : Fin 8, (v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6) → (v ∈ P_T ↔ v ∈ P₀) := fun v hv =>
      ⟨hv_in_P0 v hv, fun h => G8_L11_conf.ancIn_subset _ _ h⟩
    have h0P_iff : (3 ∈ P₀ ∨ 4 ∈ P₀) → (0 ∈ P_T ↔ 0 ∈ P₀) := fun h34 =>
      ⟨fun h0P => h34.elim (fun h3 => G8_L11_conf.ancIn_closed h0P h3 (by decide)) (fun h4 => G8_L11_conf.ancIn_closed h0P h4 (by decide)),
       fun h0P0 => G8_L11_conf.ancIn_subset _ _ h0P0⟩
    have h2nXT : 2 ∉ X_T := fun h => h2nP0 (G8_L11_conf.subset_ancIn hX_sub h)
    have hmemP0 : ∀ v : Fin 8, v ∈ P₀ ↔
        (v = 0 ∧ 0 ∈ P₀) ∨ (v = 3 ∧ 3 ∈ P₀) ∨ (v = 4 ∧ 4 ∈ P₀) ∨
        (v = 5 ∧ 5 ∈ P₀) ∨ (v = 6 ∧ 6 ∈ P₀) ∨ v = 7 := fun v => by
      fin_cases v <;> simp [h1nP0, h2nP0, h7P0]
    have hmemXT : ∀ v : Fin 8, v ∈ X_T ↔ (v = 3 ∧ 3 ∈ X_T) ∨ (v = 4 ∧ 4 ∈ X_T) ∨ v = 7 := fun v => by
      fin_cases v <;> simp [hXT_not016.1, hXT_not016.2.1, hXT_not016.2.2, h2nXT, h5nXT, h7XT]
    apply hnotInv; unfold Inv11; rw [Finset.inter_eq_left.mpr hX_sub]; right; right; change (X_T, P₀) ∈ E11_pairs
    by_cases h0 : 0 ∈ P₀
    · have h0P : 0 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h0
      have h34 := h0_imp_34 h0
      by_cases h3 : 3 ∈ P₀
      · have h3P : 3 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h3
        have hm := hw_master (Or.inl h3P)
        have h6n : 6 ∉ P₀ := fun h6 => by
          have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
          have h4P : 4 ∈ P_T := by
            by_contra h4nP
            refine hkill_single 6 h6P (fun T hT h6B => ?_) (fun S hS h6B => ?_)
            · have h7B := hlock_Y hT (Or.inr (Or.inr rfl)) h6B h7P (by decide)
              have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
              have hPeq := ((e11_props (hY_E11 T hT h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
              exact h4nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
            · have h7B := hlock_X hS (Or.inr (Or.inr rfl)) h6B h7P (by decide)
              have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
              have hPeq := ((e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
              exact h4nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
          exact hnot_0346 ⟨h0P, h3P, h4P, h6P⟩
        have h6nP : 6 ∉ P_T := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
        have h5 : 5 ∈ P₀ := by
          by_contra h5n; have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
          simp [h0P, h3P, h5nP, h6nP] at hm
        by_cases h4 : 4 ∈ P₀
        · have hP0eq : P₀ = {0, 3, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
          by_cases h3X : 3 ∈ X_T <;> by_cases h4X : 4 ∈ X_T
          · have : X_T = {3, 4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
        · have h4X : 4 ∉ X_T := fun h => h4 (G8_L11_conf.subset_ancIn hX_sub h)
          have hP0eq : P₀ = {0, 3, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
          by_cases h3X : 3 ∈ X_T
          · have : X_T = {3, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
          · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
            rw [this, hP0eq]; decide
      · have h4 : 4 ∈ P₀ := h34.resolve_left h3
        have h3nP : 3 ∉ P_T := mt (hP_iff_P0 3 (Or.inl rfl)).mp h3
        have h4P : 4 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h4
        have hn3 := hw_no3 h3nP (Or.inl h4P)
        have h6n : 6 ∉ P₀ := fun h6 => by have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6; simp [h0P, h4P, h6P] at hn3
        have h6nP : 6 ∉ P_T := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
        have h5 : 5 ∈ P₀ := by
          by_contra h5n; have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
          have hcheck : ∀ p ∈ E11_pairs, 3 ∈ p.2 ∨ 5 ∈ p.2 ∨ 6 ∈ p.2 := by
            intro p hp; simp only [E11_pairs, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          refine hkill_single 7 h7P (fun T hT h7B => ?_) (fun S hS h7B => ?_)
          · rcases hcheck _ (hY_E11 T hT h7B) with h | h | h
            · exact h3nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ h))
            · exact h5nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ h))
            · exact h6nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ h))
          · rcases hcheck _ (hX_E11 S hS h7B) with h | h | h
            · exact h3nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ h))
            · exact h5nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ h))
            · exact h6nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ h))
        have h3X : 3 ∉ X_T := fun h => h3 (G8_L11_conf.subset_ancIn hX_sub h)
        have hP0eq : P₀ = {0, 4, 5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5, h6n]
        by_cases h4X : 4 ∈ X_T
        · have : X_T = {4, 7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
        · have : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
          rw [this, hP0eq]; decide
    · have h3X : 3 ∉ X_T := fun h => h0 (h3X_imp_0 h)
      have h4X : 4 ∉ X_T := fun h => h0 (h4X_imp_0 h)
      have hXTeq : X_T = {7} := by ext v; rw [hmemXT v]; fin_cases v <;> simp [h3X, h4X]
      by_cases h34 : 3 ∈ P₀ ∨ 4 ∈ P₀
      · have h0nP : 0 ∉ P_T := mt (h0P_iff h34).mp h0
        have hm := hw_master (Or.inr h0nP)
        by_cases h3 : 3 ∈ P₀
        · have h3P : 3 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h3
          have h5n : 5 ∉ P₀ := fun h5 => by
            have h5P : 5 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h5
            by_cases h6P : 6 ∈ P_T <;> simp [h0nP, h3P, h5P, h6P] at hm
          have h6n : 6 ∉ P₀ := fun h6 => by
            have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
            have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
            simp [h0nP, h3P, h5nP, h6P] at hm
          by_cases h4 : 4 ∈ P₀
          · have hP0eq : P₀ = {3, 4, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6n]
            rw [hXTeq, hP0eq]; decide
          · have hP0eq : P₀ = {3, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6n]
            rw [hXTeq, hP0eq]; decide
        · have h4 : 4 ∈ P₀ := h34.resolve_left h3
          have h3nP : 3 ∉ P_T := mt (hP_iff_P0 3 (Or.inl rfl)).mp h3
          have h4P : 4 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h4
          have hn3 := hw_no3 h3nP (Or.inr h0nP)
          have h6 : 6 ∈ P₀ := by
            by_contra h6n; have h6nP : 6 ∉ P_T := mt (hP_iff_P0 6 (Or.inr (Or.inr (Or.inr rfl)))).mp h6n
            simp [h0nP, h4P, h6nP] at hn3
          have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
          have h5n : 5 ∉ P₀ := fun h5 => by
            have h5P : 5 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h5
            simp [h0nP, h3nP, h5P, h6P] at hm
          have hP0eq : P₀ = {4, 6, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h3, h4, h5n, h6]
          rw [hXTeq, hP0eq]; decide
      · push Not at h34
        have h3nP : 3 ∉ P_T := mt (hP_iff_P0 3 (Or.inl rfl)).mp h34.1
        have h4nP : 4 ∉ P_T := mt (hP_iff_P0 4 (Or.inr (Or.inl rfl))).mp h34.2
        have h6n : 6 ∉ P₀ := fun h6 => by
          have h6P : 6 ∈ P_T := G8_L11_conf.ancIn_subset _ _ h6
          refine hkill_single 6 h6P (fun T hT h6B => ?_) (fun S hS h6B => ?_)
          · have h7B := hlock_Y hT (Or.inr (Or.inr rfl)) h6B h7P (by decide)
            have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XY h7XT h7B)) (by decide)
            have hPeq := ((e11_props (hY_E11 T hT h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
            exact h4nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
          · have h7B := hlock_X hS (Or.inr (Or.inr rfl)) h6B h7P (by decide)
            have h6A := G8_L11_conf.ancIn_closed h6B (G8_L11_conf.subset_ancIn Finset.sdiff_subset (hXT_in_XX h7XT h7B)) (by decide)
            have hPeq := ((e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.1 h6A).2
            exact h4nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ (by rw [hPeq]; decide)))
        have h5 : 5 ∈ P₀ := by
          by_contra h5n; have h5nP : 5 ∉ P_T := mt (hP_iff_P0 5 (Or.inr (Or.inr (Or.inl rfl)))).mp h5n
          refine hkill_single 7 h7P (fun T hT h7B => ?_) (fun S hS h7B => ?_)
          · rcases (e11_props (hY_E11 T hT h7B)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h
            · exact h3nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ h))
            · exact h4nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ h))
            · exact h5nP (hPY_sub T (G8_L11_conf.ancIn_subset _ _ h))
          · rcases (e11_props (hX_E11 S hS h7B)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h | h
            · exact h3nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ h))
            · exact h4nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ h))
            · exact h5nP (hPX_sub S (G8_L11_conf.ancIn_subset _ _ h))
        have hP0eq : P₀ = {5, 7} := by ext v; rw [hmemP0 v]; fin_cases v <;> simp [h0, h34.1, h34.2, h5, h6n]
        rw [hXTeq, hP0eq]; decide
  · -- Case 1: `7 ∉ P₀` → Clause 2!
    have h7nXT : 7 ∉ X_T := fun h => h7P0 (G8_L11_conf.subset_ancIn hX_sub h)
    have h6nP0 : 6 ∉ P₀ := fun h6 => by
      have := g8_mem_ancIn_6_imp (P := P_T) (X := X_T); rw [Finset.inter_eq_left.mpr hX_sub] at this
      exact (this h6).elim hXT_not016.2.2 h7nXT
    have hv_in_XT : ∀ u : Fin 8, (u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5) → u ∈ P₀ → u ∈ X_T := fun u hu4 huP0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp huP0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact (Finset.mem_inter.mp hv).1
      · exfalso; have hwA : w ∈ P₀ := G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩
        rcases hu4 with rfl | rfl | rfl | rfl
        · exact h6nP0 (g8_dir_from_2 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_3 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_4 hw.2.2 ▸ hwA)
        · exact h7P0 (g8_dir_from_5 hw.2.2 ▸ hwA)
    have h30 : 3 ∈ P₀ → 0 ∈ P₀ := fun h3 => by
      have h3XT := hv_in_XT 3 (Or.inr (Or.inl rfl)) h3
      rcases hv_in_prem 3 (hX_sub h3XT) with ⟨T, hT, hp⟩ | ⟨S, hS, hp⟩
      · exact G8_L11_conf.ancIn_closed (hPY_sub T ((inv11Core_parents Finset.sdiff_subset (hY_core T hT)).1 (hXT_in_XY h3XT hp))) h3 (by decide)
      · exact G8_L11_conf.ancIn_closed (hPX_sub S ((inv11Core_parents Finset.sdiff_subset (hX_core S hS)).1 (hXT_in_XX h3XT hp))) h3 (by decide)
    have h40 : 4 ∈ P₀ → 0 ∈ P₀ := fun h4 => by
      have h4XT := hv_in_XT 4 (Or.inr (Or.inr (Or.inl rfl))) h4
      rcases hv_in_prem 4 (hX_sub h4XT) with ⟨T, hT, hp⟩ | ⟨S, hS, hp⟩
      · exact G8_L11_conf.ancIn_closed (hPY_sub T ((inv11Core_parents Finset.sdiff_subset (hY_core T hT)).2.1 (hXT_in_XY h4XT hp))) h4 (by decide)
      · exact G8_L11_conf.ancIn_closed (hPX_sub S ((inv11Core_parents Finset.sdiff_subset (hX_core S hS)).2.1 (hXT_in_XX h4XT hp))) h4 (by decide)
    have h201 : 2 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h2 => by
      have h2XT := hv_in_XT 2 (Or.inl rfl) h2
      rcases hv_in_prem 2 (hX_sub h2XT) with ⟨T, hT, hp⟩ | ⟨S, hS, hp⟩
      · have h01 := (inv11Core_parents Finset.sdiff_subset (hY_core T hT)).2.2.1 (hXT_in_XY h2XT hp)
        exact ⟨G8_L11_conf.ancIn_closed (hPY_sub T h01.1) h2 (by decide), G8_L11_conf.ancIn_closed (hPY_sub T h01.2) h2 (by decide)⟩
      · have h01 := (inv11Core_parents Finset.sdiff_subset (hX_core S hS)).2.2.1 (hXT_in_XX h2XT hp)
        exact ⟨G8_L11_conf.ancIn_closed (hPX_sub S h01.1) h2 (by decide), G8_L11_conf.ancIn_closed (hPX_sub S h01.2) h2 (by decide)⟩
    have h501 : 5 ∈ P₀ → 0 ∈ P₀ ∧ 1 ∈ P₀ := fun h5 => by
      have h5XT := hv_in_XT 5 (Or.inr (Or.inr (Or.inr rfl))) h5
      rcases hv_in_prem 5 (hX_sub h5XT) with ⟨T, hT, hp⟩ | ⟨S, hS, hp⟩
      · have h01 := (inv11Core_parents Finset.sdiff_subset (hY_core T hT)).2.2.2 (hXT_in_XY h5XT hp)
        have h1P0 := G8_L11_conf.ancIn_closed (hPY_sub T h01.2) h5 (by decide)
        exact ⟨G8_L11_conf.ancIn_closed (hPY_sub T h01.1) h1P0 (by decide), h1P0⟩
      · have h01 := (inv11Core_parents Finset.sdiff_subset (hX_core S hS)).2.2.2 (hXT_in_XX h5XT hp)
        have h1P0 := G8_L11_conf.ancIn_closed (hPX_sub S h01.2) h5 (by decide)
        exact ⟨G8_L11_conf.ancIn_closed (hPX_sub S h01.1) h1P0 (by decide), h1P0⟩
    have h10 : 1 ∈ P₀ → 0 ∈ P₀ := fun h1P0 => by
      rcases G8_L11_conf.mem_ancIn_iff.mp h1P0 with ⟨v, hv, _, hp⟩
      rcases Relation.ReflTransGen.cases_head hp with rfl | ⟨w, hw, hp'⟩
      · exact False.elim (hXT_not016.2.1 (Finset.mem_inter.mp hv).1)
      · rcases g8_dir_from_1 hw.2.2 with rfl | rfl
        · exact (h201 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)).1
        · exact (h501 (G8_L11_conf.mem_ancIn_iff.mpr ⟨v, hv, hw.2.1, hp'⟩)).1
    have h0P0 : 0 ∈ P₀ := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hXne
      have hxA : x ∈ P₀ := G8_L11_conf.subset_ancIn hX_sub hx
      fin_cases x
      · exact False.elim (hXT_not016.1 hx)
      · exact False.elim (hXT_not016.2.1 hx)
      · exact (h201 hxA).1
      · exact h30 hxA
      · exact h40 hxA
      · exact (h501 hxA).1
      · exact False.elim (h6nP0 hxA)
      · exact False.elim (h7P0 hxA)
    apply hnotInv; unfold Inv11; rw [Finset.inter_eq_left.mpr hX_sub]; right; left
    exact ⟨h7P0, h6nP0, hXT_not016.1, hXT_not016.2.1, h30, h40, h201, h501, h10, h0P0⟩

/-! #### 4I. Master Induction Across ALL Constructors of `TNGenInvL9` & `TNGenInvL10` + Headline Separation Theorems -/

/-- **Preservation of `Inv11` Across ALL 13 Constructors of `TNGenInvL9Derivable`:** -/
theorem TNGenInvL9Derivable_preserves_Inv11 {X P : Finset (Fin 8)}
    (h : TNGenInvL9Derivable G8_L11_conf 𝒟11 X P) : Inv11 X P := by
  induction h with
  | @input p hp _ =>
    rw [Inv11_iff_g8AncIn]
    simp only [𝒟11, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  | empty P => unfold Inv11; exact Or.inl (by simp)
  | @canon_down X P hXP _ ih =>
    unfold Inv11 at ih ⊢; rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (G8_L11_conf.subset_ancIn hXP), g8_ancIn_ancIn_sub Finset.Subset.rfl]; exact ih
  | @canon_up X P hXP _ ih =>
    unfold Inv11 at ih ⊢
    rw [Finset.inter_eq_left.mpr (G8_L11_conf.subset_ancIn hXP), g8_ancIn_ancIn_sub Finset.Subset.rfl] at ih
    rw [Finset.inter_eq_left.mpr hXP]; exact ih
  | @r1 X P X' hXP hX'X _ ih => exact inv11_r1 hXP hX'X ih
  | @r2 X P C hXP hanc _ ih => exact inv11_r2 hXP hanc ih
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT _ => exact inv11_r4 hdisj hlat h12 h21 ihT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 => exact inv11_r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih => exact inv11_hg hP ih hr
  | @tnMultiSplitLFS _ _ _ X_T P_T _ _ I_A _ F I _ J ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hDanc hdepFA hdepFi hdepFW _ _ hpath ihK ihX =>
    have hdepFi' : ∀ i, (F i ∪ paSet G8_L11_conf (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i := fun i =>
      (hdepFi i).trans (Finset.union_subset_union_left (hDanc i))
    have hne : ℱ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_multiSplitLFS_empty hpath
    exact inv11_of_blockSwap_core hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi' hdepFW ihK ihX hne (fun w hall => not_multiSplitLFS_of_weight w hall hpath)
  | tnCyclicTNGenInv hL F I 𝒜 hX hFp hFd hFl hIp hId hIs hdep ha _ hpath ih =>
    exact inv11_cyclic hL F I 𝒜 hX hFp hFd hFl hIp hId hIs hdep ha ih hpath
  | tnGenMCT hX hL hM hR hdLM hdLR hdMR hlLM hlLR hlMR hlWL hlWM hlWR hS hMX
      h1 h2 h3 h4 h5 h6 _ _ _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact inv11_genMCT hX hL hM hR hdLM hdLR hdMR hlLM hlLR hlMR hlWL hlWM hlWR hS hMX
      h1 h2 h3 h4 h5 h6 ih1 ih2 ih3 ih4
  | tnDynBlockOpSwap ℱ hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi hdepFW _ _ hpath ihK ihX =>
    have hne : ℱ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact not_dynBlockOpSwap_empty hpath
    exact inv11_of_blockSwap_core hX hFp hFAF hFAW hFF hFW hlFAF hlFAW hlFF hlFW hIp hIAI hIAW hII hIW
      hIAPK hIPS hIWFW hdepFA hdepFi hdepFW ihK ihX hne (fun w hall => not_dynBlockOpSwap_of_weight w hall hpath)

/-- **HEADLINE THEOREM 8 — Exact Preservation of `Inv11` Across ALL Constructors of `TNGenInvL10Derivable` (Levels 1–10):**
Every statement `(X, P)` derivable in the entire Levels 1–10 calculus `TNGenInvL10` on `(G8_L11_conf, 𝒟11)`
satisfies `Inv11 X P`! -/
theorem TNGenInvL10Derivable_preserves_Inv11 {X P : Finset (Fin 8)}
    (h : TNGenInvL10Derivable G8_L11_conf 𝒟11 X P) : Inv11 X P := by
  induction h with
  | ofL9 h9 => exact TNGenInvL9Derivable_preserves_Inv11 h9
  | @r1 X P X' hXP hX'X _ ih => exact inv11_r1 hXP hX'X ih
  | @canon_down X P hXP _ ih =>
    unfold Inv11 at ih ⊢; rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (G8_L11_conf.subset_ancIn hXP), g8_ancIn_ancIn_sub Finset.Subset.rfl]; exact ih
  | @canon_up X P hXP _ ih =>
    unfold Inv11 at ih ⊢
    rw [Finset.inter_eq_left.mpr (G8_L11_conf.subset_ancIn hXP), g8_ancIn_ancIn_sub Finset.Subset.rfl] at ih
    rw [Finset.inter_eq_left.mpr hXP]; exact ih
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 => exact inv11_r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | tnTwoSidedOpSwap 𝒢 ℱ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 _ _ hpath ihY ihX =>
    exact inv11_twoSidedOpSwap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 ihY ihX hpath

/-- **HEADLINE COROLLARY 1 (`g8_l11_conf_not_TNGenInvL10Identifies`):**
`P(E)` on `(G8_L11_conf, 𝒟11)` is **NOT** identifiable by the entire Levels 1–10 calculus `TNGenInvL10`! -/
theorem g8_l11_conf_not_TNGenInvL10Identifies :
    ¬ TNGenInvL10Identifies G8_L11_conf 𝒟11 {7} ∅ := by
  intro h
  have hinv := TNGenInvL10Derivable_preserves_Inv11 h
  rw [Inv11_iff_g8AncIn] at hinv
  exact absurd hinv (by decide)

/-- **HEADLINE COROLLARY 2 (`tngeninvL10_incomplete_general`):**
The Levels 1–10 `TNGenInvL10` calculus is strictly incomplete for general all-finite-domain
`PGIdentifiable` on finite semi-Markovian ADMGs! -/
theorem tngeninvL10_incomplete_general :
    ∃ (V U : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype U) (_ : DecidableEq U)
      (G : SemiMarkovianGraph V U)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      PGIdentifiable G 𝒟 X Y ∧ ¬ TNGenInvL10Identifies G 𝒟 X Y :=
  ⟨Fin 8, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    G8_L11_conf, 𝒟11, {7}, ∅,
    g8_l11_conf_PGIdentifiable, g8_l11_conf_not_TNGenInvL10Identifies⟩

/-- **HEADLINE THEOREM 9 — 11th Formal Strict Separation (`tngeninvL11_strictly_stronger_than_tngeninvL10`):**
`TNGenInvL10 ⊊ TNGenInvL11`, establishing the **Strict 11-Level Hierarchy** of all-finite-domain
partial-scope causal identifiability:
`TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUnified ⊊ TCMultiSplit ⊊ TCLevel6 ⊊ TNGenInv (L7) ⊊ TNGenInvL8 ⊊ TNGenInvL9 ⊊ TNGenInvL10 ⊊ TNGenInvL11`! -/
theorem tngeninvL11_strictly_stronger_than_tngeninvL10 :
    (∀ {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
        (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
        TNGenInvL10Identifies G 𝒟 X Y → TNGenInvL11Identifies G 𝒟 X Y) ∧
    (∃ (V U : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype U) (_ : DecidableEq U)
      (G : SemiMarkovianGraph V U)
      (𝒟 : Finset (Finset V × Finset V))
      (X Y : Finset V),
      TNGenInvL11Identifies G 𝒟 X Y ∧ ¬ TNGenInvL10Identifies G 𝒟 X Y) :=
  ⟨fun _ _ _ _ h => TNGenInvL10Derivable.toTNGenInvL11 h,
    Fin 8, Fin 3, inferInstance, inferInstance, inferInstance, inferInstance,
    G8_L11_conf, 𝒟11, {7}, ∅,
    g8_l11_conf_TNGenInvL11Identifies, g8_l11_conf_not_TNGenInvL10Identifies⟩

end Level11Separation

end TCTNGenInvL11
end Causality
