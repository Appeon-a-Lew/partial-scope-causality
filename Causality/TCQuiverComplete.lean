import Causality.TCUniversalWalshLift
import Causality.TCCyclic5Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Complete Exact Characterization & Poly-Time Decidability of All `L`-Cycles & Single-Walk `QuiverTraceID`

This file proves the **100% Complete, Exact, Poly-Time Decidable Dichotomy** for:
1. **Arbitrary Single-Walk `QuiverTraceID`:** for ANY finite directed multigraph (quiver) `Q`,
   ANY closed walk `T` of length `L ≥ 1`, and ANY finite set of premise walks `𝒲`,
   `Tr(M(T))` is identifiable over all finite vertex dimensions over `ℝ`
   **if and only if** some weakly connected component `V_j` of the cyclic subword arc-graph
   `H(T, 𝒲)` on `ℤ/Lℤ` has winding-number subgroup `W(V_j) = ℤ` (`gcd = 1`)
   **if and only if** 3-rule monomial `QuiverTNGenInv` (Concatenation + Generalized-Inverse
   Overlap Gluing `(U·OV) OV^+ (OV·V) = U·OV·V` + Nilpotent-Quotient Trace) derives `Tr(M(T))`!
2. **All-`L` Partial-Scope Causal Identifiability on `cycleDAG L` (`L ≥ 2`):**
   Combining the positive 3-rule `TNGenInv` completeness with the negative real orthogonal
   `SO(2^k)` multi-component spectral-power obstruction and
   `TCUniversalWalshLift.cycle_signed_twin_to_not_PGIdentifiable`, proves for EVERY `L ≥ 2` and
   EVERY arc premise set `𝒜 ⊆ Fin L × Fin L` (`∀ (i, j) ∈ 𝒜, i ≠ j`):
   ```
   PGIdentifiable (cycleDAG L hL) (𝒜.image (cycleArcQuery L)) {cycleSink L} ∅
     ↔ HasUnitWindingCycle L (arcPairsToArcs L 𝒜)
   ```
   and `Decidable (PGIdentifiable (cycleDAG L hL) (𝒜.image (cycleArcQuery L)) {cycleSink L} ∅)`!
-/

namespace Causality
namespace TCQuiverComplete

open scoped BigOperators Classical Matrix
open CausalModel GeneralizedQ PartialScope TCCyclicLRProj TCCyclic5Separation TCUniversalWalshLift

/-! ### Part 1: Cyclic Subword Arc-Graph `H(L, 𝒜)`, 3-Rule Monomial Closure, & Poly-Time Decider -/

section ArcGraphCore

/-- Advance vertex `u : Fin L` clockwise by `len : ℕ` steps modulo `L`. -/
def advFin {L : ℕ} (hL : 1 ≤ L) (u : Fin L) (len : ℕ) : Fin L :=
  ⟨(u.val + len) % L, Nat.mod_lt _ (by omega)⟩

lemma advFin_zero {L : ℕ} (hL : 1 ≤ L) (u : Fin L) : advFin hL u 0 = u := by
  ext; simp [advFin, Nat.mod_eq_of_lt u.2]

lemma advFin_add {L : ℕ} (hL : 1 ≤ L) (u : Fin L) (a b : ℕ) :
    advFin hL (advFin hL u a) b = advFin hL u (a + b) := by
  ext; simp only [advFin, Nat.mod_add_mod, Nat.add_assoc]

lemma advFin_self {L : ℕ} (hL : 1 ≤ L) (u : Fin L) : advFin hL u L = u := by
  ext; simp [advFin, Nat.add_mod_right, Nat.mod_eq_of_lt u.2]

/-- 3-rule monomial arc-knowledge closure on the `L`-cycle `ℤ/Lℤ`:
- `base`: any `(u, len) ∈ 𝒜` with `1 ≤ len`,
- `concat`: `(u, l₁)` and `(u + l₁, l₂)` yield `(u, l₁ + l₂)`,
- `overlap`: `(u, l₁)` ending at `w`, `(v, l₂)` starting at `v`, and overlap `(v, l_ov)`
  (`v + l_ov ≡ u + l₁ (mod L)`, `1 ≤ l_ov < min l₁ l₂`) yield `(u, l₁ + l₂ - l_ov)`! -/
inductive ArcKnown (L : ℕ) (hL : 1 ≤ L) (𝒜 : Finset (Fin L × ℕ)) : Fin L → ℕ → Prop
  | base {u : Fin L} {len : ℕ} : (u, len) ∈ 𝒜 → 1 ≤ len → ArcKnown L hL 𝒜 u len
  | concat {u : Fin L} {l₁ l₂ : ℕ} :
      ArcKnown L hL 𝒜 u l₁ → ArcKnown L hL 𝒜 (advFin hL u l₁) l₂ →
      ArcKnown L hL 𝒜 u (l₁ + l₂)
  | overlap {u v : Fin L} {l₁ l₂ lov : ℕ} :
      ArcKnown L hL 𝒜 u l₁ → ArcKnown L hL 𝒜 v l₂ → ArcKnown L hL 𝒜 v lov →
      lov < l₁ → lov < l₂ → advFin hL u l₁ = advFin hL v lov →
      ArcKnown L hL 𝒜 u (l₁ + l₂ - lov)

lemma ArcKnown.pos {L : ℕ} {hL : 1 ≤ L} {𝒜 : Finset (Fin L × ℕ)} {u : Fin L} {len : ℕ}
    (h : ArcKnown L hL 𝒜 u len) : 1 ≤ len := by
  induction h with
  | base _ hpos => exact hpos
  | concat _ _ ih₁ _ => omega
  | overlap _ _ _ hlt₁ hlt₂ _ ih₁ ih₂ ihov => omega

/-- 3-rule monomial `TNGenInv` trace derivability on the `L`-cycle `ℤ/Lℤ`:
either some length-`L` walk `(u, L)` is known, OR some pair `(u, l)` and `(u, l + L)` are both known! -/
inductive ArcTNGenInvDerives (L : ℕ) (hL : 1 ≤ L) (𝒜 : Finset (Fin L × ℕ)) : Prop
  | direct {u : Fin L} : ArcKnown L hL 𝒜 u L → ArcTNGenInvDerives L hL 𝒜
  | nilp {u : Fin L} {l : ℕ} :
      ArcKnown L hL 𝒜 u l → ArcKnown L hL 𝒜 u (l + L) → ArcTNGenInvDerives L hL 𝒜

/-- Signed step in the undirected arc-graph `H(L, 𝒜)`:
`b = true` is forward `u → u + len` (weight `+len`);
`b = false` is backward `u + len → u` (weight `-len`). -/
def stepSrc {L : ℕ} (hL : 1 ≤ L) (s : Bool × Fin L × ℕ) : Fin L :=
  if s.1 then s.2.1 else advFin hL s.2.1 s.2.2

def stepTgt {L : ℕ} (hL : 1 ≤ L) (s : Bool × Fin L × ℕ) : Fin L :=
  if s.1 then advFin hL s.2.1 s.2.2 else s.2.1

def stepWt {L : ℕ} (s : Bool × Fin L × ℕ) : ℤ :=
  if s.1 then (s.2.2 : ℤ) else -(s.2.2 : ℤ)

/-- A valid chain of signed steps using arcs from predicate `K : Fin L → ℕ → Prop`,
from vertex `src` to vertex `tgt`, with total signed weight `wt : ℤ`. -/
inductive SignedChain (L : ℕ) (hL : 1 ≤ L) (K : Fin L → ℕ → Prop) :
    Fin L → Fin L → List (Bool × Fin L × ℕ) → ℤ → Prop
  | nil (u : Fin L) : SignedChain L hL K u u [] 0
  | cons {s : Bool × Fin L × ℕ} {v : Fin L} {rest : List (Bool × Fin L × ℕ)} {wt : ℤ} :
      K s.2.1 s.2.2 → 1 ≤ s.2.2 →
      SignedChain L hL K (stepTgt hL s) v rest wt →
      SignedChain L hL K (stepSrc hL s) v (s :: rest) (stepWt s + wt)

lemma SignedChain.append {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u v w : Fin L} {γ₁ γ₂ : List (Bool × Fin L × ℕ)} {w₁ w₂ : ℤ}
    (h₁ : SignedChain L hL K u v γ₁ w₁) (h₂ : SignedChain L hL K v w γ₂ w₂) :
    SignedChain L hL K u w (γ₁ ++ γ₂) (w₁ + w₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | @cons s _ rest wt hK hpos _ ih =>
    have := SignedChain.cons hK hpos (ih h₂)
    simpa [add_assoc] using this

def revStep {L : ℕ} (s : Bool × Fin L × ℕ) : Bool × Fin L × ℕ := (!s.1, s.2.1, s.2.2)

lemma stepSrc_rev {L : ℕ} (hL : 1 ≤ L) (s : Bool × Fin L × ℕ) :
    stepSrc hL (revStep s) = stepTgt hL s := by
  rcases s with ⟨b, u, len⟩; cases b <;> rfl

lemma stepTgt_rev {L : ℕ} (hL : 1 ≤ L) (s : Bool × Fin L × ℕ) :
    stepTgt hL (revStep s) = stepSrc hL s := by
  rcases s with ⟨b, u, len⟩; cases b <;> rfl

lemma stepWt_rev {L : ℕ} (s : Bool × Fin L × ℕ) :
    stepWt (revStep s) = -stepWt s := by
  rcases s with ⟨b, u, len⟩; cases b <;> simp [revStep, stepWt]

lemma SignedChain.reverse {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u v : Fin L} {γ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u v γ wt) :
    SignedChain L hL K v u (γ.reverse.map revStep) (-wt) := by
  induction h with
  | nil _ => simpa using SignedChain.nil _
  | @cons s v rest wt hK hpos _ ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton]
    have h1 : SignedChain L hL K (stepTgt hL s) (stepSrc hL s) [revStep s] (-stepWt s) := by
      have h0 := SignedChain.cons (K := K) (s := revStep s) hK hpos (SignedChain.nil (stepTgt hL (revStep s)))
      rw [stepSrc_rev, stepTgt_rev, stepWt_rev, add_zero] at h0
      exact h0
    have h2 := SignedChain.append ih h1
    have hwt : -wt + -stepWt s = -(stepWt s + wt) := by ring
    rwa [hwt] at h2

lemma SignedChain.mono {L : ℕ} {hL : 1 ≤ L} {K₁ K₂ : Fin L → ℕ → Prop}
    (hsub : ∀ u len, K₁ u len → K₂ u len)
    {u v : Fin L} {γ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K₁ u v γ wt) : SignedChain L hL K₂ u v γ wt := by
  induction h with
  | nil u => exact SignedChain.nil u
  | cons hK hpos _ ih => exact SignedChain.cons (hsub _ _ hK) hpos ih

/-- Rotate a closed signed chain by splitting `γ = γ₁ ++ γ₂` into `γ₂ ++ γ₁`. -/
lemma SignedChain.split_append {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u v : Fin L} {γ₁ γ₂ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u v (γ₁ ++ γ₂) wt) :
    ∃ mid w₁ w₂, SignedChain L hL K u mid γ₁ w₁ ∧ SignedChain L hL K mid v γ₂ w₂ ∧ w₁ + w₂ = wt := by
  induction γ₁ generalizing u wt with
  | nil => exact ⟨u, 0, wt, SignedChain.nil u, h, zero_add wt⟩
  | cons s rest ih =>
    cases h with
    | cons hK hpos hrest =>
      obtain ⟨mid, w₁, w₂, h₁, h₂, hsum⟩ := ih hrest
      exact ⟨mid, stepWt s + w₁, w₂, SignedChain.cons hK hpos h₁, h₂, by omega⟩

lemma SignedChain.rotate_closed {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u : Fin L} {γ₁ γ₂ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u u (γ₁ ++ γ₂) wt) :
    ∃ mid, SignedChain L hL K mid mid (γ₂ ++ γ₁) wt := by
  obtain ⟨mid, w₁, w₂, h₁, h₂, hsum⟩ := SignedChain.split_append h
  refine ⟨mid, ?_⟩
  have := SignedChain.append h₂ h₁
  rwa [add_comm, hsum] at this

/-- Existence of a closed signed walk of total signed weight `+L` inside ONE weakly connected
component of `H(L, 𝒜)`. -/
def HasUnitWindingCycle (L : ℕ) (hL : 1 ≤ L) (𝒜 : Finset (Fin L × ℕ)) : Prop :=
  ∃ u₀ γ, SignedChain L hL (fun u len => (u, len) ∈ 𝒜) u₀ u₀ γ (L : ℤ)

private lemma SignedChain.inv_nil {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u v : Fin L} {wt : ℤ} (h : SignedChain L hL K u v [] wt) :
    u = v ∧ wt = 0 := by
  generalize hγ : ([] : List (Bool × Fin L × ℕ)) = γ at h
  cases h with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons _ _ _ => cases hγ

private lemma SignedChain.inv_cons {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u v : Fin L} {s : Bool × Fin L × ℕ} {rest : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u v (s :: rest) wt) :
    ∃ wt', u = stepSrc hL s ∧ K s.2.1 s.2.2 ∧ 1 ≤ s.2.2 ∧
      SignedChain L hL K (stepTgt hL s) v rest wt' ∧ wt = stepWt s + wt' := by
  generalize hγ : (s :: rest) = γ at h
  cases h with
  | nil _ => cases hγ
  | @cons s' rest' v' wt' hK hpos hrest =>
    injection hγ with hs hr; subst hs; subst hr
    exact ⟨wt', rfl, hK, hpos, hrest, rfl⟩

/-- **HEADLINE LEMMA 1 — Alternating-Gluing Completeness (`hasUnitWindingCycle_imp_arcTNGenInv`):**
Whenever `H(L, 𝒜)` has a closed signed walk of weight `+L`, 3-rule monomial `TNGenInv`
(Concatenation + Generalized-Inverse Overlap Gluing + Nilpotent-Quotient Trace) derives
`Tr(M₀ ⋯ M_{L-1})`! Proved by strong induction on the chain length `γ.length`. -/
theorem hasUnitWindingCycle_imp_arcTNGenInv {L : ℕ} {hL : 1 ≤ L} {𝒜 : Finset (Fin L × ℕ)}
    (h : HasUnitWindingCycle L hL 𝒜) : ArcTNGenInvDerives L hL 𝒜 := by
  have hmod_cancel : ∀ (x y c : ℕ), (x + c) % L = (y + c) % L → x % L = y % L := by
    intro x y c hxy
    have hs : ∀ z : ℕ, ((z + c) % L + (L - c % L)) % L = z % L := fun z => by
      rw [Nat.mod_add_mod]
      have hlt_m : c % L < L := Nat.mod_lt _ (by omega)
      have hdm := Nat.div_add_mod c L
      have hmul : L * (c / L + 1) = L * (c / L) + L := by ring
      have h_eq : z + c + (L - c % L) = z + L * (c / L + 1) := by omega
      rw [h_eq, Nat.add_mul_mod_self_left]
    have h1 : ((x + c) % L + (L - c % L)) % L = ((y + c) % L + (L - c % L)) % L := by rw [hxy]
    rw [hs x, hs y] at h1; exact h1
  -- Generalize to `SignedChain` over `ArcKnown L hL 𝒜` and induct strongly on `n = γ.length`!
  have hmain : ∀ (n : ℕ) (u₀ : Fin L) (γ : List (Bool × Fin L × ℕ)),
      γ.length = n → SignedChain L hL (ArcKnown L hL 𝒜) u₀ u₀ γ (L : ℤ) →
      ArcTNGenInvDerives L hL 𝒜 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u₀ γ hlen hch
      match γ with
      | [] =>
        obtain ⟨_, hwt0⟩ := SignedChain.inv_nil hch
        omega
      | [s] =>
        obtain ⟨wt₁, _, hK, hpos, hnil, hwt⟩ := SignedChain.inv_cons hch
        obtain ⟨_, hwt₁⟩ := SignedChain.inv_nil hnil
        rcases s with ⟨b, u, len⟩
        cases b
        · simp only [stepWt, Bool.false_eq_true, ↓reduceIte, hwt₁, add_zero] at hwt; omega
        · simp only [stepWt, ↓reduceIte, hwt₁, add_zero] at hwt
          have hle : len = L := by omega
          subst hle
          exact ArcTNGenInvDerives.direct hK
      | [s₁, s₂] =>
        obtain ⟨wt₁, hu₀, hK₁, hpos₁, hrest, hwt⟩ := SignedChain.inv_cons hch
        obtain ⟨wt₂, hmid, hK₂, hpos₂, hnil, hwt₁⟩ := SignedChain.inv_cons hrest
        obtain ⟨hend, hwt₂⟩ := SignedChain.inv_nil hnil
        rcases s₁ with ⟨b₁, u₁, l₁⟩
        rcases s₂ with ⟨b₂, u₂, l₂⟩
        cases b₁ <;> cases b₂
        · simp only [stepWt, Bool.false_eq_true, ↓reduceIte, hwt₂, add_zero] at hwt₁ hwt; omega
        · simp only [stepSrc, stepTgt, stepWt, Bool.false_eq_true, ↓reduceIte, hwt₂, add_zero] at hu₀ hmid hend hwt₁ hwt
          subst hmid
          have hl2 : l₂ = l₁ + L := by omega
          subst hl2
          exact ArcTNGenInvDerives.nilp hK₁ hK₂
        · simp only [stepSrc, stepTgt, stepWt, Bool.false_eq_true, ↓reduceIte, hwt₂, add_zero] at hu₀ hmid hend hwt₁ hwt
          have hu_eq : u₁ = u₂ := hu₀.symm.trans hend.symm
          subst hu_eq
          have hl1 : l₁ = l₂ + L := by omega
          subst hl1
          exact ArcTNGenInvDerives.nilp hK₂ hK₁
        · simp only [stepSrc, stepTgt, stepWt, ↓reduceIte, hwt₂, add_zero] at hu₀ hmid hend hwt₁ hwt
          subst hmid
          have hsum : l₁ + l₂ = L := by omega
          have hc := ArcKnown.concat hK₁ hK₂
          rw [hsum] at hc
          exact ArcTNGenInvDerives.direct hc
      | s₁ :: s₂ :: s₃ :: rest =>
        set γ₀ := s₁ :: s₂ :: s₃ :: rest
        have hlen_ge3 : 3 ≤ γ₀.length := by simp [γ₀]
        -- Helper: merge two adjacent same-sign steps at the front of a closed chain!
        have hmerge_front : ∀ (u : Fin L) (a b : Bool × Fin L × ℕ) (tl : List (Bool × Fin L × ℕ)),
            a.1 = b.1 → (a :: b :: tl).length = n →
            SignedChain L hL (ArcKnown L hL 𝒜) u u (a :: b :: tl) (L : ℤ) →
            ArcTNGenInvDerives L hL 𝒜 := by
          intro u a b tl hsame hln hcc
          obtain ⟨wt₁, hu, hKa, hpa, hrest, hwt⟩ := SignedChain.inv_cons hcc
          obtain ⟨wt₂, hmid, hKb, hpb, htl, hwt₁⟩ := SignedChain.inv_cons hrest
          rcases a with ⟨ba, ua, la⟩
          rcases b with ⟨bb, ub, lb⟩
          simp only at hsame hKa hKb hpa hpb; subst hsame
          cases ba
          · simp only [stepSrc, stepTgt, stepWt, Bool.false_eq_true, ↓reduceIte] at hu hmid hwt₁ hwt htl
            have hKnew : ArcKnown L hL 𝒜 ub (lb + la) :=
              ArcKnown.concat hKb (by rwa [← hmid])
            have hsrc_eq : stepSrc hL (false, ub, lb + la) = u := by
              simp only [stepSrc, Bool.false_eq_true, ↓reduceIte, ← advFin_add, ← hmid, hu]
            have hstep : SignedChain L hL (ArcKnown L hL 𝒜) u u
                ((false, ub, lb + la) :: tl) (L : ℤ) := by
              have h0 := SignedChain.cons (s := (false, ub, lb + la)) hKnew (by dsimp only; omega)
                (by simpa [stepTgt] using htl)
              rw [hsrc_eq] at h0
              have hwt' : stepWt (false, ub, lb + la) + wt₂ = (L : ℤ) := by
                simp only [stepWt, Bool.false_eq_true, ↓reduceIte]; omega
              rwa [hwt'] at h0
            exact ih (tl.length + 1) (by simp at hln; omega) _ _ (by simp) hstep
          · simp only [stepSrc, stepTgt, stepWt, ↓reduceIte] at hu hmid hwt₁ hwt htl
            have hKnew : ArcKnown L hL 𝒜 ua (la + lb) :=
              ArcKnown.concat hKa (by rwa [hmid])
            have htgt_eq : stepTgt hL (true, ua, la + lb) = advFin hL ub lb := by
              simp only [stepTgt, ↓reduceIte, ← advFin_add, hmid]
            have hstep : SignedChain L hL (ArcKnown L hL 𝒜) u u
                ((true, ua, la + lb) :: tl) (L : ℤ) := by
              have h0 := SignedChain.cons (s := (true, ua, la + lb)) hKnew (by dsimp only; omega)
                (by rw [htgt_eq]; exact htl)
              have hsrc_eq : stepSrc hL (true, ua, la + lb) = u := by
                simp only [stepSrc, ↓reduceIte, hu]
              rw [hsrc_eq] at h0
              have hwt' : stepWt (true, ua, la + lb) + wt₂ = (L : ℤ) := by
                simp only [stepWt, ↓reduceIte]; omega
              rwa [hwt'] at h0
            exact ih (tl.length + 1) (by simp at hln; omega) _ _ (by simp) hstep
        -- Check whether ANY two cyclically adjacent steps in `γ₀` have the same sign!
        let idxN : ℕ := γ₀.length
        by_cases hsame_adj : ∃ i : Fin idxN,
            (γ₀[i.val]).1 = (γ₀[(i.val + 1) % idxN]'(Nat.mod_lt _ (by omega))).1
        · rcases hsame_adj with ⟨i, hi⟩
          let γ_rot := γ₀.drop i.val ++ γ₀.take i.val
          have hrot_eq : γ₀ = γ₀.take i.val ++ γ₀.drop i.val := (List.take_append_drop i.val γ₀).symm
          obtain ⟨mid, hch_rot⟩ := SignedChain.rotate_closed (hrot_eq ▸ hch)
          have hrot_len : γ_rot.length = n := by simp [γ_rot, ← hlen, γ₀]; omega
          have hget0 : γ_rot[0]'(by omega) = γ₀[i.val] := by
            simp only [γ_rot]
            rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
            simp
          have hget1 : γ_rot[1]'(by omega) = γ₀[(i.val + 1) % idxN]'(Nat.mod_lt _ (by omega)) := by
            simp only [γ_rot]
            by_cases hlast : i.val + 1 < idxN
            · rw [List.getElem_append_left (by simp [idxN]; omega), List.getElem_drop]
              have hmod : (i.val + 1) % idxN = i.val + 1 := Nat.mod_eq_of_lt hlast
              simp [hmod]
            · have hi_end : i.val + 1 = idxN := by omega
              rw [List.getElem_append_right (by simp [idxN]; omega)]
              have hsub0 : 1 - (γ₀.length - i.val) = 0 := by omega
              have hmod0 : (i.val + 1) % idxN = 0 := by rw [hi_end, Nat.mod_self]
              simp only [List.length_drop, List.getElem_take, hsub0, hmod0]
          match hγr : γ_rot with
          | a :: b :: tl =>
            have ha : a = γ₀[i.val] := by
              have := hget0; simp [hγr] at this; exact this
            have hb : b = γ₀[(i.val + 1) % idxN]'(Nat.mod_lt _ (by omega)) := by
              have := hget1; simp [hγr] at this; exact this
            exact hmerge_front mid a b tl (by rw [ha, hb]; exact hi)
              (by rw [← hγr]; exact hrot_len) (hγr ▸ hch_rot)
          | [] => simp [hγr] at hrot_len; omega
          | [_] => simp [hγr] at hrot_len; omega
        · -- No two cyclically adjacent steps have the same sign (strictly alternating)!
          push Not at hsame_adj
          have hne_fin : (Finset.univ : Finset (Fin idxN)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin idxN => (γ₀[i.val]).2.2) hne_fin
          let k : ℕ := (imin.val + idxN - 1) % idxN
          have hk_lt : k < idxN := Nat.mod_lt _ (by omega)
          let γ_rot := γ₀.drop k ++ γ₀.take k
          have hrot_eq : γ₀ = γ₀.take k ++ γ₀.drop k := (List.take_append_drop k γ₀).symm
          obtain ⟨mid, hch_rot⟩ := SignedChain.rotate_closed (hrot_eq ▸ hch)
          have hrot_len : γ_rot.length = n := by simp [γ_rot, ← hlen, γ₀]; omega
          have hrot_idx : ∀ j : ℕ, (hj : j < idxN) →
              γ_rot[j]'(by simp [γ_rot, idxN] at *; omega) = γ₀[(k + j) % idxN]'(Nat.mod_lt _ (by omega)) := by
            intro j hj
            simp only [γ_rot]
            by_cases hlt : j < (γ₀.drop k).length
            · rw [List.getElem_append_left hlt, List.getElem_drop]
              have hmod : (k + j) % idxN = k + j := by
                simp only [List.length_drop] at hlt; exact Nat.mod_eq_of_lt (by omega)
              simp [hmod]
            · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
              simp only [List.length_drop] at hlt
              have hmod : (k + j) % idxN = j - (idxN - k) := by
                have h1 : k + j = idxN + (j - (idxN - k)) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              simp [List.getElem_take, hmod, idxN]
          match hγr : γ_rot with
          | a :: b :: c :: tl =>
            have ha_eq : a = γ₀[k]'hk_lt := by
              have h0 := hrot_idx 0 (by omega); simp [hγr, Nat.mod_eq_of_lt hk_lt] at h0; exact h0
            have hb_eq : b = γ₀[imin.val] := by
              have h1 := hrot_idx 1 (by omega)
              have hk1 : (k + 1) % idxN = imin.val := by
                dsimp only [k]
                rw [Nat.mod_add_mod]
                have h2 : imin.val + idxN - 1 + 1 = imin.val + idxN := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt imin.2]
              simp [hγr, hk1] at h1; exact h1
            have hc_eq : c = γ₀[(imin.val + 1) % idxN]'(Nat.mod_lt _ (by omega)) := by
              have h2 := hrot_idx 2 (by omega)
              have hk2 : (k + 2) % idxN = (imin.val + 1) % idxN := by
                dsimp only [k]
                rw [Nat.mod_add_mod]
                have h3 : imin.val + idxN - 1 + 2 = (imin.val + 1) + idxN := by omega
                rw [h3, Nat.add_mod_right]
              simp [hγr, hk2] at h2; exact h2
            have hab_ne : a.1 ≠ b.1 := by
              have := hsame_adj ⟨k, hk_lt⟩
              have hk1 : (k + 1) % idxN = imin.val := by
                dsimp only [k]
                rw [Nat.mod_add_mod]
                have h2 : imin.val + idxN - 1 + 1 = imin.val + idxN := by omega
                rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt imin.2]
              rw [ha_eq, hb_eq]; simpa [hk1] using this
            have hbc_ne : b.1 ≠ c.1 := by
              rw [hb_eq, hc_eq]; exact hsame_adj imin
            have hle_ab : b.2.2 ≤ a.2.2 := by
              rw [ha_eq, hb_eq]; exact hmin ⟨k, hk_lt⟩ (Finset.mem_univ _)
            have hle_bc : b.2.2 ≤ c.2.2 := by
              rw [hb_eq, hc_eq]; exact hmin ⟨(imin.val + 1) % idxN, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _)
            have hch_rot' : SignedChain L hL (ArcKnown L hL 𝒜) mid mid (a :: b :: c :: tl) (L : ℤ) :=
              hγr ▸ hch_rot
            obtain ⟨wt₁, hmid0, hKa, hpa, hrest1, hwt0⟩ := SignedChain.inv_cons hch_rot'
            obtain ⟨wt₂, h1, hKb, hpb, hrest2, hwt1⟩ := SignedChain.inv_cons hrest1
            obtain ⟨wt₃, h2, hKc, hpc, htl, hwt2⟩ := SignedChain.inv_cons hrest2
            rcases a with ⟨ba, ua, la⟩
            rcases b with ⟨bb, ub, lb⟩
            rcases c with ⟨bc, uc, lc⟩
            simp only at hab_ne hbc_ne hle_ab hle_bc hmid0 h1 h2 hwt0 hwt1 hwt2 hKa hKb hKc hpa hpb hpc
            have hlt_n : tl.length + 1 < n := by
              have hγ_len : γ_rot.length = tl.length + 3 := by rw [hγr]; simp
              omega
            cases bb
            · -- `bb = false`, so `ba = true` and `bc = true`!
              have hba : ba = true := by cases ba; exact absurd rfl hab_ne; rfl
              have hbc : bc = true := by cases bc; exact absurd rfl hbc_ne; rfl
              subst hba; subst hbc
              simp only [stepSrc, stepTgt, stepWt, Bool.false_eq_true, ↓reduceIte] at hmid0 h1 h2 hwt0 hwt1 hwt2 htl
              subst h2; rw [hmid0] at htl
              by_cases heq1 : lb = la
              · have hu_eq : ua = ub := by
                  have hmod : (ua.val + la) % L = (ub.val + la) % L := by
                    have := congrArg Fin.val h1; simpa [advFin, heq1] using this
                  ext; simpa [Nat.mod_eq_of_lt ua.2, Nat.mod_eq_of_lt ub.2] using hmod_cancel ua.val ub.val la hmod
                subst hu_eq
                have hnew : SignedChain L hL (ArcKnown L hL 𝒜) ua ua ((true, ua, lc) :: tl) (L : ℤ) := by
                  have h0 := SignedChain.cons (s := (true, ua, lc)) hKc hpc htl
                  have hwt' : stepWt (true, ua, lc) + wt₃ = (L : ℤ) := by
                    simp only [stepWt, ↓reduceIte]; omega
                  simpa [stepSrc, hwt'] using h0
                exact ih (tl.length + 1) hlt_n _ _ (by simp) hnew
              · by_cases heq2 : lb = lc
                · have htl' : SignedChain L hL (ArcKnown L hL 𝒜) (advFin hL ua la) ua tl wt₃ := by
                    rw [h1, heq2]; exact htl
                  have hnew : SignedChain L hL (ArcKnown L hL 𝒜) ua ua ((true, ua, la) :: tl) (L : ℤ) := by
                    have h0 := SignedChain.cons (s := (true, ua, la)) hKa hpa htl'
                    have hwt' : stepWt (true, ua, la) + wt₃ = (L : ℤ) := by
                      simp only [stepWt, ↓reduceIte]; omega
                    simpa [stepSrc, hwt'] using h0
                  exact ih (tl.length + 1) hlt_n _ _ (by simp) hnew
                · have hKnew : ArcKnown L hL 𝒜 ua (la + lc - lb) :=
                    ArcKnown.overlap hKa hKc hKb (by omega) (by omega) h1
                  have htgt_eq : advFin hL ua (la + lc - lb) = advFin hL ub lc := by
                    have hmod1 : (ua.val + la) % L = (ub.val + lb) % L := by
                      have := congrArg Fin.val h1; simpa [advFin] using this
                    ext; simp only [advFin]
                    have hadd : (ua.val + (la + lc - lb)) + lb = (ua.val + la) + lc := by omega
                    have hmod2 : ((ua.val + (la + lc - lb)) + lb) % L = ((ub.val + lc) + lb) % L := by
                      rw [hadd, Nat.add_mod, hmod1, ← Nat.add_mod]
                      congr 1; omega
                    exact hmod_cancel _ _ lb hmod2
                  have hnew : SignedChain L hL (ArcKnown L hL 𝒜) ua ua
                      ((true, ua, la + lc - lb) :: tl) (L : ℤ) := by
                    have h0 := SignedChain.cons (s := (true, ua, la + lc - lb)) hKnew (by dsimp only; omega)
                      (by simpa [stepTgt, htgt_eq] using htl)
                    have hwt' : stepWt (true, ua, la + lc - lb) + wt₃ = (L : ℤ) := by
                      simp only [stepWt, ↓reduceIte]; omega
                    simpa [stepSrc, hwt'] using h0
                  exact ih (tl.length + 1) hlt_n _ _ (by simp) hnew
            · -- `bb = true`, so `ba = false` and `bc = false`!
              have hba : ba = false := by cases ba; rfl; exact absurd rfl hab_ne
              have hbc : bc = false := by cases bc; rfl; exact absurd rfl hbc_ne
              subst hba; subst hbc
              simp only [stepSrc, stepTgt, stepWt, Bool.false_eq_true, ↓reduceIte] at hmid0 h1 h2 hwt0 hwt1 hwt2 htl
              subst h1; rw [hmid0] at htl
              by_cases heq1 : lb = la
              · have hsrc_eq : advFin hL uc lc = advFin hL ua la := by rw [← h2, heq1]
                have hnew : SignedChain L hL (ArcKnown L hL 𝒜) (advFin hL ua la) (advFin hL ua la)
                    ((false, uc, lc) :: tl) (L : ℤ) := by
                  have h0 := SignedChain.cons (s := (false, uc, lc)) hKc hpc htl
                  have hs0 : stepSrc hL (false, uc, lc) = advFin hL ua la := by
                    simp only [stepSrc, Bool.false_eq_true, ↓reduceIte, hsrc_eq]
                  rw [hs0] at h0
                  have hwt' : stepWt (false, uc, lc) + wt₃ = (L : ℤ) := by
                    simp only [stepWt, Bool.false_eq_true, ↓reduceIte]; omega
                  rwa [hwt'] at h0
                exact ih (tl.length + 1) hlt_n _ _ (by simp) hnew
              · by_cases heq2 : lb = lc
                · have hu_eq : ua = uc := by
                    have hmod : (ua.val + lb) % L = (uc.val + lb) % L := by
                      have := congrArg Fin.val h2; simpa [advFin, heq2] using this
                    ext; simpa [Nat.mod_eq_of_lt ua.2, Nat.mod_eq_of_lt uc.2] using hmod_cancel ua.val uc.val lb hmod
                  subst hu_eq
                  have hnew : SignedChain L hL (ArcKnown L hL 𝒜) (advFin hL ua la) (advFin hL ua la)
                      ((false, ua, la) :: tl) (L : ℤ) := by
                    have h0 := SignedChain.cons (s := (false, ua, la)) hKa hpa htl
                    have hwt' : stepWt (false, ua, la) + wt₃ = (L : ℤ) := by
                      simp only [stepWt, Bool.false_eq_true, ↓reduceIte]; omega
                    simpa [stepSrc, hwt'] using h0
                  exact ih (tl.length + 1) hlt_n _ _ (by simp) hnew
                · have hKnew : ArcKnown L hL 𝒜 uc (lc + la - lb) :=
                    ArcKnown.overlap hKc hKa hKb (by omega) (by omega) h2.symm
                  have hsrc_eq : advFin hL uc (lc + la - lb) = advFin hL ua la := by
                    have hmod1 : (uc.val + lc) % L = (ua.val + lb) % L := by
                      have := congrArg Fin.val h2.symm; simpa [advFin] using this
                    ext; simp only [advFin]
                    have hadd : (uc.val + (lc + la - lb)) + lb = (uc.val + lc) + la := by omega
                    have hmod2 : ((uc.val + (lc + la - lb)) + lb) % L = ((ua.val + la) + lb) % L := by
                      rw [hadd, Nat.add_mod, hmod1, ← Nat.add_mod]
                      congr 1; omega
                    exact hmod_cancel _ _ lb hmod2
                  have hnew : SignedChain L hL (ArcKnown L hL 𝒜) (advFin hL ua la) (advFin hL ua la)
                      ((false, uc, lc + la - lb) :: tl) (L : ℤ) := by
                    have h0 := SignedChain.cons (s := (false, uc, lc + la - lb)) hKnew (by dsimp only; omega)
                      (by simpa [stepTgt] using htl)
                    have hs0 : stepSrc hL (false, uc, lc + la - lb) = advFin hL ua la := by
                      simp only [stepSrc, Bool.false_eq_true, ↓reduceIte, hsrc_eq]
                    rw [hs0] at h0
                    have hwt' : stepWt (false, uc, lc + la - lb) + wt₃ = (L : ℤ) := by
                      simp only [stepWt, Bool.false_eq_true, ↓reduceIte]; omega
                    rwa [hwt'] at h0
                  exact ih (tl.length + 1) hlt_n _ _ (by simp) hnew
          | [] => simp [hγr] at hrot_len; omega
          | [_] => simp [hγr] at hrot_len; omega
          | [_, _] => simp [hγr] at hrot_len; omega
  rcases h with ⟨u₀, γ, hch⟩
  have hlift : ∀ {u v : Fin L} {γ' : List (Bool × Fin L × ℕ)} {wt : ℤ},
      SignedChain L hL (fun a len => (a, len) ∈ 𝒜) u v γ' wt →
      SignedChain L hL (ArcKnown L hL 𝒜) u v γ' wt := by
    intro u v γ' wt hc
    induction hc with
    | nil u => exact SignedChain.nil u
    | cons hK hpos _ ih => exact SignedChain.cons (ArcKnown.base hK hpos) hpos ih
  exact hmain γ.length u₀ γ rfl (hlift hch)

end ArcGraphCore

/-! ### Part 2: Computable Spanning-Forest Potential, Component Winding GCD, & Poly-Time Decider -/

section SpanningForest

/-- One relaxation step computing a spanning-tree signed-walk potential from root `r` in `H(L, 𝒜)`. -/
def relaxPot {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (cur : Fin L → Option ℤ) (v : Fin L) :
    Option ℤ :=
  match cur v with
  | some p => some p
  | none =>
    arcs.findSome? fun a =>
      if 1 ≤ a.2 then
        if advFin hL a.1 a.2 = v then
          (cur a.1).map (fun pu => pu + (a.2 : ℤ))
        else if a.1 = v then
          (cur (advFin hL a.1 a.2)).map (fun pw => pw - (a.2 : ℤ))
        else none
      else none

/-- Iterate `relaxPot` `k` times starting from `r ↦ some 0`. -/
def treePotStep {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L) :
    ℕ → (Fin L → Option ℤ)
  | 0 => fun v => if v = r then some 0 else none
  | k + 1 => relaxPot hL arcs (treePotStep hL arcs r k)

/-- Spanning-tree potential on `H(L, 𝒜)` rooted at `r` (after `L` rounds — guaranteed fixed point!). -/
def treePot {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L) : Fin L → Option ℤ :=
  treePotStep hL arcs r L

/-- Every `some p = treePotStep hL arcs r k v` is witnessed by an explicit `SignedChain` from `r` to `v`! -/
lemma treePotStep_sound {L : ℕ} (hL : 1 ≤ L) {𝒜 : Finset (Fin L × ℕ)} {arcs : List (Fin L × ℕ)}
    (harcs : ∀ a ∈ arcs, a ∈ 𝒜) (r : Fin L) :
    ∀ (k : ℕ) (v : Fin L) (p : ℤ),
      treePotStep hL arcs r k v = some p →
      ∃ γ, SignedChain L hL (fun u len => (u, len) ∈ 𝒜) r v γ p := by
  intro k
  induction k with
  | zero =>
    intro v p hp
    simp only [treePotStep] at hp
    split_ifs at hp with hvr
    subst hvr; injection hp with hp'; subst hp'; exact ⟨[], SignedChain.nil v⟩
  | succ k ih =>
    intro v p hp
    simp only [treePotStep, relaxPot] at hp
    cases hcur : treePotStep hL arcs r k v with
    | some q =>
      rw [hcur] at hp; injection hp with hp'; subst hp'; exact ih v q hcur
    | none =>
      rw [hcur] at hp
      obtain ⟨a, ha_mem, ha_eq⟩ := List.exists_of_findSome?_eq_some hp
      split_ifs at ha_eq with hpos h1 h2
      · cases hcu : treePotStep hL arcs r k a.1 with
        | none => rw [hcu] at ha_eq; cases ha_eq
        | some pu =>
          rw [hcu] at ha_eq; simp only [Option.map_some, Option.some.injEq] at ha_eq
          obtain ⟨γ, hγ⟩ := ih a.1 pu hcu
          have hstep : SignedChain L hL (fun u len => (u, len) ∈ 𝒜) a.1 v [(true, a.1, a.2)] (a.2 : ℤ) := by
            have h0 := SignedChain.cons (hL := hL) (K := fun u len => (u, len) ∈ 𝒜) (s := (true, a.1, a.2))
              (harcs a ha_mem) hpos (SignedChain.nil (hL := hL) (advFin hL a.1 a.2))
            simpa [stepSrc, stepTgt, stepWt, h1] using h0
          exact ⟨γ ++ [(true, a.1, a.2)], by rw [← ha_eq]; exact hγ.append hstep⟩
      · cases hcw : treePotStep hL arcs r k (advFin hL a.1 a.2) with
        | none => rw [hcw] at ha_eq; cases ha_eq
        | some pw =>
          rw [hcw] at ha_eq; simp only [Option.map_some, Option.some.injEq] at ha_eq
          obtain ⟨γ, hγ⟩ := ih (advFin hL a.1 a.2) pw hcw
          have hstep : SignedChain L hL (fun u len => (u, len) ∈ 𝒜) (advFin hL a.1 a.2) v
              [(false, a.1, a.2)] (-(a.2 : ℤ)) := by
            have h0 := SignedChain.cons (hL := hL) (K := fun u len => (u, len) ∈ 𝒜) (s := (false, a.1, a.2))
              (harcs a ha_mem) hpos (SignedChain.nil (hL := hL) a.1)
            simpa [stepSrc, stepTgt, stepWt, h2] using h0
          have hwt : pw + -(a.2 : ℤ) = p := by omega
          exact ⟨γ ++ [(false, a.1, a.2)], by rw [← hwt]; exact hγ.append hstep⟩

lemma treePotStep_mono {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L) :
    ∀ (k : ℕ) (v : Fin L) (p : ℤ),
      treePotStep hL arcs r k v = some p → treePotStep hL arcs r (k + 1) v = some p := by
  intro k v p hp
  simp only [treePotStep, relaxPot, hp]

lemma treePotStep_mono_le {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {v : Fin L} {p : ℤ}
    (hp : treePotStep hL arcs r k₁ v = some p) : treePotStep hL arcs r k₂ v = some p := by
  induction hle with
  | refl => exact hp
  | step _ ih => exact treePotStep_mono hL arcs r _ v p ih

lemma treePotStep_step_fwd {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L)
    {k : ℕ} {a : Fin L × ℕ} (ha : a ∈ arcs) (hpos : 1 ≤ a.2)
    (hu : (treePotStep hL arcs r k a.1).isSome = true) :
    (treePotStep hL arcs r (k + 1) (advFin hL a.1 a.2)).isSome = true := by
  simp only [treePotStep, relaxPot]
  cases hv : treePotStep hL arcs r k (advFin hL a.1 a.2) with
  | some p => rfl
  | none =>
    cases hcu : treePotStep hL arcs r k a.1 with
    | none => simp [hcu] at hu
    | some pu =>
      have hex : ∃ x ∈ arcs,
          (if 1 ≤ x.2 then
            if advFin hL x.1 x.2 = advFin hL a.1 a.2 then
              (treePotStep hL arcs r k x.1).map (fun pu => pu + (x.2 : ℤ))
            else if x.1 = advFin hL a.1 a.2 then
              (treePotStep hL arcs r k (advFin hL x.1 x.2)).map (fun pw => pw - (x.2 : ℤ))
            else none
          else none).isSome := by
        refine ⟨a, ha, ?_⟩
        simp [hpos, hcu]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr hex)
      rw [hy]; rfl

lemma treePotStep_step_bwd {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L)
    {k : ℕ} {a : Fin L × ℕ} (ha : a ∈ arcs) (hpos : 1 ≤ a.2)
    (hw : (treePotStep hL arcs r k (advFin hL a.1 a.2)).isSome = true) :
    (treePotStep hL arcs r (k + 1) a.1).isSome = true := by
  simp only [treePotStep, relaxPot]
  cases hu : treePotStep hL arcs r k a.1 with
  | some p => rfl
  | none =>
    cases hcw : treePotStep hL arcs r k (advFin hL a.1 a.2) with
    | none => simp [hcw] at hw
    | some pw =>
      have hex : ∃ x ∈ arcs,
          (if 1 ≤ x.2 then
            if advFin hL x.1 x.2 = a.1 then
              (treePotStep hL arcs r k x.1).map (fun pu => pu + (x.2 : ℤ))
            else if x.1 = a.1 then
              (treePotStep hL arcs r k (advFin hL x.1 x.2)).map (fun pw => pw - (x.2 : ℤ))
            else none
          else none).isSome := by
        refine ⟨a, ha, ?_⟩
        by_cases hloop : advFin hL a.1 a.2 = a.1
        · rw [hloop] at hcw; simp [hpos, hloop, hcw]
        · simp [hpos, hloop, hcw]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.findSome?_isSome_iff.mpr hex)
      rw [hy]; rfl

/-- After `L` steps, `treePot` reaches a fixed point (pigeonhole on `Fin L`!). -/
lemma treePot_fixed {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L) :
    ∀ v : Fin L, (treePotStep hL arcs r (L + 1) v).isSome = (treePotStep hL arcs r L v).isSome := by
  let S : ℕ → Finset (Fin L) := fun k => Finset.univ.filter (fun v => (treePotStep hL arcs r k v).isSome)
  have hS_mono : ∀ k, S k ⊆ S (k + 1) := by
    intro k v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hv
    rw [treePotStep_mono hL arcs r k v p hp]; rfl
  have hfix_prop : ∀ k, S k = S (k + 1) → S (k + 1) = S (k + 2) := by
    intro k hEq
    have hfun : treePotStep hL arcs r (k + 1) = treePotStep hL arcs r k := by
      funext v
      cases h0 : treePotStep hL arcs r k v with
      | some p => exact treePotStep_mono hL arcs r k v p h0
      | none =>
        by_contra hne
        obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hne
        have hv1 : v ∈ S (k + 1) := by simp [S, hq]
        rw [← hEq] at hv1
        simp [S, h0] at hv1
    have h2 : treePotStep hL arcs r (k + 2) = treePotStep hL arcs r (k + 1) := by
      change relaxPot hL arcs (treePotStep hL arcs r (k + 1)) = relaxPot hL arcs (treePotStep hL arcs r k)
      rw [hfun]
    simp only [S, h2]
  have hfix_from : ∀ k m, S k = S (k + 1) → S (k + m) = S (k + m + 1) := by
    intro k m hEq
    induction m with
    | zero => exact hEq
    | succ m ih => exact hfix_prop (k + m) ih
  have hex : ∃ k ≤ L, S k = S (k + 1) := by
    by_contra hno
    push Not at hno
    have hstrict : ∀ k ≤ L, (S k).card + 1 ≤ (S (k + 1)).card := by
      intro k hk
      have hss : S k ⊂ S (k + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hS_mono k, hno k hk⟩
      exact Finset.card_lt_card hss
    have hgrow : ∀ k ≤ L + 1, k ≤ (S k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have h2 := hstrict k (by omega)
        omega
    have hcardL1 := hgrow (L + 1) le_rfl
    have hcardLe : (S (L + 1)).card ≤ L := by
      calc (S (L + 1)).card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_univ _
        _ = L := Fintype.card_fin L
    omega
  obtain ⟨k, hkL, hkEq⟩ := hex
  have hL_eq : S L = S (L + 1) := by
    have := hfix_from k (L - k) hkEq
    rwa [Nat.add_sub_cancel' hkL] at this
  intro v
  have hv : v ∈ S (L + 1) ↔ v ∈ S L := by rw [hL_eq]
  simpa [S] using hv

lemma treePot_edge_iff {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L)
    {a : Fin L × ℕ} (ha : a ∈ arcs) (hpos : 1 ≤ a.2) :
    (treePot hL arcs r a.1).isSome = (treePot hL arcs r (advFin hL a.1 a.2)).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h1
    rw [treePot, ← treePot_fixed hL arcs r (advFin hL a.1 a.2)]
    exact treePotStep_step_fwd hL arcs r ha hpos h1
  · intro h2
    rw [treePot, ← treePot_fixed hL arcs r a.1]
    exact treePotStep_step_bwd hL arcs r ha hpos h2

/-- Any signed chain weight from `u` to `v` satisfies `u + wt ≡ v (mod L)`. -/
lemma SignedChain.mod_eq {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u v : Fin L} {γ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u v γ wt) :
    ((u.val : ℤ) + wt) % (L : ℤ) = (v.val : ℤ) % (L : ℤ) := by
  induction h with
  | nil u => simp
  | @cons s v rest wt _ _ _ ih =>
    rcases s with ⟨b, a, len⟩
    cases b
    · simp only [stepSrc, stepTgt, stepWt, advFin, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      have h1 : (((a.val + len) % L : ℕ) : ℤ) + (-(len : ℤ) + wt) =
          ((a.val : ℤ) + wt) + ((((a.val + len) % L : ℕ) : ℤ) - ((a.val + len : ℕ) : ℤ)) := by
        push_cast; ring
      rw [h1, Int.add_emod]
      have hdiv : ((((a.val + len) % L : ℕ) : ℤ) - ((a.val + len : ℕ) : ℤ)) % (L : ℤ) = 0 := by
        have hdm : ((a.val + len) : ℕ) = L * ((a.val + len) / L) + (a.val + len) % L :=
          (Nat.div_add_mod _ _).symm
        have hsub : ((((a.val + len) % L : ℕ) : ℤ) - ((a.val + len : ℕ) : ℤ)) =
            (L : ℤ) * (-(((a.val + len) / L : ℕ) : ℤ)) := by
          have : (((a.val + len : ℕ) : ℤ)) = (L : ℤ) * (((a.val + len) / L : ℕ) : ℤ) +
              (((a.val + len) % L : ℕ) : ℤ) := by exact_mod_cast hdm
          linarith
        rw [hsub, Int.mul_emod_right]
      rw [hdiv, add_zero, Int.emod_emod]; exact ih
    · simp only [stepSrc, stepTgt, stepWt, advFin, ↓reduceIte] at ih ⊢
      have h1 : (((a.val + len) % L : ℕ) : ℤ) + wt =
          ((a.val : ℤ) + ((len : ℤ) + wt)) +
            ((((a.val + len) % L : ℕ) : ℤ) - ((a.val + len : ℕ) : ℤ)) := by
        push_cast; ring
      rw [h1, Int.add_emod] at ih
      have hdiv : ((((a.val + len) % L : ℕ) : ℤ) - ((a.val + len : ℕ) : ℤ)) % (L : ℤ) = 0 := by
        have hdm : ((a.val + len) : ℕ) = L * ((a.val + len) / L) + (a.val + len) % L :=
          (Nat.div_add_mod _ _).symm
        have hsub : ((((a.val + len) % L : ℕ) : ℤ) - ((a.val + len : ℕ) : ℤ)) =
            (L : ℤ) * (-(((a.val + len) / L : ℕ) : ℤ)) := by
          have : (((a.val + len : ℕ) : ℤ)) = (L : ℤ) * (((a.val + len) / L : ℕ) : ℤ) +
              (((a.val + len) % L : ℕ) : ℤ) := by exact_mod_cast hdm
          linarith
        rw [hsub, Int.mul_emod_right]
      rw [hdiv, add_zero, Int.emod_emod] at ih; exact ih

/-- Fundamental cycle winding number of arc `a = (u, len)` relative to `treePot hL arcs r`. -/
def fundWinding {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L) (a : Fin L × ℕ) : ℕ :=
  if 1 ≤ a.2 then
    match treePot hL arcs r a.1, treePot hL arcs r (advFin hL a.1 a.2) with
    | some pu, some pv => ((pu + (a.2 : ℤ) - pv) / (L : ℤ)).natAbs
    | _, _ => 0
  else 0

/-- Component winding-number GCD at root `r`, computable in `O(|arcs| · L)`! -/
def compWindingGcd {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) (r : Fin L) : ℕ :=
  arcs.foldr (fun a acc => Nat.gcd (fundWinding hL arcs r a) acc) 0

/-- Computable Boolean decider for `HasUnitWindingCycle` (`O(|arcs| · L^2)`). -/
def hasUnitWindingBool {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ)) : Bool :=
  (List.finRange L).any (fun r => compWindingGcd hL arcs r == 1)

/-- Repeat a closed signed chain `k : ℕ` times. -/
private lemma SignedChain.repeat_closed {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u : Fin L} {γ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u u γ wt) (k : ℕ) :
    ∃ γ', SignedChain L hL K u u γ' ((k : ℤ) * wt) := by
  induction k with
  | zero => exact ⟨[], by simpa using SignedChain.nil u⟩
  | succ k ih =>
    obtain ⟨γ', hγ'⟩ := ih
    refine ⟨γ' ++ γ, ?_⟩
    have h1 := hγ'.append h
    have heq : (k : ℤ) * wt + wt = ((k + 1 : ℕ) : ℤ) * wt := by push_cast; ring
    rwa [heq] at h1

/-- Integer multiple `c * wt` of a closed signed chain at `u`. -/
private lemma SignedChain.zmul_closed {L : ℕ} {hL : 1 ≤ L} {K : Fin L → ℕ → Prop}
    {u : Fin L} {γ : List (Bool × Fin L × ℕ)} {wt : ℤ}
    (h : SignedChain L hL K u u γ wt) (c : ℤ) :
    ∃ γ', SignedChain L hL K u u γ' (c * wt) := by
  cases c with
  | ofNat k => exact SignedChain.repeat_closed h k
  | negSucc k =>
    obtain ⟨γ', hγ'⟩ := SignedChain.repeat_closed h.reverse (k + 1)
    refine ⟨γ', ?_⟩
    have heq : ((k + 1 : ℕ) : ℤ) * -wt = Int.negSucc k * wt := by
      simp only [Int.negSucc_eq]; push_cast; ring
    rwa [heq] at hγ'

/-- If `hasUnitWindingBool hL arcs = true` (with `arcs ⊆ 𝒜`), then `HasUnitWindingCycle L hL 𝒜`! -/
theorem hasUnitWindingCycle_of_bool {L : ℕ} (hL : 1 ≤ L) {𝒜 : Finset (Fin L × ℕ)}
    {arcs : List (Fin L × ℕ)} (harcs : ∀ a ∈ arcs, a ∈ 𝒜)
    (hbool : hasUnitWindingBool hL arcs = true) :
    HasUnitWindingCycle L hL 𝒜 := by
  simp only [hasUnitWindingBool, List.any_eq_true, beq_iff_eq] at hbool
  obtain ⟨r, _, hgcd1⟩ := hbool
  -- Prove for every suffix `l` of `arcs`, there is a closed signed chain at `r` of weight `gcd(l) * L`!
  have hfold : ∀ (l : List (Fin L × ℕ)), (∀ a ∈ l, a ∈ 𝒜) →
      ∃ γ, SignedChain L hL (fun u len => (u, len) ∈ 𝒜) r r γ
        (((l.foldr (fun a acc => Nat.gcd (fundWinding hL arcs r a) acc) 0 : ℕ) : ℤ) * (L : ℤ)) := by
    intro l hl
    induction l with
    | nil => exact ⟨[], by simpa using SignedChain.nil (hL := hL) r⟩
    | cons a tl ih =>
      obtain ⟨γ_tl, hγ_tl⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
      -- Construct a closed signed chain at `r` of weight `fundWinding hL arcs r a * L`!
      have ha_chain : ∃ γ_a, SignedChain L hL (fun u len => (u, len) ∈ 𝒜) r r γ_a
          (((fundWinding hL arcs r a : ℕ) : ℤ) * (L : ℤ)) := by
        dsimp only [fundWinding]
        split_ifs with hpos
        · cases hu : treePot hL arcs r a.1 with
          | none => exact ⟨[], by simpa using SignedChain.nil (hL := hL) r⟩
          | some pu =>
            cases hv : treePot hL arcs r (advFin hL a.1 a.2) with
            | none => exact ⟨[], by simpa using SignedChain.nil (hL := hL) r⟩
            | some pv =>
              obtain ⟨γu, hγu⟩ := treePotStep_sound hL harcs r L a.1 pu hu
              obtain ⟨γv, hγv⟩ := treePotStep_sound hL harcs r L (advFin hL a.1 a.2) pv hv
              have hstep : SignedChain L hL (fun u len => (u, len) ∈ 𝒜) a.1 (advFin hL a.1 a.2)
                  [(true, a.1, a.2)] (a.2 : ℤ) := by
                have h0 := SignedChain.cons (hL := hL) (K := fun u len => (u, len) ∈ 𝒜) (s := (true, a.1, a.2))
                  (hl a List.mem_cons_self) hpos (SignedChain.nil (hL := hL) (advFin hL a.1 a.2))
                simpa [stepSrc, stepTgt, stepWt] using h0
              have hcyc := (hγu.append hstep).append hγv.reverse
              have hwt_eq : pu + (a.2 : ℤ) + -pv = pu + (a.2 : ℤ) - pv := by ring
              rw [hwt_eq] at hcyc
              -- Show `L ∣ (pu + a.2 - pv)` via `SignedChain.mod_eq`!
              have hmod := hcyc.mod_eq
              have hdiv : (L : ℤ) ∣ (pu + (a.2 : ℤ) - pv) := by
                refine Int.dvd_of_emod_eq_zero ?_
                have h1 : ((r.val : ℤ) + (pu + (a.2 : ℤ) - pv)) % (L : ℤ) = (r.val : ℤ) % (L : ℤ) := hmod
                have h2 : (((r.val : ℤ) + (pu + (a.2 : ℤ) - pv)) - (r.val : ℤ)) % (L : ℤ) = 0 := by
                  rw [Int.sub_emod, h1, sub_self, Int.zero_emod]
                simpa using h2
              set q : ℤ := (pu + (a.2 : ℤ) - pv) / (L : ℤ)
              have hqL : q * (L : ℤ) = pu + (a.2 : ℤ) - pv := Int.ediv_mul_cancel hdiv
              by_cases hq0 : 0 ≤ q
              · have hnat : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg hq0
                have hres : SignedChain L hL (fun u len => (u, len) ∈ 𝒜) r r
                    (γu ++ [(true, a.1, a.2)] ++ γv.reverse.map revStep) ((q.natAbs : ℤ) * (L : ℤ)) := by
                  rw [hnat, hqL]; exact hcyc
                exact ⟨_, hres⟩
              · have hnat : (q.natAbs : ℤ) = -q := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hq0)
                have hres : SignedChain L hL (fun u len => (u, len) ∈ 𝒜) r r
                    ((γu ++ [(true, a.1, a.2)] ++ γv.reverse.map revStep).reverse.map revStep)
                    ((q.natAbs : ℤ) * (L : ℤ)) := by
                  rw [hnat, neg_mul, hqL]; exact hcyc.reverse
                exact ⟨_, hres⟩
        · exact ⟨[], by simpa using SignedChain.nil (hL := hL) r⟩
      obtain ⟨γ_a, hγ_a⟩ := ha_chain
      set fa := fundWinding hL arcs r a
      set ft := tl.foldr (fun a acc => Nat.gcd (fundWinding hL arcs r a) acc) 0
      -- Bézout's identity: `(Nat.gcd fa ft : ℤ) = fa * gcdA fa ft + ft * gcdB fa ft`!
      have hbez : (Nat.gcd fa ft : ℤ) = (fa : ℤ) * Nat.gcdA fa ft + (ft : ℤ) * Nat.gcdB fa ft :=
        Nat.gcd_eq_gcd_ab fa ft
      obtain ⟨γ₁, hγ₁⟩ := SignedChain.zmul_closed hγ_a (Nat.gcdA fa ft)
      obtain ⟨γ₂, hγ₂⟩ := SignedChain.zmul_closed hγ_tl (Nat.gcdB fa ft)
      refine ⟨γ₁ ++ γ₂, ?_⟩
      have hcomb := hγ₁.append hγ₂
      have hwt : Nat.gcdA fa ft * ((fa : ℤ) * (L : ℤ)) + Nat.gcdB fa ft * ((ft : ℤ) * (L : ℤ)) =
          ((Nat.gcd fa ft : ℕ) : ℤ) * (L : ℤ) := by
        rw [hbez]; ring
      simpa [List.foldr_cons, fa, ft, hwt] using hcomb
  obtain ⟨γ, hγ⟩ := hfold arcs harcs
  change SignedChain L hL (fun u len => (u, len) ∈ 𝒜) r r γ (((compWindingGcd hL arcs r : ℕ) : ℤ) * (L : ℤ)) at hγ
  rw [hgcd1] at hγ
  exact ⟨r, γ, by simpa using hγ⟩

/-- When `hasUnitWindingBool hL arcs = false`, extract explicit component representatives `rep`,
potentials `pot`, and component winding GCDs `compD` (`∀ u, compD u = 0 ∨ 2 ≤ compD u`) such that
every arc `(u, len)` in `arcs` stays inside one component and satisfies
`compD u * L ∣ pot u + len - pot (u + len)`! -/
theorem component_gauge_of_bool_false {L : ℕ} (hL : 1 ≤ L) {𝒜 : Finset (Fin L × ℕ)}
    {arcs : List (Fin L × ℕ)} (harcs : ∀ a, a ∈ arcs ↔ a ∈ 𝒜)
    (hfalse : hasUnitWindingBool hL arcs = false) :
    ∃ (rep : Fin L → Fin L) (pot : Fin L → ℤ) (compD : Fin L → ℕ),
      (∀ r, compD r = 0 ∨ 2 ≤ compD r) ∧
      (∀ a ∈ 𝒜, 1 ≤ a.2 →
        rep a.1 = rep (advFin hL a.1 a.2) ∧
        ((compD (rep a.1) : ℤ) * (L : ℤ) ∣ pot a.1 + (a.2 : ℤ) - pot (advFin hL a.1 a.2))) := by
  have hne1 : ∀ r : Fin L, compWindingGcd hL arcs r ≠ 1 := by
    intro r h1
    have ht : hasUnitWindingBool hL arcs = true := by
      simp only [hasUnitWindingBool, List.any_eq_true, beq_iff_eq]
      exact ⟨r, List.mem_finRange r, h1⟩
    rw [hfalse] at ht; exact Bool.false_ne_true ht
  have hself_some : ∀ u : Fin L, (treePot hL arcs u u).isSome = true := by
    intro u
    have h0 : treePotStep hL arcs u 0 u = some 0 := by simp [treePotStep]
    rw [treePot, treePotStep_mono_le hL arcs u (Nat.zero_le L) h0]; rfl
  -- Canonical representative `rep u`: minimum `r : Fin L` with `(treePot r u).isSome = true`!
  let reachSet : Fin L → Finset (Fin L) := fun u =>
    Finset.univ.filter (fun r => (treePot hL arcs r u).isSome = true)
  have hreach_ne : ∀ u : Fin L, (reachSet u).Nonempty := fun u =>
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hself_some u⟩⟩
  let rep : Fin L → Fin L := fun u => (reachSet u).min' (hreach_ne u)
  have hrep_some : ∀ u : Fin L, (treePot hL arcs (rep u) u).isSome = true := fun u =>
    (Finset.mem_filter.mp (Finset.min'_mem (reachSet u) (hreach_ne u))).2
  let pot : Fin L → ℤ := fun u => (treePot hL arcs (rep u) u).getD 0
  let compD : Fin L → ℕ := fun r => compWindingGcd hL arcs r
  refine ⟨rep, pot, compD, ?_, ?_⟩
  · intro r
    have h1 := hne1 r
    change compWindingGcd hL arcs r = 0 ∨ 2 ≤ compWindingGcd hL arcs r
    omega
  · intro a ha hpos
    have ha_l : a ∈ arcs := (harcs a).mpr ha
    have hreach_eq : reachSet a.1 = reachSet (advFin hL a.1 a.2) := by
      ext r; simp only [reachSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [treePot_edge_iff hL arcs r ha_l hpos]
    have hrep_eq : rep a.1 = rep (advFin hL a.1 a.2) := by
      dsimp only [rep]; congr 1
    refine ⟨hrep_eq, ?_⟩
    set r₀ := rep a.1
    obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp (hrep_some a.1)
    obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp (hrep_eq ▸ hrep_some (advFin hL a.1 a.2))
    have hpot_u : pot a.1 = pu := by simp [pot, hpu]
    have hpot_v : pot (advFin hL a.1 a.2) = pv := by simp [pot, ← hrep_eq, r₀, hpv]
    rw [hpot_u, hpot_v]
    -- Show `L ∣ pu + a.2 - pv` via `treePotStep_sound` + `SignedChain.mod_eq`, and `compD r₀ ∣ fundWinding`!
    obtain ⟨γu, hγu⟩ := treePotStep_sound hL (fun x hx => (harcs x).mp hx) r₀ L a.1 pu hpu
    obtain ⟨γv, hγv⟩ := treePotStep_sound hL (fun x hx => (harcs x).mp hx) r₀ L (advFin hL a.1 a.2) pv hpv
    have hstep : SignedChain L hL (fun u len => (u, len) ∈ 𝒜) a.1 (advFin hL a.1 a.2)
        [(true, a.1, a.2)] (a.2 : ℤ) := by
      have h0 := SignedChain.cons (hL := hL) (K := fun u len => (u, len) ∈ 𝒜) (s := (true, a.1, a.2))
        ha hpos (SignedChain.nil (hL := hL) (advFin hL a.1 a.2))
      simpa [stepSrc, stepTgt, stepWt] using h0
    have hcyc := (hγu.append hstep).append hγv.reverse
    have hwt_eq : pu + (a.2 : ℤ) + -pv = pu + (a.2 : ℤ) - pv := by ring
    rw [hwt_eq] at hcyc
    have hdivL : (L : ℤ) ∣ (pu + (a.2 : ℤ) - pv) := by
      refine Int.dvd_of_emod_eq_zero ?_
      have h1 := hcyc.mod_eq
      have h2 : (((r₀.val : ℤ) + (pu + (a.2 : ℤ) - pv)) - (r₀.val : ℤ)) % (L : ℤ) = 0 := by
        rw [Int.sub_emod, h1, sub_self, Int.zero_emod]
      simpa using h2
    have hdvd_fold : ∀ (l : List (Fin L × ℕ)), a ∈ l →
        l.foldr (fun x acc => Nat.gcd (fundWinding hL arcs r₀ x) acc) 0 ∣ fundWinding hL arcs r₀ a := by
      intro l hal
      induction l with
      | nil => cases hal
      | cons x tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hal with rfl | htl
        · exact Nat.gcd_dvd_left _ _
        · exact (Nat.gcd_dvd_right _ _).trans (ih htl)
    have hdvd_nat : compD r₀ ∣ ((pu + (a.2 : ℤ) - pv) / (L : ℤ)).natAbs := by
      have h1 := hdvd_fold arcs ha_l
      have hfw : fundWinding hL arcs r₀ a = ((pu + (a.2 : ℤ) - pv) / (L : ℤ)).natAbs := by
        have hpu' : treePot hL arcs r₀ a.1 = some pu := hpu
        dsimp only [fundWinding]
        simp only [hpos, ↓reduceIte, hpu', hpv]
      rwa [hfw] at h1
    have hdvd_int : (compD r₀ : ℤ) ∣ (pu + (a.2 : ℤ) - pv) / (L : ℤ) :=
      Int.natCast_dvd.mpr hdvd_nat
    obtain ⟨k, hk⟩ := hdvd_int
    refine ⟨k, ?_⟩
    have hmul := Int.ediv_mul_cancel hdivL
    rw [hk] at hmul
    linarith

end SpanningForest

/-! ### Part 3: Universal Real Orthogonal `SO(2^k)` Counterexample Engine (ZERO `Complex.isAlgClosed`!) -/

section RealOrthogonalTwin

/-- `2×2` real rotation matrix `R(θ)`. -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

lemma rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

lemma rot2_add (a b : ℝ) : rot2 (a + b) = rot2 a * rot2 b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma rot2_add_int_two_pi (a : ℝ) (k : ℤ) : rot2 (a + (k : ℝ) * (2 * Real.pi)) = rot2 a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma rot2_trace (a : ℝ) : (rot2 a).trace = 2 * Real.cos a := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, rot2]; ring

/-- XOR parity of a `Bool` vector `b : Fin m → Bool`. -/
def bitParity {m : ℕ} (b : Fin m → Bool) : Bool :=
  (List.finRange m).foldr (fun j acc => xor (b j) acc) false

lemma bitParity_update_not {m : ℕ} (b : Fin m → Bool) (j : Fin m) :
    bitParity (Function.update b j (!b j)) = !bitParity b := by
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      l.foldr (fun i acc => xor (Function.update b j (!b j) i) acc) false =
      if j ∈ l then !(l.foldr (fun i acc => xor (b i) acc) false)
      else l.foldr (fun i acc => xor (b i) acc) false := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x tl ih =>
      obtain ⟨hxNot, hnd_tl⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, List.mem_cons]
      rw [ih hnd_tl]
      by_cases hxj : x = j
      · subst hxj
        simp only [Function.update_self, hxNot, ↓reduceIte, true_or]
        cases b x <;> cases (tl.foldr (fun i acc => xor (b i) acc) false) <;> rfl
      · have hne : j ≠ x := fun h => hxj h.symm
        simp only [Function.update_of_ne hxj, hne, false_or]
        split_ifs
        · cases b x <;> cases (tl.foldr (fun i acc => xor (b i) acc) false) <;> rfl
        · rfl
  have := hfold (List.finRange m) (List.nodup_finRange m)
  simpa [bitParity, List.mem_finRange] using this

/-- Even/odd half of `{0,1}^m` (size `2^{m-1}` when `m ≥ 1`). -/
abbrev HalfCube (m : ℕ) (p : Bool) := { b : Fin m → Bool // bitParity b = p }

/-- Flip bit `j` gives an involution bijection `HalfCube m false ≃ HalfCube m true`! -/
def flipHalf {m : ℕ} (j : Fin m) : HalfCube m false ≃ HalfCube m true where
  toFun b := ⟨Function.update b.1 j (!b.1 j), by rw [bitParity_update_not, b.2]; rfl⟩
  invFun b := ⟨Function.update b.1 j (!b.1 j), by rw [bitParity_update_not, b.2]; rfl⟩
  left_inv b := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]
  right_inv b := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij]

/-- Key complex product identity:
`∑_{b : Fin m → Bool} (-1)^{|b|} * exp(i * (φ₀ + ∑_{b_j} 2π/d_j)) = ∏_j (2 sin(π / d_j))`! -/
private lemma complex_parity_sum_eq_prod {m : ℕ} (ds : Fin m → ℕ) :
    (∑ b : Fin m → Bool,
      (if bitParity b then (-1 : ℂ) else (1 : ℂ)) *
        Complex.exp (Complex.I * ((∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
          ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 : ℝ) : ℂ))) =
    ∏ j : Fin m, ((2 * Real.sin (Real.pi / (ds j : ℝ)) : ℝ) : ℂ) := by
  -- Express each summand as `∏ j : Fin m, factor j (b j)` and use `Fintype.prod_sum`!
  let factor : Fin m → Bool → ℂ := fun j bj =>
    (if bj then (-1 : ℂ) else (1 : ℂ)) *
      Complex.exp (Complex.I * (((Real.pi / 2 - Real.pi / (ds j : ℝ)) +
        (if bj then 2 * Real.pi / (ds j : ℝ) else 0) : ℝ) : ℂ))
  have hprod_term : ∀ b : Fin m → Bool,
      (if bitParity b then (-1 : ℂ) else (1 : ℂ)) *
        Complex.exp (Complex.I * ((∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
          ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 : ℝ) : ℂ)) =
      ∏ j : Fin m, factor j (b j) := by
    intro b
    have hsign : (if bitParity b then (-1 : ℂ) else (1 : ℂ)) =
        ∏ j : Fin m, (if b j then (-1 : ℂ) else (1 : ℂ)) := by
      have hfold : ∀ (l : List (Fin m)), l.Nodup →
          (if l.foldr (fun j acc => xor (b j) acc) false then (-1 : ℂ) else (1 : ℂ)) =
          (l.map (fun j => if b j then (-1 : ℂ) else (1 : ℂ))).prod := by
        intro l hnd
        induction l with
        | nil => simp
        | cons x tl ih =>
          obtain ⟨_, hnd_tl⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons, List.map_cons, List.prod_cons, ← ih hnd_tl]
          have hxor : ∀ (p q : Bool), (if xor p q then (-1 : ℂ) else (1 : ℂ)) =
              (if p then (-1 : ℂ) else (1 : ℂ)) * (if q then (-1 : ℂ) else (1 : ℂ)) := by
            intro p q; cases p <;> cases q <;> norm_num
          exact hxor (b x) _
      have h1 := hfold (List.finRange m) (List.nodup_finRange m)
      have h2 : ((List.finRange m).map (fun j => if b j then (-1 : ℂ) else (1 : ℂ))).prod =
          ∏ j : Fin m, (if b j then (-1 : ℂ) else (1 : ℂ)) := by
        rw [← Fin.prod_univ_def]
      exact h1.trans h2
    rw [Finset.prod_mul_distrib, ← hsign, ← Complex.exp_sum]
    congr 2
    rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
    push_cast
    rfl
  simp_rw [hprod_term]
  rw [← Fintype.prod_sum factor]
  apply Finset.prod_congr rfl; intro j _
  rw [Fintype.sum_bool]
  dsimp only [factor]
  -- Simplify `(-1) * exp(i(π/2 + θ)) + (1) * exp(i(π/2 - θ)) = 2 sin θ` where `θ = π / ds j`!
  set θ : ℝ := Real.pi / (ds j : ℝ)
  have h1 : (Real.pi / 2 - θ + 2 * Real.pi / (ds j : ℝ)) = Real.pi / 2 + θ := by
    dsimp only [θ]; ring
  have h2 : (Real.pi / 2 - θ + 0) = Real.pi / 2 - θ := by ring
  simp only [↓reduceIte, Bool.false_eq_true, h1, h2, one_mul, neg_one_mul]
  simp_rw [mul_comm Complex.I]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add, Real.sin_add,
    Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- **Real Orthogonal Multi-Component Cycle Twin (`exists_real_cycle_twin_of_gauge`):**
Given `L ≥ 1`, `𝒜`, and a component-wise gauge `(rep, pot, compD)` with every `compD r = 0 ∨ ≥ 2`
and `compD (rep u) * L ∣ pot u + len - pot (u + len)` for all `(u, len) ∈ 𝒜`, there exist a single
finite index type `ι` (`[Fintype ι] [DecidableEq ι] [Nonempty ι]`) and TWO `L`-cycle matrix tuples
`M₁, M₂ : Fin L → Matrix ι ι ℝ` that agree on EVERY `(u, len) ∈ 𝒜` (with `1 ≤ len`), yet satisfy
`(cycleWalkProd M₁ 0 L).trace ≠ (cycleWalkProd M₂ 0 L).trace`! -/
theorem exists_real_cycle_twin_of_gauge {L : ℕ} (hL : 1 ≤ L) {𝒜 : Finset (Fin L × ℕ)}
    (rep : Fin L → Fin L) (pot : Fin L → ℤ) (compD : Fin L → ℕ)
    (hD : ∀ r, compD r = 0 ∨ 2 ≤ compD r)
    (hgauge : ∀ a ∈ 𝒜, 1 ≤ a.2 →
      rep a.1 = rep (advFin hL a.1 a.2) ∧
      ((compD (rep a.1) : ℤ) * (L : ℤ) ∣ pot a.1 + (a.2 : ℤ) - pot (advFin hL a.1 a.2))) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (M₁ M₂ : Fin L → Matrix ι ι ℝ),
      (∀ a ∈ 𝒜, 1 ≤ a.2 →
        cycleWalkProd hL (D := fun _ => ι) M₁ a.1 a.2 =
        cycleWalkProd hL (D := fun _ => ι) M₂ a.1 a.2) ∧
      (cycleWalkProd hL (D := fun _ => ι) M₁ ⟨0, by omega⟩ L).trace ≠
      (cycleWalkProd hL (D := fun _ => ι) M₂ ⟨0, by omega⟩ L).trace := by
  -- Helper: evaluate `cycleWalkProd` on a constant type `ι`!
  have hwalk_const : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (M : Fin L → Matrix ι ι ℝ)
      (u : Fin L) (steps : ℕ),
      cycleWalkProd hL (D := fun _ => ι) M u steps =
        (List.range steps).foldl (fun acc k => acc * M (advFin hL u k)) 1 := by
    intro ι _ _ M u steps
    induction steps with
    | zero =>
      ext r c; simp [cycleWalkProd, Matrix.one_apply]
    | succ steps ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      ext r c
      simp only [cycleWalkProd, Matrix.of_apply, cast_eq, advFin]
  -- Case split: are all `compD (rep u) = 0`, or is there at least one `compD (rep u) ≥ 2`?
  by_cases hall0 : ∀ r : Fin L, compD r = 0
  · -- Case 0: 1×1 real scaling twin (`ι = Unit`, `M₁ = 1`, `M₂ u = 2^{pot u + 1 - pot (u+1)}`)!
    refine ⟨Unit, inferInstance, inferInstance, inferInstance,
      fun _ => (1 : Matrix Unit Unit ℝ),
      fun u => Matrix.of fun _ _ => (2 : ℝ) ^ (pot u + 1 - pot (advFin hL u 1)), ?_, ?_⟩
    · -- Evaluate `cycleWalkProd` on `M₁` and `M₂` by telescoping!
      have hM1 : ∀ (u : Fin L) (steps : ℕ),
          cycleWalkProd hL (D := fun _ => Unit) (fun _ => (1 : Matrix Unit Unit ℝ)) u steps = 1 := by
        intro u steps; rw [hwalk_const]
        induction steps with
        | zero => simp
        | succ steps ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, mul_one]
      have hM2 : ∀ (u : Fin L) (steps : ℕ),
          cycleWalkProd hL (D := fun _ => Unit)
            (fun r => Matrix.of fun _ _ => (2 : ℝ) ^ (pot r + 1 - pot (advFin hL r 1))) u steps =
          Matrix.of fun _ _ => (2 : ℝ) ^ (pot u + (steps : ℤ) - pot (advFin hL u steps)) := by
        intro u steps; rw [hwalk_const]
        induction steps with
        | zero =>
          ext r c; simp [advFin_zero]
        | succ steps ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
          ext r c
          simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, advFin_add]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1; push_cast; ring
      intro a ha hpos
      rw [hM1, hM2]
      obtain ⟨_, hdvd⟩ := hgauge a ha hpos
      rw [hall0 (rep a.1)] at hdvd
      simp only [Nat.cast_zero, zero_mul, zero_dvd_iff] at hdvd
      ext r c; simp [hdvd]
    · -- Trace comparison: `1 ≠ 2^L`!
      have hM1 : cycleWalkProd hL (D := fun _ => Unit) (fun _ => (1 : Matrix Unit Unit ℝ)) ⟨0, by omega⟩ L = 1 := by
        rw [hwalk_const]
        have : ∀ k, (List.range k).foldl (fun acc _ => acc * (1 : Matrix Unit Unit ℝ)) 1 = 1 := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, mul_one]
        exact this L
      have hM2 : cycleWalkProd hL (D := fun _ => Unit)
          (fun r => Matrix.of fun _ _ => (2 : ℝ) ^ (pot r + 1 - pot (advFin hL r 1))) ⟨0, by omega⟩ L =
          Matrix.of fun _ _ => (2 : ℝ) ^ (L : ℤ) := by
        have hgen : ∀ (u : Fin L) (steps : ℕ),
            cycleWalkProd hL (D := fun _ => Unit)
              (fun r => Matrix.of fun _ _ => (2 : ℝ) ^ (pot r + 1 - pot (advFin hL r 1))) u steps =
            Matrix.of fun _ _ => (2 : ℝ) ^ (pot u + (steps : ℤ) - pot (advFin hL u steps)) := by
          intro u steps; rw [hwalk_const]
          induction steps with
          | zero => ext r c; simp [advFin_zero]
          | succ steps ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
            ext r c; simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, advFin_add]
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
        rw [hgen, advFin_self]
        ext r c; simp
      rw [hM1, hM2]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_unique, Matrix.one_apply_eq, Matrix.of_apply]
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (L : ℤ) := by
        rw [zpow_natCast]
        exact one_lt_pow₀ (by norm_num) (by omega)
      linarith
  · -- Case 1: At least one `r` has `compD r ≥ 2`! Use our `SO(2^m)` real orthogonal twin!
    push Not at hall0
    obtain ⟨r_pos, hr_pos⟩ := hall0
    -- Index the positive `compD` values by `Fin m` (`m ≥ 1`)!
    let posFinset : Finset (Fin L) := Finset.univ.filter (fun r => 2 ≤ compD r)
    have hpos_ne : posFinset.Nonempty := by
      refine ⟨r_pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases hD r_pos with h0 | h2
      · exact absurd h0 hr_pos
      · exact h2
    let ePos : Fin (Fintype.card posFinset) ≃ posFinset := (Fintype.equivFin posFinset).symm
    let m : ℕ := Fintype.card posFinset
    have hm_pos : 0 < m := Fintype.card_pos_iff.mpr hpos_ne.coe_sort
    let ds : Fin m → ℕ := fun j => compD (ePos j).1
    have hds_ge2 : ∀ j : Fin m, 2 ≤ ds j := fun j => (Finset.mem_filter.mp (ePos j).2).2
    let phi0 : ℝ := ∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ))
    let ang : (Fin m → Bool) → ℝ := fun b =>
      phi0 / (L : ℝ) + ∑ j : Fin m, if b j then 2 * Real.pi / ((ds j : ℝ) * (L : ℝ)) else 0
    -- Block-diagonal real orthogonal matrix `X p t` for `p : Bool`, `t : ℤ`!
    let X : ∀ (p : Bool), ℤ → Matrix (HalfCube m p × Fin 2) (HalfCube m p × Fin 2) ℝ := fun p t =>
      Matrix.of fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ => if b₁ = b₂ then rot2 ((t : ℝ) * ang b₁.1) i₁ i₂ else 0
    have hX_zero : ∀ p, X p 0 = 1 := by
      intro p; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      by_cases hb : b₁ = b₂
      · subst hb; simp [X, rot2_zero, Matrix.one_apply]
      · simp [X, hb]
    have hX_add : ∀ p (t₁ t₂ : ℤ), X p (t₁ + t₂) = X p t₁ * X p t₂ := by
      intro p t₁ t₂; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, X, Matrix.of_apply]
      rw [Finset.sum_eq_single b₁]
      · by_cases hb : b₁ = b₂
        · subst hb
          simp only [↓reduceIte]
          have hmul : (rot2 ((t₁ : ℝ) * ang b₁.1) * rot2 ((t₂ : ℝ) * ang b₁.1)) i₁ i₂ =
              rot2 (((t₁ + t₂ : ℤ) : ℝ) * ang b₁.1) i₁ i₂ := by
            rw [← rot2_add]; congr 1; push_cast; ring
          simpa [Matrix.mul_apply] using hmul.symm
        · simp [hb]
      · intro b' _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    -- Permutation matrix `Q j : HalfCube m false × Fin 2 → HalfCube m true × Fin 2` and transpose `QT j`!
    let Q : Fin m → Matrix (HalfCube m false × Fin 2) (HalfCube m true × Fin 2) ℝ := fun j =>
      Matrix.of fun ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ => if flipHalf j b₁ = b₂ ∧ i₁ = i₂ then 1 else 0
    let QT : Fin m → Matrix (HalfCube m true × Fin 2) (HalfCube m false × Fin 2) ℝ := fun j =>
      Matrix.of fun ⟨b₂, i₂⟩ ⟨b₁, i₁⟩ => if flipHalf j b₁ = b₂ ∧ i₁ = i₂ then 1 else 0
    have hQTQ : ∀ j : Fin m, QT j * Q j = 1 := by
      intro j; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, QT, Q, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single ((flipHalf j).symm b₁)]
      · rw [Finset.sum_eq_single i₁]
        · simp only [Equiv.apply_symm_apply, and_self, ↓reduceIte, one_mul, Prod.mk.injEq]
        · intro i' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro b' _ hne
        apply Finset.sum_eq_zero; intro i' _
        have : flipHalf j b' ≠ b₁ := fun heq => hne (by rw [← heq, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQQT : ∀ j : Fin m, Q j * QT j = 1 := by
      intro j; ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, QT, Q, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (flipHalf j b₁)]
      · rw [Finset.sum_eq_single i₁]
        · simp only [and_self, ↓reduceIte, one_mul, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]
          by_cases h1 : b₁ = b₂ <;> by_cases h2 : i₁ = i₂ <;> simp [h1, h2, eq_comm]
        · intro i' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i₁) h
      · intro b' _ hne
        apply Finset.sum_eq_zero; intro i' _
        simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Key conjugation identity: for any multiple `t = q * (ds j * L)`, `Q j * X true t * QT j = X false t`!
    have hQ_conj : ∀ (j : Fin m) (q : ℤ),
        Q j * X true (q * ((ds j : ℤ) * (L : ℤ))) * QT j = X false (q * ((ds j : ℤ) * (L : ℤ))) := by
      intro j q
      set t : ℤ := q * ((ds j : ℤ) * (L : ℤ))
      ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Q, QT, X, Matrix.of_apply]
      rw [Finset.sum_eq_single (flipHalf j b₂)]
      · rw [Finset.sum_eq_single i₂]
        · simp only [and_self, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (flipHalf j b₁)]
          · rw [Finset.sum_eq_single i₁]
            · simp only [and_self, ↓reduceIte, one_mul, EmbeddingLike.apply_eq_iff_eq]
              by_cases hb : b₁ = b₂
              · subst hb
                simp only [↓reduceIte]
                -- Show `(t : ℝ) * ang (flipHalf j b₁).1 = (t : ℝ) * ang b₁.1 ± q * 2π`!
                have hdiff_ang : ang (flipHalf j b₁).1 - ang b₁.1 =
                    (if b₁.1 j then -1 else 1 : ℝ) * (2 * Real.pi / ((ds j : ℝ) * (L : ℝ))) := by
                  dsimp only [ang, flipHalf]
                  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
                  rw [Finset.sum_eq_single j]
                  · cases hbj : b₁.1 j <;> simp [hbj]
                  · intro j' _ hne; simp [Function.update_of_ne hne]
                  · intro h; exact absurd (Finset.mem_univ j) h
                have hds_ne : (ds j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hds_ge2 j; omega)
                have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                have hmul_diff : (t : ℝ) * ang (flipHalf j b₁).1 =
                    (t : ℝ) * ang b₁.1 +
                      ((if b₁.1 j then -q else q : ℤ) : ℝ) * (2 * Real.pi) := by
                  have h1 : (t : ℝ) * (ang (flipHalf j b₁).1 - ang b₁.1) =
                      ((if b₁.1 j then -q else q : ℤ) : ℝ) * (2 * Real.pi) := by
                    rw [hdiff_ang]
                    dsimp only [t]
                    cases hbj : b₁.1 j
                    · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp [hds_ne, hL_ne]
                    · simp only [↓reduceIte]; push_cast; field_simp [hds_ne, hL_ne]
                  linarith
                rw [hmul_diff, rot2_add_int_two_pi]
              · simp [hb]
            · intro i' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ i₁) h
          · intro b' _ hne
            apply Finset.sum_eq_zero; intro i' _
            simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ i₂) h
      · intro b' _ hne
        apply Finset.sum_eq_zero; intro i' _
        simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Assign each vertex `u : Fin L` an index `jOf u : Fin m` (depending ONLY on `rep u`!)
    let jOf : Fin L → Fin m := fun u =>
      if h : rep u ∈ posFinset then ePos.symm ⟨rep u, h⟩ else ⟨0, hm_pos⟩
    have hjOf_rep : ∀ u v : Fin L, rep u = rep v → jOf u = jOf v := by
      intro u v huv; simp [jOf, huv]
    -- Nonemptiness of `HalfCube m false × Fin 2` (`fun _ => false` has parity `false`!)
    have hpar_false : bitParity (fun _ : Fin m => false) = false := by
      have hfold : ∀ (l : List (Fin m)), l.foldr (fun _ acc => xor false acc) false = false := fun l => by
        induction l with
        | nil => rfl
        | cons _ tl _ => simp
      exact hfold (List.finRange m)
    have : Nonempty (HalfCube m false × Fin 2) := ⟨(⟨fun _ => false, hpar_false⟩, 0)⟩
    let M₁ : Fin L → Matrix (HalfCube m false × Fin 2) (HalfCube m false × Fin 2) ℝ :=
      fun u => X false (pot u + 1 - pot (advFin hL u 1))
    let M₂ : Fin L → Matrix (HalfCube m false × Fin 2) (HalfCube m false × Fin 2) ℝ :=
      fun u => Q (jOf u) * X true (pot u + 1 - pot (advFin hL u 1)) * QT (jOf (advFin hL u 1))
    -- Telescoping walk formulas for `M₁` and `M₂`!
    have hM1_walk : ∀ (u : Fin L) (steps : ℕ),
        cycleWalkProd hL (D := fun _ => HalfCube m false × Fin 2) M₁ u steps =
        X false (pot u + (steps : ℤ) - pot (advFin hL u steps)) := by
      intro u steps; rw [hwalk_const]
      induction steps with
      | zero => simp [advFin_zero, hX_zero]
      | succ steps ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [M₁]
        rw [← hX_add, advFin_add]
        congr 1; push_cast; ring
    have hM2_walk : ∀ (u : Fin L) (steps : ℕ),
        cycleWalkProd hL (D := fun _ => HalfCube m false × Fin 2) M₂ u steps =
        Q (jOf u) * X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) * QT (jOf (advFin hL u steps)) := by
      intro u steps; rw [hwalk_const]
      induction steps with
      | zero => simp [advFin_zero, hX_zero, hQQT]
      | succ steps ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
        dsimp only [M₂]
        rw [advFin_add]
        calc (Q (jOf u) * X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) *
                QT (jOf (advFin hL u steps))) *
              (Q (jOf (advFin hL u steps)) *
                X true (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) *
                QT (jOf (advFin hL u (steps + 1))))
            = Q (jOf u) * X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) *
                (QT (jOf (advFin hL u steps)) * Q (jOf (advFin hL u steps))) *
                X true (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) *
                QT (jOf (advFin hL u (steps + 1))) := by simp only [Matrix.mul_assoc]
          _ = Q (jOf u) * (X true (pot u + (steps : ℤ) - pot (advFin hL u steps)) *
                X true (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1)))) *
                QT (jOf (advFin hL u (steps + 1))) := by
              rw [hQTQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q (jOf u) * X true (pot u + ((steps + 1 : ℕ) : ℤ) - pot (advFin hL u (steps + 1))) *
                QT (jOf (advFin hL u (steps + 1))) := by
              have hexp : pot u + (steps : ℤ) - pot (advFin hL u steps) +
                  (pot (advFin hL u steps) + 1 - pot (advFin hL u (steps + 1))) =
                  pot u + ((steps + 1 : ℕ) : ℤ) - pot (advFin hL u (steps + 1)) := by push_cast; ring
              rw [← hX_add, hexp]
    refine ⟨HalfCube m false × Fin 2, inferInstance, inferInstance, inferInstance, M₁, M₂, ?_, ?_⟩
    · -- Agreement on every `(u, len) ∈ 𝒜`!
      intro a ha hpos
      rw [hM1_walk, hM2_walk]
      obtain ⟨hrep_eq, hdvd⟩ := hgauge a ha hpos
      rw [← hjOf_rep _ _ hrep_eq]
      by_cases hmem : rep a.1 ∈ posFinset
      · have hj_eq : ds (jOf a.1) = compD (rep a.1) := by
          simp [ds, jOf, hmem]
        rw [← hj_eq] at hdvd
        obtain ⟨q, hq⟩ := hdvd
        have hq' : pot a.1 + (a.2 : ℤ) - pot (advFin hL a.1 a.2) = q * ((ds (jOf a.1) : ℤ) * (L : ℤ)) := by
          linarith
        rw [hq', hQ_conj]
      · have h0 : compD (rep a.1) = 0 := by
          rcases hD (rep a.1) with h0 | h2
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (rep a.1), h2⟩) hmem
        rw [h0] at hdvd
        simp only [Nat.cast_zero, zero_mul, zero_dvd_iff] at hdvd
        rw [hdvd, hX_zero, hX_zero, Matrix.mul_one, hQQT]
    · -- Strict trace separation: `Tr(X false L) - Tr(X true L) = 2 * ∏ (2 sin(π / ds j)) > 0`!
      rw [hM1_walk, hM2_walk, advFin_self]
      have hsubL : pot ⟨0, by omega⟩ + (L : ℤ) - pot ⟨0, by omega⟩ = (L : ℤ) := by ring
      rw [hsubL]
      have htr2 : (Q (jOf ⟨0, by omega⟩) * X true (L : ℤ) * QT (jOf ⟨0, by omega⟩)).trace =
          (X true (L : ℤ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
      rw [htr2]
      have htr_X : ∀ p : Bool, (X p (L : ℤ)).trace =
          ∑ b : HalfCube m p, 2 * Real.cos ((L : ℝ) * ang b.1) := by
        intro p
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, X, Matrix.of_apply, ↓reduceIte]
        apply Finset.sum_congr rfl; intro b _
        simpa [Matrix.trace, Matrix.diag] using rot2_trace ((L : ℝ) * ang b.1)
      rw [htr_X false, htr_X true]
      -- Combine the two halves into a single signed sum over `Fin m → Bool`!
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hLang : ∀ b : Fin m → Bool, (L : ℝ) * ang b =
          ∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
          ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 := by
        intro b
        dsimp only [ang, phi0]
        rw [mul_add, mul_div_cancel₀ _ hL_ne, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro j _
        split_ifs <;> [field_simp [hL_ne]; simp]
      have hcomb :
          (∑ b : HalfCube m false, 2 * Real.cos ((L : ℝ) * ang b.1)) -
          (∑ b : HalfCube m true, 2 * Real.cos ((L : ℝ) * ang b.1)) =
          2 * ∑ b : Fin m → Bool, (if bitParity b then (-1 : ℝ) else (1 : ℝ)) * Real.cos ((L : ℝ) * ang b) := by
        let f : (Fin m → Bool) → ℝ := fun b => 2 * Real.cos ((L : ℝ) * ang b)
        have hF : (∑ b : HalfCube m false, f b.1) =
            ∑ b : Fin m → Bool, if bitParity b = false then f b else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (b : HalfCube m false) _ => b.1)
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        have hT : (∑ b : HalfCube m true, f b.1) =
            ∑ b : Fin m → Bool, if bitParity b = true then f b else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun (b : HalfCube m true) _ => b.1)
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        change (∑ b : HalfCube m false, f b.1) - (∑ b : HalfCube m true, f b.1) = _
        rw [hF, hT, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        cases bitParity b <;> simp [f] <;> ring
      have hre : (∑ b : Fin m → Bool, (if bitParity b then (-1 : ℝ) else (1 : ℝ)) * Real.cos ((L : ℝ) * ang b)) =
          ∏ j : Fin m, (2 * Real.sin (Real.pi / (ds j : ℝ))) := by
        have hC := congrArg Complex.re (complex_parity_sum_eq_prod ds)
        rw [Complex.re_sum] at hC
        have hlhs : (∑ b : Fin m → Bool,
            ((if bitParity b then (-1 : ℂ) else (1 : ℂ)) *
              Complex.exp (Complex.I * ((∑ j : Fin m, (Real.pi / 2 - Real.pi / (ds j : ℝ)) +
                ∑ j : Fin m, if b j then 2 * Real.pi / (ds j : ℝ) else 0 : ℝ) : ℂ))).re) =
            ∑ b : Fin m → Bool, (if bitParity b then (-1 : ℝ) else (1 : ℝ)) * Real.cos ((L : ℝ) * ang b) := by
          apply Finset.sum_congr rfl; intro b _
          rw [← hLang b, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          cases bitParity b <;>
            simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, neg_one_mul, Complex.neg_re,
              Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
        have hrhs : (∏ j : Fin m, ((2 * Real.sin (Real.pi / (ds j : ℝ)) : ℝ) : ℂ)).re =
            ∏ j : Fin m, (2 * Real.sin (Real.pi / (ds j : ℝ))) := by
          rw [← Complex.ofReal_prod, Complex.ofReal_re]
        rw [hlhs, hrhs] at hC; exact hC
      have hpos_prod : 0 < ∏ j : Fin m, (2 * Real.sin (Real.pi / (ds j : ℝ))) := by
        apply Finset.prod_pos; intro j _
        have hd2 : (2 : ℝ) ≤ (ds j : ℝ) := by exact_mod_cast hds_ge2 j
        have hlt1 : 0 < Real.pi / (ds j : ℝ) := div_pos Real.pi_pos (by linarith)
        have hlt2 : Real.pi / (ds j : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
        exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hlt1 hlt2)
      intro heq
      have h0 : (∑ b : HalfCube m false, 2 * Real.cos ((L : ℝ) * ang b.1)) -
          (∑ b : HalfCube m true, 2 * Real.cos ((L : ℝ) * ang b.1)) = 0 := sub_eq_zero.mpr heq
      rw [hcomb, hre] at h0
      linarith

end RealOrthogonalTwin

/-! ### Part 4: Complete Exact Characterization & Poly-Time Decidability of Single-Walk `QuiverTraceID` -/

section GeneralQuiverTraceID

/-- A finite directed multigraph (quiver). -/
structure FinQuiver where
  V : Type
  E : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finE : Fintype E]
  [decE : DecidableEq E]
  src : E → V
  tgt : E → V

attribute [instance] FinQuiver.finV FinQuiver.decV FinQuiver.finE FinQuiver.decE

/-- A directed walk `w : List Q.E` from `u` to `v` in `Q`. -/
def IsWalk (Q : FinQuiver) : Q.V → Q.V → List Q.E → Prop
  | u, v, [] => u = v
  | u, v, e :: rest => Q.src e = u ∧ IsWalk Q (Q.tgt e) v rest

lemma IsWalk.append {Q : FinQuiver} {u v w : Q.V} {p q : List Q.E}
    (hp : IsWalk Q u v p) (hq : IsWalk Q v w q) : IsWalk Q u w (p ++ q) := by
  induction p generalizing u with
  | nil => subst hp; exact hq
  | cons e rest ih => exact ⟨hp.1, ih hp.2⟩

/-- Representation of quiver `Q` over finite vertex dimensions `D : Q.V → Type`. -/
abbrev QuiverRep (Q : FinQuiver) (D : Q.V → Type) :=
  ∀ e : Q.E, Matrix (D (Q.src e)) (D (Q.tgt e)) ℝ

/-- Matrix product along a valid walk `w` from `u` to `v`. -/
noncomputable def walkMat {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) : ∀ {u v : Q.V} (w : List Q.E), IsWalk Q u v w → Matrix (D u) (D v) ℝ
  | _, _, [], h => by subst h; exact 1
  | u, v, e :: rest, h =>
    have hsrc : Q.src e = u := h.1
    (hsrc ▸ M e) * walkMat M rest h.2

lemma walkMat_append {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) {u v w : Q.V} {p q : List Q.E}
    (hp : IsWalk Q u v p) (hq : IsWalk Q v w q) :
    walkMat M (p ++ q) (hp.append hq) = walkMat M p hp * walkMat M q hq := by
  induction p generalizing u with
  | nil =>
    cases hp; simp [walkMat]
  | cons e rest ih =>
    simp only [List.cons_append, walkMat, Matrix.mul_assoc]
    rw [ih hp.2]

lemma walkMat_congr {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) {u v : Q.V} {p q : List Q.E}
    (hp : IsWalk Q u v p) (hq : IsWalk Q u v q) (h : p = q) :
    walkMat M p hp = walkMat M q hq := by
  subst h; rfl

/-- Single-walk `QuiverTraceID`: for a closed walk `T` at `v₀` and a finite set of walks `𝒲`
(each bundled with its endpoints and `IsWalk` proof), `Tr(walkMat M T)` is uniquely determined
across ALL finite vertex dimensions `D : Q.V → Type` (over `ℝ`)! -/
def QuiverTraceID (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E) (hT : IsWalk Q v₀ v₀ T)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })) : Prop :=
  ∀ (D : Q.V → Type) [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)] [∀ v, Nonempty (D v)]
    (M₁ M₂ : QuiverRep Q D),
    (∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2) →
    (walkMat M₁ T hT).trace = (walkMat M₂ T hT).trace

/-- 3-rule monomial `QuiverTNGenInv` walk-knowledge closure on an arbitrary quiver `Q`! -/
inductive QuiverMonomialKnown (Q : FinQuiver)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })) :
    ∀ (u v : Q.V) (w : List Q.E), IsWalk Q u v w → Prop
  | base {u v : Q.V} {w : List Q.E} {hw : IsWalk Q u v w} :
      (⟨u, v, ⟨w, hw⟩⟩ : Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w }) ∈ 𝒲 →
      QuiverMonomialKnown Q 𝒲 u v w hw
  | concat {u v w : Q.V} {p q : List Q.E} {hp : IsWalk Q u v p} {hq : IsWalk Q v w q} :
      QuiverMonomialKnown Q 𝒲 u v p hp → QuiverMonomialKnown Q 𝒲 v w q hq →
      QuiverMonomialKnown Q 𝒲 u w (p ++ q) (hp.append hq)
  | overlap {u v w z : Q.V} {p ov q : List Q.E}
      {hp : IsWalk Q u v p} {hov : IsWalk Q v w ov} {hq : IsWalk Q w z q} :
      QuiverMonomialKnown Q 𝒲 u w (p ++ ov) (hp.append hov) →
      QuiverMonomialKnown Q 𝒲 v z (ov ++ q) (hov.append hq) →
      QuiverMonomialKnown Q 𝒲 v w ov hov →
      QuiverMonomialKnown Q 𝒲 u z (p ++ (ov ++ q)) (hp.append (hov.append hq))

lemma QuiverMonomialKnown.sound {Q : FinQuiver}
    {𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })}
    {D : Q.V → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    {M₁ M₂ : QuiverRep Q D}
    (heq : ∀ p ∈ 𝒲, walkMat M₁ p.2.2.1 p.2.2.2 = walkMat M₂ p.2.2.1 p.2.2.2)
    {u v : Q.V} {w : List Q.E} {hw : IsWalk Q u v w}
    (h : QuiverMonomialKnown Q 𝒲 u v w hw) :
    walkMat M₁ w hw = walkMat M₂ w hw := by
  induction h with
  | base hmem => exact heq _ hmem
  | @concat u v w p q hp hq _ _ ih₁ ih₂ =>
    rw [walkMat_append M₁ hp hq, walkMat_append M₂ hp hq, ih₁, ih₂]
  | @overlap u v w z p ov q hp hov hq _ _ _ ih₁ ih₂ ihov =>
    obtain ⟨G, hG⟩ := exists_generalized_inverse (walkMat M₁ ov hov)
    have hG2 : walkMat M₂ ov hov * G * walkMat M₂ ov hov = walkMat M₂ ov hov := by
      rwa [← ihov]
    calc walkMat M₁ (p ++ (ov ++ q)) (hp.append (hov.append hq))
        = walkMat M₁ p hp * (walkMat M₁ ov hov * walkMat M₁ q hq) := by
          rw [walkMat_append M₁ hp (hov.append hq), walkMat_append M₁ hov hq]
      _ = walkMat M₁ p hp * ((walkMat M₁ ov hov * G * walkMat M₁ ov hov) * walkMat M₁ q hq) := by
          rw [hG]
      _ = (walkMat M₁ p hp * walkMat M₁ ov hov) * G * (walkMat M₁ ov hov * walkMat M₁ q hq) := by
          simp only [Matrix.mul_assoc]
      _ = walkMat M₁ (p ++ ov) (hp.append hov) * G * walkMat M₁ (ov ++ q) (hov.append hq) := by
          rw [walkMat_append M₁ hp hov, walkMat_append M₁ hov hq]
      _ = walkMat M₂ (p ++ ov) (hp.append hov) * G * walkMat M₂ (ov ++ q) (hov.append hq) := by
          rw [ih₁, ih₂]
      _ = walkMat M₂ p hp * ((walkMat M₂ ov hov * G * walkMat M₂ ov hov) * walkMat M₂ q hq) := by
          rw [walkMat_append M₂ hp hov, walkMat_append M₂ hov hq]; simp only [Matrix.mul_assoc]
      _ = walkMat M₂ p hp * (walkMat M₂ ov hov * walkMat M₂ q hq) := by rw [hG2]
      _ = walkMat M₂ (p ++ (ov ++ q)) (hp.append (hov.append hq)) := by
          rw [walkMat_append M₂ hp (hov.append hq), walkMat_append M₂ hov hq]

/-- Repeat a closed walk `C` `k` times. -/
def repeatWalk {Q : FinQuiver} {u : Q.V} (C : List Q.E) : ℕ → List Q.E
  | 0 => []
  | k + 1 => repeatWalk (Q := Q) (u := u) C k ++ C

lemma repeatWalk_isWalk {Q : FinQuiver} {u : Q.V} {C : List Q.E} (hC : IsWalk Q u u C) (k : ℕ) :
    IsWalk Q u u (repeatWalk (Q := Q) (u := u) C k) := by
  induction k with
  | zero => exact rfl
  | succ k ih => exact ih.append hC

lemma walkMat_repeatWalk {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) {u : Q.V} {C : List Q.E} (hC : IsWalk Q u u C) (k : ℕ) :
    walkMat M (repeatWalk (Q := Q) (u := u) C k) (repeatWalk_isWalk hC k) = (walkMat M C hC) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [repeatWalk, repeatWalk_isWalk]
    rw [walkMat_append M (repeatWalk_isWalk hC k) hC, ih, pow_succ]

/-- 3-rule monomial `QuiverTNGenInv` trace derivability on ANY quiver `Q`:
for some cyclic rotation `T_rot = A ++ B` of `T` (so `T = B₁ ++ A₁` and `T_rot = A₁ ++ B₁`),
either `T_rot` is directly in `QuiverMonomialKnown`, OR `(A ++ B)^k ++ A` and `(A ++ B)^{k+1} ++ A`
are both in `QuiverMonomialKnown`! -/
inductive QuiverTNGenInvDerives (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E) (hT : IsWalk Q v₀ v₀ T)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })) : Prop
  | direct {u : Q.V} {p q : List Q.E} (hp : IsWalk Q v₀ u p) (hq : IsWalk Q u v₀ q) :
      p ++ q = T → QuiverMonomialKnown Q 𝒲 u u (q ++ p) (hq.append hp) →
      QuiverTNGenInvDerives Q v₀ T hT 𝒲
  | nilp {u w : Q.V} {p q A B : List Q.E} (k : ℕ)
      (hp : IsWalk Q v₀ u p) (hq : IsWalk Q u v₀ q)
      (hA : IsWalk Q u w A) (hB : IsWalk Q w u B) :
      p ++ q = T → q ++ p = A ++ B →
      QuiverMonomialKnown Q 𝒲 u w (repeatWalk (Q := Q) (u := u) (A ++ B) k ++ A)
        ((repeatWalk_isWalk (hA.append hB) k).append hA) →
      QuiverMonomialKnown Q 𝒲 u w (repeatWalk (Q := Q) (u := u) (A ++ B) (k + 1) ++ A)
        ((repeatWalk_isWalk (hA.append hB) (k + 1)).append hA) →
      QuiverTNGenInvDerives Q v₀ T hT 𝒲

/-- Soundness of 3-rule monomial `QuiverTNGenInv` on ALL finite quivers! -/
theorem QuiverTNGenInvDerives.sound {Q : FinQuiver} {v₀ : Q.V} {T : List Q.E} {hT : IsWalk Q v₀ v₀ T}
    {𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })}
    (h : QuiverTNGenInvDerives Q v₀ T hT 𝒲) :
    QuiverTraceID Q v₀ T hT 𝒲 := by
  intro D _ _ _ M₁ M₂ heq
  cases h with
  | @direct u p q hp hq hpq hK =>
    have hrot : ∀ M : QuiverRep Q D, (walkMat M T hT).trace = (walkMat M (q ++ p) (hq.append hp)).trace := by
      intro M
      have h1 : walkMat M T hT = walkMat M (p ++ q) (hp.append hq) :=
        walkMat_congr M hT (hp.append hq) hpq.symm
      rw [h1, walkMat_append M hp hq, walkMat_append M hq hp, Matrix.trace_mul_comm]
    rw [hrot M₁, hrot M₂, hK.sound heq]
  | @nilp u w p q A B k hp hq hA hB hpq hAB hK₁ hK₂ =>
    have hrot : ∀ M : QuiverRep Q D, (walkMat M T hT).trace = (walkMat M A hA * walkMat M B hB).trace := by
      intro M
      have h1 : walkMat M T hT = walkMat M (p ++ q) (hp.append hq) :=
        walkMat_congr M hT (hp.append hq) hpq.symm
      have h2 : walkMat M (q ++ p) (hq.append hp) = walkMat M (A ++ B) (hA.append hB) :=
        walkMat_congr M (hq.append hp) (hA.append hB) hAB
      rw [h1, walkMat_append M hp hq, Matrix.trace_mul_comm, ← walkMat_append M hq hp, h2,
        walkMat_append M hA hB]
    rw [hrot M₁, hrot M₂]
    have hk1 := hK₁.sound heq
    have hk2 := hK₂.sound heq
    rw [walkMat_append M₁ (repeatWalk_isWalk (hA.append hB) k) hA,
      walkMat_append M₂ (repeatWalk_isWalk (hA.append hB) k) hA,
      walkMat_repeatWalk M₁ (hA.append hB) k, walkMat_repeatWalk M₂ (hA.append hB) k,
      walkMat_append M₁ hA hB, walkMat_append M₂ hA hB] at hk1
    rw [walkMat_append M₁ (repeatWalk_isWalk (hA.append hB) (k + 1)) hA,
      walkMat_append M₂ (repeatWalk_isWalk (hA.append hB) (k + 1)) hA,
      walkMat_repeatWalk M₁ (hA.append hB) (k + 1), walkMat_repeatWalk M₂ (hA.append hB) (k + 1),
      walkMat_append M₁ hA hB, walkMat_append M₂ hA hB] at hk2
    exact nilpotent_quotient_trace_id (walkMat M₁ A hA) (walkMat M₂ A hA)
      (walkMat M₁ B hB) (walkMat M₂ B hB) k hk1 hk2

/-- Vertex at position `r : Fin T.length` along a nonempty closed walk `T` at `v₀`. -/
def walkVert {Q : FinQuiver} {T : List Q.E} (r : Fin T.length) : Q.V :=
  Q.src T[r.val]

/-- Cyclic subword of `T` starting at position `r : Fin T.length` of length `len : ℕ`. -/
def cyclicSubword {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (r : Fin T.length) (len : ℕ) : List Q.E :=
  List.ofFn (fun k : Fin len => T[(r.val + k.val) % T.length]'(Nat.mod_lt _ (by omega)))

lemma cyclicSubword_length {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (r : Fin T.length) (len : ℕ) : (cyclicSubword hL r len).length = len := by
  simp [cyclicSubword]

lemma cyclicSubword_append {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (r : Fin T.length) (a b : ℕ) :
    cyclicSubword hL r (a + b) = cyclicSubword hL r a ++ cyclicSubword hL (advFin hL r a) b := by
  apply List.ext_getElem
  · simp [cyclicSubword]
  · intro i hi1 hi2
    simp only [cyclicSubword, List.length_ofFn] at hi1
    by_cases hia : i < a
    · rw [List.getElem_append_left (by simp [cyclicSubword]; omega)]
      simp [cyclicSubword]
    · rw [List.getElem_append_right (by simp [cyclicSubword]; omega)]
      simp only [cyclicSubword, List.getElem_ofFn, List.length_ofFn, advFin]
      congr 1
      rw [Nat.mod_add_mod]
      have : r.val + a + (i - a) = r.val + i := by omega
      rw [this]

lemma cyclicSubword_self {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length) :
    cyclicSubword hL ⟨0, by omega⟩ T.length = T := by
  apply List.ext_getElem
  · simp [cyclicSubword]
  · intro i hi1 hi2
    simp only [cyclicSubword, List.getElem_ofFn, zero_add, Nat.mod_eq_of_lt hi2]

/-- Extract `IsWalk` along a closed walk `T` for any `cyclicSubword hL r len`. -/
lemma isWalk_edge_chain {Q : FinQuiver} {v₀ : Q.V} {T : List Q.E} (hT : IsWalk Q v₀ v₀ T)
    (hL : 1 ≤ T.length) :
    Q.src T[0] = v₀ ∧
    (∀ i : Fin T.length, Q.tgt T[i.val] = Q.src (T[(i.val + 1) % T.length]'(Nat.mod_lt _ (by omega)))) := by
  have hgen : ∀ (u v : Q.V) (p : List Q.E) (hp : IsWalk Q u v p) (hp_ne : 1 ≤ p.length),
      Q.src p[0] = u ∧
      Q.tgt p[p.length - 1] = v ∧
      (∀ i : ℕ, (hi : i + 1 < p.length) → Q.tgt p[i] = Q.src p[i + 1]) := by
    intro u v p
    induction p generalizing u with
    | nil => intro _ h; simp at h
    | cons e rest ih =>
      intro hp _
      cases rest with
      | nil =>
        refine ⟨hp.1, ?_, fun i hi => by simp at hi⟩
        simpa [IsWalk] using hp.2
      | cons e₂ tl =>
        obtain ⟨h0, hlast, hmid⟩ := ih (Q.tgt e) hp.2 (by simp)
        refine ⟨hp.1, ?_, fun i hi => ?_⟩
        · simpa using hlast
        · cases i with
          | zero => simpa using h0.symm
          | succ i' => exact hmid i' (by simpa using hi)
  obtain ⟨h0, hlast, hmid⟩ := hgen v₀ v₀ T hT hL
  refine ⟨h0, fun i => ?_⟩
  by_cases hlt : i.val + 1 < T.length
  · have hmod : (i.val + 1) % T.length = i.val + 1 := Nat.mod_eq_of_lt hlt
    have he : T[(i.val + 1) % T.length]'(Nat.mod_lt _ (by omega)) = T[i.val + 1] := by
      congr 1
    rw [he]; exact hmid i.val hlt
  · have hi_end : i.val = T.length - 1 := by omega
    have hmod : (i.val + 1) % T.length = 0 := by
      have : i.val + 1 = T.length := by omega
      rw [this, Nat.mod_self]
    have he : T[(i.val + 1) % T.length]'(Nat.mod_lt _ (by omega)) = T[0] := by
      congr 1
    have he_end : T[i.val] = T[T.length - 1] := by congr 1
    rw [he, he_end, hlast, h0]

lemma cyclicSubword_isWalk {Q : FinQuiver} {v₀ : Q.V} {T : List Q.E} (hT : IsWalk Q v₀ v₀ T)
    (hL : 1 ≤ T.length) (r : Fin T.length) (len : ℕ) :
    IsWalk Q (walkVert r) (walkVert (advFin hL r len)) (cyclicSubword hL r len) := by
  have hchain := (isWalk_edge_chain hT hL).2
  induction len generalizing r with
  | zero => simp [cyclicSubword, advFin_zero, IsWalk]
  | succ len ih =>
    have hcons : cyclicSubword hL r (len + 1) =
        T[r.val] :: cyclicSubword hL (advFin hL r 1) len := by
      have := cyclicSubword_append hL r 1 len
      rw [Nat.add_comm 1 len] at this
      rw [this]
      have h1 : cyclicSubword hL r 1 = [T[r.val]] := by
        simp [cyclicSubword, Nat.mod_eq_of_lt r.2]
      rw [h1]; rfl
    rw [hcons]
    refine ⟨rfl, ?_⟩
    have hnext : Q.tgt T[r.val] = walkVert (advFin hL r 1) := hchain r
    rw [hnext]
    have hadv : advFin hL (advFin hL r 1) len = advFin hL r (len + 1) := by
      rw [advFin_add, Nat.add_comm]
    rw [← hadv]
    exact ih (advFin hL r 1)

/-- Induced cyclic subword arc-set `subwordArcs T 𝒲 ⊆ Fin T.length × ℕ`! -/
def subwordArcs {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })) :
    Finset (Fin T.length × ℕ) :=
  (Finset.univ.product (𝒲.image (fun p => p.2.2.1.length))).filter
    (fun a => 1 ≤ a.2 ∧ ∃ p ∈ 𝒲, p.2.2.1 = cyclicSubword hL a.1 a.2)

private lemma quiverMonomialKnown_cast {Q : FinQuiver}
    {𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })}
    {u v₁ v₂ : Q.V} {w₁ w₂ : List Q.E} {h₁ : IsWalk Q u v₁ w₁} {h₂ : IsWalk Q u v₂ w₂}
    (hv : v₁ = v₂) (hw : w₁ = w₂) (h : QuiverMonomialKnown Q 𝒲 u v₁ w₁ h₁) :
    QuiverMonomialKnown Q 𝒲 u v₂ w₂ h₂ := by
  subst hv; subst hw; exact h

/-- Lift `ArcKnown` on `subwordArcs` directly into `QuiverMonomialKnown Q 𝒲`! -/
private lemma arcKnown_to_quiverMonomialKnown {Q : FinQuiver} {v₀ : Q.V} {T : List Q.E}
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w }))
    {r : Fin T.length} {len : ℕ}
    (h : ArcKnown T.length hL (subwordArcs hL 𝒲) r len) :
    QuiverMonomialKnown Q 𝒲 (walkVert r) (walkVert (advFin hL r len))
      (cyclicSubword hL r len) (cyclicSubword_isWalk hT hL r len) := by
  induction h with
  | @base u len hmem hpos =>
    have hf := (Finset.mem_filter.mp hmem).2.2
    rcases hf with ⟨⟨u', v', ⟨w, hw⟩⟩, hp_mem, hp_eq⟩
    dsimp only at hp_eq
    have hwalk_ends : ∀ {a₁ a₂ b₁ b₂ : Q.V} {p : List Q.E}, 1 ≤ p.length →
        IsWalk Q a₁ b₁ p → IsWalk Q a₂ b₂ p → a₁ = a₂ ∧ b₁ = b₂ := by
      intro a₁ a₂ b₁ b₂ p
      induction p generalizing a₁ a₂ with
      | nil => intro h; simp at h
      | cons e rest ih =>
        intro _ h₁ h₂
        cases rest with
        | nil => exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩
        | cons e₂ tl => exact ⟨h₁.1.symm.trans h₂.1, (ih (by simp) h₁.2 h₂.2).2⟩
    have hw_sub := cyclicSubword_isWalk hT hL u len
    have hlen_w : 1 ≤ w.length := by rw [hp_eq, cyclicSubword_length]; exact hpos
    obtain ⟨hu_eq, hv_eq⟩ := hwalk_ends hlen_w hw (hp_eq ▸ hw_sub)
    subst hu_eq; subst hv_eq
    have hmem' : (⟨walkVert u, walkVert (advFin hL u len),
        ⟨cyclicSubword hL u len, cyclicSubword_isWalk hT hL u len⟩⟩ :
        Σ a b : Q.V, { w : List Q.E // IsWalk Q a b w }) ∈ 𝒲 := by
      subst hp_eq; exact hp_mem
    exact QuiverMonomialKnown.base hmem'
  | @concat u l₁ l₂ _ _ ih₁ ih₂ =>
    exact quiverMonomialKnown_cast
      (congrArg walkVert (advFin_add hL u l₁ l₂))
      (cyclicSubword_append hL u l₁ l₂).symm
      (QuiverMonomialKnown.concat ih₁ ih₂)
  | @overlap u v l₁ l₂ lov _ _ _ hlt₁ hlt₂ hend ih₁ ih₂ ihov =>
    have h1_eq : l₁ - lov + lov = l₁ := Nat.sub_add_cancel (le_of_lt hlt₁)
    have h2_eq : lov + (l₂ - lov) = l₂ := Nat.add_sub_cancel' (le_of_lt hlt₂)
    have hv_eq : advFin hL u (l₁ - lov) = v := by
      have hmod1 : (u.val + (l₁ - lov) + lov) % T.length = (v.val + lov) % T.length := by
        have := congrArg Fin.val hend
        simp only [advFin] at this
        rwa [Nat.add_assoc, h1_eq]
      ext
      have hcancel : ∀ x y : ℕ, (x + lov) % T.length = (y + lov) % T.length →
          x % T.length = y % T.length := fun x y hxy => by
        have h1' : ((x + lov) % T.length + (T.length - lov % T.length)) % T.length =
            ((y + lov) % T.length + (T.length - lov % T.length)) % T.length := by rw [hxy]
        have hs : ∀ z : ℕ, ((z + lov) % T.length + (T.length - lov % T.length)) % T.length =
            z % T.length := fun z => by
          rw [Nat.mod_add_mod]
          have hlt_m : lov % T.length < T.length := Nat.mod_lt _ (by omega)
          have hdm := Nat.div_add_mod lov T.length
          have hmul : T.length * (lov / T.length + 1) = T.length * (lov / T.length) + T.length := by ring
          have h_eq : z + lov + (T.length - lov % T.length) = z + T.length * (lov / T.length + 1) := by omega
          rw [h_eq, Nat.add_mul_mod_self_left]
        rw [hs x, hs y] at h1'; exact h1'
      have hres := hcancel (u.val + (l₁ - lov)) v.val hmod1
      simpa [advFin, Nat.mod_eq_of_lt v.2] using hres
    let p := cyclicSubword hL u (l₁ - lov)
    let ov := cyclicSubword hL v lov
    let q := cyclicSubword hL (advFin hL v lov) (l₂ - lov)
    have hp_w : IsWalk Q (walkVert u) (walkVert v) p := hv_eq ▸ cyclicSubword_isWalk hT hL u (l₁ - lov)
    have hov_w : IsWalk Q (walkVert v) (walkVert (advFin hL v lov)) ov := cyclicSubword_isWalk hT hL v lov
    have hq_w : IsWalk Q (walkVert (advFin hL v lov)) (walkVert (advFin hL v l₂)) q := by
      have := cyclicSubword_isWalk hT hL (advFin hL v lov) (l₂ - lov)
      rwa [advFin_add, h2_eq] at this
    have hpov : p ++ ov = cyclicSubword hL u l₁ := by
      calc cyclicSubword hL u (l₁ - lov) ++ cyclicSubword hL v lov
          = cyclicSubword hL u (l₁ - lov) ++ cyclicSubword hL (advFin hL u (l₁ - lov)) lov := by rw [hv_eq]
        _ = cyclicSubword hL u (l₁ - lov + lov) := (cyclicSubword_append hL u (l₁ - lov) lov).symm
        _ = cyclicSubword hL u l₁ := by rw [h1_eq]
    have hovq : ov ++ q = cyclicSubword hL v l₂ := by
      dsimp only [ov, q]; rw [← cyclicSubword_append, h2_eq]
    have hpovq : p ++ (ov ++ q) = cyclicSubword hL u (l₁ + l₂ - lov) := by
      rw [hovq]
      calc cyclicSubword hL u (l₁ - lov) ++ cyclicSubword hL v l₂
          = cyclicSubword hL u (l₁ - lov) ++ cyclicSubword hL (advFin hL u (l₁ - lov)) l₂ := by rw [hv_eq]
        _ = cyclicSubword hL u (l₁ - lov + l₂) := (cyclicSubword_append hL u (l₁ - lov) l₂).symm
        _ = cyclicSubword hL u (l₁ + l₂ - lov) := by congr 1; omega
    have hK1' : QuiverMonomialKnown Q 𝒲 (walkVert u) (walkVert (advFin hL v lov)) (p ++ ov)
        (hp_w.append hov_w) :=
      quiverMonomialKnown_cast (congrArg walkVert hend) hpov.symm ih₁
    have hK2' : QuiverMonomialKnown Q 𝒲 (walkVert v) (walkVert (advFin hL v l₂)) (ov ++ q)
        (hov_w.append hq_w) :=
      quiverMonomialKnown_cast rfl hovq.symm ih₂
    have hres := QuiverMonomialKnown.overlap (hp := hp_w) (hov := hov_w) (hq := hq_w) hK1' hK2' ihov
    have hadv_end : advFin hL v l₂ = advFin hL u (l₁ + l₂ - lov) := by
      rw [← hv_eq, advFin_add]
      congr 1; omega
    exact quiverMonomialKnown_cast (congrArg walkVert hadv_end) hpovq hres

/-- Lift `ArcTNGenInvDerives` on `subwordArcs` directly to `QuiverTNGenInvDerives Q v₀ T hT 𝒲`! -/
theorem arcTNGenInv_to_quiverTNGenInv {Q : FinQuiver} {v₀ : Q.V} {T : List Q.E}
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w }))
    (h : ArcTNGenInvDerives T.length hL (subwordArcs hL 𝒲)) :
    QuiverTNGenInvDerives Q v₀ T hT 𝒲 := by
  have h0_eq : walkVert (⟨0, by omega⟩ : Fin T.length) = v₀ := (isWalk_edge_chain hT hL).1
  cases h with
  | @direct r hK =>
    let p := cyclicSubword hL ⟨0, by omega⟩ r.val
    let q := cyclicSubword hL r (T.length - r.val)
    have hadv0r : advFin hL ⟨0, by omega⟩ r.val = r := by
      ext; simp [advFin, Nat.mod_eq_of_lt r.2]
    have hadvr0 : advFin hL r (T.length - r.val) = ⟨0, by omega⟩ := by
      ext; simp only [advFin]; rw [Nat.add_sub_cancel' (le_of_lt r.2), Nat.mod_self]
    have hp : IsWalk Q v₀ (walkVert r) p := by
      have := cyclicSubword_isWalk hT hL ⟨0, by omega⟩ r.val
      rwa [h0_eq, hadv0r] at this
    have hq : IsWalk Q (walkVert r) v₀ q := by
      have := cyclicSubword_isWalk hT hL r (T.length - r.val)
      rwa [hadvr0, h0_eq] at this
    have hpq : p ++ q = T := by
      calc cyclicSubword hL ⟨0, by omega⟩ r.val ++ cyclicSubword hL r (T.length - r.val)
          = cyclicSubword hL ⟨0, by omega⟩ r.val ++
              cyclicSubword hL (advFin hL ⟨0, by omega⟩ r.val) (T.length - r.val) := by rw [hadv0r]
        _ = cyclicSubword hL ⟨0, by omega⟩ (r.val + (T.length - r.val)) :=
              (cyclicSubword_append hL ⟨0, by omega⟩ r.val (T.length - r.val)).symm
        _ = T := by rw [Nat.add_sub_cancel' (le_of_lt r.2), cyclicSubword_self]
    have hqp : q ++ p = cyclicSubword hL r T.length := by
      calc cyclicSubword hL r (T.length - r.val) ++ cyclicSubword hL ⟨0, by omega⟩ r.val
          = cyclicSubword hL r (T.length - r.val) ++
              cyclicSubword hL (advFin hL r (T.length - r.val)) r.val := by rw [hadvr0]
        _ = cyclicSubword hL r (T.length - r.val + r.val) :=
              (cyclicSubword_append hL r (T.length - r.val) r.val).symm
        _ = cyclicSubword hL r T.length := by rw [Nat.sub_add_cancel (le_of_lt r.2)]
    have hKq := arcKnown_to_quiverMonomialKnown hT hL 𝒲 hK
    exact QuiverTNGenInvDerives.direct hp hq hpq
      (quiverMonomialKnown_cast (congrArg walkVert (advFin_self hL r)) hqp.symm hKq)
  | @nilp r l hK₁ hK₂ =>
    let k : ℕ := l / T.length
    let m : ℕ := l % T.length
    have hlm : k * T.length + m = l := by
      dsimp only [k, m]; rw [mul_comm]; exact Nat.div_add_mod l T.length
    have hm_lt : m < T.length := Nat.mod_lt l (by omega)
    let p := cyclicSubword hL ⟨0, by omega⟩ r.val
    let q := cyclicSubword hL r (T.length - r.val)
    let A := cyclicSubword hL r m
    let B := cyclicSubword hL (advFin hL r m) (T.length - m)
    have hadv0r : advFin hL ⟨0, by omega⟩ r.val = r := by
      ext; simp [advFin, Nat.mod_eq_of_lt r.2]
    have hadvr0 : advFin hL r (T.length - r.val) = ⟨0, by omega⟩ := by
      ext; simp only [advFin]; rw [Nat.add_sub_cancel' (le_of_lt r.2), Nat.mod_self]
    have hp : IsWalk Q v₀ (walkVert r) p := by
      have := cyclicSubword_isWalk hT hL ⟨0, by omega⟩ r.val
      rwa [h0_eq, hadv0r] at this
    have hq : IsWalk Q (walkVert r) v₀ q := by
      have := cyclicSubword_isWalk hT hL r (T.length - r.val)
      rwa [hadvr0, h0_eq] at this
    have hpq : p ++ q = T := by
      calc cyclicSubword hL ⟨0, by omega⟩ r.val ++ cyclicSubword hL r (T.length - r.val)
          = cyclicSubword hL ⟨0, by omega⟩ r.val ++
              cyclicSubword hL (advFin hL ⟨0, by omega⟩ r.val) (T.length - r.val) := by rw [hadv0r]
        _ = cyclicSubword hL ⟨0, by omega⟩ (r.val + (T.length - r.val)) :=
              (cyclicSubword_append hL ⟨0, by omega⟩ r.val (T.length - r.val)).symm
        _ = T := by rw [Nat.add_sub_cancel' (le_of_lt r.2), cyclicSubword_self]
    have hA : IsWalk Q (walkVert r) (walkVert (advFin hL r m)) A := cyclicSubword_isWalk hT hL r m
    have hB : IsWalk Q (walkVert (advFin hL r m)) (walkVert r) B := by
      have := cyclicSubword_isWalk hT hL (advFin hL r m) (T.length - m)
      have hadv : advFin hL (advFin hL r m) (T.length - m) = r := by
        rw [advFin_add, Nat.add_sub_cancel' (le_of_lt hm_lt), advFin_self]
      rwa [hadv] at this
    have hAB_eq : A ++ B = cyclicSubword hL r T.length := by
      dsimp only [A, B]; rw [← cyclicSubword_append, Nat.add_sub_cancel' (le_of_lt hm_lt)]
    have hqp_AB : q ++ p = A ++ B := by
      rw [hAB_eq]
      calc cyclicSubword hL r (T.length - r.val) ++ cyclicSubword hL ⟨0, by omega⟩ r.val
          = cyclicSubword hL r (T.length - r.val) ++
              cyclicSubword hL (advFin hL r (T.length - r.val)) r.val := by rw [hadvr0]
        _ = cyclicSubword hL r (T.length - r.val + r.val) :=
              (cyclicSubword_append hL r (T.length - r.val) r.val).symm
        _ = cyclicSubword hL r T.length := by rw [Nat.sub_add_cancel (le_of_lt r.2)]
    have hrep_sub : ∀ t : ℕ,
        repeatWalk (Q := Q) (u := walkVert r) (A ++ B) t = cyclicSubword hL r (t * T.length) := by
      intro t
      induction t with
      | zero => simp [repeatWalk, cyclicSubword]
      | succ t ih =>
        dsimp only [repeatWalk]
        rw [ih, hAB_eq]
        have hadv : advFin hL r (t * T.length) = r := by
          ext; simp [advFin, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        calc cyclicSubword hL r (t * T.length) ++ cyclicSubword hL r T.length
            = cyclicSubword hL r (t * T.length) ++
                cyclicSubword hL (advFin hL r (t * T.length)) T.length := by rw [hadv]
          _ = cyclicSubword hL r (t * T.length + T.length) :=
                (cyclicSubword_append hL r (t * T.length) T.length).symm
          _ = cyclicSubword hL r ((t + 1) * T.length) := by congr 1; ring
    have hrepA : ∀ t : ℕ,
        repeatWalk (Q := Q) (u := walkVert r) (A ++ B) t ++ A =
        cyclicSubword hL r (t * T.length + m) := by
      intro t; rw [hrep_sub t]; dsimp only [A]
      have hadv : advFin hL r (t * T.length) = r := by
        ext; simp [advFin, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      calc cyclicSubword hL r (t * T.length) ++ cyclicSubword hL r m
          = cyclicSubword hL r (t * T.length) ++
              cyclicSubword hL (advFin hL r (t * T.length)) m := by rw [hadv]
        _ = cyclicSubword hL r (t * T.length + m) :=
              (cyclicSubword_append hL r (t * T.length) m).symm
    have hadv_l : advFin hL r l = advFin hL r m := by
      rw [← hlm, ← advFin_add]
      have : advFin hL r (k * T.length) = r := by
        ext; simp [advFin, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      rw [this]
    have hadv_lL : advFin hL r (l + T.length) = advFin hL r m := by
      rw [← advFin_add, hadv_l, advFin_self]
    have hK₁' := arcKnown_to_quiverMonomialKnown hT hL 𝒲 hK₁
    have hK₂' := arcKnown_to_quiverMonomialKnown hT hL 𝒲 hK₂
    have hw1 : cyclicSubword hL r l = repeatWalk (Q := Q) (u := walkVert r) (A ++ B) k ++ A := by
      rw [hrepA k, hlm]
    have hw2 : cyclicSubword hL r (l + T.length) =
        repeatWalk (Q := Q) (u := walkVert r) (A ++ B) (k + 1) ++ A := by
      rw [hrepA (k + 1)]
      congr 1; have : (k + 1) * T.length + m = (k * T.length + m) + T.length := by ring
      rw [this, hlm]
    exact QuiverTNGenInvDerives.nilp k hp hq hA hB hpq hqp_AB
      (quiverMonomialKnown_cast (congrArg walkVert hadv_l) hw1 hK₁')
      (quiverMonomialKnown_cast (congrArg walkVert hadv_lL) hw2 hK₂')

/-- Cyclic unrolling of an `L`-cycle matrix tuple `M : Fin L → Matrix ι ι ℝ` onto ANY quiver `Q`
with closed walk `T` of length `L`! -/
noncomputable def unrollRep {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin T.length → Matrix ι ι ℝ) : QuiverRep Q (fun _ => Fin T.length × ι) :=
  fun e => Matrix.of fun ⟨r, i⟩ ⟨s, j⟩ =>
    if T[r.val] = e ∧ s = advFin hL r 1 then M r i j else 0

private lemma cycleWalkProd_const_zero {L : ℕ} (hL : 1 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin L → Matrix ι ι ℝ) (a : Fin L) (x y : ι) :
    cycleWalkProd hL (D := fun _ => ι) M a 0 x y = if x = y then 1 else 0 := by
  simp [cycleWalkProd]

private lemma cycleWalkProd_const_succ {L : ℕ} (hL : 1 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin L → Matrix ι ι ℝ) (a : Fin L) (steps : ℕ) (x y : ι) :
    cycleWalkProd hL (D := fun _ => ι) M a (steps + 1) x y =
    ∑ z : ι, cycleWalkProd hL (D := fun _ => ι) M a steps x z *
      M ⟨(a.val + steps) % L, Nat.mod_lt _ (by omega)⟩ z y := by
  show (cycleWalkProd hL (D := fun _ => ι) M a steps *
    M ⟨(a.val + steps) % L, Nat.mod_lt _ (by omega)⟩) x y = _
  rw [Matrix.mul_apply]

private lemma cycleWalkProd_const_step {L : ℕ} (hL : 1 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin L → Matrix ι ι ℝ) (a : Fin L) (steps : ℕ) (x y : ι) :
    cycleWalkProd hL (D := fun _ => ι) M a (steps + 1) x y =
    ∑ z : ι, M a x z * cycleWalkProd hL (D := fun _ => ι) M (advFin hL a 1) steps z y := by
  induction steps generalizing x y with
  | zero =>
    rw [cycleWalkProd_const_succ]
    simp_rw [cycleWalkProd_const_zero]
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · have ha : (⟨a.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = a :=
        Fin.ext (Nat.mod_eq_of_lt a.2)
      simp only [add_zero, ha, ↓reduceIte, one_mul, mul_one]
    · intro z _ hzy; simp [hzy]
    · intro h; exact absurd (Finset.mem_univ y) h
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  | succ steps ih =>
    rw [cycleWalkProd_const_succ]
    simp_rw [ih, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w' _
    rw [← Finset.mul_sum, cycleWalkProd_const_succ]
    congr 1
    apply Finset.sum_congr rfl; intro z _
    congr 1
    have hidx : (⟨(a.val + (steps + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨((advFin hL a 1).val + steps) % L, Nat.mod_lt _ (by omega)⟩ := by
      ext; simp only [advFin, Nat.mod_add_mod]; congr 1; omega
    rw [hidx]

lemma walkMat_unrollRep {Q : FinQuiver} {T : List Q.E} (hL : 1 ≤ T.length)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin T.length → Matrix ι ι ℝ) {u v : Q.V} (w : List Q.E) (hw : IsWalk Q u v w)
    (r s : Fin T.length) (i j : ι) :
    walkMat (unrollRep hL M) w hw (r, i) (s, j) =
      if w = cyclicSubword hL r w.length ∧ s = advFin hL r w.length then
        cycleWalkProd hL (D := fun _ => ι) M r w.length i j
      else 0 := by
  induction w generalizing u r i with
  | nil =>
    cases hw
    simp only [walkMat, List.length_nil, cyclicSubword, List.ofFn_zero, true_and, advFin_zero,
      Matrix.one_apply, Prod.mk.injEq, cycleWalkProd_const_zero]
    by_cases hrs : r = s
    · subst hrs
      by_cases hij : i = j <;> simp [hij]
    · have hsr : s ≠ r := Ne.symm hrs
      simp [hrs, hsr]
  | cons e rest ih =>
    have hsub_cons : cyclicSubword hL r (rest.length + 1) =
        T[r.val] :: cyclicSubword hL (advFin hL r 1) rest.length := by
      have := cyclicSubword_append hL r 1 rest.length
      rw [Nat.add_comm 1 rest.length] at this
      rw [this]
      have h1 : cyclicSubword hL r 1 = [T[r.val]] := by
        simp [cyclicSubword, Nat.mod_eq_of_lt r.2]
      rw [h1]; rfl
    simp only [walkMat, Matrix.mul_apply, Fintype.sum_prod_type]
    have hcast_e : ∀ p q, (hw.1 ▸ unrollRep hL M e) p q = unrollRep hL M e p q := by
      cases hw.1; intro _ _; rfl
    simp_rw [hcast_e, unrollRep, Matrix.of_apply]
    rw [Finset.sum_eq_single (advFin hL r 1)]
    · by_cases he : T[r.val] = e
      · simp only [he, and_self, ↓reduceIte]
        simp_rw [ih hw.2 (advFin hL r 1)]
        simp only [List.length_cons, hsub_cons, he, List.cons.injEq, true_and,
          advFin_add, Nat.add_comm 1 rest.length]
        by_cases hcond : rest = cyclicSubword hL (advFin hL r 1) rest.length ∧
            s = advFin hL r (rest.length + 1)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          have hsum_eq : (∑ k : ι, M r i k *
              if rest = cyclicSubword hL (advFin hL r 1) rest.length ∧
                s = advFin hL r (rest.length + 1) then
                cycleWalkProd hL (D := fun _ => ι) M (advFin hL r 1) rest.length k j
              else 0) =
              ∑ k : ι, M r i k * cycleWalkProd hL (D := fun _ => ι) M (advFin hL r 1) rest.length k j := by
            apply Finset.sum_congr rfl; intro k _
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          rw [hsum_eq, cycleWalkProd_const_step]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          apply Finset.sum_eq_zero; intro k _
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), mul_zero]
      · simp only [he, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        simp only [List.length_cons, hsub_cons, List.cons.injEq]
        have hne : e ≠ T[r.val] := Ne.symm he
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hne h.1.1))]
    · intro r' _ hne
      apply Finset.sum_eq_zero; intro k _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hne h.2)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma cycleWalkProd_trace_shift {L : ℕ} (hL : 1 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin L → Matrix ι ι ℝ) (r : Fin L) :
    (cycleWalkProd hL (D := fun _ => ι) M r L).trace =
    (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ L).trace := by
  have hsplit : ∀ (u : Fin L) (a b : ℕ),
      cycleWalkProd hL (D := fun _ => ι) M u (a + b) =
      cycleWalkProd hL (D := fun _ => ι) M u a *
      cycleWalkProd hL (D := fun _ => ι) M (advFin hL u a) b := by
    intro u a b
    induction b with
    | zero =>
      ext x y
      rw [Matrix.mul_apply]
      simp_rw [cycleWalkProd_const_zero]
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hzy; simp [hzy]
      · intro h; exact absurd (Finset.mem_univ y) h
    | succ b ih =>
      rw [← Nat.add_assoc]
      ext x y
      rw [cycleWalkProd_const_succ, ih, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      rw [← Finset.mul_sum, cycleWalkProd_const_succ]
      congr 1
      apply Finset.sum_congr rfl; intro w _
      congr 1
      have hidx : (⟨(u.val + (a + b)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨((advFin hL u a).val + b) % L, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp [advFin, Nat.mod_add_mod, Nat.add_assoc]
      rw [hidx]
  have h1 : cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ L =
      cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ r.val *
      cycleWalkProd hL (D := fun _ => ι) M r (L - r.val) := by
    have hEq := hsplit ⟨0, by omega⟩ r.val (L - r.val)
    have hadv : advFin hL ⟨0, by omega⟩ r.val = r := by ext; simp [advFin, Nat.mod_eq_of_lt r.2]
    rwa [Nat.add_sub_cancel' (le_of_lt r.2), hadv] at hEq
  have h2 : cycleWalkProd hL (D := fun _ => ι) M r L =
      cycleWalkProd hL (D := fun _ => ι) M r (L - r.val) *
      cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ r.val := by
    have hEq := hsplit r (L - r.val) r.val
    have hadv : advFin hL r (L - r.val) = ⟨0, by omega⟩ := by
      ext; simp only [advFin]; rw [Nat.add_sub_cancel' (le_of_lt r.2), Nat.mod_self]
    rwa [Nat.sub_add_cancel (le_of_lt r.2), hadv] at hEq
  rw [h1, h2, Matrix.trace_mul_comm]

/-- **HEADLINE THEOREM 1 — Complete Exact Characterization of Single-Walk `QuiverTraceID`
(`quiverTraceID_iff_hasUnitWindingCycle`):**
For EVERY finite quiver `Q`, EVERY nonempty closed walk `T` of length `L ≥ 1`, and EVERY finite
walk premise set `𝒲`:
```
QuiverTraceID Q v₀ T hT 𝒲  ↔  HasUnitWindingCycle T.length hL (subwordArcs hL 𝒲)
```
and BOTH are equivalent to 3-rule monomial `QuiverTNGenInvDerives Q v₀ T hT 𝒲`! -/
theorem quiverTraceID_iff_hasUnitWindingCycle (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })) :
    QuiverTraceID Q v₀ T hT 𝒲 ↔ HasUnitWindingCycle T.length hL (subwordArcs hL 𝒲) := by
  let 𝒜 := subwordArcs hL 𝒲
  let arcs := 𝒜.toList
  have harcs : ∀ a, a ∈ arcs ↔ a ∈ 𝒜 := fun a => Finset.mem_toList
  constructor
  · intro hid
    by_cases hbool : hasUnitWindingBool hL arcs = true
    · exact hasUnitWindingCycle_of_bool hL (fun a ha => (harcs a).mp ha) hbool
    · exfalso
      have hfalse : hasUnitWindingBool hL arcs = false := Bool.eq_false_iff.mpr hbool
      obtain ⟨rep, pot, compD, hD, hgauge⟩ := component_gauge_of_bool_false hL harcs hfalse
      obtain ⟨ι, _, _, _, M₁, M₂, hagree, htr_ne⟩ :=
        exists_real_cycle_twin_of_gauge hL rep pot compD hD hgauge
      -- Unroll `(M₁, M₂)` onto `Q`!
      have hprem_eq : ∀ p ∈ 𝒲,
          walkMat (unrollRep hL M₁) p.2.2.1 p.2.2.2 =
          walkMat (unrollRep hL M₂) p.2.2.1 p.2.2.2 := by
        intro p hp
        ext ⟨r, i⟩ ⟨s, j⟩
        rw [walkMat_unrollRep, walkMat_unrollRep]
        by_cases hc : p.2.2.1 = cyclicSubword hL r p.2.2.1.length ∧
            s = advFin hL r p.2.2.1.length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
          by_cases hlen0 : p.2.2.1.length = 0
          · rw [hlen0, cycleWalkProd_const_zero, cycleWalkProd_const_zero]
          · have hpos : 1 ≤ p.2.2.1.length := by omega
            have hmemA : (r, p.2.2.1.length) ∈ 𝒜 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r,
                Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, hpos, p, hp, hc.1⟩
            rw [hagree (r, p.2.2.1.length) hmemA hpos]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
      have htr_unroll : ∀ M : Fin T.length → Matrix ι ι ℝ,
          (walkMat (unrollRep hL M) T hT).trace =
            ((Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card : ℝ) *
              (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ T.length).trace := by
        intro M
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
        simp_rw [walkMat_unrollRep, advFin_self, and_true]
        trans (∑ r : Fin T.length,
          if T = cyclicSubword hL r T.length then
            (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ T.length).trace
          else 0)
        · apply Finset.sum_congr rfl; intro r _
          split_ifs with hmatch
          · exact cycleWalkProd_trace_shift hL M r
          · simp
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
      have hcard_pos : 0 < (Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card := by
        refine Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        exact (cyclicSubword_self hL).symm
      have : Nonempty (Fin T.length) := ⟨⟨0, by omega⟩⟩
      have hEqT := hid (fun _ => Fin T.length × ι) (unrollRep hL M₁) (unrollRep hL M₂) hprem_eq
      rw [htr_unroll M₁, htr_unroll M₂] at hEqT
      exact htr_ne (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)) hEqT)
  · intro hcyc
    exact (arcTNGenInv_to_quiverTNGenInv hT hL 𝒲 (hasUnitWindingCycle_imp_arcTNGenInv hcyc)).sound

/-- **HEADLINE THEOREM 2 — 100% Completeness of 3-Rule Monomial `QuiverTNGenInv`
(`quiverTraceID_iff_tngeninv`):** -/
theorem quiverTraceID_iff_tngeninv (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w })) :
    QuiverTraceID Q v₀ T hT 𝒲 ↔ QuiverTNGenInvDerives Q v₀ T hT 𝒲 :=
  ⟨fun hid => arcTNGenInv_to_quiverTNGenInv hT hL 𝒲
    (hasUnitWindingCycle_imp_arcTNGenInv ((quiverTraceID_iff_hasUnitWindingCycle Q v₀ T hT hL 𝒲).mp hid)),
   QuiverTNGenInvDerives.sound⟩

/-- **HEADLINE THEOREM 3 — Exact Equivalence with Computable `O(|𝒲| L^2)` Boolean Decider
(`quiverTraceID_iff_bool`):** -/
theorem quiverTraceID_iff_bool (Q : FinQuiver) (v₀ : Q.V) (T : List Q.E)
    (hT : IsWalk Q v₀ v₀ T) (hL : 1 ≤ T.length)
    (𝒲 : Finset (Σ u v : Q.V, { w : List Q.E // IsWalk Q u v w }))
    (arcs : List (Fin T.length × ℕ)) (harcs : ∀ a, a ∈ arcs ↔ a ∈ subwordArcs hL 𝒲) :
    QuiverTraceID Q v₀ T hT 𝒲 ↔ hasUnitWindingBool hL arcs = true := by
  rw [quiverTraceID_iff_hasUnitWindingCycle Q v₀ T hT hL 𝒲]
  constructor
  · intro hcyc
    by_contra hnb
    have hfalse : hasUnitWindingBool hL arcs = false := Bool.eq_false_iff.mpr hnb
    obtain ⟨rep, pot, compD, hD, hgauge⟩ := component_gauge_of_bool_false hL harcs hfalse
    obtain ⟨ι, _, _, _, M₁, M₂, hagree, htr_ne⟩ :=
      exists_real_cycle_twin_of_gauge hL rep pot compD hD hgauge
    have hid := (quiverTraceID_iff_hasUnitWindingCycle Q v₀ T hT hL 𝒲).mpr hcyc
    have hprem_eq : ∀ p ∈ 𝒲,
        walkMat (unrollRep hL M₁) p.2.2.1 p.2.2.2 =
        walkMat (unrollRep hL M₂) p.2.2.1 p.2.2.2 := by
      intro p hp; ext ⟨r, i⟩ ⟨s, j⟩
      rw [walkMat_unrollRep, walkMat_unrollRep]
      by_cases hc : p.2.2.1 = cyclicSubword hL r p.2.2.1.length ∧ s = advFin hL r p.2.2.1.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        by_cases hlen0 : p.2.2.1.length = 0
        · rw [hlen0, cycleWalkProd_const_zero, cycleWalkProd_const_zero]
        · have hpos : 1 ≤ p.2.2.1.length := by omega
          have hmemA : (r, p.2.2.1.length) ∈ subwordArcs hL 𝒲 :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r,
              Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩, hpos, p, hp, hc.1⟩
          rw [hagree (r, p.2.2.1.length) hmemA hpos]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have htr_unroll : ∀ M : Fin T.length → Matrix ι ι ℝ,
        (walkMat (unrollRep hL M) T hT).trace =
          ((Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card : ℝ) *
            (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ T.length).trace := by
      intro M
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
      simp_rw [walkMat_unrollRep, advFin_self, and_true]
      trans (∑ r : Fin T.length,
        if T = cyclicSubword hL r T.length then
          (cycleWalkProd hL (D := fun _ => ι) M ⟨0, by omega⟩ T.length).trace
        else 0)
      · apply Finset.sum_congr rfl; intro r _
        split_ifs with hmatch
        · exact cycleWalkProd_trace_shift hL M r
        · simp
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
    have hcard_pos : 0 < (Finset.univ.filter (fun r : Fin T.length => T = cyclicSubword hL r T.length)).card :=
      Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cyclicSubword_self hL).symm⟩⟩
    have : Nonempty (Fin T.length) := ⟨⟨0, by omega⟩⟩
    have hEqT := hid (fun _ => Fin T.length × ι) (unrollRep hL M₁) (unrollRep hL M₂) hprem_eq
    rw [htr_unroll M₁, htr_unroll M₂] at hEqT
    exact htr_ne (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)) hEqT)
  · exact hasUnitWindingCycle_of_bool hL (fun a ha => (harcs a).mp ha)

end GeneralQuiverTraceID

/-! ### Part 5: 100% Complete, Decidable All-`L` Causal Theorem on `cycleDAG L` (`L ≥ 2`) -/

section CycleDAGCausalComplete

/-- Convert arc endpoints `(i, j) ∈ Fin L × Fin L` (`i ≠ j`) to `(start, length)` arcs `(i, cycleArcLen i j)`. -/
def arcPairsToArcs (L : ℕ) (𝒜 : Finset (Fin L × Fin L)) : Finset (Fin L × ℕ) :=
  𝒜.image (fun p => (p.1, cycleArcLen p.1 p.2))

lemma cycleArcLen_pos {L : ℕ} {i j : Fin L} (hij : i ≠ j) : 1 ≤ cycleArcLen i j := by
  dsimp only [cycleArcLen]
  split_ifs with hlt
  · omega
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hi : i.val < L := i.2
    omega

lemma cycleArcLen_lt {L : ℕ} {i j : Fin L} (hij : i ≠ j) : cycleArcLen i j < L := by
  dsimp only [cycleArcLen]
  split_ifs with hlt
  · have hj : j.val < L := j.2; omega
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hi : i.val < L := i.2
    omega

lemma advFin_cycleArcLen {L : ℕ} (hL : 1 ≤ L) (i j : Fin L) :
    advFin hL i (cycleArcLen i j) = j := by
  ext; simp only [advFin, cycleArcLen]
  split_ifs with hlt
  · rw [Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_eq_of_lt j.2]
  · have hi : i.val < L := i.2
    have h1 : i.val + (L - i.val + j.val) = j.val + L := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Canonical `L`-block cycle arc query on `cycleDAG L` (matching `G6_Cycle5` and `G7_Cycle6`,
where block `F_r = {r+1}` for `r < L-1` and closing block `F_{L-1} = {0, L}`):
- If `i < j`: `P = {i+1, ..., j}`, `X = {j}` (identical to `cycleArcQuery L i j`).
- If `j < i` (including `j = 0`): `P = {i+1, ..., L, 0, ..., j}`, `X = {j, L}`. -/
def cycleBlockArcP (L : ℕ) (i j : Fin L) : Finset (Fin (L + 1)) :=
  if i.val < j.val then
    Finset.univ.filter (fun v : Fin (L + 1) => i.val < v.val ∧ v.val ≤ j.val)
  else
    Finset.univ.filter (fun v : Fin (L + 1) => i.val < v.val ∨ v.val ≤ j.val)

def cycleBlockArcX (L : ℕ) (i j : Fin L) : Finset (Fin (L + 1)) :=
  if i.val < j.val then {⟨j.val, Nat.lt_succ_of_lt j.2⟩}
  else {⟨j.val, Nat.lt_succ_of_lt j.2⟩, cycleSink L}

def cycleBlockArcQuery (L : ℕ) (i j : Fin L) : Finset (Fin (L + 1)) × Finset (Fin (L + 1)) :=
  (cycleBlockArcX L i j, Finset.univ \ cycleBlockArcP L i j)

/-- The directed `L`-cycle quiver on `Fin L` with edge `e : e → advFin e 1`. -/
abbrev cycleQuiver (L : ℕ) (hL : 1 ≤ L) : FinQuiver where
  V := Fin L
  E := Fin L
  src e := e
  tgt e := advFin hL e 1

/-- The forward walk of length `len` starting at `i` on `cycleQuiver L hL`. -/
def cycleArcWalk {L : ℕ} (hL : 1 ≤ L) (i : Fin L) (len : ℕ) : List (Fin L) :=
  List.ofFn (fun k : Fin len => advFin hL i k.val)

lemma cycleArcWalk_append {L : ℕ} (hL : 1 ≤ L) (i : Fin L) (a b : ℕ) :
    cycleArcWalk hL i (a + b) = cycleArcWalk hL i a ++ cycleArcWalk hL (advFin hL i a) b := by
  apply List.ext_getElem
  · simp [cycleArcWalk]
  · intro k hk1 _
    simp only [cycleArcWalk, List.length_ofFn] at hk1
    by_cases hka : k < a
    · rw [List.getElem_append_left (by simp [cycleArcWalk]; omega)]
      simp [cycleArcWalk]
    · rw [List.getElem_append_right (by simp [cycleArcWalk]; omega)]
      simp only [cycleArcWalk, List.getElem_ofFn, List.length_ofFn, advFin]
      ext
      simp only [Nat.mod_add_mod]
      congr 1; omega

lemma cycleArcWalk_cons {L : ℕ} (hL : 1 ≤ L) (i : Fin L) (s : ℕ) :
    cycleArcWalk hL i (s + 1) = i :: cycleArcWalk hL (advFin hL i 1) s := by
  have h1 := cycleArcWalk_append hL i 1 s
  rw [Nat.add_comm 1 s] at h1
  rw [h1]
  have hsing : cycleArcWalk hL i 1 = [i] := by
    apply List.ext_getElem
    · simp [cycleArcWalk]
    · intro k hk _; simp [cycleArcWalk, advFin_zero]
  rw [hsing]; rfl

lemma cycleArcWalk_isWalk {L : ℕ} (hL : 1 ≤ L) (i : Fin L) (len : ℕ) :
    IsWalk (cycleQuiver L hL) i (advFin hL i len) (cycleArcWalk hL i len) := by
  induction len generalizing i with
  | zero => exact (advFin_zero hL i).symm
  | succ s ih =>
    rw [cycleArcWalk_cons]
    refine ⟨rfl, ?_⟩
    have hadv : advFin hL (advFin hL i 1) s = advFin hL i (s + 1) := by
      rw [advFin_add, Nat.add_comm]
    rw [← hadv]
    exact ih (advFin hL i 1)

private lemma walkMat_cycleArcWalk_cast {L : ℕ} (hL : 1 ≤ L)
    {D : Fin L → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep (cycleQuiver L hL) D) {u v₁ v₂ : Fin L} {w₁ w₂ : List (Fin L)}
    (h₁ : IsWalk (cycleQuiver L hL) u v₁ w₁) (h₂ : IsWalk (cycleQuiver L hL) u v₂ w₂)
    (hv : v₁ = v₂) (hw : w₁ = w₂) :
    hv ▸ walkMat M w₁ h₁ = walkMat M w₂ h₂ := by
  subst hv; subst hw; rfl

/-- Soundness of `ArcKnown` on arbitrary representations of `cycleQuiver L hL`. -/
private lemma arcKnown_cycle_sound {L : ℕ} (hL : 1 ≤ L) {𝒜 : Finset (Fin L × ℕ)}
    {D : Fin L → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    {M₁ M₂ : QuiverRep (cycleQuiver L hL) D}
    (heq : ∀ a ∈ 𝒜, 1 ≤ a.2 →
      walkMat M₁ (cycleArcWalk hL a.1 a.2) (cycleArcWalk_isWalk hL a.1 a.2) =
      walkMat M₂ (cycleArcWalk hL a.1 a.2) (cycleArcWalk_isWalk hL a.1 a.2))
    {u : Fin L} {len : ℕ} (h : ArcKnown L hL 𝒜 u len) :
    walkMat M₁ (cycleArcWalk hL u len) (cycleArcWalk_isWalk hL u len) =
    walkMat M₂ (cycleArcWalk hL u len) (cycleArcWalk_isWalk hL u len) := by
  induction h with
  | @base u len hmem hpos => exact heq (u, len) hmem hpos
  | @concat u l₁ l₂ _ _ ih₁ ih₂ =>
    have happ := cycleArcWalk_append hL u l₁ l₂
    have hadv := advFin_add hL u l₁ l₂
    have hsplit : ∀ M : QuiverRep (cycleQuiver L hL) D,
        walkMat M (cycleArcWalk hL u (l₁ + l₂)) (cycleArcWalk_isWalk hL u (l₁ + l₂)) =
        hadv ▸ (walkMat M (cycleArcWalk hL u l₁) (cycleArcWalk_isWalk hL u l₁) *
          walkMat M (cycleArcWalk hL (advFin hL u l₁) l₂) (cycleArcWalk_isWalk hL (advFin hL u l₁) l₂)) := by
      intro M
      rw [← walkMat_append M (cycleArcWalk_isWalk hL u l₁) (cycleArcWalk_isWalk hL (advFin hL u l₁) l₂)]
      exact (walkMat_cycleArcWalk_cast hL M _ _ hadv happ.symm).symm
    rw [hsplit M₁, hsplit M₂, ih₁, ih₂]
  | @overlap u v l₁ l₂ lov _ _ _ hlt₁ hlt₂ hend ih₁ ih₂ ihov =>
    have h1_eq : l₁ - lov + lov = l₁ := Nat.sub_add_cancel (le_of_lt hlt₁)
    have h2_eq : lov + (l₂ - lov) = l₂ := Nat.add_sub_cancel' (le_of_lt hlt₂)
    have hv_eq : advFin hL u (l₁ - lov) = v := by
      have hmod1 : (u.val + (l₁ - lov) + lov) % L = (v.val + lov) % L := by
        have := congrArg Fin.val hend
        simp only [advFin] at this
        rwa [Nat.add_assoc, h1_eq]
      ext
      have hcancel : ∀ x y : ℕ, (x + lov) % L = (y + lov) % L → x % L = y % L := fun x y hxy => by
        have h1' : ((x + lov) % L + (L - lov % L)) % L =
            ((y + lov) % L + (L - lov % L)) % L := by rw [hxy]
        have hs : ∀ z : ℕ, ((z + lov) % L + (L - lov % L)) % L = z % L := fun z => by
          rw [Nat.mod_add_mod]
          have hlt_m : lov % L < L := Nat.mod_lt _ (by omega)
          have hdm := Nat.div_add_mod lov L
          have hmul : L * (lov / L + 1) = L * (lov / L) + L := by ring
          have h_eq : z + lov + (L - lov % L) = z + L * (lov / L + 1) := by omega
          rw [h_eq, Nat.add_mul_mod_self_left]
        rw [hs x, hs y] at h1'; exact h1'
      have hres := hcancel (u.val + (l₁ - lov)) v.val hmod1
      simpa [advFin, Nat.mod_eq_of_lt v.2] using hres
    let p := cycleArcWalk hL u (l₁ - lov)
    let ov := cycleArcWalk hL v lov
    let q := cycleArcWalk hL (advFin hL v lov) (l₂ - lov)
    have hp_w : IsWalk (cycleQuiver L hL) u v p := hv_eq ▸ cycleArcWalk_isWalk hL u (l₁ - lov)
    have hov_w : IsWalk (cycleQuiver L hL) v (advFin hL v lov) ov := cycleArcWalk_isWalk hL v lov
    have hq_w : IsWalk (cycleQuiver L hL) (advFin hL v lov) (advFin hL v l₂) q := by
      have := cycleArcWalk_isWalk hL (advFin hL v lov) (l₂ - lov)
      rwa [advFin_add, h2_eq] at this
    have hpov : p ++ ov = cycleArcWalk hL u l₁ := by
      calc cycleArcWalk hL u (l₁ - lov) ++ cycleArcWalk hL v lov
          = cycleArcWalk hL u (l₁ - lov) ++ cycleArcWalk hL (advFin hL u (l₁ - lov)) lov := by rw [hv_eq]
        _ = cycleArcWalk hL u (l₁ - lov + lov) := (cycleArcWalk_append hL u (l₁ - lov) lov).symm
        _ = cycleArcWalk hL u l₁ := by rw [h1_eq]
    have hovq : ov ++ q = cycleArcWalk hL v l₂ := by
      dsimp only [ov, q]; rw [← cycleArcWalk_append, h2_eq]
    have hpovq : p ++ (ov ++ q) = cycleArcWalk hL u (l₁ + l₂ - lov) := by
      rw [hovq]
      calc cycleArcWalk hL u (l₁ - lov) ++ cycleArcWalk hL v l₂
          = cycleArcWalk hL u (l₁ - lov) ++ cycleArcWalk hL (advFin hL u (l₁ - lov)) l₂ := by rw [hv_eq]
        _ = cycleArcWalk hL u (l₁ - lov + l₂) := (cycleArcWalk_append hL u (l₁ - lov) l₂).symm
        _ = cycleArcWalk hL u (l₁ + l₂ - lov) := by congr 1; omega
    have hadv_end : advFin hL v l₂ = advFin hL u (l₁ + l₂ - lov) := by
      rw [← hv_eq, advFin_add]; congr 1; omega
    have h1_eq_M : walkMat M₁ (p ++ ov) (hp_w.append hov_w) = walkMat M₂ (p ++ ov) (hp_w.append hov_w) := by
      have htr : ∀ M : QuiverRep (cycleQuiver L hL) D,
          walkMat M (p ++ ov) (hp_w.append hov_w) =
          hend ▸ walkMat M (cycleArcWalk hL u l₁) (cycleArcWalk_isWalk hL u l₁) := fun M =>
        (walkMat_cycleArcWalk_cast hL M _ _ hend hpov.symm).symm
      rw [htr M₁, htr M₂, ih₁]
    have h2_eq_M : walkMat M₁ (ov ++ q) (hov_w.append hq_w) = walkMat M₂ (ov ++ q) (hov_w.append hq_w) := by
      rw [walkMat_congr M₁ _ (cycleArcWalk_isWalk hL v l₂) hovq,
          walkMat_congr M₂ _ (cycleArcWalk_isWalk hL v l₂) hovq, ih₂]
    obtain ⟨G, hG⟩ := exists_generalized_inverse (walkMat M₁ ov hov_w)
    have hG2 : walkMat M₂ ov hov_w * G * walkMat M₂ ov hov_w = walkMat M₂ ov hov_w := by rwa [← ihov]
    have hmid : walkMat M₁ (p ++ (ov ++ q)) (hp_w.append (hov_w.append hq_w)) =
        walkMat M₂ (p ++ (ov ++ q)) (hp_w.append (hov_w.append hq_w)) := by
      calc walkMat M₁ (p ++ (ov ++ q)) (hp_w.append (hov_w.append hq_w))
          = walkMat M₁ p hp_w * (walkMat M₁ ov hov_w * walkMat M₁ q hq_w) := by
            rw [walkMat_append M₁ hp_w (hov_w.append hq_w), walkMat_append M₁ hov_w hq_w]
        _ = walkMat M₁ p hp_w * ((walkMat M₁ ov hov_w * G * walkMat M₁ ov hov_w) * walkMat M₁ q hq_w) := by
            rw [hG]
        _ = (walkMat M₁ p hp_w * walkMat M₁ ov hov_w) * G * (walkMat M₁ ov hov_w * walkMat M₁ q hq_w) := by
            simp only [Matrix.mul_assoc]
        _ = walkMat M₁ (p ++ ov) (hp_w.append hov_w) * G * walkMat M₁ (ov ++ q) (hov_w.append hq_w) := by
            rw [walkMat_append M₁ hp_w hov_w, walkMat_append M₁ hov_w hq_w]
        _ = walkMat M₂ (p ++ ov) (hp_w.append hov_w) * G * walkMat M₂ (ov ++ q) (hov_w.append hq_w) := by
            rw [h1_eq_M, h2_eq_M]
        _ = walkMat M₂ p hp_w * ((walkMat M₂ ov hov_w * G * walkMat M₂ ov hov_w) * walkMat M₂ q hq_w) := by
            rw [walkMat_append M₂ hp_w hov_w, walkMat_append M₂ hov_w hq_w]; simp only [Matrix.mul_assoc]
        _ = walkMat M₂ p hp_w * (walkMat M₂ ov hov_w * walkMat M₂ q hq_w) := by rw [hG2]
        _ = walkMat M₂ (p ++ (ov ++ q)) (hp_w.append (hov_w.append hq_w)) := by
            rw [walkMat_append M₂ hp_w (hov_w.append hq_w), walkMat_append M₂ hov_w hq_w]
    have hfin : ∀ M : QuiverRep (cycleQuiver L hL) D,
        walkMat M (cycleArcWalk hL u (l₁ + l₂ - lov)) (cycleArcWalk_isWalk hL u (l₁ + l₂ - lov)) =
        hadv_end ▸ walkMat M (p ++ (ov ++ q)) (hp_w.append (hov_w.append hq_w)) := fun M =>
      (walkMat_cycleArcWalk_cast hL M _ _ hadv_end hpovq).symm
    rw [hfin M₁, hfin M₂, hmid]

private lemma isWalk_tgt_cast {Q : FinQuiver} {u v₁ v₂ : Q.V} {w : List Q.E}
    (hv : v₁ = v₂) (h : IsWalk Q u v₁ w) : IsWalk Q u v₂ w := hv ▸ h

private lemma walkMat_singleton {Q : FinQuiver} {D : Q.V → Type}
    [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    (M : QuiverRep Q D) (e : Q.E) :
    walkMat M [e] ⟨rfl, rfl⟩ = M e := by
  change M e * (1 : Matrix (D (Q.tgt e)) (D (Q.tgt e)) ℝ) = M e
  exact Matrix.mul_one (M e)

/-- Soundness of `ArcTNGenInvDerives` on arbitrary representations of `cycleQuiver L hL`. -/
theorem arcTNGenInv_cycle_sound {L : ℕ} (hL : 1 ≤ L) {𝒜 : Finset (Fin L × ℕ)}
    {D : Fin L → Type} [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
    {M₁ M₂ : QuiverRep (cycleQuiver L hL) D}
    (heq : ∀ a ∈ 𝒜, 1 ≤ a.2 →
      walkMat M₁ (cycleArcWalk hL a.1 a.2) (cycleArcWalk_isWalk hL a.1 a.2) =
      walkMat M₂ (cycleArcWalk hL a.1 a.2) (cycleArcWalk_isWalk hL a.1 a.2))
    (h : ArcTNGenInvDerives L hL 𝒜) :
    (walkMat M₁ (cycleArcWalk hL ⟨0, by omega⟩ L)
      (isWalk_tgt_cast (advFin_self hL ⟨0, by omega⟩) (cycleArcWalk_isWalk hL ⟨0, by omega⟩ L))).trace =
    (walkMat M₂ (cycleArcWalk hL ⟨0, by omega⟩ L)
      (isWalk_tgt_cast (advFin_self hL ⟨0, by omega⟩) (cycleArcWalk_isWalk hL ⟨0, by omega⟩ L))).trace := by
  have hrot_tr : ∀ (M : QuiverRep (cycleQuiver L hL) D) (r : Fin L),
      (walkMat M (cycleArcWalk hL ⟨0, by omega⟩ L)
        (isWalk_tgt_cast (advFin_self hL ⟨0, by omega⟩) (cycleArcWalk_isWalk hL ⟨0, by omega⟩ L))).trace =
      (walkMat M (cycleArcWalk hL r L)
        (isWalk_tgt_cast (advFin_self hL r) (cycleArcWalk_isWalk hL r L))).trace := by
    intro M r
    have hadv0r : advFin hL ⟨0, by omega⟩ r.val = r := by ext; simp [advFin, Nat.mod_eq_of_lt r.2]
    have hadvr0 : advFin hL r (L - r.val) = ⟨0, by omega⟩ := by
      ext; simp only [advFin]; rw [Nat.add_sub_cancel' (le_of_lt r.2), Nat.mod_self]
    let p := cycleArcWalk hL ⟨0, by omega⟩ r.val
    let q := cycleArcWalk hL r (L - r.val)
    have hp : IsWalk (cycleQuiver L hL) ⟨0, by omega⟩ r p :=
      isWalk_tgt_cast hadv0r (cycleArcWalk_isWalk hL ⟨0, by omega⟩ r.val)
    have hq : IsWalk (cycleQuiver L hL) r ⟨0, by omega⟩ q :=
      isWalk_tgt_cast hadvr0 (cycleArcWalk_isWalk hL r (L - r.val))
    have hpq : p ++ q = cycleArcWalk hL ⟨0, by omega⟩ L := by
      calc cycleArcWalk hL ⟨0, by omega⟩ r.val ++ cycleArcWalk hL r (L - r.val)
          = cycleArcWalk hL ⟨0, by omega⟩ r.val ++
              cycleArcWalk hL (advFin hL ⟨0, by omega⟩ r.val) (L - r.val) := by rw [hadv0r]
        _ = cycleArcWalk hL ⟨0, by omega⟩ (r.val + (L - r.val)) :=
              (cycleArcWalk_append hL ⟨0, by omega⟩ r.val (L - r.val)).symm
        _ = cycleArcWalk hL ⟨0, by omega⟩ L := by rw [Nat.add_sub_cancel' (le_of_lt r.2)]
    have hqp : q ++ p = cycleArcWalk hL r L := by
      calc cycleArcWalk hL r (L - r.val) ++ cycleArcWalk hL ⟨0, by omega⟩ r.val
          = cycleArcWalk hL r (L - r.val) ++
              cycleArcWalk hL (advFin hL r (L - r.val)) r.val := by rw [hadvr0]
        _ = cycleArcWalk hL r (L - r.val + r.val) :=
              (cycleArcWalk_append hL r (L - r.val) r.val).symm
        _ = cycleArcWalk hL r L := by rw [Nat.sub_add_cancel (le_of_lt r.2)]
    rw [walkMat_congr M _ (hp.append hq) hpq.symm, walkMat_congr M _ (hq.append hp) hqp.symm,
      walkMat_append M hp hq, walkMat_append M hq hp, Matrix.trace_mul_comm]
  cases h with
  | @direct r hK =>
    rw [hrot_tr M₁ r, hrot_tr M₂ r]
    have htr : ∀ (v : Fin L) (hv : v = r)
        (hwv : IsWalk (cycleQuiver L hL) r v (cycleArcWalk hL r L)),
        walkMat M₁ (cycleArcWalk hL r L) hwv = walkMat M₂ (cycleArcWalk hL r L) hwv →
        walkMat M₁ (cycleArcWalk hL r L) (isWalk_tgt_cast hv hwv) =
        walkMat M₂ (cycleArcWalk hL r L) (isWalk_tgt_cast hv hwv) := by
      rintro _ rfl _ hEq; exact hEq
    rw [htr _ (advFin_self hL r) _ (arcKnown_cycle_sound hL heq hK)]
  | @nilp r l hK₁ hK₂ =>
    rw [hrot_tr M₁ r, hrot_tr M₂ r]
    let k : ℕ := l / L
    let m : ℕ := l % L
    have hlm : k * L + m = l := by dsimp only [k, m]; rw [mul_comm]; exact Nat.div_add_mod l L
    have hm_lt : m < L := Nat.mod_lt l (by omega)
    let A := cycleArcWalk hL r m
    let B := cycleArcWalk hL (advFin hL r m) (L - m)
    have hA : IsWalk (cycleQuiver L hL) r (advFin hL r m) A := cycleArcWalk_isWalk hL r m
    have hadvB : advFin hL (advFin hL r m) (L - m) = r := by
      rw [advFin_add, Nat.add_sub_cancel' (le_of_lt hm_lt), advFin_self]
    have hB : IsWalk (cycleQuiver L hL) (advFin hL r m) r B :=
      isWalk_tgt_cast hadvB (cycleArcWalk_isWalk hL (advFin hL r m) (L - m))
    have hAB : A ++ B = cycleArcWalk hL r L := by
      dsimp only [A, B]; rw [← cycleArcWalk_append, Nat.add_sub_cancel' (le_of_lt hm_lt)]
    have ht_adv : ∀ t : ℕ, advFin hL r (t * L + m) = advFin hL r m := fun t => by
      rw [← advFin_add]
      have : advFin hL r (t * L) = r := by
        ext; simp [advFin, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
      rw [this]
    have hpow : ∀ (M : QuiverRep (cycleQuiver L hL) D) (t : ℕ),
        walkMat M (cycleArcWalk hL r (t * L + m))
          (isWalk_tgt_cast (ht_adv t) (cycleArcWalk_isWalk hL r (t * L + m))) =
        (walkMat M A hA * walkMat M B hB) ^ t * walkMat M A hA := by
      intro M t
      induction t with
      | zero =>
        rw [pow_zero, Matrix.one_mul]
        exact walkMat_congr M _ hA (by simp [A])
      | succ t ih =>
        have htr_w : cycleArcWalk hL r ((t + 1) * L + m) =
            cycleArcWalk hL r L ++ cycleArcWalk hL r (t * L + m) := by
          have heq1 : (t + 1) * L + m = L + (t * L + m) := by ring
          rw [heq1, cycleArcWalk_append, advFin_self]
        have hC : IsWalk (cycleQuiver L hL) r r (cycleArcWalk hL r L) :=
          isWalk_tgt_cast (advFin_self hL r) (cycleArcWalk_isWalk hL r L)
        have htail : IsWalk (cycleQuiver L hL) r (advFin hL r m) (cycleArcWalk hL r (t * L + m)) :=
          isWalk_tgt_cast (ht_adv t) (cycleArcWalk_isWalk hL r (t * L + m))
        rw [walkMat_congr M _ (hC.append htail) htr_w, walkMat_append M hC htail, ih,
          walkMat_congr M hC (hA.append hB) hAB.symm, walkMat_append M hA hB,
          pow_succ']
        simp only [Matrix.mul_assoc]
    have hAB_tr : ∀ M : QuiverRep (cycleQuiver L hL) D,
        (walkMat M (cycleArcWalk hL r L)
          (isWalk_tgt_cast (advFin_self hL r) (cycleArcWalk_isWalk hL r L))).trace =
        (walkMat M A hA * walkMat M B hB).trace := fun M => by
      rw [walkMat_congr M _ (hA.append hB) hAB.symm, walkMat_append M hA hB]
    rw [hAB_tr M₁, hAB_tr M₂]
    have htr_eq : ∀ (len₁ len₂ : ℕ) (hlen : len₁ = len₂)
        (v₁ : Fin L) (hv : v₁ = advFin hL r m)
        (hw1 : IsWalk (cycleQuiver L hL) r v₁ (cycleArcWalk hL r len₂))
        (hw2 : IsWalk (cycleQuiver L hL) r (advFin hL r m) (cycleArcWalk hL r len₁)),
        walkMat M₁ (cycleArcWalk hL r len₂) hw1 = walkMat M₂ (cycleArcWalk hL r len₂) hw1 →
        walkMat M₁ (cycleArcWalk hL r len₁) hw2 = walkMat M₂ (cycleArcWalk hL r len₁) hw2 := by
      rintro _ _ rfl _ rfl _ _ hEq; exact hEq
    have hk1_eq : (walkMat M₁ A hA * walkMat M₁ B hB) ^ k * walkMat M₁ A hA =
        (walkMat M₂ A hA * walkMat M₂ B hB) ^ k * walkMat M₂ A hA := by
      rw [← hpow M₁ k, ← hpow M₂ k]
      have hl_adv : advFin hL r l = advFin hL r m := by rw [← hlm]; exact ht_adv k
      exact htr_eq (k * L + m) l hlm (advFin hL r l) hl_adv _ _ (arcKnown_cycle_sound hL heq hK₁)
    have hk2_eq : (walkMat M₁ A hA * walkMat M₁ B hB) ^ (k + 1) * walkMat M₁ A hA =
        (walkMat M₂ A hA * walkMat M₂ B hB) ^ (k + 1) * walkMat M₂ A hA := by
      rw [← hpow M₁ (k + 1), ← hpow M₂ (k + 1)]
      have hlm2 : (k + 1) * L + m = l + L := by
        have : (k + 1) * L + m = (k * L + m) + L := by ring
        rw [this, hlm]
      have hl_adv : advFin hL r (l + L) = advFin hL r m := by rw [← hlm2]; exact ht_adv (k + 1)
      exact htr_eq ((k + 1) * L + m) (l + L) hlm2 (advFin hL r (l + L)) hl_adv _ _
        (arcKnown_cycle_sound hL heq hK₂)
    exact nilpotent_quotient_trace_id (walkMat M₁ A hA) (walkMat M₂ A hA)
      (walkMat M₁ B hB) (walkMat M₂ B hB) k hk1_eq hk2_eq

/-- Convert ANY `SignedDAGModel (cycleDAG L hL) I` (at fixed sink value `obs (cycleSink L)`)
into a `QuiverRep (cycleQuiver L hL1)` with ZERO dependent `cast`s! -/
private noncomputable def blockCycleRep {L : ℕ} (hL : 2 ≤ L) {I : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) I) (obs : ObsAssign I) :
    QuiverRep (cycleQuiver L (by omega)) (fun r : Fin L => I.Dom ⟨r.val, Nat.lt_succ_of_lt r.2⟩) :=
  fun e => Matrix.of fun x y =>
    let u : Fin (L + 1) := ⟨e.val, Nat.lt_succ_of_lt e.2⟩
    let v : Fin (L + 1) := ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩
    let o' := Function.update (Function.update obs u x) v y
    if e.val + 1 < L then T.f v o'
    else T.f v o' * T.f (cycleSink L) o'

private lemma blockCycleRep_eval_lt {L : ℕ} (hL : 2 ≤ L) {I : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) I) (obs o : ObsAssign I)
    (e : Fin L) (he : e.val + 1 < L) :
    T.f ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩ o =
      blockCycleRep hL T obs e (o ⟨e.val, Nat.lt_succ_of_lt e.2⟩)
        (o ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩) := by
  dsimp only [blockCycleRep, Matrix.of_apply]
  rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
  have hmod : (advFin (by omega) e 1).val = e.val + 1 := Nat.mod_eq_of_lt he
  have hne : (⟨e.val, Nat.lt_succ_of_lt e.2⟩ : Fin (L + 1)) ≠
      ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  refine T.f_local _ o _ ?_ ?_
  · rw [Function.update_self]
  · intro w hw
    rcases hw with h1 | ⟨_, h2⟩
    · have hw_eq : w = ⟨e.val, Nat.lt_succ_of_lt e.2⟩ := Fin.ext (by dsimp only at h1 ⊢; omega)
      rw [hw_eq, Function.update_of_ne hne, Function.update_self]
    · dsimp only at h2; omega

private lemma blockCycleRep_eval_last {L : ℕ} (hL : 2 ≤ L) {I : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) I) (obs o : ObsAssign I)
    (e : Fin L) (he : ¬ (e.val + 1 < L)) (hobsL : o (cycleSink L) = obs (cycleSink L)) :
    T.f ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩ o *
        T.f (cycleSink L) o =
      blockCycleRep hL T obs e (o ⟨e.val, Nat.lt_succ_of_lt e.2⟩)
        (o ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩) := by
  dsimp only [blockCycleRep, Matrix.of_apply]
  rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
  have he_val : e.val = L - 1 := by have := e.2; omega
  have hmod : (advFin (by omega) e 1).val = 0 := by
    simp only [advFin]; have : e.val + 1 = L := by omega
    rw [this, Nat.mod_self]
  have hne0 : (⟨e.val, Nat.lt_succ_of_lt e.2⟩ : Fin (L + 1)) ≠
      ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hneL1 : cycleSink L ≠
      (⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩ : Fin (L + 1)) := by
    intro h; have := congrArg Fin.val h; dsimp only [cycleSink] at this; omega
  have hneL2 : cycleSink L ≠ (⟨e.val, Nat.lt_succ_of_lt e.2⟩ : Fin (L + 1)) := by
    intro h; have := congrArg Fin.val h; dsimp only [cycleSink] at this; omega
  congr 1
  · refine T.f_local _ o _ ?_ ?_
    · rw [Function.update_self]
    · intro w hw
      rcases hw with h1 | ⟨_, h2⟩
      · dsimp only at h1; omega
      · dsimp only at h2; omega
  · refine T.f_local (cycleSink L) o _ ?_ ?_
    · rw [Function.update_of_ne hneL1, Function.update_of_ne hneL2, hobsL]
    · intro w hw
      rcases hw with h1 | ⟨h0, _⟩
      · have hw_eq : w = ⟨e.val, Nat.lt_succ_of_lt e.2⟩ :=
          Fin.ext (by dsimp only [cycleSink] at h1 ⊢; omega)
        rw [hw_eq, Function.update_of_ne hne0, Function.update_self]
      · have hw_eq : w = ⟨(advFin (by omega) e 1).val, Nat.lt_succ_of_lt (advFin (by omega) e 1).2⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hw_eq, Function.update_self]

/-- Collapsing a single-variable marginalization sum over `AgreeOn (insert v S)`. -/
private lemma sum_agreeOn_insert {V : Type} [Fintype V] [DecidableEq V]
    {I : ObsDomain V} (S : Finset V) (v : V) (hv : v ∉ S)
    (o : ObsAssign I) (F : ObsAssign I → ℝ) :
    ∑ x : I.Dom v,
      ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (insert v S) o' (Function.update o v x)), F o' =
    ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I => AgreeOn S o' o), F o' := by
  have hsig :
      (∑ x : I.Dom v,
        ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (insert v S) o' (Function.update o v x)), F o') =
      ∑ p ∈ Finset.univ.sigma (fun x : I.Dom v =>
        Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (insert v S) o' (Function.update o v x))), F p.2 :=
    (Finset.sum_sigma (Finset.univ : Finset (I.Dom v))
      (fun x : I.Dom v => Finset.univ.filter (fun o' : ObsAssign I => AgreeOn (insert v S) o' (Function.update o v x)))
      (fun p => F p.2)).symm
  rw [hsig]
  refine Finset.sum_bij (fun p _ => p.2)
    (fun p hp => by
      have hag := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => ?_⟩
      have hwne : w ≠ v := fun h => hv (h ▸ hw)
      rw [hag w (Finset.mem_insert_of_mem hw), Function.update_of_ne hwne])
    (fun p₁ hp₁ p₂ hp₂ hEq => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2 v (Finset.mem_insert_self v S)
      have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2 v (Finset.mem_insert_self v S)
      rw [Function.update_self] at h1 h2
      have hx : p₁.1 = p₂.1 := by rw [← h1, hEq, h2]
      cases p₁; cases p₂; dsimp only at hx hEq; subst hx; subst hEq; rfl)
    (fun o' ho' => by
      have hag := (Finset.mem_filter.mp ho').2
      refine ⟨⟨o' v, o'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · rw [Function.update_self]
      · have hwne : w ≠ v := fun h => hv (h ▸ hwS)
        dsimp only
        rw [Function.update_of_ne hwne, hag w hwS])
    (fun _ _ => rfl)

private lemma walkMat_blockCycleRep_tgt_eq {L : ℕ} (hL : 2 ≤ L) {I : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) I) (obs : ObsAssign I)
    {u v₁ v₂ : Fin L} {w : List (Fin L)} (hv : v₁ = v₂)
    (hw : IsWalk (cycleQuiver L (by omega)) u v₁ w)
    (x : I.Dom ⟨u.val, Nat.lt_succ_of_lt u.2⟩) (o : ObsAssign I) :
    walkMat (blockCycleRep hL T obs) w (isWalk_tgt_cast hv hw) x (o ⟨v₂.val, Nat.lt_succ_of_lt v₂.2⟩) =
    walkMat (blockCycleRep hL T obs) w hw x (o ⟨v₁.val, Nat.lt_succ_of_lt v₁.2⟩) := by
  subst hv; rfl

/-- Exact evaluation of `walkMat (blockCycleRep hL T obs)` on ANY proper arc (`1 ≤ steps < L`)
as the partial-scope query `T.QXY (cycleBlockArcQuery L i j).1 (cycleBlockArcQuery L i j).2 o`! -/
private lemma walkMat_blockCycleRep_eq_QXY {L : ℕ} (hL : 2 ≤ L) {I : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) I) (obs : ObsAssign I) :
    ∀ (steps : ℕ) (_ : 1 ≤ steps) (_ : steps < L) (i : Fin L) (o : ObsAssign I),
      o (cycleSink L) = obs (cycleSink L) →
      let j : Fin L := advFin (by omega) i steps
      walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) i steps)
          (cycleArcWalk_isWalk (by omega) i steps)
          (o ⟨i.val, Nat.lt_succ_of_lt i.2⟩) (o ⟨j.val, Nat.lt_succ_of_lt j.2⟩) =
        T.QXY (cycleBlockArcQuery L i j).1 (cycleBlockArcQuery L i j).2 o := by
  intro steps
  induction steps with
  | zero => intro h1; omega
  | succ s ih =>
    intro _ hsL i o hoL
    dsimp only
    let j : Fin L := advFin (by omega) i (s + 1)
    cases s with
    | zero =>
      -- Base case `steps = 1`: `X ∪ Y = Finset.univ`, zero summed variables!
      have hwalk1 : cycleArcWalk (by omega) i 1 = [i] := by
        rw [cycleArcWalk_cons]; simp [cycleArcWalk]
      have hval : walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) i 1)
          (cycleArcWalk_isWalk (by omega) i 1)
          (o ⟨i.val, Nat.lt_succ_of_lt i.2⟩) (o ⟨j.val, Nat.lt_succ_of_lt j.2⟩) =
          blockCycleRep hL T obs i (o ⟨i.val, Nat.lt_succ_of_lt i.2⟩) (o ⟨j.val, Nat.lt_succ_of_lt j.2⟩) := by
        have h1 : IsWalk (cycleQuiver L (by omega)) i (advFin (by omega) i 1) [i] := ⟨rfl, rfl⟩
        rw [walkMat_congr (blockCycleRep hL T obs) _ h1 hwalk1, walkMat_singleton]
      rw [hval]
      have hXY_univ : (cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2 = Finset.univ := by
        ext v
        simp only [cycleBlockArcQuery, cycleBlockArcX, cycleBlockArcP, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
        by_cases hi1 : i.val + 1 < L
        · have hjval : j.val = i.val + 1 := Nat.mod_eq_of_lt hi1
          have hlt : i.val < j.val := by omega
          simp only [hlt, ↓reduceIte]
          simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.ext_iff, hjval]
          omega
        · have hiL : i.val + 1 = L := by have := i.2; omega
          have hj0 : j.val = 0 := by dsimp only [j, advFin]; rw [hiL, Nat.mod_self]
          have hnlt : ¬ (i.val < j.val) := by omega
          simp only [hnlt, ↓reduceIte]
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, cycleSink, Fin.ext_iff, hj0]
          have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
          omega
      unfold SignedDAGModel.QXY
      rw [Finset.sum_eq_single o]
      · have hP_eq : Finset.univ \ (cycleBlockArcQuery L i j).2 = cycleBlockArcP L i j := by
          ext v; simp [cycleBlockArcQuery]
        rw [hP_eq]
        by_cases hi1 : i.val + 1 < L
        · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hi1
          have hjval : j.val = i.val + 1 := hmod
          have hlt : i.val < j.val := by omega
          have hP_sing : cycleBlockArcP L i j =
              {⟨(advFin (by omega) i 1).val, Nat.lt_succ_of_lt (advFin (by omega) i 1).2⟩} := by
            ext v
            simp only [cycleBlockArcP, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, Fin.ext_iff]
            rw [hjval]; omega
          rw [hP_sing, Finset.prod_singleton, blockCycleRep_eval_lt hL T obs o i hi1]
        · have hiL : i.val = L - 1 := by have := i.2; omega
          have hmod : (i.val + 1) % L = 0 := by
            have : i.val + 1 = L := by omega
            rw [this, Nat.mod_self]
          have hj0 : j.val = 0 := hmod
          have hnlt : ¬ (i.val < j.val) := by omega
          have hP_pair : cycleBlockArcP L i j =
              {⟨(advFin (by omega) i 1).val, Nat.lt_succ_of_lt (advFin (by omega) i 1).2⟩, cycleSink L} := by
            ext v
            simp only [cycleBlockArcP, hnlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton, cycleSink, Fin.ext_iff]
            have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
            rw [hj0]; omega
          have hne0L : (⟨(advFin (by omega) i 1).val, Nat.lt_succ_of_lt (advFin (by omega) i 1).2⟩ : Fin (L + 1)) ≠
              cycleSink L := by
            intro h; have := congrArg Fin.val h; simp [cycleSink, advFin, hmod] at this; omega
          rw [hP_pair, Finset.prod_pair hne0L, blockCycleRep_eval_last hL T obs o i hi1 hoL]
      · intro o' ho' hne
        exfalso; apply hne; funext v
        exact (Finset.mem_filter.mp ho').2 v (hXY_univ ▸ Finset.mem_univ v)
      · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ o, fun _ _ => rfl⟩)
    | succ s' =>
      -- Inductive step `steps = s' + 2`: factor out the first edge `i → k`, apply IH on `(k, s' + 1)`,
      -- and collapse the `∑ x : I.Dom v_k` marginalization with `sum_agreeOn_insert`!
      let k : Fin L := advFin (by omega) i 1
      let v_k : Fin (L + 1) := ⟨k.val, Nat.lt_succ_of_lt k.2⟩
      let v_i : Fin (L + 1) := ⟨i.val, Nat.lt_succ_of_lt i.2⟩
      let v_j : Fin (L + 1) := ⟨j.val, Nat.lt_succ_of_lt j.2⟩
      have hj_eq : advFin (by omega) k (s' + 1) = j := by
        dsimp only [j, k]; rw [advFin_add]; congr 1; omega
      have hkj_ne : k ≠ j := by
        intro h
        have hval := congrArg Fin.val (hj_eq.trans h.symm)
        simp only [advFin] at hval
        have hmod : (s' + 1) % L = 0 := by
          have h1 : ((k.val + (s' + 1)) % L + (L - k.val)) % L = (k.val + (L - k.val)) % L := by
            rw [hval]
          rw [Nat.mod_add_mod] at h1
          have ha : k.val + (s' + 1) + (L - k.val) = (s' + 1) + L := by have := k.2; omega
          have hb : k.val + (L - k.val) = L := by have := k.2; omega
          rw [ha, hb, Nat.add_mod_right, Nat.mod_self] at h1; exact h1
        rw [Nat.mod_eq_of_lt (by omega : s' + 1 < L)] at hmod; omega
      have hvk_ne_vj : v_k ≠ v_j := fun h =>
        hkj_ne (Fin.ext (show k.val = j.val from congrArg (Fin.val : Fin (L + 1) → ℕ) h))
      have hvk_ne_L : v_k ≠ cycleSink L := by
        intro h; have := congrArg Fin.val h; dsimp only [v_k, cycleSink] at this; have := k.2; omega
      -- Expand `walkMat` on `i :: cycleArcWalk k (s' + 1)`!
      have hcons := cycleArcWalk_cons (by omega) i (s' + 1)
      have hw_tail : IsWalk (cycleQuiver L (by omega)) k j (cycleArcWalk (by omega) k (s' + 1)) :=
        isWalk_tgt_cast hj_eq (cycleArcWalk_isWalk (by omega) k (s' + 1))
      have hwalk_eq : walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) i (s' + 2))
            (cycleArcWalk_isWalk (by omega) i (s' + 2)) (o v_i) (o v_j) =
          ∑ x : I.Dom v_k,
            blockCycleRep hL T obs i (o v_i) x *
            walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) k (s' + 1)) hw_tail x (o v_j) := by
        have hw_cons : IsWalk (cycleQuiver L (by omega)) i j (i :: cycleArcWalk (by omega) k (s' + 1)) :=
          ⟨rfl, hw_tail⟩
        rw [walkMat_congr (blockCycleRep hL T obs) _ hw_cons hcons]
        dsimp only [walkMat]
        rw [Matrix.mul_apply]
      change walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) i (s' + 2))
          (cycleArcWalk_isWalk (by omega) i (s' + 2)) (o v_i) (o v_j) = _
      rw [hwalk_eq]
      -- Apply IH to each `x : I.Dom v_k` at `o_x := Function.update o v_k x`!
      have hih_step : ∀ x : I.Dom v_k,
          walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) k (s' + 1)) hw_tail x (o v_j) =
          T.QXY (cycleBlockArcQuery L k j).1 (cycleBlockArcQuery L k j).2 (Function.update o v_k x) := by
        intro x
        have hoxL : Function.update o v_k x (cycleSink L) = obs (cycleSink L) := by
          rw [Function.update_of_ne hvk_ne_L.symm, hoL]
        have h1 := walkMat_blockCycleRep_tgt_eq hL T obs hj_eq
          (cycleArcWalk_isWalk (by omega) k (s' + 1)) x (Function.update o v_k x)
        rw [Function.update_of_ne hvk_ne_vj.symm] at h1
        have hih := ih (by omega) (by omega) k (Function.update o v_k x) hoxL
        dsimp only at hih
        have hself : Function.update o v_k x ⟨k.val, Nat.lt_succ_of_lt k.2⟩ = x :=
          Function.update_self v_k x o
        rw [hself] at hih
        rw [h1, hih, hj_eq]
      simp_rw [hih_step]
      -- Characterize the vertex membership relations between `(k, j)` and `(i, j)`!
      have hne_i_j : i.val ≠ j.val := by
        intro h
        have hval : (i.val + (s' + 2)) % L = i.val := h.symm
        have hmod : (s' + 2) % L = 0 := by
          have h1 : ((i.val + (s' + 2)) % L + (L - i.val)) % L = (i.val + (L - i.val)) % L := by
            rw [hval]
          rw [Nat.mod_add_mod] at h1
          have ha : i.val + (s' + 2) + (L - i.val) = (s' + 2) + L := by have := i.2; omega
          have hb : i.val + (L - i.val) = L := by have := i.2; omega
          rw [ha, hb, Nat.add_mod_right, Nat.mod_self] at h1; exact h1
        rw [Nat.mod_eq_of_lt hsL] at hmod; omega
      have hne_k_j : k.val ≠ j.val := fun h => hkj_ne (Fin.ext h)
      have hne_i_k : i.val ≠ k.val := by
        dsimp only [k, advFin]
        by_cases hi1 : i.val + 1 < L
        · rw [Nat.mod_eq_of_lt hi1]; omega
        · have : i.val + 1 = L := by have := i.2; omega
          rw [this, Nat.mod_self]; omega
      have hvi_in : v_i ∈ (cycleBlockArcQuery L k j).1 ∪ (cycleBlockArcQuery L k j).2 := by
        simp only [cycleBlockArcQuery, cycleBlockArcP, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        right
        by_cases hi1 : i.val + 1 < L
        · have hkval : k.val = i.val + 1 := Nat.mod_eq_of_lt hi1
          by_cases hkj : k.val < j.val
          · simp only [hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, v_i]; omega
          · simp only [hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, v_i]; omega
        · have hiL : i.val = L - 1 := by have := i.2; omega
          have hk0 : k.val = 0 := by
            dsimp only [k, advFin]; have : i.val + 1 = L := by omega
            rw [this, Nat.mod_self]
          have hjL : j.val < L := j.2
          have hkj : k.val < j.val := by omega
          simp only [hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, v_i]; omega
      have hvk_in : v_k ∈ (cycleBlockArcQuery L k j).1 ∪ (cycleBlockArcQuery L k j).2 := by
        simp only [cycleBlockArcQuery, cycleBlockArcP, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        right
        by_cases hkj : k.val < j.val
        · simp only [hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, v_k]; omega
        · simp only [hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, v_k]; omega
      have hL_in : cycleSink L ∈ (cycleBlockArcQuery L k j).1 ∪ (cycleBlockArcQuery L k j).2 := by
        simp only [cycleBlockArcQuery, cycleBlockArcX, cycleBlockArcP, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases hkj : k.val < j.val
        · right; simp only [hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, cycleSink]
          have := j.2; omega
        · left; simp only [hkj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, or_true]
      have hvk_notin : v_k ∉ (cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2 := by
        simp only [cycleBlockArcQuery, cycleBlockArcX, cycleBlockArcP, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, not_or, not_not]
        by_cases hi1 : i.val + 1 < L
        · have hkval : k.val = i.val + 1 := Nat.mod_eq_of_lt hi1
          by_cases hij : i.val < j.val
          · simp only [hij, ↓reduceIte, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
              true_and, v_k, Fin.ext_iff]
            omega
          · simp only [hij, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, cycleSink, v_k, Fin.ext_iff]
            have := k.2; omega
        · have hiL : i.val = L - 1 := by have := i.2; omega
          have hk0 : k.val = 0 := by
            dsimp only [k, advFin]; have : i.val + 1 = L := by omega
            rw [this, Nat.mod_self]
          have hjL : j.val < L := j.2
          have hnij : ¬ (i.val < j.val) := by omega
          simp only [hnij, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_univ, true_and, cycleSink, v_k, Fin.ext_iff]
          omega
      have hXY_ins : (cycleBlockArcQuery L k j).1 ∪ (cycleBlockArcQuery L k j).2 =
          insert v_k ((cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2) := by
        ext v
        simp only [cycleBlockArcQuery, cycleBlockArcX, cycleBlockArcP, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
        have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
        by_cases hi1 : i.val + 1 < L
        · have hkval : k.val = i.val + 1 := Nat.mod_eq_of_lt hi1
          by_cases hij : i.val < j.val
          · have hkj : k.val < j.val := by omega
            simp only [hij, hkj, ↓reduceIte, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, v_k, Fin.ext_iff]
            omega
          · have hnkj : ¬ (k.val < j.val) := by omega
            simp only [hij, hnkj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_filter, Finset.mem_univ, true_and, cycleSink, v_k, Fin.ext_iff]
            omega
        · have hiL : i.val = L - 1 := by have := i.2; omega
          have hk0 : k.val = 0 := by
            dsimp only [k, advFin]; have : i.val + 1 = L := by omega
            rw [this, Nat.mod_self]
          have hjL : j.val < L := j.2
          have hnij : ¬ (i.val < j.val) := by omega
          have hkj : k.val < j.val := by omega
          simp only [hnij, hkj, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_filter, Finset.mem_univ, true_and, cycleSink, v_k, Fin.ext_iff]
          omega
      -- Now pull `blockCycleRep` inside `T.QXY` and combine the product over `P_{i, j}`!
      unfold SignedDAGModel.QXY
      have hprod_comb : ∀ (x : I.Dom v_k),
          blockCycleRep hL T obs i (o v_i) x *
            (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
              AgreeOn ((cycleBlockArcQuery L k j).1 ∪ (cycleBlockArcQuery L k j).2) o' (Function.update o v_k x)),
              ∏ v ∈ Finset.univ \ (cycleBlockArcQuery L k j).2, T.f v o') =
          ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
            AgreeOn (insert v_k ((cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2)) o' (Function.update o v_k x)),
            ∏ v ∈ Finset.univ \ (cycleBlockArcQuery L i j).2, T.f v o' := by
        intro x
        rw [Finset.mul_sum, hXY_ins]
        apply Finset.sum_congr rfl; intro o' ho'
        have hag := (Finset.mem_filter.mp ho').2
        have ho'_i : o' v_i = o v_i := by
          have h1 := hag v_i (hXY_ins ▸ hvi_in)
          have hne : v_i ≠ v_k := fun h =>
            hne_i_k (congrArg (Fin.val : Fin (L + 1) → ℕ) h)
          rwa [Function.update_of_ne hne] at h1
        have ho'_k : o' v_k = x := by
          have h1 := hag v_k (Finset.mem_insert_self _ _)
          rwa [Function.update_self] at h1
        have ho'_L : o' (cycleSink L) = obs (cycleSink L) := by
          have h1 := hag (cycleSink L) (hXY_ins ▸ hL_in)
          rw [Function.update_of_ne hvk_ne_L.symm, hoL] at h1; exact h1
        have hP_sdiff : ∀ (a b : Fin L), Finset.univ \ (cycleBlockArcQuery L a b).2 = cycleBlockArcP L a b :=
          fun a b => by ext v; simp [cycleBlockArcQuery]
        rw [hP_sdiff k j, hP_sdiff i j, ← ho'_i, ← ho'_k]
        by_cases hi1 : i.val + 1 < L
        · rw [← blockCycleRep_eval_lt hL T obs o' i hi1]
          have hP_ins : cycleBlockArcP L i j = insert v_k (cycleBlockArcP L k j) := by
            ext v
            have hkval : k.val = i.val + 1 := Nat.mod_eq_of_lt hi1
            by_cases hij : i.val < j.val
            · have hkj : k.val < j.val := by omega
              simp only [cycleBlockArcP, hij, hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, v_k, Fin.ext_iff]
              omega
            · have hnkj : ¬ (k.val < j.val) := by omega
              simp only [cycleBlockArcP, hij, hnkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                true_and, Finset.mem_insert, v_k, Fin.ext_iff]
              omega
          have hvk_notP : v_k ∉ cycleBlockArcP L k j := by
            by_cases hkj : k.val < j.val <;>
              simp only [cycleBlockArcP, hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                true_and, v_k] <;> omega
          rw [hP_ins, Finset.prod_insert hvk_notP]
        · rw [← blockCycleRep_eval_last hL T obs o' i hi1 ho'_L]
          have hiL : i.val = L - 1 := by have := i.2; omega
          have hk0 : k.val = 0 := by
            dsimp only [k, advFin]; have : i.val + 1 = L := by omega
            rw [this, Nat.mod_self]
          have hkj : k.val < j.val := by omega
          have hnij : ¬ (i.val < j.val) := by omega
          have hP_ins : cycleBlockArcP L i j = insert v_k (insert (cycleSink L) (cycleBlockArcP L k j)) := by
            ext v
            simp only [cycleBlockArcP, hnij, hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, cycleSink, v_k, Fin.ext_iff]
            have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
            have hjL : j.val < L := j.2
            omega
          have hL_notP : cycleSink L ∉ cycleBlockArcP L k j := by
            simp only [cycleBlockArcP, hkj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, cycleSink]
            have := j.2; omega
          have hvk_notP : v_k ∉ insert (cycleSink L) (cycleBlockArcP L k j) := by
            simp only [Finset.mem_insert, cycleBlockArcP, hkj, ↓reduceIte, Finset.mem_filter,
              Finset.mem_univ, true_and, cycleSink, v_k, Fin.ext_iff]
            omega
          rw [hP_ins, Finset.prod_insert hvk_notP, Finset.prod_insert hL_notP, mul_assoc]
      simp_rw [hprod_comb]
      exact sum_agreeOn_insert ((cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2)
        v_k hvk_notin o (fun o' => ∏ v ∈ Finset.univ \ (cycleBlockArcQuery L i j).2, T.f v o')

/-- Exact evaluation of the full-cycle trace of `blockCycleRep hL T obs` as `T.QXY {cycleSink L} ∅ obs`! -/
private lemma walkMat_blockCycleRep_trace_eq_QXY {L : ℕ} (hL : 2 ≤ L) {I : ObsDomain (Fin (L + 1))}
    (T : SignedDAGModel (cycleDAG L (by omega)) I) (obs : ObsAssign I) :
    (walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) ⟨0, by omega⟩ L)
        (isWalk_tgt_cast (advFin_self (by omega : 1 ≤ L) (⟨0, by omega⟩ : Fin L))
          (cycleArcWalk_isWalk (by omega) ⟨0, by omega⟩ L))).trace =
      T.QXY {cycleSink L} ∅ obs := by
  let z0 : Fin L := ⟨0, by omega⟩
  let z1 : Fin L := advFin (by omega) z0 1
  let v0 : Fin (L + 1) := ⟨0, by omega⟩
  let v1 : Fin (L + 1) := ⟨z1.val, Nat.lt_succ_of_lt z1.2⟩
  have hz1_val : z1.val = 1 := by dsimp only [z1, z0, advFin]; exact Nat.mod_eq_of_lt (by omega)
  have h01_ne : v0 ≠ v1 := by intro h; have := congrArg Fin.val h; dsimp only [v0, v1] at this; omega
  have h0L_ne : v0 ≠ cycleSink L := by intro h; have := congrArg Fin.val h; dsimp only [v0, cycleSink] at this; omega
  have h1L_ne : v1 ≠ cycleSink L := by intro h; have := congrArg Fin.val h; dsimp only [v1, cycleSink] at this; omega
  have hadv10 : advFin (by omega) z1 (L - 1) = z0 := by
    ext; simp only [advFin, hz1_val, z0]
    rw [Nat.add_sub_cancel' (by omega : 1 ≤ L), Nat.mod_self]
  have hcons : cycleArcWalk (by omega) z0 L = z0 :: cycleArcWalk (by omega) z1 (L - 1) := by
    calc cycleArcWalk (by omega) z0 L
        = cycleArcWalk (by omega) z0 ((L - 1) + 1) := by congr 1; omega
      _ = z0 :: cycleArcWalk (by omega) z1 (L - 1) := cycleArcWalk_cons (by omega) z0 (L - 1)
  have hw_tail : IsWalk (cycleQuiver L (by omega)) z1 z0 (cycleArcWalk (by omega) z1 (L - 1)) :=
    isWalk_tgt_cast hadv10 (cycleArcWalk_isWalk (by omega) z1 (L - 1))
  have hw_cons : IsWalk (cycleQuiver L (by omega)) z0 z0 (z0 :: cycleArcWalk (by omega) z1 (L - 1)) :=
    ⟨rfl, hw_tail⟩
  rw [walkMat_congr (blockCycleRep hL T obs) _ hw_cons hcons]
  simp only [Matrix.trace, Matrix.diag, walkMat, Matrix.mul_apply]
  have hinner : ∀ (x0 : I.Dom v0) (x1 : I.Dom v1),
      walkMat (blockCycleRep hL T obs) (cycleArcWalk (by omega) z1 (L - 1)) hw_tail x1 x0 =
      T.QXY (cycleBlockArcQuery L z1 z0).1 (cycleBlockArcQuery L z1 z0).2
        (Function.update (Function.update obs v0 x0) v1 x1) := by
    intro x0 x1
    let o1 := Function.update (Function.update obs v0 x0) v1 x1
    have ho1L : o1 (cycleSink L) = obs (cycleSink L) := by
      dsimp only [o1]; rw [Function.update_of_ne h1L_ne.symm, Function.update_of_ne h0L_ne.symm]
    have ho1_0 : o1 v0 = x0 := by
      dsimp only [o1]; rw [Function.update_of_ne h01_ne, Function.update_self]
    have ho1_1 : o1 v1 = x1 := by
      dsimp only [o1]; rw [Function.update_self]
    have h1 := walkMat_blockCycleRep_tgt_eq hL T obs hadv10
      (cycleArcWalk_isWalk (by omega) z1 (L - 1)) x1 o1
    rw [ho1_0] at h1
    have hq := walkMat_blockCycleRep_eq_QXY hL T obs (L - 1) (by omega) (by omega) z1 o1 ho1L
    dsimp only at hq
    have ho1_1' : o1 ⟨z1.val, Nat.lt_succ_of_lt z1.2⟩ = x1 := ho1_1
    rw [ho1_1'] at hq
    rw [h1, hq, hadv10]
  simp_rw [hinner]
  have hXY_10 : (cycleBlockArcQuery L z1 z0).1 ∪ (cycleBlockArcQuery L z1 z0).2 =
      insert v1 (insert v0 ({cycleSink L} ∪ ∅)) := by
    ext v
    have hnz : ¬ (z1.val < z0.val) := by dsimp only [z0]; omega
    simp only [cycleBlockArcQuery, cycleBlockArcX, cycleBlockArcP, hnz, ↓reduceIte,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, cycleSink, v0, v1,
      Fin.ext_iff]
    have hz0 : z0.val = 0 := rfl
    have hvL : v.val ≤ L := Nat.lt_succ_iff.mp v.2
    rw [hz0, hz1_val]
    omega
  have hP_10 : Finset.univ \ (cycleBlockArcQuery L z1 z0).2 = Finset.univ.erase v1 := by
    ext v
    have hnz : ¬ (z1.val < z0.val) := by dsimp only [z0]; omega
    simp only [cycleBlockArcQuery, cycleBlockArcP, hnz, ↓reduceIte, Finset.mem_sdiff,
      Finset.mem_univ, true_and, and_true, not_not, Finset.mem_filter, Finset.mem_erase, ne_eq]
    have hv1_iff : v = v1 ↔ v.val = 1 := by
      rw [Fin.ext_iff]; dsimp only [v1]; rw [hz1_val]
    have hz0 : z0.val = 0 := rfl
    rw [hv1_iff, hz0, hz1_val]
    omega
  unfold SignedDAGModel.QXY
  have hstep1 : ∀ x0 : I.Dom v0,
      (∑ x1 : I.Dom v1,
        blockCycleRep hL T obs z0 x0 x1 *
          (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
            AgreeOn ((cycleBlockArcQuery L z1 z0).1 ∪ (cycleBlockArcQuery L z1 z0).2) o'
              (Function.update (Function.update obs v0 x0) v1 x1)),
            ∏ v ∈ Finset.univ \ (cycleBlockArcQuery L z1 z0).2, T.f v o')) =
      ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
        AgreeOn (insert v0 ({cycleSink L} ∪ ∅)) o' (Function.update obs v0 x0)),
        ∏ v ∈ Finset.univ \ ∅, T.f v o' := by
    intro x0
    have hcomb : ∀ x1 : I.Dom v1,
        blockCycleRep hL T obs z0 x0 x1 *
          (∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
            AgreeOn ((cycleBlockArcQuery L z1 z0).1 ∪ (cycleBlockArcQuery L z1 z0).2) o'
              (Function.update (Function.update obs v0 x0) v1 x1)),
            ∏ v ∈ Finset.univ \ (cycleBlockArcQuery L z1 z0).2, T.f v o') =
        ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
          AgreeOn (insert v1 (insert v0 ({cycleSink L} ∪ ∅))) o'
            (Function.update (Function.update obs v0 x0) v1 x1)),
          ∏ v ∈ Finset.univ \ ∅, T.f v o' := by
      intro x1
      rw [Finset.mul_sum, hXY_10]
      apply Finset.sum_congr rfl; intro o' ho'
      have hag := (Finset.mem_filter.mp ho').2
      have ho'_1 : o' v1 = x1 := by
        have h1 := hag v1 (Finset.mem_insert_self _ _)
        rwa [Function.update_self] at h1
      have ho'_0 : o' v0 = x0 := by
        have h1 := hag v0 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        rwa [Function.update_of_ne h01_ne, Function.update_self] at h1
      rw [hP_10, Finset.sdiff_empty, ← ho'_0, ← ho'_1]
      rw [← blockCycleRep_eval_lt hL T obs o' z0 (by dsimp only [z0]; omega)]
      exact Finset.mul_prod_erase Finset.univ (fun v => T.f v o') (Finset.mem_univ v1)
    simp_rw [hcomb]
    have hv1_not : v1 ∉ insert v0 ({cycleSink L} ∪ ∅ : Finset (Fin (L + 1))) := by
      simp [h01_ne.symm, h1L_ne]
    exact sum_agreeOn_insert (insert v0 ({cycleSink L} ∪ ∅)) v1 hv1_not
      (Function.update obs v0 x0) (fun o' => ∏ v ∈ Finset.univ \ ∅, T.f v o')
  trans (∑ x0 : I.Dom v0,
      ∑ o' ∈ Finset.univ.filter (fun o' : ObsAssign I =>
        AgreeOn (insert v0 ({cycleSink L} ∪ ∅)) o' (Function.update obs v0 x0)),
        ∏ v ∈ Finset.univ \ ∅, T.f v o')
  · exact Finset.sum_congr rfl (fun x0 _ => hstep1 x0)
  · have hv0_not : v0 ∉ ({cycleSink L} ∪ ∅ : Finset (Fin (L + 1))) := by simp [h0L_ne]
    exact sum_agreeOn_insert ({cycleSink L} ∪ ∅) v0 hv0_not obs
      (fun o' => ∏ v ∈ Finset.univ \ ∅, T.f v o')

private def equivDite {c : Prop} [Decidable c] {α β : Type} (h : c) :
    (if _ : c then α else β) ≃ α :=
  Equiv.cast (by simp [h])

local instance diteFintype (c : Prop) [Decidable c] (α β : Type) [Fintype α] [Fintype β] :
    Fintype (if _ : c then α else β) := by
  split_ifs <;> infer_instance

local instance diteDecEq (c : Prop) [Decidable c] (α β : Type) [DecidableEq α] [DecidableEq β] :
    DecidableEq (if _ : c then α else β) := by
  split_ifs <;> infer_instance

/-- Relate `blockCycleRep` of `cycleToSignedDAG hL M` directly to `cycleWalkProd hL1 M`! -/
private lemma blockCycleRep_cycleToSignedDAG_walk {L : ℕ} (hL : 2 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Fin L → Matrix ι ι ℝ) (obs : ObsAssign
      { Dom := fun v : Fin (L + 1) => if _ : v.val < L then ι else Unit
        fin := fun v => by split_ifs <;> infer_instance
        dec := fun v => by split_ifs <;> infer_instance
        nonempty := fun v => by split_ifs <;> infer_instance })
    (i : Fin L) (steps : ℕ)
    (x : if _ : i.val < L then ι else Unit)
    (y : if _ : (advFin (by omega) i steps).val < L then ι else Unit) :
    walkMat (blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) obs)
        (cycleArcWalk (by omega) i steps) (cycleArcWalk_isWalk (by omega) i steps) x y =
      cycleWalkProd (by omega) (D := fun _ => ι) M i steps
        (equivDite i.2 x) (equivDite (advFin (by omega) i steps).2 y) := by
  have hstep_M : ∀ (r : Fin L) (a : if h : r.val < L then ι else Unit)
      (b : if h : (advFin (by omega) r 1).val < L then ι else Unit),
      blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) obs r a b =
      M r (equivDite r.2 a) (equivDite (advFin (by omega) r 1).2 b) := by
    intro r a b
    dsimp only [blockCycleRep, Matrix.of_apply, cycleToSignedDAG]
    by_cases hr : r.val + 1 < L
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      have hmod : (advFin (by omega) r 1).val = r.val + 1 := Nat.mod_eq_of_lt hr
      have hv0 : ¬ ((advFin (by omega) r 1).val = 0) := by omega
      have hvL : (advFin (by omega) r 1).val < L := (advFin (by omega) r 1).2
      simp only [hv0, hvL, ↓reduceDIte]
      have hne : (⟨r.val, Nat.lt_succ_of_lt r.2⟩ : Fin (L + 1)) ≠
          ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hr_eq : (⟨(advFin (by omega) r 1).val - 1, by omega⟩ : Fin L) = r :=
        Fin.ext (by dsimp only; omega)
      have hidx : (⟨(advFin (by omega) r 1).val - 1, by omega⟩ : Fin (L + 1)) =
          ⟨r.val, Nat.lt_succ_of_lt r.2⟩ := Fin.ext (by dsimp only; omega)
      have hupd2 : Function.update (Function.update obs ⟨r.val, Nat.lt_succ_of_lt r.2⟩ a)
          ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ b
          ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ = b := Function.update_self _ _ _
      rw [hupd2]
      have harg1_gen : ∀ (v : Fin (L + 1)) (hv : v = ⟨r.val, Nat.lt_succ_of_lt r.2⟩) (hvlt : v.val < L),
          equivDite hvlt
            (Function.update (Function.update obs ⟨r.val, Nat.lt_succ_of_lt r.2⟩ a)
              ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ b v) = equivDite r.2 a := by
        rintro _ rfl _; rw [Function.update_of_ne hne, Function.update_self]
      have harg1 := harg1_gen ⟨(advFin (by omega) r 1).val - 1, by omega⟩ hidx (by dsimp only; omega)
      change M ⟨(advFin (by omega) r 1).val - 1, by omega⟩
        (equivDite (show ((advFin (by omega) r 1).val - 1) < L by omega) _)
        (equivDite hvL b) = M r (equivDite r.2 a) (equivDite hvL b)
      rw [harg1, hr_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
      have hrL : r.val = L - 1 := by have := r.2; omega
      have hmod : (advFin (by omega) r 1).val = 0 := by
        simp only [advFin]; have : r.val + 1 = L := by omega
        rw [this, Nat.mod_self]
      have hvL : (advFin (by omega) r 1).val < L := (advFin (by omega) r 1).2
      have hL_not0 : ¬ ((cycleSink L).val = 0) := by dsimp only [cycleSink]; omega
      have hL_notL : ¬ ((cycleSink L).val < L) := by dsimp only [cycleSink]; omega
      simp only [hmod, hL_not0, hL_notL, ↓reduceDIte, one_mul]
      have hne0 : (⟨r.val, Nat.lt_succ_of_lt r.2⟩ : Fin (L + 1)) ≠
          ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hr_eq : (⟨L - 1, by omega⟩ : Fin L) = r := Fin.ext hrL.symm
      have hidx1 : (⟨L - 1, by omega⟩ : Fin (L + 1)) = ⟨r.val, Nat.lt_succ_of_lt r.2⟩ :=
        Fin.ext hrL.symm
      have hidx0 : (⟨0, by omega⟩ : Fin (L + 1)) =
          ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ := Fin.ext hmod.symm
      have harg1_gen : ∀ (v : Fin (L + 1)) (hv : v = ⟨r.val, Nat.lt_succ_of_lt r.2⟩) (hvlt : v.val < L),
          equivDite hvlt
            (Function.update (Function.update obs ⟨r.val, Nat.lt_succ_of_lt r.2⟩ a)
              ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ b v) = equivDite r.2 a := by
        rintro _ rfl _; rw [Function.update_of_ne hne0, Function.update_self]
      have harg2_gen : ∀ (v : Fin (L + 1)) (hv : v = ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩)
          (hvlt : v.val < L),
          equivDite hvlt
            (Function.update (Function.update obs ⟨r.val, Nat.lt_succ_of_lt r.2⟩ a)
              ⟨(advFin (by omega) r 1).val, Nat.lt_succ_of_lt hvL⟩ b v) = equivDite hvL b := by
        rintro _ rfl _; rw [Function.update_self]
      have harg1 := harg1_gen ⟨L - 1, by omega⟩ hidx1 (by dsimp only; omega)
      have harg2 := harg2_gen ⟨0, by omega⟩ hidx0 (by dsimp only; omega)
      change M ⟨L - 1, by omega⟩
        (equivDite (show L - 1 < L by omega) _)
        (equivDite (show (0 : ℕ) < L by omega) _) = M r (equivDite r.2 a) (equivDite hvL b)
      rw [harg1, harg2, hr_eq]
  induction steps generalizing i x with
  | zero =>
    rw [cycleWalkProd_const_zero]
    have hzero : ∀ (j : Fin L) (hj : i = j)
        (y' : if h : j.val < L then ι else Unit),
        walkMat (blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) obs) [] hj x y' =
        if equivDite i.2 x = equivDite j.2 y' then 1 else 0 := by
      rintro _ rfl y'
      simp only [walkMat, Matrix.one_apply]
      by_cases hxy : x = y'
      · subst hxy; simp
      · have hne : equivDite i.2 x ≠ equivDite i.2 y' := fun h =>
          hxy ((equivDite i.2).injective h)
        simp [hxy, hne]
    exact hzero (advFin (by omega) i 0) (advFin_zero (by omega) i).symm y
  | succ s ih =>
    let k : Fin L := advFin (by omega) i 1
    have hadv_ks : advFin (by omega) k s = advFin (by omega) i (s + 1) := by
      dsimp only [k]; rw [advFin_add, Nat.add_comm]
    have hcons := cycleArcWalk_cons (by omega) i s
    have hw_tail : IsWalk (cycleQuiver L (by omega)) k (advFin (by omega) i (s + 1))
        (cycleArcWalk (by omega) k s) :=
      isWalk_tgt_cast hadv_ks (cycleArcWalk_isWalk (by omega) k s)
    have hw_cons : IsWalk (cycleQuiver L (by omega)) i (advFin (by omega) i (s + 1))
        (i :: cycleArcWalk (by omega) k s) := ⟨rfl, hw_tail⟩
    rw [walkMat_congr _ _ hw_cons hcons]
    dsimp only [walkMat]
    rw [Matrix.mul_apply, cycleWalkProd_const_step]
    refine Fintype.sum_equiv (equivDite k.2) _ _ (fun z => ?_)
    rw [hstep_M i x z]
    congr 1
    have htail : ∀ (v : Fin L) (hv : advFin (by omega) k s = v)
        (hwv : IsWalk (cycleQuiver L (by omega)) k v (cycleArcWalk (by omega) k s))
        (y' : if h : v.val < L then ι else Unit),
        walkMat (blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) obs)
          (cycleArcWalk (by omega) k s) hwv z y' =
        cycleWalkProd (by omega) (D := fun _ => ι) M k s
          (equivDite k.2 z) (equivDite v.2 y') := by
      rintro _ rfl hwv y'
      exact ih k z y'
    exact htail (advFin (by omega) i (s + 1)) hadv_ks hw_tail y

/-- **HEADLINE THEOREM 4 — 100% Complete, Exact Causal Dichotomy on `cycleDAG L` for ALL `L ≥ 2`
(`cycleDAG_PGIdentifiable_iff_hasUnitWindingCycle`):**
For EVERY `L ≥ 2` and EVERY set of proper cycle arcs `𝒜 ⊆ Fin L × Fin L` (`∀ (i, j) ∈ 𝒜, i ≠ j`):
```
PGIdentifiable (cycleDAG L) (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅
  ↔  HasUnitWindingCycle L (arcPairsToArcs L 𝒜)
```
Combining:
- **Positive completeness:** `HasUnitWindingCycle → ArcTNGenInvDerives → blockCycleRep soundness → PGIdentifiable`!
- **Negative completeness:** `¬ HasUnitWindingCycle → real SO(2^m) / 1D-scaling twin → cycleToSignedDAG → Universal Edge-Bit Walsh Lift → ¬ PGIdentifiable`! -/
theorem cycleDAG_PGIdentifiable_iff_hasUnitWindingCycle
    (L : ℕ) (hL : 2 ≤ L)
    (𝒜 : Finset (Fin L × Fin L)) (h𝒜 : ∀ p ∈ 𝒜, p.1 ≠ p.2) :
    PGIdentifiable (cycleDAG L (by omega))
      (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ ↔
    HasUnitWindingCycle L (by omega) (arcPairsToArcs L 𝒜) := by
  let 𝒟 := 𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)
  let arcsFin := arcPairsToArcs L 𝒜
  let arcsList := arcsFin.toList
  have harcs : ∀ a, a ∈ arcsList ↔ a ∈ arcsFin := fun a => Finset.mem_toList
  constructor
  · intro hid
    by_cases hbool : hasUnitWindingBool (by omega : 1 ≤ L) arcsList = true
    · exact hasUnitWindingCycle_of_bool (by omega) (fun a ha => (harcs a).mp ha) hbool
    · exfalso
      have hfalse : hasUnitWindingBool (by omega : 1 ≤ L) arcsList = false := Bool.eq_false_iff.mpr hbool
      obtain ⟨rep, pot, compD, hD, hgauge⟩ :=
        component_gauge_of_bool_false (by omega : 1 ≤ L) harcs hfalse
      obtain ⟨ι, _, _, _, M₁, M₂, hagree, htr_ne⟩ :=
        exists_real_cycle_twin_of_gauge (by omega : 1 ≤ L) rep pot compD hD hgauge
      let T₁ := cycleToSignedDAG hL (D := fun _ => ι) M₁
      let T₂ := cycleToSignedDAG hL (D := fun _ => ι) M₂
      let I_cyc : ObsDomain (Fin (L + 1)) :=
        { Dom := fun v => if h : v.val < L then ι else Unit
          fin := fun v => by split_ifs <;> infer_instance
          dec := fun v => by split_ifs <;> infer_instance
          nonempty := fun v => by split_ifs <;> infer_instance }
      -- Check `T₁` and `T₂` agree on every full premise `cycleBlockArcQuery L i j`!
      have hprem_full : ∀ p ∈ 𝒜, ∀ o : ObsAssign I_cyc,
          T₁.QXY (cycleBlockArcQuery L p.1 p.2).1 (cycleBlockArcQuery L p.1 p.2).2 o =
          T₂.QXY (cycleBlockArcQuery L p.1 p.2).1 (cycleBlockArcQuery L p.1 p.2).2 o := by
        intro p hp o
        have hp_ne : p.1 ≠ p.2 := h𝒜 p hp
        have hlen_pos : 1 ≤ cycleArcLen p.1 p.2 := cycleArcLen_pos hp_ne
        have hlen_lt : cycleArcLen p.1 p.2 < L := cycleArcLen_lt hp_ne
        have hadv : advFin (by omega) p.1 (cycleArcLen p.1 p.2) = p.2 := advFin_cycleArcLen (by omega) p.1 p.2
        have h1 := walkMat_blockCycleRep_eq_QXY hL T₁ o (cycleArcLen p.1 p.2) hlen_pos hlen_lt p.1 o rfl
        have h2 := walkMat_blockCycleRep_eq_QXY hL T₂ o (cycleArcLen p.1 p.2) hlen_pos hlen_lt p.1 o rfl
        have hmemA : (p.1, cycleArcLen p.1 p.2) ∈ arcsFin :=
          Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have hM_eq := hagree (p.1, cycleArcLen p.1 p.2) hmemA hlen_pos
        have hre1 := blockCycleRep_cycleToSignedDAG_walk hL M₁ o p.1 (cycleArcLen p.1 p.2)
          (o ⟨p.1.val, Nat.lt_succ_of_lt p.1.2⟩)
          (o ⟨(advFin (by omega) p.1 (cycleArcLen p.1 p.2)).val,
            Nat.lt_succ_of_lt (advFin (by omega) p.1 (cycleArcLen p.1 p.2)).2⟩)
        have hre2 := blockCycleRep_cycleToSignedDAG_walk hL M₂ o p.1 (cycleArcLen p.1 p.2)
          (o ⟨p.1.val, Nat.lt_succ_of_lt p.1.2⟩)
          (o ⟨(advFin (by omega) p.1 (cycleArcLen p.1 p.2)).val,
            Nat.lt_succ_of_lt (advFin (by omega) p.1 (cycleArcLen p.1 p.2)).2⟩)
        have hQ_eq : T₁.QXY (cycleBlockArcQuery L p.1 (advFin (by omega) p.1 (cycleArcLen p.1 p.2))).1
              (cycleBlockArcQuery L p.1 (advFin (by omega) p.1 (cycleArcLen p.1 p.2))).2 o =
            T₂.QXY (cycleBlockArcQuery L p.1 (advFin (by omega) p.1 (cycleArcLen p.1 p.2))).1
              (cycleBlockArcQuery L p.1 (advFin (by omega) p.1 (cycleArcLen p.1 p.2))).2 o := by
          rw [← h1, ← h2, hre1, hre2, hM_eq]
        rwa [hadv] at hQ_eq
      -- Check `T₁` and `T₂` agree on EVERY nonempty `CarrierValid` sub-contraction of EVERY `q ∈ 𝒟`!
      have hprem_valid : ∀ q ∈ 𝒟, ∀ A, A.Nonempty →
          CarrierValid (cycleDAG L (by omega)) q.1 (Finset.univ \ q.2) A →
          ∀ o : ObsAssign I_cyc,
            T₁.QXY (q.1 ∩ A) (Finset.univ \ A) o = T₂.QXY (q.1 ∩ A) (Finset.univ \ A) o := by
        intro q hq A hAne hvalA o
        rcases Finset.mem_image.mp hq with ⟨⟨i, j⟩, hij_mem, rfl⟩
        have hij : i ≠ j := h𝒜 (i, j) hij_mem
        have hPP : Finset.univ \ (cycleBlockArcQuery L i j).2 = cycleBlockArcP L i j := by
          ext v; simp [cycleBlockArcQuery]
        by_cases hj0 : ¬ (i.val < j.val) ∧ j.val = 0
        · -- Subcase `j = 0 < i`: `P = {i+1..L} ∪ {0}`, `X = {0, L}`.
          have hnot0 : ¬ (i.val < 0) := Nat.not_lt_zero i.val
          have hP_mem : ∀ v : Fin (L + 1), v ∈ cycleBlockArcP L i j ↔ i.val < v.val ∨ v.val = 0 := by
            intro v
            simp only [cycleBlockArcP, hj0.2, hnot0, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
              true_and, Nat.le_zero]
          have hX_mem : ∀ v : Fin (L + 1), v ∈ cycleBlockArcX L i j ↔ v.val = 0 ∨ v.val = L := by
            intro v
            simp only [cycleBlockArcX, hj0.2, hnot0, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton, cycleSink, Fin.ext_iff]
          rw [hPP] at hvalA
          rcases hvalA with ⟨hAP, _, hedge⟩
          have hchain : ∀ (a b : ℕ) (hb : b ≤ L) (hab : a ≤ b),
              (∀ (k : ℕ) (_ : a ≤ k) (_ : k < b),
                (⟨k, by omega⟩ : Fin (L + 1)) ∈ cycleBlockArcP L i j \ cycleBlockArcX L i j) →
              ((⟨a, by omega⟩ : Fin (L + 1)) ∈ A ↔ (⟨b, by omega⟩ : Fin (L + 1)) ∈ A) := by
            intro a b hb hab hmem
            induction b with
            | zero =>
              have ha0 : a = 0 := by omega
              rcases ha0 with rfl; exact Iff.rfl
            | succ b ihb =>
              by_cases heq : a = b + 1
              · rcases heq with rfl; exact Iff.rfl
              · have h1 := ihb (by omega) (by omega) (fun k hk1 hk2 => hmem k hk1 (by omega))
                have h2 := hedge ⟨b, by omega⟩ (hmem b (by omega) (by omega)) ⟨b + 1, by omega⟩ (Or.inl rfl)
                exact h1.trans h2
          have hall_hi : ∀ v : Fin (L + 1), i.val < v.val → (v ∈ A ↔ cycleSink L ∈ A) := by
            intro v hv
            exact hchain v.val L le_rfl (Nat.lt_succ_iff.mp v.2) (fun k hk1 hk2 => by
              rw [Finset.mem_sdiff, hP_mem, hX_mem]
              dsimp only
              exact ⟨Or.inl (by omega), by rintro (h1 | h2) <;> omega⟩)
          have hT1_f0 : ∀ o' : ObsAssign I_cyc, T₁.f ⟨0, by omega⟩ o' = 1 := fun _ => by
            simp [T₁, cycleToSignedDAG]
          have hT2_f0 : ∀ o' : ObsAssign I_cyc, T₂.f ⟨0, by omega⟩ o' = 1 := fun _ => by
            simp [T₂, cycleToSignedDAG]
          by_cases hLA : cycleSink L ∈ A
          · -- `L ∈ A`, so `{i+1..L} ⊆ A ⊆ {i+1..L, 0}`. Since `T.f 0 = 1`, `QXY (X∩A) (univ\A) = QXY X Y`!
            have hT_eq_full : ∀ T : SignedDAGModel (cycleDAG L (by omega)) I_cyc,
                (∀ o', T.f ⟨0, by omega⟩ o' = 1) →
                T.QXY (cycleBlockArcX L i j ∩ A) (Finset.univ \ A) o =
                T.QXY (cycleBlockArcQuery L i j).1 (cycleBlockArcQuery L i j).2 o := by
              intro T hf0
              unfold SignedDAGModel.QXY
              have hXY_eq : (cycleBlockArcX L i j ∩ A) ∪ (Finset.univ \ A) =
                  (cycleBlockArcQuery L i j).1 ∪ (cycleBlockArcQuery L i j).2 := by
                ext v
                simp only [cycleBlockArcQuery, Finset.mem_union, Finset.mem_inter,
                  Finset.mem_sdiff, Finset.mem_univ, true_and, hX_mem, hP_mem]
                by_cases hvi : i.val < v.val
                · have hvA : v ∈ A := (hall_hi v hvi).mpr hLA
                  by_cases hvL' : v.val = L
                  · simp [hvA, hvL']
                  · simp [hvA, hvi, hvL']
                · by_cases hv0 : v.val = 0
                  · by_cases hvA : v ∈ A <;> simp [hvA, hv0]
                  · have hvnotP : v ∉ cycleBlockArcP L i j := by rw [hP_mem]; tauto
                    have hvnotA : v ∉ A := fun h => hvnotP (hAP h)
                    simp [hvnotA, hvi, hv0]
              rw [hXY_eq]
              apply Finset.sum_congr rfl; intro o' _
              have hAA : Finset.univ \ (Finset.univ \ A) = A := by ext v; simp
              rw [hAA, hPP]
              by_cases h0A : (⟨0, by omega⟩ : Fin (L + 1)) ∈ A
              · have hA_eq : A = cycleBlockArcP L i j := by
                  apply Finset.Subset.antisymm hAP
                  intro v hv
                  rcases (hP_mem v).mp hv with hvi | hv0
                  · exact (hall_hi v hvi).mpr hLA
                  · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
                    rwa [hv_eq]
                rw [hA_eq]
              · have hP_ins : cycleBlockArcP L i j = insert ⟨0, by omega⟩ A := by
                  ext v
                  rw [hP_mem, Finset.mem_insert, Fin.ext_iff]
                  constructor
                  · rintro (hvi | hv0)
                    · exact Or.inr ((hall_hi v hvi).mpr hLA)
                    · exact Or.inl hv0
                  · rintro (hv0 | hvA)
                    · exact Or.inr hv0
                    · exact (hP_mem v).mp (hAP hvA)
                rw [hP_ins, Finset.prod_insert h0A, hf0 o', one_mul]
            dsimp only [cycleBlockArcQuery]
            rw [hT_eq_full T₁ hT1_f0, hT_eq_full T₂ hT2_f0]
            exact hprem_full (i, j) hij_mem o
          · -- `L ∉ A`: since `A` is nonempty and every `v > i` has `v ∉ A`, `A = {0}`!
            have hA0 : A = {⟨0, by omega⟩} := by
              ext v
              simp only [Finset.mem_singleton]
              constructor
              · intro hvA
                rcases (hP_mem v).mp (hAP hvA) with hvi | hv0
                · exact absurd ((hall_hi v hvi).mp hvA) hLA
                · exact Fin.ext hv0
              · intro hv_eq; subst hv_eq
                obtain ⟨w, hwA⟩ := hAne
                rcases (hP_mem w).mp (hAP hwA) with hwi | hw0
                · exact absurd ((hall_hi w hwi).mp hwA) hLA
                · have hw_eq : w = ⟨0, by omega⟩ := Fin.ext hw0
                  rwa [← hw_eq]
            rw [hA0]
            have h0_eval : ∀ T : SignedDAGModel (cycleDAG L (by omega)) I_cyc,
                (∀ o', T.f ⟨0, by omega⟩ o' = 1) →
                T.QXY (cycleBlockArcX L i j ∩ {⟨0, by omega⟩}) (Finset.univ \ {⟨0, by omega⟩}) o = 1 := by
              intro T hf0
              have h0X : (⟨0, by omega⟩ : Fin (L + 1)) ∈ cycleBlockArcX L i j :=
                (hX_mem _).mpr (Or.inl rfl)
              have hXY_u : (cycleBlockArcX L i j ∩ {⟨0, by omega⟩}) ∪
                  (Finset.univ \ {⟨0, by omega⟩}) = Finset.univ := by
                ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
                  Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
                by_cases hv : v = ⟨0, by omega⟩
                · left; exact ⟨hv ▸ h0X, hv⟩
                · right; exact hv
              unfold SignedDAGModel.QXY
              rw [Finset.sum_eq_single o]
              · have hs : Finset.univ \ (Finset.univ \ ({⟨0, by omega⟩} : Finset (Fin (L + 1)))) = {⟨0, by omega⟩} := by
                  ext v; simp
                rw [hs, Finset.prod_singleton, hf0 o]
              · intro o' ho' hne
                exfalso; apply hne; funext v
                exact (Finset.mem_filter.mp ho').2 v (by rw [hXY_u]; exact Finset.mem_univ v)
              · intro h; exfalso; exact h (Finset.mem_filter.mpr ⟨by simp, fun _ _ => rfl⟩)
            dsimp only [cycleBlockArcQuery]
            rw [h0_eval T₁ hT1_f0, h0_eval T₂ hT2_f0]
        · -- Subcases `i < j` or `0 < j < i`: `cycleBlockArcQuery = cycleArcQuery`, which is `CarrierClean`!
          have hq_eq : cycleBlockArcQuery L i j = cycleArcQuery L i j := by
            unfold cycleBlockArcQuery cycleArcQuery cycleBlockArcX cycleArcX cycleBlockArcP cycleArcP
            by_cases hlt : i.val < j.val
            · simp [hlt]
            · have hjne : j.val ≠ 0 := fun h => hj0 ⟨hlt, h⟩
              simp [hlt, hjne]
          rw [hq_eq] at hvalA ⊢
          rcases cycleDAG_arc_carrierClean L hL i j hij A hvalA with rfl | rfl
          · exact absurd hAne (by simp)
          · have hP_arc : Finset.univ \ (Finset.univ \ cycleArcP L i j) =
                Finset.univ \ (cycleArcQuery L i j).2 := rfl
            rw [hP_arc, T₁.QXY_inter_sdiff, T₂.QXY_inter_sdiff, ← hq_eq]
            exact hprem_full (i, j) hij_mem o
      -- Check `T₁` and `T₂` disagree on target `({cycleSink L}, ∅)`!
      have htarg_ne : ∃ o₀ : ObsAssign I_cyc,
          T₁.QXY {cycleSink L} ∅ o₀ ≠ T₂.QXY {cycleSink L} ∅ o₀ := by
        let o₀ : ObsAssign I_cyc := fun v => @Classical.arbitrary _ (I_cyc.nonempty v)
        refine ⟨o₀, ?_⟩
        rw [← walkMat_blockCycleRep_trace_eq_QXY hL T₁ o₀,
            ← walkMat_blockCycleRep_trace_eq_QXY hL T₂ o₀]
        have htr_eq : ∀ (M : Fin L → Matrix ι ι ℝ),
            (walkMat (blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) o₀)
              (cycleArcWalk (by omega) ⟨0, by omega⟩ L)
              (isWalk_tgt_cast (advFin_self (by omega : 1 ≤ L) (⟨0, by omega⟩ : Fin L))
                (cycleArcWalk_isWalk (by omega) ⟨0, by omega⟩ L))).trace =
            (cycleWalkProd (by omega) (D := fun _ => ι) M ⟨0, by omega⟩ L).trace := by
          intro M
          simp only [Matrix.trace, Matrix.diag]
          have h0_lt : (0 : ℕ) < L := by omega
          apply @Fintype.sum_equiv (I_cyc.Dom ⟨0, by omega⟩) ι ℝ (I_cyc.fin ⟨0, by omega⟩) _ _ (equivDite h0_lt)
          intro x
          have hdiag : ∀ (v : Fin L) (hv : v = ⟨0, by omega⟩)
              (hwv : IsWalk (cycleQuiver L (by omega)) ⟨0, by omega⟩ v
                (cycleArcWalk (by omega) ⟨0, by omega⟩ L))
              (y : if _ : v.val < L then ι else Unit),
              equivDite v.2 y = equivDite h0_lt x →
              walkMat (blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) o₀)
                (cycleArcWalk (by omega) ⟨0, by omega⟩ L) (isWalk_tgt_cast hv hwv) x x =
              walkMat (blockCycleRep hL (cycleToSignedDAG hL (D := fun _ => ι) M) o₀)
                (cycleArcWalk (by omega) ⟨0, by omega⟩ L) hwv x y := by
            rintro _ rfl _ y hy
            have hxy : y = x := (equivDite h0_lt).injective hy
            subst hxy; rfl
          let u0 : Fin L := ⟨0, by omega⟩
          let y0 : if _ : (advFin (by omega) u0 L).val < L then ι else Unit :=
            (equivDite (advFin (by omega) u0 L).2).symm (equivDite h0_lt x)
          have hy0 : equivDite (advFin (by omega) u0 L).2 y0 = equivDite h0_lt x :=
            (equivDite _).apply_symm_apply _
          rw [hdiag (advFin (by omega) u0 L) (advFin_self (by omega) u0)
                (cycleArcWalk_isWalk (by omega) u0 L) y0 hy0,
              blockCycleRep_cycleToSignedDAG_walk hL M o₀ u0 L x y0, hy0]
        dsimp only [T₁, T₂]
        rw [htr_eq M₁, htr_eq M₂]
        exact htr_ne
      exact signed_dag_twin_to_positive_general
        (cycleDAG_target_carrierValid L (by omega))
        T₁ T₂ hprem_valid htarg_ne hid
  · -- Positive completeness: `HasUnitWindingCycle → ArcTNGenInvDerives → PGIdentifiable`!
    intro hcyc
    have htn : ArcTNGenInvDerives L (by omega) arcsFin := hasUnitWindingCycle_imp_arcTNGenInv hcyc
    refine signedDAGIdentifiable_imp_PGIdentifiable ?_
    intro I T₁ T₂ hPrem obs
    rw [← walkMat_blockCycleRep_trace_eq_QXY hL T₁ obs,
        ← walkMat_blockCycleRep_trace_eq_QXY hL T₂ obs]
    refine arcTNGenInv_cycle_sound (by omega) ?_ htn
    intro a ha _
    rcases Finset.mem_image.mp ha with ⟨⟨i, j⟩, hij_mem, rfl⟩
    have hij : i ≠ j := h𝒜 (i, j) hij_mem
    have hlen_pos : 1 ≤ cycleArcLen i j := cycleArcLen_pos hij
    have hlen_lt : cycleArcLen i j < L := cycleArcLen_lt hij
    have hadv : advFin (by omega) i (cycleArcLen i j) = j := advFin_cycleArcLen (by omega) i j
    ext x y
    let v_i : Fin (L + 1) := ⟨i.val, Nat.lt_succ_of_lt i.2⟩
    let v_end : Fin (L + 1) := ⟨(advFin (by omega) i (cycleArcLen i j)).val,
      Nat.lt_succ_of_lt (advFin (by omega) i (cycleArcLen i j)).2⟩
    have hne_ie : v_i ≠ v_end := by
      intro h; apply hij; exact Fin.ext (by have := congrArg Fin.val h; dsimp only [v_i, v_end] at this; rw [hadv] at this; exact this)
    have hne_iL : v_i ≠ cycleSink L := by
      intro h; have := congrArg Fin.val h; dsimp only [v_i, cycleSink] at this; have := i.2; omega
    have hne_eL : v_end ≠ cycleSink L := by
      intro h; have := congrArg Fin.val h; dsimp only [v_end, cycleSink] at this
      have := (advFin (by omega) i (cycleArcLen i j)).2; omega
    let o_xy : ObsAssign I := Function.update (Function.update obs v_i x) v_end y
    have ho_L : o_xy (cycleSink L) = obs (cycleSink L) := by
      dsimp only [o_xy]; rw [Function.update_of_ne hne_eL.symm, Function.update_of_ne hne_iL.symm]
    have ho_i : o_xy v_i = x := by
      dsimp only [o_xy]; rw [Function.update_of_ne hne_ie, Function.update_self]
    have ho_e : o_xy v_end = y := by
      dsimp only [o_xy]; rw [Function.update_self]
    have h1 := walkMat_blockCycleRep_eq_QXY hL T₁ obs (cycleArcLen i j) hlen_pos hlen_lt i o_xy ho_L
    have h2 := walkMat_blockCycleRep_eq_QXY hL T₂ obs (cycleArcLen i j) hlen_pos hlen_lt i o_xy ho_L
    dsimp only [v_i, v_end] at ho_i ho_e
    dsimp only at h1 h2
    rw [ho_i, ho_e] at h1 h2
    rw [h1, h2, hadv]
    exact hPrem (cycleBlockArcQuery L i j) (Finset.mem_image.mpr ⟨(i, j), hij_mem, rfl⟩) o_xy

private lemma walkMat_const_cycleArcWalk_eq {L : ℕ} (hL : 1 ≤ L)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Fin L → Matrix ι ι ℝ) (u : Fin L) (steps : ℕ) :
    walkMat (Q := cycleQuiver L hL) (D := fun _ => ι) M
      (cycleArcWalk hL u steps) (cycleArcWalk_isWalk hL u steps) =
    cycleWalkProd hL (D := fun _ => ι) M u steps := by
  induction steps generalizing u with
  | zero =>
    ext x y
    rw [cycleWalkProd_const_zero]
    have hzero : ∀ (v : Fin L) (hv : u = v),
        walkMat (Q := cycleQuiver L hL) (D := fun _ => ι) M [] hv x y =
        if x = y then 1 else 0 := by
      rintro _ rfl; simp [walkMat, Matrix.one_apply]
    exact hzero (advFin hL u 0) (advFin_zero hL u).symm
  | succ s ih =>
    have hcons := cycleArcWalk_cons hL u s
    have hadv_ks : advFin hL (advFin hL u 1) s = advFin hL u (s + 1) := by
      rw [advFin_add, Nat.add_comm]
    have hw_tail : IsWalk (cycleQuiver L hL) (advFin hL u 1)
        (advFin hL u (s + 1)) (cycleArcWalk hL (advFin hL u 1) s) :=
      hadv_ks ▸ cycleArcWalk_isWalk hL (advFin hL u 1) s
    have hw_cons : IsWalk (cycleQuiver L hL) u (advFin hL u (s + 1))
        (u :: cycleArcWalk hL (advFin hL u 1) s) := ⟨rfl, hw_tail⟩
    rw [walkMat_congr (Q := cycleQuiver L hL) (D := fun _ => ι) M _ hw_cons hcons]
    ext x y
    dsimp only [walkMat]
    rw [Matrix.mul_apply, cycleWalkProd_const_step]
    apply Finset.sum_congr rfl; intro z _
    congr 1
    have htail_eq : ∀ (v : Fin L) (hv : advFin hL (advFin hL u 1) s = v)
        (hwv : IsWalk (cycleQuiver L hL) (advFin hL u 1) v (cycleArcWalk hL (advFin hL u 1) s)),
        walkMat (Q := cycleQuiver L hL) (D := fun _ => ι) M
          (cycleArcWalk hL (advFin hL u 1) s) hwv z y =
        cycleWalkProd hL (D := fun _ => ι) M (advFin hL u 1) s z y := by
      rintro _ rfl hwv
      exact congrFun (congrFun (ih (advFin hL u 1)) z) y
    exact htail_eq (advFin hL u (s + 1)) hadv_ks hw_tail

/-- **HEADLINE THEOREM 5 — Computable Poly-Time Decider for Causal `PGIdentifiable` on ALL `cycleDAG L` (`L ≥ 2`):** -/
theorem cycleDAG_PGIdentifiable_iff_bool
    (L : ℕ) (hL : 2 ≤ L)
    (𝒜 : Finset (Fin L × Fin L)) (h𝒜 : ∀ p ∈ 𝒜, p.1 ≠ p.2)
    (arcs : List (Fin L × ℕ)) (harcs : ∀ a, a ∈ arcs ↔ a ∈ arcPairsToArcs L 𝒜) :
    PGIdentifiable (cycleDAG L (by omega))
      (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ ↔
    hasUnitWindingBool (by omega : 1 ≤ L) arcs = true := by
  rw [cycleDAG_PGIdentifiable_iff_hasUnitWindingCycle L hL 𝒜 h𝒜]
  constructor
  · intro hcyc
    by_contra hnb
    have hfalse : hasUnitWindingBool (by omega : 1 ≤ L) arcs = false := Bool.eq_false_iff.mpr hnb
    obtain ⟨rep, pot, compD, hD, hgauge⟩ :=
      component_gauge_of_bool_false (by omega : 1 ≤ L) harcs hfalse
    obtain ⟨ι, _, _, _, M₁, M₂, hagree, htr_ne⟩ :=
      exists_real_cycle_twin_of_gauge (by omega : 1 ≤ L) rep pot compD hD hgauge
    have htn := hasUnitWindingCycle_imp_arcTNGenInv hcyc
    have heq_Q : ∀ a ∈ arcPairsToArcs L 𝒜, 1 ≤ a.2 →
        walkMat (Q := cycleQuiver L (by omega)) (D := fun _ => ι) M₁
          (cycleArcWalk (by omega) a.1 a.2) (cycleArcWalk_isWalk (by omega) a.1 a.2) =
        walkMat (Q := cycleQuiver L (by omega)) (D := fun _ => ι) M₂
          (cycleArcWalk (by omega) a.1 a.2) (cycleArcWalk_isWalk (by omega) a.1 a.2) := by
      intro a ha hpos
      rw [walkMat_const_cycleArcWalk_eq, walkMat_const_cycleArcWalk_eq, hagree a ha hpos]
    have htr_same := arcTNGenInv_cycle_sound (by omega) heq_Q htn
    have htr_w : ∀ M : Fin L → Matrix ι ι ℝ,
        (walkMat (Q := cycleQuiver L (by omega)) (D := fun _ => ι) M
          (cycleArcWalk (by omega) ⟨0, by omega⟩ L)
          (isWalk_tgt_cast (advFin_self (by omega : 1 ≤ L) (⟨0, by omega⟩ : Fin L))
            (cycleArcWalk_isWalk (by omega) ⟨0, by omega⟩ L))).trace =
        (cycleWalkProd (by omega) (D := fun _ => ι) M ⟨0, by omega⟩ L).trace := by
      intro M
      have hcast : ∀ (v : Fin L) (hv : v = ⟨0, by omega⟩)
          (hwv : IsWalk (cycleQuiver L (by omega)) ⟨0, by omega⟩ v
            (cycleArcWalk (by omega) ⟨0, by omega⟩ L)),
          walkMat (Q := cycleQuiver L (by omega)) (D := fun _ => ι) M
            (cycleArcWalk (by omega) ⟨0, by omega⟩ L) (isWalk_tgt_cast hv hwv) =
          walkMat (Q := cycleQuiver L (by omega)) (D := fun _ => ι) M
            (cycleArcWalk (by omega) ⟨0, by omega⟩ L) hwv := by
        rintro _ rfl _; rfl
      exact congrArg Matrix.trace
        ((hcast _ (advFin_self (by omega : 1 ≤ L) (⟨0, by omega⟩ : Fin L)) _).trans
          (walkMat_const_cycleArcWalk_eq (by omega) M ⟨0, by omega⟩ L))
    rw [htr_w M₁, htr_w M₂] at htr_same
    exact htr_ne htr_same
  · exact hasUnitWindingCycle_of_bool (by omega) (fun a ha => (harcs a).mp ha)

end CycleDAGCausalComplete

end TCQuiverComplete
end Causality
