import Causality.R18.CoupledDumbbellAndSingular332Diff

/-!
# Round 19c, Part 3 (Module `#153`): Free Connecting-Bridge Width on Single-Bridge Coupled Dumbbells
(`Causality.R19.DoubleStarFreeBridgeCompression`)

Formalizes all four headline results of `19c-free-dumbbell-bridges.md` and `19c-free-bridge-check.py`
directly against the repository's hypergraph tensor-network semantics (`evalSubTNK`, `evalFullTNK`,
`boundaryLegs`, `HyperTNEntailsK`, `dumbbellInc`, `coupledDumbbellPrem`) with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — General Single-Bridge (1-Edge-Cut) Hypergraph Decomposition & Two-Partition Contraction:**
   - `bridgeInc hL hR incL incR`: arbitrary finite single-bridge hypergraph `G = L --- e --- R`
     with arbitrary lobes `L, R` and single bridge edge `none = (hL, hR)` (specializing to
     `dumbbellInc m n` via `bridgeInc_cycle_eq_dumbbellInc`).
   - 5-way connected-scope classification `bridge_connected_scope_classify` into
     `(L₀, L₁, R₀, R₁, C)` (`IsL0`, `IsL1`, `IsR0`, `IsR1`, `IsCross`), plus exact boundary
     characterization `boundaryLegs_bridgeInc_iff`.
   - Unconditional two-partition contraction `evalFullTNK_twoPartition`, nonvanishing propagation
     `subnetwork_nonzero_of_full_nonzero`, exact bridge-slice factorizations
     (`evalSubTNK_bridge_L0`, `evalSubTNK_bridge_R0`, `evalSubTNK_bridge_cross`,
     `evalFullTNK_bridge_eq_sum`), and hub linearity `evalSubTNK_linear_at_site`.

2. **Part 2 — Connected-Component Scalar-Ratio Theorem at `d_e = 1` (`19c-free-dumbbell-bridges.md` Proposition 2.1):**
   - `rankOne_outer_eq_scalar_ratio`: rank-1 outer-product uniqueness over every `[Field K]`.
   - **`connected_component_scalar_ratio_d1`**: over **every** `[Field K]`, arbitrary finite lobes
     `L, R`, and arbitrary singular/rectangular tensors at bridge width `d_e = 1`, any separating pair
     forces a **unique** nonzero scalar ratio `λ_C ∈ Kˣ` across every connected component `C` of the
     crossing bipartite graph `B_C`, with `U^A_{S_L} = λ_C • U^B_{S_L}` and `V^A_{S_R} = λ_C⁻¹ • V^B_{S_R}`.

3. **Part 3 — Double-Star Bridge-Width-1 Compression Theorem (`L₁ = R₁ = ∅`, Theorem 3.1):**
   - `NoOpenBridgeScopes`, `HasDoubleStar`, `HasBridgeSeparator`, `HasBridgeWidthOneSeparator`.
   - Step 1 standalone lobe entailments (`leftLobe_entails_of_no_bridgeWidthOne_sep`,
     `rightLobe_entails_of_no_bridgeWidthOne_sep`), Steps 2–3 hub projections (`projectLeftHub`,
     `projectRightHub`), and Step 4 bilinear telescoping (`bilinear_bridge_telescoping`).
   - **`double_star_bridge_width_one_compression`** & **`double_star_hyperTNEntailsK_iff_noBridgeWidthOneSep`**:
     over **every** `[Field K]`, arbitrary finite lobes `L, R`, and arbitrary singular/rectangular
     tensors, whenever `L₁ = R₁ = ∅` and `B_C` contains a double-star `(L_*, R_*)`, separation at
     arbitrary bridge width `d_e ≥ 1` is **equivalent** to separation at **bridge width `d_e = 1`**
     (with corollaries for single crossings, stars, and complete bipartite crossing graphs).

4. **Part 4 — Exact 6-Step Diameter-5 Commuting Polynomial Identity & Arbitrary-Bridge-Width Entailment (§4.1):**
   - **`diameter5_path_sixStep_identity`** & **`diameter5_path_entails_commRing`**: exact 6-step
     polynomial identity for the diameter-5 crossing path `[(0,1),(1,1),(1,2),(2,2),(2,0)]` over
     **every** `[CommRing R]` (plus `tree5_sixStep_identity` for the 5-edge tree).
   - **`diameter5_fourLeg_sixStep_identity`** & **`diameter5_twoTriangle_entails_allBridgeWidths`**:
     arbitrary-dimension, arbitrary-bridge-width (`d_e ≥ 1`), non-commuting rectangular matrix-operator
     extension entailing `Z^A = Z^B` on the two-triangle dumbbell over **every** `[CommRing R]`.

5. **Part 5 — Odd-Prime `(3, 5)` Bridge-Width-1 Witness (`d = 3`, `d_e = 1`, `n = 13`, §4.3):**
   - Exact zero-floating-point `ZMod 15` monomial-matrix replay (`Monom15`, `oddPrime35_monom_all_verified`
     checked by kernel `decide` across all 13 sites, singleton hubs, complementary paths, non-crossing
     arcs, all 16 four-port Kronecker crossing premises, and full lobe monodromies `u, v`).
   - Exact integer polynomial identities (`phi15_factor_x10`, `oddPrime35_trU_bezout`,
     `oddPrime35_gap_mod_phi15`, `oddPrime35_gap_nonzero_of_primRoot`) certifying nonzero gap
     `(1 - ζ⁵)(1 + ζ⁸ + ζ)² ≡ 7ζ⁷ - 7ζ⁶ - 5ζ⁵ + 6ζ⁴ - 6ζ³ + 5ζ² + 7ζ - 7 ≠ 0 (mod Φ₁₅)`.
   - **`oddPrime35_coupledDumbbell_bridgeWidth_one`**, **`oddPrime35_coupledDumbbell_bridgeWidth_one_algClosed`**,
     and **`oddPrime35_not_hyperTNEntailsK`**: full semantic bridge-width-`1`, lobe-width-`3` separating
     witness directly on `dumbbellInc 13 13` and `coupledDumbbellPrem ![3, 5]` over every characteristic-zero
     field containing a primitive 15th root of unity (and every algebraically closed characteristic-zero
     field such as `AlgebraicClosure ℚ`).
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R19
namespace DoubleStarFreeBridgeCompression

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCAffRelLiftAndDiamondSpan
open Causality.TCOneLongArmCutoffAndPrefixBarriers
open Causality.R17.DumbbellBridgeAndSingular332
open Causality.R18.CoupledDumbbellAndSingular332Diff

set_option linter.unusedSectionVars false

/-! ==========================================================================
## Part 1 — General Single-Bridge (1-Edge-Cut) Hypergraph Decomposition
========================================================================== -/

section SingleBridgeDecomposition

variable {EL ER LL LR : Type}

/-- Sites of a single-bridge (1-edge-cut) hypergraph `G = L --- e --- R`. -/
abbrev BridgeSite (EL ER : Type) : Type := EL ⊕ ER

/-- Legs of a single-bridge hypergraph: `none` is the bridge `e = (hL, hR)`,
`some (Sum.inl l)` are left-lobe legs, and `some (Sum.inr r)` are right-lobe legs. -/
abbrev BridgeLeg (LL LR : Type) : Type := Option (LL ⊕ LR)

/-- Incidence map of an arbitrary single-bridge hypergraph `G = L --- e --- R`. -/
def bridgeInc [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR) :
    BridgeSite EL ER → Finset (BridgeLeg LL LR)
  | Sum.inl v => (if v = hL then {none} else ∅) ∪ (incL v).image (fun l => some (Sum.inl l))
  | Sum.inr v => (if v = hR then {none} else ∅) ∪ (incR v).image (fun r => some (Sum.inr r))

/-- Left-lobe site subset of a scope `S ⊆ EL ⊕ ER`. -/
def leftPart [Fintype EL] [DecidableEq EL] [DecidableEq ER]
    (S : Finset (BridgeSite EL ER)) : Finset EL :=
  Finset.univ.filter fun v => Sum.inl v ∈ S

/-- Right-lobe site subset of a scope `S ⊆ EL ⊕ ER`. -/
def rightPart [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (S : Finset (BridgeSite EL ER)) : Finset ER :=
  Finset.univ.filter fun v => Sum.inr v ∈ S

/-- Build a scope `S_L ∪ S_R` on `EL ⊕ ER` from left and right parts. -/
def mkBridgeScope [DecidableEq EL] [DecidableEq ER]
    (SL : Finset EL) (SR : Finset ER) : Finset (BridgeSite EL ER) :=
  SL.image Sum.inl ∪ SR.image Sum.inr

@[simp] lemma mem_leftPart [Fintype EL] [DecidableEq EL] [DecidableEq ER]
    (S : Finset (BridgeSite EL ER)) (v : EL) :
    v ∈ leftPart S ↔ Sum.inl v ∈ S := by
  simp [leftPart]

@[simp] lemma mem_rightPart [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (S : Finset (BridgeSite EL ER)) (v : ER) :
    v ∈ rightPart S ↔ Sum.inr v ∈ S := by
  simp [rightPart]

@[simp] lemma leftPart_mkBridgeScope [Fintype EL] [DecidableEq EL] [DecidableEq ER]
    (SL : Finset EL) (SR : Finset ER) :
    leftPart (mkBridgeScope SL SR) = SL := by
  ext v; simp [mkBridgeScope]

@[simp] lemma rightPart_mkBridgeScope [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (SL : Finset EL) (SR : Finset ER) :
    rightPart (mkBridgeScope SL SR) = SR := by
  ext v; simp [mkBridgeScope]

lemma bridge_scope_eq_mkBridgeScope [Fintype EL] [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (S : Finset (BridgeSite EL ER)) :
    S = mkBridgeScope (leftPart S) (rightPart S) := by
  ext e; cases e <;> simp [mkBridgeScope]

lemma mem_bridgeInc_none [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (e : BridgeSite EL ER) :
    (none : BridgeLeg LL LR) ∈ bridgeInc hL hR incL incR e ↔
      e = Sum.inl hL ∨ e = Sum.inr hR := by
  cases e with
  | inl v => by_cases hv : v = hL <;> simp [bridgeInc, hv]
  | inr v => by_cases hv : v = hR <;> simp [bridgeInc, hv]

lemma mem_bridgeInc_inl [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (e : BridgeSite EL ER) (l : LL) :
    (some (Sum.inl l) : BridgeLeg LL LR) ∈ bridgeInc hL hR incL incR e ↔
      ∃ v : EL, e = Sum.inl v ∧ l ∈ incL v := by
  cases e with
  | inl v => by_cases hv : v = hL <;> simp [bridgeInc, hv]
  | inr v => by_cases hv : v = hR <;> simp [bridgeInc, hv]

lemma mem_bridgeInc_inr [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (e : BridgeSite EL ER) (r : LR) :
    (some (Sum.inr r) : BridgeLeg LL LR) ∈ bridgeInc hL hR incL incR e ↔
      ∃ v : ER, e = Sum.inr v ∧ r ∈ incR v := by
  cases e with
  | inl v => by_cases hv : v = hL <;> simp [bridgeInc, hv]
  | inr v => by_cases hv : v = hR <;> simp [bridgeInc, hv]

/-- Exact characterization of `boundaryLegs (bridgeInc hL hR incL incR) S`. -/
lemma boundaryLegs_bridgeInc_iff
    [Fintype EL] [Fintype ER] [Fintype LL] [Fintype LR]
    [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (S : Finset (BridgeSite EL ER)) :
    ((none : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S ↔
      (hL ∈ leftPart S ∧ hR ∉ rightPart S) ∨ (hL ∉ leftPart S ∧ hR ∈ rightPart S)) ∧
    (∀ l : LL, (some (Sum.inl l) : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S ↔
      l ∈ boundaryLegs incL (leftPart S)) ∧
    (∀ r : LR, (some (Sum.inr r) : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S ↔
      r ∈ boundaryLegs incR (rightPart S)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_bridgeInc_none, mem_leftPart, mem_rightPart]
    constructor
    · rintro ⟨⟨e₁, he₁, rfl | rfl⟩, ⟨e₂, he₂, rfl | rfl⟩⟩
      · exact absurd he₁ he₂
      · exact Or.inl ⟨he₁, he₂⟩
      · exact Or.inr ⟨he₂, he₁⟩
      · exact absurd he₁ he₂
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨Sum.inl hL, h1, Or.inl rfl⟩, ⟨Sum.inr hR, h2, Or.inr rfl⟩⟩
      · exact ⟨⟨Sum.inr hR, h2, Or.inr rfl⟩, ⟨Sum.inl hL, h1, Or.inl rfl⟩⟩
  · intro l
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_bridgeInc_inl, mem_leftPart]
    constructor
    · rintro ⟨⟨_, he₁, v₁, rfl, hl₁⟩, ⟨_, he₂, v₂, rfl, hl₂⟩⟩
      exact ⟨⟨v₁, he₁, hl₁⟩, ⟨v₂, he₂, hl₂⟩⟩
    · rintro ⟨⟨v₁, hv₁, hl₁⟩, ⟨v₂, hv₂, hl₂⟩⟩
      exact ⟨⟨Sum.inl v₁, hv₁, v₁, rfl, hl₁⟩, ⟨Sum.inl v₂, hv₂, v₂, rfl, hl₂⟩⟩
  · intro r
    simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_bridgeInc_inr, mem_rightPart]
    constructor
    · rintro ⟨⟨_, he₁, v₁, rfl, hr₁⟩, ⟨_, he₂, v₂, rfl, hr₂⟩⟩
      exact ⟨⟨v₁, he₁, hr₁⟩, ⟨v₂, he₂, hr₂⟩⟩
    · rintro ⟨⟨v₁, hv₁, hr₁⟩, ⟨v₂, hv₂, hr₂⟩⟩
      exact ⟨⟨Sum.inr v₁, hv₁, v₁, rfl, hr₁⟩, ⟨Sum.inr v₂, hv₂, v₂, rfl, hr₂⟩⟩

/-! ### Five-Way Scope Decomposition `(L₀, L₁, R₀, R₁, C)` -/

/-- Class `L₀`: left-only scope avoiding `hL`. -/
def IsL0 [Fintype EL] [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (hL : EL) (S : Finset (BridgeSite EL ER)) : Prop :=
  rightPart S = ∅ ∧ hL ∉ leftPart S

/-- Class `L₁`: left-only scope containing `hL` (leaving bridge `none` open). -/
def IsL1 [Fintype EL] [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (hL : EL) (S : Finset (BridgeSite EL ER)) : Prop :=
  rightPart S = ∅ ∧ hL ∈ leftPart S

/-- Class `R₀`: right-only scope avoiding `hR`. -/
def IsR0 [Fintype EL] [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (hR : ER) (S : Finset (BridgeSite EL ER)) : Prop :=
  leftPart S = ∅ ∧ hR ∉ rightPart S

/-- Class `R₁`: right-only scope containing `hR` (leaving bridge `none` open). -/
def IsR1 [Fintype EL] [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (hR : ER) (S : Finset (BridgeSite EL ER)) : Prop :=
  leftPart S = ∅ ∧ hR ∈ rightPart S

/-- Class `C`: crossing scope containing both hubs `hL` and `hR` (contracting `none` internally). -/
def IsCross [Fintype EL] [Fintype ER] [DecidableEq EL] [DecidableEq ER]
    (hL : EL) (hR : ER) (S : Finset (BridgeSite EL ER)) : Prop :=
  hL ∈ leftPart S ∧ hR ∈ rightPart S

/-- Every connected scope on an arbitrary single-bridge hypergraph `G = L --- e --- R`
falls into one of the five classes `(L₀, L₁, R₀, R₁, C)`. -/
theorem bridge_connected_scope_classify
    [Fintype EL] [Fintype ER] [Fintype LL] [Fintype LR]
    [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {S : Finset (BridgeSite EL ER)}
    (hConn : IsFactorConn (bridgeInc hL hR incL incR) S) :
    IsL0 hL S ∨ IsL1 hL S ∨ IsR0 hR S ∨ IsR1 hR S ∨ IsCross hL hR S := by
  by_cases hRempty : rightPart S = ∅
  · by_cases hhL : hL ∈ leftPart S
    · exact Or.inr (Or.inl ⟨hRempty, hhL⟩)
    · exact Or.inl ⟨hRempty, hhL⟩
  · by_cases hLempty : leftPart S = ∅
    · by_cases hhR : hR ∈ rightPart S
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hLempty, hhR⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hLempty, hhR⟩))
    · right; right; right; right
      obtain ⟨vL, hvL⟩ := Finset.nonempty_iff_ne_empty.mpr hLempty
      obtain ⟨vR, hvR⟩ := Finset.nonempty_iff_ne_empty.mpr hRempty
      have hStep : ∀ {a b : BridgeSite EL ER},
          Relation.ReflTransGen
            (fun x y => x ∈ S ∧ y ∈ S ∧ FactorAdj (bridgeInc hL hR incL incR) x y) a b →
          a.isLeft → b.isRight → Sum.inl hL ∈ S ∧ Sum.inr hR ∈ S := by
        intro a b hp
        induction hp with
        | refl => intro h1 h2; cases a <;> simp at h1 h2
        | @tail x y _ hxy ih =>
          intro ha hy
          cases hx : x with
          | inl ix =>
            cases hy' : y with
            | inl _ => simp [hy'] at hy
            | inr jy =>
              rcases hxy with ⟨hxS, hyS, ⟨l, hl⟩⟩
              rw [hx] at hxS; rw [hy'] at hyS; rw [hx, hy'] at hl
              rcases Finset.mem_inter.mp hl with ⟨hl1, hl2⟩
              cases l with
              | none =>
                have h1 := (mem_bridgeInc_none hL hR incL incR (Sum.inl ix)).mp hl1
                have h2 := (mem_bridgeInc_none hL hR incL incR (Sum.inr jy)).mp hl2
                simp only [Sum.inl.injEq, reduceCtorEq, or_false, Sum.inr.injEq, false_or] at h1 h2
                subst h1; subst h2; exact ⟨hxS, hyS⟩
              | some a' =>
                cases a' with
                | inl ll =>
                  rcases (mem_bridgeInc_inl hL hR incL incR (Sum.inr jy) ll).mp hl2 with ⟨_, hEq, _⟩
                  cases hEq
                | inr lr =>
                  rcases (mem_bridgeInc_inr hL hR incL incR (Sum.inl ix) lr).mp hl1 with ⟨_, hEq, _⟩
                  cases hEq
          | inr _ => exact ih ha (by simp [hx])
      have hBoth := hStep (hConn.2 (Sum.inl vL) ((mem_leftPart S vL).mp hvL)
        (Sum.inr vR) ((mem_rightPart S vR).mp hvR)) rfl rfl
      exact ⟨(mem_leftPart S hL).mpr hBoth.1, (mem_rightPart S hR).mpr hBoth.2⟩

/-- For any connected scope `S`, leaving the bridge closed (`none ∉ boundaryLegs`) is equivalent
to belonging to `L₀ ∪ R₀ ∪ C` (i.e. avoiding `L₁` and `R₁`). -/
lemma bridge_none_not_mem_boundary_iff_of_conn
    [Fintype EL] [Fintype ER] [Fintype LL] [Fintype LR]
    [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {S : Finset (BridgeSite EL ER)}
    (hConn : IsFactorConn (bridgeInc hL hR incL incR) S) :
    (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S ↔
      IsL0 hL S ∨ IsR0 hR S ∨ IsCross hL hR S := by
  have hNone := (boundaryLegs_bridgeInc_iff hL hR incL incR S).1
  constructor
  · intro hNot
    rcases bridge_connected_scope_classify hL hR incL incR hConn with h | h | h | h | h
    · exact Or.inl h
    · exfalso; apply hNot; rw [hNone]
      exact Or.inl ⟨h.2, by rw [h.1]; simp⟩
    · exact Or.inr (Or.inl h)
    · exfalso; apply hNot; rw [hNone]
      exact Or.inr ⟨by rw [h.1]; simp, h.2⟩
    · exact Or.inr (Or.inr h)
  · rintro (h | h | h) hMem
    · rw [hNone] at hMem
      rcases hMem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h.2 h1
      · rw [h.1] at h2; exact Finset.notMem_empty _ h2
    · rw [hNone] at hMem
      rcases hMem with ⟨h1, _⟩ | ⟨_, h2⟩
      · rw [h.1] at h1; exact Finset.notMem_empty _ h1
      · exact h.2 h2
    · rw [hNone] at hMem
      rcases hMem with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2 h.2
      · exact h1 h.1

/-! ### Unconditional Two-Partition Contraction & Linearity at a Site -/

section GeneralHypergraphLemmas

variable {K : Type} [Field K]

/-- **Unconditional two-partition contraction lemma (`evalFullTNK_twoPartition`):**
For EVERY finite hypergraph `inc : E → Finset L`, EVERY subset `A : Finset E`, and EVERY
tensor assignment `T` over `[Field K]`, the full contraction splits across `boundaryLegs inc A`. -/
theorem evalFullTNK_twoPartition {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E) :
    evalFullTNK inc T ∅ emptyLegAssign =
      ∑ y : LegAssign Dom (boundaryLegs inc A),
        evalSubTNK inc T A (boundaryLegs inc A) y *
        evalSubTNK inc T (Finset.univ \ A) (boundaryLegs inc A) y := by
  let O := boundaryLegs inc A
  let IA := (A.biUnion inc) \ O
  let IB := ((Finset.univ \ A).biUnion inc) \ O
  let IAll := ((Finset.univ : Finset E).biUnion inc) \ ∅
  have hSub : ∀ l, (∃ e : E, l ∈ inc e) → l ∈ IAll := fun l ⟨e, hle⟩ =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hle⟩, Finset.notMem_empty l⟩
  have hO_sub : ∀ l ∈ O, l ∈ IAll := fun l hl => let ⟨⟨e, _, hle⟩, _⟩ := (Finset.mem_filter.mp hl).2; hSub l ⟨e, hle⟩
  have hIA_sub : ∀ l ∈ IA, l ∈ IAll := fun l hl => let ⟨e, _, hle⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1; hSub l ⟨e, hle⟩
  have hIB_sub : ∀ l ∈ IB, l ∈ IAll := fun l hl => let ⟨e, _, hle⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1; hSub l ⟨e, hle⟩
  have hDisjAB : ∀ l, l ∈ IA → l ∉ IB := fun l h1 h2 => by
    rcases Finset.mem_sdiff.mp h1 with ⟨h1u, h1n⟩
    rcases Finset.mem_biUnion.mp h1u with ⟨e1, he1, hl1⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1 with ⟨e2, he2, hl2⟩
    exact h1n (Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨e1, he1, hl1⟩, ⟨e2, (Finset.mem_sdiff.mp he2).2, hl2⟩⟩)
  have hAllCase : ∀ l ∈ IAll, l ∈ O ∨ l ∈ IA ∨ l ∈ IB := fun l hl => by
    by_cases hO : l ∈ O
    · exact Or.inl hO
    · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hl).1 with ⟨e, _, hle⟩
      by_cases he : e ∈ A
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, he, hle⟩, hO⟩))
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩, hle⟩, hO⟩))
  let eLeg : (LegAssign Dom O × LegAssign Dom IA × LegAssign Dom IB) ≃ LegAssign Dom IAll :=
    { toFun := fun ⟨y, wA, wB⟩ leg =>
        if hO : leg.1 ∈ O then y ⟨leg.1, hO⟩
        else if hA : leg.1 ∈ IA then wA ⟨leg.1, hA⟩
        else wB ⟨leg.1, ((hAllCase leg.1 leg.2).resolve_left hO).resolve_left hA⟩
      invFun := fun w => (fun l => w ⟨l.1, hO_sub l.1 l.2⟩, fun l => w ⟨l.1, hIA_sub l.1 l.2⟩, fun l => w ⟨l.1, hIB_sub l.1 l.2⟩)
      left_inv := fun ⟨_, _, _⟩ => Prod.ext (funext fun l => by simp [l.2]) <| Prod.ext
        (funext fun l => by simp [(Finset.mem_sdiff.mp l.2).2, l.2])
        (funext fun l => by
          have hNotA : l.1 ∉ IA := fun hA => hDisjAB l.1 hA l.2
          simp [(Finset.mem_sdiff.mp l.2).2, hNotA])
      right_inv := fun _ => funext fun leg => by
        by_cases hO : leg.1 ∈ O
        · simp [hO]
        · by_cases hA : leg.1 ∈ IA <;> simp [hO, hA] }
  let eSite : (↥A ⊕ ↥(Finset.univ \ A)) ≃ ↥(Finset.univ : Finset E) :=
    { toFun := fun | Sum.inl e => ⟨e.1, Finset.mem_univ _⟩ | Sum.inr e => ⟨e.1, Finset.mem_univ _⟩
      invFun := fun e => if h : e.1 ∈ A then Sum.inl ⟨e.1, h⟩ else Sum.inr ⟨e.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun | Sum.inl e => by simp [e.2] | Sum.inr e => by simp [(Finset.mem_sdiff.mp e.2).2]
      right_inv := fun e => by by_cases h : e.1 ∈ A <;> simp [h] }
  unfold evalFullTNK evalSubTNK
  change (∑ w : LegAssign Dom IAll, _) = _
  rw [← Equiv.sum_comp eLeg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun wA _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun wB _ => ?_
  rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun e _ => ?_) (Finset.prod_congr rfl fun e _ => ?_)
  · congr 1; funext ⟨l, hl⟩; simp only [Finset.notMem_empty, ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
    by_cases hO : l ∈ boundaryLegs inc A
    · have hO' : l ∈ O := hO; simp only [hO, hO', ↓reduceDIte]
    · have hO' : l ∉ O := hO
      have hA : l ∈ IA := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hl⟩, hO⟩
      simp only [hO, hO', hA, ↓reduceDIte]
  · congr 1; funext ⟨l, hl⟩; simp only [Finset.notMem_empty, ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
    by_cases hO : l ∈ boundaryLegs inc A
    · have hO' : l ∈ O := hO; simp only [hO, hO', ↓reduceDIte]
    · have hO' : l ∉ O := hO
      have hB : l ∈ IB := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, hl⟩, hO⟩
      have hNotA : l ∉ IA := fun hA => hDisjAB l hA hB
      simp only [hO, hO', hNotA, ↓reduceDIte]

/-- If the full contraction of a hypergraph is nonzero, then EVERY subnetwork contraction
(on its exact boundary) is nonzero. -/
theorem subnetwork_nonzero_of_full_nonzero {E L : Type} [Fintype E] [DecidableEq E]
    [Fintype L] [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorK K Dom (inc e)) (A : Finset E)
    (hFull : evalFullTNK inc T ∅ emptyLegAssign ≠ 0) :
    evalSubTNK inc T A (boundaryLegs inc A) ≠ 0 := by
  intro hZero
  apply hFull
  rw [evalFullTNK_twoPartition inc T A]
  exact Finset.sum_eq_zero fun y _ => by rw [hZero]; simp

/-- Linearity of `evalSubTNK` in a single site `h₀ ∈ A`. -/
theorem evalSubTNK_linear_at_site {E L ι : Type} [DecidableEq E] [DecidableEq L]
    [Fintype ι] {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (A : Finset E) (O : Finset L) (h₀ : E) (hh₀ : h₀ ∈ A)
    (c : ι → K)
    (Tfam : ι → ∀ e : E, HNTensorK K Dom (inc e))
    (Tcomb : ∀ e : E, HNTensorK K Dom (inc e))
    (hAt : ∀ x, Tcomb h₀ x = ∑ t : ι, c t * Tfam t h₀ x)
    (hOff : ∀ (t : ι) (e : E), e ≠ h₀ → Tcomb e = Tfam t e) :
    ∀ x : LegAssign Dom O,
      evalSubTNK inc Tcomb A O x = ∑ t : ι, c t * evalSubTNK inc (Tfam t) A O x := by
  intro x
  unfold evalSubTNK
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let h0Sub : ↥A := ⟨h₀, hh₀⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h0Sub), hAt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h0Sub), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun e he => ?_
  have hne : e.1 ≠ h₀ := fun hEq => (Finset.ne_of_mem_erase he) (Subtype.ext hEq)
  rw [hOff t e.1 hne]

/-- Site-invariance of `evalSubTNK`: if `T₁` and `T₂` agree on every site in `A`,
their contractions on `A` are identical. -/
lemma evalSubTNK_congr_on_scope {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e))
    (A : Finset E) (O : Finset L)
    (hEq : ∀ e ∈ A, T₁ e = T₂ e) :
    evalSubTNK inc T₁ A O = evalSubTNK inc T₂ A O := by
  funext x; unfold evalSubTNK
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun e _ => by rw [hEq e.1 e.2]

private lemma evalSubTNK_cast_scope {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] (inc : E → Finset L)
    (T : ∀ e, HNTensorK K Dom (inc e)) {A₁ A₂ : Finset E} (hA : A₁ = A₂)
    (y : LegAssign Dom (boundaryLegs inc A₂)) :
    evalSubTNK inc T A₁ (boundaryLegs inc A₁) (cast (by rw [hA]) y) =
      evalSubTNK inc T A₂ (boundaryLegs inc A₂) y := by
  subst hA; rfl

end GeneralHypergraphLemmas

/-! ### Bridge-Slice Extraction & Exact Factorization Lemmas -/

section BridgeFactorization

variable {K : Type} [Field K]
variable [Fintype EL] [Fintype ER] [Fintype LL] [Fintype LR]
variable [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]

/-- Restriction of a bridge domain family `Dom` to left-lobe legs. -/
abbrev DomL (Dom : BridgeLeg LL LR → Type) : LL → Type := fun l => Dom (some (Sum.inl l))

/-- Restriction of a bridge domain family `Dom` to right-lobe legs. -/
abbrev DomR (Dom : BridgeLeg LL LR → Type) : LR → Type := fun r => Dom (some (Sum.inr r))

/-- Left-lobe tensor slice at bridge index `t : Dom none`. -/
def leftSlice (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type}
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (t : Dom none) : ∀ v : EL, HNTensorK K (DomL Dom) (incL v) :=
  fun v x => T (Sum.inl v) fun
    | ⟨none, _⟩ => t
    | ⟨some (Sum.inl l), hl⟩ => x ⟨l, by rcases (mem_bridgeInc_inl ..).mp hl with ⟨_, h, hl'⟩; cases h; exact hl'⟩
    | ⟨some (Sum.inr _), hr⟩ => False.elim <| by rcases (mem_bridgeInc_inr ..).mp hr with ⟨_, h, _⟩; cases h

/-- Right-lobe tensor slice at bridge index `t : Dom none`. -/
def rightSlice (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type}
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (t : Dom none) : ∀ v : ER, HNTensorK K (DomR Dom) (incR v) :=
  fun v x => T (Sum.inr v) fun
    | ⟨none, _⟩ => t
    | ⟨some (Sum.inr r), hr⟩ => x ⟨r, by rcases (mem_bridgeInc_inr ..).mp hr with ⟨_, h, hr'⟩; cases h; exact hr'⟩
    | ⟨some (Sum.inl _), hl⟩ => False.elim <| by rcases (mem_bridgeInc_inl ..).mp hl with ⟨_, h, _⟩; cases h

/-- Non-hub left-lobe tensor (independent of bridge index `t`!). -/
def leftNonHub (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type}
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (v : EL) (hv : v ≠ hL) : HNTensorK K (DomL Dom) (incL v) :=
  fun x => T (Sum.inl v) fun
    | ⟨none, h0⟩ => False.elim <| by rcases (mem_bridgeInc_none ..).mp h0 with h | h <;> cases h; exact hv rfl
    | ⟨some (Sum.inl l), hl⟩ => x ⟨l, by rcases (mem_bridgeInc_inl ..).mp hl with ⟨_, h, hl'⟩; cases h; exact hl'⟩
    | ⟨some (Sum.inr _), hr⟩ => False.elim <| by rcases (mem_bridgeInc_inr ..).mp hr with ⟨_, h, _⟩; cases h

/-- Non-hub right-lobe tensor (independent of bridge index `t`!). -/
def rightNonHub (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type}
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (v : ER) (hv : v ≠ hR) : HNTensorK K (DomR Dom) (incR v) :=
  fun x => T (Sum.inr v) fun
    | ⟨none, h0⟩ => False.elim <| by rcases (mem_bridgeInc_none ..).mp h0 with h | h <;> cases h; exact hv rfl
    | ⟨some (Sum.inr r), hr⟩ => x ⟨r, by rcases (mem_bridgeInc_inr ..).mp hr with ⟨_, h, hr'⟩; cases h; exact hr'⟩
    | ⟨some (Sum.inl _), hl⟩ => False.elim <| by rcases (mem_bridgeInc_inl ..).mp hl with ⟨_, h, _⟩; cases h

lemma leftSlice_eq_leftNonHub (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type}
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (t : Dom none) (v : EL) (hv : v ≠ hL) :
    leftSlice hL hR incL incR T t v = leftNonHub hL hR incL incR T v hv := by
  funext x; dsimp only [leftSlice, leftNonHub]; congr 1; funext ⟨lv, hlv⟩
  rcases lv with _ | l | r
  · rcases (mem_bridgeInc_none ..).mp hlv with h | h <;> cases h; exact absurd rfl hv
  · rfl
  · simp [mem_bridgeInc_inr] at hlv

lemma rightSlice_eq_rightNonHub (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type}
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (t : Dom none) (v : ER) (hv : v ≠ hR) :
    rightSlice hL hR incL incR T t v = rightNonHub hL hR incL incR T v hv := by
  funext x; dsimp only [rightSlice, rightNonHub]; congr 1; funext ⟨lv, hlv⟩
  rcases lv with _ | l | r
  · rcases (mem_bridgeInc_none ..).mp hlv with h | h <;> cases h; exact absurd rfl hv
  · simp [mem_bridgeInc_inl] at hlv
  · rfl

/-- Restrict a boundary assignment on `boundaryLegs (bridgeInc ...) S` to the left boundary. -/
def restrictBoundaryLeft (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} (S : Finset (BridgeSite EL ER))
    (x : LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) S)) :
    LegAssign (DomL Dom) (boundaryLegs incL (leftPart S)) :=
  fun l => x ⟨some (Sum.inl l.1), (boundaryLegs_bridgeInc_iff hL hR incL incR S).2.1 l.1 |>.mpr l.2⟩

/-- Restrict a boundary assignment on `boundaryLegs (bridgeInc ...) S` to the right boundary. -/
def restrictBoundaryRight (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} (S : Finset (BridgeSite EL ER))
    (x : LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) S)) :
    LegAssign (DomR Dom) (boundaryLegs incR (rightPart S)) :=
  fun r => x ⟨some (Sum.inr r.1), (boundaryLegs_bridgeInc_iff hL hR incL incR S).2.2 r.1 |>.mpr r.2⟩

/-- Combine left and right boundary assignments into a boundary assignment on any bridge-closed scope. -/
def mergeBoundaryLR (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} (S : Finset (BridgeSite EL ER))
    (hNoBridge : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S)
    (xL : LegAssign (DomL Dom) (boundaryLegs incL (leftPart S)))
    (xR : LegAssign (DomR Dom) (boundaryLegs incR (rightPart S))) :
    LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) S) :=
  fun leg =>
    match hlv : leg.1 with
    | none => False.elim (hNoBridge (hlv ▸ leg.2))
    | some (Sum.inl l) =>
        xL ⟨l, (boundaryLegs_bridgeInc_iff hL hR incL incR S).2.1 l |>.mp (hlv ▸ leg.2)⟩
    | some (Sum.inr r) =>
        xR ⟨r, (boundaryLegs_bridgeInc_iff hL hR incL incR S).2.2 r |>.mp (hlv ▸ leg.2)⟩

lemma restrictBoundaryLeft_mergeBoundaryLR
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} (S : Finset (BridgeSite EL ER))
    (hNoBridge : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S)
    (xL : LegAssign (DomL Dom) (boundaryLegs incL (leftPart S)))
    (xR : LegAssign (DomR Dom) (boundaryLegs incR (rightPart S))) :
    restrictBoundaryLeft hL hR incL incR S (mergeBoundaryLR hL hR incL incR S hNoBridge xL xR) = xL := by
  funext l; rfl

lemma restrictBoundaryRight_mergeBoundaryLR
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} (S : Finset (BridgeSite EL ER))
    (hNoBridge : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S)
    (xL : LegAssign (DomL Dom) (boundaryLegs incL (leftPart S)))
    (xR : LegAssign (DomR Dom) (boundaryLegs incR (rightPart S))) :
    restrictBoundaryRight hL hR incL incR S (mergeBoundaryLR hL hR incL incR S hNoBridge xL xR) = xR := by
  funext r; rfl

/-- Exact crossing-scope factorization: for any `IsCross hL hR S`, the contraction of `S`
on `bridgeInc` equals `∑ t : Dom none, U_{S_L}(t)(x_L) * V_{S_R}(t)(x_R)`. -/
theorem evalSubTNK_bridge_cross
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (S : Finset (BridgeSite EL ER)) (hCross : IsCross hL hR S)
    (x : LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) S)) :
    evalSubTNK (bridgeInc hL hR incL incR) T S (boundaryLegs (bridgeInc hL hR incL incR) S) x =
      ∑ t : Dom none,
        evalSubTNK incL (leftSlice hL hR incL incR T t) (leftPart S) (boundaryLegs incL (leftPart S))
          (restrictBoundaryLeft hL hR incL incR S x) *
        evalSubTNK incR (rightSlice hL hR incL incR T t) (rightPart S) (boundaryLegs incR (rightPart S))
          (restrictBoundaryRight hL hR incL incR S x) := by
  let inc := bridgeInc hL hR incL incR
  let O := boundaryLegs inc S
  let OL := boundaryLegs incL (leftPart S)
  let OR := boundaryLegs incR (rightPart S)
  let IAll := (S.biUnion inc) \ O
  let IL := ((leftPart S).biUnion incL) \ OL
  let IR := ((rightPart S).biUnion incR) \ OR
  have hBnd := boundaryLegs_bridgeInc_iff hL hR incL incR S
  have hNoneNotO : (none : BridgeLeg LL LR) ∉ O := by
    rw [hBnd.1]; rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact h2 hCross.2
    · exact h1 hCross.1
  have hNoneInIAll : (none : BridgeLeg LL LR) ∈ IAll :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
      ⟨Sum.inl hL, (mem_leftPart S hL).mp hCross.1, (mem_bridgeInc_none hL hR incL incR _).mpr (Or.inl rfl)⟩,
      hNoneNotO⟩
  have hIL_in : ∀ l ∈ IL, (some (Sum.inl l) : BridgeLeg LL LR) ∈ IAll := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hU, hNot⟩
    rcases Finset.mem_biUnion.mp hU with ⟨v, hv, hlv⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨Sum.inl v, (mem_leftPart S v).mp hv,
        (mem_bridgeInc_inl hL hR incL incR _ l).mpr ⟨v, rfl, hlv⟩⟩,
       fun hMem => hNot ((hBnd.2.1 l).mp hMem)⟩
  have hIR_in : ∀ r ∈ IR, (some (Sum.inr r) : BridgeLeg LL LR) ∈ IAll := fun r hr => by
    rcases Finset.mem_sdiff.mp hr with ⟨hU, hNot⟩
    rcases Finset.mem_biUnion.mp hU with ⟨v, hv, hrv⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨Sum.inr v, (mem_rightPart S v).mp hv,
        (mem_bridgeInc_inr hL hR incL incR _ r).mpr ⟨v, rfl, hrv⟩⟩,
       fun hMem => hNot ((hBnd.2.2 r).mp hMem)⟩
  let eLeg : (Dom none × LegAssign (DomL Dom) IL × LegAssign (DomR Dom) IR) ≃ LegAssign Dom IAll :=
    { toFun := fun ⟨t, wL, wR⟩ => fun
        | ⟨none, _⟩ => t
        | ⟨some (Sum.inl l), hmem⟩ => wL ⟨l, by
            rcases Finset.mem_sdiff.mp hmem with ⟨hU, hN⟩
            rcases Finset.mem_biUnion.mp hU with ⟨e, heS, hle⟩
            rcases (mem_bridgeInc_inl ..).mp hle with ⟨v, rfl, hlv'⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, (mem_leftPart S v).mpr heS, hlv'⟩, fun h => hN ((hBnd.2.1 l).mpr h)⟩⟩
        | ⟨some (Sum.inr r), hmem⟩ => wR ⟨r, by
            rcases Finset.mem_sdiff.mp hmem with ⟨hU, hN⟩
            rcases Finset.mem_biUnion.mp hU with ⟨e, heS, hre⟩
            rcases (mem_bridgeInc_inr ..).mp hre with ⟨v, rfl, hrv'⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, (mem_rightPart S v).mpr heS, hrv'⟩, fun h => hN ((hBnd.2.2 r).mpr h)⟩⟩
      invFun := fun w => (w ⟨none, hNoneInIAll⟩, fun l => w ⟨some (Sum.inl l.1), hIL_in l.1 l.2⟩, fun r => w ⟨some (Sum.inr r.1), hIR_in r.1 r.2⟩)
      left_inv := fun ⟨_, _, _⟩ => Prod.ext rfl (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
      right_inv := fun _ => funext fun ⟨lv, _⟩ => by rcases lv with _ | _ | _ <;> rfl }
  let eSite : (↥(leftPart S) ⊕ ↥(rightPart S)) ≃ ↥S :=
    { toFun := fun | Sum.inl v => ⟨Sum.inl v.1, (mem_leftPart S v.1).mp v.2⟩ | Sum.inr v => ⟨Sum.inr v.1, (mem_rightPart S v.1).mp v.2⟩
      invFun := fun | ⟨Sum.inl v, he⟩ => Sum.inl ⟨v, (mem_leftPart S v).mpr he⟩ | ⟨Sum.inr v, he⟩ => Sum.inr ⟨v, (mem_rightPart S v).mpr he⟩
      left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
      right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, _⟩ => rfl }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IAll, _) = _
  rw [← Equiv.sum_comp eLeg, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun wL _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun wR _ => ?_
  rw [← Equiv.prod_comp eSite, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => ?_) (Finset.prod_congr rfl fun v _ => ?_)
  · dsimp only [leftSlice, eSite, Equiv.coe_fn_mk]; congr 1; funext ⟨lv, hlv⟩
    rcases lv with _ | l | r
    · have hN : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := hNoneNotO
      simp only [hN, ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
    · by_cases hO' : l ∈ boundaryLegs incL (leftPart S)
      · have hO'' : (some (Sum.inl l) : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S := (hBnd.2.1 l).mpr hO'
        simp only [hO', hO'', ↓reduceDIte, restrictBoundaryLeft]
      · have hO'' : (some (Sum.inl l) : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := fun h => hO' ((hBnd.2.1 l).mp h)
        simp only [hO', hO'', ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
    · simp [mem_bridgeInc_inr] at hlv
  · dsimp only [rightSlice, eSite, Equiv.coe_fn_mk]; congr 1; funext ⟨lv, hlv⟩
    rcases lv with _ | l | r
    · have hN : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := hNoneNotO
      simp only [hN, ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
    · simp [mem_bridgeInc_inl] at hlv
    · by_cases hO' : r ∈ boundaryLegs incR (rightPart S)
      · have hO'' : (some (Sum.inr r) : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S := (hBnd.2.2 r).mpr hO'
        simp only [hO', hO'', ↓reduceDIte, restrictBoundaryRight]
      · have hO'' : (some (Sum.inr r) : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := fun h => hO' ((hBnd.2.2 r).mp h)
        simp only [hO', hO'', ↓reduceDIte, eLeg, Equiv.coe_fn_mk]

/-- Exact full-contraction factorization across the bridge:
`Z(T) = ∑ t : Dom none, z_L(t) * z_R(t)`. -/
theorem evalFullTNK_bridge_eq_sum
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e)) :
    evalFullTNK (bridgeInc hL hR incL incR) T ∅ emptyLegAssign =
      ∑ t : Dom none,
        evalFullTNK incL (leftSlice hL hR incL incR T t) ∅ emptyLegAssign *
        evalFullTNK incR (rightSlice hL hR incL incR T t) ∅ emptyLegAssign := by
  have hUnivL : leftPart (Finset.univ : Finset (BridgeSite EL ER)) = Finset.univ := by ext v; simp
  have hUnivR : rightPart (Finset.univ : Finset (BridgeSite EL ER)) = Finset.univ := by ext v; simp
  have hBndAll : boundaryLegs (bridgeInc hL hR incL incR) Finset.univ = ∅ := by ext l; simp [boundaryLegs]
  have hBndL : boundaryLegs incL Finset.univ = ∅ := by ext l; simp [boundaryLegs]
  have hBndR : boundaryLegs incR Finset.univ = ∅ := by ext r; simp [boundaryLegs]
  have hCast : ∀ {E L : Type} [DecidableEq L] {Dom' : L → Type} [∀ l, Fintype (Dom' l)]
      (inc' : E → Finset L) (T' : ∀ e, HNTensorK K Dom' (inc' e)) {A₁ A₂ : Finset E} (hA : A₁ = A₂)
      {O₁ : Finset L} (hO : O₁ = ∅) (x₁ : LegAssign Dom' O₁),
      evalSubTNK inc' T' A₁ O₁ x₁ = evalSubTNK inc' T' A₂ ∅ emptyLegAssign := by
    rintro _ _ _ _ _ _ _ _ _ rfl _ rfl x₁
    congr 1; funext ⟨_, hl⟩; exact False.elim (Finset.notMem_empty _ hl)
  let x0 : LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) Finset.univ) :=
    fun leg => False.elim (by rw [hBndAll] at leg; exact Finset.notMem_empty _ leg.2)
  unfold evalFullTNK
  rw [← hCast _ T rfl hBndAll x0, evalSubTNK_bridge_cross hL hR incL incR T Finset.univ (by simp [IsCross]) x0]
  refine Finset.sum_congr rfl fun t _ => congrArg₂ (· * ·)
    (hCast incL _ hUnivL (by rw [hUnivL, hBndL]) _) (hCast incR _ hUnivR (by rw [hUnivR, hBndR]) _)

/-- Exact factorization for `L₀` scopes (left-only avoiding `hL`): independent of the bridge! -/
theorem evalSubTNK_bridge_L0
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (S : Finset (BridgeSite EL ER)) (hL0 : IsL0 hL S)
    (TL : ∀ v : EL, HNTensorK K (DomL Dom) (incL v))
    (hTL : ∀ v (hv : v ∈ leftPart S), TL v = leftNonHub hL hR incL incR T v (fun h => hL0.2 (h ▸ hv)))
    (x : LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) S)) :
    evalSubTNK (bridgeInc hL hR incL incR) T S (boundaryLegs (bridgeInc hL hR incL incR) S) x =
      evalSubTNK incL TL (leftPart S) (boundaryLegs incL (leftPart S))
        (restrictBoundaryLeft hL hR incL incR S x) := by
  let inc := bridgeInc hL hR incL incR
  let IAll := (S.biUnion inc) \ boundaryLegs inc S
  let IL := ((leftPart S).biUnion incL) \ boundaryLegs incL (leftPart S)
  have hBnd := boundaryLegs_bridgeInc_iff hL hR incL incR S
  have hNoRight : ∀ v : ER, Sum.inr v ∉ S := fun v hv => by
    have h := (mem_rightPart S v).mpr hv; rw [hL0.1] at h; exact Finset.notMem_empty _ h
  have hNoHub : Sum.inl hL ∉ S := fun h => hL0.2 ((mem_leftPart S hL).mpr h)
  have hNoNone : (none : BridgeLeg LL LR) ∉ IAll := fun h => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1 with ⟨e, heS, hne⟩
    rcases (mem_bridgeInc_none ..).mp hne with rfl | rfl
    · exact hNoHub heS
    · exact hNoRight hR heS
  have hNoInr : ∀ r : LR, (some (Sum.inr r) : BridgeLeg LL LR) ∉ IAll := fun r h => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1 with ⟨e, heS, hre⟩
    rcases (mem_bridgeInc_inr ..).mp hre with ⟨v, rfl, _⟩; exact hNoRight v heS
  have hIL_in : ∀ l ∈ IL, (some (Sum.inl l) : BridgeLeg LL LR) ∈ IAll := fun l hl => by
    rcases Finset.mem_sdiff.mp hl with ⟨hU, hNot⟩
    rcases Finset.mem_biUnion.mp hU with ⟨v, hv, hlv⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨Sum.inl v, (mem_leftPart S v).mp hv,
      (mem_bridgeInc_inl ..).mpr ⟨v, rfl, hlv⟩⟩, fun h => hNot ((hBnd.2.1 l).mp h)⟩
  let eLeg : LegAssign (DomL Dom) IL ≃ LegAssign Dom IAll :=
    { toFun := fun wL => fun
        | ⟨none, h⟩ => False.elim (hNoNone h)
        | ⟨some (Sum.inr r), h⟩ => False.elim (hNoInr r h)
        | ⟨some (Sum.inl l), h⟩ => wL ⟨l, by
            rcases Finset.mem_sdiff.mp h with ⟨hU, hN⟩
            rcases Finset.mem_biUnion.mp hU with ⟨e, heS, hle⟩
            rcases (mem_bridgeInc_inl ..).mp hle with ⟨v, rfl, hlv'⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, (mem_leftPart S v).mpr heS, hlv'⟩, fun hm => hN ((hBnd.2.1 l).mpr hm)⟩⟩
      invFun := fun w l => w ⟨some (Sum.inl l.1), hIL_in l.1 l.2⟩
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun _ => funext fun ⟨lv, hlv⟩ => by
        rcases lv with _ | l | r
        · exact False.elim (hNoNone hlv)
        · rfl
        · exact False.elim (hNoInr r hlv) }
  let eSite : ↥(leftPart S) ≃ ↥S :=
    { toFun := fun v => ⟨Sum.inl v.1, (mem_leftPart S v.1).mp v.2⟩
      invFun := fun | ⟨Sum.inl v, he⟩ => ⟨v, (mem_leftPart S v).mpr he⟩ | ⟨Sum.inr v, he⟩ => False.elim (hNoRight v he)
      left_inv := fun _ => rfl
      right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr v, he⟩ => False.elim (hNoRight v he) }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IAll, _) = _
  rw [← Equiv.sum_comp eLeg]
  refine Finset.sum_congr rfl fun wL _ => ?_
  rw [← Equiv.prod_comp eSite]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hTL v.1 v.2]; dsimp only [leftNonHub, eSite, Equiv.coe_fn_mk]; congr 1; funext ⟨lv, hlv⟩
  rcases lv with _ | l | r
  · rcases (mem_bridgeInc_none ..).mp hlv with h | h <;> cases h; exact False.elim (hL0.2 v.2)
  · by_cases hO' : l ∈ boundaryLegs incL (leftPart S)
    · have hO'' : (some (Sum.inl l) : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S := (hBnd.2.1 l).mpr hO'
      simp only [hO', hO'', ↓reduceDIte, restrictBoundaryLeft]
    · have hO'' : (some (Sum.inl l) : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := fun h => hO' ((hBnd.2.1 l).mp h)
      simp only [hO', hO'', ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
  · simp [mem_bridgeInc_inr] at hlv

/-- Exact factorization for `R₀` scopes (right-only avoiding `hR`): symmetric to `L₀`. -/
theorem evalSubTNK_bridge_R0
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (S : Finset (BridgeSite EL ER)) (hR0 : IsR0 hR S)
    (TR : ∀ v : ER, HNTensorK K (DomR Dom) (incR v))
    (hTR : ∀ v (hv : v ∈ rightPart S), TR v = rightNonHub hL hR incL incR T v (fun h => hR0.2 (h ▸ hv)))
    (x : LegAssign Dom (boundaryLegs (bridgeInc hL hR incL incR) S)) :
    evalSubTNK (bridgeInc hL hR incL incR) T S (boundaryLegs (bridgeInc hL hR incL incR) S) x =
      evalSubTNK incR TR (rightPart S) (boundaryLegs incR (rightPart S))
        (restrictBoundaryRight hL hR incL incR S x) := by
  let inc := bridgeInc hL hR incL incR
  let IAll := (S.biUnion inc) \ boundaryLegs inc S
  let IR := ((rightPart S).biUnion incR) \ boundaryLegs incR (rightPart S)
  have hBnd := boundaryLegs_bridgeInc_iff hL hR incL incR S
  have hNoLeft : ∀ v : EL, Sum.inl v ∉ S := fun v hv => by
    have h := (mem_leftPart S v).mpr hv; rw [hR0.1] at h; exact Finset.notMem_empty _ h
  have hNoHub : Sum.inr hR ∉ S := fun h => hR0.2 ((mem_rightPart S hR).mpr h)
  have hNoNone : (none : BridgeLeg LL LR) ∉ IAll := fun h => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1 with ⟨e, heS, hne⟩
    rcases (mem_bridgeInc_none ..).mp hne with rfl | rfl
    · exact hNoLeft hL heS
    · exact hNoHub heS
  have hNoInl : ∀ l : LL, (some (Sum.inl l) : BridgeLeg LL LR) ∉ IAll := fun l h => by
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1 with ⟨e, heS, hle⟩
    rcases (mem_bridgeInc_inl ..).mp hle with ⟨v, rfl, _⟩; exact hNoLeft v heS
  have hIR_in : ∀ r ∈ IR, (some (Sum.inr r) : BridgeLeg LL LR) ∈ IAll := fun r hr => by
    rcases Finset.mem_sdiff.mp hr with ⟨hU, hNot⟩
    rcases Finset.mem_biUnion.mp hU with ⟨v, hv, hrv⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨Sum.inr v, (mem_rightPart S v).mp hv,
      (mem_bridgeInc_inr ..).mpr ⟨v, rfl, hrv⟩⟩, fun h => hNot ((hBnd.2.2 r).mp h)⟩
  let eLeg : LegAssign (DomR Dom) IR ≃ LegAssign Dom IAll :=
    { toFun := fun wR => fun
        | ⟨none, h⟩ => False.elim (hNoNone h)
        | ⟨some (Sum.inl l), h⟩ => False.elim (hNoInl l h)
        | ⟨some (Sum.inr r), h⟩ => wR ⟨r, by
            rcases Finset.mem_sdiff.mp h with ⟨hU, hN⟩
            rcases Finset.mem_biUnion.mp hU with ⟨e, heS, hre⟩
            rcases (mem_bridgeInc_inr ..).mp hre with ⟨v, rfl, hrv'⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, (mem_rightPart S v).mpr heS, hrv'⟩, fun hm => hN ((hBnd.2.2 r).mpr hm)⟩⟩
      invFun := fun w r => w ⟨some (Sum.inr r.1), hIR_in r.1 r.2⟩
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun _ => funext fun ⟨lv, hlv⟩ => by
        rcases lv with _ | l | r
        · exact False.elim (hNoNone hlv)
        · exact False.elim (hNoInl l hlv)
        · rfl }
  let eSite : ↥(rightPart S) ≃ ↥S :=
    { toFun := fun v => ⟨Sum.inr v.1, (mem_rightPart S v.1).mp v.2⟩
      invFun := fun | ⟨Sum.inr v, he⟩ => ⟨v, (mem_rightPart S v).mpr he⟩ | ⟨Sum.inl v, he⟩ => False.elim (hNoLeft v he)
      left_inv := fun _ => rfl
      right_inv := fun | ⟨Sum.inr _, _⟩ => rfl | ⟨Sum.inl v, he⟩ => False.elim (hNoLeft v he) }
  unfold evalSubTNK
  change (∑ w : LegAssign Dom IAll, _) = _
  rw [← Equiv.sum_comp eLeg]
  refine Finset.sum_congr rfl fun wR _ => ?_
  rw [← Equiv.prod_comp eSite]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [hTR v.1 v.2]; dsimp only [rightNonHub, eSite, Equiv.coe_fn_mk]; congr 1; funext ⟨lv, hlv⟩
  rcases lv with _ | l | r
  · rcases (mem_bridgeInc_none ..).mp hlv with h | h <;> cases h; exact False.elim (hR0.2 v.2)
  · simp [mem_bridgeInc_inl] at hlv
  · by_cases hO' : r ∈ boundaryLegs incR (rightPart S)
    · have hO'' : (some (Sum.inr r) : BridgeLeg LL LR) ∈ boundaryLegs (bridgeInc hL hR incL incR) S := (hBnd.2.2 r).mpr hO'
      simp only [hO', hO'', ↓reduceDIte, restrictBoundaryRight]
    · have hO'' : (some (Sum.inr r) : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := fun h => hO' ((hBnd.2.2 r).mp h)
      simp only [hO', hO'', ↓reduceDIte, eLeg, Equiv.coe_fn_mk]

end BridgeFactorization

end SingleBridgeDecomposition

/-! ==========================================================================
## Part 2 — Connected-Component Scalar-Ratio Theorem at `d_e = 1`
(`19c-free-dumbbell-bridges.md`, Proposition 2.1)
========================================================================== -/

section ConnectedComponentScalarRatio

variable {K : Type} [Field K]

/-- **Rank-1 outer-product uniqueness over any `[Field K]`:**
If `uA ⊗ vA = uB ⊗ vB` with `uA ≠ 0` and `vA ≠ 0`, then `uB ≠ 0`, `vB ≠ 0`, and there exists
a unique nonzero scalar `lam : K` such that `uA = lam • uB` and `vA = lam⁻¹ • vB`. -/
theorem rankOne_outer_eq_scalar_ratio {α β : Type*}
    {uA uB : α → K} {vA vB : β → K}
    (huA : uA ≠ 0) (hvA : vA ≠ 0)
    (hOuter : ∀ a b, uA a * vA b = uB a * vB b) :
    uB ≠ 0 ∧ vB ≠ 0 ∧ ∃! lam : K, lam ≠ 0 ∧ uA = lam • uB ∧ vA = lam⁻¹ • vB := by
  have hExA : ∃ a₀, uA a₀ ≠ 0 := by
    by_contra h; push Not at h; exact huA (funext h)
  have hExB : ∃ b₀, vA b₀ ≠ 0 := by
    by_contra h; push Not at h; exact hvA (funext h)
  rcases hExA with ⟨a₀, ha₀⟩
  rcases hExB with ⟨b₀, hb₀⟩
  have hProdNe : uB a₀ * vB b₀ ≠ 0 := by rw [← hOuter a₀ b₀]; exact mul_ne_zero ha₀ hb₀
  have huB0 : uB a₀ ≠ 0 := left_ne_zero_of_mul hProdNe
  have hvB0 : vB b₀ ≠ 0 := right_ne_zero_of_mul hProdNe
  have huB : uB ≠ 0 := fun h => huB0 (congrFun h a₀)
  have hvB : vB ≠ 0 := fun h => hvB0 (congrFun h b₀)
  refine ⟨huB, hvB, ?_⟩
  let lam : K := uA a₀ / uB a₀
  have hLamNe : lam ≠ 0 := div_ne_zero ha₀ huB0
  have hLamV : vB b₀ / vA b₀ = lam := by
    rw [div_eq_div_iff hb₀ huB0, mul_comm (vB b₀) (uB a₀), ← hOuter a₀ b₀]
  have hU : uA = lam • uB := by
    funext a; simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := hOuter a b₀
    have h2 : uA a * vA b₀ = (lam * uB a) * vA b₀ := by
      rw [h1, ← hLamV]; field_simp [hb₀]
    exact mul_right_cancel₀ hb₀ h2
  have hV : vA = lam⁻¹ • vB := by
    funext b; simp only [Pi.smul_apply, smul_eq_mul]
    have h1 := hOuter a₀ b
    have h2 : uA a₀ * vA b = uA a₀ * (lam⁻¹ * vB b) := by
      rw [h1]; dsimp only [lam]; field_simp [ha₀, huB0]
    exact mul_left_cancel₀ ha₀ h2
  refine ⟨lam, ⟨hLamNe, hU, hV⟩, ?_⟩
  rintro μ ⟨_, hUμ, _⟩
  have hAt := congrFun (hUμ.symm.trans hU) a₀
  simp only [Pi.smul_apply, smul_eq_mul] at hAt
  exact mul_right_cancel₀ huB0 hAt

variable {EL ER LL LR : Type}
variable [Fintype EL] [Fintype ER] [Fintype LL] [Fintype LR]
variable [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]

/-- Undirected adjacency of the crossing bipartite graph `B_C` on `Finset EL ⊕ Finset ER`. -/
def CrossBipAdj (hL : EL) (hR : ER) (Prem : Finset (Finset (BridgeSite EL ER))) :
    (Finset EL ⊕ Finset ER) → (Finset EL ⊕ Finset ER) → Prop
  | Sum.inl SL, Sum.inr SR => hL ∈ SL ∧ hR ∈ SR ∧ mkBridgeScope SL SR ∈ Prem
  | Sum.inr SR, Sum.inl SL => hL ∈ SL ∧ hR ∈ SR ∧ mkBridgeScope SL SR ∈ Prem
  | _, _ => False

/-- Connectedness in the crossing bipartite graph `B_C`. -/
def CrossBipConn (hL : EL) (hR : ER) (Prem : Finset (Finset (BridgeSite EL ER))) :
    (Finset EL ⊕ Finset ER) → (Finset EL ⊕ Finset ER) → Prop :=
  Relation.ReflTransGen (CrossBipAdj hL hR Prem)

lemma crossBipAdj_symm (hL : EL) (hR : ER) (Prem : Finset (Finset (BridgeSite EL ER)))
    {x y : Finset EL ⊕ Finset ER} (h : CrossBipAdj hL hR Prem x y) :
    CrossBipAdj hL hR Prem y x := by
  cases x <;> cases y <;> simp [CrossBipAdj] at h ⊢
  · exact h
  · exact h

/-- **HEADLINE THEOREM 1 (`connected_component_scalar_ratio_d1`, `19c-free-dumbbell-bridges.md` Proposition 2.1):**
Over **every** `[Field K]`, arbitrary finite lobes `(EL, LL, incL, hL)` and `(ER, LR, incR, hR)`,
and arbitrary singular/rectangular tensors `(T_A, T_B)` with bridge width `d_e = 1`
(`Fintype.card (Dom none) = 1`, unique bridge index `t₀`), if `(T_A, T_B)` agrees on all crossing
premises in `Prem` and separates the full contraction `Z(T_A) ≠ Z(T_B)`, then for EVERY vertex `v₀`
incident to an edge of `B_C`, there exists a **unique** nonzero scalar `lam : K` (`lam ≠ 0`) such that:
- `U^A_{S_L} = lam • U^B_{S_L}` for every `S_L` in the connected component of `v₀`, and
- `V^A_{S_R} = lam⁻¹ • V^B_{S_R}` for every `S_R` in the connected component of `v₀`. -/
theorem connected_component_scalar_ratio_d1
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (hCard1 : Fintype.card (Dom none) = 1) (t₀ : Dom none)
    (T_A T_B : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (hPrem : ∀ S ∈ Prem, IsCross hL hR S →
      evalSubTNK (bridgeInc hL hR incL incR) T_A S (boundaryLegs (bridgeInc hL hR incL incR) S) =
      evalSubTNK (bridgeInc hL hR incL incR) T_B S (boundaryLegs (bridgeInc hL hR incL incR) S))
    (hGap : evalFullTNK (bridgeInc hL hR incL incR) T_A ∅ emptyLegAssign ≠
            evalFullTNK (bridgeInc hL hR incL incR) T_B ∅ emptyLegAssign)
    (v₀ : Finset EL ⊕ Finset ER)
    (hv₀ : ∃ w, CrossBipAdj hL hR Prem v₀ w) :
    ∃! lam : K, lam ≠ 0 ∧
      (∀ SL : Finset EL, CrossBipConn hL hR Prem v₀ (Sum.inl SL) →
        evalSubTNK incL (leftSlice hL hR incL incR T_A t₀) SL (boundaryLegs incL SL) =
          lam • evalSubTNK incL (leftSlice hL hR incL incR T_B t₀) SL (boundaryLegs incL SL)) ∧
      (∀ SR : Finset ER, CrossBipConn hL hR Prem v₀ (Sum.inr SR) →
        evalSubTNK incR (rightSlice hL hR incL incR T_A t₀) SR (boundaryLegs incR SR) =
          lam⁻¹ • evalSubTNK incR (rightSlice hL hR incL incR T_B t₀) SR (boundaryLegs incR SR)) := by
  have hUniqT : ∀ t : Dom none, t = t₀ := fun t => by
    have hSub : Subsingleton (Dom none) := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hCard1)
    exact Subsingleton.elim t t₀
  have hSumOne : ∀ f : Dom none → K, ∑ t : Dom none, f t = f t₀ := fun f =>
    Finset.sum_eq_single t₀ (fun t _ ht => absurd (hUniqT t) ht) (fun h => absurd (Finset.mem_univ t₀) h)
  -- Helper proving the claim under the asymmetric hypothesis `Z(T_A) ≠ 0`.
  have hCore : ∀ (TA TB : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e)),
      (∀ S ∈ Prem, IsCross hL hR S →
        evalSubTNK (bridgeInc hL hR incL incR) TA S (boundaryLegs (bridgeInc hL hR incL incR) S) =
        evalSubTNK (bridgeInc hL hR incL incR) TB S (boundaryLegs (bridgeInc hL hR incL incR) S)) →
      evalFullTNK (bridgeInc hL hR incL incR) TA ∅ emptyLegAssign ≠ 0 →
      ∃! lam : K, lam ≠ 0 ∧
        (∀ SL : Finset EL, CrossBipConn hL hR Prem v₀ (Sum.inl SL) →
          evalSubTNK incL (leftSlice hL hR incL incR TA t₀) SL (boundaryLegs incL SL) =
            lam • evalSubTNK incL (leftSlice hL hR incL incR TB t₀) SL (boundaryLegs incL SL)) ∧
        (∀ SR : Finset ER, CrossBipConn hL hR Prem v₀ (Sum.inr SR) →
          evalSubTNK incR (rightSlice hL hR incL incR TA t₀) SR (boundaryLegs incR SR) =
            lam⁻¹ • evalSubTNK incR (rightSlice hL hR incL incR TB t₀) SR (boundaryLegs incR SR)) := by
    intro TA TB hPr hZA
    rw [evalFullTNK_bridge_eq_sum, hSumOne] at hZA
    have hzL_ne : evalFullTNK incL (leftSlice hL hR incL incR TA t₀) ∅ emptyLegAssign ≠ 0 :=
      left_ne_zero_of_mul hZA
    have hzR_ne : evalFullTNK incR (rightSlice hL hR incL incR TA t₀) ∅ emptyLegAssign ≠ 0 :=
      right_ne_zero_of_mul hZA
    let UA (SL : Finset EL) := evalSubTNK incL (leftSlice hL hR incL incR TA t₀) SL (boundaryLegs incL SL)
    let UB (SL : Finset EL) := evalSubTNK incL (leftSlice hL hR incL incR TB t₀) SL (boundaryLegs incL SL)
    let VA (SR : Finset ER) := evalSubTNK incR (rightSlice hL hR incL incR TA t₀) SR (boundaryLegs incR SR)
    let VB (SR : Finset ER) := evalSubTNK incR (rightSlice hL hR incL incR TB t₀) SR (boundaryLegs incR SR)
    have hUA_ne : ∀ SL : Finset EL, UA SL ≠ 0 := fun SL =>
      subnetwork_nonzero_of_full_nonzero incL (leftSlice hL hR incL incR TA t₀) SL hzL_ne
    have hVA_ne : ∀ SR : Finset ER, VA SR ≠ 0 := fun SR =>
      subnetwork_nonzero_of_full_nonzero incR (rightSlice hL hR incL incR TA t₀) SR hzR_ne
    -- Every crossing edge `(SL, SR)` satisfies outer-product equality `UA SL ⊗ VA SR = UB SL ⊗ VB SR`.
    have hEdgeOuter : ∀ (SL : Finset EL) (SR : Finset ER),
        hL ∈ SL → hR ∈ SR → mkBridgeScope SL SR ∈ Prem →
        ∀ xL xR, UA SL xL * VA SR xR = UB SL xL * VB SR xR := by
      intro SL SR hhL hhR hMem xL xR
      let S := mkBridgeScope SL SR
      have hCross : IsCross hL hR S := by simp [IsCross, S, hhL, hhR]
      have hNoBridge : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := by
        rw [(boundaryLegs_bridgeInc_iff hL hR incL incR S).1]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact h2 hCross.2; exact h1 hCross.1
      have hSL : leftPart S = SL := leftPart_mkBridgeScope SL SR
      have hSR : rightPart S = SR := rightPart_mkBridgeScope SL SR
      let x := mergeBoundaryLR hL hR incL incR S hNoBridge (cast (by rw [hSL]) xL) (cast (by rw [hSR]) xR)
      have hEq := congrFun (hPr S hMem hCross) x
      rw [evalSubTNK_bridge_cross hL hR incL incR TA S hCross x,
          evalSubTNK_bridge_cross hL hR incL incR TB S hCross x,
          hSumOne, hSumOne, restrictBoundaryLeft_mergeBoundaryLR, restrictBoundaryRight_mergeBoundaryLR,
          evalSubTNK_cast_scope incL _ hSL xL, evalSubTNK_cast_scope incR _ hSR xR,
          evalSubTNK_cast_scope incL _ hSL xL, evalSubTNK_cast_scope incR _ hSR xR] at hEq
      exact hEq
    have hSmulCancel : ∀ {α : Type} {c₁ c₂ : K} {f : α → K}, f ≠ 0 → c₁ • f = c₂ • f → c₁ = c₂ := by
      intro α c₁ c₂ f hf hEq
      have hEx : ∃ a, f a ≠ 0 := by by_contra h; push Not at h; exact hf (funext h)
      rcases hEx with ⟨a, ha⟩
      have hAt := congrFun hEq a; simp only [Pi.smul_apply, smul_eq_mul] at hAt
      exact mul_right_cancel₀ ha hAt
    rcases hv₀ with ⟨w₀, hw₀⟩
    have hInit : ∃ lam : K, lam ≠ 0 ∧
        (∀ SL, v₀ = Sum.inl SL → UA SL = lam • UB SL ∧ UB SL ≠ 0) ∧
        (∀ SR, v₀ = Sum.inr SR → VA SR = lam⁻¹ • VB SR ∧ VB SR ≠ 0) := by
      rcases v₀ with SL₀ | SR₀ <;> rcases w₀ with SL₁ | SR₁
      · exact False.elim hw₀
      · obtain ⟨hUBne, _, lam, ⟨hLamNe, hU, _⟩, _⟩ :=
          rankOne_outer_eq_scalar_ratio (hUA_ne SL₀) (hVA_ne SR₁) (hEdgeOuter SL₀ SR₁ hw₀.1 hw₀.2.1 hw₀.2.2)
        exact ⟨lam, hLamNe, (fun SL h => by cases h; exact ⟨hU, hUBne⟩), (fun _ h => by cases h)⟩
      · obtain ⟨_, hVBne, lam, ⟨hLamNe, _, hV⟩, _⟩ :=
          rankOne_outer_eq_scalar_ratio (hUA_ne SL₁) (hVA_ne SR₀) (hEdgeOuter SL₁ SR₀ hw₀.1 hw₀.2.1 hw₀.2.2)
        exact ⟨lam, hLamNe, (fun _ h => by cases h), (fun SR h => by cases h; exact ⟨hV, hVBne⟩)⟩
      · exact False.elim hw₀
    rcases hInit with ⟨lam, hLamNe, hInitL, hInitR⟩
    have hProp : ∀ v : Finset EL ⊕ Finset ER, CrossBipConn hL hR Prem v₀ v →
        match v with
        | Sum.inl SL => UA SL = lam • UB SL ∧ UB SL ≠ 0
        | Sum.inr SR => VA SR = lam⁻¹ • VB SR ∧ VB SR ≠ 0 := by
      intro v hp
      induction hp with
      | refl => rcases v₀ with SL₀ | SR₀; exact hInitL SL₀ rfl; exact hInitR SR₀ rfl
      | @tail x y _ hxy ih =>
        rcases x with SL | SR <;> rcases y with SL' | SR'
        · exact False.elim hxy
        · obtain ⟨_, hVBne, μ, ⟨_, hUμ, hVμ⟩, _⟩ :=
            rankOne_outer_eq_scalar_ratio (hUA_ne SL) (hVA_ne SR') (hEdgeOuter SL SR' hxy.1 hxy.2.1 hxy.2.2)
          have hEqLam : μ = lam := hSmulCancel ih.2 (hUμ.symm.trans ih.1)
          subst hEqLam; exact ⟨hVμ, hVBne⟩
        · obtain ⟨hUBne, _, μ, ⟨_, hUμ, hVμ⟩, _⟩ :=
            rankOne_outer_eq_scalar_ratio (hUA_ne SL') (hVA_ne SR) (hEdgeOuter SL' SR hxy.1 hxy.2.1 hxy.2.2)
          have hEqLam : μ = lam := inv_injective (hSmulCancel ih.2 (hVμ.symm.trans ih.1))
          subst hEqLam; exact ⟨hUμ, hUBne⟩
        · exact False.elim hxy
    refine ⟨lam, ⟨hLamNe, fun SL h => (hProp (Sum.inl SL) h).1, fun SR h => (hProp (Sum.inr SR) h).1⟩, ?_⟩
    rintro μ ⟨_, hμL, hμR⟩
    cases hv : v₀ with
    | inl SL₀ =>
      have h0 := hProp (Sum.inl SL₀) (hv ▸ Relation.ReflTransGen.refl)
      exact hSmulCancel h0.2 ((hμL SL₀ (hv ▸ Relation.ReflTransGen.refl)).symm.trans h0.1)
    | inr SR₀ =>
      have h0 := hProp (Sum.inr SR₀) (hv ▸ Relation.ReflTransGen.refl)
      exact inv_injective (hSmulCancel h0.2 ((hμR SR₀ (hv ▸ Relation.ReflTransGen.refl)).symm.trans h0.1))
  -- Case split on `Z(T_A) ≠ 0` vs `Z(T_B) ≠ 0` (at least one holds since `Z(T_A) ≠ Z(T_B)`).
  by_cases hZA : evalFullTNK (bridgeInc hL hR incL incR) T_A ∅ emptyLegAssign ≠ 0
  · exact hCore T_A T_B hPrem hZA
  · push Not at hZA
    have hZB : evalFullTNK (bridgeInc hL hR incL incR) T_B ∅ emptyLegAssign ≠ 0 := by
      intro h0; exact hGap (hZA.trans h0.symm)
    obtain ⟨μ, ⟨hμNe, hμL, hμR⟩, hμUniq⟩ :=
      hCore T_B T_A (fun S hS hC => (hPrem S hS hC).symm) hZB
    refine ⟨μ⁻¹, ⟨inv_ne_zero hμNe, ?_, ?_⟩, ?_⟩
    · intro SL hConn
      rw [hμL SL hConn, smul_smul, inv_mul_cancel₀ hμNe, one_smul]
    · intro SR hConn
      rw [inv_inv, hμR SR hConn, smul_smul, mul_inv_cancel₀ hμNe, one_smul]
    · rintro lam ⟨hLamNe, hLamL, hLamR⟩
      have hInv : lam⁻¹ = μ := hμUniq lam⁻¹ ⟨inv_ne_zero hLamNe,
        fun SL hConn => by rw [hLamL SL hConn, smul_smul, inv_mul_cancel₀ hLamNe, one_smul],
        fun SR hConn => by rw [inv_inv, hLamR SR hConn, smul_smul, mul_inv_cancel₀ hLamNe, one_smul]⟩
      rw [← hInv, inv_inv]

end ConnectedComponentScalarRatio

/-! ==========================================================================
## Part 3 — Double-Star Bridge-Width-1 Compression Theorem (`L₁ = R₁ = ∅`)
(`19c-free-dumbbell-bridges.md`, Theorem 3.1)
========================================================================== -/

section DoubleStarCompression

variable {EL ER LL LR : Type}
variable [Fintype EL] [Fintype ER] [Fintype LL] [Fintype LR]
variable [DecidableEq EL] [DecidableEq ER] [DecidableEq LL] [DecidableEq LR]

/-- No one-sided scope opens the bridge (`L₁ = R₁ = ∅`): every premise lies in `L₀ ∪ R₀ ∪ C`. -/
def NoOpenBridgeScopes (hL : EL) (hR : ER) (Prem : Finset (Finset (BridgeSite EL ER))) : Prop :=
  ∀ S ∈ Prem, IsL0 hL S ∨ IsR0 hR S ∨ IsCross hL hR S

/-- The crossing bipartite graph `B_C` contains a double-star `(L_*, R_*)`:
`(L_*, R_*) ∈ C`, `(S_L, R_*) ∈ C` for every crossing `S`, and `(L_*, S_R) ∈ C` for every crossing `S`. -/
def HasDoubleStar (hL : EL) (hR : ER) (Prem : Finset (Finset (BridgeSite EL ER))) : Prop :=
  ∃ (Lstar : Finset EL) (Rstar : Finset ER),
    hL ∈ Lstar ∧ hR ∈ Rstar ∧
    mkBridgeScope Lstar Rstar ∈ Prem ∧
    (∀ S ∈ Prem, IsCross hL hR S → mkBridgeScope (leftPart S) Rstar ∈ Prem) ∧
    (∀ S ∈ Prem, IsCross hL hR S → mkBridgeScope Lstar (rightPart S) ∈ Prem)

/-- Exact-boundary premise suite on `bridgeInc hL hR incL incR` for `HyperTNEntailsK`. -/
def bridgeExactPrem (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER))) :
    Finset (Finset (BridgeSite EL ER) × Finset (BridgeLeg LL LR)) :=
  Prem.image fun S => (S, boundaryLegs (bridgeInc hL hR incL incR) S)

/-- Existence of a separating twin of **arbitrary** bridge width `d_e ≥ 1` over `K`. -/
def HasBridgeSeparator (K : Type) [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER))) : Prop :=
  ∃ (Dom : BridgeLeg LL LR → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l))
    (T_A T_B : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e)),
    (∀ S ∈ Prem,
      evalSubTNK (bridgeInc hL hR incL incR) T_A S (boundaryLegs (bridgeInc hL hR incL incR) S) =
      evalSubTNK (bridgeInc hL hR incL incR) T_B S (boundaryLegs (bridgeInc hL hR incL incR) S)) ∧
    evalFullTNK (bridgeInc hL hR incL incR) T_A ∅ ≠
      evalFullTNK (bridgeInc hL hR incL incR) T_B ∅

/-- Existence of a separating twin of **bridge width `d_e = 1`** (`Fintype.card (Dom none) = 1`) over `K`. -/
def HasBridgeWidthOneSeparator (K : Type) [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER))) : Prop :=
  ∃ (Dom : BridgeLeg LL LR → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
    Fintype.card (Dom none) = 1 ∧
    ∃ (T_A T_B : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e)),
      (∀ S ∈ Prem,
        evalSubTNK (bridgeInc hL hR incL incR) T_A S (boundaryLegs (bridgeInc hL hR incL incR) S) =
        evalSubTNK (bridgeInc hL hR incL incR) T_B S (boundaryLegs (bridgeInc hL hR incL incR) S)) ∧
      evalFullTNK (bridgeInc hL hR incL incR) T_A ∅ ≠
        evalFullTNK (bridgeInc hL hR incL incR) T_B ∅

lemma not_hasBridgeSeparator_iff_hyperTNEntailsK (K : Type) [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER))) :
    ¬ HasBridgeSeparator K hL hR incL incR Prem ↔
      HyperTNEntailsK K (bridgeInc hL hR incL incR) (bridgeExactPrem hL hR incL incR Prem) := by
  unfold HasBridgeSeparator HyperTNEntailsK bridgeExactPrem
  constructor
  · intro hNo Dom _ _ T_A T_B hPr
    by_contra hNe
    apply hNo
    exact ⟨Dom, inferInstance, inferInstance, T_A, T_B,
      fun S hS => hPr (S, boundaryLegs (bridgeInc hL hR incL incR) S)
        (Finset.mem_image.mpr ⟨S, hS, rfl⟩), hNe⟩
  · rintro hEnt ⟨Dom, _, _, T_A, T_B, hPr, hNe⟩
    apply hNe
    apply hEnt Dom T_A T_B
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
    exact hPr S hS

/-- All-ones tensor contraction on `Fin 1` wire domains evaluates to `1` identically. -/
private lemma evalSubTNK_allOnes_fin1 {K E L : Type} [Field K] [DecidableEq L]
    (inc : E → Finset L) (A : Finset E) (O : Finset L)
    (x : LegAssign (fun _ : L => Fin 1) O) :
    evalSubTNK inc (K := K) (Dom := fun _ : L => Fin 1) (fun _ _ => 1) A O x = 1 := by
  unfold evalSubTNK
  let w0 : LegAssign (fun _ : L => Fin 1) ((A.biUnion inc) \ O) := fun _ => 0
  have hUniq : ∀ w : LegAssign (fun _ : L => Fin 1) ((A.biUnion inc) \ O), w = w0 :=
    fun w => funext fun l => Fin.eq_zero (w l)
  rw [Finset.sum_eq_single w0 (fun w _ hne => absurd (hUniq w) hne)
    (fun h => absurd (Finset.mem_univ w0) h)]
  exact Finset.prod_eq_one fun _ _ => rfl

/-- **Step 1 (Left lobe):** If `(G, Prem)` has NO bridge-width-1 separator and `L₁ = R₁ = ∅`,
then `L₀ ∪ L_C ⊨ z_L` on the left lobe `L`. -/
theorem leftLobe_entails_of_no_bridgeWidthOne_sep {K : Type} [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (hNoOpen : NoOpenBridgeScopes hL hR Prem)
    (hNoD1 : ¬ HasBridgeWidthOneSeparator K hL hR incL incR Prem)
    {DL : LL → Type} [∀ l, Fintype (DL l)] [∀ l, DecidableEq (DL l)]
    (TLA TLB : ∀ v : EL, HNTensorK K DL (incL v))
    (hL0 : ∀ S ∈ Prem, IsL0 hL S →
      evalSubTNK incL TLA (leftPart S) (boundaryLegs incL (leftPart S)) =
      evalSubTNK incL TLB (leftPart S) (boundaryLegs incL (leftPart S)))
    (hLC : ∀ S ∈ Prem, IsCross hL hR S →
      evalSubTNK incL TLA (leftPart S) (boundaryLegs incL (leftPart S)) =
      evalSubTNK incL TLB (leftPart S) (boundaryLegs incL (leftPart S))) :
    evalFullTNK incL TLA ∅ emptyLegAssign = evalFullTNK incL TLB ∅ emptyLegAssign := by
  let Dom : BridgeLeg LL LR → Type
    | none => Fin 1 | some (Sum.inl l) => DL l | some (Sum.inr _) => Fin 1
  let : ∀ l, Fintype (Dom l) := fun | none => inferInstance | some (Sum.inl _) => inferInstance | some (Sum.inr _) => inferInstance
  let : ∀ l, DecidableEq (Dom l) := fun | none => inferInstance | some (Sum.inl _) => inferInstance | some (Sum.inr _) => inferInstance
  let liftL (TL : ∀ v : EL, HNTensorK K DL (incL v)) :
      ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e) := fun
    | Sum.inl v, x => TL v fun l => x ⟨some (Sum.inl l.1), (mem_bridgeInc_inl ..).mpr ⟨v, rfl, l.2⟩⟩
    | Sum.inr _, _ => 1
  have hLS : ∀ TL t, leftSlice hL hR incL incR (liftL TL) t = TL := fun _ _ => funext fun _ => funext fun _ => rfl
  have hRS : ∀ TL t, rightSlice hL hR incL incR (liftL TL) t = fun _ _ => 1 := fun _ _ => funext fun _ => funext fun _ => rfl
  by_contra hNe; apply hNoD1
  refine ⟨Dom, inferInstance, inferInstance, Fintype.card_fin 1, liftL TLA, liftL TLB, fun S hS => ?_, fun hEq => ?_⟩
  · rcases hNoOpen S hS with hIsL0 | hIsR0 | hIsCross
    · funext x
      rw [evalSubTNK_bridge_L0 hL hR incL incR (liftL TLA) S hIsL0 TLA (fun _ _ => rfl) x,
          evalSubTNK_bridge_L0 hL hR incL incR (liftL TLB) S hIsL0 TLB (fun _ _ => rfl) x, hL0 S hS hIsL0]
    · funext x
      rw [evalSubTNK_bridge_R0 hL hR incL incR (liftL TLA) S hIsR0 (fun _ _ => 1) (fun _ _ => rfl) x,
          evalSubTNK_bridge_R0 hL hR incL incR (liftL TLB) S hIsR0 (fun _ _ => 1) (fun _ _ => rfl) x]
    · funext x
      rw [evalSubTNK_bridge_cross hL hR incL incR (liftL TLA) S hIsCross x,
          evalSubTNK_bridge_cross hL hR incL incR (liftL TLB) S hIsCross x]
      exact Finset.sum_congr rfl fun t _ => by rw [hLS, hLS, hRS, hRS, hLC S hS hIsCross]
  · have hAt := congrFun hEq emptyLegAssign
    rw [evalFullTNK_bridge_eq_sum, evalFullTNK_bridge_eq_sum] at hAt
    change (∑ t : Fin 1, _) = (∑ t : Fin 1, _) at hAt
    simp only [Fin.sum_univ_one, hLS, hRS] at hAt
    unfold evalFullTNK at hAt
    rw [evalSubTNK_allOnes_fin1 incR Finset.univ ∅ emptyLegAssign, mul_one, mul_one] at hAt
    exact hNe hAt

/-- **Step 1 (Right lobe, symmetric):** If `(G, Prem)` has NO bridge-width-1 separator and
`L₁ = R₁ = ∅`, then `R₀ ∪ R_C ⊨ z_R` on the right lobe `R`. -/
theorem rightLobe_entails_of_no_bridgeWidthOne_sep {K : Type} [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (hNoOpen : NoOpenBridgeScopes hL hR Prem)
    (hNoD1 : ¬ HasBridgeWidthOneSeparator K hL hR incL incR Prem)
    {DR : LR → Type} [∀ r, Fintype (DR r)] [∀ r, DecidableEq (DR r)]
    (TRA TRB : ∀ v : ER, HNTensorK K DR (incR v))
    (hR0 : ∀ S ∈ Prem, IsR0 hR S →
      evalSubTNK incR TRA (rightPart S) (boundaryLegs incR (rightPart S)) =
      evalSubTNK incR TRB (rightPart S) (boundaryLegs incR (rightPart S)))
    (hRC : ∀ S ∈ Prem, IsCross hL hR S →
      evalSubTNK incR TRA (rightPart S) (boundaryLegs incR (rightPart S)) =
      evalSubTNK incR TRB (rightPart S) (boundaryLegs incR (rightPart S))) :
    evalFullTNK incR TRA ∅ emptyLegAssign = evalFullTNK incR TRB ∅ emptyLegAssign := by
  let Dom : BridgeLeg LL LR → Type
    | none => Fin 1 | some (Sum.inl _) => Fin 1 | some (Sum.inr r) => DR r
  let : ∀ l, Fintype (Dom l) := fun | none => inferInstance | some (Sum.inl _) => inferInstance | some (Sum.inr _) => inferInstance
  let : ∀ l, DecidableEq (Dom l) := fun | none => inferInstance | some (Sum.inl _) => inferInstance | some (Sum.inr _) => inferInstance
  let liftR (TR : ∀ v : ER, HNTensorK K DR (incR v)) :
      ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e) := fun
    | Sum.inl _, _ => 1
    | Sum.inr v, x => TR v fun r => x ⟨some (Sum.inr r.1), (mem_bridgeInc_inr ..).mpr ⟨v, rfl, r.2⟩⟩
  have hLS : ∀ TR t, leftSlice hL hR incL incR (liftR TR) t = fun _ _ => 1 := fun _ _ => funext fun _ => funext fun _ => rfl
  have hRS : ∀ TR t, rightSlice hL hR incL incR (liftR TR) t = TR := fun _ _ => funext fun _ => funext fun _ => rfl
  by_contra hNe; apply hNoD1
  refine ⟨Dom, inferInstance, inferInstance, Fintype.card_fin 1, liftR TRA, liftR TRB, fun S hS => ?_, fun hEq => ?_⟩
  · rcases hNoOpen S hS with hIsL0 | hIsR0 | hIsCross
    · funext x
      rw [evalSubTNK_bridge_L0 hL hR incL incR (liftR TRA) S hIsL0 (fun _ _ => 1) (fun _ _ => rfl) x,
          evalSubTNK_bridge_L0 hL hR incL incR (liftR TRB) S hIsL0 (fun _ _ => 1) (fun _ _ => rfl) x]
    · funext x
      rw [evalSubTNK_bridge_R0 hL hR incL incR (liftR TRA) S hIsR0 TRA (fun _ _ => rfl) x,
          evalSubTNK_bridge_R0 hL hR incL incR (liftR TRB) S hIsR0 TRB (fun _ _ => rfl) x, hR0 S hS hIsR0]
    · funext x
      rw [evalSubTNK_bridge_cross hL hR incL incR (liftR TRA) S hIsCross x,
          evalSubTNK_bridge_cross hL hR incL incR (liftR TRB) S hIsCross x]
      exact Finset.sum_congr rfl fun t _ => by rw [hLS, hLS, hRS, hRS, hRC S hS hIsCross]
  · have hAt := congrFun hEq emptyLegAssign
    rw [evalFullTNK_bridge_eq_sum, evalFullTNK_bridge_eq_sum] at hAt
    change (∑ t : Fin 1, _) = (∑ t : Fin 1, _) at hAt
    simp only [Fin.sum_univ_one, hLS, hRS] at hAt
    unfold evalFullTNK at hAt
    rw [evalSubTNK_allOnes_fin1 incL Finset.univ ∅ emptyLegAssign, one_mul, one_mul] at hAt
    exact hNe hAt

/-- **Step 4 — Bilinear bridge telescoping identity:**
If `⟨B_L^A, M⟩ = ⟨B_L^B, M⟩` and `⟨M, B_R^A⟩ = ⟨M, B_R^B⟩`, then
`⟨B_L^A, M, B_R^A⟩ = ⟨B_L^B, M, B_R^B⟩` identically over every `[CommSemiring R]`. -/
theorem bilinear_bridge_telescoping {R α β : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (BLA BLB : α → R) (BRA BRB : β → R) (M : α → β → R)
    (hLeft : ∀ b : β, ∑ a : α, BLA a * M a b = ∑ a : α, BLB a * M a b)
    (hRight : ∀ a : α, ∑ b : β, M a b * BRA b = ∑ b : β, M a b * BRB b) :
    ∑ a : α, ∑ b : β, BLA a * M a b * BRA b =
    ∑ a : α, ∑ b : β, BLB a * M a b * BRB b := by
  calc ∑ a : α, ∑ b : β, BLA a * M a b * BRA b
      = ∑ b : β, (∑ a : α, BLA a * M a b) * BRA b := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
    _ = ∑ b : β, (∑ a : α, BLB a * M a b) * BRA b := by
          exact Finset.sum_congr rfl fun b _ => by rw [hLeft b]
    _ = ∑ a : α, BLB a * ∑ b : β, M a b * BRA b := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => mul_assoc ..
    _ = ∑ a : α, BLB a * ∑ b : β, M a b * BRB b := by
          exact Finset.sum_congr rfl fun a _ => by rw [hRight a]
    _ = ∑ a : α, ∑ b : β, BLB a * M a b * BRB b := by
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => (mul_assoc ..).symm

/-- Projected left-lobe tensor obtained by contracting the left hub `hL` against a weight `w : Dom none → K`. -/
def projectLeftHub {K : Type} [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (w : Dom none → K) : ∀ v : EL, HNTensorK K (DomL Dom) (incL v) :=
  fun v x =>
    if hv : v = hL then
      ∑ t : Dom none, w t * leftSlice hL hR incL incR T t v x
    else
      leftNonHub hL hR incL incR T v hv x

/-- Projected right-lobe tensor obtained by contracting the right hub `hR` against a weight `w : Dom none → K`. -/
def projectRightHub {K : Type} [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    {Dom : BridgeLeg LL LR → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : BridgeSite EL ER, HNTensorK K Dom (bridgeInc hL hR incL incR e))
    (w : Dom none → K) : ∀ v : ER, HNTensorK K (DomR Dom) (incR v) :=
  fun v x =>
    if hv : v = hR then
      ∑ t : Dom none, w t * rightSlice hL hR incL incR T t v x
    else
      rightNonHub hL hR incL incR T v hv x

/-- **HEADLINE THEOREM 2 (`double_star_bridge_width_one_compression`, `19c-free-dumbbell-bridges.md` Theorem 3.1):**
On **any** single-bridge hypergraph `G = L --- e --- R` over **every** `[Field K]` (arbitrary finite lobes
`L, R`, arbitrary singular/rectangular site tensors), if no one-sided scope opens the bridge
(`NoOpenBridgeScopes hL hR Prem`, i.e. `L₁ = R₁ = ∅`) and `B_C` contains a double-star
(`HasDoubleStar hL hR Prem`), then `(G, Prem)` admits a separator of arbitrary bridge width `d_e ≥ 1`
**if and only if** it admits a separator of **bridge width `d_e = 1`**. -/
theorem double_star_bridge_width_one_compression (K : Type) [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (hNoOpen : NoOpenBridgeScopes hL hR Prem)
    (hDS : HasDoubleStar hL hR Prem) :
    HasBridgeSeparator K hL hR incL incR Prem ↔
      HasBridgeWidthOneSeparator K hL hR incL incR Prem := by
  constructor
  · -- Contrapositive: assume no `d_e = 1` separator, prove every arbitrary-width pair agrees on `Z`.
    intro hSep
    by_contra hNoD1
    rcases hSep with ⟨Dom, _, _, T_A, T_B, hPrem, hGap⟩
    rcases hDS with ⟨Lstar, Rstar, hhLstar, hhRstar, hStarMem, hStarL, hStarR⟩
    have hCrossEq : ∀ (SL : Finset EL) (SR : Finset ER),
        hL ∈ SL → hR ∈ SR → mkBridgeScope SL SR ∈ Prem →
        ∀ (xL : LegAssign (DomL Dom) (boundaryLegs incL SL))
          (xR : LegAssign (DomR Dom) (boundaryLegs incR SR)),
          (∑ t : Dom none,
            evalSubTNK incL (leftSlice hL hR incL incR T_A t) SL (boundaryLegs incL SL) xL *
            evalSubTNK incR (rightSlice hL hR incL incR T_A t) SR (boundaryLegs incR SR) xR) =
          (∑ t : Dom none,
            evalSubTNK incL (leftSlice hL hR incL incR T_B t) SL (boundaryLegs incL SL) xL *
            evalSubTNK incR (rightSlice hL hR incL incR T_B t) SR (boundaryLegs incR SR) xR) := by
      intro SL SR hhL hhR hMem xL xR
      let S := mkBridgeScope SL SR
      have hC : IsCross hL hR S := by simp [IsCross, S, hhL, hhR]
      have hNoBr : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := by
        rw [(boundaryLegs_bridgeInc_iff hL hR incL incR S).1]
        rintro (⟨_, h2⟩ | ⟨h1, _⟩); exact h2 hC.2; exact h1 hC.1
      have hSL : leftPart S = SL := leftPart_mkBridgeScope SL SR
      have hSR : rightPart S = SR := rightPart_mkBridgeScope SL SR
      let x := mergeBoundaryLR hL hR incL incR S hNoBr (cast (by rw [hSL]) xL) (cast (by rw [hSR]) xR)
      have hEq := congrFun (hPrem S hMem) x
      rw [evalSubTNK_bridge_cross hL hR incL incR T_A S hC x, evalSubTNK_bridge_cross hL hR incL incR T_B S hC x,
          restrictBoundaryLeft_mergeBoundaryLR, restrictBoundaryRight_mergeBoundaryLR] at hEq
      simpa [evalSubTNK_cast_scope incL _ hSL xL, evalSubTNK_cast_scope incR _ hSR xR] using hEq
    have hLinL : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e))
        (w : Dom none → K) (SL : Finset EL) (hh : hL ∈ SL) (O : Finset LL) (x : LegAssign (DomL Dom) O),
        evalSubTNK incL (projectLeftHub hL hR incL incR T w) SL O x =
          ∑ t : Dom none, w t * evalSubTNK incL (leftSlice hL hR incL incR T t) SL O x := fun T w SL hh O x =>
      evalSubTNK_linear_at_site incL SL O hL hh w (fun t => leftSlice hL hR incL incR T t)
        (projectLeftHub hL hR incL incR T w) (fun _ => by simp [projectLeftHub])
        (fun t v hv => funext fun x' => by
          simp only [projectLeftHub, hv, ↓reduceDIte]
          exact (congrFun (leftSlice_eq_leftNonHub hL hR incL incR T t v hv) x').symm) x
    have hLinR : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e))
        (w : Dom none → K) (SR : Finset ER) (hh : hR ∈ SR) (O : Finset LR) (x : LegAssign (DomR Dom) O),
        evalSubTNK incR (projectRightHub hL hR incL incR T w) SR O x =
          ∑ t : Dom none, w t * evalSubTNK incR (rightSlice hL hR incL incR T t) SR O x := fun T w SR hh O x =>
      evalSubTNK_linear_at_site incR SR O hR hh w (fun t => rightSlice hL hR incL incR T t)
        (projectRightHub hL hR incL incR T w) (fun _ => by simp [projectRightHub])
        (fun t v hv => funext fun x' => by
          simp only [projectRightHub, hv, ↓reduceDIte]
          exact (congrFun (rightSlice_eq_rightNonHub hL hR incL incR T t v hv) x').symm) x
    -- Step 2: Coordinate projection onto `L` for every `yR`.
    have hEq1 : ∀ yR : LegAssign (DomR Dom) (boundaryLegs incR Rstar),
        (∑ t : Dom none, evalFullTNK incL (leftSlice hL hR incL incR T_A t) ∅ emptyLegAssign *
          evalSubTNK incR (rightSlice hL hR incL incR T_A t) Rstar (boundaryLegs incR Rstar) yR) =
        (∑ t : Dom none, evalFullTNK incL (leftSlice hL hR incL incR T_B t) ∅ emptyLegAssign *
          evalSubTNK incR (rightSlice hL hR incL incR T_B t) Rstar (boundaryLegs incR Rstar) yR) := by
      intro yR
      let wA t := evalSubTNK incR (rightSlice hL hR incL incR T_A t) Rstar (boundaryLegs incR Rstar) yR
      let wB t := evalSubTNK incR (rightSlice hL hR incL incR T_B t) Rstar (boundaryLegs incR Rstar) yR
      let TLA := projectLeftHub hL hR incL incR T_A wA
      let TLB := projectLeftHub hL hR incL incR T_B wB
      have hEnt := leftLobe_entails_of_no_bridgeWidthOne_sep hL hR incL incR Prem hNoOpen hNoD1 TLA TLB
        (fun S hS hL0S => funext fun xL => by
          have hNoBr : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := by
            rw [(boundaryLegs_bridgeInc_iff hL hR incL incR S).1]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩); exact hL0S.2 h1; rw [hL0S.1] at h2; exact Finset.notMem_empty _ h2
          have hREmp : boundaryLegs incR (rightPart S) = ∅ := by rw [hL0S.1]; ext r; simp [boundaryLegs]
          let x := mergeBoundaryLR hL hR incL incR S hNoBr xL
            (fun r => False.elim (by rw [hREmp] at r; exact Finset.notMem_empty _ r.2))
          have hEq := congrFun (hPrem S hS) x
          rw [evalSubTNK_bridge_L0 hL hR incL incR T_A S hL0S TLA (fun v hv => funext fun _ => by simp [TLA, projectLeftHub, show v ≠ hL from fun h => hL0S.2 (h ▸ hv)]) x,
              evalSubTNK_bridge_L0 hL hR incL incR T_B S hL0S TLB (fun v hv => funext fun _ => by simp [TLB, projectLeftHub, show v ≠ hL from fun h => hL0S.2 (h ▸ hv)]) x,
              restrictBoundaryLeft_mergeBoundaryLR] at hEq
          exact hEq)
        (fun S hS hCS => funext fun xL => by
          rw [hLinL T_A wA (leftPart S) hCS.1 _ xL, hLinL T_B wB (leftPart S) hCS.1 _ xL]
          simpa [wA, wB, mul_comm] using hCrossEq (leftPart S) Rstar hCS.1 hhRstar (hStarL S hS hCS) xL yR)
      unfold evalFullTNK at hEnt
      rw [hLinL T_A wA Finset.univ (Finset.mem_univ hL) ∅ emptyLegAssign,
          hLinL T_B wB Finset.univ (Finset.mem_univ hL) ∅ emptyLegAssign] at hEnt
      simpa [wA, wB, mul_comm, evalFullTNK] using hEnt
    -- Step 3: Coordinate projection onto `R` for every `yL`.
    have hEq2 : ∀ yL : LegAssign (DomL Dom) (boundaryLegs incL Lstar),
        (∑ t : Dom none, evalSubTNK incL (leftSlice hL hR incL incR T_A t) Lstar (boundaryLegs incL Lstar) yL *
          evalFullTNK incR (rightSlice hL hR incL incR T_A t) ∅ emptyLegAssign) =
        (∑ t : Dom none, evalSubTNK incL (leftSlice hL hR incL incR T_B t) Lstar (boundaryLegs incL Lstar) yL *
          evalFullTNK incR (rightSlice hL hR incL incR T_B t) ∅ emptyLegAssign) := by
      intro yL
      let wA t := evalSubTNK incL (leftSlice hL hR incL incR T_A t) Lstar (boundaryLegs incL Lstar) yL
      let wB t := evalSubTNK incL (leftSlice hL hR incL incR T_B t) Lstar (boundaryLegs incL Lstar) yL
      let TRA := projectRightHub hL hR incL incR T_A wA
      let TRB := projectRightHub hL hR incL incR T_B wB
      have hEnt := rightLobe_entails_of_no_bridgeWidthOne_sep hL hR incL incR Prem hNoOpen hNoD1 TRA TRB
        (fun S hS hR0S => funext fun xR => by
          have hNoBr : (none : BridgeLeg LL LR) ∉ boundaryLegs (bridgeInc hL hR incL incR) S := by
            rw [(boundaryLegs_bridgeInc_iff hL hR incL incR S).1]
            rintro (⟨h1, _⟩ | ⟨_, h2⟩); rw [hR0S.1] at h1; exact Finset.notMem_empty _ h1; exact hR0S.2 h2
          have hLEmp : boundaryLegs incL (leftPart S) = ∅ := by rw [hR0S.1]; ext l; simp [boundaryLegs]
          let x := mergeBoundaryLR hL hR incL incR S hNoBr
            (fun l => False.elim (by rw [hLEmp] at l; exact Finset.notMem_empty _ l.2)) xR
          have hEq := congrFun (hPrem S hS) x
          rw [evalSubTNK_bridge_R0 hL hR incL incR T_A S hR0S TRA (fun v hv => funext fun _ => by simp [TRA, projectRightHub, show v ≠ hR from fun h => hR0S.2 (h ▸ hv)]) x,
              evalSubTNK_bridge_R0 hL hR incL incR T_B S hR0S TRB (fun v hv => funext fun _ => by simp [TRB, projectRightHub, show v ≠ hR from fun h => hR0S.2 (h ▸ hv)]) x,
              restrictBoundaryRight_mergeBoundaryLR] at hEq
          exact hEq)
        (fun S hS hCS => funext fun xR => by
          rw [hLinR T_A wA (rightPart S) hCS.2 _ xR, hLinR T_B wB (rightPart S) hCS.2 _ xR]
          simpa [wA, wB] using hCrossEq Lstar (rightPart S) hhLstar hCS.2 (hStarR S hS hCS) yL xR)
      unfold evalFullTNK at hEnt
      rw [hLinR T_A wA Finset.univ (Finset.mem_univ hR) ∅ emptyLegAssign,
          hLinR T_B wB Finset.univ (Finset.mem_univ hR) ∅ emptyLegAssign] at hEnt
      simpa [wA, wB, evalFullTNK] using hEnt
    -- Step 4: Bilinear bridge telescoping via `M = ∑ t, U_{L_*}(t) ⊗ V_{R_*}(t)`!
    let M (yL : LegAssign (DomL Dom) (boundaryLegs incL Lstar))
        (yR : LegAssign (DomR Dom) (boundaryLegs incR Rstar)) : K :=
      ∑ t : Dom none,
        evalSubTNK incL (leftSlice hL hR incL incR T_A t) Lstar (boundaryLegs incL Lstar) yL *
        evalSubTNK incR (rightSlice hL hR incL incR T_A t) Rstar (boundaryLegs incR Rstar) yR
    have hMB := fun yL yR => hCrossEq Lstar Rstar hhLstar hhRstar hStarMem yL yR
    let TL0 (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e)) :
        ∀ v : EL, HNTensorK K (DomL Dom) (incL v) :=
      fun v x => if hv : v = hL then 0 else leftNonHub hL hR incL incR T v hv x
    let TR0 (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e)) :
        ∀ v : ER, HNTensorK K (DomR Dom) (incR v) :=
      fun v x => if hv : v = hR then 0 else rightNonHub hL hR incL incR T v hv x
    have hZL : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e)) (t : Dom none),
        evalFullTNK incL (leftSlice hL hR incL incR T t) ∅ emptyLegAssign =
          ∑ yL, evalSubTNK incL (TL0 T) (Finset.univ \ Lstar) (boundaryLegs incL Lstar) yL *
            evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL := fun T t => by
      rw [evalFullTNK_twoPartition incL (leftSlice hL hR incL incR T t) Lstar,
          evalSubTNK_congr_on_scope incL _ (TL0 T) (Finset.univ \ Lstar) _ fun v hv => by
            have hne : v ≠ hL := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hhLstar)
            rw [leftSlice_eq_leftNonHub hL hR incL incR T t v hne]; funext _; simp [TL0, hne]]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hZR : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e)) (t : Dom none),
        evalFullTNK incR (rightSlice hL hR incL incR T t) ∅ emptyLegAssign =
          ∑ yR, evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR *
            evalSubTNK incR (TR0 T) (Finset.univ \ Rstar) (boundaryLegs incR Rstar) yR := fun T t => by
      rw [evalFullTNK_twoPartition incR (rightSlice hL hR incL incR T t) Rstar,
          evalSubTNK_congr_on_scope incR _ (TR0 T) (Finset.univ \ Rstar) _ fun v hv => by
            have hne : v ≠ hR := fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hhRstar)
            rw [rightSlice_eq_rightNonHub hL hR incL incR T t v hne]; funext _; simp [TR0, hne]]
    have hBM_side : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e))
        (hMT : ∀ yL yR, M yL yR = ∑ t : Dom none,
          evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL *
          evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR) (yR),
        ∑ yL, evalSubTNK incL (TL0 T) (Finset.univ \ Lstar) (boundaryLegs incL Lstar) yL * M yL yR =
        ∑ t : Dom none, evalFullTNK incL (leftSlice hL hR incL incR T t) ∅ emptyLegAssign *
          evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR := fun T hMT yR => by
      simp_rw [hMT, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by rw [hZL T t, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
    have hMB_side : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e))
        (hMT : ∀ yL yR, M yL yR = ∑ t : Dom none,
          evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL *
          evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR) (yL),
        ∑ yR, M yL yR * evalSubTNK incR (TR0 T) (Finset.univ \ Rstar) (boundaryLegs incR Rstar) yR =
        ∑ t : Dom none, evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL *
          evalFullTNK incR (rightSlice hL hR incL incR T t) ∅ emptyLegAssign := fun T hMT yL => by
      simp_rw [hMT, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by rw [hZR T t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    have hZForm : ∀ (T : ∀ e, HNTensorK K Dom (bridgeInc hL hR incL incR e))
        (hMT : ∀ yL yR, M yL yR = ∑ t : Dom none,
          evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL *
          evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR),
        evalFullTNK (bridgeInc hL hR incL incR) T ∅ emptyLegAssign =
          ∑ yL, ∑ yR, evalSubTNK incL (TL0 T) (Finset.univ \ Lstar) (boundaryLegs incL Lstar) yL *
            M yL yR * evalSubTNK incR (TR0 T) (Finset.univ \ Rstar) (boundaryLegs incR Rstar) yR := fun T hMT => by
      rw [evalFullTNK_bridge_eq_sum]
      calc _ = ∑ t : Dom none, ∑ yL, ∑ yR,
              (evalSubTNK incL (TL0 T) (Finset.univ \ Lstar) (boundaryLegs incL Lstar) yL *
                evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL) *
              (evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR *
                evalSubTNK incR (TR0 T) (Finset.univ \ Rstar) (boundaryLegs incR Rstar) yR) :=
            Finset.sum_congr rfl fun t _ => by rw [hZL T t, hZR T t, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
        _ = ∑ yL, ∑ yR, ∑ t : Dom none,
              evalSubTNK incL (TL0 T) (Finset.univ \ Lstar) (boundaryLegs incL Lstar) yL *
              (evalSubTNK incL (leftSlice hL hR incL incR T t) Lstar (boundaryLegs incL Lstar) yL *
               evalSubTNK incR (rightSlice hL hR incL incR T t) Rstar (boundaryLegs incR Rstar) yR) *
              evalSubTNK incR (TR0 T) (Finset.univ \ Rstar) (boundaryLegs incR Rstar) yR := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := Finset.sum_congr rfl fun yL _ => Finset.sum_congr rfl fun yR _ => by rw [hMT yL yR, Finset.mul_sum, Finset.sum_mul]
    have hZeq : evalFullTNK (bridgeInc hL hR incL incR) T_A ∅ emptyLegAssign =
        evalFullTNK (bridgeInc hL hR incL incR) T_B ∅ emptyLegAssign := by
      rw [hZForm T_A (fun _ _ => rfl), hZForm T_B hMB]
      exact bilinear_bridge_telescoping _ _ _ _ M
        (fun yR => by rw [hBM_side T_A (fun _ _ => rfl) yR, hBM_side T_B hMB yR, hEq1 yR])
        (fun yL => by rw [hMB_side T_A (fun _ _ => rfl) yL, hMB_side T_B hMB yL, hEq2 yL])
    apply hGap; funext x
    rw [show x = emptyLegAssign from funext fun ⟨_, hl⟩ => False.elim (Finset.notMem_empty _ hl)]; exact hZeq
  · -- Converse `d_e = 1 ⇒ arbitrary d_e`: immediate!
    rintro ⟨Dom, _, _, _, T_A, T_B, hPrem, hGap⟩
    exact ⟨Dom, inferInstance, inferInstance, T_A, T_B, hPrem, hGap⟩

/-- **Entailment Corollary (`double_star_hyperTNEntailsK_iff_noBridgeWidthOneSep`):**
Under `NoOpenBridgeScopes` and `HasDoubleStar`, `HyperTNEntailsK` over **every** `[Field K]`
is equivalent to the non-existence of a bridge-width-`1` separator. -/
theorem double_star_hyperTNEntailsK_iff_noBridgeWidthOneSep (K : Type) [Field K]
    (hL : EL) (hR : ER) (incL : EL → Finset LL) (incR : ER → Finset LR)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (hNoOpen : NoOpenBridgeScopes hL hR Prem)
    (hDS : HasDoubleStar hL hR Prem) :
    HyperTNEntailsK K (bridgeInc hL hR incL incR) (bridgeExactPrem hL hR incL incR Prem) ↔
      ¬ HasBridgeWidthOneSeparator K hL hR incL incR Prem := by
  rw [← not_hasBridgeSeparator_iff_hyperTNEntailsK,
      double_star_bridge_width_one_compression K hL hR incL incR Prem hNoOpen hDS]

/-- Every single-crossing suite satisfies `HasDoubleStar`. -/
lemma hasDoubleStar_of_single_crossing (hL : EL) (hR : ER)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (S₀ : Finset (BridgeSite EL ER)) (hS₀ : S₀ ∈ Prem) (hC₀ : IsCross hL hR S₀)
    (hUniq : ∀ S ∈ Prem, IsCross hL hR S → S = S₀) :
    HasDoubleStar hL hR Prem := by
  refine ⟨leftPart S₀, rightPart S₀, hC₀.1, hC₀.2,
    by rw [← bridge_scope_eq_mkBridgeScope]; exact hS₀, ?_, ?_⟩
  · intro S hS hC; rw [hUniq S hS hC, ← bridge_scope_eq_mkBridgeScope]; exact hS₀
  · intro S hS hC; rw [hUniq S hS hC, ← bridge_scope_eq_mkBridgeScope]; exact hS₀

/-- Every left-star crossing suite (`leftPart S = L_*` for all crossing `S`, with at least one crossing)
satisfies `HasDoubleStar`. -/
lemma hasDoubleStar_of_star_left (hL : EL) (hR : ER)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (Lstar : Finset EL) (S₀ : Finset (BridgeSite EL ER))
    (hS₀ : S₀ ∈ Prem) (hC₀ : IsCross hL hR S₀)
    (hAllL : ∀ S ∈ Prem, IsCross hL hR S → leftPart S = Lstar) :
    HasDoubleStar hL hR Prem := by
  have hL0 : leftPart S₀ = Lstar := hAllL S₀ hS₀ hC₀
  refine ⟨Lstar, rightPart S₀, hL0 ▸ hC₀.1, hC₀.2, ?_, ?_, ?_⟩
  · rw [← hL0, ← bridge_scope_eq_mkBridgeScope]; exact hS₀
  · intro S hS hC; rw [hAllL S hS hC, ← hL0, ← bridge_scope_eq_mkBridgeScope]; exact hS₀
  · intro S hS hC; rw [← hAllL S hS hC, ← bridge_scope_eq_mkBridgeScope]; exact hS

/-- Every complete bipartite crossing suite (`(leftPart S₁, rightPart S₂) ∈ Prem` for all crossing
`S₁, S₂`, with at least one crossing) satisfies `HasDoubleStar`. -/
lemma hasDoubleStar_of_complete_bipartite (hL : EL) (hR : ER)
    (Prem : Finset (Finset (BridgeSite EL ER)))
    (S₀ : Finset (BridgeSite EL ER)) (hS₀ : S₀ ∈ Prem) (hC₀ : IsCross hL hR S₀)
    (hComp : ∀ S₁ ∈ Prem, IsCross hL hR S₁ → ∀ S₂ ∈ Prem, IsCross hL hR S₂ →
      mkBridgeScope (leftPart S₁) (rightPart S₂) ∈ Prem) :
    HasDoubleStar hL hR Prem :=
  ⟨leftPart S₀, rightPart S₀, hC₀.1, hC₀.2,
    by rw [← bridge_scope_eq_mkBridgeScope]; exact hS₀,
    fun S hS hC => hComp S hS hC S₀ hS₀ hC₀,
    fun S hS hC => hComp S₀ hS₀ hC₀ S hS hC⟩

end DoubleStarCompression

/-! ==========================================================================
## Part 4 — Exact 6-Step Diameter-5 Commuting Polynomial Identity &
Arbitrary-Bridge-Width 4-Leg Tensor Entailment (`19c-free-dumbbell-bridges.md` §4.1)
========================================================================== -/

section Diameter5CommutingIdentity

/-- **HEADLINE THEOREM 3A (`diameter5_path_sixStep_identity`, `19c-free-dumbbell-bridges.md` §4.1):**
Exact 6-step telescoping polynomial identity for the diameter-5 crossing path
`C = {(0,1), (1,1), (1,2), (2,2), (2,0)}` over **every** `[CommRing R]`. -/
theorem diameter5_path_sixStep_identity {R : Type*} [CommRing R]
    (P1A P2A Q1A Q2A P1B P2B Q1B Q2B WA WB : R) :
    let e01 := Q1A * WA - Q1B * WB
    let e11 := P1A * Q1A * WA - P1B * Q1B * WB
    let e12 := P1A * Q2A * WA - P1B * Q2B * WB
    let e22 := P2A * Q2A * WA - P2B * Q2B * WB
    let e20 := P2A * WA - P2B * WB
    P1A * P2A * Q1A * Q2A * WA - P1B * P2B * Q1B * Q2B * WB =
      P2A * Q2A * (e11 - P1B * e01)
      + P1B * Q1A * Q2A * e20
      + P1B * Q1A * (e22 - Q2A * e20)
      - P2B * Q1A * e12
      + P2B * Q2A * e11
      + P1B * Q1B * (e22 - Q2A * e20) := by
  dsimp only; ring

/-- Immediate entailment corollary of `diameter5_path_sixStep_identity` over every `[CommRing R]`. -/
theorem diameter5_path_entails_commRing {R : Type*} [CommRing R]
    {P1A P2A Q1A Q2A P1B P2B Q1B Q2B WA WB : R}
    (h01 : Q1A * WA = Q1B * WB)
    (h11 : P1A * Q1A * WA = P1B * Q1B * WB)
    (h12 : P1A * Q2A * WA = P1B * Q2B * WB)
    (h22 : P2A * Q2A * WA = P2B * Q2B * WB)
    (h20 : P2A * WA = P2B * WB) :
    P1A * P2A * Q1A * Q2A * WA = P1B * P2B * Q1B * Q2B * WB := by
  have hId := diameter5_path_sixStep_identity P1A P2A Q1A Q2A P1B P2B Q1B Q2B WA WB
  dsimp only at hId
  rw [sub_eq_zero.mpr h01, sub_eq_zero.mpr h11, sub_eq_zero.mpr h12,
      sub_eq_zero.mpr h22, sub_eq_zero.mpr h20] at hId
  exact sub_eq_zero.mp (by simpa using hId)

/-- Exact 6-step polynomial identity for the 5-edge tree `{(0,1), (0,2), (1,0), (2,0), (1,1)}`
(`19c-free-bridge-check.py`) over **every** `[CommRing R]`. -/
theorem tree5_sixStep_identity {R : Type*} [CommRing R]
    (P1A P2A Q1A Q2A P1B P2B Q1B Q2B WA WB : R) :
    let e01 := Q1A * WA - Q1B * WB
    let e02 := Q2A * WA - Q2B * WB
    let e10 := P1A * WA - P1B * WB
    let e20 := P2A * WA - P2B * WB
    let e11 := P1A * Q1A * WA - P1B * Q1B * WB
    P1A * P2A * Q1A * Q2A * WA - P1B * P2B * Q1B * Q2B * WB =
      P2A * Q2A * (e11 - P1B * e01)
      + P1B * Q1A * Q2A * e20
      + P2B * Q2A * (e11 - Q1A * e10)
      - P1B * P2B * Q2A * e01
      + P1B * P2B * Q1A * e02
      + P2B * Q2B * (e11 - Q1A * e10) := by
  dsimp only; ring

theorem tree5_entails_commRing {R : Type*} [CommRing R]
    {P1A P2A Q1A Q2A P1B P2B Q1B Q2B WA WB : R}
    (h01 : Q1A * WA = Q1B * WB)
    (h02 : Q2A * WA = Q2B * WB)
    (h10 : P1A * WA = P1B * WB)
    (h20 : P2A * WA = P2B * WB)
    (h11 : P1A * Q1A * WA = P1B * Q1B * WB) :
    P1A * P2A * Q1A * Q2A * WA = P1B * P2B * Q1B * Q2B * WB := by
  have hId := tree5_sixStep_identity P1A P2A Q1A Q2A P1B P2B Q1B Q2B WA WB
  dsimp only at hId
  rw [sub_eq_zero.mpr h01, sub_eq_zero.mpr h02, sub_eq_zero.mpr h10,
      sub_eq_zero.mpr h20, sub_eq_zero.mpr h11] at hId
  exact sub_eq_zero.mp (by simpa using hId)

/-! ### Arbitrary-Dimension, Arbitrary-Bridge-Width 4-Leg Tensor Operator Extension -/

/-- Apply rectangular linear operators `(M1, M2, N1, N2)` independently to the 4 legs of a tensor `W`. -/
def actFourLeg {R I1 I2 J1 J2 O1 O2 K1 K2 : Type*} [CommRing R]
    [Fintype I1] [Fintype I2] [Fintype J1] [Fintype J2]
    (M1 : Matrix O1 I1 R) (M2 : Matrix O2 I2 R)
    (N1 : Matrix K1 J1 R) (N2 : Matrix K2 J2 R)
    (W : I1 → I2 → J1 → J2 → R) : O1 → O2 → K1 → K2 → R :=
  fun o1 o2 k1 k2 =>
    ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2,
      M1 o1 i1 * M2 o2 i2 * N1 k1 j1 * N2 k2 j2 * W i1 i2 j1 j2

private lemma sum_one_mul_apply {R α : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    (a : α) (f : α → R) :
    ∑ x : α, (1 : Matrix α α R) a x * f x = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [Matrix.one_apply_ne (Ne.symm hxa)]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **HEADLINE THEOREM 3B (`diameter5_fourLeg_sixStep_identity`):**
Because the 6-step diameter-5 identity never multiplies two operators on the same leg, it lifts
**identically** to arbitrary finite-dimensional rectangular singular matrices `(P1, P2, Q1, Q2)`
acting on the 4 legs of arbitrary-rank bridge tensors `WA, WB` (arbitrary bridge width `d_e ≥ 1`,
with NO commutativity needed between `P1A` and `P1B`, etc.) over **every** `[CommRing R]`! -/
theorem diameter5_fourLeg_sixStep_identity
    {R I1 I2 J1 J2 O1 O2 K1 K2 : Type*} [CommRing R]
    [Fintype I1] [Fintype I2] [Fintype J1] [Fintype J2]
    [DecidableEq I1] [DecidableEq I2] [DecidableEq J1] [DecidableEq J2]
    (P1A P1B : Matrix O1 I1 R) (P2A P2B : Matrix O2 I2 R)
    (Q1A Q1B : Matrix K1 J1 R) (Q2A Q2B : Matrix K2 J2 R)
    (WA WB : I1 → I2 → J1 → J2 → R) :
    let e01 : I1 → I2 → K1 → J2 → R := fun i1 i2 k1 j2 =>
      actFourLeg (1 : Matrix I1 I1 R) (1 : Matrix I2 I2 R) Q1A (1 : Matrix J2 J2 R) WA i1 i2 k1 j2 -
      actFourLeg (1 : Matrix I1 I1 R) (1 : Matrix I2 I2 R) Q1B (1 : Matrix J2 J2 R) WB i1 i2 k1 j2
    let e11 : O1 → I2 → K1 → J2 → R := fun o1 i2 k1 j2 =>
      actFourLeg P1A (1 : Matrix I2 I2 R) Q1A (1 : Matrix J2 J2 R) WA o1 i2 k1 j2 -
      actFourLeg P1B (1 : Matrix I2 I2 R) Q1B (1 : Matrix J2 J2 R) WB o1 i2 k1 j2
    let e12 : O1 → I2 → J1 → K2 → R := fun o1 i2 j1 k2 =>
      actFourLeg P1A (1 : Matrix I2 I2 R) (1 : Matrix J1 J1 R) Q2A WA o1 i2 j1 k2 -
      actFourLeg P1B (1 : Matrix I2 I2 R) (1 : Matrix J1 J1 R) Q2B WB o1 i2 j1 k2
    let e22 : I1 → O2 → J1 → K2 → R := fun i1 o2 j1 k2 =>
      actFourLeg (1 : Matrix I1 I1 R) P2A (1 : Matrix J1 J1 R) Q2A WA i1 o2 j1 k2 -
      actFourLeg (1 : Matrix I1 I1 R) P2B (1 : Matrix J1 J1 R) Q2B WB i1 o2 j1 k2
    let e20 : I1 → O2 → J1 → J2 → R := fun i1 o2 j1 j2 =>
      actFourLeg (1 : Matrix I1 I1 R) P2A (1 : Matrix J1 J1 R) (1 : Matrix J2 J2 R) WA i1 o2 j1 j2 -
      actFourLeg (1 : Matrix I1 I1 R) P2B (1 : Matrix J1 J1 R) (1 : Matrix J2 J2 R) WB i1 o2 j1 j2
    ∀ (o1 : O1) (o2 : O2) (k1 : K1) (k2 : K2),
      actFourLeg P1A P2A Q1A Q2A WA o1 o2 k1 k2 - actFourLeg P1B P2B Q1B Q2B WB o1 o2 k1 k2 =
        (∑ i2 : I2, ∑ j2 : J2, P2A o2 i2 * Q2A k2 j2 *
          (e11 o1 i2 k1 j2 - ∑ i1 : I1, P1B o1 i1 * e01 i1 i2 k1 j2))
        + (∑ i1 : I1, ∑ j1 : J1, ∑ j2 : J2, P1B o1 i1 * Q1A k1 j1 * Q2A k2 j2 * e20 i1 o2 j1 j2)
        + (∑ i1 : I1, ∑ j1 : J1, P1B o1 i1 * Q1A k1 j1 *
          (e22 i1 o2 j1 k2 - ∑ j2 : J2, Q2A k2 j2 * e20 i1 o2 j1 j2))
        - (∑ i2 : I2, ∑ j1 : J1, P2B o2 i2 * Q1A k1 j1 * e12 o1 i2 j1 k2)
        + (∑ i2 : I2, ∑ j2 : J2, P2B o2 i2 * Q2A k2 j2 * e11 o1 i2 k1 j2)
        + (∑ i1 : I1, ∑ j1 : J1, P1B o1 i1 * Q1B k1 j1 *
          (e22 i1 o2 j1 k2 - ∑ j2 : J2, Q2A k2 j2 * e20 i1 o2 j1 j2)) := by
  intro e01 e11 e12 e22 e20 o1 o2 k1 k2
  have he01 : ∀ i1 i2 k1 j2, e01 i1 i2 k1 j2 =
      ∑ j1 : J1, (Q1A k1 j1 * WA i1 i2 j1 j2 - Q1B k1 j1 * WB i1 i2 j1 j2) := fun i1 i2 k1 j2 => by
    have hS : ∀ (Q : Matrix K1 J1 R) (W : I1 → I2 → J1 → J2 → R),
        actFourLeg 1 1 Q 1 W i1 i2 k1 j2 = ∑ j1 : J1, Q k1 j1 * W i1 i2 j1 j2 := fun Q W => by
      dsimp only [actFourLeg]
      calc _ = ∑ x1 : I1, (1 : Matrix I1 I1 R) i1 x1 * ∑ x2 : I2, (1 : Matrix I2 I2 R) i2 x2 *
                 ∑ j1 : J1, Q k1 j1 * ∑ x4 : J2, (1 : Matrix J2 J2 R) j2 x4 * W x1 x2 j1 x4 := by
                 simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                   Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_one_mul_apply i1, sum_one_mul_apply i2]; exact Finset.sum_congr rfl fun _ _ => by rw [sum_one_mul_apply j2]
    dsimp only [e01]; rw [hS Q1A WA, hS Q1B WB, ← Finset.sum_sub_distrib]
  have he11 : ∀ o1 i2 k1 j2, e11 o1 i2 k1 j2 =
      ∑ i1 : I1, ∑ j1 : J1, (P1A o1 i1 * Q1A k1 j1 * WA i1 i2 j1 j2 - P1B o1 i1 * Q1B k1 j1 * WB i1 i2 j1 j2) := fun o1 i2 k1 j2 => by
    have hS : ∀ (P : Matrix O1 I1 R) (Q : Matrix K1 J1 R) (W : I1 → I2 → J1 → J2 → R),
        actFourLeg P 1 Q 1 W o1 i2 k1 j2 = ∑ i1 : I1, ∑ j1 : J1, P o1 i1 * Q k1 j1 * W i1 i2 j1 j2 := fun P Q W => by
      dsimp only [actFourLeg]; refine Finset.sum_congr rfl fun i1 _ => ?_
      calc _ = ∑ x2 : I2, (1 : Matrix I2 I2 R) i2 x2 *
                 ∑ j1 : J1, P o1 i1 * Q k1 j1 * ∑ x4 : J2, (1 : Matrix J2 J2 R) j2 x4 * W i1 x2 j1 x4 := by
                 simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
                   Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_one_mul_apply i2]; exact Finset.sum_congr rfl fun _ _ => by rw [sum_one_mul_apply j2]
    dsimp only [e11]; rw [hS P1A Q1A WA, hS P1B Q1B WB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib ..).symm
  have he12 : ∀ o1 i2 j1 k2, e12 o1 i2 j1 k2 =
      ∑ i1 : I1, ∑ j2 : J2, (P1A o1 i1 * Q2A k2 j2 * WA i1 i2 j1 j2 - P1B o1 i1 * Q2B k2 j2 * WB i1 i2 j1 j2) := fun o1 i2 j1 k2 => by
    have hS : ∀ (P : Matrix O1 I1 R) (Q : Matrix K2 J2 R) (W : I1 → I2 → J1 → J2 → R),
        actFourLeg P 1 1 Q W o1 i2 j1 k2 = ∑ i1 : I1, ∑ j2 : J2, P o1 i1 * Q k2 j2 * W i1 i2 j1 j2 := fun P Q W => by
      dsimp only [actFourLeg]; refine Finset.sum_congr rfl fun i1 _ => ?_
      calc _ = ∑ x2 : I2, (1 : Matrix I2 I2 R) i2 x2 *
                 ∑ x3 : J1, (1 : Matrix J1 J1 R) j1 x3 * ∑ j2 : J2, P o1 i1 * Q k2 j2 * W i1 x2 x3 j2 := by
                 simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
                   Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_one_mul_apply i2, sum_one_mul_apply j1]
    dsimp only [e12]; rw [hS P1A Q2A WA, hS P1B Q2B WB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib ..).symm
  have he22 : ∀ i1 o2 j1 k2, e22 i1 o2 j1 k2 =
      ∑ i2 : I2, ∑ j2 : J2, (P2A o2 i2 * Q2A k2 j2 * WA i1 i2 j1 j2 - P2B o2 i2 * Q2B k2 j2 * WB i1 i2 j1 j2) := fun i1 o2 j1 k2 => by
    have hS : ∀ (P : Matrix O2 I2 R) (Q : Matrix K2 J2 R) (W : I1 → I2 → J1 → J2 → R),
        actFourLeg 1 P 1 Q W i1 o2 j1 k2 = ∑ i2 : I2, ∑ j2 : J2, P o2 i2 * Q k2 j2 * W i1 i2 j1 j2 := fun P Q W => by
      dsimp only [actFourLeg]
      calc _ = ∑ x1 : I1, (1 : Matrix I1 I1 R) i1 x1 *
                 ∑ i2 : I2, ∑ x3 : J1, (1 : Matrix J1 J1 R) j1 x3 * ∑ j2 : J2, P o2 i2 * Q k2 j2 * W x1 i2 x3 j2 := by
                 simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                   Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_one_mul_apply i1]; exact Finset.sum_congr rfl fun _ _ => sum_one_mul_apply j1 _
    dsimp only [e22]; rw [hS P2A Q2A WA, hS P2B Q2B WB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (Finset.sum_sub_distrib ..).symm
  have he20 : ∀ i1 o2 j1 j2, e20 i1 o2 j1 j2 =
      ∑ i2 : I2, (P2A o2 i2 * WA i1 i2 j1 j2 - P2B o2 i2 * WB i1 i2 j1 j2) := fun i1 o2 j1 j2 => by
    have hS : ∀ (P : Matrix O2 I2 R) (W : I1 → I2 → J1 → J2 → R),
        actFourLeg 1 P 1 1 W i1 o2 j1 j2 = ∑ i2 : I2, P o2 i2 * W i1 i2 j1 j2 := fun P W => by
      dsimp only [actFourLeg]
      calc _ = ∑ x1 : I1, (1 : Matrix I1 I1 R) i1 x1 * ∑ i2 : I2, P o2 i2 *
                 ∑ x3 : J1, (1 : Matrix J1 J1 R) j1 x3 * ∑ x4 : J2, (1 : Matrix J2 J2 R) j2 x4 * W x1 i2 x3 x4 := by
                 simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                   Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_one_mul_apply i1]; exact Finset.sum_congr rfl fun _ _ => by rw [sum_one_mul_apply j1, sum_one_mul_apply j2]
    dsimp only [e20]; rw [hS P2A WA, hS P2B WB, ← Finset.sum_sub_distrib]
  have hSwap24 : ∀ f : I1 → I2 → J1 → J2 → R,
      (∑ i2 : I2, ∑ j2 : J2, ∑ i1 : I1, ∑ j1 : J1, f i1 i2 j1 j2) =
      ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2, f i1 i2 j1 j2 := fun f => by
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j2; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hs1 : (∑ i2 : I2, ∑ j2 : J2, P2A o2 i2 * Q2A k2 j2 *
        (e11 o1 i2 k1 j2 - ∑ i1 : I1, P1B o1 i1 * e01 i1 i2 k1 j2)) =
      ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2,
        P2A o2 i2 * Q2A k2 j2 * ((P1A o1 i1 * Q1A k1 j1 * WA i1 i2 j1 j2 - P1B o1 i1 * Q1B k1 j1 * WB i1 i2 j1 j2) -
          P1B o1 i1 * (Q1A k1 j1 * WA i1 i2 j1 j2 - Q1B k1 j1 * WB i1 i2 j1 j2)) := by
    simp_rw [he11, he01, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]; exact hSwap24 _
  have hs2 : (∑ i1 : I1, ∑ j1 : J1, ∑ j2 : J2, P1B o1 i1 * Q1A k1 j1 * Q2A k2 j2 * e20 i1 o2 j1 j2) =
      ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2,
        P1B o1 i1 * Q1A k1 j1 * Q2A k2 j2 * (P2A o2 i2 * WA i1 i2 j1 j2 - P2B o2 i2 * WB i1 i2 j1 j2) := by
    simp_rw [he20, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j2; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hs36 : ∀ (Q : Matrix K1 J1 R),
      (∑ i1 : I1, ∑ j1 : J1, P1B o1 i1 * Q k1 j1 *
        (e22 i1 o2 j1 k2 - ∑ j2 : J2, Q2A k2 j2 * e20 i1 o2 j1 j2)) =
      ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2,
        P1B o1 i1 * Q k1 j1 * ((P2A o2 i2 * Q2A k2 j2 * WA i1 i2 j1 j2 - P2B o2 i2 * Q2B k2 j2 * WB i1 i2 j1 j2) -
          Q2A k2 j2 * (P2A o2 i2 * WA i1 i2 j1 j2 - P2B o2 i2 * WB i1 i2 j1 j2)) := fun Q => by
    simp_rw [he22, he20, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    trans ∑ j1 : J1, ∑ i2 : I2, ∑ j2 : J2,
      P1B o1 i1 * Q k1 j1 * ((P2A o2 i2 * Q2A k2 j2 * WA i1 i2 j1 j2 - P2B o2 i2 * Q2B k2 j2 * WB i1 i2 j1 j2) -
        Q2A k2 j2 * (P2A o2 i2 * WA i1 i2 j1 j2 - P2B o2 i2 * WB i1 i2 j1 j2))
    · refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [show (∑ j2 : J2, ∑ i2 : I2, Q2A k2 j2 * (P2A o2 i2 * WA i1 i2 j1 j2 - P2B o2 i2 * WB i1 i2 j1 j2)) =
        ∑ i2 : I2, ∑ j2 : J2, Q2A k2 j2 * (P2A o2 i2 * WA i1 i2 j1 j2 - P2B o2 i2 * WB i1 i2 j1 j2) from Finset.sum_comm,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    · exact Finset.sum_comm
  have hs4 : (∑ i2 : I2, ∑ j1 : J1, P2B o2 i2 * Q1A k1 j1 * e12 o1 i2 j1 k2) =
      ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2,
        P2B o2 i2 * Q1A k1 j1 * (P1A o1 i1 * Q2A k2 j2 * WA i1 i2 j1 j2 - P1B o1 i1 * Q2B k2 j2 * WB i1 i2 j1 j2) := by
    simp_rw [he12, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  have hs5 : (∑ i2 : I2, ∑ j2 : J2, P2B o2 i2 * Q2A k2 j2 * e11 o1 i2 k1 j2) =
      ∑ i1 : I1, ∑ i2 : I2, ∑ j1 : J1, ∑ j2 : J2,
        P2B o2 i2 * Q2A k2 j2 * (P1A o1 i1 * Q1A k1 j1 * WA i1 i2 j1 j2 - P1B o1 i1 * Q1B k1 j1 * WB i1 i2 j1 j2) := by
    simp_rw [he11, Finset.mul_sum]; exact hSwap24 _
  rw [hs1, hs2, hs36 Q1A, hs4, hs5, hs36 Q1B]; unfold actFourLeg
  have hAdd4 : ∀ (f g : I1 → I2 → J1 → J2 → R),
      (∑ i1, ∑ i2, ∑ j1, ∑ j2, f i1 i2 j1 j2) + (∑ i1, ∑ i2, ∑ j1, ∑ j2, g i1 i2 j1 j2) =
        ∑ i1, ∑ i2, ∑ j1, ∑ j2, (f i1 i2 j1 j2 + g i1 i2 j1 j2) := fun _ _ => by simp_rw [← Finset.sum_add_distrib]
  have hSub4 : ∀ (f g : I1 → I2 → J1 → J2 → R),
      (∑ i1, ∑ i2, ∑ j1, ∑ j2, f i1 i2 j1 j2) - (∑ i1, ∑ i2, ∑ j1, ∑ j2, g i1 i2 j1 j2) =
        ∑ i1, ∑ i2, ∑ j1, ∑ j2, (f i1 i2 j1 j2 - g i1 i2 j1 j2) := fun _ _ => by simp_rw [← Finset.sum_sub_distrib]
  rw [hSub4, hAdd4, hAdd4, hSub4, hAdd4, hAdd4]
  refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ =>
    Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
  have hScal := diameter5_path_sixStep_identity (P1A o1 i1) (P2A o2 i2) (Q1A k1 j1) (Q2A k2 j2)
    (P1B o1 i1) (P2B o2 i2) (Q1B k1 j1) (Q2B k2 j2) (WA i1 i2 j1 j2) (WB i1 i2 j1 j2)
  dsimp only at hScal; linear_combination hScal

/-- **Arbitrary-bridge-width two-triangle / double-star entailment on the diameter-5 path:**
Over **every** `[CommRing R]`, arbitrary finite leg dimensions `(I1, I2, J1, J2, DL, DR)` and
arbitrary bridge width `B` (`WA = ∑ t, HL_A(t) ⊗ HR_A(t)`, `WB = ∑ t, HL_B(t) ⊗ HR_B(t)`),
the 5 diameter-5 crossing premises entail equality of the contracted two-triangle partition function
`Z^A = Z^B` identically! -/
theorem diameter5_twoTriangle_entails_allBridgeWidths
    {R I1 I2 J1 J2 DL DR B : Type*} [CommRing R]
    [Fintype I1] [Fintype I2] [Fintype J1] [Fintype J2] [Fintype DL] [Fintype DR] [Fintype B]
    [DecidableEq I1] [DecidableEq I2] [DecidableEq J1] [DecidableEq J2]
    (P1A P1B : Matrix DL I1 R) (P2A P2B : Matrix DL I2 R)
    (Q1A Q1B : Matrix DR J1 R) (Q2A Q2B : Matrix DR J2 R)
    (HLA HLB : B → I1 → I2 → R) (HRA HRB : B → J1 → J2 → R)
    (h01 : actFourLeg (1 : Matrix I1 I1 R) (1 : Matrix I2 I2 R) Q1A (1 : Matrix J2 J2 R)
        (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2) =
      actFourLeg (1 : Matrix I1 I1 R) (1 : Matrix I2 I2 R) Q1B (1 : Matrix J2 J2 R)
        (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2))
    (h11 : actFourLeg P1A (1 : Matrix I2 I2 R) Q1A (1 : Matrix J2 J2 R)
        (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2) =
      actFourLeg P1B (1 : Matrix I2 I2 R) Q1B (1 : Matrix J2 J2 R)
        (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2))
    (h12 : actFourLeg P1A (1 : Matrix I2 I2 R) (1 : Matrix J1 J1 R) Q2A
        (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2) =
      actFourLeg P1B (1 : Matrix I2 I2 R) (1 : Matrix J1 J1 R) Q2B
        (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2))
    (h22 : actFourLeg (1 : Matrix I1 I1 R) P2A (1 : Matrix J1 J1 R) Q2A
        (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2) =
      actFourLeg (1 : Matrix I1 I1 R) P2B (1 : Matrix J1 J1 R) Q2B
        (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2))
    (h20 : actFourLeg (1 : Matrix I1 I1 R) P2A (1 : Matrix J1 J1 R) (1 : Matrix J2 J2 R)
        (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2) =
      actFourLeg (1 : Matrix I1 I1 R) P2B (1 : Matrix J1 J1 R) (1 : Matrix J2 J2 R)
        (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2)) :
    (∑ a : DL, ∑ b : DR, actFourLeg P1A P2A Q1A Q2A
      (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2) a a b b) =
    (∑ a : DL, ∑ b : DR, actFourLeg P1B P2B Q1B Q2B
      (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2) a a b b) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hId := diameter5_fourLeg_sixStep_identity P1A P1B P2A P2B Q1A Q1B Q2A Q2B
    (fun i1 i2 j1 j2 => ∑ t : B, HLA t i1 i2 * HRA t j1 j2)
    (fun i1 i2 j1 j2 => ∑ t : B, HLB t i1 i2 * HRB t j1 j2) a a b b
  dsimp only at hId
  rw [h01, h11, h12, h22, h20] at hId
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero] at hId
  exact sub_eq_zero.mp hId

end Diameter5CommutingIdentity

/-! ==========================================================================
## Part 5 — Odd-Prime `(3, 5)` Bridge-Width-1 Witness (`d = 3`, `d_e = 1`, `n = 13`)
(`19c-free-dumbbell-bridges.md` §4.3 & `19c-free-bridge-check.py`)
========================================================================== -/

section OddPrime35Witness

open scoped Fin.CommRing

/-! ### Part 5A — Exact Zero-FP `ZMod 15` Monomial-Matrix & Cyclotomic Polynomial Replay -/

/-- Exact `3 × 3` monomial matrix with `Fin 15` (i.e. `ℤ/15ℤ`) phase exponents.
Represents `M_{i, j} = ζ^(phase i)` if `j = perm i`, else `0`. -/
structure Monom15 where
  p0 : Fin 3
  p1 : Fin 3
  p2 : Fin 3
  e0 : Fin 15
  e1 : Fin 15
  e2 : Fin 15
  deriving DecidableEq, Repr

def Monom15.perm (m : Monom15) : Fin 3 → Fin 3
  | 0 => m.p0
  | 1 => m.p1
  | 2 => m.p2

def Monom15.phase (m : Monom15) : Fin 3 → Fin 15
  | 0 => m.e0
  | 1 => m.e1
  | 2 => m.e2

def Monom15.ofFn (p : Fin 3 → Fin 3) (e : Fin 3 → Fin 15) : Monom15 :=
  ⟨p 0, p 1, p 2, e 0, e 1, e 2⟩

def Monom15.one : Monom15 := ⟨0, 1, 2, 0, 0, 0⟩

def Monom15.mul (a b : Monom15) : Monom15 :=
  match a, b with
  | ⟨ap0, ap1, ap2, ae0, ae1, ae2⟩, ⟨bp0, bp1, bp2, be0, be1, be2⟩ =>
    let bp : Fin 3 → Fin 3 := fun | 0 => bp0 | 1 => bp1 | 2 => bp2
    let be : Fin 3 → Fin 15 := fun | 0 => be0 | 1 => be1 | 2 => be2
    ⟨bp ap0, bp ap1, bp ap2,
     ⟨(ae0.val + (be ap0).val) % 15, Nat.mod_lt _ (by decide)⟩,
     ⟨(ae1.val + (be ap1).val) % 15, Nat.mod_lt _ (by decide)⟩,
     ⟨(ae2.val + (be ap2).val) % 15, Nat.mod_lt _ (by decide)⟩⟩

def Monom15.pow (a : Monom15) : ℕ → Monom15
  | 0 => Monom15.one
  | k + 1 => Monom15.mul (Monom15.pow a k) a

/-- Exact Kronecker-product equality check for two pairs of `3 × 3` `Monom15` matrices. -/
def Monom15.kronEq (a b a' b' : Monom15) : Bool :=
  (List.finRange 3).all fun i1 =>
    (List.finRange 3).all fun i2 =>
      a.perm i1 == a'.perm i1 &&
      b.perm i2 == b'.perm i2 &&
      ((a.phase i1).val + (b.phase i2).val) % 15 == ((a'.phase i1).val + (b'.phase i2).val) % 15

/-- Exact witness matrices from `19c-free-bridge-check.py`:
`U = diag(1, ζ⁸, ζ¹)`, `V = ζ⁵ U = diag(ζ⁵, ζ¹³, ζ⁶)`, `conj5 = (2, 0, 1)`. -/
def m35_u : Monom15 := ⟨0, 1, 2, 0, 8, 1⟩
def m35_v : Monom15 := ⟨0, 1, 2, 5, 13, 6⟩
def m35_z3 : Monom15 := ⟨0, 1, 2, 5, 5, 5⟩
def m35_conj5 : Monom15 := ⟨2, 0, 1, 0, 0, 0⟩
def m35_conj5_inv : Monom15 := ⟨1, 2, 0, 0, 0, 0⟩
def m35_step5 : Monom15 := ⟨0, 1, 2, 6, 12, 12⟩

/-- Exact `Nat`-indexed 13-site assignments for ultra-fast kernel `decide` verification. -/
def odd35BaseSitesNat (i : ℕ) : Monom15 :=
  if i % 13 = 0 then m35_u else Monom15.one

def odd35LeftSitesNat (i : ℕ) : Monom15 :=
  match i % 13 with
  | 0 => m35_u
  | 3 | 4 | 5 => m35_z3
  | 6 => m35_conj5
  | 7 | 8 | 9 | 10 | 11 => m35_step5
  | 12 => m35_conj5_inv
  | _ => Monom15.one

def odd35RightSitesNat (i : ℕ) : Monom15 :=
  if i % 13 = 1 then m35_z3 else odd35LeftSitesNat i

/-- Exact 13-site base lobe assignment (World 0: `U` at hub `0`, `I` at `1..12`). -/
def odd35BaseSites (i : Fin 13) : Monom15 := odd35BaseSitesNat i.val

/-- Exact 13-site left lobe assignment (World 1, `19c-free-bridge-check.py`). -/
def odd35LeftSites (i : Fin 13) : Monom15 := odd35LeftSitesNat i.val

/-- Exact 13-site right lobe assignment (World 1: identical to `odd35LeftSites` except `ζ₃ I` at site `1`). -/
def odd35RightSites (i : Fin 13) : Monom15 := odd35RightSitesNat i.val

/-- Ordered monomial path product `sites[u + len - 1] * ... * sites[u]` on `C₁₃`. -/
def monomPathNat (sites : ℕ → Monom15) (u : ℕ) : ℕ → Monom15
  | 0 => Monom15.one
  | k + 1 => Monom15.mul (sites (u + k)) (monomPathNat sites u k)

def monomPath (sites : Fin 13 → Monom15) (u : Fin 13) : ℕ → Monom15
  | 0 => Monom15.one
  | k + 1 => Monom15.mul (sites ⟨(u.val + k) % 13, Nat.mod_lt _ (by decide)⟩) (monomPath sites u k)

private lemma monomPath_eq_nat (sNat : ℕ → Monom15) (hMod : ∀ k, sNat (k % 13) = sNat k)
    (u : Fin 13) : ∀ len, monomPath (fun i => sNat i.val) u len = monomPathNat sNat u.val len
  | 0 => rfl
  | len + 1 => by
      dsimp only [monomPath, monomPathNat]
      rw [hMod, monomPath_eq_nat sNat hMod u len]

private lemma odd35_monom_pow3 : m35_u.pow 3 = m35_v.pow 3 := rfl
private lemma odd35_monom_pow5 : Monom15.mul (m35_u.pow 5) m35_conj5 = Monom15.mul m35_conj5 (m35_v.pow 5) := rfl
private lemma odd35_monom_hubL : odd35LeftSitesNat 0 = odd35BaseSitesNat 0 := rfl
private lemma odd35_monom_hubR : odd35RightSitesNat 0 = odd35BaseSitesNat 0 := rfl
private lemma odd35_monom_compL : monomPathNat odd35LeftSitesNat 2 11 = monomPathNat odd35BaseSitesNat 2 11 := rfl
private lemma odd35_monom_compR : monomPathNat odd35RightSitesNat 2 11 = monomPathNat odd35BaseSitesNat 2 11 := rfl
private lemma odd35_monom_short3L : monomPathNat odd35LeftSitesNat 3 3 = monomPathNat odd35BaseSitesNat 3 3 := rfl
private lemma odd35_monom_short3R : monomPathNat odd35RightSitesNat 3 3 = monomPathNat odd35BaseSitesNat 3 3 := rfl
private lemma odd35_monom_short5L : monomPathNat odd35LeftSitesNat 7 5 = monomPathNat odd35BaseSitesNat 7 5 := rfl
private lemma odd35_monom_short5R : monomPathNat odd35RightSitesNat 7 5 = monomPathNat odd35BaseSitesNat 7 5 := rfl
private lemma odd35_monom_fullB : monomPathNat odd35BaseSitesNat 0 13 = m35_u := rfl
private lemma odd35_monom_fullL : monomPathNat odd35LeftSitesNat 0 13 = m35_u := rfl
private lemma odd35_monom_fullR : monomPathNat odd35RightSitesNat 0 13 = m35_v := rfl

private lemma odd35_monom_cross_left :
    ∀ g ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List ℕ),
      Monom15.kronEq (monomPathNat odd35LeftSitesNat (g + 1) 12) (monomPathNat odd35RightSitesNat 0 2)
                     (monomPathNat odd35BaseSitesNat (g + 1) 12) (monomPathNat odd35BaseSitesNat 0 2) = true := by
  decide

private lemma odd35_monom_cross_right :
    ∀ g ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List ℕ),
      Monom15.kronEq (monomPathNat odd35LeftSitesNat 0 2) (monomPathNat odd35RightSitesNat (g + 1) 12)
                     (monomPathNat odd35BaseSitesNat 0 2) (monomPathNat odd35BaseSitesNat (g + 1) 12) = true := by
  decide

/-- Kernel-verified (`by decide`) zero-FP check of ALL algebraic identities of the `(3, 5)` witness:
- `u³ = v³` and `u⁵ * conj5 = conj5 * v⁵`,
- singleton hubs `0`, complementary paths `path(2, 11) = I`,
- non-crossing short arcs `path(3, 3) = I` and `path(7, 5) = I`,
- ALL 16 four-port doubly-partial Kronecker crossing premises (`8` on each side),
- full lobe monodromies `path left 0 13 = u` and `path right 0 13 = v`! -/
theorem oddPrime35_monom_all_verified :
    (m35_u.pow 3 = m35_v.pow 3) ∧
    (Monom15.mul (m35_u.pow 5) m35_conj5 = Monom15.mul m35_conj5 (m35_v.pow 5)) ∧
    (odd35LeftSites 0 = odd35BaseSites 0 ∧ odd35RightSites 0 = odd35BaseSites 0) ∧
    (monomPath odd35LeftSites 2 11 = monomPath odd35BaseSites 2 11 ∧
     monomPath odd35RightSites 2 11 = monomPath odd35BaseSites 2 11) ∧
    (monomPath odd35LeftSites 3 3 = monomPath odd35BaseSites 3 3 ∧
     monomPath odd35RightSites 3 3 = monomPath odd35BaseSites 3 3 ∧
     monomPath odd35LeftSites 7 5 = monomPath odd35BaseSites 7 5 ∧
     monomPath odd35RightSites 7 5 = monomPath odd35BaseSites 7 5) ∧
    (∀ g ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)),
      Monom15.kronEq (monomPath odd35LeftSites (g + 1) 12) (monomPath odd35RightSites 0 2)
                     (monomPath odd35BaseSites (g + 1) 12) (monomPath odd35BaseSites 0 2) = true ∧
      Monom15.kronEq (monomPath odd35LeftSites 0 2) (monomPath odd35RightSites (g + 1) 12)
                     (monomPath odd35BaseSites 0 2) (monomPath odd35BaseSites (g + 1) 12) = true) ∧
    (monomPath odd35BaseSites 0 13 = m35_u ∧
     monomPath odd35LeftSites 0 13 = m35_u ∧
     monomPath odd35RightSites 0 13 = m35_v) := by
  have hB : ∀ u len, monomPath odd35BaseSites u len = monomPathNat odd35BaseSitesNat u.val len :=
    monomPath_eq_nat odd35BaseSitesNat (fun k => by simp [odd35BaseSitesNat])
  have hL : ∀ u len, monomPath odd35LeftSites u len = monomPathNat odd35LeftSitesNat u.val len :=
    monomPath_eq_nat odd35LeftSitesNat (fun k => by simp [odd35LeftSitesNat])
  have hR : ∀ u len, monomPath odd35RightSites u len = monomPathNat odd35RightSitesNat u.val len :=
    monomPath_eq_nat odd35RightSitesNat (fun k => by simp [odd35RightSitesNat, odd35LeftSitesNat])
  refine ⟨odd35_monom_pow3, odd35_monom_pow5, ⟨odd35_monom_hubL, odd35_monom_hubR⟩,
    ⟨by rw [hL, hB]; exact odd35_monom_compL, by rw [hR, hB]; exact odd35_monom_compR⟩,
    ⟨by rw [hL, hB]; exact odd35_monom_short3L, by rw [hR, hB]; exact odd35_monom_short3R,
     by rw [hL, hB]; exact odd35_monom_short5L, by rw [hR, hB]; exact odd35_monom_short5R⟩, ?_,
    ⟨by rw [hB]; exact odd35_monom_fullB, by rw [hL]; exact odd35_monom_fullL, by rw [hR]; exact odd35_monom_fullR⟩⟩
  intro g hg
  have hgNat : g.val ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List ℕ) ∧ (g + 1).val = g.val + 1 := by revert g hg; decide
  rw [hL, hR, hB, hB, hL, hR, hgNat.2]
  exact ⟨odd35_monom_cross_left g.val hgNat.1, odd35_monom_cross_right g.val hgNat.1⟩

/-! ### Exact Integer Cyclotomic Polynomial Identities (`Φ₁₅`) -/

/-- Exact factorization `(x² + x + 1) * Φ₁₅(x) = x¹⁰ + x⁵ + 1` over every `[CommRing R]`. -/
theorem phi15_factor_x10 {R : Type*} [CommRing R] (x : R) :
    (x ^ 2 + x + 1) * (x ^ 8 - x ^ 7 + x ^ 5 - x ^ 4 + x ^ 3 - x + 1) = x ^ 10 + x ^ 5 + 1 := by
  ring

/-- Exact integer Bezout certificate `(1 + x⁸ + x) * g(x) + Φ₁₅(x) * q(x) = 5` over every `[CommRing R]`. -/
theorem oddPrime35_trU_bezout {R : Type*} [CommRing R] (x : R) :
    (1 + x ^ 8 + x) * (-2 * x ^ 7 - x ^ 6 + 3 * x ^ 5 - 4 * x ^ 4 + 3 * x ^ 3 - x ^ 2 - 2 * x + 5) +
    (x ^ 8 - x ^ 7 + x ^ 5 - x ^ 4 + x ^ 3 - x + 1) * (2 * x ^ 7 + 3 * x ^ 6 + 2 * x ^ 4 - 2 * x ^ 3 - 3 * x) = 5 := by
  ring

/-- Exact polynomial division of the target gap `(1 - x⁵)(1 + x⁸ + x)²` modulo `Φ₁₅(x)`
(`19c-free-bridge-check.py`): exact remainder `7x⁷ - 7x⁶ - 5x⁵ + 6x⁴ - 6x³ + 5x² + 7x - 7`. -/
theorem oddPrime35_gap_mod_phi15 {R : Type*} [CommRing R] (x : R) :
    (1 - x ^ 5) * (1 + x ^ 8 + x) ^ 2 =
      (x ^ 8 - x ^ 7 + x ^ 5 - x ^ 4 + x ^ 3 - x + 1) *
        (-x ^ 13 - x ^ 12 - x ^ 11 + 2 * x ^ 8 + 2 * x ^ 7 - 4 * x ^ 5 - 4 * x ^ 4 - 3 * x ^ 3 - x ^ 2 + 3 * x + 8) +
      (7 * x ^ 7 - 7 * x ^ 6 - 5 * x ^ 5 + 6 * x ^ 4 - 6 * x ^ 3 + 5 * x ^ 2 + 7 * x - 7) := by
  ring

/-- Every primitive 15th root of unity `ζ` in any `[Field K] [CharZero K]` satisfies `Φ₁₅(ζ) = 0`
and has strictly nonzero target gap `(1 - ζ⁵)(1 + ζ⁸ + ζ)² ≠ 0`. -/
theorem oddPrime35_gap_nonzero_of_primRoot {K : Type} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 15) :
    (ζ ^ 8 - ζ ^ 7 + ζ ^ 5 - ζ ^ 4 + ζ ^ 3 - ζ + 1 = 0) ∧
    (1 - ζ ^ 5) * (1 + ζ ^ 8 + ζ) ^ 2 ≠ 0 := by
  have h15 : ζ ^ 15 = 1 := hζ.pow_eq_one
  have hNe5 : ζ ^ 5 ≠ 1 := fun h => by
    have hdvd := hζ.dvd_of_pow_eq_one 5 h
    omega
  have hNe3 : ζ ^ 3 ≠ 1 := fun h => by
    have hdvd := hζ.dvd_of_pow_eq_one 3 h
    omega
  have hX10 : ζ ^ 10 + ζ ^ 5 + 1 = 0 := by
    have hMul : (ζ ^ 5 - 1) * (ζ ^ 10 + ζ ^ 5 + 1) = 0 := by
      calc (ζ ^ 5 - 1) * (ζ ^ 10 + ζ ^ 5 + 1) = ζ ^ 15 - 1 := by ring
        _ = 0 := by rw [h15, sub_self]
    exact (mul_eq_zero.mp hMul).resolve_left (sub_ne_zero.mpr hNe5)
  have hX2Ne : ζ ^ 2 + ζ + 1 ≠ 0 := fun h => hNe3 <| by
    have hMul : (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
    rw [h, mul_zero] at hMul
    exact sub_eq_zero.mp hMul.symm
  have hPhi : ζ ^ 8 - ζ ^ 7 + ζ ^ 5 - ζ ^ 4 + ζ ^ 3 - ζ + 1 = 0 := by
    have hFac := phi15_factor_x10 ζ
    rw [hX10] at hFac
    exact (mul_eq_zero.mp hFac).resolve_left hX2Ne
  refine ⟨hPhi, ?_⟩
  have hTrNe : 1 + ζ ^ 8 + ζ ≠ 0 := by
    intro h0
    have hBez := oddPrime35_trU_bezout ζ
    rw [h0, hPhi, zero_mul, zero_mul, add_zero] at hBez
    exact (by norm_num : (0 : K) ≠ 5) hBez
  exact mul_ne_zero (sub_ne_zero.mpr hNe5.symm) (pow_ne_zero 2 hTrNe)

/-! ### Part 5B — Semantic `dumbbellInc 13 13` / `coupledDumbbellPrem ![3, 5]` Witness -/

/-- Exact matrix realization of a `Monom15` over any commutative ring `K` at a 15th root of unity `ζ`. -/
def monomToMat {K : Type*} [CommRing K] (ζ : K) (m : Monom15) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => if j = m.perm i then ζ ^ (m.phase i).val else 0

lemma monomToMat_one {K : Type*} [CommRing K] (ζ : K) :
    monomToMat ζ Monom15.one = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [monomToMat, Monom15.one, Monom15.perm, Monom15.phase]

lemma monomToMat_mul {K : Type*} [CommRing K] {ζ : K} (hζ15 : ζ ^ 15 = 1) (a b : Monom15) :
    monomToMat ζ (Monom15.mul a b) = monomToMat ζ a * monomToMat ζ b := by
  have hPowMod : ∀ k : ℕ, ζ ^ (k % 15) = ζ ^ k := fun k => by
    conv_rhs => rw [← Nat.div_add_mod k 15, pow_add, pow_mul, hζ15, one_pow, one_mul]
  ext i k
  simp only [monomToMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (a.perm i)]
  · simp only [↓reduceIte]
    have hPerm : (Monom15.mul a b).perm i = b.perm (a.perm i) := by
      fin_cases i <;> rfl
    have hPhase : ((Monom15.mul a b).phase i).val = ((a.phase i).val + (b.phase (a.perm i)).val) % 15 := by
      fin_cases i <;> rfl
    rw [hPerm]
    by_cases hk : k = b.perm (a.perm i)
    · simp only [hk, ↓reduceIte, hPhase, hPowMod, pow_add]
    · simp only [hk, ↓reduceIte, mul_zero]
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma monomToMat_kron_of_kronEq {K : Type*} [CommRing K] {ζ : K} (hζ15 : ζ ^ 15 = 1)
    {a b a' b' : Monom15} (hEq : Monom15.kronEq a b a' b' = true)
    (i1 j1 i2 j2 : Fin 3) :
    monomToMat ζ a i1 j1 * monomToMat ζ b i2 j2 =
      monomToMat ζ a' i1 j1 * monomToMat ζ b' i2 j2 := by
  have hPowMod : ∀ k : ℕ, ζ ^ (k % 15) = ζ ^ k := fun k => by
    conv_rhs => rw [← Nat.div_add_mod k 15, pow_add, pow_mul, hζ15, one_pow, one_mul]
  simp only [Monom15.kronEq, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hEq
  have hAt := hEq i1 (List.mem_finRange i1) i2 (List.mem_finRange i2)
  rcases hAt with ⟨⟨hP1, hP2⟩, hPh⟩
  simp only [monomToMat, Matrix.of_apply, hP1, hP2]
  by_cases hj1 : j1 = a'.perm i1
  · by_cases hj2 : j2 = b'.perm i2
    · simp only [hj1, hj2, ↓reduceIte, ← pow_add]
      rw [← hPowMod ((a.phase i1).val + (b.phase i2).val),
          ← hPowMod ((a'.phase i1).val + (b'.phase i2).val), hPh]
    · simp [hj1, hj2]
  · simp [hj1]

/-! ### Uniform-Width Cycle Hypergraph & Contraction Lemmas -/

/-- Incidence map of a single `n`-cycle `C_n` (site `i` touches edges `{i, i + 1}`). -/
def cycleInc (n : ℕ) [NeZero n] : Fin n → Finset (Fin n) := fun i => {i, i + 1}

lemma bridgeInc_cycle_eq_dumbbellInc (m n : ℕ) [NeZero m] [NeZero n] :
    bridgeInc (0 : Fin m) (0 : Fin n) (cycleInc m) (cycleInc n) = dumbbellInc m n := by
  funext e
  cases e with
  | inl i =>
    by_cases h0 : i = 0 <;> simp [bridgeInc, cycleInc, dumbbellInc, h0]
  | inr j =>
    by_cases h0 : j = 0 <;> simp [bridgeInc, cycleInc, dumbbellInc, h0]

/-- Uniform-width matrix tensor assignment on `cycleInc n`. -/
def mkCycleT {K α : Type} [Field K] {n : ℕ} [NeZero n]
    (M : Fin n → Matrix α α K) : ∀ i : Fin n, HNTensorK K (fun _ => α) (cycleInc n i) :=
  fun i x => M i (x ⟨i + 1, by simp [cycleInc]⟩) (x ⟨i, by simp [cycleInc]⟩)

/-- Uniform-width cycle chain product `M(u + len - 1) * ... * M(u)`. -/
def cycleProd {K α : Type} [CommSemiring K] [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (M : Fin n → Matrix α α K) (u : Fin n) : ℕ → Matrix α α K
  | 0 => 1
  | k + 1 => M (u + (k : Fin n)) * cycleProd M u k

/-- Consecutive `len`-site arc `{u, u + 1, ..., u + len - 1}` on `C_n`. -/
def cycleArcSet (n : ℕ) [NeZero n] (u : Fin n) (len : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin len)).image fun k => u + (k.val : Fin n)

private lemma fin_add_nat_inj_of_lt {n : ℕ} [NeZero n] (u : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : u + (a : Fin n) = u + (b : Fin n)) : a = b := by
  have h1 : ((a : ℕ) : Fin n) = ((b : ℕ) : Fin n) := add_left_cancel h
  have hv := congrArg Fin.val h1
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

/-- Exact boundary of a proper arc `cycleArcSet n u len` (`1 ≤ len < n`) on `C_n`. -/
lemma boundaryLegs_cycleArcSet {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u : Fin n) (len : ℕ)
    (h1 : 1 ≤ len) (hlt : len < n) :
    boundaryLegs (cycleInc n) (cycleArcSet n u len) = {u, u + (len : Fin n)} := by
  have h1v : ((1 : Fin n) : ℕ) = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hMem : ∀ i : Fin n, i ∈ cycleArcSet n u len ↔ (i - u).val < len := fun i => by
    simp only [cycleArcSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (lt_trans k.isLt hlt)]
      exact k.isLt
    · intro h
      refine ⟨⟨(i - u).val, h⟩, ?_⟩
      simp
  ext l
  simp only [boundaryLegs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, cycleInc]
  have hInc : ∀ (x i : Fin n), (x = i ∨ x = i + 1) ↔ i = x ∨ i = x - 1 := fun x i =>
    ⟨fun h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (by ring),
     fun h => by rcases h with rfl | rfl; exact Or.inl rfl; right; ring⟩
  have hSubOne : ∀ x : Fin n, (x - 1 - u).val = if (x - u).val = 0 then n - 1 else (x - u).val - 1 := fun x => by
    by_cases h0 : (x - u).val = 0
    · have hxu : x - u = 0 := Fin.ext h0
      have hEq : x - 1 - u = ((n - 1 : ℕ) : Fin n) := by
        have : x - 1 - u = (x - u) - 1 := by ring
        rw [this, hxu, zero_sub]
        have hn1 : ((n - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = 0 := by
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]; simp
        simp only [Nat.cast_one] at hn1
        linear_combination -hn1
      rw [hEq, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]; simp [h0]
    · have hPos : 0 < (x - u).val := Nat.pos_of_ne_zero h0
      have hEq : x - 1 - u = (((x - u).val - 1 : ℕ) : Fin n) := by
        have h1' : (((x - u).val - 1 : ℕ) : Fin n) + ((1 : ℕ) : Fin n) = x - u := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hPos, Fin.cast_val_eq_self]
        simp only [Nat.cast_one] at h1'
        linear_combination -h1'
      rw [hEq, Fin.val_natCast, Nat.mod_eq_of_lt (by have := (x - u).isLt; omega)]; simp [h0]
  constructor
  · rintro ⟨⟨e₁, he₁, hl₁⟩, ⟨e₂, he₂, hl₂⟩⟩
    rw [hMem] at he₁ he₂
    rcases (hInc l e₁).mp hl₁ with h1 | h1 <;> rcases (hInc l e₂).mp hl₂ with h2 | h2
    · rw [h1] at he₁; rw [h2] at he₂; exact absurd he₁ he₂
    · rw [h1] at he₁; rw [h2, hSubOne l] at he₂
      left
      by_cases h0 : (l - u).val = 0
      · exact sub_eq_zero.mp (Fin.ext h0)
      · simp only [h0, ↓reduceIte] at he₂; omega
    · rw [h1, hSubOne l] at he₁; rw [h2] at he₂
      right
      by_cases h0 : (l - u).val = 0
      · simp only [h0, ↓reduceIte] at he₁; omega
      · simp only [h0, ↓reduceIte] at he₁
        have hVal : (l - u).val = len := by omega
        have hSub : l - u = (len : Fin n) := Fin.ext (by rw [hVal, Fin.val_natCast, Nat.mod_eq_of_lt hlt])
        linear_combination hSub
    · rw [h1] at he₁; rw [h2] at he₂; exact absurd he₁ he₂
  · rintro (hlEq | hlEq)
    · rw [hlEq]
      refine ⟨⟨u, (hMem u).mpr (by simp; omega), (hInc u u).mpr (Or.inl rfl)⟩,
              ⟨u - 1, fun h => ?_, (hInc u (u - 1)).mpr (Or.inr rfl)⟩⟩
      rw [hMem, hSubOne u] at h; simp at h; omega
    · rw [hlEq]
      refine ⟨⟨u + (len : Fin n) - 1, (hMem _).mpr ?_, (hInc (u + (len : Fin n)) _).mpr (Or.inr rfl)⟩,
              ⟨u + (len : Fin n), fun h => ?_, (hInc (u + (len : Fin n)) _).mpr (Or.inl rfl)⟩⟩
      · rw [hSubOne, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hlt]
        simp only [show len ≠ 0 by omega, ↓reduceIte]; omega
      · rw [hMem, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hlt] at h; omega

/-- Uniform-width path-sum expansion of `cycleProd M u len`. -/
lemma cycleProd_eq_sum {K α : Type} [CommSemiring K] [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (M : Fin n → Matrix α α K) (u : Fin n) :
    ∀ (len : ℕ) (xOut xIn : α),
      cycleProd M u len xOut xIn =
        ∑ f : { f : Fin (len + 1) → α // f 0 = xIn ∧ f (Fin.last len) = xOut },
          ∏ k : Fin len, M (u + (k.val : Fin n)) (f.1 k.succ) (f.1 k.castSucc)
  | 0, xOut, xIn => by
    by_cases hEq : xOut = xIn
    · subst hEq
      let f0 : { f : Fin 1 → α // f 0 = xOut ∧ f (Fin.last 0) = xOut } := ⟨fun _ => xOut, rfl, rfl⟩
      rw [Finset.sum_eq_single f0]
      · simp [cycleProd]
      · intro f _ hne; exact absurd (Subtype.ext <| funext fun t => by rw [Fin.eq_zero t]; exact f.2.1) hne
      · intro h; exact absurd (Finset.mem_univ f0) h
    · rw [Finset.sum_eq_zero]
      · simp [cycleProd, Matrix.one_apply_ne hEq]
      · intro f _; exact absurd (f.2.2.symm.trans f.2.1) hEq
  | len + 1, xOut, xIn => by
    let eSig : { f : Fin (len + 2) → α // f 0 = xIn ∧ f (Fin.last (len + 1)) = xOut } ≃
        Σ mid : α, { f : Fin (len + 1) → α // f 0 = xIn ∧ f (Fin.last len) = mid } :=
      { toFun := fun f => ⟨f.1 (Fin.last len).castSucc, ⟨fun t => f.1 t.castSucc, f.2.1, rfl⟩⟩
        invFun := fun ⟨mid, f⟩ =>
          ⟨fun t => if h : t.val < len + 1 then f.1 ⟨t.val, h⟩ else xOut,
           by simp [f.2.1], by simp⟩
        left_inv := fun f => Subtype.ext <| funext fun t => by
          by_cases h : t.val < len + 1
          · simp only [h, ↓reduceDIte]; rfl
          · simp only [h, ↓reduceDIte]
            have ht : t = Fin.last (len + 1) := Fin.ext (by have := t.isLt; simp; omega)
            subst ht; exact f.2.2.symm
        right_inv := fun ⟨mid, ⟨f, hf0, hfl⟩⟩ => by
          have hSig : ∀ (m₁ m₂ : α) (_ : m₁ = m₂)
              (f₁ : { g : Fin (len + 1) → α // g 0 = xIn ∧ g (Fin.last len) = m₁ })
              (f₂ : { g : Fin (len + 1) → α // g 0 = xIn ∧ g (Fin.last len) = m₂ }),
              f₁.1 = f₂.1 →
              (⟨m₁, f₁⟩ : Σ m : α, { g : Fin (len + 1) → α // g 0 = xIn ∧ g (Fin.last len) = m }) =
                ⟨m₂, f₂⟩ := by rintro m _ rfl ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl
          refine hSig _ mid (by simp only [Fin.val_castSucc, Fin.val_last, lt_add_iff_pos_right,
            Nat.zero_lt_one, ↓reduceDIte]; exact hfl) _ _ (funext fun t => ?_)
          simp only [Fin.val_castSucc, t.isLt, ↓reduceDIte] }
    rw [← Equiv.sum_comp eSig.symm, Fintype.sum_sigma]
    dsimp only [cycleProd]; rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun mid _ => ?_
    rw [cycleProd_eq_sum M u len mid xIn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [eSig, Equiv.coe_fn_symm_mk]
      have hNotLt : ¬ (Fin.last len).succ.val < len + 1 := by simp
      have hLt : (Fin.last len).castSucc.val < len + 1 := by simp
      have hValL : (Fin.last len).val = len := Fin.val_last len
      rw [hValL]
      refine congrArg₂ (M (u + (len : Fin n))) ?_ ?_
      · simp only [hNotLt, ↓reduceDIte]
      · simp only [hLt, ↓reduceDIte]
        have hEqL : (⟨(Fin.last len).castSucc.val, hLt⟩ : Fin (len + 1)) = Fin.last len := Fin.ext (by simp)
        rw [hEqL, f.2.2]
    · refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [eSig, Equiv.coe_fn_symm_mk]
      simp only [Fin.val_castSucc]
      refine congrArg₂ (M (u + (k.val : Fin n))) ?_ ?_
      · have h1 : k.castSucc.succ.val < len + 1 := by simp
        simp only [h1, ↓reduceDIte]; rfl
      · have h2 : k.val < len + 1 := Nat.lt_succ_of_lt k.isLt
        simp only [h2, ↓reduceDIte]; rfl

/-- **Uniform-width arc contraction on `cycleInc n`:**
For any `n ≥ 3`, `1 ≤ len < n`, and `u : Fin n`, `evalSubTNK (cycleInc n) (mkCycleT M)`
on `cycleArcSet n u len` equals `cycleProd M u len (x (u + len)) (x u)`. -/
theorem evalSubTNK_cycleArc {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (M : Fin n → Matrix α α K) (u : Fin n) (len : ℕ) (h1 : 1 ≤ len) (hlt : len < n)
    (x : LegAssign (fun _ : Fin n => α) (boundaryLegs (cycleInc n) (cycleArcSet n u len))) :
    let hB := boundaryLegs_cycleArcSet hn u len h1 hlt
    evalSubTNK (cycleInc n) (mkCycleT M) (cycleArcSet n u len)
      (boundaryLegs (cycleInc n) (cycleArcSet n u len)) x =
      cycleProd M u len
        (x ⟨u + (len : Fin n), by rw [hB]; simp⟩)
        (x ⟨u, by rw [hB]; simp⟩) := by
  intro hB
  let IntLegs := ((cycleArcSet n u len).biUnion (cycleInc n)) \ boundaryLegs (cycleInc n) (cycleArcSet n u len)
  have hIntMem : ∀ l : Fin n, l ∈ IntLegs ↔ ∃ k : Fin (len - 1), l = u + ((k.val + 1 : ℕ) : Fin n) := fun l => by
    dsimp only [IntLegs]
    rw [hB]
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, cycleArcSet,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨⟨_, ⟨k, rfl⟩, hl⟩, hNe0, hNeL⟩
      simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · have hk0 : k.val ≠ 0 := fun h => hNe0 (by simp [h])
        refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, ?_⟩
        exact congrArg (fun m : ℕ => u + (m : Fin n)) (by dsimp only; omega)
      · have hkL : k.val + 1 ≠ len := fun h => hNeL (by
          rw [show u + (k.val : Fin n) + 1 = u + ((k.val + 1 : ℕ) : Fin n) by push_cast; ring, h])
        refine ⟨⟨k.val, by have := k.isLt; omega⟩, ?_⟩
        push_cast; ring
    · rintro ⟨k, rfl⟩
      refine ⟨⟨u + (k.val : Fin n), ⟨⟨k.val, by have := k.isLt; omega⟩, rfl⟩, ?_⟩, ?_, ?_⟩
      · simp only [cycleInc, Finset.mem_insert, Finset.mem_singleton]
        right; push_cast; ring
      · intro h
        have hEq0 : u + ((k.val + 1 : ℕ) : Fin n) = u + ((0 : ℕ) : Fin n) := by simpa using h
        have := fin_add_nat_inj_of_lt u (by have := k.isLt; omega) (by omega) hEq0
        omega
      · intro h
        have := fin_add_nat_inj_of_lt u (by have := k.isLt; omega) hlt h
        have := k.isLt; omega
  let xOut := x ⟨u + (len : Fin n), by rw [hB]; simp⟩
  let xIn := x ⟨u, by rw [hB]; simp⟩
  let eLeg : { f : Fin (len + 1) → α // f 0 = xIn ∧ f (Fin.last len) = xOut } ≃
      LegAssign (fun _ : Fin n => α) IntLegs :=
    { toFun := fun f leg =>
        let k := ((hIntMem leg.1).mp leg.2).choose
        f.1 ⟨k.val + 1, by have := k.isLt; omega⟩
      invFun := fun w =>
        ⟨fun t =>
          if h0 : t.val = 0 then xIn
          else if hl : t.val = len then xOut
          else w ⟨u + (t.val : Fin n), (hIntMem _).mpr ⟨⟨t.val - 1, by have := t.isLt; omega⟩,
            congrArg (fun m : ℕ => u + (m : Fin n)) (by dsimp only; omega)⟩⟩,
         by simp, by simp [show len ≠ 0 by omega]⟩
      left_inv := fun f => Subtype.ext <| funext fun t => by
        dsimp only
        split_ifs with h0 hl
        · rw [show t = 0 from Fin.ext h0, f.2.1]
        · rw [show t = Fin.last len from Fin.ext hl, f.2.2]
        · have hMemT : u + (t.val : Fin n) ∈ IntLegs :=
            (hIntMem _).mpr ⟨⟨t.val - 1, by have := t.isLt; omega⟩,
              congrArg (fun m : ℕ => u + (m : Fin n)) (by dsimp only; omega)⟩
          have hSpec := ((hIntMem (u + (t.val : Fin n))).mp hMemT).choose_spec
          have hkEq := fin_add_nat_inj_of_lt u (by have := t.isLt; omega)
            (by have := ((hIntMem _).mp hMemT).choose.isLt; omega) hSpec
          exact congrArg f.1 (Fin.ext hkEq.symm)
      right_inv := fun w => funext fun ⟨lv, hlv⟩ => by
        dsimp only
        have hNe0 : ((hIntMem lv).mp hlv).choose.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hNeL : ((hIntMem lv).mp hlv).choose.val + 1 ≠ len := by
          have := ((hIntMem lv).mp hlv).choose.isLt; omega
        simp only [hNe0, hNeL, ↓reduceDIte]
        exact congrArg w (Subtype.ext ((hIntMem lv).mp hlv).choose_spec.symm) }
  let eSite : Fin len ≃ ↥(cycleArcSet n u len) :=
    { toFun := fun k => ⟨u + (k.val : Fin n), Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
      invFun := fun e => (Finset.mem_image.mp e.2).choose
      left_inv := fun k => by
        have hMemK : u + (k.val : Fin n) ∈ cycleArcSet n u len := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
        have hSpec := (Finset.mem_image.mp hMemK).choose_spec.2
        exact Fin.ext (fin_add_nat_inj_of_lt u (lt_trans (Finset.mem_image.mp hMemK).choose.isLt hlt)
          (lt_trans k.isLt hlt) hSpec)
      right_inv := fun e => Subtype.ext (Finset.mem_image.mp e.2).choose_spec.2 }
  rw [cycleProd_eq_sum]
  unfold evalSubTNK
  change (∑ w : LegAssign (fun _ : Fin n => α) IntLegs, _) = _
  rw [← Equiv.sum_comp eLeg]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Equiv.prod_comp eSite]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only [mkCycleT, eSite, Equiv.coe_fn_mk]
  refine congrArg₂ (M (u + (k.val : Fin n))) ?_ ?_
  · have hAdd : u + (k.val : Fin n) + 1 = u + ((k.val + 1 : ℕ) : Fin n) := by push_cast; ring
    by_cases hkL : k.val + 1 = len
    · have hEqEnd : u + (k.val : Fin n) + 1 = u + (len : Fin n) := by rw [hAdd, hkL]
      have hInO : u + (k.val : Fin n) + 1 ∈ boundaryLegs (cycleInc n) (cycleArcSet n u len) := by rw [hEqEnd, hB]; simp
      simp only [hInO, ↓reduceDIte]
      have hks : k.succ = Fin.last len := Fin.ext (by simp [hkL])
      rw [hks, f.2.2]
      dsimp only [xOut]; exact congrArg x (Subtype.ext hEqEnd)
    · have hNotO : u + (k.val : Fin n) + 1 ∉ boundaryLegs (cycleInc n) (cycleArcSet n u len) := by
        rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hEq0 : u + ((k.val + 1 : ℕ) : Fin n) = u + ((0 : ℕ) : Fin n) := by rw [← hAdd]; simpa using h
          have := fin_add_nat_inj_of_lt u (by have := k.isLt; omega) (by omega) hEq0
          omega
        · have hEqL : u + ((k.val + 1 : ℕ) : Fin n) = u + (len : Fin n) := by rw [← hAdd]; exact h
          exact hkL (fin_add_nat_inj_of_lt u (by have := k.isLt; omega) hlt hEqL)
      simp only [hNotO, ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
      have hInt : u + (k.val : Fin n) + 1 ∈ IntLegs :=
        (hIntMem _).mpr ⟨⟨k.val, by have := k.isLt; omega⟩, hAdd⟩
      have hSpec := ((hIntMem _).mp hInt).choose_spec
      have hkEq := fin_add_nat_inj_of_lt u (by have := k.isLt; omega)
        (by have := ((hIntMem _).mp hInt).choose.isLt; omega) (hAdd.symm.trans hSpec)
      exact congrArg f.1 (Fin.ext hkEq.symm)
  · by_cases hk0 : k.val = 0
    · have hEqStart : u + (k.val : Fin n) = u := by simp [hk0]
      have hInO : u + (k.val : Fin n) ∈ boundaryLegs (cycleInc n) (cycleArcSet n u len) := by rw [hEqStart, hB]; simp
      simp only [hInO, ↓reduceDIte]
      have hkz : k.castSucc = 0 := Fin.ext (by simp [hk0])
      rw [hkz, f.2.1]
      dsimp only [xIn]; exact congrArg x (Subtype.ext hEqStart)
    · have hNotO : u + (k.val : Fin n) ∉ boundaryLegs (cycleInc n) (cycleArcSet n u len) := by
        rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have hEq0 : u + (k.val : Fin n) = u + ((0 : ℕ) : Fin n) := by simpa using h
          exact hk0 (fin_add_nat_inj_of_lt u (lt_trans k.isLt hlt) (by omega) hEq0)
        · have := fin_add_nat_inj_of_lt u (lt_trans k.isLt hlt) hlt h
          have := k.isLt; omega
      simp only [hNotO, ↓reduceDIte, eLeg, Equiv.coe_fn_mk]
      have hInt : u + (k.val : Fin n) ∈ IntLegs :=
        (hIntMem _).mpr ⟨⟨k.val - 1, by have := k.isLt; omega⟩, congrArg (fun m : ℕ => u + (m : Fin n)) (by dsimp only; omega)⟩
      have hSpec := ((hIntMem _).mp hInt).choose_spec
      have hkEq := fin_add_nat_inj_of_lt u (lt_trans k.isLt hlt)
        (by have := ((hIntMem _).mp hInt).choose.isLt; omega) hSpec
      exact congrArg f.1 (Fin.ext hkEq.symm)

/-- **Uniform-width full-cycle contraction equals trace:**
`evalFullTNK (cycleInc n) (mkCycleT M) ∅ emptyLegAssign = (cycleProd M 0 n).trace`. -/
theorem evalFullTNK_cycle_eq_trace {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (M : Fin n → Matrix α α K) :
    evalFullTNK (cycleInc n) (mkCycleT M) ∅ emptyLegAssign = (cycleProd M 0 n).trace := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, cycleProd_eq_sum]
  let IAll := ((Finset.univ : Finset (Fin n)).biUnion (cycleInc n)) \ ∅
  have hAll : ∀ i : Fin n, i ∈ IAll := fun i =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [cycleInc]⟩, Finset.notMem_empty _⟩
  let eLoop : (Σ x : α, { f : Fin (n + 1) → α // f 0 = x ∧ f (Fin.last n) = x }) ≃
      LegAssign (fun _ : Fin n => α) IAll :=
    { toFun := fun ⟨_, f⟩ i => f.1 i.1.castSucc
      invFun := fun w =>
        ⟨w ⟨0, hAll 0⟩,
         ⟨fun t => if h : t.val < n then w ⟨⟨t.val, h⟩, hAll _⟩ else w ⟨0, hAll 0⟩,
          by simp [NeZero.pos n], by simp⟩⟩
      left_inv := fun ⟨x, ⟨f, hf0, hfn⟩⟩ => by
        have hSig : ∀ (x₁ x₂ : α) (_ : x₁ = x₂)
            (f₁ : { g : Fin (n + 1) → α // g 0 = x₁ ∧ g (Fin.last n) = x₁ })
            (f₂ : { g : Fin (n + 1) → α // g 0 = x₂ ∧ g (Fin.last n) = x₂ }),
            f₁.1 = f₂.1 →
            (⟨x₁, f₁⟩ : Σ z : α, { g : Fin (n + 1) → α // g 0 = z ∧ g (Fin.last n) = z }) =
              ⟨x₂, f₂⟩ := by rintro z _ rfl ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl
        refine hSig _ x (by simpa using hf0) _ _ (funext fun t => ?_)
        dsimp only
        by_cases h : t.val < n
        · simp only [h, ↓reduceDIte]; rfl
        · simp only [h, ↓reduceDIte]
          have ht : t = Fin.last n := Fin.ext (by have := t.isLt; simp; omega)
          subst ht; exact hf0.trans hfn.symm
      right_inv := fun w => funext fun ⟨i, _⟩ => by simp [i.isLt] }
  unfold evalFullTNK evalSubTNK
  change (∑ w : LegAssign (fun _ : Fin n => α) IAll, _) = _
  rw [← Equiv.sum_comp eLoop, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun f _ => ?_
  let eSite : Fin n ≃ ↥(Finset.univ : Finset (Fin n)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ _⟩
      invFun := fun e => e.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.prod_comp eSite]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only [mkCycleT, eSite, eLoop, Equiv.coe_fn_mk]
  simp only [Finset.notMem_empty, ↓reduceDIte, zero_add]
  have hkEq : (k.val : Fin n) = k := Fin.cast_val_eq_self k
  rw [hkEq]
  refine congrArg (fun a => M k a (f.1 k.castSucc)) ?_
  by_cases hlt : k.val + 1 < n
  · have h1v : ((1 : Fin n) : ℕ) = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    have hks : (k + 1).castSucc = k.succ := Fin.ext (by
      rw [Fin.val_castSucc, Fin.val_succ, Fin.val_add, h1v, Nat.mod_eq_of_lt hlt])
    rw [hks]
  · have hk1 : k + 1 = 0 := Fin.ext (by
      have h1v : ((1 : Fin n) : ℕ) = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
      rw [Fin.val_add, h1v, show k.val + 1 = n by have := k.isLt; omega, Nat.mod_self]; rfl)
    have hks : k.succ = Fin.last n := Fin.ext (by have := k.isLt; simp; omega)
    rw [hk1, hks, f.2.2]
    exact f.2.1

/-- The odd-prime pair `![3, 5]`. -/
def primes35 : Fin 2 → ℕ := ![3, 5]

lemma lobeLen_primes35 : lobeLen primes35 = 13 := by
  simp [lobeLen, primes35, Fin.sum_univ_two]

lemma monomToMat_monomPath {K : Type} [CommRing K] {ζ : K} (hζ15 : ζ ^ 15 = 1)
    (sites : Fin 13 → Monom15) (u : Fin 13) :
    ∀ len : ℕ, monomToMat ζ (monomPath sites u len) = cycleProd (fun i => monomToMat ζ (sites i)) u len
  | 0 => monomToMat_one ζ
  | len + 1 => by
      dsimp only [monomPath, cycleProd]
      have hIdx : (⟨(u.val + len) % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = u + (len : Fin 13) :=
        Fin.ext (by rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod])
      rw [hIdx, monomToMat_mul hζ15, monomToMat_monomPath hζ15 sites u len]

/-- Explicit 13-cycle premise list matching `coupledDumbbellPrem ![3, 5]`. -/
def prem13 : Finset (Finset (DumbbellSite 13 13)) :=
  {{Sum.inl 0}, {Sum.inr 0},
   lobeCompPath 13 true, lobeCompPath 13 false,
   mkBridgeScope (cycleArcSet 13 3 3) ∅,
   mkBridgeScope (cycleArcSet 13 7 5) ∅,
   mkBridgeScope ∅ (cycleArcSet 13 3 3),
   mkBridgeScope ∅ (cycleArcSet 13 7 5)} ∪
  (([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)).toFinset.image fun g =>
    mkBridgeScope (cycleArcSet 13 (g + 1) 12) (cycleArcSet 13 0 2)) ∪
  (([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)).toFinset.image fun g =>
    mkBridgeScope (cycleArcSet 13 0 2) (cycleArcSet 13 (g + 1) 12))

private lemma cycleArcSet13_mem_iff (u : Fin 13) (len : ℕ) (hlt : len < 13) (i : Fin 13) :
    i ∈ cycleArcSet 13 u len ↔ (i - u).val < len := by
  simp only [cycleArcSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    rw [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt (lt_trans k.isLt hlt)]
    exact k.isLt
  · intro h; exact ⟨⟨(i - u).val, h⟩, by simp⟩

private lemma coupledDumbbellPrem_primes35_sub_prem13 :
    ∀ S ∈ (lobeLen_primes35 ▸ coupledDumbbellPrem primes35 : Finset (Finset (DumbbellSite 13 13))),
      S ∈ prem13 := by
  have hCastMem : ∀ {n : ℕ} (h : n = 13) (A : Finset (Finset (DumbbellSite n n))) (S : Finset (DumbbellSite 13 13)),
      S ∈ (h ▸ A : Finset (Finset (DumbbellSite 13 13))) → ∃ T ∈ A, S = T.image (Sum.map (finCongr h) (finCongr h)) := by
    rintro _ rfl A S hS; exact ⟨S, hS, by ext e; cases e <;> simp⟩
  intro S hS
  rcases hCastMem lobeLen_primes35 (coupledDumbbellPrem primes35) S hS with ⟨T, hT, rfl⟩
  have hGS0 : groupStart primes35 0 = 3 := by
    rw [groupStart, show Finset.univ.filter (fun k : Fin 2 => k < 0) = ∅ by ext k; simp]; simp
  have hGS1 : groupStart primes35 1 = 7 := by
    rw [groupStart, show Finset.univ.filter (fun k : Fin 2 => k < 1) = {0} by ext k; fin_cases k <;> simp]; simp [primes35]
  have hSymmVal : ∀ i : Fin 13, ((finCongr lobeLen_primes35).symm i).val = i.val := fun _ => rfl
  have hInPrem : ∀ (A : Finset (DumbbellSite (lobeLen primes35) (lobeLen primes35))) (B : Finset (DumbbellSite 13 13)),
      (∀ i : Fin 13, (Sum.inl ((finCongr lobeLen_primes35).symm i) ∈ A ↔ Sum.inl i ∈ B) ∧
                     (Sum.inr ((finCongr lobeLen_primes35).symm i) ∈ A ↔ Sum.inr i ∈ B)) →
      A.image (Sum.map (finCongr lobeLen_primes35) (finCongr lobeLen_primes35)) = B := by
    intro A B hAB; ext e; simp only [Finset.mem_image]
    rcases e with i | i
    · refine ⟨fun ⟨x, hxA, hxEq⟩ => ?_, fun hiB => ⟨Sum.inl ((finCongr lobeLen_primes35).symm i), (hAB i).1.mpr hiB, by simp⟩⟩
      rcases x with a | _
      · exact (hAB i).1.mp (((finCongr lobeLen_primes35).eq_symm_apply.mpr (Sum.inl.inj hxEq)) ▸ hxA)
      · cases hxEq
    · refine ⟨fun ⟨x, hxA, hxEq⟩ => ?_, fun hiB => ⟨Sum.inr ((finCongr lobeLen_primes35).symm i), (hAB i).2.mpr hiB, by simp⟩⟩
      rcases x with _ | a
      · cases hxEq
      · exact (hAB i).2.mp (((finCongr lobeLen_primes35).eq_symm_apply.mpr (Sum.inr.inj hxEq)) ▸ hxA)
  have hgMemAll : ∀ (j : Fin 2) (t : Fin (primes35 j)),
      finCongr lobeLen_primes35 (groupOmitSite primes35 j t) ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)) := by
    intro j t; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · have hVal : (finCongr lobeLen_primes35 (groupOmitSite primes35 0 t)).val = 3 + t.val := by simp [groupOmitSite, hGS0]
      have htLt : t.val < 3 := t.isLt
      have hList : ∀ k : ℕ, (hk : k < 3) → (⟨3 + k, by omega⟩ : Fin 13) ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)) := fun k hk => by interval_cases k <;> simp
      exact (Fin.ext hVal : finCongr lobeLen_primes35 (groupOmitSite primes35 0 t) = ⟨3 + t.val, by omega⟩) ▸ hList t.val htLt
    · have hVal : (finCongr lobeLen_primes35 (groupOmitSite primes35 1 t)).val = 7 + t.val := by simp [groupOmitSite, hGS1]
      have htLt : t.val < 5 := t.isLt
      have hList : ∀ k : ℕ, (hk : k < 5) → (⟨7 + k, by omega⟩ : Fin 13) ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)) := fun k hk => by interval_cases k <;> simp
      exact (Fin.ext hVal : finCongr lobeLen_primes35 (groupOmitSite primes35 1 t) = ⟨7 + t.val, by omega⟩) ▸ hList t.val htLt
  have hArcRange : ∀ (u0 len : ℕ), 1 ≤ len → u0 + len ≤ 13 → len < 13 → ∀ i : Fin 13,
      (u0 ≤ i.val ∧ i.val < u0 + len) ↔ i ∈ cycleArcSet 13 (u0 : Fin 13) len := by
    intro u0 len h1 hBnd hlt i; rw [cycleArcSet13_mem_iff (u0 : Fin 13) len hlt i, Fin.val_sub,
      show ((u0 : Fin 13)).val = u0 by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]]
    by_cases hge : u0 ≤ i.val
    · rw [show (13 - u0 + i.val) % 13 = i.val - u0 by
        rw [show 13 - u0 + i.val = 13 + (i.val - u0) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hArcErase : ∀ (g i : Fin 13), i ≠ g ↔ i ∈ cycleArcSet 13 (g + 1) 12 := by
    intro g i; rw [cycleArcSet13_mem_iff (g + 1) 12 (by omega) i, show i - (g + 1) = (i - g) - 1 by ring]
    by_cases hEq : i = g
    · subst hEq; simp
    · have hPos : 0 < (i - g).val := Nat.pos_of_ne_zero fun h0 => hEq (sub_eq_zero.mp (Fin.ext h0))
      rw [Fin.val_sub_one_of_ne_zero (fun h => by rw [h, Fin.val_zero] at hPos; omega)]; have := (i - g).isLt; omega
  have hArc02 : ∀ (i : Fin 13), (i = 0 ∨ i = 1) ↔ i ∈ cycleArcSet 13 0 2 := by
    intro i; rw [cycleArcSet13_mem_iff 0 2 (by omega) i, sub_zero]
    exact ⟨fun h => by rcases h with rfl | rfl <;> decide, fun h => by
      rcases (by omega : i.val = 0 ∨ i.val = 1) with h0 | h1; exact Or.inl (Fin.ext h0); exact Or.inr (Fin.ext h1)⟩
  simp only [coupledDumbbellPrem, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hT
  rcases hT with (((((rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, t, rfl⟩) | ⟨j, t, rfl⟩)
  · rw [hInPrem _ {Sum.inl 0} (fun i => by simp)]; simp [prem13]
  · rw [hInPrem _ {Sum.inr 0} (fun i => by simp)]; simp [prem13]
  · rw [hInPrem _ (lobeCompPath 13 true) (fun i => by simp [lobeCompPath, lobeSide])]; simp [prem13]
  · rw [hInPrem _ (lobeCompPath 13 false) (fun i => by simp [lobeCompPath, lobeSide])]; simp [prem13]
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hInPrem _ (mkBridgeScope (cycleArcSet 13 3 3) ∅) (fun i => ⟨by
        simp only [groupShortArc, lobeSide, ↓reduceIte, mkBridgeScope, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right, Finset.notMem_empty,
          false_and, exists_false, or_false, hGS0, hSymmVal]
        simpa [primes35] using hArcRange 3 3 (by omega) (by omega) (by omega) i, by simp [groupShortArc, lobeSide, mkBridgeScope]⟩)]; simp [prem13]
    · rw [hInPrem _ (mkBridgeScope (cycleArcSet 13 7 5) ∅) (fun i => ⟨by
        simp only [groupShortArc, lobeSide, ↓reduceIte, mkBridgeScope, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right, Finset.notMem_empty,
          false_and, exists_false, or_false, hGS1, hSymmVal]
        simpa [primes35] using hArcRange 7 5 (by omega) (by omega) (by omega) i, by simp [groupShortArc, lobeSide, mkBridgeScope]⟩)]; simp [prem13]
  · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [hInPrem _ (mkBridgeScope ∅ (cycleArcSet 13 3 3)) (fun i => ⟨by simp [groupShortArc, lobeSide, mkBridgeScope], by
        simp only [groupShortArc, lobeSide, Bool.false_eq_true, ↓reduceIte, mkBridgeScope, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, exists_eq_right,
          Finset.notMem_empty, false_and, exists_false, false_or, hGS0, hSymmVal]
        simpa [primes35] using hArcRange 3 3 (by omega) (by omega) (by omega) i⟩)]; simp [prem13]
    · rw [hInPrem _ (mkBridgeScope ∅ (cycleArcSet 13 7 5)) (fun i => ⟨by simp [groupShortArc, lobeSide, mkBridgeScope], by
        simp only [groupShortArc, lobeSide, Bool.false_eq_true, ↓reduceIte, mkBridgeScope, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq, exists_eq_right,
          Finset.notMem_empty, false_and, exists_false, false_or, hGS1, hSymmVal]
        simpa [primes35] using hArcRange 7 5 (by omega) (by omega) (by omega) i⟩)]; simp [prem13]
  · let g : Fin 13 := finCongr lobeLen_primes35 (groupOmitSite primes35 j t)
    have hEq : (groupCrossScope primes35 j t true).image (Sum.map (finCongr lobeLen_primes35) (finCongr lobeLen_primes35)) =
        mkBridgeScope (cycleArcSet 13 (g + 1) 12) (cycleArcSet 13 0 2) := hInPrem _ _ fun i =>
      ⟨by simp [groupCrossScope, lobeSide, mkBridgeScope]
          rw [show (¬ Fin.cast lobeLen_primes35.symm i = groupOmitSite primes35 j t) ↔ i ≠ g from
            ⟨fun h hi => h (by subst hi; simp [g]), fun h hi => h (by simp [g, ← hi])⟩]; exact hArcErase g i,
       by simp [groupCrossScope, lobeSide, mkBridgeScope]; exact hArc02 i⟩
    rw [hEq]; simp only [prem13, Finset.mem_union, Finset.mem_image, List.mem_toFinset]; exact Or.inl (Or.inr ⟨g, hgMemAll j t, rfl⟩)
  · let g : Fin 13 := finCongr lobeLen_primes35 (groupOmitSite primes35 j t)
    have hEq : (groupCrossScope primes35 j t false).image (Sum.map (finCongr lobeLen_primes35) (finCongr lobeLen_primes35)) =
        mkBridgeScope (cycleArcSet 13 0 2) (cycleArcSet 13 (g + 1) 12) := hInPrem _ _ fun i =>
      ⟨by simp [groupCrossScope, lobeSide, mkBridgeScope]; exact hArc02 i,
       by simp [groupCrossScope, lobeSide, mkBridgeScope]
          rw [show (¬ Fin.cast lobeLen_primes35.symm i = groupOmitSite primes35 j t) ↔ i ≠ g from
            ⟨fun h hi => h (by subst hi; simp [g]), fun h hi => h (by simp [g, ← hi])⟩]; exact hArcErase g i⟩
    rw [hEq]; simp only [prem13, Finset.mem_union, Finset.mem_image, List.mem_toFinset]; exact Or.inr ⟨g, hgMemAll j t, rfl⟩

private abbrev Odd35WitnessGoal (K : Type) [Field K] (ζ : K) (n : ℕ) [NeZero n]
    (P : Finset (Finset (DumbbellSite n n))) : Prop :=
  ∃ (Dom : DumbbellLeg n n → Type) (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
    Fintype.card (Dom none) = 1 ∧ (∀ x : Fin n ⊕ Fin n, Fintype.card (Dom (some x)) = 3) ∧
    ∃ (T₀ T₁ : ∀ e : DumbbellSite n n, HNTensorK K Dom (dumbbellInc n n e)),
      (∀ S ∈ P, evalSubTNK (dumbbellInc n n) T₀ S (boundaryLegs (dumbbellInc n n) S) =
        evalSubTNK (dumbbellInc n n) T₁ S (boundaryLegs (dumbbellInc n n) S)) ∧
      evalFullTNK (dumbbellInc n n) T₀ ∅ emptyLegAssign -
        evalFullTNK (dumbbellInc n n) T₁ ∅ emptyLegAssign = (1 - ζ ^ 5) * (1 + ζ ^ 8 + ζ) ^ 2 ∧
      evalFullTNK (dumbbellInc n n) T₀ ∅ ≠ evalFullTNK (dumbbellInc n n) T₁ ∅

/-- **HEADLINE THEOREM 4 (`oddPrime35_coupledDumbbell_bridgeWidth_one`, `19c-free-dumbbell-bridges.md` §4.3):**
Removing the prime `2` from Round 18c's doubly-partial two-cycle dumbbell does **not** force `d_e ≥ 2`:
over **every** `[Field K] [CharZero K]` containing a primitive 15th root of unity `ζ`,
`coupledDumbbellPrem ![3, 5]` on `dumbbellInc 13 13` admits an explicit separating twin `(T₀, T₁)` with:
- **bridge width `Fintype.card (Dom none) = 1`** (`d_e = 1`),
- **lobe width `Fintype.card (Dom (some x)) = 3`** (`d = 3`) on every cycle edge of both 13-cycles,
- **ZERO premise residuals** across ALL premises `S ∈ coupledDumbbellPrem ![3, 5]` (singleton hubs,
  complementary paths, non-crossing short arcs, and all 16 four-port doubly-partial crossing scopes),
- **exact nonzero target gap** `Z(T₀) - Z(T₁) = (1 - ζ⁵)(1 + ζ⁸ + ζ)² ≠ 0`! -/
theorem oddPrime35_coupledDumbbell_bridgeWidth_one {K : Type} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 15) :
    ∃ (Dom : DumbbellLeg (lobeLen primes35) (lobeLen primes35) → Type)
      (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
      Fintype.card (Dom none) = 1 ∧
      (∀ x : Fin (lobeLen primes35) ⊕ Fin (lobeLen primes35), Fintype.card (Dom (some x)) = 3) ∧
      ∃ (T₀ T₁ : ∀ e : DumbbellSite (lobeLen primes35) (lobeLen primes35),
          HNTensorK K Dom (dumbbellInc (lobeLen primes35) (lobeLen primes35) e)),
        (∀ S ∈ coupledDumbbellPrem primes35,
          evalSubTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₀ S
            (boundaryLegs (dumbbellInc (lobeLen primes35) (lobeLen primes35)) S) =
          evalSubTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₁ S
            (boundaryLegs (dumbbellInc (lobeLen primes35) (lobeLen primes35)) S)) ∧
        evalFullTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₀ ∅ emptyLegAssign -
          evalFullTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₁ ∅ emptyLegAssign =
            (1 - ζ ^ 5) * (1 + ζ ^ 8 + ζ) ^ 2 ∧
        evalFullTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₀ ∅ ≠
          evalFullTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₁ ∅ := by
  have hζ15 : ζ ^ 15 = 1 := hζ.pow_eq_one
  have hCheck := oddPrime35_monom_all_verified
  have hMain : Odd35WitnessGoal K ζ 13 (lobeLen_primes35 ▸ coupledDumbbellPrem primes35) := by
    let Dom : DumbbellLeg 13 13 → Type | none => Fin 1 | some _ => Fin 3
    let : ∀ l, Fintype (Dom l) := fun | none => inferInstance | some _ => inferInstance
    let : ∀ l, DecidableEq (Dom l) := fun | none => inferInstance | some _ => inferInstance
    let MBase i := monomToMat ζ (odd35BaseSites i)
    let MLeft i := monomToMat ζ (odd35LeftSites i)
    let MRight i := monomToMat ζ (odd35RightSites i)
    let inc13 := bridgeInc (0 : Fin 13) (0 : Fin 13) (cycleInc 13) (cycleInc 13)
    have hIncEq : inc13 = dumbbellInc 13 13 := bridgeInc_cycle_eq_dumbbellInc 13 13
    let mkDB (ML MR : Fin 13 → Matrix (Fin 3) (Fin 3) K) :
        ∀ e : DumbbellSite 13 13, HNTensorK K Dom (inc13 e) := fun
      | Sum.inl i, x => ML i (x ⟨some (Sum.inl (i + 1)), (mem_bridgeInc_inl ..).mpr ⟨i, rfl, by simp [cycleInc]⟩⟩)
                             (x ⟨some (Sum.inl i), (mem_bridgeInc_inl ..).mpr ⟨i, rfl, by simp [cycleInc]⟩⟩)
      | Sum.inr j, x => MR j (x ⟨some (Sum.inr (j + 1)), (mem_bridgeInc_inr ..).mpr ⟨j, rfl, by simp [cycleInc]⟩⟩)
                             (x ⟨some (Sum.inr j), (mem_bridgeInc_inr ..).mpr ⟨j, rfl, by simp [cycleInc]⟩⟩)
    let T0' := mkDB MBase MBase
    let T1' := mkDB MLeft MRight
    have hLS : ∀ ML MR t, leftSlice (0 : Fin 13) (0 : Fin 13) (cycleInc 13) (cycleInc 13) (mkDB ML MR) t = mkCycleT ML := fun _ _ _ => funext fun _ => funext fun _ => rfl
    have hRS : ∀ ML MR t, rightSlice (0 : Fin 13) (0 : Fin 13) (cycleInc 13) (cycleInc 13) (mkDB ML MR) t = mkCycleT MR := fun _ _ _ => funext fun _ => funext fun _ => rfl
    have hL0Arc : ∀ (S : Finset (DumbbellSite 13 13)) (u : Fin 13) (len : ℕ), 1 ≤ len → len < 13 →
        IsL0 (0 : Fin 13) S → leftPart S = cycleArcSet 13 u len →
        monomPath odd35LeftSites u len = monomPath odd35BaseSites u len →
        evalSubTNK inc13 T0' S (boundaryLegs inc13 S) = evalSubTNK inc13 T1' S (boundaryLegs inc13 S) := by
      intro S u len h1 hlt hIsL0 hLP hPath; funext x
      rw [evalSubTNK_bridge_L0 0 0 (cycleInc 13) (cycleInc 13) T0' S hIsL0 (mkCycleT MBase) (fun _ _ => rfl) x,
          evalSubTNK_bridge_L0 0 0 (cycleInc 13) (cycleInc 13) T1' S hIsL0 (mkCycleT MLeft) (fun _ _ => rfl) x]
      have hEv : ∀ (A : Finset (Fin 13)), A = cycleArcSet 13 u len → ∀ y,
          evalSubTNK (cycleInc 13) (mkCycleT MBase) A (boundaryLegs (cycleInc 13) A) y =
          evalSubTNK (cycleInc 13) (mkCycleT MLeft) A (boundaryLegs (cycleInc 13) A) y := by
        rintro _ rfl y
        rw [evalSubTNK_cycleArc (by omega) MBase u len h1 hlt y, evalSubTNK_cycleArc (by omega) MLeft u len h1 hlt y,
            ← monomToMat_monomPath hζ15 odd35BaseSites u len, ← monomToMat_monomPath hζ15 odd35LeftSites u len, hPath]
      exact hEv (leftPart S) hLP _
    have hR0Arc : ∀ (S : Finset (DumbbellSite 13 13)) (u : Fin 13) (len : ℕ), 1 ≤ len → len < 13 →
        IsR0 (0 : Fin 13) S → rightPart S = cycleArcSet 13 u len →
        monomPath odd35RightSites u len = monomPath odd35BaseSites u len →
        evalSubTNK inc13 T0' S (boundaryLegs inc13 S) = evalSubTNK inc13 T1' S (boundaryLegs inc13 S) := by
      intro S u len h1 hlt hIsR0 hRP hPath; funext x
      rw [evalSubTNK_bridge_R0 0 0 (cycleInc 13) (cycleInc 13) T0' S hIsR0 (mkCycleT MBase) (fun _ _ => rfl) x,
          evalSubTNK_bridge_R0 0 0 (cycleInc 13) (cycleInc 13) T1' S hIsR0 (mkCycleT MRight) (fun _ _ => rfl) x]
      have hEv : ∀ (A : Finset (Fin 13)), A = cycleArcSet 13 u len → ∀ y,
          evalSubTNK (cycleInc 13) (mkCycleT MBase) A (boundaryLegs (cycleInc 13) A) y =
          evalSubTNK (cycleInc 13) (mkCycleT MRight) A (boundaryLegs (cycleInc 13) A) y := by
        rintro _ rfl y
        rw [evalSubTNK_cycleArc (by omega) MBase u len h1 hlt y, evalSubTNK_cycleArc (by omega) MRight u len h1 hlt y,
            ← monomToMat_monomPath hζ15 odd35BaseSites u len, ← monomToMat_monomPath hζ15 odd35RightSites u len, hPath]
      exact hEv (rightPart S) hRP _
    have hCrossArc : ∀ (S : Finset (DumbbellSite 13 13)) (uL uR : Fin 13) (lenL lenR : ℕ),
        1 ≤ lenL → lenL < 13 → 1 ≤ lenR → lenR < 13 →
        IsCross (0 : Fin 13) (0 : Fin 13) S → leftPart S = cycleArcSet 13 uL lenL → rightPart S = cycleArcSet 13 uR lenR →
        Monom15.kronEq (monomPath odd35LeftSites uL lenL) (monomPath odd35RightSites uR lenR)
                       (monomPath odd35BaseSites uL lenL) (monomPath odd35BaseSites uR lenR) = true →
        evalSubTNK inc13 T0' S (boundaryLegs inc13 S) = evalSubTNK inc13 T1' S (boundaryLegs inc13 S) := by
      intro S uL uR lenL lenR hL1 hLlt hR1 hRlt hIsC hLP hRP hKron; funext x
      rw [evalSubTNK_bridge_cross 0 0 (cycleInc 13) (cycleInc 13) T0' S hIsC x,
          evalSubTNK_bridge_cross 0 0 (cycleInc 13) (cycleInc 13) T1' S hIsC x]
      change (∑ t : Fin 1, _) = (∑ t : Fin 1, _)
      rw [Fin.sum_univ_one, Fin.sum_univ_one, hLS, hRS, hLS, hRS]
      have hPair : ∀ (AL : Finset (Fin 13)), AL = cycleArcSet 13 uL lenL → ∀ (AR : Finset (Fin 13)), AR = cycleArcSet 13 uR lenR → ∀ yL yR,
          evalSubTNK (cycleInc 13) (mkCycleT MBase) AL (boundaryLegs (cycleInc 13) AL) yL *
          evalSubTNK (cycleInc 13) (mkCycleT MBase) AR (boundaryLegs (cycleInc 13) AR) yR =
          evalSubTNK (cycleInc 13) (mkCycleT MLeft) AL (boundaryLegs (cycleInc 13) AL) yL *
          evalSubTNK (cycleInc 13) (mkCycleT MRight) AR (boundaryLegs (cycleInc 13) AR) yR := by
        rintro _ rfl _ rfl yL yR
        rw [evalSubTNK_cycleArc (by omega) MBase uL lenL hL1 hLlt yL, evalSubTNK_cycleArc (by omega) MBase uR lenR hR1 hRlt yR,
            evalSubTNK_cycleArc (by omega) MLeft uL lenL hL1 hLlt yL, evalSubTNK_cycleArc (by omega) MRight uR lenR hR1 hRlt yR,
            ← monomToMat_monomPath hζ15 odd35BaseSites uL lenL, ← monomToMat_monomPath hζ15 odd35BaseSites uR lenR,
            ← monomToMat_monomPath hζ15 odd35LeftSites uL lenL, ← monomToMat_monomPath hζ15 odd35RightSites uR lenR]
        exact (monomToMat_kron_of_kronEq hζ15 hKron _ _ _ _).symm
      exact hPair (leftPart S) hLP (rightPart S) hRP _ _
    have hComp2 : ∀ i : Fin 13, 2 ≤ i.val ↔ i ∈ cycleArcSet 13 2 11 := fun i => by
      rw [cycleArcSet13_mem_iff 2 11 (by omega) i, Fin.val_sub]
      change 2 ≤ i.val ↔ (13 - 2 + i.val) % 13 < 11
      by_cases h2 : 2 ≤ i.val
      · rw [show (13 - 2 + i.val) % 13 = i.val - 2 by
          rw [show 13 - 2 + i.val = 13 + (i.val - 2) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]]; have := i.isLt; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have h0In2 : (0 : Fin 13) ∈ cycleArcSet 13 0 2 := by rw [cycleArcSet13_mem_iff 0 2 (by omega)]; decide
    have h0InG : ∀ g ∈ ([3, 4, 5, 7, 8, 9, 10, 11] : List (Fin 13)), (0 : Fin 13) ∈ cycleArcSet 13 (g + 1) 12 := fun g hg => by
      rw [cycleArcSet13_mem_iff (g + 1) 12 (by omega)]; revert g hg; decide
    have hAllPrem : ∀ S ∈ prem13,
        evalSubTNK inc13 T0' S (boundaryLegs inc13 S) = evalSubTNK inc13 T1' S (boundaryLegs inc13 S) := by
      intro S hS
      simp only [prem13, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, List.mem_toFinset] at hS
      rcases hS with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩)
      · exact evalSubTNK_congr_on_scope _ _ _ _ _ fun e he => by
          rw [Finset.mem_singleton.mp he]; funext _; dsimp only [T0', T1', mkDB, MBase, MLeft]; rw [hCheck.2.2.1.1]
      · exact evalSubTNK_congr_on_scope _ _ _ _ _ fun e he => by
          rw [Finset.mem_singleton.mp he]; funext _; dsimp only [T0', T1', mkDB, MBase, MRight]; rw [hCheck.2.2.1.2]
      · exact hL0Arc _ 2 11 (by omega) (by omega) ⟨by ext j; simp [lobeCompPath, lobeSide], by simp [lobeCompPath, lobeSide]⟩
          (by ext i; simpa [lobeCompPath, lobeSide] using hComp2 i) hCheck.2.2.2.1.1
      · exact hR0Arc _ 2 11 (by omega) (by omega) ⟨by ext i; simp [lobeCompPath, lobeSide], by simp [lobeCompPath, lobeSide]⟩
          (by ext i; simpa [lobeCompPath, lobeSide] using hComp2 i) hCheck.2.2.2.1.2
      · exact hL0Arc _ 3 3 (by omega) (by omega) ⟨rightPart_mkBridgeScope _ _, by rw [leftPart_mkBridgeScope, cycleArcSet13_mem_iff 3 3 (by omega)]; decide⟩
          (leftPart_mkBridgeScope _ _) hCheck.2.2.2.2.1.1
      · exact hL0Arc _ 7 5 (by omega) (by omega) ⟨rightPart_mkBridgeScope _ _, by rw [leftPart_mkBridgeScope, cycleArcSet13_mem_iff 7 5 (by omega)]; decide⟩
          (leftPart_mkBridgeScope _ _) hCheck.2.2.2.2.1.2.2.1
      · exact hR0Arc _ 3 3 (by omega) (by omega) ⟨leftPart_mkBridgeScope _ _, by rw [rightPart_mkBridgeScope, cycleArcSet13_mem_iff 3 3 (by omega)]; decide⟩
          (rightPart_mkBridgeScope _ _) hCheck.2.2.2.2.1.2.1
      · exact hR0Arc _ 7 5 (by omega) (by omega) ⟨leftPart_mkBridgeScope _ _, by rw [rightPart_mkBridgeScope, cycleArcSet13_mem_iff 7 5 (by omega)]; decide⟩
          (rightPart_mkBridgeScope _ _) hCheck.2.2.2.2.1.2.2.2
      · exact hCrossArc _ (g + 1) 0 12 2 (by omega) (by omega) (by omega) (by omega)
          ⟨by rw [leftPart_mkBridgeScope]; exact h0InG g hg, by rw [rightPart_mkBridgeScope]; exact h0In2⟩
          (leftPart_mkBridgeScope _ _) (rightPart_mkBridgeScope _ _) (hCheck.2.2.2.2.2.1 g hg).1
      · exact hCrossArc _ 0 (g + 1) 2 12 (by omega) (by omega) (by omega) (by omega)
          ⟨by rw [leftPart_mkBridgeScope]; exact h0In2, by rw [rightPart_mkBridgeScope]; exact h0InG g hg⟩
          (leftPart_mkBridgeScope _ _) (rightPart_mkBridgeScope _ _) (hCheck.2.2.2.2.2.1 g hg).2
    have hTrU : (monomToMat ζ m35_u).trace = 1 + ζ ^ 8 + ζ := by
      simp [Matrix.trace, Fin.sum_univ_three, monomToMat, m35_u, Monom15.perm, Monom15.phase]
    have hTrV : (monomToMat ζ m35_v).trace = ζ ^ 5 * (1 + ζ ^ 8 + ζ) := by
      simp [Matrix.trace, Fin.sum_univ_three, monomToMat, m35_v, Monom15.perm, Monom15.phase]; ring
    have hZ0 : evalFullTNK inc13 T0' ∅ emptyLegAssign = (1 + ζ ^ 8 + ζ) ^ 2 := by
      rw [evalFullTNK_bridge_eq_sum]; change (∑ t : Fin 1, _) = _
      rw [Fin.sum_univ_one, hLS, hRS, evalFullTNK_cycle_eq_trace (by omega : 3 ≤ 13),
          ← monomToMat_monomPath hζ15 odd35BaseSites 0 13, hCheck.2.2.2.2.2.2.1, hTrU, sq]
    have hZ1 : evalFullTNK inc13 T1' ∅ emptyLegAssign = ζ ^ 5 * (1 + ζ ^ 8 + ζ) ^ 2 := by
      rw [evalFullTNK_bridge_eq_sum]; change (∑ t : Fin 1, _) = _
      rw [Fin.sum_univ_one, hLS, hRS, evalFullTNK_cycle_eq_trace (by omega : 3 ≤ 13),
          evalFullTNK_cycle_eq_trace (by omega : 3 ≤ 13), ← monomToMat_monomPath hζ15 odd35LeftSites 0 13,
          ← monomToMat_monomPath hζ15 odd35RightSites 0 13, hCheck.2.2.2.2.2.2.2.1, hCheck.2.2.2.2.2.2.2.2, hTrU, hTrV]; ring
    have hDiff : evalFullTNK inc13 T0' ∅ emptyLegAssign - evalFullTNK inc13 T1' ∅ emptyLegAssign = (1 - ζ ^ 5) * (1 + ζ ^ 8 + ζ) ^ 2 := by
      rw [hZ0, hZ1]; ring
    have hNe : evalFullTNK inc13 T0' ∅ ≠ evalFullTNK inc13 T1' ∅ := fun hEq =>
      (oddPrime35_gap_nonzero_of_primRoot hζ).2 <| by rw [← hDiff, congrFun hEq emptyLegAssign, sub_self]
    refine ⟨Dom, inferInstance, inferInstance, Fintype.card_fin 1, fun _ => Fintype.card_fin 3,
      hIncEq ▸ T0', hIncEq ▸ T1', ?_, ?_, ?_⟩
    · intro S hS; have hRes := hAllPrem S (coupledDumbbellPrem_primes35_sub_prem13 S hS)
      revert hRes; generalize dumbbellInc 13 13 = incD at *; cases hIncEq; exact id
    · revert hDiff; generalize dumbbellInc 13 13 = incD at *; cases hIncEq; exact id
    · revert hNe; generalize dumbbellInc 13 13 = incD at *; cases hIncEq; exact id
  have hTransport : ∀ (n : ℕ) [NeZero n] (hn : n = 13) (P : Finset (Finset (DumbbellSite n n))),
      Odd35WitnessGoal K ζ 13 (hn ▸ P) → Odd35WitnessGoal K ζ n P := by rintro _ _ rfl P h; exact h
  exact hTransport (lobeLen primes35) lobeLen_primes35 (coupledDumbbellPrem primes35) hMain

/-- Corollary over every algebraically closed characteristic-zero field `K` (e.g. `AlgebraicClosure ℚ`, `ℂ`). -/
theorem oddPrime35_coupledDumbbell_bridgeWidth_one_algClosed
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ (Dom : DumbbellLeg (lobeLen primes35) (lobeLen primes35) → Type)
      (_ : ∀ l, Fintype (Dom l)) (_ : ∀ l, DecidableEq (Dom l)),
      Fintype.card (Dom none) = 1 ∧
      (∀ x : Fin (lobeLen primes35) ⊕ Fin (lobeLen primes35), Fintype.card (Dom (some x)) = 3) ∧
      ∃ (T₀ T₁ : ∀ e : DumbbellSite (lobeLen primes35) (lobeLen primes35),
          HNTensorK K Dom (dumbbellInc (lobeLen primes35) (lobeLen primes35) e)),
        (∀ S ∈ coupledDumbbellPrem primes35,
          evalSubTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₀ S
            (boundaryLegs (dumbbellInc (lobeLen primes35) (lobeLen primes35)) S) =
          evalSubTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₁ S
            (boundaryLegs (dumbbellInc (lobeLen primes35) (lobeLen primes35)) S)) ∧
        evalFullTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₀ ∅ ≠
          evalFullTNK (dumbbellInc (lobeLen primes35) (lobeLen primes35)) T₁ ∅ := by
  have : NeZero (15 : ℕ) := ⟨by decide⟩
  have : NeZero ((15 : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr (by decide)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 15
  obtain ⟨Dom, _, _, h1, h3, T₀, T₁, hPrem, _, hNe⟩ := oddPrime35_coupledDumbbell_bridgeWidth_one hζ
  exact ⟨Dom, inferInstance, inferInstance, h1, h3, T₀, T₁, hPrem, hNe⟩

/-- Non-entailment corollary: `coupledDumbbellPrem ![3, 5]` is NOT entailed over any
characteristic-zero field containing a primitive 15th root of unity (and in particular over
`AlgebraicClosure ℚ`). -/
theorem oddPrime35_not_hyperTNEntailsK {K : Type} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 15) :
    ¬ HyperTNEntailsK K (dumbbellInc (lobeLen primes35) (lobeLen primes35))
        ((coupledDumbbellPrem primes35).image fun S =>
          (S, boundaryLegs (dumbbellInc (lobeLen primes35) (lobeLen primes35)) S)) := by
  intro hEnt
  obtain ⟨Dom, _, _, _, _, T₀, T₁, hPrem, _, hNe⟩ := oddPrime35_coupledDumbbell_bridgeWidth_one hζ
  apply hNe
  apply hEnt Dom T₀ T₁
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨S, hS, rfl⟩
  exact hPrem S hS

end OddPrime35Witness

end DoubleStarFreeBridgeCompression
end R19
end Causality

