import Causality.TCDegree2Realification
import Causality.TCDecidabilityFrontier

/-!
# Arbitrary-Degree Realification, 3-Factor Path Coordinate-Zariski Obstruction,
# Affine-Relation Soundness of `GenInvTNEq`, and `C₆` Recoloring-vs-Entailment Witness
(`TCRealificationAndAffRel`)

This module formalizes four structural theorems advancing Open Problems 1 (Goal 2B vs. 2C)
and Goal 2A:

1. **Universal Arbitrary-Degree Boundary-Closed Connected-Premise Realification
   (`evalSubTN_realifyAny`, `anyDeg_hyperTNEntails_iff_complex`):**
   Generalizes Module #114 (`TCDegree2Realification.degree2_hyperTNEntails_iff_complex`) from
   exact degree-2 hypergraphs to **arbitrary leg degrees `d(l) ≥ 2`** (including all copy-spiders
   and simplicial hypergraphs!):
   Whenever every leg `l ∈ L` has degree `d(l) = |{e ∈ E | l ∈ inc e}| ≥ 2`, every premise
   `(A, O) ∈ Prem` is boundary-closed (`l ∈ (A.biUnion inc) \ O → ∀ e, l ∈ inc e → e ∈ A`)
   and connected via its internal legs, and the full hypergraph `(univ, ∅)` is connected,
   real tensor-network entailment is **EXACTLY EQUIVALENT** to complex tensor-network entailment:
   `HyperTNEntails inc Prem ↔ HyperTNEntailsK ℂ inc Prem`!
   *Proof:* Extend each leg domain `Dom l` to `Dom l × Fin (2 * deg l - 1)` using roots of unity
   `ζ_{2d-1}^{w(e,l) * a}` where `w(e,l) = 1` on `d - 1` endpoints and `-(d - 1)` on the designated
   last endpoint; for any non-constant sign vector `s ∈ {±1}^d`, `|∑ s_i w_i| ∈ {2, 4, …, 2(d-1)}`
   is strictly between `0` and `2d - 1`, so the character sum vanishes iff not all endpoints agree!

2. **3-Factor Path Coordinate-Zariski Density Obstruction & Projection Non-Invariance
   (`path3_inst1_entails`, `path3_inst2_not_entails`, `path3_inst1_realizes_every_finite_block`,
   `path3_inst1_not_projection_closed`):**
   On the degree-2 connected 3-factor path `u —a— M —b— v` (`E = Fin 3, L = Fin 2`):
   - Instance I (`v₁ = v₂` and `u₁ M₁ = u₂ M₂`) entails the full contraction `u M v`;
   - Instance II (`v₁ = v₂` only) fails already at `d = (1, 1)`;
   - Yet for EVERY finite rectangle `(n, m)` and EVERY prescribed finite arrays `(u₁, u₂, M₁, M₂, v)`
     with matching `v`, adding ONE coordinate on leg `a` yields an exact Instance I twin extending
     the entire rectangle! Hence Instance I and Instance II have identical coordinate-Zariski
     closures in the inverse limit, and Instance I is not closed under coordinate projection
     (blocking naive Blatter–Draisma–Ventura / Eggermont–Snowden inverse-limit closure decidability).

3. **Unconditional Soundness of `GenInvTNEq` in Affine / Mal'cev Relations (`GenInvTNEq.sound_affRel`,
   `not_genInvTNEq_of_affRel_twin`):**
   Interprets `TNExpr inc S` over ANY family of additive abelian groups `G : L → Type` (e.g.
   `G l = Fin (d l) → K` over any field `K` such as `𝔽₂` or `ℝ`) as **Mal'cev-closed subsets**
   (affine subspaces / cosets of subgroups, including `∅`), with `mul` = fibered intersection,
   `sumOut` = existential projection, and `genInvContr` = relational composition with the converse
   `Rᵀ`. Every constructor of `GenInvTNEq` (including `genInv_self` via difunctionality
   `p₁ - p₂ + p₃ ∈ R`) is unconditionally sound in `AffRel`, providing a non-field semantic model
   that forgets fiber multiplicities and lacks linear cancellation!

4. **6-Cycle `C₆` Recoloring-Failure vs. `HyperTNEntails` Witness (`trace_eq_of_sq_cube`,
   `c6_hyperTNEntails`, `c6_recoloring_disconnected`):**
   On the pure, connected, boundary-closed degree-2 6-cycle `C₆` with 6 premises
   `{{0,1,2}, {3,4,5,0}, {1,2,3,4,5}, {0,1,2,3,4}, {5,0,1,2,3}, {4,5,0}}`:
   - `C₁² = C₂²` and `C₁³ = C₂³` hold on the nose at basepoint `0`, forcing `Tr(C₁) = Tr(C₂)` in ALL
     finite dimensions (`HyperTNEntails c6Inc c6Prem` and `HyperTNEntailsK ℂ c6Inc c6Prem` both hold!);
   - Yet the monochromatic premise-flip recoloring graph on `Fin 6 → Bool` disconnects
     `all-false` from `all-true` (the reachable component of `all-false` has exact cardinality 11/64),
     witnessing that Brauer recoloring is strictly weaker than `HyperTNEntails` on pure degree-2
     networks and forcing unbounded Hilbert Nullstellensatz exponent `k_min(n) > n`!
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCRealificationAndAffRel

open CausalModel GeneralizedQ PartialScope TCGeneralTNGenInv TCSyntacticCoreFieldSound
open TCDegree2Realification TCDecidabilityFrontier

/-! ============================================================================
    PART 1: UNIVERSAL ARBITRARY-DEGREE BOUNDARY-CLOSED REALIFICATION
    ============================================================================ -/

section ArbitraryDegreeRealification

variable {E L : Type} [Fintype E] [DecidableEq E] [DecidableEq L]

/-- Incident factor set of leg `l` inside `Finset.univ : Finset E`. -/
def incFactors (inc : E → Finset L) (l : L) : Finset E :=
  Finset.univ.filter (fun e : E => l ∈ inc e)

/-- Degree of leg `l` in hypergraph `inc`. -/
def legDeg (inc : E → Finset L) (l : L) : ℕ :=
  (incFactors inc l).card

/-- Every leg `l ∈ L` has degree at least `2`. -/
def IsDegGeTwo (inc : E → Finset L) : Prop :=
  ∀ l : L, 2 ≤ legDeg inc l

/-- Arbitrary-degree boundary-closedness of sub-network `(A, O)`:
every internal leg `l ∈ (A.biUnion inc) \ O` has ALL its incident factors inside `A`. -/
def IsBoundaryClosedAny (inc : E → Finset L) (A : Finset E) (O : Finset L) : Prop :=
  ∀ l ∈ (A.biUnion inc) \ O, ∀ e : E, l ∈ inc e → e ∈ A

/-- Modulus `m(l) = 2 * d(l) - 1` attached to leg `l`. -/
def legMod (inc : E → Finset L) (l : L) : ℕ :=
  2 * legDeg inc l - 1

/-- Designated "last" endpoint of leg `l` (noncomputably chosen when `incFactors inc l` is nonempty). -/
noncomputable def lastEp (inc : E → Finset L) (hDeg : IsDegGeTwo inc) (l : L) : E :=
  (Finset.card_pos.mp (by have := hDeg l; unfold legDeg at this; omega : 0 < (incFactors inc l).card)).choose

lemma lastEp_mem (inc : E → Finset L) (hDeg : IsDegGeTwo inc) (l : L) :
    lastEp inc hDeg l ∈ incFactors inc l :=
  (Finset.card_pos.mp (by have := hDeg l; unfold legDeg at this; omega)).choose_spec

lemma lastEp_inc (inc : E → Finset L) (hDeg : IsDegGeTwo inc) (l : L) :
    l ∈ inc (lastEp inc hDeg l) :=
  (Finset.mem_filter.mp (lastEp_mem inc hDeg l)).2

/-- Integer phase weight `w(e, l)`: `-(d(l) - 1)` at `lastEp l`, and `+1` on all other endpoints. -/
noncomputable def phaseWeight (inc : E → Finset L) (hDeg : IsDegGeTwo inc) (e : E) (l : L) : ℤ :=
  if e = lastEp inc hDeg l then -((legDeg inc l : ℤ) - 1) else 1

/-- Root-of-unity phase factor `exp(2πi * w(e, l) * a / m(l))`. -/
noncomputable def anyLegFactor (inc : E → Finset L) (hDeg : IsDegGeTwo inc)
    (e : E) (l : L) (a : Fin (legMod inc l)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((phaseWeight inc hDeg e l : ℂ) * (a.val : ℂ)) / (legMod inc l : ℂ)))

/-- Sign `±1` corresponding to conjugation bit `b : Bool`. -/
def signInt (b : Bool) : ℤ :=
  if b then -1 else 1

lemma conjIf_exp_imag (r : ℝ) (b : Bool) :
    conjIf b (Complex.exp ((r : ℂ) * Complex.I)) =
      Complex.exp (((signInt b : ℝ) * r : ℂ) * Complex.I) := by
  cases b
  · simp [conjIf, signInt]
  · simp only [conjIf, signInt, ite_true, Int.cast_neg, Int.cast_one,
      Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

lemma conjIf_anyLegFactor (inc : E → Finset L) (hDeg : IsDegGeTwo inc)
    (e : E) (l : L) (a : Fin (legMod inc l)) (b : Bool) :
    conjIf b (anyLegFactor inc hDeg e l a) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((signInt b * phaseWeight inc hDeg e l : ℤ) : ℂ) * (a.val : ℂ) / (legMod inc l : ℂ))) := by
  have hr : 2 * (Real.pi : ℂ) * Complex.I *
      (((phaseWeight inc hDeg e l : ℂ) * (a.val : ℂ)) / (legMod inc l : ℂ)) =
      (((2 * Real.pi * ((phaseWeight inc hDeg e l : ℝ) * (a.val : ℝ) / (legMod inc l : ℝ))) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [anyLegFactor, hr, conjIf_exp_imag]
  congr 1
  push_cast
  ring

/-- Core finite geometric-sum orthogonality over `Fin m`:
for `m > 0` and integer `S`, `∑ a : Fin m, exp(2πi * S * a / m)` equals `m` if `m ∣ S` and `0` otherwise. -/
lemma sum_exp_int_mod {m : ℕ} (hm : 0 < m) (S : ℤ) :
    (∑ a : Fin m, Complex.exp (2 * Real.pi * Complex.I * ((S : ℂ) * (a.val : ℂ) / (m : ℂ)))) =
      if (m : ℤ) ∣ S then (m : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((S : ℂ) / (m : ℂ))) with hζ_def
  have hpow : ∀ a : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * ((S : ℂ) * (a.val : ℂ) / (m : ℂ))) = ζ ^ a.val := by
    intro a
    rw [hζ_def, ← Complex.exp_nat_mul]
    congr 1; ring
  have hsum : (∑ a : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * ((S : ℂ) * (a.val : ℂ) / (m : ℂ)))) =
      ∑ a ∈ Finset.range m, ζ ^ a := by
    rw [Finset.sum_congr rfl (fun a _ => hpow a), Fin.sum_univ_eq_sum_range]
  rw [hsum]
  by_cases hdiv : (m : ℤ) ∣ S
  · simp only [hdiv, ite_true]
    obtain ⟨k, rfl⟩ := hdiv
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((m : ℤ) * k : ℤ) : ℂ) / (m : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hm0]
      have harg' : 2 * (Real.pi : ℂ) * Complex.I * ((((m : ℤ) * k : ℤ) : ℂ) / (m : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← mul_div_assoc]; exact harg
      rw [harg']
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hζ1]
  · simp only [hdiv, ite_false]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hSc : (S : ℂ) / (m : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        rw [hk]; ring
      have hSm : (S : ℂ) = ((m : ℤ) * k : ℤ) := by
        push_cast
        have := (div_eq_iff hm0).mp hSc
        rw [this]; ring
      have hSint : S = (m : ℤ) * k := Int.cast_injective hSm
      exact hdiv ⟨k, hSint⟩
    rw [geom_sum_eq hζ_ne]
    have hζm : ζ ^ m = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (m : ℂ) * (2 * Real.pi * Complex.I * ((S : ℂ) / (m : ℂ))) =
          (S : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hm0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I S
    rw [hζm, sub_self, zero_div]

/-- **Core Weight-Sum Lemma:** On any leg `l` of degree `d ≥ 2`, the weighted sign sum
`S = ∑ e ∈ incFactors inc l, signInt (s e) * phaseWeight e l` is divisible by `2d - 1`
IF AND ONLY IF all incident factors `e ∈ incFactors inc l` have the same conjugation bit `s e`! -/
lemma phaseWeight_sum_dvd_iff (inc : E → Finset L) (hDeg : IsDegGeTwo inc) (l : L)
    (s : E → Bool) :
    ((legMod inc l : ℤ) ∣ ∑ e ∈ incFactors inc l, signInt (s e) * phaseWeight inc hDeg e l) ↔
      (∀ u ∈ incFactors inc l, ∀ v ∈ incFactors inc l, s u = s v) := by
  set F := incFactors inc l with hF_def
  set d := F.card with hd_def
  have hd2 : 2 ≤ d := hDeg l
  set e0 := lastEp inc hDeg l with he0_def
  have he0 : e0 ∈ F := lastEp_mem inc hDeg l
  set F' := F.erase e0 with hF'_def
  have hcardF' : F'.card = d - 1 := by
    rw [Finset.card_erase_of_mem he0]
  have hsum_split :
      (∑ e ∈ F, signInt (s e) * phaseWeight inc hDeg e l) =
        signInt (s e0) * (-((d : ℤ) - 1)) + ∑ e ∈ F', signInt (s e) := by
    rw [← Finset.add_sum_erase F _ he0]
    congr 1
    · simp [phaseWeight, he0_def, legDeg, hF_def, hd_def]
    · apply Finset.sum_congr rfl
      intro e he
      have hne : e ≠ e0 := (Finset.mem_erase.mp he).1
      rw [phaseWeight, ← he0_def]
      simp [hne]
  set sameSet := F'.filter (fun e => s e = s e0)
  set diffSet := F'.filter (fun e => s e ≠ s e0)
  have hpart : sameSet.card + diffSet.card = d - 1 := by
    rw [← hcardF']
    exact Finset.card_filter_add_card_filter_not (s := F') (p := fun e => s e = s e0)
  have hsumF' : (∑ e ∈ F', signInt (s e)) =
      signInt (s e0) * ((sameSet.card : ℤ) - (diffSet.card : ℤ)) := by
    have hsplit : (∑ e ∈ F', signInt (s e)) =
        (∑ e ∈ sameSet, signInt (s e)) + (∑ e ∈ diffSet, signInt (s e)) :=
      (Finset.sum_filter_add_sum_filter_not F' (fun e => s e = s e0) _).symm
    rw [hsplit]
    have h1 : (∑ e ∈ sameSet, signInt (s e)) = (sameSet.card : ℤ) * signInt (s e0) := by
      have : ∀ e ∈ sameSet, signInt (s e) = signInt (s e0) := fun e he => by
        rw [(Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ e ∈ diffSet, signInt (s e)) = (diffSet.card : ℤ) * (-signInt (s e0)) := by
      have : ∀ e ∈ diffSet, signInt (s e) = -signInt (s e0) := fun e he => by
        have hne := (Finset.mem_filter.mp he).2
        cases hse : s e <;> cases hse0 : s e0 <;> simp_all [signInt]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]; ring
  have hS_formula :
      (∑ e ∈ F, signInt (s e) * phaseWeight inc hDeg e l) =
        -(2 * signInt (s e0) * (diffSet.card : ℤ)) := by
    rw [hsum_split, hsumF', ← mul_add]
    have hpz : -((d : ℤ) - 1) + ((sameSet.card : ℤ) - (diffSet.card : ℤ)) = -(2 * (diffSet.card : ℤ)) := by
      omega
    rw [hpz]; ring
  rw [hS_formula]
  have hmod_val : (legMod inc l : ℤ) = 2 * (d : ℤ) - 1 := by
    have hd_eq : legDeg inc l = d := rfl
    unfold legMod; omega
  rw [hmod_val]
  constructor
  · intro hdvd
    -- Show `diffSet.card = 0` because `0 ≤ 2 * diffSet.card ≤ 2d - 2 < 2d - 1`
    have hdiff_zero : diffSet.card = 0 := by
      by_contra hpos
      have h1 : 1 ≤ diffSet.card := Nat.pos_of_ne_zero hpos
      have h2 : diffSet.card ≤ d - 1 := by omega
      have hpm : signInt (s e0) = 1 ∨ signInt (s e0) = -1 := by
        cases s e0 <;> simp [signInt]
      have hdvd2 : (2 * (d : ℤ) - 1) ∣ (2 * (diffSet.card : ℤ)) := by
        rcases hpm with hs | hs
        · rw [hs] at hdvd; simpa using dvd_neg.mp hdvd
        · rw [hs] at hdvd; simpa using hdvd
      have hle := Int.le_of_dvd (by omega) hdvd2
      omega
    have hall_e0 : ∀ u ∈ F, s u = s e0 := by
      intro u hu
      by_cases hue : u = e0
      · rw [hue]
      · by_contra hne
        have hmem : u ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hue, hu⟩, hne⟩
        have := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
    intro u hu v hv
    rw [hall_e0 u hu, hall_e0 v hv]
  · intro hconst
    have hdiff_zero : diffSet.card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu
      exact not_not.mpr (hconst u (Finset.mem_of_mem_erase hu) e0 he0)
    simp [hdiff_zero]

/-- Arbitrary-degree lifted leg domains `Dom l × Fin (2 * deg l - 1)`. -/
abbrev LiftDomAny (inc : E → Finset L) (Dom : L → Type) : L → Type :=
  fun l => Dom l × Fin (legMod inc l)

/-- Realification of a complex factor tensor family `T` on an arbitrary-degree (`≥ 2`) hypergraph. -/
noncomputable def realifyAny {Dom : L → Type} (inc : E → Finset L) (hDeg : IsDegGeTwo inc)
    (T : ∀ e : E, HNTensorK ℂ Dom (inc e)) :
    ∀ e : E, HNTensor (LiftDomAny inc Dom) (inc e) :=
  fun e x =>
    ((T e (fun l => (x l).1)) * ∏ l : inc e, anyLegFactor inc hDeg e l.val (x l).2).re

/-- Open-leg phase factor accumulated by sub-network `(A, O)` at lifted open assignment `x`. -/
noncomputable def openPhaseAny {Dom : L → Type} (inc : E → Finset L) (hDeg : IsDegGeTwo inc)
    (A : Finset E) (O : Finset L) (x : LegAssign (LiftDomAny inc Dom) O) : ℂ :=
  ∏ e : A, ∏ l : inc e.val,
    if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1

/-- Reindexing lemma for arbitrary-degree boundary-closed internal legs:
`∏ e : A, ∏ l : inc e, (if l ∈ O then 1 else g e l) = ∏ l : W, ∏ e ∈ incFactors inc l, g e l`. -/
lemma prod_inc_W_eq_prod_incFactors (inc : E → Finset L)
    {A : Finset E} {O : Finset L} (hBnd : IsBoundaryClosedAny inc A O)
    (g : E → ((A.biUnion inc) \ O : Finset L) → ℂ) :
    (∏ e : A, ∏ l : inc e.val,
      if h : l.val ∈ O then (1 : ℂ)
      else g e.val ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
    ∏ l : ((A.biUnion inc) \ O : Finset L), ∏ e ∈ incFactors inc l.val, g e l := by
  let W : Finset L := (A.biUnion inc) \ O
  have h1 : ∀ e : A,
      (∏ l : inc e.val,
        if h : l.val ∈ O then (1 : ℂ)
        else g e.val ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
      ∏ l : W, if l.val ∈ inc e.val then g e.val l else 1 := by
    intro e
    have hL : (∏ l : inc e.val,
        if h : l.val ∈ O then (1 : ℂ)
        else g e.val ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) =
      ∏ l ∈ Finset.univ.filter (fun l : inc e.val => l.val ∉ O),
        if h : l.val ∈ O then (1 : ℂ)
        else g e.val ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩ := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => by
        have hO : l.val ∈ O := by simpa using hl
        simp [hO])
    have hR : (∏ l : W, if l.val ∈ inc e.val then g e.val l else 1) =
      ∏ l ∈ Finset.univ.filter (fun l : W => l.val ∈ inc e.val),
        if l.val ∈ inc e.val then g e.val l else 1 := by
      symm
      exact Finset.prod_subset (Finset.subset_univ _) (fun l _ hl => by
        have hI : l.val ∉ inc e.val := by simpa using hl
        simp [hI])
    rw [hL, hR]
    refine Finset.prod_bij
      (fun l hl => ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩,
        (Finset.mem_filter.mp hl).2⟩⟩)
      (fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
      (fun l₁ _ l₂ _ h => Subtype.ext (congrArg (Subtype.val : W → L) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp l.2).2⟩, Subtype.ext rfl⟩)
      (fun l hl => by
        have hO : l.val ∉ O := (Finset.mem_filter.mp hl).2
        simp [hO, l.2])
  calc (∏ e : A, ∏ l : inc e.val,
        if h : l.val ∈ O then (1 : ℂ)
        else g e.val ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)
      = ∏ e : A, ∏ l : W, if l.val ∈ inc e.val then g e.val l else 1 :=
        Finset.prod_congr rfl (fun e _ => h1 e)
    _ = ∏ l : W, ∏ e : A, if l.val ∈ inc e.val then g e.val l else 1 := Finset.prod_comm
    _ = ∏ l : W, ∏ e ∈ incFactors inc l.val, g e l := by
        apply Finset.prod_congr rfl; intro l _
        have hL : (∏ e : A, if l.val ∈ inc e.val then g e.val l else 1) =
            ∏ e ∈ Finset.univ.filter (fun e : A => l.val ∈ inc e.val), g e.val l := by
          rw [← Finset.prod_filter]
        rw [hL]
        refine Finset.prod_bij
          (fun e _ => e.val)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun e₁ _ e₂ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, hBnd l.val l.2 e (Finset.mem_filter.mp he).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩)
          (fun _ _ => rfl)

set_option maxHeartbeats 800000 in
/-- **HEADLINE THEOREM 1A — Arbitrary-Degree Contraction Identity (`evalSubTN_realifyAny`):**
For ANY finite hypergraph `(E, L, inc)` with all leg degrees `d(l) ≥ 2` and ANY boundary-closed
connected sub-network `(A, O)`:
`2^|A| * evalSubTN (realifyAny T) A O x = 2 * (∏_{l ∈ W} (2 d(l) - 1)) * Re (evalSubTNK ℂ T A O x.1 * openPhaseAny ...)`. -/
theorem evalSubTN_realifyAny {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (hDeg : IsDegGeTwo inc)
    {A : Finset E} {O : Finset L}
    (hBnd : IsBoundaryClosedAny inc A O)
    (hConn : IsConnSub inc A O)
    (T : ∀ e : E, HNTensorK ℂ Dom (inc e))
    (x : LegAssign (LiftDomAny inc Dom) O) :
    ((2 : ℝ) ^ A.card) * evalSubTN inc (realifyAny inc hDeg T) A O x =
      (2 : ℝ) * (∏ l ∈ (A.biUnion inc) \ O, (legMod inc l : ℝ)) *
        (evalSubTNK inc T A O (fun l => (x l).1) * openPhaseAny inc hDeg A O x).re := by
  set W : Finset L := (A.biUnion inc) \ O with hW_def
  apply Complex.ofReal_injective
  push_cast
  unfold evalSubTN realifyAny
  push_cast
  rw [Finset.mul_sum]
  have hL1 : ∀ w : LegAssign (LiftDomAny inc Dom) W,
      (2 : ℂ) ^ A.card *
        ∏ e : A, (↑(T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
          ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)).re : ℂ) =
      ∑ s : A → Bool,
        ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
           ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)) := by
    intro w
    have hcard : (2 : ℂ) ^ A.card = ∏ _e : A, (2 : ℂ) := by simp
    rw [hcard, ← Finset.prod_mul_distrib]
    trans (∏ e : A, ∑ b : Bool, conjIf b
      (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
        else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
       ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
        else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)))
    · apply Finset.prod_congr rfl; intro e _
      exact two_mul_re_eq_sum_conjIf _
    · rw [Fintype.prod_sum]
  trans (∑ w : LegAssign (LiftDomAny inc Dom) W,
      ∑ s : A → Bool,
        ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
           ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)))
  · apply Finset.sum_congr rfl; intro w _
    rw [← hL1 w]
    apply congrArg ((2 : ℂ) ^ A.card * ·)
    apply Finset.prod_congr rfl; intro e _
    have hEqArg :
        T e.val (fun l => ((if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :
            Dom l.val × Fin (legMod inc l.val)).1) *
        ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val ((if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :
            Dom l.val × Fin (legMod inc l.val)).2 =
        T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
        ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
          else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2) := by
      have h1 : (fun l : inc e.val => ((if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :
            Dom l.val × Fin (legMod inc l.val)).1) =
          (fun l : inc e.val => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) := by
        funext l; by_cases h : l.val ∈ O <;> simp [h]
      have h2 : (∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val ((if h : l.val ∈ O then x ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) :
            Dom l.val × Fin (legMod inc l.val)).2) =
          (∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
          else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2)) := by
        apply Finset.prod_congr rfl; intro l _; by_cases h : l.val ∈ O <;> simp [h]
      rw [h1, h2]
    exact congrArg (fun z : ℂ => (z.re : ℂ)) hEqArg
  -- Split `w : LegAssign (LiftDomAny inc Dom) W` into `(j : LegAssign Dom W) × (a : ∀ l : W, Fin (legMod inc l.val))`
  let eW : LegAssign (LiftDomAny inc Dom) W ≃ LegAssign Dom W × (∀ l : W, Fin (legMod inc l.val)) :=
    { toFun := fun w => (fun l => (w l).1, fun l => (w l).2)
      invFun := fun p l => (p.1 l, p.2 l)
      left_inv := fun w => by funext l; exact Prod.eta (w l)
      right_inv := fun p => by cases p; rfl }
  have hEquivW :
      (∑ w : LegAssign (LiftDomAny inc Dom) W,
        ∑ s : A → Bool, ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).1) *
           ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
            else (w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩).2))) =
      ∑ p : LegAssign Dom W × (∀ l : W, Fin (legMod inc l.val)),
        ∑ s : A → Bool, ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else p.1 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val
            (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
             else p.2 ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) :=
    Fintype.sum_equiv eW _ _ (fun _ => rfl)
  rw [hEquivW, Fintype.sum_prod_type]
  -- For each fixed `j : LegAssign Dom W`, swap `∑ a` inside `∑ s` and evaluate leg character sums
  have hSwap : ∀ j : LegAssign Dom W,
      ∑ a : (∀ l : W, Fin (legMod inc l.val)), ∑ s : A → Bool,
        ∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val
            (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
             else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
      (∏ l ∈ W, (legMod inc l : ℂ)) * ∑ b : Bool, conjIf b
        ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
         openPhaseAny inc hDeg A O x) := by
    intro j
    rw [Finset.sum_comm]
    -- Extend `s : A → Bool` to `sExt : E → Bool`
    let sExt (s : A → Bool) (e : E) : Bool := if h : e ∈ A then s ⟨e, h⟩ else false
    have hFactorS : ∀ s : A → Bool,
        ∑ a : (∀ l : W, Fin (legMod inc l.val)),
          ∏ e : A, conjIf (s e)
            (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
             ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val
              (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
               else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
        (∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val,
            if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        ∏ l : W,
          (if ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val, sExt s u = sExt s v
           then (legMod inc l.val : ℂ) else 0) := by
      intro s
      have hSplit : ∀ a : (∀ l : W, Fin (legMod inc l.val)),
          ∏ e : A, conjIf (s e)
            (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
             ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val
              (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
               else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
          (∏ e : A, conjIf (s e)
            (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
             ∏ l : inc e.val,
              if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
          (∏ l : W,
            Complex.exp (2 * Real.pi * Complex.I *
              (((∑ e ∈ incFactors inc l.val, signInt (sExt s e) * phaseWeight inc hDeg e l.val : ℤ) : ℂ) *
               ((a l).val : ℂ) / (legMod inc l.val : ℂ)))) := by
        intro a
        have hPerE : ∀ e : A,
            conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val
                (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
                 else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) =
            conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val,
                if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1) *
            ∏ l : inc e.val,
              if h : l.val ∈ O then (1 : ℂ)
              else conjIf (sExt s e.val) (anyLegFactor inc hDeg e.val l.val
                (a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) := by
          intro e
          rw [conjIf_mul, conjIf_mul, conjIf_prod, conjIf_prod, mul_assoc]
          congr 1
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl; intro l _
          by_cases h : l.val ∈ O
          · simp [h]
          · simp [h, sExt, e.2, conjIf]
        rw [Finset.prod_congr rfl (fun e _ => hPerE e), Finset.prod_mul_distrib]
        congr 1
        have hReidx := prod_inc_W_eq_prod_incFactors inc hBnd
          (fun (e : E) (l : W) => conjIf (sExt s e) (anyLegFactor inc hDeg e l.val (a l)))
        rw [hReidx]
        apply Finset.prod_congr rfl; intro l _
        have hEach : ∀ e ∈ incFactors inc l.val,
            conjIf (sExt s e) (anyLegFactor inc hDeg e l.val (a l)) =
              Complex.exp (2 * Real.pi * Complex.I *
                (((signInt (sExt s e) * phaseWeight inc hDeg e l.val : ℤ) : ℂ) *
                 ((a l).val : ℂ) / (legMod inc l.val : ℂ))) :=
          fun e _ => conjIf_anyLegFactor inc hDeg e l.val (a l) (sExt s e)
        rw [Finset.prod_congr rfl hEach, ← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
      calc (∑ a : (∀ l : W, Fin (legMod inc l.val)),
            ∏ e : A, conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val, anyLegFactor inc hDeg e.val l.val
                (if h : l.val ∈ O then (x ⟨l.val, h⟩).2
                 else a ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)))
          = (∏ e : A, conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val,
                if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
            ∑ a : (∀ l : W, Fin (legMod inc l.val)), ∏ l : W,
              Complex.exp (2 * Real.pi * Complex.I *
                (((∑ e ∈ incFactors inc l.val, signInt (sExt s e) * phaseWeight inc hDeg e l.val : ℤ) : ℂ) *
                 ((a l).val : ℂ) / (legMod inc l.val : ℂ))) := by
            rw [Finset.sum_congr rfl (fun a _ => hSplit a), ← Finset.mul_sum]
        _ = (∏ e : A, conjIf (s e)
              (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
                else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
               ∏ l : inc e.val,
                if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
            ∏ l : W, ∑ al : Fin (legMod inc l.val),
              Complex.exp (2 * Real.pi * Complex.I *
                (((∑ e ∈ incFactors inc l.val, signInt (sExt s e) * phaseWeight inc hDeg e l.val : ℤ) : ℂ) *
                 (al.val : ℂ) / (legMod inc l.val : ℂ))) := by
            congr 1
            exact (Fintype.prod_sum (fun (l : W) (al : Fin (legMod inc l.val)) =>
              Complex.exp (2 * Real.pi * Complex.I *
                (((∑ e ∈ incFactors inc l.val, signInt (sExt s e) * phaseWeight inc hDeg e l.val : ℤ) : ℂ) *
                 (al.val : ℂ) / (legMod inc l.val : ℂ))))).symm
        _ = _ := by
            congr 1
            apply Finset.prod_congr rfl; intro l _
            have hmpos : 0 < legMod inc l.val := by
              have := hDeg l.val; unfold legMod; omega
            rw [sum_exp_int_mod hmpos]
            simp only [phaseWeight_sum_dvd_iff inc hDeg l.val (sExt s)]
    rw [Finset.sum_congr rfl (fun s _ => hFactorS s)]
    -- Only constant `s` survive by connectedness `hConn`
    let sF : A → Bool := fun _ => false
    let sT : A → Bool := fun _ => true
    have hsF_ne_sT : sF ≠ sT := by
      intro h
      obtain ⟨⟨e₀, he₀⟩, _⟩ := hConn
      have := congrFun h ⟨e₀, he₀⟩
      simp [sF, sT] at this
    have hVanish : ∀ s : A → Bool, s ∉ ({sF, sT} : Finset (A → Bool)) →
        (∏ e : A, conjIf (s e)
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val,
            if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        (∏ l : W,
          if ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val, sExt s u = sExt s v
          then (legMod inc l.val : ℂ) else 0) = 0 := by
      intro s hs
      have hnotconst : ¬((∀ e : A, s e = false) ∨ (∀ e : A, s e = true)) := by
        intro hc
        apply hs
        rcases hc with hf | ht
        · exact Finset.mem_insert.mpr (Or.inl (funext hf))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (funext ht)))
      have hfail : ¬(∀ l : W, ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val,
          sExt s u = sExt s v) := by
        intro hall
        apply hnotconst
        apply constant_of_edge_agree hConn s
        intro l hl u v hlu hlv
        have h1 := hall ⟨l, hl⟩ u.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlu⟩)
          v.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlv⟩)
        simpa [sExt, u.2, v.2] using h1
      push Not at hfail
      obtain ⟨l₀, u₀, hu₀, v₀, hv₀, hne⟩ := hfail
      have hprod0 : (∏ l : W,
          if ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val, sExt s u = sExt s v
          then (legMod inc l.val : ℂ) else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
        have hnot : ¬(∀ u ∈ incFactors inc l₀.val, ∀ v ∈ incFactors inc l₀.val, sExt s u = sExt s v) :=
          fun h => hne (h u₀ hu₀ v₀ hv₀)
        simp [hnot]
      rw [hprod0, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ ({sF, sT} : Finset (A → Bool)))
      (fun s _ hs => hVanish s hs)]
    rw [Finset.sum_pair hsF_ne_sT]
    have hConstEval : ∀ b : Bool,
        (∏ e : A, conjIf b
          (T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
            else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) *
           ∏ l : inc e.val,
            if h : l.val ∈ O then anyLegFactor inc hDeg e.val l.val (x ⟨l.val, h⟩).2 else 1)) *
        (∏ l : W,
          if ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val,
            sExt (fun _ => b) u = sExt (fun _ => b) v
          then (legMod inc l.val : ℂ) else 0) =
        (∏ l ∈ W, (legMod inc l : ℂ)) * conjIf b
          ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
              else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
           openPhaseAny inc hDeg A O x) := by
      intro b
      have hP1 : (∏ l : W,
          if ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val,
            sExt (fun _ => b) u = sExt (fun _ => b) v
          then (legMod inc l.val : ℂ) else 0) = ∏ l ∈ W, (legMod inc l : ℂ) := by
        trans (∏ l : W, (legMod inc l.val : ℂ))
        · apply Finset.prod_congr rfl; intro l _
          have hall : ∀ u ∈ incFactors inc l.val, ∀ v ∈ incFactors inc l.val,
              sExt (fun _ => b) u = sExt (fun _ => b) v := by
            intro u hu v hv
            have huA : u ∈ A := hBnd l.val l.2 u (Finset.mem_filter.mp hu).2
            have hvA : v ∈ A := hBnd l.val l.2 v (Finset.mem_filter.mp hv).2
            simp [sExt, huA, hvA]
          exact ite_eq_left_iff.mpr (fun h => absurd hall h)
        · exact Finset.prod_coe_sort W (fun l => (legMod inc l : ℂ))
      rw [hP1, mul_comm]
      congr 1
      rw [conjIf_mul, conjIf_prod, openPhaseAny, conjIf_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro e _
      rw [conjIf_mul]
    have hF := hConstEval false
    have hT := hConstEval true
    simp only [sF, sT]
    rw [hF, hT, ← mul_add, Fintype.sum_bool, add_comm]
  rw [Finset.sum_congr rfl (fun j _ => hSwap j)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hRe : ∑ b : Bool, ∑ j : LegAssign Dom W, conjIf b
      ((∏ e : A, T e.val (fun l => if h : l.val ∈ O then (x ⟨l.val, h⟩).1
          else j ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)) *
       openPhaseAny inc hDeg A O x) =
      (2 : ℂ) * ((evalSubTNK inc T A O (fun l => (x l).1) * openPhaseAny inc hDeg A O x).re : ℂ) := by
    rw [two_mul_re_eq_sum_conjIf]
    apply Finset.sum_congr rfl; intro b _
    rw [evalSubTNK, Finset.sum_mul]
    cases b
    · rfl
    · simp only [conjIf, ite_true, star_sum]; rfl
  rw [hRe]
  ring

/-- **HEADLINE THEOREM 1B — Universal Arbitrary-Degree Boundary-Closed Connected-Premise Realification
(`anyDeg_hyperTNEntails_iff_complex`):**
On ANY finite hypergraph `(E, L, inc, Prem)` with all leg degrees `d(l) ≥ 2`, where every premise
`(A, O) ∈ Prem` is boundary-closed and connected via its internal legs and the full hypergraph
`(univ, ∅)` is connected:
`HyperTNEntails inc Prem ↔ HyperTNEntailsK ℂ inc Prem`! -/
theorem anyDeg_hyperTNEntails_iff_complex [Fintype L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L))
    (hDeg : IsDegGeTwo inc)
    (hPremBnd : ∀ p ∈ Prem, IsBoundaryClosedAny inc p.1 p.2)
    (hPremConn : ∀ p ∈ Prem, IsConnSub inc p.1 p.2)
    (hFullConn : IsConnSub inc Finset.univ ∅) :
    HyperTNEntails inc Prem ↔ HyperTNEntailsK ℂ inc Prem := by
  constructor
  · intro hReal Dom _ _ T₁ T₂ hPremC
    by_contra hDiff
    have hDiffVal : evalFullTNK inc T₁ ∅ emptyLegAssign ≠ evalFullTNK inc T₂ ∅ emptyLegAssign := by
      intro heq
      apply hDiff; funext x
      have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
      rw [hx, heq]
    set z₁ := evalFullTNK inc T₁ ∅ emptyLegAssign
    set z₂ := evalFullTNK inc T₂ ∅ emptyLegAssign
    obtain ⟨c, hc⟩ : ∃ c : ℂ, (c * z₁).re ≠ (c * z₂).re := by
      by_cases hre : z₁.re ≠ z₂.re
      · exact ⟨1, by simpa using hre⟩
      · push Not at hre
        have him : z₁.im ≠ z₂.im := by
          intro him; apply hDiffVal; exact Complex.ext hre him
        refine ⟨-Complex.I, ?_⟩
        simpa [Complex.mul_re] using him
    rcases hFullConn.1 with ⟨e₀, _⟩
    let T₁' : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e y => (if e = e₀ then c else 1) * T₁ e y
    let T₂' : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e y => (if e = e₀ then c else 1) * T₂ e y
    have hSubScale : ∀ (T : ∀ e : E, HNTensorK ℂ Dom (inc e)) (A : Finset E) (O : Finset L)
        (x : LegAssign Dom O),
        evalSubTNK inc (fun e y => (if e = e₀ then c else 1) * T e y) A O x =
          (if e₀ ∈ A then c else 1) * evalSubTNK inc T A O x := by
      intro T A O x
      unfold evalSubTNK
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases he0 : e₀ ∈ A
      · simp only [he0, ite_true]
        rw [Finset.prod_eq_single (⟨e₀, he0⟩ : A)]
        · simp
        · intro b _ hb
          have hne : b.val ≠ e₀ := fun h => hb (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [he0, ite_false]
        apply Finset.prod_eq_one; intro b _
        have hne : b.val ≠ e₀ := fun h => he0 (h ▸ b.2)
        simp [hne]
    have hPremR : ∀ p ∈ Prem,
        evalSubTN inc (realifyAny inc hDeg T₁') p.1 p.2 =
          evalSubTN inc (realifyAny inc hDeg T₂') p.1 p.2 := by
      intro p hp
      funext x
      have h2pos : ((2 : ℝ) ^ p.1.card) ≠ 0 := pow_ne_zero _ two_ne_zero
      apply mul_left_cancel₀ h2pos
      rw [evalSubTN_realifyAny inc hDeg (hPremBnd p hp) (hPremConn p hp) T₁' x,
          evalSubTN_realifyAny inc hDeg (hPremBnd p hp) (hPremConn p hp) T₂' x]
      rw [hSubScale T₁ p.1 p.2, hSubScale T₂ p.1 p.2, hPremC p hp]
    have hFullEq := congrFun (hReal (LiftDomAny inc Dom) (realifyAny inc hDeg T₁')
      (realifyAny inc hDeg T₂') hPremR) emptyLegAssign
    have hFullBnd : IsBoundaryClosedAny inc Finset.univ ∅ := fun _ _ e _ => Finset.mem_univ e
    have hEqScaled :
        ((2 : ℝ) ^ (Finset.univ : Finset E).card) *
          evalSubTN inc (realifyAny inc hDeg T₁') Finset.univ ∅ emptyLegAssign =
        ((2 : ℝ) ^ (Finset.univ : Finset E).card) *
          evalSubTN inc (realifyAny inc hDeg T₂') Finset.univ ∅ emptyLegAssign := by
      exact congrArg (((2 : ℝ) ^ (Finset.univ : Finset E).card) * ·) hFullEq
    rw [evalSubTN_realifyAny inc hDeg hFullBnd hFullConn T₁' emptyLegAssign,
        evalSubTN_realifyAny inc hDeg hFullBnd hFullConn T₂' emptyLegAssign] at hEqScaled
    have hOpen1 : openPhaseAny inc hDeg Finset.univ ∅ (emptyLegAssign (Dom := LiftDomAny inc Dom)) = 1 := by
      unfold openPhaseAny
      apply Finset.prod_eq_one; intro e _
      apply Finset.prod_eq_one; intro l _
      simp
    rw [hOpen1, mul_one, mul_one] at hEqScaled
    have hFactorNe : (2 : ℝ) * (∏ l ∈ ((Finset.univ : Finset E).biUnion inc) \ ∅, (legMod inc l : ℝ)) ≠ 0 := by
      apply mul_ne_zero two_ne_zero
      rw [Finset.prod_ne_zero_iff]
      intro l _
      have := hDeg l; unfold legMod; exact Nat.cast_ne_zero.mpr (by omega)
    have hReEq := mul_left_cancel₀ hFactorNe hEqScaled
    have hArg1 : evalSubTNK inc T₁' Finset.univ ∅
        (fun l => (emptyLegAssign (Dom := LiftDomAny inc Dom) l).1) = c * z₁ := by
      have hfun : (fun l : (∅ : Finset L) => (emptyLegAssign (Dom := LiftDomAny inc Dom) l).1) =
          emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
      rw [hfun, hSubScale T₁ Finset.univ ∅]; simp [z₁, evalFullTNK]
    have hArg2 : evalSubTNK inc T₂' Finset.univ ∅
        (fun l => (emptyLegAssign (Dom := LiftDomAny inc Dom) l).1) = c * z₂ := by
      have hfun : (fun l : (∅ : Finset L) => (emptyLegAssign (Dom := LiftDomAny inc Dom) l).1) =
          emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
      rw [hfun, hSubScale T₂ Finset.univ ∅]; simp [z₂, evalFullTNK]
    rw [hArg1, hArg2] at hReEq
    exact hc hReEq
  · intro hC Dom _ _ T₁ T₂ hPremR
    let T₁C : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e x => (T₁ e x : ℂ)
    let T₂C : ∀ e : E, HNTensorK ℂ Dom (inc e) := fun e x => (T₂ e x : ℂ)
    have hCastSub : ∀ (T : ∀ e : E, HNTensor Dom (inc e)) (A : Finset E) (O : Finset L)
        (x : LegAssign Dom O),
        evalSubTNK inc (fun e y => (T e y : ℂ)) A O x = (evalSubTN inc T A O x : ℂ) := by
      intro T A O x; unfold evalSubTNK evalSubTN; push_cast; rfl
    have hPremC : ∀ p ∈ Prem, evalSubTNK inc T₁C p.1 p.2 = evalSubTNK inc T₂C p.1 p.2 := by
      intro p hp; funext x
      rw [hCastSub T₁ p.1 p.2 x, hCastSub T₂ p.1 p.2 x, hPremR p hp]
    have hFullC := hC Dom T₁C T₂C hPremC
    funext x
    have hx := congrFun hFullC x
    unfold evalFullTNK at hx
    rw [hCastSub T₁ Finset.univ ∅ x, hCastSub T₂ Finset.univ ∅ x] at hx
    exact Complex.ofReal_injective hx

end ArbitraryDegreeRealification

/-! ============================================================================
    PART 2: 3-FACTOR PATH COORDINATE-ZARISKI DENSITY OBSTRUCTION
    ============================================================================ -/

section Path3CoordinateZariskiObstruction

/-- 3-factor path hypergraph `u —a— M —b— v` (`E = Fin 3`, `L = Fin 2`):
`0 = u` on `{0}`, `1 = M` on `{0, 1}`, `2 = v` on `{1}`. -/
def path3Inc : Fin 3 → Finset (Fin 2)
  | 0 => {0}
  | 1 => {0, 1}
  | 2 => {1}

/-- Instance I premises: `v₁ = v₂` (`({2}, {1})`) and `u₁ M₁ = u₂ M₂` (`({0, 1}, {1})`). -/
def path3Prem1 : Finset (Finset (Fin 3) × Finset (Fin 2)) :=
  {({2}, {1}), ({0, 1}, {1})}

/-- Instance II premises: only `v₁ = v₂` (`({2}, {1})`). -/
def path3Prem2 : Finset (Finset (Fin 3) × Finset (Fin 2)) :=
  {({2}, {1})}

private def singletonAssign {L : Type} [DecidableEq L] {Dom : L → Type} (l₀ : L) (x : Dom l₀) :
    LegAssign Dom ({l₀} : Finset L) :=
  fun l => cast (congrArg Dom (Finset.mem_singleton.mp l.2).symm) x

private lemma evalFull_path3 {Dom : Fin 2 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 3, HNTensor Dom (path3Inc e)) :
    evalFullTN path3Inc T ∅ emptyLegAssign =
      ∑ b : Dom 1,
        (evalSubTN path3Inc T {0, 1} {1} (singletonAssign 1 b)) *
        (evalSubTN path3Inc T {2} {1} (singletonAssign 1 b)) := by
  have hU_full : ((Finset.univ : Finset (Fin 3)).biUnion path3Inc) \ ∅ = Finset.univ := by
    decide
  have hU_01 : (({0, 1} : Finset (Fin 3)).biUnion path3Inc) \ {1} = {0} := by
    decide
  have hU_2 : (({2} : Finset (Fin 3)).biUnion path3Inc) \ {1} = ∅ := by
    decide
  unfold evalFullTN evalSubTN
  let eFull : LegAssign Dom (((Finset.univ : Finset (Fin 3)).biUnion path3Inc) \ ∅) ≃ Dom 0 × Dom 1 :=
    { toFun := fun w => (w ⟨0, by rw [hU_full]; simp⟩, w ⟨1, by rw [hU_full]; simp⟩)
      invFun := fun p l => match l with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2
      left_inv := fun w => by
        funext l; rcases l with ⟨i, hi⟩; fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  let e01 : LegAssign Dom ((({0, 1} : Finset (Fin 3)).biUnion path3Inc) \ {1}) ≃ Dom 0 :=
    { toFun := fun w => w ⟨0, by rw [hU_01]; simp⟩
      invFun := fun a l => match l with
        | ⟨0, _⟩ => a
        | ⟨1, h⟩ => False.elim (by rw [hU_01] at h; simp at h)
      left_inv := fun w => by
        funext l; rcases l with ⟨i, hi⟩; fin_cases i
        · rfl
        · exact False.elim (by rw [hU_01] at hi; simp at hi)
      right_inv := fun _ => rfl }
  let e2 : LegAssign Dom ((({2} : Finset (Fin 3)).biUnion path3Inc) \ {1}) ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ l => False.elim (by rw [hU_2] at l; exact Finset.notMem_empty l.val l.2)
      left_inv := fun w => by
        funext l; exact False.elim (by rw [hU_2] at l; exact Finset.notMem_empty l.val l.2)
      right_inv := fun u => by cases u; rfl }
  rw [Fintype.sum_equiv eFull _ (fun p : Dom 0 × Dom 1 =>
    T 0 (fun l => match l with | ⟨0, _⟩ => p.1 | ⟨1, h⟩ => False.elim (by simp [path3Inc] at h)) *
    T 1 (fun l => match l with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2) *
    T 2 (fun l => match l with | ⟨1, _⟩ => p.2 | ⟨0, h⟩ => False.elim (by simp [path3Inc] at h)))]
  · rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro b _
    rw [Fintype.sum_equiv e01 _ (fun a : Dom 0 =>
      T 0 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, h⟩ => False.elim (by simp [path3Inc] at h)) *
      T 1 (fun l => match l with | ⟨0, _⟩ => a | ⟨1, _⟩ => b))]
    · rw [Fintype.sum_equiv e2 _ (fun _ : Unit =>
        T 2 (fun l => match l with | ⟨1, _⟩ => b | ⟨0, h⟩ => False.elim (by simp [path3Inc] at h)))]
      · simp [Finset.sum_mul]
      · intro w
        have hsing : ∀ f : ↥({2} : Finset (Fin 3)) → ℝ,
            (∏ e : ({2} : Finset (Fin 3)), f e) = f ⟨2, by simp⟩ := by
          intro f
          rw [Finset.prod_eq_single (⟨2, by simp⟩ : ({2} : Finset (Fin 3)))]
          · intro b _ hb; exact absurd (Subtype.ext (Finset.mem_singleton.mp b.2)) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsing]
        congr 1; funext l; rcases l with ⟨i, hi⟩; fin_cases i
        · simp [path3Inc] at hi
        · simp [singletonAssign]
    · intro w
      have hpair : ∀ f : ↥({0, 1} : Finset (Fin 3)) → ℝ,
          (∏ e : ({0, 1} : Finset (Fin 3)), f e) = f ⟨0, by simp⟩ * f ⟨1, by simp⟩ := by
        intro f
        have hU : (Finset.univ : Finset ↥({0, 1} : Finset (Fin 3))) = {⟨0, by simp⟩, ⟨1, by simp⟩} := by
          ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
            true_iff] at hx ⊢; exact hx
        rw [hU, Finset.prod_pair (by intro h; exact absurd (congrArg Subtype.val h) (by decide))]
      rw [hpair]
      congr 1
      · congr 1; funext l; rcases l with ⟨i, hi⟩; fin_cases i
        · simp [e01]
        · simp [path3Inc] at hi
      · congr 1; funext l; rcases l with ⟨i, hi⟩; fin_cases i
        · simp [e01]
        · simp [singletonAssign]
  · intro w
    have hprod3 : ∀ f : ↥(Finset.univ : Finset (Fin 3)) → ℝ,
        (∏ e : (Finset.univ : Finset (Fin 3)), f e) =
          f ⟨0, Finset.mem_univ _⟩ * f ⟨1, Finset.mem_univ _⟩ * f ⟨2, Finset.mem_univ _⟩ := by
      intro f
      have : (∏ e : (Finset.univ : Finset (Fin 3)), f e) = ∏ e : Fin 3, f ⟨e, Finset.mem_univ _⟩ :=
        Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _ _ (fun _ => rfl)
      rw [this, Fin.prod_univ_three]
    rw [hprod3]
    congr 1
    · congr 1
      · congr 1; funext l; rcases l with ⟨i, hi⟩; fin_cases i
        · simp [eFull]
        · simp [path3Inc] at hi
      · congr 1; funext l; rcases l with ⟨i, hi⟩; fin_cases i <;> simp [eFull]
    · congr 1; funext l; rcases l with ⟨i, hi⟩; fin_cases i
      · simp [path3Inc] at hi
      · simp [eFull]

/-- **Instance I entails the 3-factor path contraction** (`u₁M₁ = u₂M₂ ∧ v₁ = v₂ → u₁M₁v₁ = u₂M₂v₂`). -/
theorem path3_inst1_entails : HyperTNEntails path3Inc path3Prem1 := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, evalFull_path3 T₁, evalFull_path3 T₂]
  have h01 : evalSubTN path3Inc T₁ {0, 1} {1} = evalSubTN path3Inc T₂ {0, 1} {1} :=
    hPrem ({0, 1}, {1}) (by simp [path3Prem1])
  have h2 : evalSubTN path3Inc T₁ {2} {1} = evalSubTN path3Inc T₂ {2} {1} :=
    hPrem ({2}, {1}) (by simp [path3Prem1])
  rw [h01, h2]

/-- **Instance II fails to entail the 3-factor path contraction** (already at `d = (1, 1)`). -/
theorem path3_inst2_not_entails : ¬ HyperTNEntails path3Inc path3Prem2 := by
  intro hEnt
  let Dom : Fin 2 → Type := fun _ => Unit
  let T₁ : ∀ e : Fin 3, HNTensor Dom (path3Inc e) := fun _ _ => 1
  let T₂ : ∀ e : Fin 3, HNTensor Dom (path3Inc e) := fun e _ => if e = 1 then 0 else 1
  have hPrem : ∀ p ∈ path3Prem2, evalSubTN path3Inc T₁ p.1 p.2 = evalSubTN path3Inc T₂ p.1 p.2 := by
    intro p hp
    have hp' : p = ({2}, {1}) := by simpa [path3Prem2] using hp
    subst hp'
    funext x; unfold evalSubTN; apply Finset.sum_congr rfl; intro w _
    apply Finset.prod_congr rfl; intro e _
    have he : e.val = 2 := Finset.mem_singleton.mp e.2
    simp [T₁, T₂, he]
  have hEq := congrFun (hEnt Dom T₁ T₂ hPrem) emptyLegAssign
  rw [evalFull_path3 T₁, evalFull_path3 T₂] at hEq
  have h1 : evalSubTN path3Inc T₁ {0, 1} {1} (singletonAssign 1 ()) = 1 := by
    unfold evalSubTN
    have hcard : Fintype.card (LegAssign Dom ((({0, 1} : Finset (Fin 3)).biUnion path3Inc) \ {1})) = 1 := by
      simp [LegAssign, Dom]
    simp [T₁]
  have h2 : evalSubTN path3Inc T₂ {0, 1} {1} (singletonAssign 1 ()) = 0 := by
    unfold evalSubTN
    apply Finset.sum_eq_zero; intro w _
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨1, by simp⟩) ?_
    simp [T₂]
  have hv1 : evalSubTN path3Inc T₁ {2} {1} (singletonAssign 1 ()) = 1 := by
    unfold evalSubTN
    simp [T₁]
  have hv2 : evalSubTN path3Inc T₂ {2} {1} (singletonAssign 1 ()) = 1 := by
    unfold evalSubTN
    have hprod : ∀ w : LegAssign Dom ((({2} : Finset (Fin 3)).biUnion path3Inc) \ {1}),
        ∏ e : ({2} : Finset (Fin 3)), T₂ e.val (fun l =>
          if h : l.val ∈ ({1} : Finset (Fin 2)) then singletonAssign 1 () ⟨l.val, h⟩
          else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) = 1 := by
      intro w; apply Finset.prod_eq_one; intro e _
      have he : e.val = 2 := Finset.mem_singleton.mp e.2
      simp [T₂, he]
    rw [Finset.sum_congr rfl (fun w _ => hprod w)]
    simp [LegAssign, Dom]
  rw [Fintype.sum_unique, Fintype.sum_unique] at hEq
  have hdef : (default : Dom 1) = () := rfl
  rw [hdef, h1, h2, hv1, hv2] at hEq
  norm_num at hEq

/-- **HEADLINE THEOREM 2A — Coordinate-Zariski Density Obstruction (`path3_inst1_realizes_every_finite_block`):**
For ANY finite rectangle `(n, m)` and ANY prescribed coefficient arrays `u₁, u₂ : Fin n → ℝ`,
`M₁, M₂ : Fin n → Fin m → ℝ`, `v : Fin m → ℝ` (satisfying only `v₁ = v₂`), adding ONE extra
coordinate on leg `a` produces an exact Instance I twin (`u₁' M₁' = u₂' M₂'` and `v₁' = v₂'`)
that agrees identically with `(u₁, u₂, M₁, M₂, v)` on the entire `Fin n × Fin m` rectangle! -/
theorem path3_inst1_realizes_every_finite_block (n m : ℕ)
    (u₁ u₂ : Fin n → ℝ) (M₁ M₂ : Fin n → Fin m → ℝ) (_v : Fin m → ℝ) :
    ∃ (u₁' u₂' : Fin (n + 1) → ℝ) (M₁' M₂' : Fin (n + 1) → Fin m → ℝ),
      (∀ i : Fin n, u₁' i.castSucc = u₁ i ∧ u₂' i.castSucc = u₂ i) ∧
      (∀ i : Fin n, ∀ j : Fin m, M₁' i.castSucc j = M₁ i j ∧ M₂' i.castSucc j = M₂ i j) ∧
      (∀ j : Fin m, ∑ a : Fin (n + 1), u₁' a * M₁' a j = ∑ a : Fin (n + 1), u₂' a * M₂' a j) := by
  let u₁' : Fin (n + 1) → ℝ := Fin.snoc u₁ 1
  let u₂' : Fin (n + 1) → ℝ := Fin.snoc u₂ 0
  let r₁ : Fin m → ℝ := fun j => ∑ i : Fin n, u₁ i * M₁ i j
  let r₂ : Fin m → ℝ := fun j => ∑ i : Fin n, u₂ i * M₂ i j
  let M₁' : Fin (n + 1) → Fin m → ℝ := Fin.snoc M₁ (fun j => r₂ j - r₁ j)
  let M₂' : Fin (n + 1) → Fin m → ℝ := Fin.snoc M₂ (fun _ => 0)
  refine ⟨u₁', u₂', M₁', M₂', ?_, ?_, ?_⟩
  · intro i; simp [u₁', u₂', Fin.snoc_castSucc]
  · intro i j; simp [M₁', M₂', Fin.snoc_castSucc]
  · intro j
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [u₁', u₂', M₁', M₂', Fin.snoc_castSucc, Fin.snoc_last, zero_mul, one_mul, add_zero]
    change r₁ j + (r₂ j - r₁ j) = r₂ j
    ring

/-- **HEADLINE THEOREM 2B — Projection Non-Invariance (`path3_inst1_not_projection_closed`):**
The Instance I twin locus is NOT preserved by coordinate projection: at `(n, m) = (2, 1)`,
`u₁ = (1, 1), M₁ = (1, -1)ᵀ, u₂ = M₂ = (0, 0), v = 1` satisfies `u₁ M₁ = u₂ M₂ = 0`, yet
projecting leg `a` onto its first coordinate breaks the equality (`1 ≠ 0`). -/
theorem path3_inst1_not_projection_closed :
    ∃ (u₁ u₂ : Fin 2 → ℝ) (M₁ M₂ : Fin 2 → ℝ),
      (∑ a : Fin 2, u₁ a * M₁ a = ∑ a : Fin 2, u₂ a * M₂ a) ∧
      (u₁ 0 * M₁ 0 ≠ u₂ 0 * M₂ 0) := by
  refine ⟨![1, 1], ![0, 0], ![1, -1], ![0, 0], ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp

end Path3CoordinateZariskiObstruction

/-! ============================================================================
    PART 3: UNCONDITIONAL SOUNDNESS OF `GenInvTNEq` IN AFFINE / MAL'CEV RELATIONS
    ============================================================================ -/

section AffRelSoundness

variable {E L : Type} [DecidableEq E] [DecidableEq L]

/-- A subset `S` of an additive abelian group `α` is **Mal'cev-closed (affine)** iff
for all `x, y, z ∈ S`, `x - y + z ∈ S` (equivalently `S = ∅` or `S` is a coset of a subgroup;
over a field `K`, every `AffineSubspace K V` is Mal'cev-closed!). -/
def IsMalcev {α : Type*} [AddCommGroup α] (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x - y + z ∈ S

/-- Note that `LegAssign G S = ∀ l : S, G l.val` automatically carries the pointwise `AddCommGroup`
structure whenever each `G l` is an `AddCommGroup`! -/
abbrev AffRelTensor {L : Type} (G : L → Type) (S : Finset L) : Type :=
  Set (LegAssign G S)

/-- Relational semantics of `TNExpr inc S` in `AffRel`:
- `one` ↦ `{x | True}` (`Set.univ`),
- `mul` ↦ fibered intersection (`restrict S₁ x ∈ R₁ ∧ restrict S₂ x ∈ R₂`),
- `sumOut W` ↦ existential projection (`∃ y ∈ R, y|_{S \ W} = x`),
- `genInvContr` ↦ relational composition with converse `R_bodyᵀ` (`∃ r c, (s₁,c) ∈ e₁ ∧ (r,c) ∈ body ∧ (r,s₂) ∈ e₂`). -/
def evalAffRel {G : L → Type} {inc : E → Finset L}
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e)) :
    ∀ {S : Finset L}, TNExpr inc S → AffRelTensor G S
  | _, .factor e false => R₁ e
  | _, .factor e true  => R₂ e
  | _, .one            => Set.univ
  | _, .cast h e       => { x | castLeg h.symm x ∈ evalAffRel R₁ R₂ e }
  | _, .mul e₁ e₂      =>
      { x | restrictLeg Finset.subset_union_left x ∈ evalAffRel R₁ R₂ e₁ ∧
            restrictLeg Finset.subset_union_right x ∈ evalAffRel R₁ R₂ e₂ }
  | _, .sumOut W e     =>
      { x | ∃ y, y ∈ evalAffRel R₁ R₂ e ∧ restrictLeg Finset.sdiff_subset y = x }
  | _, .genInvContr _hRC _hS₁C _hRS₂ _h12 e₁ body e₂ =>
      { x | ∃ (r : LegAssign G _) (c : LegAssign G _),
              mergeLeg (restrictLeg Finset.subset_union_left x) c ∈ evalAffRel R₁ R₂ e₁ ∧
              mergeLeg r c ∈ evalAffRel R₁ R₂ body ∧
              mergeLeg r (restrictLeg Finset.subset_union_right x) ∈ evalAffRel R₁ R₂ e₂ }

/-- Sub-network relational contraction in `AffRel`:
`x ∈ evalSubAffRel inc R A O ↔ ∃ w : LegAssign G ((A.biUnion inc) \ O), ∀ e ∈ A, (x, w)|_{inc e} ∈ R e`. -/
def evalSubAffRel {G : L → Type} (inc : E → Finset L)
    (R : ∀ e : E, AffRelTensor G (inc e)) (A : Finset E) (O : Finset L) : AffRelTensor G O :=
  { x | ∃ w : LegAssign G ((A.biUnion inc) \ O),
          ∀ e : A, (fun l : inc e.val =>
            if h : l.val ∈ O then x ⟨l.val, h⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩) ∈ R e.val }

private lemma restrictLeg_add_sub {G : L → Type} [∀ l, AddCommGroup (G l)]
    {S₁ S₂ : Finset L} (h : S₁ ⊆ S₂) (x y z : LegAssign G S₂) :
    restrictLeg h (x - y + z) = restrictLeg h x - restrictLeg h y + restrictLeg h z := by
  funext l; rfl

private lemma castLeg_add_sub {G : L → Type} [∀ l, AddCommGroup (G l)]
    {S₁ S₂ : Finset L} (h : S₁ = S₂) (x y z : LegAssign G S₁) :
    castLeg h (x - y + z) = castLeg h x - castLeg h y + castLeg h z := by
  funext l; rfl

private lemma mergeLeg_add_sub {G : L → Type} [∀ l, AddCommGroup (G l)]
    {S₁ S₂ : Finset L} (x₁ y₁ z₁ : LegAssign G S₁) (x₂ y₂ z₂ : LegAssign G S₂) :
    mergeLeg (x₁ - y₁ + z₁) (x₂ - y₂ + z₂) = mergeLeg x₁ x₂ - mergeLeg y₁ y₂ + mergeLeg z₁ z₂ := by
  funext l; by_cases h : l.val ∈ S₁ <;> simp [mergeLeg, h]

/-- **Closure Theorem (`evalAffRel_isMalcev`):**
If every factor relation `R₁ e, R₂ e` is Mal'cev-closed (affine), then EVERY `TNExpr` evaluates
to a Mal'cev-closed (affine) relation! -/
theorem evalAffRel_isMalcev {G : L → Type} [∀ l, AddCommGroup (G l)]
    {inc : E → Finset L}
    {R₁ R₂ : ∀ e : E, AffRelTensor G (inc e)}
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e)) :
    ∀ {S : Finset L} (e : TNExpr inc S), IsMalcev (evalAffRel R₁ R₂ e)
  | _, .factor e false => hM₁ e
  | _, .factor e true  => hM₂ e
  | _, .one            => fun _ _ _ _ _ _ => trivial
  | _, .cast h e       => fun x hx y hy z hz => by
      change castLeg h.symm (x - y + z) ∈ evalAffRel R₁ R₂ e
      rw [castLeg_add_sub]
      exact evalAffRel_isMalcev hM₁ hM₂ e _ hx _ hy _ hz
  | _, .mul e₁ e₂      => fun x hx y hy z hz => by
      refine ⟨?_, ?_⟩
      · change restrictLeg Finset.subset_union_left (x - y + z) ∈ evalAffRel R₁ R₂ e₁
        rw [restrictLeg_add_sub]
        exact evalAffRel_isMalcev hM₁ hM₂ e₁ _ hx.1 _ hy.1 _ hz.1
      · change restrictLeg Finset.subset_union_right (x - y + z) ∈ evalAffRel R₁ R₂ e₂
        rw [restrictLeg_add_sub]
        exact evalAffRel_isMalcev hM₁ hM₂ e₂ _ hx.2 _ hy.2 _ hz.2
  | _, .sumOut W e     => fun x hx y hy z hz => by
      rcases hx with ⟨ux, hux, rfl⟩
      rcases hy with ⟨uy, huy, rfl⟩
      rcases hz with ⟨uz, huz, rfl⟩
      exact ⟨ux - uy + uz, evalAffRel_isMalcev hM₁ hM₂ e _ hux _ huy _ huz,
        restrictLeg_add_sub _ _ _ _⟩
  | _, .genInvContr _ _ _ _ e₁ body e₂ => fun x hx y hy z hz => by
      rcases hx with ⟨rx, cx, h1x, hbx, h2x⟩
      rcases hy with ⟨ry, cy, h1y, hby, h2y⟩
      rcases hz with ⟨rz, cz, h1z, hbz, h2z⟩
      refine ⟨rx - ry + rz, cx - cy + cz, ?_, ?_, ?_⟩
      · rw [restrictLeg_add_sub, mergeLeg_add_sub]
        exact evalAffRel_isMalcev hM₁ hM₂ e₁ _ h1x _ h1y _ h1z
      · rw [mergeLeg_add_sub]
        exact evalAffRel_isMalcev hM₁ hM₂ body _ hbx _ hby _ hbz
      · rw [restrictLeg_add_sub, mergeLeg_add_sub]
        exact evalAffRel_isMalcev hM₁ hM₂ e₂ _ h2x _ h2y _ h2z

/-- Helper: `evalAffRel` of `listProdExpr` equals intersection over the factor list. -/
private lemma evalAffRel_listProdExpr {G : L → Type} {inc : E → Finset L}
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e)) (m : Bool) :
    ∀ (l : List E) (x : LegAssign G (l.toFinset.biUnion inc)),
      x ∈ evalAffRel R₁ R₂ (listProdExpr inc m l) ↔
        ∀ e (he : e ∈ l.toFinset),
          restrictLeg (Finset.subset_biUnion_of_mem inc he) x ∈ (if m then R₂ e else R₁ e)
  | [], x => by
      simp only [listProdExpr, evalAffRel, Set.mem_ofPred_eq, Set.mem_univ, true_iff]
      intro e he; simp at he
  | a :: rest, x => by
      have hU : inc a ∪ rest.toFinset.biUnion inc = (a :: rest).toFinset.biUnion inc := by
        ext v; simp [Finset.mem_biUnion]
      simp only [listProdExpr, evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ha, hrest⟩ e he
        rw [List.toFinset_cons, Finset.mem_insert] at he
        rcases he with rfl | hmem
        · cases m
          · exact ha
          · exact ha
        · have hIH := (evalAffRel_listProdExpr R₁ R₂ m rest
            (restrictLeg Finset.subset_union_right (castLeg hU.symm x))).mp hrest e hmem
          convert hIH using 1; funext l; rfl
      · intro hall
        refine ⟨?_, ?_⟩
        · have h0 := hall a (by simp)
          cases m
          · exact h0
          · exact h0
        · rw [evalAffRel_listProdExpr R₁ R₂ m rest]
          intro e he
          have h1 := hall e (by simp [he])
          convert h1 using 1; funext l; rfl

/-- `evalAffRel` of `finsetProdExpr inc A m` equals intersection over `e ∈ A`. -/
private lemma evalAffRel_finsetProdExpr {G : L → Type} (inc : E → Finset L)
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e)) (A : Finset E) (m : Bool)
    (x : LegAssign G (A.biUnion inc)) :
    x ∈ evalAffRel R₁ R₂ (finsetProdExpr inc A m) ↔
      ∀ e : A, restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x ∈ (if m then R₂ e.val else R₁ e.val) := by
  unfold finsetProdExpr
  simp only [evalAffRel, Set.mem_ofPred_eq]
  rw [evalAffRel_listProdExpr]
  constructor
  · intro hall e
    have hmem := hall e.val (by simp [e.2])
    convert hmem using 1; funext l; rfl
  · intro hall e he
    have heA : e ∈ A := by simpa using he
    have hmem := hall ⟨e, heA⟩
    convert hmem using 1; funext l; rfl

/-- `evalAffRel` of `subExpr inc A O hO m` equals `evalSubAffRel inc (if m then R₂ else R₁) A O`. -/
lemma evalAffRel_subExpr {G : L → Type} (inc : E → Finset L)
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e))
    (A : Finset E) (O : Finset L) (hO : O ⊆ A.biUnion inc) (m : Bool) :
    evalAffRel R₁ R₂ (subExpr inc A O hO m) =
      evalSubAffRel inc (if m then R₂ else R₁) A O := by
  ext x
  simp only [subExpr, evalAffRel, evalSubAffRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [evalAffRel_finsetProdExpr] at hy
    refine ⟨fun l => y ⟨l.val, (Finset.mem_sdiff.mp l.2).1⟩, fun e => ?_⟩
    have hmem := hy e
    have hR : (if m then R₂ e.val else R₁ e.val) = (if m then R₂ else R₁) e.val := by cases m <;> rfl
    rw [hR] at hmem
    convert hmem using 1
    funext l
    by_cases hl : l.val ∈ O
    · simp only [hl, dite_true]
      have hxl := congrFun hyx ⟨l.val, by rw [Finset.sdiff_sdiff_eq_self hO]; exact hl⟩
      simpa [restrictLeg, castLeg] using hxl.symm
    · simp only [hl, dite_false]; rfl
  · rintro ⟨w, hw⟩
    refine ⟨fun l =>
      if hl : l.val ∈ O then x ⟨l.val, hl⟩
      else w ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, hl⟩⟩, ?_, ?_⟩
    · rw [evalAffRel_finsetProdExpr]
      intro e
      have hmem := hw e
      have hR : (if m then R₂ e.val else R₁ e.val) = (if m then R₂ else R₁) e.val := by cases m <;> rfl
      rw [hR]
      convert hmem using 1
      funext l; rfl
    · funext ⟨v, hv⟩
      have hlO : v ∈ O := by rw [Finset.sdiff_sdiff_eq_self hO] at hv; exact hv
      simp [restrictLeg, castLeg, hlO]

/-- **HEADLINE THEOREM 3 — Unconditional Soundness of `GenInvTNEq` in Affine Relations
(`GenInvTNEq.sound_affRel`):**
Every single derivation in `GenInvTNEq` is 100% sound in `AffRel` over ANY family of additive
abelian groups `G : L → Type` (and in particular over ANY field `K` via `G l = Fin (d l) → K`)!
`genInv_self` holds via **difunctionality** (`(r₁, c₁) - (r₂, c₁) + (r₂, c₂) = (r₁, c₂)`)! -/
theorem GenInvTNEq.sound_affRel {G : L → Type} [∀ l, AddCommGroup (G l)]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {R₁ R₂ : ∀ e : E, AffRelTensor G (inc e)}
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ p ∈ Prem, evalSubAffRel inc R₁ p.1 p.2 = evalSubAffRel inc R₂ p.1 p.2)
    {S : Finset L} {e₁ e₂ : TNExpr inc S}
    (h : GenInvTNEq inc Prem e₁ e₂) :
    evalAffRel R₁ R₂ e₁ = evalAffRel R₁ R₂ e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr h _ ih =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq, ih]
  | cast_rfl e =>
      ext x; simp [evalAffRel]
  | cast_cast h₁ h₂ e =>
      ext x; simp [evalAffRel, castLeg_castLeg]
  | mul_congr _ _ ih₁ ih₂ =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq, ih₁, ih₂]
  | sumOut_congr W _ ih =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq, ih]
  | genInv_congr _ _ _ _ _ _ _ ih₁ ihb ih₂ =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq, ih₁, ihb, ih₂]
  | mul_comm a b =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by convert h2 using 1; funext l; rfl, by convert h1 using 1; funext l; rfl⟩
      · rintro ⟨h2, h1⟩
        exact ⟨by convert h1 using 1; funext l; rfl, by convert h2 using 1; funext l; rfl⟩
  | mul_assoc a b c =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc⟩
        exact ⟨by convert ha using 1; funext l; rfl, by convert hb using 1; funext l; rfl,
               by convert hc using 1; funext l; rfl⟩
      · rintro ⟨ha, hb, hc⟩
        exact ⟨⟨by convert ha using 1; funext l; rfl, by convert hb using 1; funext l; rfl⟩,
               by convert hc using 1; funext l; rfl⟩
  | mul_one a =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq, Set.mem_univ, and_true]
      constructor
      · intro ha; convert ha using 1; funext l; rfl
      · intro ha; convert ha using 1; funext l; rfl
  | @sumOut_empty S e =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : castLeg (Finset.sdiff_empty (s := S)) (restrictLeg Finset.sdiff_subset y) = y := by
          funext l; rfl
        rwa [hy']
      · intro hx; exact ⟨castLeg (Finset.sdiff_empty (s := S)) x, hx, by funext l; rfl⟩
  | sumOut_sumOut W₁ W₂ e =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y₁, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, by funext l; rfl⟩
      · rintro ⟨y, hy, hyx⟩
        refine ⟨restrictLeg Finset.sdiff_subset y, ⟨y, hy, rfl⟩, ?_⟩
        funext l
        have hl1 : l.val ∈ _ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp l.2).1).1
        have hlW1 : l.val ∉ W₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp l.2).1).2
        have hlW2 : l.val ∉ W₂ := (Finset.mem_sdiff.mp l.2).2
        have := congrFun hyx ⟨l.val, Finset.mem_sdiff.mpr ⟨hl1, by simp [hlW1, hlW2]⟩⟩
        simpa [restrictLeg, castLeg] using this
  | @sumOut_mul_pull_left S₁ S₂ W hdisj a b =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
        refine ⟨by convert ha using 1; funext l; rfl, restrictLeg Finset.subset_union_right y, hb, ?_⟩
        funext l; rfl
      · rintro ⟨ha, y₂, hb, hy₂⟩
        refine ⟨fun l =>
          if h2 : l.val ∈ S₂ then y₂ ⟨l.val, h2⟩
          else x ⟨l.val, Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left S₂ ((Finset.mem_union.mp l.2).resolve_right h2),
             Finset.disjoint_left.mp hdisj ((Finset.mem_union.mp l.2).resolve_right h2)⟩⟩,
          ⟨?_, ?_⟩, ?_⟩
        · convert ha using 1
          funext l
          dsimp only [restrictLeg, castLeg]
          by_cases h2 : l.val ∈ S₂
          · simp only [h2, dite_true]
            have hW : l.val ∉ W := Finset.disjoint_left.mp hdisj l.2
            have hl2 := congrFun hy₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨h2, hW⟩⟩
            simpa [restrictLeg, castLeg] using hl2
          · simp [h2]
        · convert hb using 1
          funext l; simp [restrictLeg, l.2]
        · funext l
          dsimp only [restrictLeg]
          by_cases h2 : l.val ∈ S₂
          · simp only [h2, dite_true]
            have hl2 := congrFun hy₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨h2, (Finset.mem_sdiff.mp l.2).2⟩⟩
            simpa [restrictLeg, castLeg] using hl2
          · simp [h2]
  | sumOut_cast h W e =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨castLeg h.symm y, hy, by funext l; subst h; exact congrFun hyx l⟩
      · rintro ⟨y, hy, hyx⟩
        exact ⟨castLeg h y, by simpa [castLeg_castLeg] using hy, by funext l; subst h; exact congrFun hyx l⟩
  | mul_cast_left h a b =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      subst h; simp
  | mul_cast_right h a b =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      subst h; simp
  | premiseSwap hP hO =>
      rw [evalAffRel_subExpr inc R₁ R₂ _ _ hO false,
          evalAffRel_subExpr inc R₁ R₂ _ _ hO true]
      simpa using hPrem _ hP
  | @genInv_self R C hRC body =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r₂, c₁, h1, h2, h3⟩
        have hMal := evalAffRel_isMalcev hM₁ hM₂ body
        have hcomb := hMal _ h1 _ h2 _ h3
        convert hcomb using 1
        funext l
        dsimp only [mergeLeg, restrictLeg, Pi.add_apply, Pi.sub_apply]
        by_cases hl : l.val ∈ R <;> simp [hl]
      · intro hx
        refine ⟨restrictLeg Finset.subset_union_left x, restrictLeg Finset.subset_union_right x, ?_, ?_, ?_⟩ <;>
          rwa [mergeLeg_restrictLeg]
  | @genInv_mul_left U S₁ S₂ R C hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu, r, c, h1, hb, h2⟩
        refine ⟨r, c, ⟨?_, ?_⟩, hb, ?_⟩
        · convert hu using 1
          funext l
          have hmem : l.val ∈ U ∪ S₁ := Finset.mem_union_left S₁ l.2
          simp [restrictLeg, castLeg, mergeLeg, hmem]
        · convert h1 using 1
          funext l
          dsimp only [restrictLeg, castLeg, mergeLeg]
          by_cases hl : l.val ∈ S₁
          · have hmem : l.val ∈ U ∪ S₁ := Finset.mem_union_right U hl
            simp [hl, hmem]
          · have hlC : l.val ∈ C := (Finset.mem_union.mp l.2).resolve_left hl
            have hnotU : l.val ∉ U := Finset.disjoint_right.mp hUC hlC
            have hnotUS1 : l.val ∉ U ∪ S₁ := by simp [hnotU, hl]
            simp [hl, hnotUS1]
        · convert h2 using 1; funext l; rfl
      · rintro ⟨r, c, ⟨hu, h1⟩, hb, h2⟩
        refine ⟨?_, r, c, ?_, hb, ?_⟩
        · convert hu using 1
          funext l
          have hmem : l.val ∈ U ∪ S₁ := Finset.mem_union_left S₁ l.2
          simp [restrictLeg, castLeg, mergeLeg, hmem]
        · convert h1 using 1
          funext l
          dsimp only [restrictLeg, castLeg, mergeLeg]
          by_cases hl : l.val ∈ S₁
          · have hmem : l.val ∈ U ∪ S₁ := Finset.mem_union_right U hl
            simp [hl, hmem]
          · have hlC : l.val ∈ C := (Finset.mem_union.mp l.2).resolve_left hl
            have hnotU : l.val ∉ U := Finset.disjoint_right.mp hUC hlC
            have hnotUS1 : l.val ∉ U ∪ S₁ := by simp [hnotU, hl]
            simp [hl, hnotUS1]
        · convert h2 using 1; funext l; rfl
  | @genInv_mul_right S₁ S₂ V R C hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨r, c, h1, hb, h2⟩, hv⟩
        refine ⟨r, c, ?_, hb, ⟨?_, ?_⟩⟩
        · convert h1 using 1; funext l; rfl
        · convert h2 using 1; funext l; rfl
        · convert hv using 1
          funext l
          have hnotR : l.val ∉ R := Finset.disjoint_right.mp hRV l.2
          simp [restrictLeg, castLeg, mergeLeg, hnotR]
      · rintro ⟨r, c, h1, hb, ⟨h2, hv⟩⟩
        refine ⟨⟨r, c, ?_, hb, ?_⟩, ?_⟩
        · convert h1 using 1; funext l; rfl
        · convert h2 using 1; funext l; rfl
        · convert hv using 1
          funext l
          have hnotR : l.val ∉ R := Finset.disjoint_right.mp hRV l.2
          simp [restrictLeg, castLeg, mergeLeg, hnotR]
  | @genInv_sumOut_left S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      have hEqOut : (S₁ \ W) ∪ S₂ = (S₁ ∪ S₂) \ W := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro (⟨h1, hW⟩ | h2)
          · exact ⟨Or.inl h1, hW⟩
          · exact ⟨Or.inr h2, Finset.disjoint_right.mp hWS₂ h2⟩
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl ⟨h1, hW⟩
          · exact Or.inr h2
      constructor
      · rintro ⟨y, ⟨r, c, h1, hb, h2⟩, rfl⟩
        refine ⟨r, c, ⟨mergeLeg (restrictLeg Finset.subset_union_left y) c, h1, ?_⟩, hb, ?_⟩
        · funext l
          dsimp only [restrictLeg, castLeg, mergeLeg]
          by_cases hl : l.val ∈ S₁
          · have hnotW : l.val ∉ W := (Finset.mem_sdiff.mp l.2).2
            have hlSW : l.val ∈ S₁ \ W := Finset.mem_sdiff.mpr ⟨hl, hnotW⟩
            simp [hl, hlSW]
          · have hnotSW : l.val ∉ S₁ \ W := fun h => hl (Finset.mem_sdiff.mp h).1
            simp [hl, hnotSW]
        · convert h2 using 1; funext l; rfl
      · rintro ⟨r, c, ⟨y₁, h1, hy₁⟩, hb, h2⟩
        let y : LegAssign G (S₁ ∪ S₂) :=
          mergeLeg (restrictLeg Finset.subset_union_left y₁)
                   (restrictLeg Finset.subset_union_right (castLeg hEqOut.symm x))
        refine ⟨y, ⟨r, c, ?_, hb, ?_⟩, ?_⟩
        · convert h1 using 1
          funext l
          dsimp only [y, mergeLeg, restrictLeg]
          by_cases hl : l.val ∈ S₁
          · simp [hl]
          · have hlC : l.val ∈ C := (Finset.mem_union.mp l.2).resolve_left hl
            have hnotW : l.val ∉ W := Finset.disjoint_right.mp hWC hlC
            have hcl := congrFun hy₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right S₁ hlC, hnotW⟩⟩
            have hnotSW : l.val ∉ S₁ \ W := fun h => hl (Finset.mem_sdiff.mp h).1
            simpa [restrictLeg, castLeg, mergeLeg, hl, hnotSW] using hcl.symm
        · convert h2 using 1
          funext l
          dsimp only [y, mergeLeg, restrictLeg, castLeg]
          by_cases hl : l.val ∈ R
          · simp [hl]
          · have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp l.2).resolve_left hl
            have hnotS1 : l.val ∉ S₁ := Finset.disjoint_right.mp h12 hlS2
            simp [hl, hnotS1]
        · funext l
          dsimp only [y, mergeLeg, restrictLeg]
          by_cases hl : l.val ∈ S₁
          · simp only [hl, dite_true]
            have hnotW : l.val ∉ W := (Finset.mem_sdiff.mp l.2).2
            have hl1 := congrFun hy₁ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left C hl, hnotW⟩⟩
            have hlSW : l.val ∈ S₁ \ W := Finset.mem_sdiff.mpr ⟨hl, hnotW⟩
            simpa [restrictLeg, castLeg, mergeLeg, hlSW] using hl1
          · simp [hl, castLeg]
  | @genInv_sumOut_right S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
      ext x; simp only [evalAffRel, Set.mem_ofPred_eq]
      have hEqOut : S₁ ∪ (S₂ \ W) = (S₁ ∪ S₂) \ W := by
        ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro (h1 | ⟨h2, hW⟩)
          · exact ⟨Or.inl h1, Finset.disjoint_right.mp hWS₁ h1⟩
          · exact ⟨Or.inr h2, hW⟩
        · rintro ⟨h1 | h2, hW⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h2, hW⟩
      constructor
      · rintro ⟨y, ⟨r, c, h1, hb, h2⟩, rfl⟩
        refine ⟨r, c, ?_, hb, ⟨mergeLeg r (restrictLeg Finset.subset_union_right y), h2, ?_⟩⟩
        · convert h1 using 1; funext l; rfl
        · funext l; rfl
      · rintro ⟨r, c, h1, hb, ⟨y₂, h2, hy₂⟩⟩
        let y : LegAssign G (S₁ ∪ S₂) :=
          mergeLeg (restrictLeg Finset.subset_union_left (castLeg hEqOut.symm x))
                   (restrictLeg Finset.subset_union_right y₂)
        refine ⟨y, ⟨r, c, ?_, hb, ?_⟩, ?_⟩
        · convert h1 using 1
          funext l
          dsimp only [y, mergeLeg, restrictLeg, castLeg]
          by_cases hl : l.val ∈ S₁ <;> simp [hl]
        · convert h2 using 1
          funext l
          dsimp only [y, mergeLeg, restrictLeg]
          by_cases hl : l.val ∈ R
          · simp only [hl, dite_true]
            have hnotW : l.val ∉ W := Finset.disjoint_right.mp hWR hl
            have hrl := congrFun hy₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left S₂ hl, hnotW⟩⟩
            simpa [restrictLeg, castLeg, mergeLeg, hl] using hrl.symm
          · have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp l.2).resolve_left hl
            have hnotS1 : l.val ∉ S₁ := Finset.disjoint_right.mp h12 hlS2
            simp [hl, hnotS1]
        · funext l
          dsimp only [y, mergeLeg, restrictLeg]
          by_cases hl : l.val ∈ S₁
          · simp [hl, castLeg]
          · simp only [hl, dite_false]
            have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp (Finset.mem_sdiff.mp l.2).1).resolve_left hl
            have hnotW : l.val ∉ W := (Finset.mem_sdiff.mp l.2).2
            have hl2 := congrFun hy₂ ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_union_right R hlS2, hnotW⟩⟩
            have hnotR : l.val ∉ R := Finset.disjoint_right.mp hRS₂ hlS2
            simpa [restrictLeg, castLeg, mergeLeg, hnotR] using hl2

/-- **Refutation Corollary (`not_genInvTNEq_of_affRel_twin`):**
Any Mal'cev / affine-relation twin matching all premises while disagreeing on `fullExpr`
(one nonempty, one empty) unconditionally refutes `GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true)`! -/
theorem not_genInvTNEq_of_affRel_twin [Fintype E]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {G : L → Type} [∀ l, AddCommGroup (G l)]
    (R₁ R₂ : ∀ e : E, AffRelTensor G (inc e))
    (hM₁ : ∀ e, IsMalcev (R₁ e)) (hM₂ : ∀ e, IsMalcev (R₂ e))
    (hPrem : ∀ p ∈ Prem, evalSubAffRel inc R₁ p.1 p.2 = evalSubAffRel inc R₂ p.1 p.2)
    (hNe : evalSubAffRel inc R₁ Finset.univ ∅ ≠ evalSubAffRel inc R₂ Finset.univ ∅) :
    ¬ GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) := by
  intro hDer
  have hEq := GenInvTNEq.sound_affRel hM₁ hM₂ hPrem hDer
  unfold fullExpr at hEq
  rw [evalAffRel_subExpr inc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) false,
      evalAffRel_subExpr inc R₁ R₂ Finset.univ ∅ (Finset.empty_subset _) true] at hEq
  exact hNe hEq

end AffRelSoundness

/-! ============================================================================
    PART 4: 6-CYCLE `C₆` RECOLORING-FAILURE VS. `HyperTNEntails` WITNESS
    ============================================================================ -/

section C6RecoloringWitness

private lemma multiset_map_sum_eq_sum_toFinset (Λ : Multiset ℂ) (f : ℂ → ℂ) :
    (Λ.map f).sum = ∑ z ∈ Λ.toFinset, (Λ.count z : ℂ) * f z := by
  induction Λ using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit : ∑ z ∈ s.toFinset, ((a ::ₘ s).count z : ℂ) * f z =
          ((a ::ₘ s).count a : ℂ) * f a +
          ∑ z ∈ s.toFinset.erase a, ((a ::ₘ s).count z : ℂ) * f z :=
        (Finset.add_sum_erase s.toFinset _ ha).symm
      have hsplit2 : ∑ z ∈ s.toFinset, (s.count z : ℂ) * f z =
          (s.count a : ℂ) * f a +
          ∑ z ∈ s.toFinset.erase a, (s.count z : ℂ) * f z :=
        (Finset.add_sum_erase s.toFinset _ ha).symm
      rw [hsplit, hsplit2]
      have hrest : ∑ z ∈ s.toFinset.erase a, ((a ::ₘ s).count z : ℂ) * f z =
          ∑ z ∈ s.toFinset.erase a, (s.count z : ℂ) * f z := by
        apply Finset.sum_congr rfl; intro z hz
        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hz).1]
      rw [hrest, Multiset.count_cons_self]
      push_cast; ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self]
      have hca : s.count a = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha)
      rw [hca]
      have hrest : ∑ z ∈ s.toFinset, ((a ::ₘ s).count z : ℂ) * f z =
          ∑ z ∈ s.toFinset, (s.count z : ℂ) * f z := by
        apply Finset.sum_congr rfl; intro z hz
        have hne : z ≠ a := fun h => ha (h ▸ hz)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest]; simp

/-- **Square-and-Cube Trace Uniqueness (`trace_eq_of_sq_cube`):**
For ANY finite index type `n` and ANY two square real matrices `C, C' : Matrix n n ℝ`,
if `C ^ 2 = C' ^ 2` and `C ^ 3 = C' ^ 3`, then `C.trace = C'.trace`!
(Zero invertibility, zero rank, zero diagonalizability assumptions!) -/
theorem trace_eq_of_sq_cube {n : Type} [Fintype n] [DecidableEq n]
    (C C' : Matrix n n ℝ) (h2 : C ^ 2 = C' ^ 2) (h3 : C ^ 3 = C' ^ 3) :
    C.trace = C'.trace := by
  have hpow_ge2 : ∀ m : ℕ, 2 ≤ m → C ^ m = C' ^ m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rcases m with _ | _ | _ | k
      · omega
      · omega
      · exact h2
      · rcases k with _ | k'
        · exact h3
        · have hk : C ^ (k' + 2) = C' ^ (k' + 2) := ih (k' + 2) (by omega) (by omega)
          change C ^ ((k' + 2) + 2) = C' ^ ((k' + 2) + 2)
          rw [pow_add C (k' + 2) 2, pow_add C' (k' + 2) 2, hk, h2]
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    (Matrix.reindex e e C).map Complex.ofReal
  let B : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ :=
    (Matrix.reindex e e C').map Complex.ofReal
  have hMapPow : ∀ (M : Matrix n n ℝ) (m : ℕ),
      ((Matrix.reindex e e M).map Complex.ofReal) ^ m =
        (Matrix.reindex e e (M ^ m)).map Complex.ofReal := by
    intro M m
    induction m with
    | zero =>
      ext i j; simp [Matrix.one_apply, Matrix.reindex_apply]
      by_cases h : i = j <;> simp [h]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hAB_pow : ∀ m : ℕ, 2 ≤ m → A ^ m = B ^ m := by
    intro m hm
    show ((Matrix.reindex e e C).map Complex.ofReal) ^ m =
      ((Matrix.reindex e e C').map Complex.ofReal) ^ m
    rw [hMapPow C m, hMapPow C' m, hpow_ge2 m hm]
  obtain ⟨Λ₁, _, htr1⟩ := matrix_exists_multiset_trace_pow_eq A
  obtain ⟨Λ₂, _, htr2⟩ := matrix_exists_multiset_trace_pow_eq B
  let U : Finset ℂ := Λ₁.toFinset ∪ Λ₂.toFinset
  let S : Finset ℂ := U.erase 0
  have h0S : (0 : ℂ) ∉ S := Finset.notMem_erase 0 _
  let coeff : ℂ → ℂ := fun z => ((Λ₁.count z : ℂ) - (Λ₂.count z : ℂ)) * z
  have hMultSum : ∀ (Λ : Multiset ℂ), Λ.toFinset ⊆ U → ∀ k : ℕ, 1 ≤ k →
      (Λ.map (· ^ k)).sum = ∑ z ∈ S, (Λ.count z : ℂ) * z ^ k := by
    intro Λ hsub k hk
    have h1 := multiset_map_sum_eq_sum_toFinset Λ (fun z : ℂ => z ^ k)
    have h2 : ∑ z ∈ Λ.toFinset, (Λ.count z : ℂ) * z ^ k =
        ∑ z ∈ U, (Λ.count z : ℂ) * z ^ k := by
      apply Finset.sum_subset hsub
      intro z _ hz
      have hcz : Λ.count z = 0 := Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)
      simp [hcz]
    have h3 : ∑ z ∈ U, (Λ.count z : ℂ) * z ^ k = ∑ z ∈ S, (Λ.count z : ℂ) * z ^ k := by
      by_cases h0U : (0 : ℂ) ∈ U
      · rw [← Finset.add_sum_erase U _ h0U]
        have hk0 : k ≠ 0 := by omega
        simp [zero_pow hk0, S]
      · simp [S, Finset.erase_eq_of_notMem h0U]
    rw [h1, h2, h3]
  have hSumZero : ∀ m : ℕ, 1 ≤ m → ∑ z ∈ S, coeff z * z ^ m = 0 := by
    intro m hm
    have hterm : ∀ z ∈ S, coeff z * z ^ m =
        (Λ₁.count z : ℂ) * z ^ (m + 1) - (Λ₂.count z : ℂ) * z ^ (m + 1) := by
      intro z _; simp only [coeff, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    rw [← hMultSum Λ₁ Finset.subset_union_left (m + 1) (by omega),
        ← hMultSum Λ₂ Finset.subset_union_right (m + 1) (by omega),
        ← htr1 (m + 1) (by omega), ← htr2 (m + 1) (by omega),
        hAB_pow (m + 1) (by omega), sub_self]
  have hCoeffZero : ∀ z ∈ S, coeff z = 0 :=
    vandermonde_power_sum_zero_imp S h0S coeff hSumZero
  have hCountEq : ∀ z ∈ S, (Λ₁.count z : ℂ) = (Λ₂.count z : ℂ) := by
    intro z hz
    have hcz := hCoeffZero z hz
    have hz0 : z ≠ 0 := fun h => h0S (h ▸ hz)
    have hsub0 : (Λ₁.count z : ℂ) - (Λ₂.count z : ℂ) = 0 := (mul_eq_zero.mp hcz).resolve_right hz0
    exact sub_eq_zero.mp hsub0
  have hTrAB : A.trace = B.trace := by
    calc A.trace = (A ^ 1).trace := by rw [pow_one]
      _ = (Λ₁.map (· ^ 1)).sum := htr1 1 (le_refl 1)
      _ = ∑ z ∈ S, (Λ₁.count z : ℂ) * z ^ 1 := hMultSum Λ₁ Finset.subset_union_left 1 (le_refl 1)
      _ = ∑ z ∈ S, (Λ₂.count z : ℂ) * z ^ 1 :=
          Finset.sum_congr rfl (fun z hz => by rw [hCountEq z hz])
      _ = (Λ₂.map (· ^ 1)).sum := (hMultSum Λ₂ Finset.subset_union_right 1 (le_refl 1)).symm
      _ = (B ^ 1).trace := (htr2 1 (le_refl 1)).symm
      _ = B.trace := by rw [pow_one]
  have hTrMap : ∀ M : Matrix n n ℝ, ((Matrix.reindex e e M).map Complex.ofReal).trace = (M.trace : ℂ) := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Complex.ofReal_sum]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  rw [hTrMap C, hTrMap C'] at hTrAB
  exact Complex.ofReal_injective hTrAB

/-- Explicit domain cast helper for `Dom : Fin 6 → Type` avoiding ambiguous dependent `▸`. -/
def domCast6 {Dom : Fin 6 → Type} {i j : Fin 6} (h : i = j) (x : Dom i) : Dom j :=
  cast (congrArg Dom h) x

@[simp] lemma domCast6_rfl {Dom : Fin 6 → Type} {i : Fin 6} (x : Dom i) :
    domCast6 rfl x = x := rfl

/-- Next vertex around `C₆` with reducible definitional reduction on numerals (`c6Next 0 = 1, ..., c6Next 5 = 0`). -/
abbrev c6Next : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0

/-- 6-cycle `C₆` incidence map: factor `i : Fin 6` connects legs `i` and `c6Next i`. -/
def c6Inc : Fin 6 → Finset (Fin 6) :=
  fun i => {i, c6Next i}

/-- The 6 pure connected degree-2 premises on `C₆`:
- `P₁ = {0,1,2}` (`M₀ M₁ M₂`, open `{0, 3}`)
- `P₂ = {3,4,5,0}` (`M₃ M₄ M₅ M₀`, open `{3, 1}`)
- `P₃ = {1,2,3,4,5}` (`M₁ M₂ M₃ M₄ M₅`, open `{1, 0}`) — shared by both cycles!
- `P₄ = {0,1,2,3,4}` (`M₀ M₁ M₂ M₃ M₄`, open `{0, 5}`)
- `P₅ = {5,0,1,2,3}` (`M₅ M₀ M₁ M₂ M₃`, open `{5, 4}`)
- `P₆ = {4,5,0}` (`M₄ M₅ M₀`, open `{4, 1}`) -/
def c6Prem : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  {({0, 1, 2}, {0, 3}),
   ({3, 4, 5, 0}, {3, 1}),
   ({1, 2, 3, 4, 5}, {1, 0}),
   ({0, 1, 2, 3, 4}, {0, 5}),
   ({5, 0, 1, 2, 3}, {5, 4}),
   ({4, 5, 0}, {4, 1})}

/-- Extract the matrix `M i : Matrix (Dom i) (Dom (c6Next i)) ℝ` from a `C₆` tensor assignment `T`. -/
def c6Mat {Dom : Fin 6 → Type} (T : ∀ e : Fin 6, HNTensor Dom (c6Inc e)) (i : Fin 6) :
    Matrix (Dom i) (Dom (c6Next i)) ℝ :=
  Matrix.of fun x y => T i (fun l =>
    if h : l.val = i then domCast6 h.symm x
    else domCast6 (show c6Next i = l.val by
      have hl := l.2; simp only [c6Inc, Finset.mem_insert, Finset.mem_singleton] at hl
      exact (hl.resolve_left h).symm) y)

private lemma c6Mat_apply_eq {Dom : Fin 6 → Type} (T : ∀ e : Fin 6, HNTensor Dom (c6Inc e))
    (i : Fin 6) (x : Dom i) (y : Dom (c6Next i)) (g : LegAssign Dom (c6Inc i))
    (h1 : g ⟨i, by simp [c6Inc]⟩ = x) (h2 : g ⟨c6Next i, by simp [c6Inc]⟩ = y) :
    T i g = c6Mat T i x y := by
  have hne : c6Next i ≠ i := by fin_cases i <;> decide
  simp only [c6Mat, Matrix.of_apply]
  congr 1; funext ⟨v, hv⟩
  rcases Finset.mem_insert.mp hv with rfl | hvs
  · simp [h1]
  · have hv' : v = c6Next i := Finset.mem_singleton.mp hvs
    subst hv'; simp [hne, h2]

/-- General 3-step matrix product identity on `C₆` for any starting index `i : Fin 6`. -/
private lemma c6_sub3_eq {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensor Dom (c6Inc e)) (i : Fin 6)
    (a : Dom i) (b : Dom (c6Next (c6Next (c6Next i)))) :
    evalSubTN c6Inc T {i, c6Next i, c6Next (c6Next i)} {i, c6Next (c6Next (c6Next i))}
      (fun l =>
        if h : l.val = i then domCast6 h.symm a
        else domCast6 (show c6Next (c6Next (c6Next i)) = l.val by
          have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          exact (hl.resolve_left h).symm) b) =
    (c6Mat T i * c6Mat T (c6Next i) * c6Mat T (c6Next (c6Next i))) a b := by
  let j := c6Next i
  let k := c6Next j
  let m := c6Next k
  have hW : (({i, j, k} : Finset (Fin 6)).biUnion c6Inc) \ {i, m} = {j, k} := by
    fin_cases i <;> decide
  have hne01 : i ≠ j := by fin_cases i <;> decide
  have hne02 : i ≠ k := by fin_cases i <;> decide
  have hne12 : j ≠ k := by fin_cases i <;> decide
  have hne03 : i ≠ m := by fin_cases i <;> decide
  have h1notin : j ∉ ({i, m} : Finset (Fin 6)) := by fin_cases i <;> decide
  have h2notin : k ∉ ({i, m} : Finset (Fin 6)) := by fin_cases i <;> decide
  let eW : LegAssign Dom ((({i, j, k} : Finset (Fin 6)).biUnion c6Inc) \ {i, m}) ≃
      Dom j × Dom k :=
    { toFun := fun w => (w ⟨j, by rw [hW]; simp⟩, w ⟨k, by rw [hW]; simp⟩)
      invFun := fun p ⟨v, hv⟩ =>
        if h : v = j then domCast6 h.symm p.1
        else domCast6 (show k = v by
          have hl : v ∈ ({j, k} : Finset (Fin 6)) := by rw [← hW]; exact hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          exact (hl.resolve_left h).symm) p.2
      left_inv := fun w => by
        funext ⟨v, hv⟩
        have hv' : v ∈ ({j, k} : Finset (Fin 6)) := by rw [← hW]; exact hv
        rcases Finset.mem_insert.mp hv' with rfl | hvs
        · simp
        · have hv2 : v = k := Finset.mem_singleton.mp hvs
          subst hv2; simp [hne12.symm]
      right_inv := fun p => by cases p; simp [hne12.symm] }
  unfold evalSubTN
  rw [Fintype.sum_equiv eW _ (fun p : Dom j × Dom k =>
    c6Mat T i a p.1 * c6Mat T j p.1 p.2 * c6Mat T k p.2 b)]
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    simp only [Finset.sum_mul]; rfl
  · intro w
    have hprod : ∀ f : ↥({i, j, k} : Finset (Fin 6)) → ℝ,
        (∏ e : ({i, j, k} : Finset (Fin 6)), f e) =
          f ⟨i, by simp⟩ * f ⟨j, by simp⟩ * f ⟨k, by simp⟩ := by
      intro f
      have hU : (Finset.univ : Finset ↥({i, j, k} : Finset (Fin 6))) =
          {⟨i, by simp⟩, ⟨j, by simp⟩, ⟨k, by simp⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff] at hx ⊢; exact hx
      rw [hU, Finset.prod_insert (by simp [Subtype.mk.injEq, hne01, hne02]),
          Finset.prod_pair (by intro h; exact hne12 (congrArg Subtype.val h)), mul_assoc]
    rw [hprod]
    congr 1
    · congr 1
      · exact c6Mat_apply_eq T i a (eW w).1 _ (by simp)
          (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h1notin))
      · exact c6Mat_apply_eq T j (eW w).1 (eW w).2 _
          (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h1notin))
          (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h2notin))
    · exact c6Mat_apply_eq T k (eW w).2 b _
        (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h2notin))
        (by
          have hmem : m ∈ ({i, m} : Finset (Fin 6)) := by simp
          have hne : m ≠ i := hne03.symm
          exact (dite_eq_left_of_eq_true (eq_true hmem)).trans
            ((dite_eq_right_of_eq_false (eq_false hne)).trans (domCast6_rfl b)))

/-- 4-step matrix product identity on `C₆` for `P₂ = ({3, 4, 5, 0}, {3, 1})`. -/
private lemma c6_sub4_3_eq {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensor Dom (c6Inc e)) (a : Dom 3) (b : Dom 1) :
    evalSubTN c6Inc T {3, 4, 5, 0} {3, 1}
      (fun l =>
        if h : l.val = 3 then domCast6 h.symm a
        else domCast6 (show (1 : Fin 6) = l.val by
          have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          exact (hl.resolve_left h).symm) b) =
    (c6Mat T 3 * c6Mat T 4 * c6Mat T 5 * c6Mat T 0) a b := by
  have hW : (({3, 4, 5, 0} : Finset (Fin 6)).biUnion c6Inc) \ {3, 1} = {4, 5, 0} := by decide
  let eW : LegAssign Dom ((({3, 4, 5, 0} : Finset (Fin 6)).biUnion c6Inc) \ {3, 1}) ≃
      Dom 4 × Dom 5 × Dom 0 :=
    { toFun := fun w => (w ⟨4, by rw [hW]; simp⟩, w ⟨5, by rw [hW]; simp⟩, w ⟨0, by rw [hW]; simp⟩)
      invFun := fun p l => match l with
        | ⟨4, _⟩ => p.1
        | ⟨5, _⟩ => p.2.1
        | ⟨0, _⟩ => p.2.2
        | ⟨1, h⟩ => False.elim (by rw [hW] at h; simp at h)
        | ⟨2, h⟩ => False.elim (by rw [hW] at h; simp at h)
        | ⟨3, h⟩ => False.elim (by rw [hW] at h; simp at h)
      left_inv := fun w => by
        funext l; rcases l with ⟨j, hj⟩; fin_cases j
        · rfl
        · exact False.elim (by rw [hW] at hj; simp at hj)
        · exact False.elim (by rw [hW] at hj; simp at hj)
        · exact False.elim (by rw [hW] at hj; simp at hj)
        · rfl
        · rfl
      right_inv := fun p => by rcases p with ⟨_, _, _⟩; rfl }
  unfold evalSubTN
  rw [Fintype.sum_equiv eW _ (fun p : Dom 4 × Dom 5 × Dom 0 =>
    c6Mat T 3 a p.1 * c6Mat T 4 p.1 p.2.1 * c6Mat T 5 p.2.1 p.2.2 * c6Mat T 0 p.2.2 b)]
  · rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)]
    simp only [Matrix.mul_apply]
    trans (∑ x0 : Dom 0, (∑ x5 : Dom 5, (∑ x4 : Dom 4,
      c6Mat T 3 a x4 * c6Mat T 4 x4 x5) * c6Mat T 5 x5 x0) * c6Mat T 0 x0 b)
    · rw [Finset.sum_comm]
      trans (∑ x5 : Dom 5, ∑ x0 : Dom 0, ∑ x4 : Dom 4,
        c6Mat T 3 a x4 * c6Mat T 4 x4 x5 * c6Mat T 5 x5 x0 * c6Mat T 0 x0 b)
      · apply Finset.sum_congr rfl; intro x5 _; rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x0 _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x5 _
        rw [Finset.sum_mul, Finset.sum_mul]
    · rfl
  · intro w
    have hprod : ∀ f : ↥({3, 4, 5, 0} : Finset (Fin 6)) → ℝ,
        (∏ e : ({3, 4, 5, 0} : Finset (Fin 6)), f e) =
          f ⟨3, by simp⟩ * f ⟨4, by simp⟩ * f ⟨5, by simp⟩ * f ⟨0, by simp⟩ := by
      intro f
      have hU : (Finset.univ : Finset ↥({3, 4, 5, 0} : Finset (Fin 6))) =
          {⟨3, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩, ⟨0, by simp⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff] at hx ⊢; exact hx
      rw [hU, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
          Finset.prod_pair (by decide)]
      ring
    rw [hprod]
    have h4 : (4 : Fin 6) ∉ ({3, 1} : Finset (Fin 6)) := by decide
    have h5 : (5 : Fin 6) ∉ ({3, 1} : Finset (Fin 6)) := by decide
    have h0 : (0 : Fin 6) ∉ ({3, 1} : Finset (Fin 6)) := by decide
    congr 1
    · congr 1
      · congr 1
        · exact c6Mat_apply_eq T 3 a (eW w).1 _ (by simp) (by simp [h4, eW])
        · exact c6Mat_apply_eq T 4 (eW w).1 (eW w).2.1 _ (by simp [h4, eW]) (by simp [h5, eW])
      · exact c6Mat_apply_eq T 5 (eW w).2.1 (eW w).2.2 _ (by simp [h5, eW]) (by simp [h0, eW])
    · exact c6Mat_apply_eq T 0 (eW w).2.2 b _ (by simp [h0, eW])
        (by simp [show (1 : Fin 6) ≠ 3 by decide])

/-- General 5-step matrix product identity on `C₆` for any starting index `i : Fin 6`. -/
private lemma c6_sub5_eq {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensor Dom (c6Inc e)) (i : Fin 6)
    (a : Dom i) (b : Dom (c6Next (c6Next (c6Next (c6Next (c6Next i)))))) :
    evalSubTN c6Inc T
      {i, c6Next i, c6Next (c6Next i), c6Next (c6Next (c6Next i)), c6Next (c6Next (c6Next (c6Next i)))}
      {i, c6Next (c6Next (c6Next (c6Next (c6Next i))))}
      (fun l =>
        if h : l.val = i then domCast6 h.symm a
        else domCast6 (show c6Next (c6Next (c6Next (c6Next (c6Next i)))) = l.val by
          have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          exact (hl.resolve_left h).symm) b) =
    (c6Mat T i * c6Mat T (c6Next i) * c6Mat T (c6Next (c6Next i)) *
     c6Mat T (c6Next (c6Next (c6Next i))) * c6Mat T (c6Next (c6Next (c6Next (c6Next i))))) a b := by
  let j1 := c6Next i
  let j2 := c6Next j1
  let j3 := c6Next j2
  let j4 := c6Next j3
  let j5 := c6Next j4
  have hW : (({i, j1, j2, j3, j4} : Finset (Fin 6)).biUnion c6Inc) \ {i, j5} = {j1, j2, j3, j4} := by
    fin_cases i <;> decide
  have h1notin : j1 ∉ ({i, j5} : Finset (Fin 6)) := by fin_cases i <;> decide
  have h2notin : j2 ∉ ({i, j5} : Finset (Fin 6)) := by fin_cases i <;> decide
  have h3notin : j3 ∉ ({i, j5} : Finset (Fin 6)) := by fin_cases i <;> decide
  have h4notin : j4 ∉ ({i, j5} : Finset (Fin 6)) := by fin_cases i <;> decide
  have hne05 : i ≠ j5 := by fin_cases i <;> decide
  have hne12 : j1 ≠ j2 := by fin_cases i <;> decide
  have hne13 : j1 ≠ j3 := by fin_cases i <;> decide
  have hne14 : j1 ≠ j4 := by fin_cases i <;> decide
  have hne23 : j2 ≠ j3 := by fin_cases i <;> decide
  have hne24 : j2 ≠ j4 := by fin_cases i <;> decide
  have hne34 : j3 ≠ j4 := by fin_cases i <;> decide
  have hne01 : i ≠ j1 := by fin_cases i <;> decide
  have hne02 : i ≠ j2 := by fin_cases i <;> decide
  have hne03 : i ≠ j3 := by fin_cases i <;> decide
  have hne04 : i ≠ j4 := by fin_cases i <;> decide
  let eW : LegAssign Dom ((({i, j1, j2, j3, j4} : Finset (Fin 6)).biUnion c6Inc) \ {i, j5}) ≃
      Dom j1 × Dom j2 × Dom j3 × Dom j4 :=
    { toFun := fun w =>
        (w ⟨j1, by rw [hW]; simp⟩, w ⟨j2, by rw [hW]; simp⟩,
         w ⟨j3, by rw [hW]; simp⟩, w ⟨j4, by rw [hW]; simp⟩)
      invFun := fun p ⟨v, hv⟩ =>
        if h1 : v = j1 then domCast6 h1.symm p.1
        else if h2 : v = j2 then domCast6 h2.symm p.2.1
        else if h3 : v = j3 then domCast6 h3.symm p.2.2.1
        else domCast6 (show j4 = v by
          have hl : v ∈ ({j1, j2, j3, j4} : Finset (Fin 6)) := by rw [← hW]; exact hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl | rfl | rfl
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact absurd rfl h3
          · rfl) p.2.2.2
      left_inv := fun w => by
        funext ⟨v, hv⟩
        have hl : v ∈ ({j1, j2, j3, j4} : Finset (Fin 6)) := by rw [← hW]; exact hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · simp
        · simp [hne12.symm]
        · simp [hne13.symm, hne23.symm]
        · simp [hne14.symm, hne24.symm, hne34.symm]
      right_inv := fun p => by
        rcases p with ⟨_, _, _, _⟩
        simp [hne12.symm, hne13.symm, hne14.symm, hne23.symm, hne24.symm, hne34.symm] }
  unfold evalSubTN
  rw [Fintype.sum_equiv eW _ (fun p : Dom j1 × Dom j2 × Dom j3 × Dom j4 =>
    c6Mat T i a p.1 * c6Mat T j1 p.1 p.2.1 * c6Mat T j2 p.2.1 p.2.2.1 *
    c6Mat T j3 p.2.2.1 p.2.2.2 * c6Mat T j4 p.2.2.2 b)]
  · rw [Fintype.sum_prod_type, Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _),
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _))]
    simp only [Matrix.mul_apply]
    trans (∑ x4 : Dom j4, ∑ x3 : Dom j3, ∑ x2 : Dom j2, ∑ x1 : Dom j1,
      c6Mat T i a x1 * c6Mat T j1 x1 x2 * c6Mat T j2 x2 x3 * c6Mat T j3 x3 x4 * c6Mat T j4 x4 b)
    · rw [Finset.sum_comm]
      trans (∑ x2 : Dom j2, ∑ x3 : Dom j3, ∑ x4 : Dom j4, ∑ x1 : Dom j1,
        c6Mat T i a x1 * c6Mat T j1 x1 x2 * c6Mat T j2 x2 x3 * c6Mat T j3 x3 x4 * c6Mat T j4 x4 b)
      · apply Finset.sum_congr rfl; intro x2 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x3 _
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        trans (∑ x3 : Dom j3, ∑ x4 : Dom j4, ∑ x2 : Dom j2, ∑ x1 : Dom j1,
          c6Mat T i a x1 * c6Mat T j1 x1 x2 * c6Mat T j2 x2 x3 * c6Mat T j3 x3 x4 * c6Mat T j4 x4 b)
        · apply Finset.sum_congr rfl; intro x3 _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl; intro x4 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x3 _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x2 _
      simp only [Finset.sum_mul]; rfl
  · intro w
    have hprod : ∀ f : ↥({i, j1, j2, j3, j4} : Finset (Fin 6)) → ℝ,
        (∏ e : ({i, j1, j2, j3, j4} : Finset (Fin 6)), f e) =
          f ⟨i, by simp⟩ * f ⟨j1, by simp⟩ * f ⟨j2, by simp⟩ * f ⟨j3, by simp⟩ * f ⟨j4, by simp⟩ := by
      intro f
      have hU : (Finset.univ : Finset ↥({i, j1, j2, j3, j4} : Finset (Fin 6))) =
          {⟨i, by simp⟩, ⟨j1, by simp⟩, ⟨j2, by simp⟩, ⟨j3, by simp⟩, ⟨j4, by simp⟩} := by
        ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff] at hx ⊢; exact hx
      rw [hU, Finset.prod_insert (by simp [Subtype.mk.injEq, hne01, hne02, hne03, hne04]),
          Finset.prod_insert (by simp [Subtype.mk.injEq, hne12, hne13, hne14]),
          Finset.prod_insert (by simp [Subtype.mk.injEq, hne23, hne24]),
          Finset.prod_pair (by intro h; exact hne34 (congrArg Subtype.val h))]
      ring
    rw [hprod]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · exact c6Mat_apply_eq T i a (eW w).1 _ (by simp)
              (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h1notin))
          · exact c6Mat_apply_eq T j1 (eW w).1 (eW w).2.1 _
              (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h1notin))
              (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h2notin))
        · exact c6Mat_apply_eq T j2 (eW w).2.1 (eW w).2.2.1 _
            (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h2notin))
            (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h3notin))
      · exact c6Mat_apply_eq T j3 (eW w).2.2.1 (eW w).2.2.2 _
          (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h3notin))
          (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h4notin))
    · exact c6Mat_apply_eq T j4 (eW w).2.2.2 b _
        (by dsimp only [eW]; exact dite_eq_right_of_eq_false (eq_false h4notin))
        (by
          have hmem : j5 ∈ ({i, j5} : Finset (Fin 6)) := by simp
          have hne : j5 ≠ i := hne05.symm
          exact (dite_eq_left_of_eq_true (eq_true hmem)).trans
            ((dite_eq_right_of_eq_false (eq_false hne)).trans (domCast6_rfl b)))

private lemma c6_full_eq {Dom : Fin 6 → Type} [∀ l, Fintype (Dom l)]
    (T : ∀ e : Fin 6, HNTensor Dom (c6Inc e)) :
    evalFullTN c6Inc T ∅ emptyLegAssign =
      (c6Mat T 0 * c6Mat T 1 * c6Mat T 2 * c6Mat T 3 * c6Mat T 4 * c6Mat T 5).trace := by
  have hW : ((Finset.univ : Finset (Fin 6)).biUnion c6Inc) \ ∅ = Finset.univ := by decide
  let eW : LegAssign Dom (((Finset.univ : Finset (Fin 6)).biUnion c6Inc) \ ∅) ≃
      Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5 :=
    { toFun := fun w =>
        (w ⟨0, by rw [hW]; simp⟩, w ⟨1, by rw [hW]; simp⟩, w ⟨2, by rw [hW]; simp⟩,
         w ⟨3, by rw [hW]; simp⟩, w ⟨4, by rw [hW]; simp⟩, w ⟨5, by rw [hW]; simp⟩)
      invFun := fun p l => match l with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2.1
        | ⟨3, _⟩ => p.2.2.2.1
        | ⟨4, _⟩ => p.2.2.2.2.1
        | ⟨5, _⟩ => p.2.2.2.2.2
      left_inv := fun w => by funext l; rcases l with ⟨j, hj⟩; fin_cases j <;> rfl
      right_inv := fun p => by rcases p with ⟨_, _, _, _, _, _⟩; rfl }
  unfold evalFullTN evalSubTN
  rw [Fintype.sum_equiv eW _ (fun p : Dom 0 × Dom 1 × Dom 2 × Dom 3 × Dom 4 × Dom 5 =>
    c6Mat T 0 p.1 p.2.1 * c6Mat T 1 p.2.1 p.2.2.1 * c6Mat T 2 p.2.2.1 p.2.2.2.1 *
    c6Mat T 3 p.2.2.2.1 p.2.2.2.2.1 * c6Mat T 4 p.2.2.2.2.1 p.2.2.2.2.2 * c6Mat T 5 p.2.2.2.2.2 p.1)]
  · rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro x0 _
    rw [Fintype.sum_prod_type,
        Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _),
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)),
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
          Finset.sum_congr rfl (fun _ _ => Fintype.sum_prod_type _)))]
    trans (∑ x5 : Dom 5, ∑ x4 : Dom 4, ∑ x3 : Dom 3, ∑ x2 : Dom 2, ∑ x1 : Dom 1,
      c6Mat T 0 x0 x1 * c6Mat T 1 x1 x2 * c6Mat T 2 x2 x3 * c6Mat T 3 x3 x4 *
      c6Mat T 4 x4 x5 * c6Mat T 5 x5 x0)
    · rw [Finset.sum_comm]
      trans (∑ x2 : Dom 2, ∑ x3 : Dom 3, ∑ x4 : Dom 4, ∑ x5 : Dom 5, ∑ x1 : Dom 1,
        c6Mat T 0 x0 x1 * c6Mat T 1 x1 x2 * c6Mat T 2 x2 x3 * c6Mat T 3 x3 x4 *
        c6Mat T 4 x4 x5 * c6Mat T 5 x5 x0)
      · apply Finset.sum_congr rfl; intro x2 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x3 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x4 _
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        trans (∑ x3 : Dom 3, ∑ x4 : Dom 4, ∑ x5 : Dom 5, ∑ x2 : Dom 2, ∑ x1 : Dom 1,
          c6Mat T 0 x0 x1 * c6Mat T 1 x1 x2 * c6Mat T 2 x2 x3 * c6Mat T 3 x3 x4 *
          c6Mat T 4 x4 x5 * c6Mat T 5 x5 x0)
        · apply Finset.sum_congr rfl; intro x3 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x4 _
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          trans (∑ x4 : Dom 4, ∑ x5 : Dom 5, ∑ x3 : Dom 3, ∑ x2 : Dom 2, ∑ x1 : Dom 1,
            c6Mat T 0 x0 x1 * c6Mat T 1 x1 x2 * c6Mat T 2 x2 x3 * c6Mat T 3 x3 x4 *
            c6Mat T 4 x4 x5 * c6Mat T 5 x5 x0)
          · apply Finset.sum_congr rfl; intro x4 _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
    · apply Finset.sum_congr rfl; intro x5 _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x4 _
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x3 _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x2 _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  · intro w
    have hprod : ∀ f : ↥(Finset.univ : Finset (Fin 6)) → ℝ,
        (∏ e : (Finset.univ : Finset (Fin 6)), f e) =
          f ⟨0, Finset.mem_univ _⟩ * f ⟨1, Finset.mem_univ _⟩ * f ⟨2, Finset.mem_univ _⟩ *
          f ⟨3, Finset.mem_univ _⟩ * f ⟨4, Finset.mem_univ _⟩ * f ⟨5, Finset.mem_univ _⟩ := by
      intro f
      have : (∏ e : (Finset.univ : Finset (Fin 6)), f e) = ∏ e : Fin 6, f ⟨e, Finset.mem_univ _⟩ :=
        Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)) _ _ (fun _ => rfl)
      rw [this, Fin.prod_univ_six]
    rw [hprod]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · exact c6Mat_apply_eq T 0 (eW w).1 (eW w).2.1 _ (by simp [eW]) (by simp [eW])
            · exact c6Mat_apply_eq T 1 (eW w).2.1 (eW w).2.2.1 _ (by simp [eW]) (by simp [eW])
          · exact c6Mat_apply_eq T 2 (eW w).2.2.1 (eW w).2.2.2.1 _ (by simp [eW]) (by simp [eW])
        · exact c6Mat_apply_eq T 3 (eW w).2.2.2.1 (eW w).2.2.2.2.1 _ (by simp [eW]) (by simp [eW])
      · exact c6Mat_apply_eq T 4 (eW w).2.2.2.2.1 (eW w).2.2.2.2.2 _ (by simp [eW]) (by simp [eW])
    · exact c6Mat_apply_eq T 5 (eW w).2.2.2.2.2 (eW w).1 _ (by simp [eW]) (by simp [eW])

/-- **HEADLINE THEOREM 4A — `C₆` Entailment Holds Universally (`c6_hyperTNEntails`):**
On the pure, connected, boundary-closed degree-2 6-cycle `C₆` with the 6 premises `c6Prem`,
`C₁² = C₂²` and `C₁³ = C₂³` hold at basepoint `0`, forcing `Tr(C₁) = Tr(C₂)` over ALL finite
leg domains (`HyperTNEntails c6Inc c6Prem`, and hence `HyperTNEntailsK ℂ c6Inc c6Prem` via
`anyDeg_hyperTNEntails_iff_complex`!). -/
theorem c6_hyperTNEntails : HyperTNEntails c6Inc c6Prem := by
  intro Dom _ _ T₁ T₂ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, c6_full_eq T₁, c6_full_eq T₂]
  have hP1 : c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 = c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2 := by
    ext a b
    rw [← c6_sub3_eq T₁ 0 a b, ← c6_sub3_eq T₂ 0 a b, hPrem ({0, 1, 2}, {0, 3}) (by simp [c6Prem])]
  have hP2 : c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5 * c6Mat T₁ 0 =
             c6Mat T₂ 3 * c6Mat T₂ 4 * c6Mat T₂ 5 * c6Mat T₂ 0 := by
    ext a b
    rw [← c6_sub4_3_eq T₁ a b, ← c6_sub4_3_eq T₂ a b, hPrem ({3, 4, 5, 0}, {3, 1}) (by simp [c6Prem])]
  have hP3 : c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5 =
             c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 * c6Mat T₂ 4 * c6Mat T₂ 5 := by
    ext a b
    rw [← c6_sub5_eq T₁ 1 a b, ← c6_sub5_eq T₂ 1 a b, hPrem ({1, 2, 3, 4, 5}, {1, 0}) (by simp [c6Prem])]
  have hP4 : c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 =
             c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 * c6Mat T₂ 4 := by
    ext a b
    rw [← c6_sub5_eq T₁ 0 a b, ← c6_sub5_eq T₂ 0 a b, hPrem ({0, 1, 2, 3, 4}, {0, 5}) (by simp [c6Prem])]
  have hP5 : c6Mat T₁ 5 * c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 =
             c6Mat T₂ 5 * c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 := by
    ext a b
    rw [← c6_sub5_eq T₁ 5 a b, ← c6_sub5_eq T₂ 5 a b, hPrem ({5, 0, 1, 2, 3}, {5, 4}) (by simp [c6Prem])]
  have hP6 : c6Mat T₁ 4 * c6Mat T₁ 5 * c6Mat T₁ 0 = c6Mat T₂ 4 * c6Mat T₂ 5 * c6Mat T₂ 0 := by
    ext a b
    rw [← c6_sub3_eq T₁ 4 a b, ← c6_sub3_eq T₂ 4 a b, hPrem ({4, 5, 0}, {4, 1}) (by simp [c6Prem])]
  set C₁ := c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5
  set C₂ := c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 * c6Mat T₂ 4 * c6Mat T₂ 5
  have hSq : C₁ ^ 2 = C₂ ^ 2 := by
    simp only [sq, C₁, C₂]
    calc (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5) *
         (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5)
        = (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2) *
          (c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5 * c6Mat T₁ 0) *
          (c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5) := by
          simp only [Matrix.mul_assoc]
      _ = (c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2) *
          (c6Mat T₂ 3 * c6Mat T₂ 4 * c6Mat T₂ 5 * c6Mat T₂ 0) *
          (c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 * c6Mat T₂ 4 * c6Mat T₂ 5) := by rw [hP1, hP2, hP3]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hCb : C₁ ^ 3 = C₂ ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul, C₁, C₂]
    calc (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5) *
         (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5) *
         (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5)
        = (c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4) *
          (c6Mat T₁ 5 * c6Mat T₁ 0 * c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3) *
          (c6Mat T₁ 4 * c6Mat T₁ 5 * c6Mat T₁ 0) *
          (c6Mat T₁ 1 * c6Mat T₁ 2 * c6Mat T₁ 3 * c6Mat T₁ 4 * c6Mat T₁ 5) := by
          simp only [Matrix.mul_assoc]
      _ = (c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 * c6Mat T₂ 4) *
          (c6Mat T₂ 5 * c6Mat T₂ 0 * c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3) *
          (c6Mat T₂ 4 * c6Mat T₂ 5 * c6Mat T₂ 0) *
          (c6Mat T₂ 1 * c6Mat T₂ 2 * c6Mat T₂ 3 * c6Mat T₂ 4 * c6Mat T₂ 5) := by
          rw [hP4, hP5, hP6, hP3]
      _ = _ := by simp only [Matrix.mul_assoc]
  exact trace_eq_of_sq_cube C₁ C₂ hSq hCb

/-- Monochromatic premise-flip step on `{false, true}^6` for the 6 `C₆` premises. -/
def c6FlipStep (s t : Fin 6 → Bool) : Prop :=
  ∃ p ∈ c6Prem, (∀ e ∈ p.1, ∀ e' ∈ p.1, s e = s e') ∧
    ∀ e : Fin 6, t e = if e ∈ p.1 then !(s e) else s e

/-- Encode a coloring `s : Fin 6 → Bool` as a 6-bit mask in `Fin 64`. -/
def c6StateCode (s : Fin 6 → Bool) : Fin 64 :=
  ⟨(if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0) +
   (if s 3 then 8 else 0) + (if s 4 then 16 else 0) + (if s 5 then 32 else 0), by
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> cases s 4 <;> cases s 5 <;> decide⟩

/-- The exact 11-element invariant component of `0` (`all-false`) under `c6FlipStep` (out of 64 states),
strictly omitting `63` (`all-true`)! -/
def c6ReachMasks : Finset (Fin 64) :=
  {0, 7, 8, 15, 24, 31, 40, 47, 49, 57, 62}

private def c6PremMasks : List (Fin 64) :=
  [7, 57, 62, 31, 47, 49]

private def c6CanFlipMask (s m : Fin 64) : Bool :=
  (s.val &&& m.val == 0) || (s.val &&& m.val == m.val)

private def fin64Xor (s m : Fin 64) : Fin 64 :=
  ⟨s.val ^^^ m.val, Nat.xor_lt_two_pow (n := 6) s.isLt m.isLt⟩

private lemma c6ReachMasks_closed :
    ∀ s ∈ c6ReachMasks, ∀ m ∈ c6PremMasks,
      c6CanFlipMask s m = true → fin64Xor s m ∈ c6ReachMasks := by
  decide

/-- Decode a 6-bit mask `n : Fin 64` back to `Fin 6 → Bool`. -/
private def c6Decode (n : Fin 64) (i : Fin 6) : Bool :=
  ((n.val >>> i.val) &&& 1) == 1

private lemma c6Decode_c6StateCode (s : Fin 6 → Bool) :
    c6Decode (c6StateCode s) = s := by
  funext i
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;>
    cases h3 : s 3 <;> cases h4 : s 4 <;> cases h5 : s 5 <;>
    fin_cases i <;> simp [c6Decode, c6StateCode, h0, h1, h2, h3, h4, h5]

private lemma c6StateCode_c6Decode (n : Fin 64) :
    c6StateCode (c6Decode n) = n := by
  revert n; decide

private lemma c6Mask_bit_eq (p : Finset (Fin 6) × Finset (Fin 6)) (hp : p ∈ c6Prem) :
    ∃ m ∈ c6PremMasks, ∀ e : Fin 6, (e ∈ p.1) ↔ (c6Decode m e = true) := by
  simp only [c6Prem, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨57, by decide, by decide⟩
  · exact ⟨62, by decide, by decide⟩
  · exact ⟨31, by decide, by decide⟩
  · exact ⟨47, by decide, by decide⟩
  · exact ⟨49, by decide, by decide⟩

private lemma c6Flip_via_fin64 :
    ∀ (n : Fin 64) (m : Fin 64), m ∈ c6PremMasks →
      (∀ e : Fin 6, ∀ e' : Fin 6, c6Decode m e = true → c6Decode m e' = true →
        c6Decode n e = c6Decode n e') →
      c6CanFlipMask n m = true ∧
        c6StateCode (fun e => if c6Decode m e = true then !(c6Decode n e) else c6Decode n e) =
          fin64Xor n m := by
  decide

private lemma c6StateCode_flip (s : Fin 6 → Bool) (p : Finset (Fin 6) × Finset (Fin 6))
    (hp : p ∈ c6Prem) (hmono : ∀ e ∈ p.1, ∀ e' ∈ p.1, s e = s e') :
    ∃ m ∈ c6PremMasks, c6CanFlipMask (c6StateCode s) m = true ∧
      c6StateCode (fun e => if e ∈ p.1 then !(s e) else s e) = fin64Xor (c6StateCode s) m := by
  obtain ⟨m, hm, hbit⟩ := c6Mask_bit_eq p hp
  have hdec := c6Decode_c6StateCode s
  have hmono' : ∀ e : Fin 6, ∀ e' : Fin 6, c6Decode m e = true → c6Decode m e' = true →
      c6Decode (c6StateCode s) e = c6Decode (c6StateCode s) e' := by
    intro e e' he he'
    rw [hdec]
    exact hmono e ((hbit e).mpr he) e' ((hbit e').mpr he')
  obtain ⟨hcan, hcode⟩ := c6Flip_via_fin64 (c6StateCode s) m hm hmono'
  refine ⟨m, hm, hcan, ?_⟩
  have hfun : (fun e : Fin 6 => if e ∈ p.1 then !(s e) else s e) =
      (fun e : Fin 6 => if c6Decode m e = true then !(c6Decode (c6StateCode s) e) else c6Decode (c6StateCode s) e) := by
    funext e
    rw [hdec]
    by_cases he : c6Decode m e = true
    · simp [he, (hbit e).mpr he]
    · have hnot : e ∉ p.1 := fun h => he ((hbit e).mp h)
      simp [he, hnot]
  rw [hfun, hcode]

/-- **HEADLINE THEOREM 4B — `C₆` Graph-Recoloring Disconnectedness (`c6_recoloring_disconnected`):**
The monochromatic premise-flip recoloring relation `c6FlipStep` on `{false, true}^6` NEVER connects
`all-false` to `all-true` (its reachable component is trapped inside the 11-state invariant
`c6ReachMasks`, strictly omitting `63 = all-true`)! Combined with `c6_hyperTNEntails`, this
strictly separates `HyperTNEntails` from Brauer graph-recoloring on pure connected degree-2 tensor
networks and witnesses unbounded Hilbert Nullstellensatz exponent `k_min(n) > n`! -/
theorem c6_recoloring_disconnected :
    ¬ Relation.ReflTransGen c6FlipStep (fun _ => false) (fun _ => true) := by
  intro hReach
  have hInv : ∀ s t, Relation.ReflTransGen c6FlipStep s t →
      c6StateCode s ∈ c6ReachMasks → c6StateCode t ∈ c6ReachMasks := by
    intro s t hr
    induction hr with
    | refl => exact id
    | @tail b c _ hbc ih =>
      intro hs
      have hb := ih hs
      rcases hbc with ⟨p, hp, hmono, ht⟩
      have htfun : c = (fun e => if e ∈ p.1 then !(b e) else b e) := funext ht
      rw [htfun]
      obtain ⟨m, hm, hcan, hcode⟩ := c6StateCode_flip b p hp hmono
      rw [hcode]
      exact c6ReachMasks_closed (c6StateCode b) hb m hm hcan
  have hStart : c6StateCode (fun _ => false) ∈ c6ReachMasks := by decide
  have hEnd := hInv _ _ hReach hStart
  have hNotEnd : c6StateCode (fun _ => true) ∉ c6ReachMasks := by decide
  exact hNotEnd hEnd

end C6RecoloringWitness

end TCRealificationAndAffRel
end Causality

