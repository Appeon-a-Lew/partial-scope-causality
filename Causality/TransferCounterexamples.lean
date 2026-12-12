import Causality.TransferCalculus
import Mathlib.Data.Rat.BigOperators

/-!
# Exact Non-Identifiability Certificates for the Track-1 Transfer Calculus (4-node collider)

The Track-1 sweep (`research/track1_general_target_report.md`) certified many TC-non-derivable
instances non-identifiable only numerically or by exact symmetries in Python. This file turns three
of these certificates into machine-checked refutations on the Markovian collider
`A, B, C → D` (`collider4Graph`, vertices `0, 1, 2 → 3`), all on **binary** domains and with
**strictly positive** models with rational CPDs.

## Method
* `Col4Tab`: rational binary CPD tables `pA, pB, pC, K(d | a, b, c)`.
* `mkCol4 t h`: the corresponding `CausalModel collider4Graph (binObsDom (Fin 4))`; it is
  strictly positive (`mkCol4_pos`).
* `mkCol4_QXY`: every `QXY X Y` of the model is the cast of an explicit computable rational
  sum `Col4Tab.qxy`, parametric in `X, Y`.
* `not_PGIdentifiableOn_of_tabs`: two valid tables that agree (in `ℚ`) on every input and differ
  on the target refute `PGIdentifiableOn` on binary domains. The agreement and the disagreement
  are finite rational computations, closed by `decide +kernel` (kernel evaluation; no
  `native_decide`, no extra axioms).

## Main results
* `g14_not_PGIdentifiable`: the `exact_g14.py` residue. From the nine inputs
  `{P_BCD(A), P_BC(D), P_AC(D), P_C(D), P_AB(D), P_B(D), P(D), P_C(AD), P_B(AD)}` the target
  `P_A(D)` is **not** identifiable, although the Jacobian oracle found it generically identifiable
  on every tested domain and TC does not derive it (`P_A(D)(0,0) = 9/16` versus `87/160`).
* `collider4_drop_PC_not_PGIdentifiable` (K6 torus): `{P_AB(D), P_AC(D), P_BC(D)}` does not
  identify `P(D)`. Parity model `K = 1/2 + ε χ(a)χ(b)χ(c)χ(d)`, `P(x) = (1 + m χ(x))/2`: the inputs
  see only `ε m`, the target sees `ε m³`, and `(ε, m) ↦ (2ε, m/2)` preserves the inputs.
* `collider4_drop_one_not_PGIdentifiable`: all four drop-one subfamilies of
  `collider4Inputs` fail (torus certificates), so the 5-flip transfer
  `collider4_five_flip_identifiable` needs all four inputs.
* `collider4_signflip_not_PGIdentifiable` (K6 sign flip): `{P_ABC(D), P_C(D), P_B(D), P_A(D)}`
  does not identify `P(D)`. The inputs see `ε`, `ε m_A m_B`, `ε m_A m_C`, `ε m_B m_C`; the target
  sees `ε m_A m_B m_C`, and `m ↦ -m` flips it. This is a discrete ambiguity with no Jacobian
  rank deficit. It is exactly the K6-sign maximal pair (sweep instance 7).
* `k7c5_not_PGIdentifiable`: a rationalised K7 witness (sweep instance 5): `P(BD)` is not
  identifiable from `{P_ACD(B), P_BC(D), P_AC(D), P_C(D), P_AB(D), P_A(D), P(D), P_C(BD),
  P_A(BD)}`.
-/

open scoped BigOperators

namespace Causality
namespace TransferCounterexamples

open CausalModel PartialScope TransferCalculus

/-! ### Rational binary models on the collider -/

/-- Rational CPD tables for the binary collider `A, B, C → D`: `pA a = P(A = a)`, …,
    `K a b c d = P(D = d | A = a, B = b, C = c)`. -/
structure Col4Tab where
  pA : Bool → ℚ
  pB : Bool → ℚ
  pC : Bool → ℚ
  K : Bool → Bool → Bool → Bool → ℚ

namespace Col4Tab

/-- Strict positivity and normalisation of all CPD entries (a decidable statement). -/
def Valid (t : Col4Tab) : Prop :=
  (∀ a, 0 < t.pA a) ∧ t.pA false + t.pA true = 1 ∧
  (∀ b, 0 < t.pB b) ∧ t.pB false + t.pB true = 1 ∧
  (∀ c, 0 < t.pC c) ∧ t.pC false + t.pC true = 1 ∧
  (∀ a b c d, 0 < t.K a b c d) ∧ (∀ a b c, t.K a b c false + t.K a b c true = 1)

instance (t : Col4Tab) : Decidable t.Valid := by unfold Valid; infer_instance

/-- The CPD of vertex `v`, evaluated at an assignment `o`. -/
def cpd (t : Col4Tab) (v : Fin 4) (o : Fin 4 → Bool) : ℚ :=
  match v with
  | ⟨0, _⟩ => t.pA (o 0)
  | ⟨1, _⟩ => t.pB (o 1)
  | ⟨2, _⟩ => t.pC (o 2)
  | ⟨3, _⟩ => t.K (o 0) (o 1) (o 2) (o 3)

/-- The rational value of `Q(X, Y) = P_Y(X)`: sum over all assignments that agree with `obs` on
    `X ∪ Y` of the product of the CPDs of the non-intervened vertices `V \ Y`. -/
def qxy (t : Col4Tab) (X Y : Finset (Fin 4)) (obs : Fin 4 → Bool) : ℚ :=
  ∑ o ∈ Finset.univ.filter (fun o : Fin 4 → Bool => ∀ v ∈ X ∪ Y, o v = obs v),
    ∏ v ∈ Finset.univ \ Y, t.cpd v o

end Col4Tab

lemma collider4_dir_03 : collider4Graph.dir 0 3 := Or.inl ⟨rfl, rfl⟩
lemma collider4_dir_13 : collider4Graph.dir 1 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
lemma collider4_dir_23 : collider4Graph.dir 2 3 := Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- The strictly positive binary collider model with rational CPD tables `t`. -/
noncomputable def mkCol4 (t : Col4Tab) (h : t.Valid) :
    CausalModel collider4Graph (binObsDom (Fin 4)) where
  DomU u := u.elim
  finU u := u.elim
  decU u := u.elim
  nonemptyU u := u.elim
  pU u := u.elim
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v obs _ := (t.cpd v obs : ℝ)
  pV_nonneg v obs _ := by
    obtain ⟨hA, -, hB, -, hC, -, hK, -⟩ := h
    have : 0 < t.cpd v obs := by
      fin_cases v
      · exact hA _
      · exact hB _
      · exact hC _
      · exact hK _ _ _ _
    exact_mod_cast this.le
  pV_local v obs₁ obs₂ _ _ hv hpa _ := by
    fin_cases v
    · have h0 : obs₁ 0 = obs₂ 0 := hv
      simp only [Col4Tab.cpd]; rw [h0]
    · have h1 : obs₁ 1 = obs₂ 1 := hv
      simp only [Col4Tab.cpd]; rw [h1]
    · have h2 : obs₁ 2 = obs₂ 2 := hv
      simp only [Col4Tab.cpd]; rw [h2]
    · have h3 : obs₁ 3 = obs₂ 3 := hv
      simp only [Col4Tab.cpd]
      rw [hpa 0 collider4_dir_03, hpa 1 collider4_dir_13, hpa 2 collider4_dir_23, h3]
  pV_sum_one v obs _ := by
    obtain ⟨-, hA, -, hB, -, hC, -, hK⟩ := h
    rw [Fintype.sum_bool]
    fin_cases v
    · simp only [Col4Tab.cpd]
      rw [add_comm]; exact_mod_cast hA
    · simp only [Col4Tab.cpd]
      rw [add_comm]; exact_mod_cast hB
    · simp only [Col4Tab.cpd]
      rw [add_comm]; exact_mod_cast hC
    · simp only [Col4Tab.cpd]
      rw [add_comm]; exact_mod_cast hK _ _ _

/-- The c-factor of `mkCol4` is the cast of the rational product of CPDs. -/
lemma mkCol4_Q (t : Col4Tab) (h : t.Valid) (S : Finset (Fin 4)) (obs : Fin 4 → Bool) :
    (mkCol4 t h).Q S obs = ((∏ v ∈ S, t.cpd v obs : ℚ) : ℝ) := by
  unfold CausalModel.Q
  rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Rat.cast_prod]
  rfl

/-- **Evaluation lemma**: every partial-scope query of `mkCol4 t h` is the rational `t.qxy`. -/
lemma mkCol4_QXY (t : Col4Tab) (h : t.Valid) (X Y : Finset (Fin 4)) (obs : Fin 4 → Bool) :
    (mkCol4 t h).QXY X Y obs = (t.qxy X Y obs : ℝ) := by
  unfold CausalModel.QXY Col4Tab.qxy
  rw [Rat.cast_sum]
  refine Finset.sum_congr ?_ (fun o _ => mkCol4_Q t h _ o)
  ext o
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, AgreeOn]

lemma mkCol4_pos (t : Col4Tab) (h : t.Valid) : (mkCol4 t h).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [mkCol4_Q]
  obtain ⟨hA, -, hB, -, hC, -, hK, -⟩ := h
  have : 0 < ∏ v ∈ (Finset.univ : Finset (Fin 4)), t.cpd v obs := by
    apply Finset.prod_pos
    intro v _
    fin_cases v
    · exact hA _
    · exact hB _
    · exact hC _
    · exact hK _ _ _ _
  exact_mod_cast this

/-- **Refutation principle**: two valid rational tables that agree on every input and differ on
    the target refute binary-domain identifiability on the collider. -/
theorem not_PGIdentifiableOn_of_tabs (t₁ t₂ : Col4Tab) (h₁ : t₁.Valid) (h₂ : t₂.Valid)
    (𝒟 : Finset (Finset (Fin 4) × Finset (Fin 4))) (X Y : Finset (Fin 4))
    (hagree : ∀ p ∈ 𝒟, ∀ obs, t₁.qxy p.1 p.2 obs = t₂.qxy p.1 p.2 obs)
    (hdiff : ∃ obs, t₁.qxy X Y obs ≠ t₂.qxy X Y obs) :
    ¬ PGIdentifiableOn collider4Graph (binObsDom (Fin 4)) 𝒟 X Y := by
  intro hid
  obtain ⟨obs, hne⟩ := hdiff
  have h := hid (mkCol4 t₁ h₁) (mkCol4 t₂ h₂) (mkCol4_pos t₁ h₁) (mkCol4_pos t₂ h₂)
    (fun p hp o => by rw [mkCol4_QXY, mkCol4_QXY, hagree p hp o]) obs
  rw [mkCol4_QXY, mkCol4_QXY] at h
  exact hne (by exact_mod_cast h)

/-- Binary-domain non-identifiability implies non-identifiability over all finite domains. -/
lemma not_PGIdentifiable_of_On {𝒟 : Finset (Finset (Fin 4) × Finset (Fin 4))}
    {X Y : Finset (Fin 4)}
    (h : ¬ PGIdentifiableOn collider4Graph (binObsDom (Fin 4)) 𝒟 X Y) :
    ¬ PGIdentifiable collider4Graph 𝒟 X Y :=
  fun hid => h (hid _)

/-- The binary character `χ(x) = (-1)^x`. -/
def chi (b : Bool) : ℚ := if b then -1 else 1

/-- The biased binary marginal `(1 + m χ(x)) / 2`. -/
def biased (m : ℚ) (x : Bool) : ℚ := (1 + m * chi x) / 2

/-! ### 1. The `exact_g14` residue (character model, not a monomial orbit) -/

/-- `exact_g14.py`: `A` uniform, `B, C` biased with amplitudes `mB, mC`,
    `K = 1/2 + χ(d)χ(a)[x χ(b) + y χ(c) + e χ(b)χ(c)]`. -/
def g14Tab (mB mC x y e : ℚ) : Col4Tab where
  pA := biased 0
  pB := biased mB
  pC := biased mC
  K a b c d := 1 / 2 + chi d * chi a * (x * chi b + y * chi c + e * chi b * chi c)

/-- Model 1: `(mB, mC, x, y, e) = (1/2, 1/2, 1/20, 1/20, 1/20)`. -/
def g14M1 : Col4Tab := g14Tab (1 / 2) (1 / 2) (1 / 20) (1 / 20) (1 / 20)
/-- Model 2: `(mB, mC, x, y, e) = (1/4, 1/4, 1/10, 1/10, -1/10)`. -/
def g14M2 : Col4Tab := g14Tab (1 / 4) (1 / 4) (1 / 10) (1 / 10) (-1 / 10)

/-- The nine inputs `{P_BCD(A), P_BC(D), P_AC(D), P_C(D), P_AB(D), P_B(D), P(D), P_C(AD), P_B(AD)}`
    as pairs `(X, Y)` with `P_Y(X) = QXY X Y`. -/
def g14Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0}, {1, 2, 3}), ({3}, {1, 2}), ({3}, {0, 2}), ({3}, {2}), ({3}, {0, 1}), ({3}, {1}),
   ({3}, ∅), ({0, 3}, {2}), ({0, 3}, {1})}

lemma g14M1_valid : g14M1.Valid := by decide +kernel
lemma g14M2_valid : g14M2.Valid := by decide +kernel

lemma g14_agree : ∀ p ∈ g14Inputs, ∀ obs, g14M1.qxy p.1 p.2 obs = g14M2.qxy p.1 p.2 obs := by
  decide +kernel

/-- `P_A(D)(A = 0, D = 0)` is `9/16` in model 1 and `87/160` in model 2. -/
lemma g14_target_values :
    g14M1.qxy {3} {0} (fun _ => false) = 9 / 16 ∧ g14M2.qxy {3} {0} (fun _ => false) = 87 / 160 := by
  decide +kernel

/-- **The `exact_g14` counterexample.** On binary domains, two strictly positive rational models
    of the collider agree on all nine inputs of `g14Inputs` but not on `P_A(D)`. -/
theorem g14_not_PGIdentifiableOn :
    ¬ PGIdentifiableOn collider4Graph (binObsDom (Fin 4)) g14Inputs ({3} : Finset (Fin 4)) {0} :=
  not_PGIdentifiableOn_of_tabs g14M1 g14M2 g14M1_valid g14M2_valid _ _ _ g14_agree
    ⟨fun _ => false, by rw [g14_target_values.1, g14_target_values.2]; norm_num⟩

theorem g14_not_PGIdentifiable :
    ¬ PGIdentifiable collider4Graph g14Inputs ({3} : Finset (Fin 4)) {0} :=
  not_PGIdentifiable_of_On g14_not_PGIdentifiableOn

/-! ### 2. K6 torus certificates: the drop-one subfamilies of the 5-flip instance -/

/-- Parity/character model with biased roots `mA, mB, mC` and
    `K = 1/2 + χ(d)[ε χ(a)χ(b)χ(c) + εAB χ(a)χ(b) + εAC χ(a)χ(c) + εBC χ(b)χ(c)]`. -/
def parTab (mA mB mC e eAB eAC eBC : ℚ) : Col4Tab where
  pA := biased mA
  pB := biased mB
  pC := biased mC
  K a b c d := 1 / 2 + chi d * (e * chi a * chi b * chi c + eAB * chi a * chi b +
    eAC * chi a * chi c + eBC * chi b * chi c)

/-! In `K = 1/2 + ε χ(a)χ(b)χ(c)χ(d)` with `P(x) = (1 + m_x χ(x))/2` the four inputs of
`collider4Inputs` see the monomials `P_BC(D) : ε mA`, `P_AC(D) : ε mB`, `P_AB(D) : ε mC`,
`P_C(D) : ε mA mB`, and the target `P(D)` sees `ε mA mB mC`. For each drop-one subfamily a torus
`θ ↦ 2^w θ` with integer weights `w` orthogonal to the kept monomials and not to the target one
gives an exact pair (here always `t = 2`):
* drop `P_C(D)`:  `w(ε, mA, mB, mC) = (1, -1, -1, -1)`, target weight `-2`;
* drop `P_AB(D)`: `w = (0, 0, 0, -1)`, target weight `-1`;
* drop `P_AC(D)`: `w = (1, -1, 0, -1)`, target weight `-1`;
* drop `P_BC(D)`: `w = (1, 0, -1, -1)`, target weight `-1`. -/

def dropC_M1 : Col4Tab := parTab (1 / 2) (1 / 2) (1 / 2) (1 / 8) 0 0 0
def dropC_M2 : Col4Tab := parTab (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 0 0
/-- `{P_BC(D), P_AC(D), P_AB(D)}` (the 3-input collider). -/
def dropC_Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({3}, {1, 2}), ({3}, {0, 2}), ({3}, {0, 1})}

def dropAB_M1 : Col4Tab := parTab (1 / 2) (1 / 2) (1 / 2) (1 / 4) 0 0 0
def dropAB_M2 : Col4Tab := parTab (1 / 2) (1 / 2) (1 / 4) (1 / 4) 0 0 0
/-- `{P_BC(D), P_AC(D), P_C(D)}`. -/
def dropAB_Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({3}, {1, 2}), ({3}, {0, 2}), ({3}, {2})}

def dropAC_M1 : Col4Tab := parTab (1 / 2) (1 / 2) (1 / 2) (1 / 8) 0 0 0
def dropAC_M2 : Col4Tab := parTab (1 / 4) (1 / 2) (1 / 4) (1 / 4) 0 0 0
/-- `{P_BC(D), P_C(D), P_AB(D)}`. -/
def dropAC_Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({3}, {1, 2}), ({3}, {2}), ({3}, {0, 1})}

def dropBC_M1 : Col4Tab := parTab (1 / 2) (1 / 2) (1 / 2) (1 / 8) 0 0 0
def dropBC_M2 : Col4Tab := parTab (1 / 2) (1 / 4) (1 / 4) (1 / 4) 0 0 0
/-- `{P_AC(D), P_C(D), P_AB(D)}`. -/
def dropBC_Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({3}, {0, 2}), ({3}, {2}), ({3}, {0, 1})}

lemma dropC_valid : dropC_M1.Valid ∧ dropC_M2.Valid := by decide +kernel
lemma dropAB_valid : dropAB_M1.Valid ∧ dropAB_M2.Valid := by decide +kernel
lemma dropAC_valid : dropAC_M1.Valid ∧ dropAC_M2.Valid := by decide +kernel
lemma dropBC_valid : dropBC_M1.Valid ∧ dropBC_M2.Valid := by decide +kernel

lemma dropC_agree :
    ∀ p ∈ dropC_Inputs, ∀ obs, dropC_M1.qxy p.1 p.2 obs = dropC_M2.qxy p.1 p.2 obs := by
  decide +kernel
lemma dropAB_agree :
    ∀ p ∈ dropAB_Inputs, ∀ obs, dropAB_M1.qxy p.1 p.2 obs = dropAB_M2.qxy p.1 p.2 obs := by
  decide +kernel
lemma dropAC_agree :
    ∀ p ∈ dropAC_Inputs, ∀ obs, dropAC_M1.qxy p.1 p.2 obs = dropAC_M2.qxy p.1 p.2 obs := by
  decide +kernel
lemma dropBC_agree :
    ∀ p ∈ dropBC_Inputs, ∀ obs, dropBC_M1.qxy p.1 p.2 obs = dropBC_M2.qxy p.1 p.2 obs := by
  decide +kernel

/-- **K6 torus counterexample (3-input collider).** `{P_AB(D), P_AC(D), P_BC(D)}` does not
    identify `P(D)`, even on binary domains: `P(D = 0)` is `1/2 + 1/64` versus `1/2 + 1/256`. -/
theorem collider4_drop_PC_not_PGIdentifiableOn :
    ¬ PGIdentifiableOn collider4Graph (binObsDom (Fin 4)) dropC_Inputs ({3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiableOn_of_tabs _ _ dropC_valid.1 dropC_valid.2 _ _ _ dropC_agree
    ⟨fun _ => false, by decide +kernel⟩

theorem collider4_drop_PC_not_PGIdentifiable :
    ¬ PGIdentifiable collider4Graph dropC_Inputs ({3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiable_of_On collider4_drop_PC_not_PGIdentifiableOn

/-- **Minimality of the 5-flip transfer.** Each drop-one subfamily of
    `collider4Inputs = {P_BC(D), P_AC(D), P_C(D), P_AB(D)}` fails to identify `P(D)` (binary
    domains, strictly positive models), so `collider4_five_flip_identifiable` needs all four. -/
theorem collider4_drop_one_not_PGIdentifiable :
    ¬ PGIdentifiable collider4Graph dropC_Inputs ({3} : Finset (Fin 4)) ∅ ∧
    ¬ PGIdentifiable collider4Graph dropAB_Inputs ({3} : Finset (Fin 4)) ∅ ∧
    ¬ PGIdentifiable collider4Graph dropAC_Inputs ({3} : Finset (Fin 4)) ∅ ∧
    ¬ PGIdentifiable collider4Graph dropBC_Inputs ({3} : Finset (Fin 4)) ∅ :=
  ⟨collider4_drop_PC_not_PGIdentifiable,
   not_PGIdentifiable_of_On (not_PGIdentifiableOn_of_tabs _ _ dropAB_valid.1 dropAB_valid.2 _ _ _
     dropAB_agree ⟨fun _ => false, by decide +kernel⟩),
   not_PGIdentifiable_of_On (not_PGIdentifiableOn_of_tabs _ _ dropAC_valid.1 dropAC_valid.2 _ _ _
     dropAC_agree ⟨fun _ => false, by decide +kernel⟩),
   not_PGIdentifiable_of_On (not_PGIdentifiableOn_of_tabs _ _ dropBC_valid.1 dropBC_valid.2 _ _ _
     dropBC_agree ⟨fun _ => false, by decide +kernel⟩)⟩

/-- The drop-one families are exactly `collider4Inputs` minus one element. -/
lemma collider4_drop_one_families :
    dropC_Inputs = collider4Inputs.erase ({3}, {2}) ∧
    dropAB_Inputs = collider4Inputs.erase ({3}, {0, 1}) ∧
    dropAC_Inputs = collider4Inputs.erase ({3}, {0, 2}) ∧
    dropBC_Inputs = collider4Inputs.erase ({3}, {1, 2}) := by
  decide

/-! ### 3. K6 sign-flip certificate (a discrete ambiguity) -/

/-- `K = 1/2 + ε χ(a)χ(b)χ(c)χ(d)` with `ε = 1/4` and amplitudes `m = ±1/2` on all three roots.
    The inputs `P_ABC(D), P_C(D), P_B(D), P_A(D)` see `ε, ε mA mB, ε mA mC, ε mB mC`, invariant
    under `m ↦ -m`; the target `P(D)` sees `ε mA mB mC`, which changes sign
    (`P(D = 0) = 1/2 + 1/32` versus `1/2 - 1/32`). -/
def flip_M1 : Col4Tab := parTab (1 / 2) (1 / 2) (1 / 2) (1 / 4) 0 0 0
def flip_M2 : Col4Tab := parTab (-1 / 2) (-1 / 2) (-1 / 2) (1 / 4) 0 0 0
/-- `{P_ABC(D), P_C(D), P_B(D), P_A(D)}`. -/
def flip_Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({3}, {0, 1, 2}), ({3}, {2}), ({3}, {1}), ({3}, {0})}

lemma flip_valid : flip_M1.Valid ∧ flip_M2.Valid := by decide +kernel

lemma flip_agree :
    ∀ p ∈ flip_Inputs, ∀ obs, flip_M1.qxy p.1 p.2 obs = flip_M2.qxy p.1 p.2 obs := by
  decide +kernel

lemma flip_target_values :
    flip_M1.qxy {3} ∅ (fun _ => false) = 1 / 2 + 1 / 32 ∧
    flip_M2.qxy {3} ∅ (fun _ => false) = 1 / 2 - 1 / 32 := by
  decide +kernel

/-- **K6 sign-flip counterexample.** `{P_ABC(D), P_C(D), P_B(D), P_A(D)}` does not identify `P(D)`
    on the collider, even on binary domains. -/
theorem collider4_signflip_not_PGIdentifiableOn :
    ¬ PGIdentifiableOn collider4Graph (binObsDom (Fin 4)) flip_Inputs ({3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiableOn_of_tabs _ _ flip_valid.1 flip_valid.2 _ _ _ flip_agree
    ⟨fun _ => false, by rw [flip_target_values.1, flip_target_values.2]; norm_num⟩

theorem collider4_signflip_not_PGIdentifiable :
    ¬ PGIdentifiable collider4Graph flip_Inputs ({3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiable_of_On collider4_signflip_not_PGIdentifiableOn

/-! ### 4. A rationalised K7 witness: sweep instance 5, target `P(BD)`

The sweep certified this maximal pair only by a floating-point two-model witness (K7). The pair
below is its exact rationalisation (`research/track1/exact_witnesses/`, instance 5): pin a chart
of the agreement variety to simple rationals, solve for the remaining coordinates in high
precision, and reconstruct them as rationals. Lean re-checks it from scratch. -/

def k7c5_M1 : Col4Tab where
  pA x := if x then (932 / 1809 : ℚ) else (877 / 1809 : ℚ)
  pB x := if x then (147 / 251 : ℚ) else (104 / 251 : ℚ)
  pC x := if x then (7 / 15 : ℚ) else (8 / 15 : ℚ)
  K a b c d :=
    if a then (if b then (if c then (if d then (7 / 16 : ℚ) else (9 / 16 : ℚ)) else (if d then (1789 / 2352 : ℚ) else (563 / 2352 : ℚ))) else (if c then (if d then (10 / 13 : ℚ) else (3 / 13 : ℚ)) else (if d then (5 / 16 : ℚ) else (11 / 16 : ℚ))))
    else (if b then (if c then (if d then (631 / 784 : ℚ) else (153 / 784 : ℚ)) else (if d then (2053 / 2352 : ℚ) else (299 / 2352 : ℚ))) else (if c then (if d then (1 / 4 : ℚ) else (3 / 4 : ℚ)) else (if d then (2 / 13 : ℚ) else (11 / 13 : ℚ))))

def k7c5_M2 : Col4Tab where
  pA x := if x then (8 / 9 : ℚ) else (1 / 9 : ℚ)
  pB x := if x then (147 / 251 : ℚ) else (104 / 251 : ℚ)
  pC x := if x then (9 / 10 : ℚ) else (1 / 10 : ℚ)
  K a b c d :=
    if a then (if b then (if c then (if d then (626233 / 1063692 : ℚ) else (437459 / 1063692 : ℚ)) else (if d then (63013 / 78792 : ℚ) else (15779 / 78792 : ℚ))) else (if c then (if d then (1672049 / 3010176 : ℚ) else (1338127 / 3010176 : ℚ)) else (if d then (28677 / 111488 : ℚ) else (82811 / 111488 : ℚ))))
    else (if b then (if c then (if d then (52735 / 63504 : ℚ) else (10769 / 63504 : ℚ)) else (if d then (15 / 16 : ℚ) else (1 / 16 : ℚ))) else (if c then (if d then (1201 / 5616 : ℚ) else (4415 / 5616 : ℚ)) else (if d then (1 / 16 : ℚ) else (15 / 16 : ℚ))))

/-- `{P_ACD(B), P_BC(D), P_AC(D), P_C(D), P_AB(D), P_A(D), P(D), P_C(BD), P_A(BD)}`. -/
def k7c5_Inputs : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({1}, {0, 2, 3}), ({3}, {1, 2}), ({3}, {0, 2}), ({3}, {2}), ({3}, {0, 1}), ({3}, {0}), ({3}, ∅), ({1, 3}, {2}), ({1, 3}, {0})}

lemma k7c5_valid : k7c5_M1.Valid ∧ k7c5_M2.Valid := by decide +kernel

lemma k7c5_agree :
    ∀ p ∈ k7c5_Inputs, ∀ obs, k7c5_M1.qxy p.1 p.2 obs = k7c5_M2.qxy p.1 p.2 obs := by
  decide +kernel

/-- `P(B = 0, D = 0)` is `119062/454059` in model 1 and `478/2259` in model 2. -/
lemma k7c5_target_values :
    k7c5_M1.qxy {1, 3} ∅ (fun _ => false) = 119062 / 454059 ∧
    k7c5_M2.qxy {1, 3} ∅ (fun _ => false) = 478 / 2259 := by
  decide +kernel

/-- **Rationalised K7 counterexample.** On the collider, `P(BD)` is not identifiable from
    `k7c5_Inputs`, even on binary domains. -/
theorem k7c5_not_PGIdentifiableOn :
    ¬ PGIdentifiableOn collider4Graph (binObsDom (Fin 4)) k7c5_Inputs ({1, 3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiableOn_of_tabs _ _ k7c5_valid.1 k7c5_valid.2 _ _ _ k7c5_agree
    ⟨fun _ => false, by rw [k7c5_target_values.1, k7c5_target_values.2]; norm_num⟩

theorem k7c5_not_PGIdentifiable :
    ¬ PGIdentifiable collider4Graph k7c5_Inputs ({1, 3} : Finset (Fin 4)) ∅ :=
  not_PGIdentifiable_of_On k7c5_not_PGIdentifiableOn

end TransferCounterexamples
end Causality
