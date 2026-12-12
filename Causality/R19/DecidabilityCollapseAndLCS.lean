import Causality.R18.ThreeArmProperProjAndLattice

/-!
# Round 19c, Part 1 (Module #153): Universal Simple-Quotient Factor-Collapse, Two-Pair-Graph Scalar Collapse, Mermin–Peres Pauli-32 LCS Completeness Witness, and Parallel/Series LCS Soundness Obstructions
(`Causality.R19.DecidabilityCollapseAndLCS`)

Formalizes `19c-decidability-frontier.md` and `19c-decidability-check.py` with ZERO `sorry`,
ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Part 1 — Profinite Mihailova Membership & Universal Simple-Quotient Factor-Collapse (`r ≥ 2`):**
   - `profinite_mihailova_iff_finite_quotient` (Theorem 2.1): profinite non-membership of `(w, 1)`
     in the Mihailova subgroup `M(Γ) ≤ F_k × F_k` is equivalent to existence of a finite quotient
     of `Γ` separating `w ≠ 1`.
   - `surjection_simple_factors_single_coord` & `universal_simple_quotient_factor_collapse`
     (Theorem 3.1): for every `r ≥ 2`, nonabelian simple group `S`, and subgroup
     `K ≤ S × G₂ × ⋯ × Gᵣ` surjecting onto `S` with `K ∩ (S × {1}^{r-1}) = {1}`, the induced
     surjection `θ : π_{2..r}(K) ↠ S` factors through a single coordinate projection `G_j`.

2. **Part 2 — Commutator-Sandwich & Two-Pair-Graph Scalar Collapse (`V = {1}` on 3-arm `Θ`):**
   - `commutator_sandwich_threeArm` (Theorem 3.2): `[L₂ ∩ A₀, L₃ ∩ A₀] ≤ N ≤ L₂ ∩ L₃` with
     `N ∩ A₀ ◁ A₀`.
   - Cycle-potential integration on `B₂₃(L)` (`Walk23`, `walk23_closed_eq_one`, `b23_exists_potentials`)
     requiring **no assumption on `B₂₃(L)`**.
   - `twoPair_oneSided_intLattice_implies_invEntails`, `twoPair_oneSided_inv_iff_intLattice`,
     `twoPair_oneSided_scalar_collapse_complex`, and `twoPair_oneSided_inv_decidable` (Theorem 3.3):
     strictly generalizes Round 18c for `V = {1}`, collapsing invertible separation over `ℂ` to
     scalar width `d = 1` whenever only `B₁₂(L)` and `B₁₃(L)` are connected.
   - Explicit `B₂₃`-disconnected witnesses from `19c-decidability-check.py` (`twoPairNonEntProblem`
     with a `d = 1` `{±1}` separator and `twoPairEntProblem` with all-field invertible entailment).

3. **Part 3 — Multi-Hub Slofstra LCS Compiler Completeness & Mermin–Peres Pauli-32 Witness:**
   - The `(M + 2)`-hub hypergraph `lcsHubInc M` (`D`, `T`, `H₀, …, H_{M-1}`), permutation-gauge
     hub premise agreement (`HubCutAgrees`, `hubCutAgrees_iff_permContr`), and general completeness
     theorem `lcs_completeness_all_premises_and_sep` (Proposition 4.1) directly over `evalFullTNK`.
   - Exact order-32 real two-qubit Pauli group `Pauli32` (`pauli32_card : Fintype.card Pauli32 = 32`)
     with faithful `4 × 4` `{-1, 0, +1}` matrix representation `pauli32Mat` over every commutative
     ring `R` (`ℤ`, `ℚ`, `ℝ`, `ℂ`).
   - `merminPeres_no_abelian_solution` (no classical/abelian solution) and
     `merminPeres_pauli32_completeness_witness` (`17` symbols, `M = 22` triples, `24` hubs, every
     hub premise verified and `Z_A = 0 ≠ 1 = Z_B` over every field `K`, in particular `ℚ` and `ℂ`).

4. **Part 4 — Exact Parallel `C₂` and Series `S₄` `[[g, a], b] = 1` LCS Soundness Obstructions:**
   - `unsat2LCS_group_trivial` & `parallel_c2_lcs_soundness_obstruction`: on the unsatisfiable
     2-constraint LCS `R₁: x = 1, R₂: x J = 1` (forcing `J = 1` in every group), per-arm `C₂`
     quotient decoupling on the 4-hub graph `lcsHubInc 2` matches all hub premises while achieving
     `Z_A = 0 ≠ 1 = Z_B` over every field `K` (`ℚ`, `ℂ`).
   - `seriesHub_nested_commutator_mem`, `seriesHub_quotient_forces_twoStep_nilpotent`, and
     `s4_series_lcs_soundness_obstruction`: exact algebraic identity
     `[[(g,g,g,g), (a,1,a,1)], (b,1,1,b)] = ([[g,a],b], 1, 1, 1)` and explicit commuting involutions
     `a = (0 1)`, `b = (2 3)` with `g = (0 2 1)` in `S₄ = Equiv.Perm (Fin 4)` yielding the nontrivial
     3-cycle `[[g, a], b] = (0 3 2) ≠ 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R19
namespace DecidabilityCollapseAndLCS

open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCTwoLongArmDecidableAndNonabelian
open Causality.R17.ThreeArmCosetsAndA5
open Causality.R18.ThreeArmProperProjAndLattice

/-! ==========================================================================
## Part 1 — Profinite Mihailova Membership & Universal Simple-Quotient Factor-Collapse
========================================================================== -/

section ProfiniteMihailova

/-- The Mihailova subgroup `M(Γ) = ⟨(x, x) | x ∈ ι⟩ ⊔ ⟨(r, 1) | r ∈ R⟩ ≤ F(ι) × F(ι)`
associated to a presentation `Γ = ⟨ι | R⟩`. -/
def mihailovaSubgroup {ι : Type*} (R : Set (FreeGroup ι)) :
    Subgroup (FreeGroup ι × FreeGroup ι) :=
  Subgroup.closure
    ({ p | ∃ x : ι, p = (FreeGroup.of x, FreeGroup.of x) } ∪
     { p | ∃ r ∈ R, p = (r, 1) })

/-- **Theorem 2.1 (`19c-decidability-frontier.md` §2 — Profinite Mihailova Membership):**
For any generator set `ι`, relator set `R ⊆ F(ι)`, and word `w ∈ F(ι)`, there exist finite groups
`G₁, G₂` and homomorphisms `φ₁ : F(ι) →* G₁`, `φ₂ : F(ι) →* G₂` with
`(φ₁ w, 1) ∉ (φ₁ × φ₂)(M(Γ))` if and only if `Γ = ⟨ι | R⟩` admits a finite quotient `ψ : F(ι) →* Q`
killing `R` with `ψ w ≠ 1`. -/
theorem profinite_mihailova_iff_finite_quotient {ι : Type} (R : Set (FreeGroup ι))
    (w : FreeGroup ι) :
    (∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Fintype G₁) (_ : Fintype G₂)
      (φ₁ : FreeGroup ι →* G₁) (φ₂ : FreeGroup ι →* G₂),
      (φ₁ w, (1 : G₂)) ∉ (mihailovaSubgroup R).map (φ₁.prodMap φ₂)) ↔
    (∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (ψ : FreeGroup ι →* Q),
      (∀ r ∈ R, ψ r = 1) ∧ ψ w ≠ 1) := by
  constructor
  · rintro ⟨G₁, G₂, _, _, _, _, φ₁, φ₂, hNotMem⟩
    let K : Subgroup (G₁ × G₂) := (mihailovaSubgroup R).map (φ₁.prodMap φ₂)
    let H₁ : Subgroup G₁ := φ₁.range
    have hDiagMem : ∀ u : FreeGroup ι, (φ₁ u, φ₂ u) ∈ K := fun u => by
      have hu : (u, u) ∈ mihailovaSubgroup R := by
        let D : Subgroup (FreeGroup ι) :=
          { carrier := { x | (x, x) ∈ mihailovaSubgroup R }
            one_mem' := (mihailovaSubgroup R).one_mem
            mul_mem' := fun ha hb => (mihailovaSubgroup R).mul_mem ha hb
            inv_mem' := fun ha => (mihailovaSubgroup R).inv_mem ha }
        have hAll : ∀ x : FreeGroup ι, x ∈ D := fun x => by
          induction x using FreeGroup.induction_on with
          | one => exact D.one_mem
          | of a => exact Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
          | inv_of a => exact D.inv_mem (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))
          | mul a b ha hb => exact D.mul_mem ha hb
        exact hAll u
      exact Subgroup.mem_map.mpr ⟨(u, u), hu, rfl⟩
    let N₁ : Subgroup H₁ :=
      { carrier := { g : H₁ | (g.1, (1 : G₂)) ∈ K }
        one_mem' := K.one_mem
        mul_mem' := fun {a b} ha hb => by
          have h := K.mul_mem ha hb
          simpa using h
        inv_mem' := fun {a} ha => by
          have h := K.inv_mem ha
          simpa using h }
    have hN₁Norm : N₁.Normal :=
      { conj_mem := fun n hn g => by
          rcases g.2 with ⟨u, hu⟩
          have hd : (φ₁ u, φ₂ u) ∈ K := hDiagMem u
          have hConj := K.mul_mem (K.mul_mem hd hn) (K.inv_mem hd)
          change ((g * n * g⁻¹).1, (1 : G₂)) ∈ K
          have hEq : ((g * n * g⁻¹).1, (1 : G₂)) =
              (φ₁ u, φ₂ u) * (n.1, (1 : G₂)) * (φ₁ u, φ₂ u)⁻¹ := by
            ext
            · simp [hu]
            · simp
          rw [hEq]; exact hConj }
    have : N₁.Normal := hN₁Norm
    let Q := H₁ ⧸ N₁
    let ψ : FreeGroup ι →* Q := (QuotientGroup.mk' N₁).comp φ₁.rangeRestrict
    refine ⟨Q, inferInstance, inferInstance, ψ, ?_, ?_⟩
    · intro r hr
      have hrK : (φ₁ r, (1 : G₂)) ∈ K :=
        Subgroup.mem_map.mpr ⟨(r, 1), Subgroup.subset_closure (Or.inr ⟨r, hr, rfl⟩), by simp⟩
      exact (QuotientGroup.eq_one_iff (φ₁.rangeRestrict r)).mpr hrK
    · intro hOne
      have hwN₁ : (φ₁ w, (1 : G₂)) ∈ K := (QuotientGroup.eq_one_iff (φ₁.rangeRestrict w)).mp hOne
      exact hNotMem hwN₁
  · rintro ⟨Q, _, _, ψ, hKill, hNe⟩
    refine ⟨Q, Q, inferInstance, inferInstance, inferInstance, inferInstance, ψ, ψ, ?_⟩
    intro hMem
    rcases Subgroup.mem_map.mp hMem with ⟨p, hp, hpEq⟩
    have hDiag : ∀ q ∈ mihailovaSubgroup R, ψ q.1 = ψ q.2 := fun q hq => by
      induction hq using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨a, rfl⟩ | ⟨r, hr, rfl⟩
        · rfl
        · simp [hKill r hr]
      | one => simp
      | mul a b _ _ ih1 ih2 => simp [ih1, ih2]
      | inv a _ ih => simp [ih]
    have h1 : ψ p.1 = ψ w := congrArg Prod.fst hpEq
    have h2 : ψ p.2 = 1 := congrArg Prod.snd hpEq
    exact hNe (h1.symm.trans ((hDiag p hp).trans h2))

end ProfiniteMihailova

section SimpleQuotientFactorCollapse

/-- A nonabelian simple group: simple (`IsSimpleGroup S`) and admitting non-commuting elements. -/
def IsNonabelianSimple (S : Type*) [Group S] : Prop :=
  IsSimpleGroup S ∧ ∃ x y : S, x * y ≠ y * x

/-- Drop coordinate `k` from a dependent product over `Fin (n + 2)`. -/
private def dropCoordHom {n : ℕ} {G : Fin (n + 2) → Type*} [∀ i, Group (G i)]
    (k : Fin (n + 2)) : (∀ i : Fin (n + 2), G i) →* (∀ i : Fin (n + 1), G (k.succAbove i)) where
  toFun f i := f (k.succAbove i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Core inductive lemma for Theorem 3.1: every surjective homomorphism from a subgroup
`H ≤ ∏_{i : Fin (n + 1)} G_i` onto a nonabelian simple group `S` factors through a single
coordinate projection `π_j : H → G_j`. -/
theorem surjection_simple_factors_single_coord :
    ∀ (n : ℕ) {G : Fin (n + 1) → Type*} [∀ i, Group (G i)]
      (H : Subgroup (∀ i : Fin (n + 1), G i))
      {S : Type*} [Group S] (_ : IsNonabelianSimple S)
      (θ : H →* S) (_ : Function.Surjective θ),
      ∃ (j : Fin (n + 1)) (ψ : H.map (Pi.evalMonoidHom G j) →* S),
        Function.Surjective ψ ∧
        ∀ h : H, θ h = ψ ⟨h.1 j, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩
  | 0, G, _, H, S, _, _, θ, hSurj => by
    have hFin0 : ∀ i : Fin (0 + 1), (0 : Fin (0 + 1)) = i := fun i => Fin.ext (by omega)
    let e : H.map (Pi.evalMonoidHom G 0) →* H :=
      { toFun := fun x =>
          ⟨fun i => (hFin0 i) ▸ x.1, by
            rcases Subgroup.mem_map.mp x.2 with ⟨f, hf, hfx⟩
            have hEq : (fun i : Fin (0 + 1) => (hFin0 i) ▸ x.1) = f := by
              funext i
              have hi : i = 0 := (hFin0 i).symm
              subst hi
              simpa using hfx.symm
            rw [hEq]; exact hf⟩
        map_one' := Subtype.ext (funext fun i => by
          have hi : i = 0 := (hFin0 i).symm
          subst hi; rfl)
        map_mul' := fun x y => Subtype.ext (funext fun i => by
          have hi : i = 0 := (hFin0 i).symm
          subst hi; rfl) }
    refine ⟨0, θ.comp e, ?_, ?_⟩
    · intro s
      rcases hSurj s with ⟨h, hh⟩
      refine ⟨⟨h.1 0, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩, ?_⟩
      have he : e ⟨h.1 0, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩ = h :=
        Subtype.ext (funext fun i => by
          have hi : i = 0 := (hFin0 i).symm
          subst hi; rfl)
      simp [he, hh]
    · intro h
      have he : e ⟨h.1 0, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩ = h :=
        Subtype.ext (funext fun i => by
          have hi : i = 0 := (hFin0 i).symm
          subst hi; rfl)
      simp [he]
  | n + 1, G, _, H, S, _, hS, θ, hSurj => by
    have : IsSimpleGroup S := hS.1
    -- Define single-coordinate normal subgroups `N_j = { h ∈ H | ∀ i ≠ j, h i = 1 } ◁ H`.
    let N (j : Fin (n + 2)) : Subgroup H :=
      { carrier := { h : H | ∀ i : Fin (n + 2), i ≠ j → h.1 i = 1 }
        one_mem' := fun _ _ => rfl
        mul_mem' := fun {a b} ha hb i hi => by
          change a.1 i * b.1 i = 1
          rw [ha i hi, hb i hi, mul_one]
        inv_mem' := fun {a} ha i hi => by
          change (a.1 i)⁻¹ = 1
          rw [ha i hi, inv_one] }
    have hNorm : ∀ j, (N j).Normal := fun j =>
      { conj_mem := fun a ha g i hi => by
          change g.1 i * a.1 i * (g.1 i)⁻¹ = 1
          rw [ha i hi, mul_one, mul_inv_cancel] }
    have hMapNorm : ∀ j, ((N j).map θ).Normal := fun j =>
      Subgroup.Normal.map (hNorm j) θ hSurj
    -- Elements of `N 0` and `N 1` commute in `H`, so `N 0` and `N 1` cannot both map onto `⊤`.
    have hComm01 : ∀ a ∈ N 0, ∀ b ∈ N 1, a * b = b * a := fun a ha b hb => by
      apply Subtype.ext; funext i
      by_cases hi0 : i = 0
      · have hi1 : i ≠ 1 := fun h => by
          rw [hi0] at h
          have hVal := congrArg Fin.val h
          simp at hVal
        change a.1 i * b.1 i = b.1 i * a.1 i
        rw [hb i hi1, mul_one, one_mul]
      · change a.1 i * b.1 i = b.1 i * a.1 i
        rw [ha i hi0, one_mul, mul_one]
    have hExistsKill : ∃ k : Fin (n + 2), (N k).map θ = ⊥ := by
      rcases (hMapNorm 0).eq_bot_or_eq_top with h0 | h0
      · exact ⟨0, h0⟩
      · rcases (hMapNorm 1).eq_bot_or_eq_top with h1 | h1
        · exact ⟨1, h1⟩
        · exfalso
          rcases hS.2 with ⟨x, y, hxy⟩
          have hx : x ∈ (N 0).map θ := by rw [h0]; trivial
          have hy : y ∈ (N 1).map θ := by rw [h1]; trivial
          rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
          rcases Subgroup.mem_map.mp hy with ⟨b, hb, rfl⟩
          apply hxy
          rw [← map_mul, hComm01 a ha b hb, map_mul]
    rcases hExistsKill with ⟨k, hkBot⟩
    -- Project `H` along `dropCoordHom k`, killing `N k ≤ θ.ker`.
    let π := dropCoordHom (G := G) k
    let H' : Subgroup (∀ i : Fin (n + 1), G (k.succAbove i)) := H.map π
    have hDropEq : ∀ a b : H, π a.1 = π b.1 → θ a = θ b := fun a b hEq => by
      have hMem : a⁻¹ * b ∈ N k := fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have hij : a.1 (k.succAbove j) = b.1 (k.succAbove j) := congrFun hEq j
        change (a.1 (k.succAbove j))⁻¹ * b.1 (k.succAbove j) = 1
        rw [hij, inv_mul_cancel]
      have hOne : θ (a⁻¹ * b) = 1 := by
        have hm : θ (a⁻¹ * b) ∈ (N k).map θ := Subgroup.mem_map.mpr ⟨_, hMem, rfl⟩
        rw [hkBot] at hm
        exact Subgroup.mem_bot.mp hm
      rw [map_mul, map_inv, inv_mul_eq_one] at hOne
      exact hOne
    -- Build the induced surjection `θ' : H' →* S` via `Classical.choose`.
    let liftH' (y : H') : H :=
      ⟨(Subgroup.mem_map.mp y.2).choose, (Subgroup.mem_map.mp y.2).choose_spec.1⟩
    have hLiftPi : ∀ y : H', π (liftH' y).1 = y.1 := fun y =>
      (Subgroup.mem_map.mp y.2).choose_spec.2
    let θ' : H' →* S :=
      { toFun := fun y => θ (liftH' y)
        map_one' := by
          have h1 : π (liftH' 1).1 = π (1 : H).1 := by rw [hLiftPi]; rfl
          rw [hDropEq (liftH' 1) 1 h1, map_one]
        map_mul' := fun y₁ y₂ => by
          have hm : π (liftH' (y₁ * y₂)).1 = π (liftH' y₁ * liftH' y₂).1 := by
            rw [hLiftPi]; change y₁.1 * y₂.1 = π ((liftH' y₁).1 * (liftH' y₂).1)
            rw [map_mul, hLiftPi, hLiftPi]
          rw [hDropEq _ _ hm, map_mul] }
    have hThetaFac : ∀ h : H, θ h = θ' ⟨π h.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩ := fun h => by
      apply hDropEq
      exact (hLiftPi ⟨π h.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩).symm
    have hSurj' : Function.Surjective θ' := fun s => by
      rcases hSurj s with ⟨h, hh⟩
      exact ⟨⟨π h.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩, by rw [← hThetaFac h, hh]⟩
    -- Apply the inductive hypothesis to `H'` on `n + 1` coordinates.
    rcases surjection_simple_factors_single_coord n H' hS θ' hSurj' with
      ⟨j', ψ', hψ'Surj, hψ'Fac⟩
    let j : Fin (n + 2) := k.succAbove j'
    have hImgEq : H'.map (Pi.evalMonoidHom (fun i => G (k.succAbove i)) j') =
        H.map (Pi.evalMonoidHom G j) := by
      ext x
      simp only [Subgroup.mem_map, H', π, dropCoordHom, Pi.evalMonoidHom_apply, MonoidHom.coe_mk,
        OneHom.coe_mk, j]
      constructor
      · rintro ⟨f', ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨f, hf, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨fun i => f (k.succAbove i), ⟨f, hf, rfl⟩, rfl⟩
    let eImg : H.map (Pi.evalMonoidHom G j) →*
        H'.map (Pi.evalMonoidHom (fun i => G (k.succAbove i)) j') :=
      { toFun := fun x => ⟨x.1, hImgEq.symm ▸ x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    refine ⟨j, ψ'.comp eImg, ?_, ?_⟩
    · intro s
      rcases hψ'Surj s with ⟨x, hx⟩
      exact ⟨⟨x.1, hImgEq ▸ x.2⟩, by simpa [eImg] using hx⟩
    · intro h
      rw [hThetaFac h, hψ'Fac ⟨π h.1, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩]
      rfl

/-- Immediate coordinate-equality corollary of `surjection_simple_factors_single_coord`. -/
theorem surjection_simple_eq_of_coord_eq {n : ℕ} {G : Fin (n + 1) → Type*} [∀ i, Group (G i)]
    (H : Subgroup (∀ i : Fin (n + 1), G i))
    {S : Type*} [Group S] (hS : IsNonabelianSimple S)
    (θ : H →* S) (hSurj : Function.Surjective θ) :
    ∃ j : Fin (n + 1), ∀ x y : H, x.1 j = y.1 j → θ x = θ y := by
  rcases surjection_simple_factors_single_coord n H hS θ hSurj with ⟨j, ψ, _, hFac⟩
  refine ⟨j, fun x y hxy => ?_⟩
  rw [hFac x, hFac y]
  congr 1; exact Subtype.ext hxy

/-- **Theorem 3.1 (`19c-decidability-frontier.md` §3.1 — Universal Simple-Quotient Factor-Collapse):**
For every `r ≥ 2`, nonabelian simple group `S`, family of groups `G₂, …, Gᵣ` (indexed by
`Fin (r - 1)`), and subgroup `K ≤ S × G₂ × ⋯ × Gᵣ` surjecting onto `S` with
`K ∩ (S × {1}^{r-1}) = {1}`, let `H := π_{2..r}(K)`. Then:
1. There is a unique surjective homomorphism `θ : H →* S` satisfying `θ (π_{2..r}(k)) = k.1` for all
   `k ∈ K`.
2. `θ` factors through a single coordinate projection `π_j : H → G_j` for some `j : Fin (r - 1)`. -/
theorem universal_simple_quotient_factor_collapse {r : ℕ} (hr : 2 ≤ r)
    {S : Type*} [Group S] (hS : IsNonabelianSimple S)
    {G : Fin (r - 1) → Type*} [∀ i, Group (G i)]
    (K : Subgroup (S × (∀ i : Fin (r - 1), G i)))
    (hSurj : ∀ s : S, ∃ g : ∀ i : Fin (r - 1), G i, (s, g) ∈ K)
    (hTrivKer : ∀ s : S, (s, (1 : ∀ i : Fin (r - 1), G i)) ∈ K → s = 1) :
    let H : Subgroup (∀ i : Fin (r - 1), G i) :=
      K.map (MonoidHom.snd S (∀ i : Fin (r - 1), G i))
    ∃ (θ : H →* S) (j : Fin (r - 1)) (ψ : H.map (Pi.evalMonoidHom G j) →* S),
      Function.Surjective θ ∧
      Function.Surjective ψ ∧
      (∀ k : S × (∀ i : Fin (r - 1), G i), (hk : k ∈ K) →
        θ ⟨k.2, Subgroup.mem_map.mpr ⟨k, hk, rfl⟩⟩ = k.1) ∧
      (∀ h : H, θ h = ψ ⟨h.1 j, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩) ∧
      (∀ k : S × (∀ i : Fin (r - 1), G i), (hk : k ∈ K) →
        k.1 = ψ ⟨k.2 j, Subgroup.mem_map.mpr ⟨k.2, Subgroup.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩⟩) := by
  intro H
  have hUniq : ∀ {s₁ s₂ : S} {g : ∀ i : Fin (r - 1), G i},
      (s₁, g) ∈ K → (s₂, g) ∈ K → s₁ = s₂ := fun {s₁ s₂ g} h1 h2 => by
    have hDiff : (s₁ * s₂⁻¹, (1 : ∀ i : Fin (r - 1), G i)) ∈ K := by
      have hm := K.mul_mem h1 (K.inv_mem h2)
      simpa using hm
    exact mul_inv_eq_one.mp (hTrivKer _ hDiff)
  have hExS : ∀ h : H, ∃ s : S, (s, h.1) ∈ K := fun h => by
    rcases Subgroup.mem_map.mp h.2 with ⟨⟨s, g⟩, hsg, hEq⟩
    change g = h.1 at hEq
    exact ⟨s, hEq ▸ hsg⟩
  let θ : H →* S :=
    { toFun := fun h => (hExS h).choose
      map_one' := hUniq (hExS 1).choose_spec K.one_mem
      map_mul' := fun h₁ h₂ =>
        hUniq (hExS (h₁ * h₂)).choose_spec
          (K.mul_mem (hExS h₁).choose_spec (hExS h₂).choose_spec) }
  have hθK : ∀ k : S × (∀ i : Fin (r - 1), G i), (hk : k ∈ K) →
      θ ⟨k.2, Subgroup.mem_map.mpr ⟨k, hk, rfl⟩⟩ = k.1 := fun k hk =>
    hUniq (hExS ⟨k.2, Subgroup.mem_map.mpr ⟨k, hk, rfl⟩⟩).choose_spec hk
  have hθSurj : Function.Surjective θ := fun s => by
    rcases hSurj s with ⟨g, hg⟩
    exact ⟨⟨g, Subgroup.mem_map.mpr ⟨(s, g), hg, rfl⟩⟩, hθK (s, g) hg⟩
  -- Rewrite `r - 1` as `(r - 2) + 1` to invoke `surjection_simple_factors_single_coord`.
  have hrEq : r - 1 = (r - 2) + 1 := by omega
  let eFin : Fin ((r - 2) + 1) ≃ Fin (r - 1) := finCongr hrEq.symm
  let G' : Fin ((r - 2) + 1) → Type _ := fun i => G (eFin i)
  let eProd : (∀ i : Fin (r - 1), G i) ≃* (∀ i : Fin ((r - 2) + 1), G' i) :=
    { toFun := fun f i => f (eFin i)
      invFun := fun f i => cast (congrArg G (eFin.apply_symm_apply i)) (f (eFin.symm i))
      left_inv := fun f => funext fun i => by
        dsimp only
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        rw [eFin.apply_symm_apply]
      right_inv := fun f => funext fun i => by
        dsimp only
        apply eq_of_heq
        refine (cast_heq _ _).trans ?_
        rw [eFin.symm_apply_apply]
      map_mul' := fun _ _ => rfl }
  let H' : Subgroup (∀ i : Fin ((r - 2) + 1), G' i) := H.map eProd.toMonoidHom
  let eH : H' ≃* H :=
    { toFun := fun y => ⟨eProd.symm y.1, by
        rcases Subgroup.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        rw [← hxy]; simpa using hx⟩
      invFun := fun x => ⟨eProd x.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun y => Subtype.ext (eProd.apply_symm_apply y.1)
      right_inv := fun x => Subtype.ext (eProd.symm_apply_apply x.1)
      map_mul' := fun _ _ => Subtype.ext (map_mul eProd.symm _ _) }
  let θ' : H' →* S := θ.comp eH.toMonoidHom
  have hθ'Surj : Function.Surjective θ' := hθSurj.comp eH.surjective
  rcases surjection_simple_factors_single_coord (r - 2) (G := G') H' hS θ' hθ'Surj with
    ⟨j', ψ', hψ'Surj, hψ'Fac⟩
  let j : Fin (r - 1) := eFin j'
  have hImgEq : H'.map (Pi.evalMonoidHom G' j') = H.map (Pi.evalMonoidHom G j) := by
    ext x
    simp only [Subgroup.mem_map, H', eProd, Pi.evalMonoidHom_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_mk, Equiv.coe_fn_mk, j]
    constructor
    · rintro ⟨f', ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun i => f (eFin i), ⟨f, hf, rfl⟩, rfl⟩
  let eImg : H.map (Pi.evalMonoidHom G j) →* H'.map (Pi.evalMonoidHom G' j') :=
    { toFun := fun x => ⟨x.1, hImgEq.symm ▸ x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ψ : H.map (Pi.evalMonoidHom G j) →* S := ψ'.comp eImg
  have hψSurj : Function.Surjective ψ := fun s => by
    rcases hψ'Surj s with ⟨x, hx⟩
    exact ⟨⟨x.1, hImgEq ▸ x.2⟩, by simpa [ψ, eImg] using hx⟩
  have hψFac : ∀ h : H, θ h = ψ ⟨h.1 j, Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩ := fun h => by
    have h1 : θ h = θ' (eH.symm h) := by
      change θ h = θ (eH (eH.symm h)); rw [eH.apply_symm_apply]
    rw [h1, hψ'Fac (eH.symm h)]
    rfl
  refine ⟨θ, j, ψ, hθSurj, hψSurj, hθK, hψFac, fun k hk => ?_⟩
  rw [← hθK k hk, hψFac ⟨k.2, Subgroup.mem_map.mpr ⟨k, hk, rfl⟩⟩]

end SimpleQuotientFactorCollapse

/-! ==========================================================================
## Part 2 — Commutator-Sandwich & Two-Pair-Graph Scalar Collapse (`V = {1}`, 3-Arm `Θ`)
========================================================================== -/

section TwoPairScalarCollapse

/-- Pure Arm-0 embedding into the 3-arm free-group product `∏_{a : Fin 3} F(X_a)`. -/
def pureArm0 {armLen : Fin 3 → ℕ} (g : FreeGroup (Fin (armLen 0 + 1))) :
    ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))
  | ⟨0, _⟩ => g
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

lemma pureArm0_one {armLen : Fin 3 → ℕ} :
    pureArm0 (armLen := armLen) 1 = 1 := by
  funext a; fin_cases a <;> rfl

lemma pureArm0_mul {armLen : Fin 3 → ℕ} (x y : FreeGroup (Fin (armLen 0 + 1))) :
    pureArm0 (armLen := armLen) (x * y) = pureArm0 x * pureArm0 y := by
  funext a; fin_cases a <;> simp [pureArm0]

lemma pureArm0_inv {armLen : Fin 3 → ℕ} (x : FreeGroup (Fin (armLen 0 + 1))) :
    pureArm0 (armLen := armLen) x⁻¹ = (pureArm0 x)⁻¹ := by
  funext a; fin_cases a <;> simp [pureArm0]

/-- Arm-0 subgroup `A₀ = π₀(U) ≤ F(X₁)` generated by `(o₀)⁻¹ s₀` for `s ∈ P.srcPrems`. -/
def arm0Span {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) : Subgroup (FreeGroup (Fin (armLen 0 + 1))) :=
  Subgroup.closure { g | ∃ s ∈ P.srcPrems, g = (hFree P 0 (o 0))⁻¹ * hFree P 0 (s 0) }

/-- Arm-0 kernel subgroup `N = { g ∈ F(X₁) | (g, 1, 1) ∈ U } ≤ F(X₁)`. -/
def arm0KerSubgroup {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) : Subgroup (FreeGroup (Fin (armLen 0 + 1))) where
  carrier := { g | pureArm0 g ∈ srcSubgroup P (hFree P) o }
  one_mem' := by simp only [Set.mem_ofPred_eq, pureArm0_one]; exact (srcSubgroup P (hFree P) o).one_mem
  mul_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, pureArm0_mul]
    exact (srcSubgroup P (hFree P) o).mul_mem ha hb
  inv_mem' ha := by
    simp only [Set.mem_ofPred_eq, pureArm0_inv]
    exact (srcSubgroup P (hFree P) o).inv_mem ha

/-- Arm-0 liftable subgroup `K_j = { g ∈ A₀ | ∃ u ∈ U, u 0 = g ∧ u j = 1 }`. -/
def arm0ZeroOnSubgroup {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) (j : Fin 3) :
    Subgroup (FreeGroup (Fin (armLen 0 + 1))) where
  carrier := { g | g ∈ arm0Span P o ∧ ∃ u ∈ srcSubgroup P (hFree P) o, u 0 = g ∧ u j = 1 }
  one_mem' := ⟨(arm0Span P o).one_mem, 1, (srcSubgroup P (hFree P) o).one_mem, rfl, rfl⟩
  mul_mem' := fun {a b} ⟨ha0, u, hu, hu0, huj⟩ ⟨hb0, v, hv, hv0, hvj⟩ =>
    ⟨(arm0Span P o).mul_mem ha0 hb0, u * v, (srcSubgroup P (hFree P) o).mul_mem hu hv,
      by simp [hu0, hv0], by simp [huj, hvj]⟩
  inv_mem' := fun {a} ⟨ha0, u, hu, hu0, huj⟩ =>
    ⟨(arm0Span P o).inv_mem ha0, u⁻¹, (srcSubgroup P (hFree P) o).inv_mem hu,
      by simp [hu0], by simp [huj]⟩

/-- Bipartite pair-graph component projection `F(X₁) →* F(π₀(B_{1j}(L)))` on Arm 0. -/
def pairCompHom {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (j : Fin 3) :
    FreeGroup (Fin (armLen 0 + 1)) →*
      FreeGroup (Quot (SameNeighbor P P.srcPrems 0 j)) :=
  FreeGroup.map (Quot.mk (SameNeighbor P P.srcPrems 0 j))

/-- Kernel `L_j = ker(F(X₁) → F(π₀(B_{1j}(L))))` (`L₂` for `j = 1`, `L₃` for `j = 2`). -/
def pairKerSubgroup {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (j : Fin 3) :
    Subgroup (FreeGroup (Fin (armLen 0 + 1))) :=
  (pairCompHom P j).ker

lemma srcSubgroup_mem_arm0Span {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) {u : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))}
    (hu : u ∈ srcSubgroup P (hFree P) o) : u 0 ∈ arm0Span P o := by
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨s, hs, rfl⟩
    exact Subgroup.subset_closure ⟨s, hs, rfl⟩
  | one => exact (arm0Span P o).one_mem
  | mul _ _ _ _ ih1 ih2 => exact (arm0Span P o).mul_mem ih1 ih2
  | inv _ _ ih => exact (arm0Span P o).inv_mem ih

lemma arm0Span_lift_exists {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) {g : FreeGroup (Fin (armLen 0 + 1))}
    (hg : g ∈ arm0Span P o) : ∃ u ∈ srcSubgroup P (hFree P) o, u 0 = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨s, hs, rfl⟩
    exact ⟨(cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s,
      Subgroup.subset_closure ⟨s, hs, rfl⟩, rfl⟩
  | one => exact ⟨1, (srcSubgroup P (hFree P) o).one_mem, rfl⟩
  | mul _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨u, hu, hu0⟩; rcases ih2 with ⟨v, hv, hv0⟩
    exact ⟨u * v, (srcSubgroup P (hFree P) o).mul_mem hu hv, by simp [hu0, hv0]⟩
  | inv _ _ ih =>
    rcases ih with ⟨u, hu, hu0⟩
    exact ⟨u⁻¹, (srcSubgroup P (hFree P) o).inv_mem hu, by simp [hu0]⟩

lemma arm0ZeroOn_conj_mem {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1)) (j : Fin 3)
    {a g : FreeGroup (Fin (armLen 0 + 1))} (ha : a ∈ arm0Span P o)
    (hg : g ∈ arm0ZeroOnSubgroup P o j) :
    a * g * a⁻¹ ∈ arm0ZeroOnSubgroup P o j := by
  rcases arm0Span_lift_exists P o ha with ⟨v, hv, hv0⟩
  rcases hg with ⟨hg0, u, hu, hu0, huj⟩
  refine ⟨(arm0Span P o).mul_mem ((arm0Span P o).mul_mem ha hg0) ((arm0Span P o).inv_mem ha),
    v * u * v⁻¹,
    (srcSubgroup P (hFree P) o).mul_mem ((srcSubgroup P (hFree P) o).mul_mem hv hu)
      ((srcSubgroup P (hFree P) o).inv_mem hv),
    by simp [hv0, hu0], by simp [huj]⟩

lemma arm0Ker_conj_mem {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1))
    {a n : FreeGroup (Fin (armLen 0 + 1))} (ha : a ∈ arm0Span P o)
    (hn : n ∈ arm0KerSubgroup P o) :
    a * n * a⁻¹ ∈ arm0KerSubgroup P o := by
  rcases arm0Span_lift_exists P o ha with ⟨v, hv, hv0⟩
  have hConj : v * pureArm0 n * v⁻¹ ∈ srcSubgroup P (hFree P) o :=
    (srcSubgroup P (hFree P) o).mul_mem ((srcSubgroup P (hFree P) o).mul_mem hv hn)
      ((srcSubgroup P (hFree P) o).inv_mem hv)
  have hEq : pureArm0 (a * n * a⁻¹) = v * pureArm0 n * v⁻¹ := by
    funext k
    fin_cases k
    · simp [pureArm0, hv0]
    · simp [pureArm0]
    · simp [pureArm0]
  change pureArm0 (a * n * a⁻¹) ∈ srcSubgroup P (hFree P) o
  rw [hEq]; exact hConj

lemma arm0ZeroOn_eq_pairKer_inter_arm0Span {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (o : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) (j : Fin 3) :
    arm0ZeroOnSubgroup P o j = pairKerSubgroup P j ⊓ arm0Span P o := by
  classical
  let q0 : Fin (armLen 0 + 1) → Quot (SameNeighbor P P.srcPrems 0 j) :=
    Quot.mk (SameNeighbor P P.srcPrems 0 j)
  ext g
  constructor
  · rintro ⟨hg0, u, hu, hu0, huj⟩
    refine ⟨?_, hg0⟩
    let pickB (b : Fin (armLen j + 1)) : FreeGroup (Quot (SameNeighbor P P.srcPrems 0 j)) :=
      if h : ∃ s ∈ P.srcPrems, armRep P j (s j) = b then
        FreeGroup.of (q0 (armRep P 0 (h.choose 0)))
      else 1
    have hCutEq : ∀ s ∈ P.srcPrems,
        FreeGroup.of (q0 (armRep P 0 (s 0))) = pickB (armRep P j (s j)) := fun s hs => by
      have hEx : ∃ s' ∈ P.srcPrems, armRep P j (s' j) = armRep P j (s j) := ⟨s, hs, rfl⟩
      simp only [pickB, hEx, ↓reduceDIte]
      congr 1
      exact Quot.sound ⟨s, hs, hEx.choose, hEx.choose_spec.1, rfl, rfl, hEx.choose_spec.2.symm⟩
    have hAgree : ∀ v ∈ srcSubgroup P (hFree P) o,
        pairCompHom P j (v 0) = FreeGroup.lift pickB (v j) := fun v hv => by
      induction hv using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨s, hs, rfl⟩
        simp only [Pi.mul_apply, Pi.inv_apply, cutElem, hFree, map_mul, map_inv, pairCompHom,
          FreeGroup.map.of, FreeGroup.lift_apply_of]
        rw [hCutEq o ho, hCutEq s hs]
      | one => simp
      | mul a b _ _ ih1 ih2 => simp [map_mul, ih1, ih2]
      | inv a _ ih => simp [map_inv, ih]
    change pairCompHom P j g = 1
    rw [← hu0, hAgree u hu, huj, map_one]
  · rintro ⟨hgKer, hg0⟩
    -- Build the quotient `A₀ ⧸ K_j` and show `A₀ → A₀ ⧸ K_j` factors through `pairCompHom P j`.
    let Ksub : Subgroup (arm0Span P o) :=
      { carrier := { x : arm0Span P o | x.1 ∈ arm0ZeroOnSubgroup P o j }
        one_mem' := (arm0ZeroOnSubgroup P o j).one_mem
        mul_mem' := fun ha hb => (arm0ZeroOnSubgroup P o j).mul_mem ha hb
        inv_mem' := fun ha => (arm0ZeroOnSubgroup P o j).inv_mem ha }
    have hKNorm : Ksub.Normal :=
      { conj_mem := fun x hx a => arm0ZeroOn_conj_mem P o j a.2 hx }
    have : Ksub.Normal := hKNorm
    let Qj := arm0Span P o ⧸ Ksub
    -- Any two used Arm-0 labels in the same `SameNeighbor` component give the same element in `Qj`.
    have hStepLift : ∀ x y : Fin (armLen 0 + 1), SameNeighbor P P.srcPrems 0 j x y →
        (FreeGroup.of x)⁻¹ * FreeGroup.of y ∈ arm0ZeroOnSubgroup P o j := fun x y hxy => by
      rcases hxy with ⟨s₁, hs₁, s₂, hs₂, hxEq, hyEq, hjEq⟩
      let u₁ : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) :=
        (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s₁
      let u₂ : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) :=
        (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s₂
      have huMem : u₁⁻¹ * u₂ ∈ srcSubgroup P (hFree P) o :=
        (srcSubgroup P (hFree P) o).mul_mem
          ((srcSubgroup P (hFree P) o).inv_mem (Subgroup.subset_closure ⟨s₁, hs₁, rfl⟩))
          (Subgroup.subset_closure ⟨s₂, hs₂, rfl⟩)
      have h0 : (u₁⁻¹ * u₂) 0 = (FreeGroup.of x)⁻¹ * FreeGroup.of y := by
        simp only [u₁, u₂, Pi.mul_apply, Pi.inv_apply, cutElem, hFree, hxEq, hyEq]; group
      have hj : (u₁⁻¹ * u₂) j = 1 := by
        simp only [u₁, u₂, Pi.mul_apply, Pi.inv_apply, cutElem, hFree, hjEq]; group
      exact ⟨h0 ▸ srcSubgroup_mem_arm0Span P o huMem, u₁⁻¹ * u₂, huMem, h0, hj⟩
    have hEqvLift : ∀ x y : Fin (armLen 0 + 1),
        Relation.EqvGen (SameNeighbor P P.srcPrems 0 j) x y →
        (FreeGroup.of x)⁻¹ * FreeGroup.of y ∈ arm0ZeroOnSubgroup P o j := fun x y hEqv => by
      induction hEqv with
      | rel a b hab => exact hStepLift a b hab
      | refl a => rw [inv_mul_cancel]; exact (arm0ZeroOnSubgroup P o j).one_mem
      | symm a b _ ih =>
        have hInv : (FreeGroup.of b)⁻¹ * FreeGroup.of a =
            ((FreeGroup.of a)⁻¹ * FreeGroup.of b)⁻¹ := by group
        rw [hInv]; exact (arm0ZeroOnSubgroup P o j).inv_mem ih
      | trans a b c _ _ ih1 ih2 =>
        have hMul : (FreeGroup.of a)⁻¹ * FreeGroup.of c =
            ((FreeGroup.of a)⁻¹ * FreeGroup.of b) * ((FreeGroup.of b)⁻¹ * FreeGroup.of c) := by group
        rw [hMul]; exact (arm0ZeroOnSubgroup P o j).mul_mem ih1 ih2
    -- Map each component `c` to the coset in `Qj` of a chosen used label in `c` (or `1` if unused).
    let compVal (c : Quot (SameNeighbor P P.srcPrems 0 j)) : Qj :=
      if h : ∃ s ∈ P.srcPrems, q0 (armRep P 0 (s 0)) = c then
        QuotientGroup.mk
          ⟨(hFree P 0 (o 0))⁻¹ * hFree P 0 (h.choose 0),
            Subgroup.subset_closure ⟨h.choose, h.choose_spec.1, rfl⟩⟩
      else 1
    have hCompUsed : ∀ (s : ∀ a : Fin 3, Fin (armLen a + 1)) (hs : s ∈ P.srcPrems),
        compVal (q0 (armRep P 0 (s 0))) =
          QuotientGroup.mk
            ⟨(hFree P 0 (o 0))⁻¹ * hFree P 0 (s 0), Subgroup.subset_closure ⟨s, hs, rfl⟩⟩ :=
      fun s hs => by
        have hEx : ∃ s' ∈ P.srcPrems, q0 (armRep P 0 (s' 0)) = q0 (armRep P 0 (s 0)) :=
          ⟨s, hs, rfl⟩
        simp only [compVal, hEx, ↓reduceDIte]
        apply QuotientGroup.eq.mpr
        change ((hFree P 0 (o 0))⁻¹ * hFree P 0 (hEx.choose 0))⁻¹ *
            ((hFree P 0 (o 0))⁻¹ * hFree P 0 (s 0)) ∈ arm0ZeroOnSubgroup P o j
        have hSimp : ((hFree P 0 (o 0))⁻¹ * hFree P 0 (hEx.choose 0))⁻¹ *
            ((hFree P 0 (o 0))⁻¹ * hFree P 0 (s 0)) =
            (FreeGroup.of (armRep P 0 (hEx.choose 0)))⁻¹ * FreeGroup.of (armRep P 0 (s 0)) := by
          dsimp only [hFree]; group
        rw [hSimp]
        exact hEqvLift _ _ (Quot.eq.mp hEx.choose_spec.2)
    let ψ : FreeGroup (Quot (SameNeighbor P P.srcPrems 0 j)) →* Qj := FreeGroup.lift compVal
    have hFactor : ∀ x : FreeGroup (Fin (armLen 0 + 1)), (hx : x ∈ arm0Span P o) →
        QuotientGroup.mk (⟨x, hx⟩ : arm0Span P o) = ψ (pairCompHom P j x) := fun x hx => by
      induction hx using Subgroup.closure_induction with
      | mem u hu =>
        rcases hu with ⟨s, hs, rfl⟩
        simp only [pairCompHom, ψ, map_mul, map_inv, FreeGroup.map.of, FreeGroup.lift_apply_of, hFree]
        rw [hCompUsed o ho, hCompUsed s hs]
        have hO1 : (⟨(hFree P 0 (o 0))⁻¹ * hFree P 0 (o 0),
            Subgroup.subset_closure ⟨o, ho, rfl⟩⟩ : arm0Span P o) = 1 :=
          Subtype.ext (inv_mul_cancel _)
        rw [hO1, QuotientGroup.mk_one, inv_one, one_mul]
        rfl
      | one =>
        rw [map_one, map_one]; rfl
      | mul u₁ u₂ h1 h2 ih1 ih2 =>
        have hEq : (⟨u₁ * u₂, (arm0Span P o).mul_mem h1 h2⟩ : arm0Span P o) =
            ⟨u₁, h1⟩ * ⟨u₂, h2⟩ := rfl
        rw [hEq, QuotientGroup.mk_mul, ih1, ih2, map_mul, map_mul]
      | inv u h1 ih =>
        have hEq : (⟨u⁻¹, (arm0Span P o).inv_mem h1⟩ : arm0Span P o) =
            (⟨u, h1⟩ : arm0Span P o)⁻¹ := rfl
        rw [hEq, QuotientGroup.mk_inv, ih, map_inv, map_inv]
    have hMkOne : (QuotientGroup.mk (⟨g, hg0⟩ : arm0Span P o) : Qj) = 1 := by
      rw [hFactor g hg0]
      change ψ (pairCompHom P j g) = 1
      rw [hgKer, map_one]
    exact (QuotientGroup.eq_one_iff (⟨g, hg0⟩ : arm0Span P o)).mp hMkOne

/-- **Theorem 3.2 (`19c-decidability-frontier.md` §3.2 — Commutator-Sandwich):**
For every 3-arm separate-hub problem `P` with left reference cut `o ∈ P.srcPrems`:
1. `N ≤ L₂ ∩ L₃` (`arm0KerSubgroup P o ≤ pairKerSubgroup P 1 ⊓ pairKerSubgroup P 2`);
2. `[L₂ ∩ A₀, L₃ ∩ A₀] ≤ N` (for all `x ∈ L₂ ∩ A₀` and `y ∈ L₃ ∩ A₀`, `x y x⁻¹ y⁻¹ ∈ N`);
3. `N ∩ A₀` is normal in `A₀`. -/
theorem commutator_sandwich_threeArm {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (o : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) :
    (arm0KerSubgroup P o ≤ pairKerSubgroup P 1 ⊓ pairKerSubgroup P 2) ∧
    (∀ x ∈ pairKerSubgroup P 1 ⊓ arm0Span P o,
     ∀ y ∈ pairKerSubgroup P 2 ⊓ arm0Span P o,
      x * y * x⁻¹ * y⁻¹ ∈ arm0KerSubgroup P o) ∧
    (∀ a ∈ arm0Span P o, ∀ n ∈ arm0KerSubgroup P o, a * n * a⁻¹ ∈ arm0KerSubgroup P o) := by
  have hK1 := arm0ZeroOn_eq_pairKer_inter_arm0Span P o ho 1
  have hK2 := arm0ZeroOn_eq_pairKer_inter_arm0Span P o ho 2
  refine ⟨?_, ?_, fun a ha n hn => arm0Ker_conj_mem P o ha hn⟩
  · intro g hg
    have hgA0 : g ∈ arm0Span P o := by
      have h := srcSubgroup_mem_arm0Span P o hg
      simpa [pureArm0] using h
    have hg1 : g ∈ arm0ZeroOnSubgroup P o 1 := ⟨hgA0, pureArm0 g, hg, rfl, rfl⟩
    have hg2 : g ∈ arm0ZeroOnSubgroup P o 2 := ⟨hgA0, pureArm0 g, hg, rfl, rfl⟩
    rw [hK1] at hg1
    rw [hK2] at hg2
    exact ⟨hg1.1, hg2.1⟩
  · intro x hx y hy
    rw [← hK1] at hx
    rw [← hK2] at hy
    rcases hx with ⟨_, u, hu, hu0, hu1⟩
    rcases hy with ⟨_, v, hv, hv0, hv2⟩
    have hCommU : u * v * u⁻¹ * v⁻¹ ∈ srcSubgroup P (hFree P) o :=
      (srcSubgroup P (hFree P) o).mul_mem
        ((srcSubgroup P (hFree P) o).mul_mem
          ((srcSubgroup P (hFree P) o).mul_mem hu hv)
          ((srcSubgroup P (hFree P) o).inv_mem hu))
        ((srcSubgroup P (hFree P) o).inv_mem hv)
    have hEq : pureArm0 (x * y * x⁻¹ * y⁻¹) = u * v * u⁻¹ * v⁻¹ := by
      funext a
      fin_cases a
      · simp [pureArm0, hu0, hv0]
      · change 1 = u 1 * v 1 * (u 1)⁻¹ * (v 1)⁻¹
        rw [hu1]; group
      · change 1 = u 2 * v 2 * (u 2)⁻¹ * (v 2)⁻¹
        rw [hv2]; group
    change pureArm0 (x * y * x⁻¹ * y⁻¹) ∈ srcSubgroup P (hFree P) o
    rw [hEq]; exact hCommU

lemma arm0Span_le_pairKer_of_pairConnected {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (o : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems) (j : Fin 3) (hConn : PairConnectedOn P P.srcPrems 0 j) :
    arm0Span P o ≤ pairKerSubgroup P j := by
  refine (Subgroup.closure_le (pairKerSubgroup P j)).mpr ?_
  rintro g ⟨s, hs, rfl⟩
  change pairCompHom P j ((hFree P 0 (o 0))⁻¹ * hFree P 0 (s 0)) = 1
  simp only [pairCompHom, hFree, map_mul, map_inv, FreeGroup.map.of, inv_mul_eq_one]
  congr 1
  suffices ∀ x y, Relation.ReflTransGen (SameNeighbor P P.srcPrems 0 j) x y →
      Quot.mk (SameNeighbor P P.srcPrems 0 j) x = Quot.mk (SameNeighbor P P.srcPrems 0 j) y from
    this _ _ (hConn o ho s hs)
  intro x y hPath
  induction hPath with
  | refl => rfl
  | @tail y z _ hStep ih => exact ih.trans (Quot.sound hStep)

/-- **Two-Pair Commutator Corollary:** If `B₁₂(L)` and `B₁₃(L)` are connected (with NO assumption
on `B₂₃(L)`!), then `[A₀, A₀] ≤ N`. -/
theorem twoPair_connected_commutator_in_arm0Ker {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (o : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ P.srcPrems)
    (h12 : PairConnectedOn P P.srcPrems 0 1)
    (h13 : PairConnectedOn P P.srcPrems 0 2) :
    ∀ x ∈ arm0Span P o, ∀ y ∈ arm0Span P o, x * y * x⁻¹ * y⁻¹ ∈ arm0KerSubgroup P o := by
  intro x hx y hy
  have hSand := (commutator_sandwich_threeArm P o ho).2.1
  exact hSand x ⟨arm0Span_le_pairKer_of_pairConnected P o ho 1 h12 hx, hx⟩
    y ⟨arm0Span_le_pairKer_of_pairConnected P o ho 2 h13 hy, hy⟩

/-- **One-Sided Two-Pair Connectedness (`V = {1}`, `r = (x_w, 1, 1)`):**
`P.snkPrems = {r}`, `o ∈ P.srcPrems` agrees with `r` on Arms `1` and `2` (modulo `armRep`), and
`B₁₂(L)` and `B₁₃(L)` are connected — with **no assumption whatsoever on `B₂₃(L)`**. -/
def TwoPairOneSided {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) : Prop :=
  o ∈ P.srcPrems ∧
  P.snkPrems = {r} ∧
  armRep P 1 (r 1) = armRep P 1 (o 1) ∧
  armRep P 2 (r 2) = armRep P 2 (o 2) ∧
  PairConnectedOn P P.srcPrems 0 1 ∧
  PairConnectedOn P P.srcPrems 0 2

/-- Vertex type `X₂ ⊔ X₃` of the bipartite pair graph `B₂₃(L)`. -/
private abbrev V23 (armLen : Fin 3 → ℕ) :=
  Fin (armLen 1 + 1) ⊕ Fin (armLen 2 + 1)

/-- Oriented weighted walks in `B₂₃(L)` valued in an abelian quotient group `Q`. -/
private inductive Walk23 {armLen : Fin 3 → ℕ} {Q : Type*} [Group Q]
    (P : MultiArmThetaProblem 3 armLen)
    (α : (∀ a : Fin 3, Fin (armLen a + 1)) → Q) :
    V23 armLen → V23 armLen → Q → Prop where
  | refl (v : V23 armLen) : Walk23 P α v v 1
  | fwd {s : ∀ a : Fin 3, Fin (armLen a + 1)} (hs : s ∈ P.srcPrems) :
      Walk23 P α (Sum.inl (armRep P 1 (s 1))) (Sum.inr (armRep P 2 (s 2))) (α s)
  | bwd {s : ∀ a : Fin 3, Fin (armLen a + 1)} (hs : s ∈ P.srcPrems) :
      Walk23 P α (Sum.inr (armRep P 2 (s 2))) (Sum.inl (armRep P 1 (s 1))) (α s)⁻¹
  | trans {u v w : V23 armLen} {q₁ q₂ : Q} :
      Walk23 P α u v q₁ → Walk23 P α v w q₂ → Walk23 P α u w (q₁ * q₂)

private lemma walk23_symm {armLen : Fin 3 → ℕ} {Q : Type*} [CommGroup Q]
    {P : MultiArmThetaProblem 3 armLen} {α : (∀ a : Fin 3, Fin (armLen a + 1)) → Q}
    {u v : V23 armLen} {q : Q} (h : Walk23 P α u v q) : Walk23 P α v u q⁻¹ := by
  induction h with
  | refl v => simpa using Walk23.refl (P := P) (α := α) v
  | fwd hs => exact Walk23.bwd hs
  | bwd hs => simpa using Walk23.fwd hs
  | @trans _ _ _ q₁ q₂ _ _ ih1 ih2 =>
    have hEq : (q₁ * q₂)⁻¹ = q₂⁻¹ * q₁⁻¹ := mul_inv_rev _ _
    rw [hEq]
    exact Walk23.trans ih2 ih1

/-- Boundary invariant on Arms `1` and `2` for free-group lifts of walks in `B₂₃(L)`. -/
private def walk23Boundary {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o : ∀ a : Fin 3, Fin (armLen a + 1))
    (u v : V23 armLen) (g₁ : FreeGroup (Fin (armLen 1 + 1)))
    (g₂ : FreeGroup (Fin (armLen 2 + 1))) : Prop :=
  match u, v with
  | Sum.inl b, Sum.inl b' =>
      g₁ = (hFree P 1 (o 1))⁻¹ * FreeGroup.of b * (FreeGroup.of b')⁻¹ * hFree P 1 (o 1) ∧ g₂ = 1
  | Sum.inl b, Sum.inr c' =>
      g₁ = (hFree P 1 (o 1))⁻¹ * FreeGroup.of b ∧ g₂ = (hFree P 2 (o 2))⁻¹ * FreeGroup.of c'
  | Sum.inr c, Sum.inl b' =>
      g₁ = (FreeGroup.of b')⁻¹ * hFree P 1 (o 1) ∧ g₂ = (FreeGroup.of c)⁻¹ * hFree P 2 (o 2)
  | Sum.inr c, Sum.inr c' =>
      g₁ = 1 ∧ g₂ = (FreeGroup.of c)⁻¹ * FreeGroup.of c'

/-- **Free-Group Coset Theorem under Two-Pair Connectedness (`Theorem 3.3`, core algebra):**
If `TwoPairOneSided P o r` and `IntLatticeEntails P`, then the right cut `r` already belongs to
the free-group left coset `h_o U` (with NO assumption on `B₂₃(L)`!). -/
theorem twoPair_oneSided_intLattice_implies_freeCoset {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hTP : TwoPairOneSided P o r) (hLat : IntLatticeEntails P) :
    cutElem (hFree P) r ∈ leftCosetSet (cutElem (hFree P) o) (srcSubgroup P (hFree P) o) := by
  classical
  rcases hTP with ⟨ho, hSnkEq, hr1, hr2, h12, h13⟩
  have hr : r ∈ P.snkPrems := by rw [hSnkEq]; simp
  -- Step 1: Extract `cutVec P r - cutVec P o ∈ Lsrc` (since `P.snkPrems = {r}`, `Lsnk = ⊥`).
  let Lsrc : AddSubgroup (TotalPos armLen → ℤ) :=
    AddSubgroup.closure { v | ∃ s ∈ P.srcPrems, v = cutVec P s - cutVec P o }
  have hDiffInLsrc : cutVec P r - cutVec P o ∈ Lsrc := by
    have hMem := (intLatticeEntails_iff_at P ho hr).mp hLat
    have hEq : diffLattice P o r = Lsrc := by
      unfold diffLattice
      have hSnkZero : { v : TotalPos armLen → ℤ | ∃ t ∈ P.snkPrems, v = cutVec P t - cutVec P r } =
          {0} := by
        ext v; simp [hSnkEq]
      rw [hSnkZero, AddSubgroup.closure_union]
      have hBot : AddSubgroup.closure ({0} : Set (TotalPos armLen → ℤ)) = ⊥ := by
        rw [eq_bot_iff, AddSubgroup.closure_le]; simp
      rw [hBot, sup_bot_eq]
    rw [hEq] at hMem
    have hNeg := Lsrc.neg_mem hMem
    simpa [neg_sub] using hNeg
  -- Also `armRep P 0 (r 0)` must be used in `P.srcPrems`!
  have hr0Used : ∃ s ∈ P.srcPrems, armRep P 0 (s 0) = armRep P 0 (r 0) := by
    by_cases hEqO : armRep P 0 (r 0) = armRep P 0 (o 0)
    · exact ⟨o, ho, hEqO.symm⟩
    · by_contra hNot; push Not at hNot
      have hZero : ∀ v ∈ Lsrc, v ⟨0, armRep P 0 (r 0)⟩ = 0 := fun v hv => by
        induction hv using AddSubgroup.closure_induction with
        | mem x hx =>
          rcases hx with ⟨s, hs, rfl⟩
          simp [cutVec, Ne.symm (hNot s hs), Ne.symm (hNot o ho)]
        | zero => rfl
        | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
        | neg _ _ ih => simp [ih]
      have hEval := hZero _ hDiffInLsrc
      simp [cutVec, hEqO] at hEval
  -- Step 2: Form the abelian quotient `Q₀ = A₀ ⧸ N₀` via Theorem 3.2.
  let N0 : Subgroup (arm0Span P o) :=
    { carrier := { x : arm0Span P o | x.1 ∈ arm0KerSubgroup P o }
      one_mem' := (arm0KerSubgroup P o).one_mem
      mul_mem' := fun ha hb => (arm0KerSubgroup P o).mul_mem ha hb
      inv_mem' := fun ha => (arm0KerSubgroup P o).inv_mem ha }
  have hN0Norm : N0.Normal :=
    { conj_mem := fun n hn g => arm0Ker_conj_mem P o g.2 hn }
  have : N0.Normal := hN0Norm
  let Q0 := arm0Span P o ⧸ N0
  have hQ0Comm : ∀ q₁ q₂ : Q0, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ => by
    induction q₁ using QuotientGroup.induction_on with
    | H x =>
      induction q₂ using QuotientGroup.induction_on with
      | H y =>
        apply QuotientGroup.eq.mpr
        change ((x * y)⁻¹ * (y * x)).1 ∈ arm0KerSubgroup P o
        have hEq : ((x * y)⁻¹ * (y * x)).1 = y.1⁻¹ * x.1⁻¹ * (y.1⁻¹)⁻¹ * (x.1⁻¹)⁻¹ := by
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group
        rw [hEq]
        exact twoPair_connected_commutator_in_arm0Ker P o ho h12 h13
          y.1⁻¹ ((arm0Span P o).inv_mem y.2) x.1⁻¹ ((arm0Span P o).inv_mem x.2)
  let : CommGroup Q0 := { (inferInstance : Group Q0) with mul_comm := hQ0Comm }
  let α (s : ∀ a : Fin 3, Fin (armLen a + 1)) : Q0 :=
    if hs : s ∈ P.srcPrems then
      QuotientGroup.mk
        ⟨(hFree P 0 (o 0))⁻¹ * hFree P 0 (s 0), Subgroup.subset_closure ⟨s, hs, rfl⟩⟩
    else 1
  -- Step 3: Lift every `Walk23 P α u v q` to `U` with exact `walk23Boundary`.
  have hWalkLift : ∀ {u v : V23 armLen} {q : Q0}, Walk23 P α u v q →
      ∃ g ∈ srcSubgroup P (hFree P) o,
        ∃ (hg0 : g 0 ∈ arm0Span P o),
          (QuotientGroup.mk (⟨g 0, hg0⟩ : arm0Span P o) : Q0) = q ∧
          walk23Boundary P o u v (g 1) (g 2) := by
    intro u v q hW
    induction hW with
    | refl v =>
      refine ⟨1, (srcSubgroup P (hFree P) o).one_mem, (arm0Span P o).one_mem, rfl, ?_⟩
      cases v with
      | inl b => exact ⟨by simp only [Pi.one_apply]; group, rfl⟩
      | inr c => exact ⟨rfl, by simp only [Pi.one_apply]; group⟩
    | @fwd s hs =>
      let g : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) :=
        (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s
      have hgU : g ∈ srcSubgroup P (hFree P) o := Subgroup.subset_closure ⟨s, hs, rfl⟩
      refine ⟨g, hgU, Subgroup.subset_closure ⟨s, hs, rfl⟩, ?_, rfl, rfl⟩
      simp [α, hs, g, cutElem]
    | @bwd s hs =>
      let g : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) :=
        ((cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s)⁻¹
      have hgU : g ∈ srcSubgroup P (hFree P) o :=
        (srcSubgroup P (hFree P) o).inv_mem (Subgroup.subset_closure ⟨s, hs, rfl⟩)
      refine ⟨g, hgU, (arm0Span P o).inv_mem (Subgroup.subset_closure ⟨s, hs, rfl⟩), ?_, ?_, ?_⟩
      · simp only [α, hs, ↓reduceDIte]
        rw [← QuotientGroup.mk_inv]
        rfl
      · simp [g, cutElem, hFree]
      · simp [g, cutElem, hFree]
    | @trans u v w q₁ q₂ _ _ ih1 ih2 =>
      rcases ih1 with ⟨g₁, hg₁, hg₁0, hq₁, hb₁⟩
      rcases ih2 with ⟨g₂, hg₂, hg₂0, hq₂, hb₂⟩
      refine ⟨g₁ * g₂, (srcSubgroup P (hFree P) o).mul_mem hg₁ hg₂,
        (arm0Span P o).mul_mem hg₁0 hg₂0, ?_, ?_⟩
      · have hEq : (⟨(g₁ * g₂) 0, (arm0Span P o).mul_mem hg₁0 hg₂0⟩ : arm0Span P o) =
            ⟨g₁ 0, hg₁0⟩ * ⟨g₂ 0, hg₂0⟩ := rfl
        rw [hEq, QuotientGroup.mk_mul, hq₁, hq₂]
      · cases u <;> cases v <;> cases w <;>
          simp only [walk23Boundary, Pi.mul_apply] at hb₁ hb₂ ⊢
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a]; group, by rw [h1b, h2b, one_mul]⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a]; group, by rw [h1b, h2b, one_mul]⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a]; group, by rw [h1b, h2b]; group⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a, mul_one], by rw [h1b, h2b]; group⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a]; group, by rw [h1b, h2b, mul_one]⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a]; group, by rw [h1b, h2b]; group⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a, one_mul], by rw [h1b, h2b]; group⟩
        · rcases hb₁ with ⟨h1a, h1b⟩; rcases hb₂ with ⟨h2a, h2b⟩
          exact ⟨by rw [h1a, h2a, one_mul], by rw [h1b, h2b]; group⟩
  -- Step 4: Zero holonomy around every closed walk in `B₂₃(L)` → path independence → vertex potentials!
  have hClosed : ∀ {v : V23 armLen} {q : Q0}, Walk23 P α v v q → q = 1 := fun {v q} hW => by
    rcases hWalkLift hW with ⟨g, hgU, hg0, hqEq, hb⟩
    have hg1 : g 1 = 1 ∧ g 2 = 1 := by
      cases v with
      | inl b => rcases hb with ⟨h1, h2⟩; exact ⟨by rw [h1]; group, h2⟩
      | inr c => rcases hb with ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; group⟩
    have hPure : pureArm0 (g 0) = g := by
      funext a; fin_cases a
      · rfl
      · exact hg1.1.symm
      · exact hg1.2.symm
    have hgN0 : (⟨g 0, hg0⟩ : arm0Span P o) ∈ N0 := by
      change pureArm0 (g 0) ∈ srcSubgroup P (hFree P) o
      rw [hPure]; exact hgU
    rw [← hqEq]
    exact (QuotientGroup.eq_one_iff _).mpr hgN0
  have hUnique : ∀ {u v : V23 armLen} {q₁ q₂ : Q0},
      Walk23 P α u v q₁ → Walk23 P α u v q₂ → q₁ = q₂ := fun h1 h2 => by
    have hLoop := Walk23.trans h1 (walk23_symm h2)
    exact mul_inv_eq_one.mp (hClosed hLoop)
  let Reach23 (u v : V23 armLen) : Prop := ∃ q : Q0, Walk23 P α u v q
  have hReachRefl : ∀ v, Reach23 v v := fun v => ⟨1, Walk23.refl v⟩
  have hReachSymm : ∀ {u v}, Reach23 u v → Reach23 v u := fun ⟨q, h⟩ => ⟨q⁻¹, walk23_symm h⟩
  have hReachTrans : ∀ {u v w}, Reach23 u v → Reach23 v w → Reach23 u w :=
    fun ⟨q₁, h1⟩ ⟨q₂, h2⟩ => ⟨q₁ * q₂, Walk23.trans h1 h2⟩
  let setoid23 : Setoid (V23 armLen) := ⟨Reach23, ⟨hReachRefl, hReachSymm, hReachTrans⟩⟩
  let root (v : V23 armLen) : V23 armLen := Quot.out (Quotient.mk setoid23 v)
  have hRootReach : ∀ v : V23 armLen, Reach23 (root v) v := fun v =>
    Quotient.exact (Quot.out_eq (Quotient.mk setoid23 v))
  have hRootEq : ∀ {u v : V23 armLen}, Reach23 u v → root u = root v := fun h => by
    dsimp only [root]; congr 1; exact Quotient.sound h
  let pot (v : V23 armLen) : Q0 := (hRootReach v).choose
  have hPotSpec : ∀ v : V23 armLen, Walk23 P α (root v) v (pot v) := fun v =>
    (hRootReach v).choose_spec
  let ψ1 (b : Fin (armLen 1 + 1)) : Q0 := pot (Sum.inl b)
  let ψ2 (c : Fin (armLen 2 + 1)) : Q0 := (pot (Sum.inr c))⁻¹
  have hEdgePot : ∀ s ∈ P.srcPrems,
      α s * ψ1 (armRep P 1 (s 1)) * ψ2 (armRep P 2 (s 2)) = 1 := fun s hs => by
    let u : V23 armLen := Sum.inl (armRep P 1 (s 1))
    let v : V23 armLen := Sum.inr (armRep P 2 (s 2))
    have hUV : Reach23 u v := ⟨α s, Walk23.fwd hs⟩
    have hR : root u = root v := hRootEq hUV
    have hW1 : Walk23 P α (root u) v (pot u * α s) := Walk23.trans (hPotSpec u) (Walk23.fwd hs)
    have hW2 : Walk23 P α (root u) v (pot v) := hR ▸ hPotSpec v
    have hEq : pot u * α s = pot v := hUnique hW1 hW2
    dsimp only [ψ1, ψ2]
    calc α s * pot u * (pot v)⁻¹ = (pot u * α s) * (pot v)⁻¹ := by rw [mul_comm (α s) (pot u)]
      _ = pot v * (pot v)⁻¹ := by rw [hEq]
      _ = 1 := mul_inv_cancel _
  -- Step 5: Integrate potentials into a group homomorphism `Φ : (TotalPos armLen → ℤ) →* Q0` killing `Lsrc`!
  let arm0Val (k : Fin (armLen 0 + 1)) : Q0 :=
    if hk : (hFree P 0 (o 0))⁻¹ * FreeGroup.of k ∈ arm0Span P o then
      QuotientGroup.mk ⟨(hFree P 0 (o 0))⁻¹ * FreeGroup.of k, hk⟩
    else 1
  let coordVal : TotalPos armLen → Q0
    | ⟨⟨0, _⟩, k⟩ => arm0Val k
    | ⟨⟨1, _⟩, k⟩ => ψ1 k
    | ⟨⟨2, _⟩, k⟩ => ψ2 k
  let Φ : (TotalPos armLen → ℤ) → Q0 := fun v => ∏ p : TotalPos armLen, (coordVal p) ^ (v p)
  have hΦAdd : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ * Φ v₂ := fun v₁ v₂ => by
    simp only [Φ, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  have hΦNeg : ∀ v, Φ (-v) = (Φ v)⁻¹ := fun v => by
    simp only [Φ, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
  have hΦZero : Φ 0 = 1 := by simp [Φ]
  have hΦCut : ∀ c : ∀ a : Fin 3, Fin (armLen a + 1),
      Φ (cutVec P c) =
        arm0Val (armRep P 0 (c 0)) * ψ1 (armRep P 1 (c 1)) * ψ2 (armRep P 2 (c 2)) := fun c => by
    dsimp only [Φ]
    rw [Fintype.prod_sigma, Fin.prod_univ_three]
    have hArm : ∀ a : Fin 3,
        (∏ k : Fin (armLen a + 1), (coordVal ⟨a, k⟩) ^ (cutVec P c ⟨a, k⟩)) =
          coordVal ⟨a, armRep P a (c a)⟩ := fun a => by
      rw [Finset.prod_eq_single (armRep P a (c a))]
      · simp [cutVec]
      · intro k _ hne; simp [cutVec, hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hArm 0, hArm 1, hArm 2]
  have hΦSrcOne : ∀ s ∈ P.srcPrems, Φ (cutVec P s) = 1 := fun s hs => by
    rw [hΦCut s]
    have hMem : (hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (s 0)) ∈ arm0Span P o :=
      Subgroup.subset_closure ⟨s, hs, rfl⟩
    have hVal : arm0Val (armRep P 0 (s 0)) = α s := by
      dsimp only [arm0Val, α]
      simp only [hMem, hs, ↓reduceDIte]
      rfl
    rw [hVal]
    exact hEdgePot s hs
  have hΦKillLsrc : ∀ v ∈ Lsrc, Φ v = 1 := fun v hv => by
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨s, hs, rfl⟩
      rw [sub_eq_add_neg, hΦAdd, hΦNeg, hΦSrcOne s hs, hΦSrcOne o ho, inv_one, mul_one]
    | zero => exact hΦZero
    | add _ _ _ _ ih1 ih2 => rw [hΦAdd, ih1, ih2, mul_one]
    | neg _ _ ih => rw [hΦNeg, ih, inv_one]
  -- Step 6: Apply `Φ` to `cutVec P r - cutVec P o ∈ Lsrc` to deduce `(o₀⁻¹ r₀) ∈ N`!
  have hΦDiff := hΦKillLsrc _ hDiffInLsrc
  rw [sub_eq_add_neg, hΦAdd, hΦNeg, hΦCut r, hΦCut o] at hΦDiff
  have hOVal : arm0Val (armRep P 0 (o 0)) = 1 := by
    have hMem : (hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (o 0)) ∈ arm0Span P o :=
      Subgroup.subset_closure ⟨o, ho, rfl⟩
    simp only [arm0Val, hMem, ↓reduceDIte]
    have hEq : (⟨(hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (o 0)), hMem⟩ : arm0Span P o) = 1 :=
      Subtype.ext (inv_mul_cancel _)
    rw [hEq]; rfl
  rw [hr1, hr2, hOVal, one_mul] at hΦDiff
  have hrValOne : arm0Val (armRep P 0 (r 0)) = 1 := by
    have hCancel :
        arm0Val (armRep P 0 (r 0)) * ψ1 (armRep P 1 (o 1)) * ψ2 (armRep P 2 (o 2)) *
          (ψ1 (armRep P 1 (o 1)) * ψ2 (armRep P 2 (o 2)))⁻¹ =
        arm0Val (armRep P 0 (r 0)) := by
      rw [mul_assoc (arm0Val _), mul_inv_cancel_right]
    rw [← hCancel, hΦDiff]
  rcases hr0Used with ⟨sr, hsr, hsrEq⟩
  have hr0Mem : (hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (r 0)) ∈ arm0Span P o := by
    rw [← hsrEq]; exact Subgroup.subset_closure ⟨sr, hsr, rfl⟩
  simp only [arm0Val, hr0Mem, ↓reduceDIte] at hrValOne
  have hr0InN : (hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (r 0)) ∈ arm0KerSubgroup P o :=
    (QuotientGroup.eq_one_iff
      (⟨(hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (r 0)), hr0Mem⟩ : arm0Span P o)).mp hrValOne
  -- `pureArm0 (o₀⁻¹ r₀) = (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) r`!
  change (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) r ∈ srcSubgroup P (hFree P) o
  have hEqCut : (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) r =
      pureArm0 ((hFree P 0 (o 0))⁻¹ * FreeGroup.of (armRep P 0 (r 0))) := by
    funext a
    fin_cases a
    · rfl
    · change (hFree P 1 (o 1))⁻¹ * hFree P 1 (r 1) = 1
      simp only [hFree, hr1, inv_mul_cancel]
    · change (hFree P 2 (o 2))⁻¹ * hFree P 2 (r 2) = 1
      simp only [hFree, hr2, inv_mul_cancel]
  rw [hEqCut]
  exact hr0InN

/-- **Positive Direction of Theorem 3.3 (All Fields `K`):**
Under `TwoPairOneSided P o r` (only `B₁₂(L)` and `B₁₃(L)` connected; `B₂₃(L)` arbitrary!),
integral-lattice membership implies `ThreeArmInvEntails K P` over *every* field `K`. -/
theorem twoPair_oneSided_intLattice_implies_invEntails {K : Type} [Field K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hTP : TwoPairOneSided P o r) (hLat : IntLatticeEntails P) :
    ThreeArmInvEntails K P := by
  have ho : o ∈ P.srcPrems := hTP.1
  have hr : r ∈ P.snkPrems := by rw [hTP.2.1]; simp
  have hxU := twoPair_oneSided_intLattice_implies_freeCoset P o r hTP hLat
  intro D _ _ T₀ T₁ hInv hAgree
  by_contra hSep
  rcases invMultiArmTwin_implies_cosets_disjoint P o r ho hr T₀ T₁ hInv hAgree hSep with
    ⟨h, hInt, hDisj⟩
  let eval : (∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) →*
      (∀ a : Fin 3, Matrix.GeneralLinearGroup (D a) K) :=
    { toFun := fun w a => FreeGroup.lift (h a) (w a)
      map_one' := funext fun a => by simp
      map_mul' := fun w₁ w₂ => funext fun a => by simp }
  have hEvalCut : ∀ s, eval (cutElem (hFree P) s) = cutElem h s := fun s => funext fun a => by
    simp only [eval, MonoidHom.coe_mk, OneHom.coe_mk, cutElem, hFree, FreeGroup.lift_apply_of]
    exact ((respectsIntervals_iff_armRep P h).mp hInt a (s a)).symm
  have hEvalU : eval (cutElem (hFree P) r) ∈ leftCosetSet (cutElem h o) (srcSubgroup P h o) := by
    change (cutElem h o)⁻¹ * eval (cutElem (hFree P) r) ∈ srcSubgroup P h o
    rw [← hEvalCut o, ← map_inv, ← map_mul]
    have hMap : ∀ w ∈ srcSubgroup P (hFree P) o, eval w ∈ srcSubgroup P h o := fun w hw => by
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨s, hs, rfl⟩
        rw [map_mul, map_inv, hEvalCut o, hEvalCut s]
        exact Subgroup.subset_closure ⟨s, hs, rfl⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    exact hMap _ hxU
  have hEvalV : eval (cutElem (hFree P) r) ∈ leftCosetSet (cutElem h r) (snkSubgroup P h r) := by
    rw [hEvalCut r]
    exact cutElem_mem_snkCoset hr
  exact Set.disjoint_left.mp hDisj hEvalU hEvalV

/-- **Theorem 3.3A (`19c-decidability-frontier.md` §3.2 — Integral-Lattice Equivalence for Two-Pair `V = {1}`):**
Over any characteristic-0 field `K` (in particular `ℚ`, `ℝ`, and `ℂ`), under `TwoPairOneSided P o r`
(only `B₁₂(L)` and `B₁₃(L)` connected; `B₂₃(L)` completely arbitrary), invertible separate-hub
entailment is equivalent to `IntLatticeEntails P`. -/
theorem twoPair_oneSided_inv_iff_intLattice {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hTP : TwoPairOneSided P o r) :
    ThreeArmInvEntails K P ↔ IntLatticeEntails P := by
  have hSrcNE : P.srcPrems.Nonempty := ⟨o, hTP.1⟩
  have hSnkNE : P.snkPrems.Nonempty := ⟨r, by rw [hTP.2.1]; simp⟩
  constructor
  · intro hEnt
    have hSpec := pairwiseConnectedInvDecide_spec P hSrcNE hSnkNE
    cases hB : pairwiseConnectedInvDecide P with
    | true => exact hSpec.1 hB
    | false =>
      rcases (hSpec.2 hB).2 with ⟨m, hm2, φ, o', r', _, _, hIntφ, hSrcφ, hSnkφ, hSepφ⟩
      exact absurd hEnt
        (cyclicPermInvTwin_of_zmodGauge (K := K) hm2 P φ hIntφ o' r' hSrcφ hSnkφ hSepφ).not_invEntails
  · exact twoPair_oneSided_intLattice_implies_invEntails P o r hTP

/-- **Theorem 3.3B (`19c-decidability-frontier.md` §3.2 — Two-Pair-Graph Scalar Collapse `d = 1` over `ℂ`):**
Under `TwoPairOneSided P o r` (`V = {1}`, only `B₁₂(L)` and `B₁₃(L)` connected, `B₂₃(L)` arbitrary),
an invertible separator exists over `ℂ` if and only if an invertible scalar (`d = 1`) complex
separator exists (`InvTwinLE ℂ P 1`, and in particular `TwinLE ℂ _ _ 1`). -/
theorem twoPair_oneSided_scalar_collapse_complex {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hTP : TwoPairOneSided P o r) :
    (¬ ThreeArmInvEntails ℂ P ↔ InvTwinLE ℂ P 1) ∧
    (¬ ThreeArmInvEntails ℂ P → TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1) := by
  have hSrcNE : P.srcPrems.Nonempty := ⟨o, hTP.1⟩
  have hSnkNE : P.snkPrems.Nonempty := ⟨r, by rw [hTP.2.1]; simp⟩
  have hMain : ¬ ThreeArmInvEntails ℂ P ↔ InvTwinLE ℂ P 1 := by
    constructor
    · intro hNot
      have hNotLat : ¬ IntLatticeEntails P := fun hLat =>
        hNot ((twoPair_oneSided_inv_iff_intLattice (K := ℂ) P o r hTP).mpr hLat)
      have hSpec := pairwiseConnectedInvDecide_spec P hSrcNE hSnkNE
      cases hB : pairwiseConnectedInvDecide P with
      | true => exact absurd (hSpec.1 hB) hNotLat
      | false =>
        rcases (hSpec.2 hB).2 with ⟨m, hm2, φ, o', r', _, _, hIntφ, hSrcφ, hSnkφ, hSepφ⟩
        exact dim1_of_zmodGauge_gen (K := ℂ) hm2 P φ hIntφ o' r' hSrcφ hSnkφ hSepφ
    · exact InvTwinLE.not_invEntails
  exact ⟨hMain, fun hNot => (hMain.mp hNot).toTwinLE⟩

/-- Exact decidability of `ThreeArmInvEntails K P` under `TwoPairOneSided P o r` via the
computable integral-lattice checker `pairwiseConnectedInvDecide`. -/
def twoPair_oneSided_inv_decidable {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hTP : TwoPairOneSided P o r) :
    Decidable (ThreeArmInvEntails K P) := by
  have hSrcNE : P.srcPrems.Nonempty := ⟨o, hTP.1⟩
  have hSnkNE : P.snkPrems.Nonempty := ⟨r, by rw [hTP.2.1]; simp⟩
  have hIff : pairwiseConnectedInvDecide P = true ↔ ThreeArmInvEntails K P := by
    rw [twoPair_oneSided_inv_iff_intLattice (K := K) P o r hTP]
    have hSpec := pairwiseConnectedInvDecide_spec P hSrcNE hSnkNE
    constructor
    · exact hSpec.1
    · intro hLat
      cases hB : pairwiseConnectedInvDecide P with
      | true => rfl
      | false => exact absurd hLat (hSpec.2 hB).1
  exact decidable_of_iff (pairwiseConnectedInvDecide P = true) hIff

/-! ### Explicit `B₂₃`-Disconnected Examples from `19c-decidability-check.py` -/

private def cut3 (a b c : Fin 3) : ∀ _ : Fin 3, Fin (2 + 1)
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

/-- Non-entailing `V = {1}` example (`19c-decidability-check.py`):
`L_nonent = [(0,0,0), (1,1,0), (1,0,1), (0,1,1), (2,1,0), (2,2,2)]`, `r = (2,0,0)`.
`B₁₂` and `B₁₃` are connected, while `B₂₃` has 2 connected components `{0,1}` and `{2}`! -/
def twoPairNonEntProblem : MultiArmThetaProblem 3 (fun _ => 2) where
  armLen_pos := fun _ => by decide
  intervals := ∅
  intervals_lt := by simp
  srcPrems := {cut3 0 0 0, cut3 1 1 0, cut3 1 0 1, cut3 0 1 1, cut3 2 1 0, cut3 2 2 2}
  snkPrems := {cut3 2 0 0}

/-- Entailing `V = {1}` example (`19c-decidability-check.py`):
`L_ent = L_nonent ∪ {(0,2,2)}`, `r = (2,0,0)`. `B₂₃` is still disconnected (2 components), yet
`(2,0,0) = (2,2,2) - (0,2,2) + (0,0,0)` forces all-field invertible entailment! -/
def twoPairEntProblem : MultiArmThetaProblem 3 (fun _ => 2) where
  armLen_pos := fun _ => by decide
  intervals := ∅
  intervals_lt := by simp
  srcPrems := insert (cut3 0 2 2) twoPairNonEntProblem.srcPrems
  snkPrems := {cut3 2 0 0}

private lemma armRep_of_empty_intervals {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (hInt : P.intervals = ∅) (a : Fin 3)
    (x : Fin (armLen a + 1)) : armRep P a x = x := by
  suffices ∀ u v, Relation.EqvGen (armStep P a) u v → u = v from (this _ _ (armRep_eqv P a x)).symm
  intro u v huv
  induction huv with
  | rel u' v' h' => simp [armStep, hInt] at h'
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma twoPairNonEnt_B12_step01 :
    SameNeighbor twoPairNonEntProblem twoPairNonEntProblem.srcPrems 0 1 0 1 := by
  refine ⟨cut3 0 0 0, by simp [twoPairNonEntProblem], cut3 1 0 1, by simp [twoPairNonEntProblem], ?_, ?_, ?_⟩
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 0
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 1
  · simp [armRep_of_empty_intervals twoPairNonEntProblem rfl, cut3]

private lemma twoPairNonEnt_B12_step12 :
    SameNeighbor twoPairNonEntProblem twoPairNonEntProblem.srcPrems 0 1 1 2 := by
  refine ⟨cut3 1 1 0, by simp [twoPairNonEntProblem], cut3 2 1 0, by simp [twoPairNonEntProblem], ?_, ?_, ?_⟩
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 1
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 2
  · simp [armRep_of_empty_intervals twoPairNonEntProblem rfl, cut3]

private lemma twoPairNonEnt_B13_step01 :
    SameNeighbor twoPairNonEntProblem twoPairNonEntProblem.srcPrems 0 2 0 1 := by
  refine ⟨cut3 0 0 0, by simp [twoPairNonEntProblem], cut3 1 1 0, by simp [twoPairNonEntProblem], ?_, ?_, ?_⟩
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 0
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 1
  · simp [armRep_of_empty_intervals twoPairNonEntProblem rfl, cut3]

private lemma twoPairNonEnt_B13_step12 :
    SameNeighbor twoPairNonEntProblem twoPairNonEntProblem.srcPrems 0 2 1 2 := by
  refine ⟨cut3 1 1 0, by simp [twoPairNonEntProblem], cut3 2 1 0, by simp [twoPairNonEntProblem], ?_, ?_, ?_⟩
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 1
  · exact armRep_of_empty_intervals twoPairNonEntProblem rfl 0 2
  · simp [armRep_of_empty_intervals twoPairNonEntProblem rfl, cut3]

private lemma reflTransGen_symm_of_step {α : Type*} {R : α → α → Prop}
    (hSym : ∀ a b, R a b → R b a) {a b : α} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hStep ih => exact Relation.ReflTransGen.head (hSym _ _ hStep) ih

private lemma sameNeighbor_symm {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (side : Finset (∀ a : Fin 3, Fin (armLen a + 1))) (i j : Fin 3)
    (x y : Fin (armLen i + 1)) (h : SameNeighbor P side i j x y) :
    SameNeighbor P side i j y x := by
  rcases h with ⟨s₁, hs₁, s₂, hs₂, h1, h2, hj⟩
  exact ⟨s₂, hs₂, s₁, hs₁, h2, h1, hj.symm⟩

private lemma pairConnected_fin3_of_01_12 {P : MultiArmThetaProblem 3 (fun _ => 2)}
    (hInt : P.intervals = ∅) (j : Fin 3)
    (h01 : SameNeighbor P P.srcPrems 0 j 0 1)
    (h12 : SameNeighbor P P.srcPrems 0 j 1 2) :
    PairConnectedOn P P.srcPrems 0 j := by
  intro s₁ _ s₂ _
  rw [armRep_of_empty_intervals P hInt, armRep_of_empty_intervals P hInt]
  have hReach0 : ∀ x : Fin 3, Relation.ReflTransGen (SameNeighbor P P.srcPrems 0 j) 0 x := by
    intro x; fin_cases x
    · exact .refl
    · exact .single h01
    · exact .tail (.single h01) h12
  exact Relation.ReflTransGen.trans
    (reflTransGen_symm_of_step (sameNeighbor_symm P P.srcPrems 0 j) (hReach0 (s₁ 0)))
    (hReach0 (s₂ 0))

theorem twoPairNonEnt_is_twoPairOneSided :
    TwoPairOneSided twoPairNonEntProblem (cut3 0 0 0) (cut3 2 0 0) := by
  refine ⟨by simp [twoPairNonEntProblem], rfl, ?_, ?_, ?_, ?_⟩
  · simp [armRep_of_empty_intervals twoPairNonEntProblem rfl, cut3]
  · simp [armRep_of_empty_intervals twoPairNonEntProblem rfl, cut3]
  · exact pairConnected_fin3_of_01_12 rfl 1 twoPairNonEnt_B12_step01 twoPairNonEnt_B12_step12
  · exact pairConnected_fin3_of_01_12 rfl 2 twoPairNonEnt_B13_step01 twoPairNonEnt_B13_step12

theorem twoPairEnt_is_twoPairOneSided :
    TwoPairOneSided twoPairEntProblem (cut3 0 0 0) (cut3 2 0 0) := by
  have hSub : twoPairNonEntProblem.srcPrems ⊆ twoPairEntProblem.srcPrems := by
    intro s hs; exact Finset.mem_insert_of_mem hs
  have hLift : ∀ j x y, SameNeighbor twoPairNonEntProblem twoPairNonEntProblem.srcPrems 0 j x y →
      SameNeighbor twoPairEntProblem twoPairEntProblem.srcPrems 0 j x y := fun j x y h => by
    rcases h with ⟨s₁, hs₁, s₂, hs₂, h1, h2, hj⟩
    rw [armRep_of_empty_intervals twoPairNonEntProblem rfl] at h1 h2 hj
    rw [armRep_of_empty_intervals twoPairNonEntProblem rfl] at hj
    exact ⟨s₁, hSub hs₁, s₂, hSub hs₂,
      by rw [armRep_of_empty_intervals twoPairEntProblem rfl]; exact h1,
      by rw [armRep_of_empty_intervals twoPairEntProblem rfl]; exact h2,
      by rw [armRep_of_empty_intervals twoPairEntProblem rfl, armRep_of_empty_intervals twoPairEntProblem rfl]; exact hj⟩
  refine ⟨by simp [twoPairEntProblem, twoPairNonEntProblem], rfl, ?_, ?_, ?_, ?_⟩
  · simp [armRep_of_empty_intervals twoPairEntProblem rfl, cut3]
  · simp [armRep_of_empty_intervals twoPairEntProblem rfl, cut3]
  · exact pairConnected_fin3_of_01_12 rfl 1
      (hLift 1 0 1 twoPairNonEnt_B12_step01) (hLift 1 1 2 twoPairNonEnt_B12_step12)
  · exact pairConnected_fin3_of_01_12 rfl 2
      (hLift 2 0 1 twoPairNonEnt_B13_step01) (hLift 2 1 2 twoPairNonEnt_B13_step12)

/-- In BOTH `twoPairNonEntProblem` and `twoPairEntProblem`, `B₂₃(L)` is **disconnected**
(separating `{0, 1}` from `{2}`), proving Theorem 3.3 strictly generalizes Round 18c! -/
theorem twoPairEnt_B23_disconnected :
    ¬ PairConnectedOn twoPairEntProblem twoPairEntProblem.srcPrems 1 2 := by
  intro hConn
  have hPath := hConn (cut3 0 0 0) (by simp [twoPairEntProblem, twoPairNonEntProblem])
    (cut3 2 2 2) (by simp [twoPairEntProblem, twoPairNonEntProblem])
  rw [armRep_of_empty_intervals twoPairEntProblem rfl, armRep_of_empty_intervals twoPairEntProblem rfl] at hPath
  have hPres : ∀ x y : Fin 3,
      Relation.ReflTransGen (SameNeighbor twoPairEntProblem twoPairEntProblem.srcPrems 1 2) x y →
      x ≠ 2 → y ≠ 2 := fun x y h => by
    induction h with
    | refl => exact id
    | @tail u v _ hStep ih =>
      intro hx
      have hu : u ≠ 2 := ih hx
      rcases hStep with ⟨s₁, hs₁, s₂, hs₂, h1, h2, hj⟩
      rw [armRep_of_empty_intervals twoPairEntProblem rfl] at h1 h2 hj
      rw [armRep_of_empty_intervals twoPairEntProblem rfl] at hj
      simp only [twoPairEntProblem, twoPairNonEntProblem, Finset.mem_insert,
        Finset.mem_singleton] at hs₁ hs₂
      rcases hs₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hs₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [cut3] at h1 h2 hj; subst h1; subst h2;
         first | exact absurd hj (by decide) | exact absurd rfl hu | decide)
  exact hPres 0 2 hPath (by decide) rfl

theorem twoPairNonEnt_B23_disconnected :
    ¬ PairConnectedOn twoPairNonEntProblem twoPairNonEntProblem.srcPrems 1 2 := by
  intro hConn
  apply twoPairEnt_B23_disconnected
  intro s₁ hs₁ s₂ hs₂
  -- Every arm-1 label used in `twoPairEntProblem` is already in `twoPairNonEntProblem` (`(0,2,2)` shares `b=2` with `(2,2,2)`).
  have hSub : twoPairNonEntProblem.srcPrems ⊆ twoPairEntProblem.srcPrems := by
    intro s hs; exact Finset.mem_insert_of_mem hs
  have hLift : ∀ x y,
      Relation.ReflTransGen (SameNeighbor twoPairNonEntProblem twoPairNonEntProblem.srcPrems 1 2) x y →
      Relation.ReflTransGen (SameNeighbor twoPairEntProblem twoPairEntProblem.srcPrems 1 2) x y :=
    fun x y h => by
      induction h with
      | refl => exact .refl
      | tail _ hStep ih =>
        rcases hStep with ⟨a₁, ha₁, a₂, ha₂, h1, h2, hj⟩
        rw [armRep_of_empty_intervals twoPairNonEntProblem rfl] at h1 h2 hj
        rw [armRep_of_empty_intervals twoPairNonEntProblem rfl] at hj
        exact .tail ih ⟨a₁, hSub ha₁, a₂, hSub ha₂,
          by rw [armRep_of_empty_intervals twoPairEntProblem rfl]; exact h1,
          by rw [armRep_of_empty_intervals twoPairEntProblem rfl]; exact h2,
          by rw [armRep_of_empty_intervals twoPairEntProblem rfl, armRep_of_empty_intervals twoPairEntProblem rfl]; exact hj⟩
  have hFind : ∀ s ∈ twoPairEntProblem.srcPrems,
      ∃ s' ∈ twoPairNonEntProblem.srcPrems, s' 1 = s 1 := fun s hs => by
    simp only [twoPairEntProblem, Finset.mem_insert] at hs
    rcases hs with rfl | hs'
    · exact ⟨cut3 2 2 2, by simp [twoPairNonEntProblem], rfl⟩
    · exact ⟨s, hs', rfl⟩
  rcases hFind s₁ hs₁ with ⟨s₁', hs₁', he₁⟩
  rcases hFind s₂ hs₂ with ⟨s₂', hs₂', he₂⟩
  have hP := hConn s₁' hs₁' s₂' hs₂'
  rw [armRep_of_empty_intervals twoPairNonEntProblem rfl, armRep_of_empty_intervals twoPairNonEntProblem rfl] at hP
  rw [armRep_of_empty_intervals twoPairEntProblem rfl, armRep_of_empty_intervals twoPairEntProblem rfl]
  rw [← he₁, ← he₂]
  exact hLift _ _ hP

/-- Explicit `d = 1` (`{±1}`) scalar separator for `twoPairNonEntProblem` over `ℂ` (via the
`ZMod 2` gauge `χ₁ = (1, -1, -1), χ₂ = (1, -1, 1), χ₃ = (1, -1, -1)` from `19c-decidability-check.py`). -/
theorem twoPairNonEnt_scalar_separator_complex :
    InvTwinLE ℂ twoPairNonEntProblem 1 ∧ ¬ ThreeArmInvEntails ℂ twoPairNonEntProblem := by
  let φ : ∀ a : Fin 3, Fin 3 → ZMod 2
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => 1
    | ⟨2, _⟩, ⟨2, _⟩ => 1
  have hTwin : InvTwinLE ℂ twoPairNonEntProblem 1 :=
    dim1_of_zmodGauge_gen (K := ℂ) (m := 2) (by decide) twoPairNonEntProblem φ
      (by intro iv hiv; simp [twoPairNonEntProblem] at hiv)
      (cut3 0 0 0) (cut3 2 0 0)
      (by
        intro s hs
        simp only [twoPairNonEntProblem, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by
        intro t ht
        simp only [twoPairNonEntProblem, Finset.mem_singleton] at ht
        subst ht; rfl)
      (by decide)
  exact ⟨hTwin, hTwin.not_invEntails⟩

/-- Exact all-field invertible entailment for the `B₂₃`-disconnected example `twoPairEntProblem`. -/
theorem twoPairEnt_invEntails (K : Type) [Field K] :
    ThreeArmInvEntails K twoPairEntProblem := by
  refine twoPair_oneSided_intLattice_implies_invEntails twoPairEntProblem
    (cut3 0 0 0) (cut3 2 0 0) twoPairEnt_is_twoPairOneSided ?_
  refine ⟨cut3 0 0 0, by simp [twoPairEntProblem, twoPairNonEntProblem],
    cut3 2 0 0, by simp [twoPairEntProblem], ?_⟩
  have h222 : cutVec twoPairEntProblem (cut3 2 2 2) - cutVec twoPairEntProblem (cut3 0 0 0) ∈
      diffLattice twoPairEntProblem (cut3 0 0 0) (cut3 2 0 0) :=
    AddSubgroup.subset_closure (Or.inl ⟨cut3 2 2 2, by simp [twoPairEntProblem, twoPairNonEntProblem], rfl⟩)
  have h022 : cutVec twoPairEntProblem (cut3 0 2 2) - cutVec twoPairEntProblem (cut3 0 0 0) ∈
      diffLattice twoPairEntProblem (cut3 0 0 0) (cut3 2 0 0) :=
    AddSubgroup.subset_closure (Or.inl ⟨cut3 0 2 2, by simp [twoPairEntProblem], rfl⟩)
  have hEq : cutVec twoPairEntProblem (cut3 0 0 0) - cutVec twoPairEntProblem (cut3 2 0 0) =
      (cutVec twoPairEntProblem (cut3 0 2 2) - cutVec twoPairEntProblem (cut3 0 0 0)) -
      (cutVec twoPairEntProblem (cut3 2 2 2) - cutVec twoPairEntProblem (cut3 0 0 0)) := by
    funext ⟨a, k⟩
    simp only [Pi.sub_apply, cutVec, armRep_of_empty_intervals twoPairEntProblem rfl]
    fin_cases a <;> fin_cases k <;> decide
  rw [hEq]
  exact AddSubgroup.sub_mem _ h022 h222

end TwoPairScalarCollapse

/-! ==========================================================================
## Part 3 — Multi-Hub Slofstra LCS Compiler & Mermin–Peres Pauli-32 Witness
========================================================================== -/

section MultiHubLCSAndMerminPeres

/-- Hubs of the `(M + 2)`-hub Slofstra LCS graph `G(LCS)`:
central diagonal hub `D`, target hub `T`, and `M` 3-leg constraint hubs `H₀, …, H_{M-1}`. -/
inductive LCSSite (M : ℕ) where
  | hubD
  | hubT
  | hubH (r : Fin M)
  deriving DecidableEq, Repr

/-- Legs of `G(LCS)`: Arm `0`, Arms `R_r` (`D — H_r`), and auxiliary arms `B_r, C_r` (`H_r — T`). -/
inductive LCSLeg (M : ℕ) where
  | leg0
  | legR (r : Fin M)
  | legB (r : Fin M)
  | legC (r : Fin M)
  deriving DecidableEq, Repr

instance {M : ℕ} : Fintype (LCSSite M) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ Fin M)
    { toFun := fun
        | Sum.inl () => .hubD
        | Sum.inr (Sum.inl ()) => .hubT
        | Sum.inr (Sum.inr r) => .hubH r
      invFun := fun
        | .hubD => Sum.inl ()
        | .hubT => Sum.inr (Sum.inl ())
        | .hubH r => Sum.inr (Sum.inr r)
      left_inv := by rintro (⟨⟩ | ⟨⟩ | r) <;> rfl
      right_inv := by rintro (_ | _ | r) <;> rfl }

instance {M : ℕ} : Fintype (LCSLeg M) :=
  Fintype.ofEquiv (Unit ⊕ Fin M ⊕ Fin M ⊕ Fin M)
    { toFun := fun
        | Sum.inl () => .leg0
        | Sum.inr (Sum.inl r) => .legR r
        | Sum.inr (Sum.inr (Sum.inl r)) => .legB r
        | Sum.inr (Sum.inr (Sum.inr r)) => .legC r
      invFun := fun
        | .leg0 => Sum.inl ()
        | .legR r => Sum.inr (Sum.inl r)
        | .legB r => Sum.inr (Sum.inr (Sum.inl r))
        | .legC r => Sum.inr (Sum.inr (Sum.inr r))
      left_inv := by rintro (⟨⟩ | r | r | r) <;> rfl
      right_inv := by rintro (_ | r | r | r) <;> rfl }

lemma lcsSite_card (M : ℕ) : Fintype.card (LCSSite M) = M + 2 := by
  have h := Fintype.card_congr
    { toFun := fun
        | LCSSite.hubD => (Sum.inl () : Unit ⊕ Unit ⊕ Fin M)
        | LCSSite.hubT => Sum.inr (Sum.inl ())
        | LCSSite.hubH r => Sum.inr (Sum.inr r)
      invFun := fun
        | Sum.inl () => .hubD
        | Sum.inr (Sum.inl ()) => .hubT
        | Sum.inr (Sum.inr r) => .hubH r
      left_inv := by rintro (_ | _ | r) <;> rfl
      right_inv := by rintro (⟨⟩ | ⟨⟩ | r) <;> rfl }
  rw [h]; simp; omega

/-- Hypergraph incidence map of the `(M + 2)`-hub graph `G(LCS)`:
- `D` has degree `M + 1`: `{leg0} ∪ {legR r | r : Fin M}`
- `H_r` has degree `3`: `{legR r, legB r, legC r}`
- `T` has degree `2M + 1`: `{leg0} ∪ {legB r | r : Fin M} ∪ {legC r | r : Fin M}`. -/
def lcsHubInc (M : ℕ) : LCSSite M → Finset (LCSLeg M)
  | .hubD => insert .leg0 (Finset.univ.image .legR)
  | .hubH r => {.legR r, .legB r, .legC r}
  | .hubT => insert .leg0 (Finset.univ.image .legB ∪ Finset.univ.image .legC)

/-- Regular-action hub cut agreement: `T^A v` matches `T^B v` shifted by the group cut tuple `c`
on all legs incident to hub `v`. -/
def HubCutAgrees {E L : Type} {K : Type} [Field K]
    {G : L → Type} [∀ l, Group (G l)]
    {inc : E → Finset L}
    (TA TB : ∀ e : E, HNTensorK K G (inc e))
    (v : E) (c : ∀ l : inc v, G l.1) : Prop :=
  ∀ x : LegAssign G (inc v), TA v x = TB v (fun l => c l * x l)

/-- Exact equivalence between `HubCutAgrees` and literal permutation-matrix contraction of hub `v`
with left-shift permutation matrices `P(c l) (y, x) = δ_{y, c l * x}` on every incident leg. -/
lemma hubCutAgrees_iff_permContr {E L : Type} {K : Type} [Field K]
    {G : L → Type} [∀ l, Group (G l)] [∀ l, Fintype (G l)] [∀ l, DecidableEq (G l)]
    {inc : E → Finset L}
    (TA TB : ∀ e : E, HNTensorK K G (inc e))
    (v : E) (c : ∀ l : inc v, G l.1) :
    HubCutAgrees TA TB v c ↔
      ∀ x : LegAssign G (inc v),
        TA v x = ∑ y : LegAssign G (inc v),
          (∏ l : inc v, if y l = c l * x l then (1 : K) else 0) * TB v y := by
  refine forall_congr' fun x => ?_
  have hSum : (∑ y : LegAssign G (inc v),
      (∏ l : inc v, if y l = c l * x l then (1 : K) else 0) * TB v y) =
      TB v (fun l => c l * x l) := by
    rw [Finset.sum_eq_single (fun l => c l * x l)]
    · simp
    · intro y _ hne
      have ⟨l, hl⟩ : ∃ l : inc v, y l ≠ c l * x l := by
        by_contra hAll; push Not at hAll; exact hne (funext hAll)
      rw [Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl]), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [hSum]

/-- `C₂ = Bool` packaged as a `CommGroup` under `xor` (zero-overhead finite order-2 group). -/
@[ext]
structure BitC2 where
  val : Bool
  deriving DecidableEq, Repr

instance : Fintype BitC2 :=
  Fintype.ofEquiv Bool ⟨BitC2.mk, BitC2.val, fun _ => rfl, fun _ => rfl⟩

instance : CommGroup BitC2 where
  one := ⟨false⟩
  mul a b := ⟨xor a.val b.val⟩
  inv a := a
  mul_assoc a b c := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by rcases a with ⟨a⟩; cases a <;> rfl
  mul_one a := by rcases a with ⟨a⟩; cases a <;> rfl
  inv_mul_cancel a := by rcases a with ⟨a⟩; cases a <;> rfl
  mul_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; cases a <;> cases b <;> rfl

lemma bitC2_card : Fintype.card BitC2 = 2 := by decide

@[simp] private lemma bitC2_mul_mk (a b : Bool) :
    (⟨a⟩ : BitC2) * ⟨b⟩ = ⟨xor a b⟩ := rfl

/-- Wire group assignment for the `(M + 2)`-hub LCS completeness construction:
`Q` on Arms `0` and `R_r`, `BitC2` (order `2`) on auxiliary arms `B_r` and `C_r`. -/
def lcsDom (Q : Type) (M : ℕ) : LCSLeg M → Type
  | .leg0 => Q
  | .legR _ => Q
  | .legB _ => BitC2
  | .legC _ => BitC2

instance {Q : Type} [Group Q] {M : ℕ} (l : LCSLeg M) : Group (lcsDom Q M l) := by
  cases l <;> dsimp [lcsDom] <;> infer_instance

instance {Q : Type} [Fintype Q] {M : ℕ} (l : LCSLeg M) : Fintype (lcsDom Q M l) := by
  cases l <;> dsimp [lcsDom] <;> infer_instance

instance {Q : Type} [DecidableEq Q] {M : ℕ} (l : LCSLeg M) : DecidableEq (lcsDom Q M l) := by
  cases l <;> dsimp [lcsDom] <;> infer_instance

/-- The 4-element (or smaller) constraint subgroup
`U(a, b, c) = {(1,0,0), (a,1,0), (b,0,1), (c,1,1)} ⊆ Q × C₂ × C₂`. -/
def tripleSubgroupPred {Q : Type} [Group Q] (a b c : Q) (q : Q) (u v : BitC2) : Prop :=
  (q = 1 ∧ u = ⟨false⟩ ∧ v = ⟨false⟩) ∨
  (q = a ∧ u = ⟨true⟩ ∧ v = ⟨false⟩) ∨
  (q = b ∧ u = ⟨false⟩ ∧ v = ⟨true⟩) ∨
  (q = c ∧ u = ⟨true⟩ ∧ v = ⟨true⟩)

/-- Subgroup closure & invariance of `U(a, b, c)` under left multiplication whenever
`a² = 1`, `b² = 1`, `a b = b a`, and `a b = c`. -/
lemma tripleSubgroupPred_mul_closed {Q : Type} [Group Q] {a b c : Q}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a * b = b * a) (hc : a * b = c)
    {q₁ q₂ : Q} {u₁ u₂ v₁ v₂ : BitC2}
    (h1 : tripleSubgroupPred a b c q₁ u₁ v₁)
    (h2 : tripleSubgroupPred a b c q₂ u₂ v₂) :
    tripleSubgroupPred a b c (q₁ * q₂) (u₁ * u₂) (v₁ * v₂) := by
  have hc2 : c * c = 1 := by
    rw [← hc, mul_assoc, ← mul_assoc b a b, ← hab, mul_assoc a b b, hb2, mul_one, ha2]
  have hac : a * c = b := by rw [← hc, ← mul_assoc, ha2, one_mul]
  have hca : c * a = b := by rw [← hc, hab, mul_assoc, ha2, mul_one]
  have hbc : b * c = a := by rw [← hc, hab, ← mul_assoc, hb2, one_mul]
  have hcb : c * b = a := by rw [← hc, mul_assoc, hb2, mul_one]
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [tripleSubgroupPred, ha2, hb2, hc2, hc, ← hab, hac, hca, hbc, hcb]

lemma tripleSubgroupPred_inv {Q : Type} [Group Q] {a b c : Q}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a * b = b * a) (hc : a * b = c)
    {q : Q} {u v : BitC2} (h : tripleSubgroupPred a b c q u v) :
    tripleSubgroupPred a b c q⁻¹ u⁻¹ v⁻¹ := by
  have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha2
  have hbInv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hc2 : c * c = 1 := by
    rw [← hc, mul_assoc, ← mul_assoc b a b, ← hab, mul_assoc a b b, hb2, mul_one, ha2]
  have hcInv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨inv_one, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨haInv, rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hbInv, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hcInv, rfl, rfl⟩))

lemma tripleSubgroupPred_shift_iff {Q : Type} [Group Q] {a b c : Q}
    (ha2 : a * a = 1) (hb2 : b * b = 1) (hab : a * b = b * a) (hc : a * b = c)
    {g : Q} {gu gv : BitC2} (hg : tripleSubgroupPred a b c g gu gv)
    (q : Q) (u v : BitC2) :
    tripleSubgroupPred a b c q u v ↔ tripleSubgroupPred a b c (g * q) (gu * u) (gv * v) := by
  constructor
  · exact fun h => tripleSubgroupPred_mul_closed ha2 hb2 hab hc hg h
  · intro h
    have hInv := tripleSubgroupPred_inv ha2 hb2 hab hc hg
    have hRes := tripleSubgroupPred_mul_closed ha2 hb2 hab hc hInv h
    simpa [inv_mul_cancel_left] using hRes

/-- Exact `0/1` indicator tensor pair `(T^A, T^B)` on `lcsHubInc M` from a finite quotient
`ψ : V → Q` (`worldA = true` gives `T^A` with target `ψ(J)⁻¹`, `worldA = false` gives `T^B` with
target `1`). -/
noncomputable def lcsTensor (K : Type) [Field K] {Q : Type} [Group Q] {V : Type} {M : ℕ}
    (ψ : V → Q) (triples : Fin M → V × V × V) (jVar : V) (worldA : Bool) :
    ∀ e : LCSSite M, HNTensorK K (lcsDom Q M) (lcsHubInc M e)
  | .hubD => fun x =>
      if ∀ r : Fin M,
        x ⟨.legR r, by simp [lcsHubInc]⟩ = x ⟨.leg0, by simp [lcsHubInc]⟩
      then 1 else 0
  | .hubH r => fun x =>
      let t := triples r
      if tripleSubgroupPred (ψ t.1) (ψ t.2.1) (ψ t.2.2)
          (x ⟨.legR r, by simp [lcsHubInc]⟩)
          (x ⟨.legB r, by simp [lcsHubInc]⟩)
          (x ⟨.legC r, by simp [lcsHubInc]⟩)
      then 1 else 0
  | .hubT => fun x =>
      let target : Q := if worldA then (ψ jVar)⁻¹ else 1
      if x ⟨.leg0, by simp [lcsHubInc]⟩ = target ∧
         (∀ r : Fin M,
           x ⟨.legB r, by simp [lcsHubInc]⟩ = ⟨false⟩ ∧
           x ⟨.legC r, by simp [lcsHubInc]⟩ = ⟨false⟩)
      then 1 else 0

/-- Diagonal Hub-`D` cut for variable `v`: `(ψ v, ψ v, …, ψ v)`. -/
def lcsCutD {Q : Type} {V : Type} {M : ℕ} (ψ : V → Q) (v : V) :
    ∀ l : lcsHubInc M .hubD, lcsDom Q M l.1 := fun l =>
  match h : l.1 with
  | .leg0 => ψ v
  | .legR _ => ψ v
  | .legB r => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)
  | .legC r => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)

/-- Constraint Hub-`H_r` cut `(q, u, v)` on `{legR r, legB r, legC r}`. -/
def lcsCutH {Q : Type} {M : ℕ} (r : Fin M) (q : Q) (u v : BitC2) :
    ∀ l : lcsHubInc M (.hubH r), lcsDom Q M l.1 := fun l =>
  match h : l.1 with
  | .legR _ => q
  | .legB _ => u
  | .legC _ => v
  | .leg0 => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)

/-- Target Hub-`T` cut `(ψ J, 0, 0, …, 0, 0)`. -/
def lcsCutT {Q : Type} {V : Type} {M : ℕ} (ψ : V → Q) (jVar : V) :
    ∀ l : lcsHubInc M .hubT, lcsDom Q M l.1 := fun l =>
  match h : l.1 with
  | .leg0 => ψ jVar
  | .legB _ => ⟨false⟩
  | .legC _ => ⟨false⟩
  | .legR _ => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)

/-- **Proposition 4.1 (`19c-decidability-frontier.md` §4.1 — Completeness of `(M+2)`-Hub LCS Compiler):**
Given any finite quotient `ψ : V → Q` of a commuting-involution-triple LCS (`M ≥ 1`) with
`ψ(J) ≠ 1`, the exact `0/1` indicator tensor pair `(lcsTensor K ψ triples jVar true,
lcsTensor K ψ triples jVar false)` over **every** field `K` satisfies:
1. Every diagonal Hub-`D` premise (`∀ v : V`),
2. All 4 Hub-`H_r` premises for every `r : Fin M`,
3. The Target Hub-`T` premise,
4. `Z_A = evalFullTNK (lcsHubInc M) T^A ∅ () = 0`, `Z_B = evalFullTNK (lcsHubInc M) T^B ∅ () = 1`,
   and hence `Z_A ≠ Z_B`. -/
theorem lcs_completeness_all_premises_and_sep (K : Type) [Field K]
    {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
    {V : Type} {M : ℕ} (hM : 0 < M)
    (ψ : V → Q) (triples : Fin M → V × V × V) (jVar : V)
    (hInvA : ∀ r : Fin M, ψ (triples r).1 * ψ (triples r).1 = 1)
    (hInvB : ∀ r : Fin M, ψ (triples r).2.1 * ψ (triples r).2.1 = 1)
    (hComm : ∀ r : Fin M, ψ (triples r).1 * ψ (triples r).2.1 = ψ (triples r).2.1 * ψ (triples r).1)
    (hProd : ∀ r : Fin M, ψ (triples r).1 * ψ (triples r).2.1 = ψ (triples r).2.2)
    (hJNe : ψ jVar ≠ 1) :
    let TA := lcsTensor K ψ triples jVar true
    let TB := lcsTensor K ψ triples jVar false
    (∀ v : V, HubCutAgrees TA TB .hubD (lcsCutD ψ v)) ∧
    (∀ r : Fin M,
      HubCutAgrees TA TB (.hubH r) (lcsCutH r 1 ⟨false⟩ ⟨false⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (ψ (triples r).1) ⟨true⟩ ⟨false⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (ψ (triples r).2.1) ⟨false⟩ ⟨true⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (ψ (triples r).2.2) ⟨true⟩ ⟨true⟩)) ∧
    HubCutAgrees TA TB .hubT (lcsCutT ψ jVar) ∧
    (evalFullTNK (lcsHubInc M) TA ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0) ∧
    (evalFullTNK (lcsHubInc M) TB ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1) ∧
    (evalFullTNK (lcsHubInc M) TA ∅ ≠ evalFullTNK (lcsHubInc M) TB ∅) := by
  intro TA TB
  have hAllLegs : (Finset.univ : Finset (LCSSite M)).biUnion (lcsHubInc M) = Finset.univ := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases l with
    | leg0 => exact ⟨.hubD, by simp [lcsHubInc]⟩
    | legR r => exact ⟨.hubD, by simp [lcsHubInc]⟩
    | legB r => exact ⟨.hubH r, by simp [lcsHubInc]⟩
    | legC r => exact ⟨.hubH r, by simp [lcsHubInc]⟩
  -- 1. Hub D premises
  have hD : ∀ v : V, HubCutAgrees TA TB .hubD (lcsCutD ψ v) := fun v x => by
    dsimp only [TA, TB, lcsTensor, lcsCutD]
    refine if_congr (forall_congr' fun r => ?_) rfl rfl
    exact (mul_right_inj (ψ v)).symm
  -- 2. Hub H_r premises
  have hH : ∀ r : Fin M,
      HubCutAgrees TA TB (.hubH r) (lcsCutH r 1 ⟨false⟩ ⟨false⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (ψ (triples r).1) ⟨true⟩ ⟨false⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (ψ (triples r).2.1) ⟨false⟩ ⟨true⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (ψ (triples r).2.2) ⟨true⟩ ⟨true⟩) := fun r => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x <;> dsimp only [TA, TB, lcsTensor, lcsCutH]
    · exact if_congr (tripleSubgroupPred_shift_iff (hInvA r) (hInvB r) (hComm r) (hProd r)
        (Or.inl ⟨rfl, rfl, rfl⟩) _ _ _) rfl rfl
    · exact if_congr (tripleSubgroupPred_shift_iff (hInvA r) (hInvB r) (hComm r) (hProd r)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) _ _ _) rfl rfl
    · exact if_congr (tripleSubgroupPred_shift_iff (hInvA r) (hInvB r) (hComm r) (hProd r)
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) _ _ _) rfl rfl
    · exact if_congr (tripleSubgroupPred_shift_iff (hInvA r) (hInvB r) (hComm r) (hProd r)
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) _ _ _) rfl rfl
  -- 3. Hub T premise
  have hT : HubCutAgrees TA TB .hubT (lcsCutT ψ jVar) := fun x => by
    dsimp only [TA, TB, lcsTensor, lcsCutT]
    simp only [↓reduceIte, Bool.false_eq_true]
    refine if_congr (and_congr ?_ (forall_congr' fun r => ?_)) rfl rfl
    · constructor
      · intro hx; exact (congrArg (ψ jVar * ·) hx).trans (mul_inv_cancel (ψ jVar))
      · intro hx; exact eq_inv_of_mul_eq_one_right hx
    · constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; rfl, by rw [h2]; rfl⟩
      · rintro ⟨h1, h2⟩
        have hId : ∀ b : BitC2, (⟨false⟩ : BitC2) * b = b := fun b => by
          rcases b with ⟨b⟩; cases b <;> rfl
        exact ⟨(hId _).symm.trans h1, (hId _).symm.trans h2⟩
  -- 4. Full contraction `Z_A = 0`
  have hZA : evalFullTNK (lcsHubInc M) TA ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0 := by
    unfold evalFullTNK evalSubTNK
    apply Finset.sum_eq_zero
    intro w _
    let memU : ∀ l : LCSLeg M, l ∈ (Finset.univ.biUnion (lcsHubInc M)) \ ∅ := fun l =>
      Finset.mem_sdiff.mpr ⟨by rw [hAllLegs]; exact Finset.mem_univ l, Finset.notMem_empty l⟩
    by_cases hT0 : w ⟨.leg0, memU .leg0⟩ = (ψ jVar)⁻¹ ∧
        ∀ r : Fin M, w ⟨.legB r, memU (.legB r)⟩ = ⟨false⟩ ∧ w ⟨.legC r, memU (.legC r)⟩ = ⟨false⟩
    · by_cases hD0 : ∀ r : Fin M, w ⟨.legR r, memU (.legR r)⟩ = w ⟨.leg0, memU .leg0⟩
      · let r0 : Fin M := ⟨0, hM⟩
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨.hubH r0, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite M)))) ?_
        dsimp only [TA, lcsTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte]
        have hNotU : ¬ tripleSubgroupPred (ψ (triples r0).1) (ψ (triples r0).2.1) (ψ (triples r0).2.2)
            (w ⟨.legR r0, memU (.legR r0)⟩) (w ⟨.legB r0, memU (.legB r0)⟩)
            (w ⟨.legC r0, memU (.legC r0)⟩) := by
          rw [hD0 r0, hT0.1, (hT0.2 r0).1, (hT0.2 r0).2]
          rintro (⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, h4, _⟩)
          · exact hJNe (inv_eq_one.mp h1)
          · cases h2
          · cases h3
          · cases h4
        simp [hNotU]
      · refine Finset.prod_eq_zero (Finset.mem_univ (⟨.hubD, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite M)))) ?_
        dsimp only [TA, lcsTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, hD0, ↓reduceIte]
    · refine Finset.prod_eq_zero (Finset.mem_univ (⟨.hubT, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite M)))) ?_
      dsimp only [TA, lcsTensor]
      simp only [Finset.notMem_empty, ↓reduceDIte, hT0, ↓reduceIte]
  -- 5. Full contraction `Z_B = 1`
  have hZB : evalFullTNK (lcsHubInc M) TB ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1 := by
    unfold evalFullTNK evalSubTNK
    let memU : ∀ l : LCSLeg M, l ∈ (Finset.univ.biUnion (lcsHubInc M)) \ ∅ := fun l =>
      Finset.mem_sdiff.mpr ⟨by rw [hAllLegs]; exact Finset.mem_univ l, Finset.notMem_empty l⟩
    let w0 : LegAssign (lcsDom Q M) ((Finset.univ.biUnion (lcsHubInc M)) \ ∅) := fun l =>
      match l.1 with
      | .leg0 => (1 : Q)
      | .legR _ => (1 : Q)
      | .legB _ => ⟨false⟩
      | .legC _ => ⟨false⟩
    rw [Finset.sum_eq_single w0]
    · refine Finset.prod_eq_one fun e _ => ?_
      rcases e with ⟨s, _⟩
      cases s with
      | hubD =>
        dsimp only [TB, lcsTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, w0]
        split_ifs with hc
        · rfl
        · exact absurd (fun _ => rfl) hc
      | hubT =>
        dsimp only [TB, lcsTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, w0, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc
        · rfl
        · exact absurd ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩ hc
      | hubH r =>
        dsimp only [TB, lcsTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, w0]
        split_ifs with hc
        · rfl
        · exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) hc
    · intro w _ hne
      by_cases hT0 : w ⟨.leg0, memU .leg0⟩ = 1 ∧
          ∀ r : Fin M, w ⟨.legB r, memU (.legB r)⟩ = ⟨false⟩ ∧ w ⟨.legC r, memU (.legC r)⟩ = ⟨false⟩
      · by_cases hD0 : ∀ r : Fin M, w ⟨.legR r, memU (.legR r)⟩ = w ⟨.leg0, memU .leg0⟩
        · exfalso; apply hne; funext ⟨l, hl⟩
          cases l with
          | leg0 => exact hT0.1
          | legR r => exact (hD0 r).trans hT0.1
          | legB r => exact (hT0.2 r).1
          | legC r => exact (hT0.2 r).2
        · refine Finset.prod_eq_zero (Finset.mem_univ (⟨.hubD, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite M)))) ?_
          dsimp only [TB, lcsTensor]
          simp only [Finset.notMem_empty, ↓reduceDIte]
          split_ifs with hc
          · exact absurd hc hD0
          · rfl
      · refine Finset.prod_eq_zero (Finset.mem_univ (⟨.hubT, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite M)))) ?_
        dsimp only [TB, lcsTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc
        · exact absurd hc hT0
        · rfl
    · intro h'; exact absurd (Finset.mem_univ w0) h'
  have hNe : evalFullTNK (lcsHubInc M) TA ∅ ≠ evalFullTNK (lcsHubInc M) TB ∅ := by
    intro hEq
    have h01 : (0 : K) = 1 := by
      have := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2))
      rw [hZA, hZB] at this
      exact this
    exact zero_ne_one h01
  exact ⟨hD, hH, hT, hZA, hZB, hNe⟩

/-! ### Exact Order-32 Real Two-Qubit Pauli Group `Pauli32` & Faithful `4 × 4` Matrices -/

/-- Single-qubit real Pauli basis `{I, X, Z, W}` where `W = i Y = [[0, -1], [1, 0]]` (`W² = -I`). -/
inductive Pauli1 where
  | I | X | Z | W
  deriving DecidableEq, Repr

instance : Fintype Pauli1 :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun | ⟨0, _⟩ => .I | ⟨1, _⟩ => .X | ⟨2, _⟩ => .Z | ⟨3, _⟩ => .W
      invFun := fun | .I => 0 | .X => 1 | .Z => 2 | .W => 3
      left_inv := by intro x; fin_cases x <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }

def pauli1Sign : Pauli1 → Pauli1 → Bool
  | .Z, .X => true
  | .Z, .W => true
  | .W, .X => true
  | .W, .W => true
  | _, _   => false

def pauli1Base : Pauli1 → Pauli1 → Pauli1
  | .I, q => q
  | p, .I => p
  | .X, .X => .I
  | .X, .Z => .W
  | .X, .W => .Z
  | .Z, .X => .W
  | .Z, .Z => .I
  | .Z, .W => .X
  | .W, .X => .Z
  | .W, .Z => .X
  | .W, .W => .I

private lemma pauli1Base_assoc (a b c : Pauli1) :
    pauli1Base (pauli1Base a b) c = pauli1Base a (pauli1Base b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private lemma pauli1Sign_assoc (a b c : Pauli1) :
    xor (pauli1Sign a b) (pauli1Sign (pauli1Base a b) c) =
      xor (pauli1Sign b c) (pauli1Sign a (pauli1Base b c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The exact order-32 real two-qubit Pauli group `Q = {±1} × {I, X, Z, W}² ≅ D₈ ∘ D₈`
generated by the 9 Mermin–Peres observables (with central involution `J = ⟨true, .I, .I⟩ = -I₄`). -/
@[ext]
structure Pauli32 where
  neg : Bool
  p1 : Pauli1
  p2 : Pauli1
  deriving DecidableEq, Repr

instance : Fintype Pauli32 :=
  Fintype.ofEquiv (Bool × Pauli1 × Pauli1)
    { toFun := fun ⟨n, a, b⟩ => ⟨n, a, b⟩
      invFun := fun ⟨n, a, b⟩ => (n, a, b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem pauli32_card : Fintype.card Pauli32 = 32 := by decide

instance : Group Pauli32 where
  one := ⟨false, .I, .I⟩
  mul a b :=
    ⟨xor (xor a.neg b.neg) (xor (pauli1Sign a.p1 b.p1) (pauli1Sign a.p2 b.p2)),
     pauli1Base a.p1 b.p1,
     pauli1Base a.p2 b.p2⟩
  inv a :=
    ⟨xor a.neg (xor (a.p1 == .W) (a.p2 == .W)), a.p1, a.p2⟩
  mul_assoc a b c := by
    apply Pauli32.ext
    · have h1 := pauli1Sign_assoc a.p1 b.p1 c.p1
      have h2 := pauli1Sign_assoc a.p2 b.p2 c.p2
      change xor (xor (xor (xor a.neg b.neg) (xor (pauli1Sign a.p1 b.p1) (pauli1Sign a.p2 b.p2))) c.neg)
          (xor (pauli1Sign (pauli1Base a.p1 b.p1) c.p1) (pauli1Sign (pauli1Base a.p2 b.p2) c.p2)) =
        xor (xor a.neg (xor (xor b.neg c.neg) (xor (pauli1Sign b.p1 c.p1) (pauli1Sign b.p2 c.p2))))
          (xor (pauli1Sign a.p1 (pauli1Base b.p1 c.p1)) (pauli1Sign a.p2 (pauli1Base b.p2 c.p2)))
      -- Rearrange by commutativity/associativity of `Bool.xor`.
      have hXor : ∀ (n₁ n₂ n₃ s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ : Bool),
          xor s₁ t₁ = xor s₂ t₂ → xor s₃ t₃ = xor s₄ t₄ →
          xor (xor (xor (xor n₁ n₂) (xor s₁ s₃)) n₃) (xor t₁ t₃) =
          xor (xor n₁ (xor (xor n₂ n₃) (xor s₂ s₄))) (xor t₂ t₄) := by
        intro n₁ n₂ n₃ s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄ h12 h34
        have hL : ∀ (a b c d e f g : Bool),
            xor (xor (xor (xor a b) (xor c d)) e) (xor f g) =
            xor (xor (xor a b) e) (xor (xor c f) (xor d g)) := by
          intro a b c d e f g
          cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
        have hR : ∀ (a b c d e f g : Bool),
            xor (xor a (xor (xor b c) (xor d e))) (xor f g) =
            xor (xor (xor a b) c) (xor (xor d f) (xor e g)) := by
          intro a b c d e f g
          cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> rfl
        rw [hL, hR, h12, h34]
      exact hXor _ _ _ _ _ _ _ _ _ _ _ h1 h2
    · exact pauli1Base_assoc a.p1 b.p1 c.p1
    · exact pauli1Base_assoc a.p2 b.p2 c.p2
  one_mul a := by
    rcases a with ⟨n, p1, p2⟩; cases n <;> cases p1 <;> cases p2 <;> rfl
  mul_one a := by
    rcases a with ⟨n, p1, p2⟩; cases n <;> cases p1 <;> cases p2 <;> rfl
  inv_mul_cancel a := by
    rcases a with ⟨n, p1, p2⟩; cases n <;> cases p1 <;> cases p2 <;> rfl

/-- Exact `2 × 2` `{-1, 0, +1}` matrix of a single-qubit real Pauli operator over any `CommRing R`. -/
def pauli1Mat (R : Type*) [CommRing R] : Pauli1 → Matrix (Fin 2) (Fin 2) R
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Z => !![1, 0; 0, -1]
  | .W => !![0, -1; 1, 0]

private lemma pauli1Mat_mul (R : Type*) [CommRing R] (a b : Pauli1) :
    pauli1Mat R a * pauli1Mat R b =
      (if pauli1Sign a b then (-1 : R) else 1) • pauli1Mat R (pauli1Base a b) := by
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1Mat, pauli1Sign, pauli1Base, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact `4 × 4` `{-1, 0, +1}` matrix representation of `Pauli32` over any `CommRing R`
(in particular `ℤ`, `ℚ`, `ℝ`, `ℂ`), via the Kronecker product `±(P₁ ⊗ P₂)`. -/
def pauli32MatFun (R : Type*) [CommRing R] (p : Pauli32) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    (if p.neg then (-1 : R) else 1) *
      pauli1Mat R p.p1 ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
      pauli1Mat R p.p2 ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

private lemma fin4_sum_split {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    ∑ k : Fin 4, f k =
      ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, f ⟨2 * k₁.val + k₂.val, by omega⟩ := by
  rw [Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [add_assoc]

/-- `pauli32Mat R : Pauli32 →* Matrix (Fin 4) (Fin 4) R` is an exact group-to-matrix homomorphism
over every commutative ring `R` (zero floating point!). -/
def pauli32Mat (R : Type*) [CommRing R] : Pauli32 →* Matrix (Fin 4) (Fin 4) R where
  toFun := pauli32MatFun R
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli32MatFun, pauli1Mat]
  map_mul' a b := by
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [pauli32MatFun, Matrix.of_apply]
    rw [fin4_sum_split]
    have hSum :
        (∑ k₁ : Fin 2, ∑ k₂ : Fin 2,
          ((if a.neg then (-1 : R) else 1) *
            pauli1Mat R a.p1 ⟨i.val / 2, by omega⟩ ⟨(2 * k₁.val + k₂.val) / 2, by omega⟩ *
            pauli1Mat R a.p2 ⟨i.val % 2, by omega⟩ ⟨(2 * k₁.val + k₂.val) % 2, by omega⟩) *
          ((if b.neg then (-1 : R) else 1) *
            pauli1Mat R b.p1 ⟨(2 * k₁.val + k₂.val) / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
            pauli1Mat R b.p2 ⟨(2 * k₁.val + k₂.val) % 2, by omega⟩ ⟨j.val % 2, by omega⟩)) =
        (if a.neg then (-1 : R) else 1) * (if b.neg then (-1 : R) else 1) *
          ((pauli1Mat R a.p1 * pauli1Mat R b.p1) ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩) *
          ((pauli1Mat R a.p2 * pauli1Mat R b.p2) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩) := by
      simp only [Matrix.mul_apply]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
      have h1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add,
        show 1 / 2 = 0 from rfl, show 1 % 2 = 1 from rfl,
        show 2 / 2 = 1 from rfl, show 2 % 2 = 0 from rfl, h0, h1]
      ring
    rw [hSum, pauli1Mat_mul R a.p1 b.p1, pauli1Mat_mul R a.p2 b.p2]
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hSign : ∀ (s₁ s₂ s₃ s₄ : Bool),
        (if xor (xor s₁ s₂) (xor s₃ s₄) then (-1 : R) else 1) =
        (if s₁ then (-1 : R) else 1) * (if s₂ then (-1 : R) else 1) *
        (if s₃ then (-1 : R) else 1) * (if s₄ then (-1 : R) else 1) := by
      intro s₁ s₂ s₃ s₄
      cases s₁ <;> cases s₂ <;> cases s₃ <;> cases s₄ <;> simp
    change (if xor (xor a.neg b.neg) (xor (pauli1Sign a.p1 b.p1) (pauli1Sign a.p2 b.p2)) then (-1 : R) else 1) *
        pauli1Mat R (pauli1Base a.p1 b.p1) ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
        pauli1Mat R (pauli1Base a.p2 b.p2) ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩ = _
    rw [hSign]
    ring

/-- Faithfulness of `pauli32Mat` over `ℤ` (and hence over every characteristic-0 ring `ℚ`, `ℝ`, `ℂ`):
`Pauli32` embeds injectively into `M₄(ℤ)` as an exact order-32 group of `{-1, 0, +1}` matrices. -/
theorem pauli32Mat_injective_int : Function.Injective (pauli32Mat ℤ) := by
  intro a b hEq
  have hEntry : ∀ i j : Fin 4, pauli32MatFun ℤ a i j = pauli32MatFun ℤ b i j :=
    fun i j => congrFun (congrFun hEq i) j
  rcases a with ⟨na, a1, a2⟩
  rcases b with ⟨nb, b1, b2⟩
  cases na <;> cases nb <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2
  all_goals
    first
    | rfl
    | (exfalso
       first
       | exact absurd (hEntry 0 0) (by decide)
       | exact absurd (hEntry 0 1) (by decide)
       | exact absurd (hEntry 0 2) (by decide)
       | exact absurd (hEntry 0 3) (by decide)
       | exact absurd (hEntry 1 0) (by decide)
       | exact absurd (hEntry 1 1) (by decide)
       | exact absurd (hEntry 1 2) (by decide)
       | exact absurd (hEntry 1 3) (by decide)
       | exact absurd (hEntry 2 0) (by decide)
       | exact absurd (hEntry 2 1) (by decide)
       | exact absurd (hEntry 2 2) (by decide)
       | exact absurd (hEntry 2 3) (by decide))

/-! ### Explicit Mermin–Peres Magic Square (`17` symbols, `M = 22` triples, `24` hubs) -/

/-- **No Classical / Abelian Solution for Mermin–Peres:**
In ANY commutative group `A`, 9 involutions satisfying the 6 Mermin–Peres row/column equations
force `J = 1`. -/
theorem merminPeres_no_abelian_solution {A : Type*} [CommGroup A]
    (x : Fin 9 → A) (j : A)
    (hInv : ∀ i : Fin 9, x i * x i = 1)
    (hR0 : x 0 * x 1 * x 2 = 1)
    (hR1 : x 3 * x 4 * x 5 = 1)
    (hR2 : x 6 * x 7 * x 8 = 1)
    (hC0 : x 0 * x 3 * x 6 = 1)
    (hC1 : x 1 * x 4 * x 7 = 1)
    (hC2 : x 2 * x 5 * x 8 = j) :
    j = 1 := by
  have hLHS :
      (x 0 * x 1 * x 2) * (x 3 * x 4 * x 5) * (x 6 * x 7 * x 8) *
      (x 0 * x 3 * x 6) * (x 1 * x 4 * x 7) * (x 2 * x 5 * x 8) = j := by
    rw [hR0, hR1, hR2, hC0, hC1, hC2]; simp
  have hSq :
      (x 0 * x 1 * x 2) * (x 3 * x 4 * x 5) * (x 6 * x 7 * x 8) *
      (x 0 * x 3 * x 6) * (x 1 * x 4 * x 7) * (x 2 * x 5 * x 8) =
      (x 0 * x 0) * (x 1 * x 1) * (x 2 * x 2) *
      (x 3 * x 3) * (x 4 * x 4) * (x 5 * x 5) *
      (x 6 * x 6) * (x 7 * x 7) * (x 8 * x 8) := by
    ac_rfl
  rw [hSq] at hLHS
  simp only [hInv, one_mul] at hLHS
  exact hLHS.symm

/-- The `17` symbols of the Mermin–Peres LCS (`1` + `16` non-identity variables: `x0..x8`,
auxiliary products `p0..p5`, and central involution `J`), matching `19c-decidability-check.py`. -/
inductive MPVar where
  | one | J
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8
  | p0 | p1 | p2 | p3 | p4 | p5
  deriving DecidableEq, Repr

/-- Exact Mermin–Peres homomorphism `mpPsi : MPVar → Pauli32` matching `19c-decidability-check.py`:
- Row 0: `x0 = X⊗I`, `x1 = I⊗X`, `x2 = X⊗X`, `p0 = X⊗X`
- Row 1: `x3 = I⊗Z`, `x4 = Z⊗I`, `x5 = Z⊗Z`, `p1 = Z⊗Z`
- Row 2: `x6 = X⊗Z`, `x7 = Z⊗X`, `x8 = Y⊗Y = -(W⊗W)`, `p2 = -(W⊗W)`
- Col 0: `p3 = X⊗Z`
- Col 1: `p4 = Z⊗X`
- Col 2: `p5 = +(W⊗W)` (so `p5 * x8 = -(I⊗I) = J`). -/
def mpPsi : MPVar → Pauli32
  | .one => ⟨false, .I, .I⟩
  | .J   => ⟨true,  .I, .I⟩
  | .x0  => ⟨false, .X, .I⟩
  | .x1  => ⟨false, .I, .X⟩
  | .x2  => ⟨false, .X, .X⟩
  | .x3  => ⟨false, .I, .Z⟩
  | .x4  => ⟨false, .Z, .I⟩
  | .x5  => ⟨false, .Z, .Z⟩
  | .x6  => ⟨false, .X, .Z⟩
  | .x7  => ⟨false, .Z, .X⟩
  | .x8  => ⟨true,  .W, .W⟩
  | .p0  => ⟨false, .X, .X⟩
  | .p1  => ⟨false, .Z, .Z⟩
  | .p2  => ⟨true,  .W, .W⟩
  | .p3  => ⟨false, .X, .Z⟩
  | .p4  => ⟨false, .Z, .X⟩
  | .p5  => ⟨false, .W, .W⟩

/-- The `M = 22` commuting involution triple relations of the Mermin–Peres LCS (`12` constraint
triples + `10` involution triples `x_i² = 1, J² = 1`), yielding `24` hubs in `lcsHubInc 22`. -/
def mpTriples : Fin 22 → MPVar × MPVar × MPVar
  | ⟨0, _⟩  => (.x0, .x1, .p0)
  | ⟨1, _⟩  => (.p0, .x2, .one)
  | ⟨2, _⟩  => (.x3, .x4, .p1)
  | ⟨3, _⟩  => (.p1, .x5, .one)
  | ⟨4, _⟩  => (.x6, .x7, .p2)
  | ⟨5, _⟩  => (.p2, .x8, .one)
  | ⟨6, _⟩  => (.x0, .x3, .p3)
  | ⟨7, _⟩  => (.p3, .x6, .one)
  | ⟨8, _⟩  => (.x1, .x4, .p4)
  | ⟨9, _⟩  => (.p4, .x7, .one)
  | ⟨10, _⟩ => (.x2, .x5, .p5)
  | ⟨11, _⟩ => (.p5, .x8, .J)
  | ⟨12, _⟩ => (.x0, .x0, .one)
  | ⟨13, _⟩ => (.x1, .x1, .one)
  | ⟨14, _⟩ => (.x2, .x2, .one)
  | ⟨15, _⟩ => (.x3, .x3, .one)
  | ⟨16, _⟩ => (.x4, .x4, .one)
  | ⟨17, _⟩ => (.x5, .x5, .one)
  | ⟨18, _⟩ => (.x6, .x6, .one)
  | ⟨19, _⟩ => (.x7, .x7, .one)
  | ⟨20, _⟩ => (.x8, .x8, .one)
  | ⟨21, _⟩ => (.J,  .J,  .one)
  | ⟨n + 22, h⟩ => False.elim (by omega)

/-- Exact verification that `mpPsi` satisfies all 6 Mermin–Peres magic-square equations,
all 22 commuting-involution-triple relations, and `mpPsi .J ≠ 1` in `Pauli32` (and hence also in
`M₄(ℤ) ⊂ M₄(ℚ) ⊂ M₄(ℂ)` via `pauli32Mat`). -/
theorem mpPsi_satisfies_constraints :
    (mpPsi .x0 * mpPsi .x1 * mpPsi .x2 = 1) ∧
    (mpPsi .x3 * mpPsi .x4 * mpPsi .x5 = 1) ∧
    (mpPsi .x6 * mpPsi .x7 * mpPsi .x8 = 1) ∧
    (mpPsi .x0 * mpPsi .x3 * mpPsi .x6 = 1) ∧
    (mpPsi .x1 * mpPsi .x4 * mpPsi .x7 = 1) ∧
    (mpPsi .x2 * mpPsi .x5 * mpPsi .x8 = mpPsi .J) ∧
    (mpPsi .J ≠ 1) ∧
    (∀ r : Fin 22,
      mpPsi (mpTriples r).1 * mpPsi (mpTriples r).1 = 1 ∧
      mpPsi (mpTriples r).2.1 * mpPsi (mpTriples r).2.1 = 1 ∧
      mpPsi (mpTriples r).1 * mpPsi (mpTriples r).2.1 =
        mpPsi (mpTriples r).2.1 * mpPsi (mpTriples r).1 ∧
      mpPsi (mpTriples r).1 * mpPsi (mpTriples r).2.1 = mpPsi (mpTriples r).2.2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro r; fin_cases r <;> decide

/-- **Headline Theorem (`19c-decidability-frontier.md` §4.1 — Mermin–Peres Pauli-32 LCS Completeness Witness):**
On the 24-hub graph `lcsHubInc 22` (`Fintype.card (LCSSite 22) = 24`) with order-32 `Pauli32`
on Arms `0..22` and `BitC2` (order `2`) on auxiliary arms `B_r, C_r`, over **every** field `K`
(and specifically `ℚ` and `ℂ`), the exact `0/1` indicator tensors `(T^A, T^B)` match on ALL `17`
Hub-`D` premises, ALL `88` Hub-`H_r` premises, and the Target Hub-`T` premise, while achieving
`Z_A = 0 ≠ 1 = Z_B`! -/
theorem merminPeres_pauli32_completeness_witness (K : Type) [Field K] :
    Fintype.card (LCSSite 22) = 24 ∧
    Fintype.card Pauli32 = 32 ∧
    let TA := lcsTensor K mpPsi mpTriples .J true
    let TB := lcsTensor K mpPsi mpTriples .J false
    (∀ v : MPVar, HubCutAgrees TA TB .hubD (lcsCutD mpPsi v)) ∧
    (∀ r : Fin 22,
      HubCutAgrees TA TB (.hubH r) (lcsCutH r 1 ⟨false⟩ ⟨false⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (mpPsi (mpTriples r).1) ⟨true⟩ ⟨false⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (mpPsi (mpTriples r).2.1) ⟨false⟩ ⟨true⟩) ∧
      HubCutAgrees TA TB (.hubH r) (lcsCutH r (mpPsi (mpTriples r).2.2) ⟨true⟩ ⟨true⟩)) ∧
    HubCutAgrees TA TB .hubT (lcsCutT mpPsi .J) ∧
    (evalFullTNK (lcsHubInc 22) TA ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0) ∧
    (evalFullTNK (lcsHubInc 22) TB ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1) ∧
    (evalFullTNK (lcsHubInc 22) TA ∅ ≠ evalFullTNK (lcsHubInc 22) TB ∅) := by
  have hC := mpPsi_satisfies_constraints
  refine ⟨lcsSite_card 22, pauli32_card,
    lcs_completeness_all_premises_and_sep K (by decide) mpPsi mpTriples .J
      (fun r => (hC.2.2.2.2.2.2.2 r).1)
      (fun r => (hC.2.2.2.2.2.2.2 r).2.1)
      (fun r => (hC.2.2.2.2.2.2.2 r).2.2.1)
      (fun r => (hC.2.2.2.2.2.2.2 r).2.2.2)
      hC.2.2.2.2.2.2.1⟩

/-- Concrete rational (`ℚ`) and complex (`ℂ`) instantiations of the Mermin–Peres Pauli-32
completeness witness (`Z_A = 0 ≠ 1 = Z_B`). -/
theorem merminPeres_pauli32_witness_rat_and_complex :
    (evalFullTNK (K := ℚ) (lcsHubInc 22) (lcsTensor ℚ mpPsi mpTriples .J true) ∅
        (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0 ∧
     evalFullTNK (K := ℚ) (lcsHubInc 22) (lcsTensor ℚ mpPsi mpTriples .J false) ∅
        (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1) ∧
    (evalFullTNK (K := ℂ) (lcsHubInc 22) (lcsTensor ℂ mpPsi mpTriples .J true) ∅
        (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0 ∧
     evalFullTNK (K := ℂ) (lcsHubInc 22) (lcsTensor ℂ mpPsi mpTriples .J false) ∅
        (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1) := by
  have hQ := merminPeres_pauli32_completeness_witness ℚ
  have hC := merminPeres_pauli32_completeness_witness ℂ
  exact ⟨⟨hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2.1⟩, ⟨hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1⟩⟩

end MultiHubLCSAndMerminPeres

/-! ==========================================================================
## Part 4 — Exact Parallel `C₂` and Series `S₄` `[[g, a], b] = 1` LCS Soundness Obstructions
========================================================================== -/

section SoundnessObstructions

/-! ### 4A. Parallel `C₂` Soundness Obstruction on Unsatisfiable 2-Constraint LCS -/

/-- **Unsatisfiability of the 2-Constraint LCS (`R₁: x * 1 = 1, R₂: x * J = 1`):**
In *every* group `G` (finite or infinite), `x * 1 = 1 ∧ x * j = 1` forces `j = 1`.
Hence `Γ(LCS)` has NO finite quotient separating `J ≠ 1`. -/
theorem unsat2LCS_group_trivial {G : Type*} [Group G] {x j : G}
    (hR1 : x * 1 = 1) (hR2 : x * j = 1) : j = 1 := by
  rw [mul_one] at hR1
  rw [hR1, one_mul] at hR2
  exact hR2

/-- Predicate for the decoupled Hub-`D` subgroup
`U_D = ⟨(0,0,1), (1,1,1)⟩ = {(0,0,0), (0,0,1), (1,1,0), (1,1,1)} ≤ C₂³` (`g₀ = g₁`). -/
def parUD (g0 g1 _g2 : BitC2) : Prop := g0 = g1

/-- Predicate for Hub-`H₀` subgroup `U₁ = {(0,0,0), (0,1,0), (0,0,1), (0,1,1)} ≤ C₂³` (`g₁ = 0`),
matching `R₁: x * 1 = 1` under Arm-1 gauge `h₁(x) = 0, h₁(1) = 0`. -/
def parU1 (g _u _v : BitC2) : Prop := g = ⟨false⟩

/-- Predicate for Hub-`H₁` subgroup `U₂ = {(0,0,0), (1,1,0), (1,0,1), (0,1,1)} ≤ C₂³` (`g = u ⊕ v`),
matching `R₂: x * J = 1` under Arm-2 gauge `h₂(x) = 1, h₂(J) = 1`. -/
def parU2 (g u v : BitC2) : Prop := g = u * v

/-- Exact `0/1` parallel-arm decoupling tensors `(parBypassA, parBypassB)` on the 4-hub graph
`lcsHubInc 2` with `C₂ = BitC2` on EVERY leg (dimension `2` everywhere). -/
noncomputable def parBypassTensor (K : Type) [Field K] (worldA : Bool) :
    ∀ e : LCSSite 2, HNTensorK K (fun _ : LCSLeg 2 => BitC2) (lcsHubInc 2 e)
  | .hubD => fun x =>
      if parUD (x ⟨.leg0, by simp [lcsHubInc]⟩)
               (x ⟨.legR 0, by simp [lcsHubInc]⟩)
               (x ⟨.legR 1, by simp [lcsHubInc]⟩)
      then 1 else 0
  | .hubH ⟨0, _⟩ => fun x =>
      if parU1 (x ⟨.legR 0, by simp [lcsHubInc]⟩)
               (x ⟨.legB 0, by simp [lcsHubInc]⟩)
               (x ⟨.legC 0, by simp [lcsHubInc]⟩)
      then 1 else 0
  | .hubH ⟨1, _⟩ => fun x =>
      if parU2 (x ⟨.legR 1, by simp [lcsHubInc]⟩)
               (x ⟨.legB 1, by simp [lcsHubInc]⟩)
               (x ⟨.legC 1, by simp [lcsHubInc]⟩)
      then 1 else 0
  | .hubT => fun x =>
      let target : BitC2 := if worldA then ⟨true⟩ else ⟨false⟩
      if x ⟨.leg0, by simp [lcsHubInc]⟩ = target ∧
         x ⟨.legB 0, by simp [lcsHubInc]⟩ = ⟨false⟩ ∧
         x ⟨.legC 0, by simp [lcsHubInc]⟩ = ⟨false⟩ ∧
         x ⟨.legB 1, by simp [lcsHubInc]⟩ = ⟨false⟩ ∧
         x ⟨.legC 1, by simp [lcsHubInc]⟩ = ⟨false⟩
      then 1 else 0

/-- Cut helper for Hub `D` on `lcsHubInc 2` with `BitC2` on every leg. -/
def parCutD (c0 c1 c2 : BitC2) : lcsHubInc 2 .hubD → BitC2 := fun l =>
  match h : l.1 with
  | .leg0 => c0
  | .legR ⟨0, _⟩ => c1
  | .legR ⟨1, _⟩ => c2
  | .legB _ => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)
  | .legC _ => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)

/-- Cut helper for Hub `H_r` on `lcsHubInc 2` with `BitC2` on every leg. -/
def parCutH (r : Fin 2) (cg cu cv : BitC2) : lcsHubInc 2 (.hubH r) → BitC2 := fun l =>
  match h : l.1 with
  | .legR _ => cg
  | .legB _ => cu
  | .legC _ => cv
  | .leg0 => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)

/-- Cut helper for Hub `T` on `lcsHubInc 2` (`(h₀(J), 0, 0, 0, 0) = (1, 0, 0, 0, 0)`). -/
def parCutT : lcsHubInc 2 .hubT → BitC2 := fun l =>
  match h : l.1 with
  | .leg0 => ⟨true⟩
  | .legB _ => ⟨false⟩
  | .legC _ => ⟨false⟩
  | .legR _ => False.elim (by have hm := l.2; rw [h] at hm; simp [lcsHubInc] at hm)

/-- **Parallel `C₂` LCS Soundness Obstruction (`19c-decidability-frontier.md` §4.2 (1)):**
Even though the 2-constraint LCS `R₁: x = 1, R₂: x J = 1` forces `J = 1` in every group,
per-arm `C₂` quotient decoupling (`h₀(x)=0, h₁(x)=0, h₂(x)=1; h₀(J)=h₁(J)=h₂(J)=1`) produces
exact `0/1` tensors on the 4-hub graph `lcsHubInc 2` over **every** field `K` (`ℚ`, `ℝ`, `ℂ`)
that satisfy:
1. All 3 Hub-`D` variable cuts (`1 = (0,0,0)`, `x = (0,0,1)`, `J = (1,1,1)`),
2. All 4 Hub-`H₀` cuts (`R₁: (x, 1, 1)` on Arm 1),
3. All 4 Hub-`H₁` cuts (`R₂: (x, J, 1)` on Arm 2),
4. The Target Hub-`T` cut `(h₀(J), 0, 0, 0, 0) = (1, 0, 0, 0, 0)`,
while separating **`Z_A = 0 ≠ 1 = Z_B`**! -/
theorem parallel_c2_lcs_soundness_obstruction (K : Type) [Field K] :
    let TA := parBypassTensor K true
    let TB := parBypassTensor K false
    -- Hub D cuts: 1 = (0,0,0), x = (0,0,1), J = (1,1,1)
    HubCutAgrees TA TB .hubD (parCutD ⟨false⟩ ⟨false⟩ ⟨false⟩) ∧
    HubCutAgrees TA TB .hubD (parCutD ⟨false⟩ ⟨false⟩ ⟨true⟩) ∧
    HubCutAgrees TA TB .hubD (parCutD ⟨true⟩ ⟨true⟩ ⟨true⟩) ∧
    -- Hub H₀ cuts for R₁: (0,0,0), (h₁(x),1,0)=(0,1,0), (h₁(1),0,1)=(0,0,1), (h₁(1),1,1)=(0,1,1)
    HubCutAgrees TA TB (.hubH 0) (parCutH 0 ⟨false⟩ ⟨false⟩ ⟨false⟩) ∧
    HubCutAgrees TA TB (.hubH 0) (parCutH 0 ⟨false⟩ ⟨true⟩ ⟨false⟩) ∧
    HubCutAgrees TA TB (.hubH 0) (parCutH 0 ⟨false⟩ ⟨false⟩ ⟨true⟩) ∧
    HubCutAgrees TA TB (.hubH 0) (parCutH 0 ⟨false⟩ ⟨true⟩ ⟨true⟩) ∧
    -- Hub H₁ cuts for R₂: (0,0,0), (h₂(x),1,0)=(1,1,0), (h₂(J),0,1)=(1,0,1), (h₂(1),1,1)=(0,1,1)
    HubCutAgrees TA TB (.hubH 1) (parCutH 1 ⟨false⟩ ⟨false⟩ ⟨false⟩) ∧
    HubCutAgrees TA TB (.hubH 1) (parCutH 1 ⟨true⟩ ⟨true⟩ ⟨false⟩) ∧
    HubCutAgrees TA TB (.hubH 1) (parCutH 1 ⟨true⟩ ⟨false⟩ ⟨true⟩) ∧
    HubCutAgrees TA TB (.hubH 1) (parCutH 1 ⟨false⟩ ⟨true⟩ ⟨true⟩) ∧
    -- Hub T cut: (h₀(J), 0, 0, 0, 0) = (1, 0, 0, 0, 0)
    HubCutAgrees TA TB .hubT parCutT ∧
    -- Exact contractions: Z_A = 0 ≠ 1 = Z_B
    (evalFullTNK (lcsHubInc 2) TA ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0) ∧
    (evalFullTNK (lcsHubInc 2) TB ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1) ∧
    (evalFullTNK (lcsHubInc 2) TA ∅ ≠ evalFullTNK (lcsHubInc 2) TB ∅) := by
  intro TA TB
  have hAllLegs : (Finset.univ : Finset (LCSSite 2)).biUnion (lcsHubInc 2) = Finset.univ := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases l with
    | leg0 => exact ⟨.hubD, by simp [lcsHubInc]⟩
    | legR r => exact ⟨.hubD, by simp [lcsHubInc]⟩
    | legB r => exact ⟨.hubH r, by simp [lcsHubInc]⟩
    | legC r => exact ⟨.hubH r, by simp [lcsHubInc]⟩
  have hD0 : HubCutAgrees TA TB .hubD (parCutD ⟨false⟩ ⟨false⟩ ⟨false⟩) := fun x => by
    dsimp only [TA, TB, parBypassTensor, parCutD]
    refine if_congr ?_ rfl rfl
    dsimp only [parUD]
    have hId : ∀ b : BitC2, (⟨false⟩ : BitC2) * b = b := fun b => by rcases b with ⟨b⟩; cases b <;> rfl
    rw [hId, hId]
  have hDx : HubCutAgrees TA TB .hubD (parCutD ⟨false⟩ ⟨false⟩ ⟨true⟩) := fun x => by
    dsimp only [TA, TB, parBypassTensor, parCutD]
    refine if_congr ?_ rfl rfl
    dsimp only [parUD]
    have hId : ∀ b : BitC2, (⟨false⟩ : BitC2) * b = b := fun b => by rcases b with ⟨b⟩; cases b <;> rfl
    rw [hId, hId]
  have hDJ : HubCutAgrees TA TB .hubD (parCutD ⟨true⟩ ⟨true⟩ ⟨true⟩) := fun x => by
    dsimp only [TA, TB, parBypassTensor, parCutD]
    refine if_congr ?_ rfl rfl
    dsimp only [parUD]
    exact (mul_right_inj (⟨true⟩ : BitC2)).symm
  have hH0 : ∀ cu cv : BitC2, HubCutAgrees TA TB (.hubH 0) (parCutH 0 ⟨false⟩ cu cv) := fun cu cv x => by
    dsimp only [TA, TB, parBypassTensor, parCutH]
    refine if_congr ?_ rfl rfl
    dsimp only [parU1]
    have hId : ∀ b : BitC2, (⟨false⟩ : BitC2) * b = b := fun b => by rcases b with ⟨b⟩; cases b <;> rfl
    rw [hId]
  have hH1 : ∀ cg cu cv : BitC2, cg = cu * cv →
      HubCutAgrees TA TB (.hubH 1) (parCutH 1 cg cu cv) := fun cg cu cv hEq x => by
    dsimp only [TA, TB, parBypassTensor, parCutH]
    refine if_congr ?_ rfl rfl
    dsimp only [parU2]
    have hAssoc : (cu * x ⟨.legB 1, by simp [lcsHubInc]⟩) * (cv * x ⟨.legC 1, by simp [lcsHubInc]⟩) =
        (cu * cv) * (x ⟨.legB 1, by simp [lcsHubInc]⟩ * x ⟨.legC 1, by simp [lcsHubInc]⟩) := by
      rw [mul_assoc, mul_left_comm (x _), ← mul_assoc]
    rw [hAssoc, ← hEq]
    exact (mul_right_inj cg).symm
  have hT : HubCutAgrees TA TB .hubT parCutT := fun x => by
    dsimp only [TA, TB, parBypassTensor, parCutT]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hId : ∀ b : BitC2, (⟨false⟩ : BitC2) * b = b := fun b => by rcases b with ⟨b⟩; cases b <;> rfl
    refine if_congr (and_congr ?_ (by simp only [hId])) rfl rfl
    cases h0 : x ⟨.leg0, by simp [lcsHubInc]⟩ with
    | mk b => cases b <;> decide
  -- Compute exact contractions `Z_A = 0` and `Z_B = 1`!
  have hZA : evalFullTNK (lcsHubInc 2) TA ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 0 := by
    unfold evalFullTNK evalSubTNK
    apply Finset.sum_eq_zero
    intro w _
    let memU : ∀ l : LCSLeg 2, l ∈ (Finset.univ.biUnion (lcsHubInc 2)) \ ∅ := fun l =>
      Finset.mem_sdiff.mpr ⟨by rw [hAllLegs]; exact Finset.mem_univ l, Finset.notMem_empty l⟩
    by_cases hT0 : w ⟨.leg0, memU .leg0⟩ = ⟨true⟩ ∧
        w ⟨.legB 0, memU (.legB 0)⟩ = ⟨false⟩ ∧ w ⟨.legC 0, memU (.legC 0)⟩ = ⟨false⟩ ∧
        w ⟨.legB 1, memU (.legB 1)⟩ = ⟨false⟩ ∧ w ⟨.legC 1, memU (.legC 1)⟩ = ⟨false⟩
    · by_cases hD0 : w ⟨.leg0, memU .leg0⟩ = w ⟨.legR 0, memU (.legR 0)⟩
      · -- Then `w (legR 0) = true`, so Hub `H₀` (`parU1 : g = false`) evaluates to `0`!
        refine Finset.prod_eq_zero
          (Finset.mem_univ (⟨.hubH 0, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite 2)))) ?_
        dsimp only [TA, parBypassTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte]
        have hR0 : w ⟨.legR 0, memU (.legR 0)⟩ = ⟨true⟩ := hD0.symm.trans hT0.1
        split_ifs with hc
        · dsimp only [parU1] at hc; rw [hR0] at hc; exact absurd hc (by decide)
        · rfl
      · refine Finset.prod_eq_zero
          (Finset.mem_univ (⟨.hubD, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite 2)))) ?_
        dsimp only [TA, parBypassTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte]
        split_ifs with hc
        · exact absurd hc hD0
        · rfl
    · refine Finset.prod_eq_zero
        (Finset.mem_univ (⟨.hubT, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite 2)))) ?_
      dsimp only [TA, parBypassTensor]
      simp only [Finset.notMem_empty, ↓reduceDIte, ↓reduceIte]
      split_ifs with hc
      · exact absurd hc hT0
      · rfl
  have hZB : evalFullTNK (lcsHubInc 2) TB ∅ (fun l => False.elim (Finset.notMem_empty l.1 l.2)) = 1 := by
    unfold evalFullTNK evalSubTNK
    let memU : ∀ l : LCSLeg 2, l ∈ (Finset.univ.biUnion (lcsHubInc 2)) \ ∅ := fun l =>
      Finset.mem_sdiff.mpr ⟨by rw [hAllLegs]; exact Finset.mem_univ l, Finset.notMem_empty l⟩
    let w0 : LegAssign (fun _ : LCSLeg 2 => BitC2) ((Finset.univ.biUnion (lcsHubInc 2)) \ ∅) :=
      fun _ => ⟨false⟩
    rw [Finset.sum_eq_single w0]
    · refine Finset.prod_eq_one fun e _ => ?_
      rcases e with ⟨s, _⟩
      cases s with
      | hubD =>
        dsimp only [TB, parBypassTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, w0]
        split_ifs with hc
        · rfl
        · exact absurd rfl hc
      | hubT =>
        dsimp only [TB, parBypassTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, w0, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc
        · rfl
        · exact absurd (by simp) hc
      | hubH r =>
        fin_cases r
        · dsimp only [TB, parBypassTensor]
          simp only [Finset.notMem_empty, ↓reduceDIte, w0]
          split_ifs with hc
          · rfl
          · exact absurd rfl hc
        · dsimp only [TB, parBypassTensor]
          simp only [Finset.notMem_empty, ↓reduceDIte, w0]
          split_ifs with hc
          · rfl
          · exact absurd (show parU2 ⟨false⟩ ⟨false⟩ ⟨false⟩ from rfl) hc
    · intro w _ hne
      by_cases hT0 : w ⟨.leg0, memU .leg0⟩ = ⟨false⟩ ∧
          w ⟨.legB 0, memU (.legB 0)⟩ = ⟨false⟩ ∧ w ⟨.legC 0, memU (.legC 0)⟩ = ⟨false⟩ ∧
          w ⟨.legB 1, memU (.legB 1)⟩ = ⟨false⟩ ∧ w ⟨.legC 1, memU (.legC 1)⟩ = ⟨false⟩
      · by_cases hD0 : w ⟨.leg0, memU .leg0⟩ = w ⟨.legR 0, memU (.legR 0)⟩
        · by_cases hH1Ok : w ⟨.legR 1, memU (.legR 1)⟩ =
              w ⟨.legB 1, memU (.legB 1)⟩ * w ⟨.legC 1, memU (.legC 1)⟩
          · exfalso; apply hne; funext ⟨l, hl⟩
            cases l with
            | leg0 => exact hT0.1
            | legR r =>
              fin_cases r
              · exact hD0.symm.trans hT0.1
              · change w ⟨.legR 1, memU (.legR 1)⟩ = ⟨false⟩
                rw [hH1Ok, hT0.2.2.2.1, hT0.2.2.2.2]; rfl
            | legB r =>
              fin_cases r
              · exact hT0.2.1
              · exact hT0.2.2.2.1
            | legC r =>
              fin_cases r
              · exact hT0.2.2.1
              · exact hT0.2.2.2.2
          · refine Finset.prod_eq_zero
              (Finset.mem_univ (⟨.hubH 1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite 2)))) ?_
            dsimp only [TB, parBypassTensor]
            simp only [Finset.notMem_empty, ↓reduceDIte]
            split_ifs with hc
            · exact absurd hc hH1Ok
            · rfl
        · refine Finset.prod_eq_zero
            (Finset.mem_univ (⟨.hubD, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite 2)))) ?_
          dsimp only [TB, parBypassTensor]
          simp only [Finset.notMem_empty, ↓reduceDIte]
          split_ifs with hc
          · exact absurd hc hD0
          · rfl
      · refine Finset.prod_eq_zero
          (Finset.mem_univ (⟨.hubT, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (LCSSite 2)))) ?_
        dsimp only [TB, parBypassTensor]
        simp only [Finset.notMem_empty, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hc
        · exact absurd hc hT0
        · rfl
    · intro h'; exact absurd (Finset.mem_univ w0) h'
  have hNe : evalFullTNK (lcsHubInc 2) TA ∅ ≠ evalFullTNK (lcsHubInc 2) TB ∅ := by
    intro hEq
    have h01 : (0 : K) = 1 := by
      have := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2))
      rw [hZA, hZB] at this; exact this
    exact zero_ne_one h01
  exact ⟨hD0, hDx, hDJ,
    hH0 ⟨false⟩ ⟨false⟩, hH0 ⟨true⟩ ⟨false⟩, hH0 ⟨false⟩ ⟨true⟩, hH0 ⟨true⟩ ⟨true⟩,
    hH1 ⟨false⟩ ⟨false⟩ ⟨false⟩ rfl, hH1 ⟨true⟩ ⟨true⟩ ⟨false⟩ rfl,
    hH1 ⟨true⟩ ⟨false⟩ ⟨true⟩ rfl, hH1 ⟨false⟩ ⟨true⟩ ⟨true⟩ rfl,
    hT, hZA, hZB, hNe⟩

/-! ### 4B. Series `S₄` `[[g, a], b] = 1` Soundness Obstruction -/

/-- Group commutator `[x, y] = x * y * x⁻¹ * y⁻¹`. -/
def grpComm {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

/-- Series-hub 4-arm subgroup `K_series(g, a, b) = ⟨(g,g,g,g), (a,1,a,1), (b,1,1,b)⟩ ≤ Q⁴`. -/
def seriesHubSubgroup {Q : Type*} [Group Q] (g a b : Q) :
    Subgroup (Q × Q × Q × Q) :=
  Subgroup.closure {(g, g, g, g), (a, 1, a, 1), (b, 1, 1, b)}

/-- **General Series-Hub Nested Commutator Identity (`19c-decidability-frontier.md` §4.2 (2)):**
In `Q⁴` for *every* group `Q` and *every* `g, a, b ∈ Q`,
`[[(g,g,g,g), (a,1,a,1)], (b,1,1,b)] = ([[g,a],b], 1, 1, 1)`. -/
theorem seriesHub_nested_commutator_eq {Q : Type*} [Group Q] (g a b : Q) :
    grpComm (grpComm (g, g, g, g) (a, (1 : Q), a, (1 : Q))) (b, (1 : Q), (1 : Q), b) =
      (grpComm (grpComm g a) b, (1 : Q), (1 : Q), (1 : Q)) := by
  simp only [grpComm, Prod.mk_mul_mk, Prod.inv_mk, inv_one, mul_one, one_mul, mul_inv_cancel]

/-- Consequently, `([[g, a], b], 1, 1, 1) ∈ seriesHubSubgroup g a b` for all `g, a, b ∈ Q`. -/
theorem seriesHub_nested_commutator_mem {Q : Type*} [Group Q] (g a b : Q) :
    (grpComm (grpComm g a) b, (1 : Q), (1 : Q), (1 : Q)) ∈ seriesHubSubgroup g a b := by
  have hd : (g, g, g, g) ∈ seriesHubSubgroup g a b :=
    Subgroup.subset_closure (by simp)
  have ha : (a, (1 : Q), a, (1 : Q)) ∈ seriesHubSubgroup g a b :=
    Subgroup.subset_closure (by simp)
  have hb : (b, (1 : Q), (1 : Q), b) ∈ seriesHubSubgroup g a b :=
    Subgroup.subset_closure (by simp)
  have hComm : ∀ {x y : Q × Q × Q × Q},
      x ∈ seriesHubSubgroup g a b → y ∈ seriesHubSubgroup g a b →
      grpComm x y ∈ seriesHubSubgroup g a b := fun hx hy =>
    (seriesHubSubgroup g a b).mul_mem
      ((seriesHubSubgroup g a b).mul_mem
        ((seriesHubSubgroup g a b).mul_mem hx hy)
        ((seriesHubSubgroup g a b).inv_mem hx))
      ((seriesHubSubgroup g a b).inv_mem hy)
  rw [← seriesHub_nested_commutator_eq g a b]
  exact hComm (hComm hd ha) hb

/-- **2-Step Nilpotent Collapse Corollary:**
Any homomorphism `φ : Q →* H` killing the 1st-coordinate kernel
`{ q | (q, 1, 1, 1) ∈ seriesHubSubgroup g a b }` is forced to satisfy `[[φ g, φ a], φ b] = 1`. -/
theorem seriesHub_quotient_forces_twoStep_nilpotent {Q H : Type*} [Group Q] [Group H]
    (φ : Q →* H) (g a b : Q)
    (hKill : ∀ q : Q, (q, (1 : Q), (1 : Q), (1 : Q)) ∈ seriesHubSubgroup g a b → φ q = 1) :
    grpComm (grpComm (φ g) (φ a)) (φ b) = 1 := by
  have hMap : grpComm (grpComm (φ g) (φ a)) (φ b) = φ (grpComm (grpComm g a) b) := by
    simp only [grpComm, map_mul, map_inv]
  rw [hMap]
  exact hKill _ (seriesHub_nested_commutator_mem g a b)

/-- Explicit witness elements in `S₄ = Equiv.Perm (Fin 4)` from `19c-decidability-check.py`:
- `s4_a = (0 1)` (`[1, 0, 2, 3]`)
- `s4_b = (2 3)` (`[0, 1, 3, 2]`)
- `s4_g = (0 2 1)` (`[2, 0, 1, 3]`). -/
def s4_a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
def s4_b : Equiv.Perm (Fin 4) := Equiv.swap 2 3
def s4_g : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2

/-- **Series `S₄` `[[g, a], b] = 1` LCS Soundness Obstruction (`19c-decidability-frontier.md` §4.2 (2)):**
In `S₄ = Equiv.Perm (Fin 4)`:
1. `s4_a = (0 1)` and `s4_b = (2 3)` are **commuting involutions** (`a² = 1, b² = 1, a b = b a`),
   and `s4_g = (0 2 1)` maps `0 ↦ 2, 1 ↦ 0, 2 ↦ 1, 3 ↦ 3`.
2. Their nested commutator `[[g, a], b]` is the nontrivial 3-cycle `(0 3 2)` (`[3, 1, 0, 2]`),
   so `[[g, a], b] ≠ 1`.
3. `([[g, a], b], 1, 1, 1) ∈ seriesHubSubgroup s4_g s4_a s4_b`, so NO faithful representation
   (injective homomorphism `φ : S₄ →* H`) can survive series-hub kernel killing. -/
theorem s4_series_lcs_soundness_obstruction :
    (s4_a * s4_a = 1) ∧
    (s4_b * s4_b = 1) ∧
    (s4_a * s4_b = s4_b * s4_a) ∧
    (s4_g 0 = 2 ∧ s4_g 1 = 0 ∧ s4_g 2 = 1 ∧ s4_g 3 = 3) ∧
    (grpComm (grpComm s4_g s4_a) s4_b ≠ 1) ∧
    (grpComm (grpComm s4_g s4_a) s4_b 0 = 3 ∧
     grpComm (grpComm s4_g s4_a) s4_b 1 = 1 ∧
     grpComm (grpComm s4_g s4_a) s4_b 2 = 0 ∧
     grpComm (grpComm s4_g s4_a) s4_b 3 = 2) ∧
    ((grpComm (grpComm s4_g s4_a) s4_b, (1 : Equiv.Perm (Fin 4)), 1, 1) ∈
      seriesHubSubgroup s4_g s4_a s4_b) ∧
    (∀ (H : Type) [Group H] (φ : Equiv.Perm (Fin 4) →* H),
      Function.Injective φ →
      ¬ (∀ q : Equiv.Perm (Fin 4),
          (q, (1 : Equiv.Perm (Fin 4)), 1, 1) ∈ seriesHubSubgroup s4_g s4_a s4_b → φ q = 1)) := by
  have hNe : grpComm (grpComm s4_g s4_a) s4_b ≠ 1 := by decide
  refine ⟨by decide, by decide, by decide, by decide, hNe, by decide,
    seriesHub_nested_commutator_mem s4_g s4_a s4_b, ?_⟩
  intro H _ φ hInj hKill
  have hOne : φ (grpComm (grpComm s4_g s4_a) s4_b) = φ 1 := by
    rw [map_one]
    exact hKill _ (seriesHub_nested_commutator_mem s4_g s4_a s4_b)
  exact hNe (hInj hOne)

end SoundnessObstructions

end DecidabilityCollapseAndLCS
end R19
end Causality
