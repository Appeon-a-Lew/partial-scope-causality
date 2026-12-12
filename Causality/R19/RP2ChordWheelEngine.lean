import Causality.R18.RP2TenWireWheelAndGauge

/-!
# Round 19a Part 3 (Module `#151`): `ℝP²` Chord-Bundled Wheel All-Field Rigidity, `A₅`-Orbit Census, `0xfdf` Spoke-Injective Rigidity, and Complete `≤ 4`-Site Exact-Boundary Universality
(`Causality.R19.RP2ChordWheelEngine`)

Formalizes all three structural pillars of `19a-char-p-frontier.md` and `19a-char-p-verify.py`
with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms, and ZERO
`Mathlib.Analysis.*` imports:

1. **Chord-Bundled Wheel All-Field Rigidity (66 Labelled `ℝP²` Masks across 10–12 Live Wires):**
   - `wheel5_threeStars_entails_allFields`: generalizes Round 18a's 5-star wheel theorem to only
     **3 hub stars** `{0, 2}, {1, 3}, {2, 4}` via the 4-face signed incidence cover
     `+(h, 1, 3) + (0, 1, 2) + (2, 3, 4) - (1, 2, 3) = 1`.
   - `AugIdx`, `augA`, `augH`, `evalHub_augH_rimFunc`, `augA_rimProd3_eq`, `augA_starObs_eq`:
     spectator-wire chord bundling on augmented bond spaces `V₀ = U₀ ⊗ W₁ ⊗ W₂`,
     `V₁ = U₁ ⊗ W₂`, `V₂ = U₂`, `V₃ = U₃`, `V₄ = U₄ ⊗ W₁`.
   - **`rp2_chordBundledWheel_entails_allFields`** and **`rp2_chordBundledWheel_66_masks_rigid`**:
     unconditional all-field, arbitrary-dimension rigidity on all **66** masks across the 10-wire
     wheel orbit (`0x1f7a` / `0x1b9f`, 6 masks), the 11-wire wheel-plus-chord orbit (`0x1f7b` /
     `0x1bbf`, 30 masks), and the 12-wire wheel-plus-two-disjoint-chords orbit (`0x1ffe` /
     `0x1fdf`, 30 masks).

2. **`10..15`-Wire `A₅`-Orbit Census `(1, 3, 6, 3, 1, 1)` & Spoke-Injective `0xfdf` Rigidity:**
   - **`rp2_orbit_census_10_to_15`** & **`rp2_py_iso_orbit_reps`**: exact `A₅`-orbit counts
     `(1, 3, 6, 3, 1, 1)` across 10..15 live wires on the 15-edge `ℝP²` cell complex (verified
     via `by decide` + `rp2_surviving_support_counts`, ZERO `native_decide`).
   - **`rp2_fdf_spokeInjective_entails_allFields`** & **`rp2_fdf_orbit_spokeInjective_entails_allFields`**:
     all-field rigidity on the 11-wire hub-plus-`K_{2,3}` orbit `0xfdf` (all 30 masks) whenever
     the five rim site maps are spoke-injective, via the 4-face signed cover
     `+{0, 4, 5} + {1, 2, 5} + {1, 3, 4} - {1, 4, 5} = 1`.

3. **Complete `≤ 4`-Site Exact-Boundary Universality (`16,384` Menus):**
   - **`threeSite_exactBoundary_universality`**: exhaustive `64`-menu classification on 3 sites
     (every `ℤ`-span menu is 1-copy reachable).
   - **`fourSite_16384_classification`**: complete DPLL-certified (`by decide`, ZERO
     `native_decide`) classification of all `2¹⁴ = 16,384` 4-site exact-boundary menus into:
     (i) 1-copy reachable menus (all-field rigid on every hypergraph),
     (ii) menus contained in one of the 13 `mod 2`/`mod 3` hyperplanes (`TwinLE ℂ` at width 1),
     (iii) the unique 12-element `S₄`-orbit of `P₄ = {{0,2}, {1,2}, {0,1,2}, {0,1,3}}`.
   - **`triPendant_p4_ratTwin`**, **`k4_p4_not_entails_rat`**: explicit width-2 integer/rational
     separating twin (targets `2 ≠ -2`) on Tri+pendant, Diamond with `(0,1)`, and `K₄`.
   - **`c4_p4_genInvTNEq`**, **`c4_p4_entails_allFields`**, **`diamondNo01_p4_entails_allFields`**:
     literal 1-block pure fixed-leg `GenInvTNEq` derivation on `C₄`, all-field entailment on `C₄`
     and `C₄ + (2,3)`.
   - **`fourSite_graph_exactBoundary_universality`**: on every connected 4-site simple graph
     (`P₄`, `K_{1,3}`, `C₄`, Tri+pendant, Diamond, `K₄`, and all 64 labelled graphs on `Fin 4`)
     and every internally-connected menu among all `16,384` menus, entailment over `ℂ` is
     equivalent to entailment over EVERY field `K` (no characteristic-`p` separator on `≤ 4` sites).
-/

set_option autoImplicit false

namespace Causality.R19.RP2ChordWheelEngine

open scoped BigOperators
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCFieldEquivPointJoinAndSaturatedNoGo
open Causality.TCPureTheta222AndIntegralNoGo
open Causality.R17.CharTransferAndRP2
open Causality.R18.RP2TenWireWheelAndGauge

/-! ==========================================================================
## Section 1 — Unified 3-Star Gauge Engine & 3-Star 5-Wheel Entailment
========================================================================== -/

section UnifiedThreeStarAndWheel5

variable {K : Type} [Field K]

/-! ### 1a. Shared Linear-Algebraic Helpers -/

private lemma trace_eq_zero_of_isNilpotent' {V : Type} [AddCommGroup V] [Module K V]
    {f : V →ₗ[K] V} (hf : IsNilpotent f) : LinearMap.trace K V f = 0 :=
  isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hf)

private lemma trace_add_of_invariant' {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (p : Submodule K V) (f : V →ₗ[K] V) (hInv : ∀ x ∈ p, f x ∈ p) :
    LinearMap.trace K V f =
      LinearMap.trace K p (f.restrict hInv) +
      LinearMap.trace K (V ⧸ p) (Submodule.mapQ p p f (fun x hx => hInv x hx)) := by
  obtain ⟨q, hCompl⟩ := Submodule.exists_isCompl p
  let e : (p × q) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl p q hCompl
  let g : (p × q) →ₗ[K] (p × q) := e.symm.conj f
  have hTrG : LinearMap.trace K V f = LinearMap.trace K (p × q) g :=
    (LinearMap.trace_conj' f e.symm).symm
  let fP : p →ₗ[K] p := f.restrict hInv
  let fQ : q →ₗ[K] q := (LinearMap.snd K p q).comp (g.comp (LinearMap.inr K p q))
  let off : (p × q) →ₗ[K] (p × q) :=
    (LinearMap.inl K p q).comp ((LinearMap.fst K p q).comp
      (g.comp ((LinearMap.inr K p q).comp (LinearMap.snd K p q))))
  have hgEq : g = LinearMap.prodMap fP fQ + off := by
    refine LinearMap.ext fun ⟨x, y⟩ => ?_
    have hx : g (x, 0) = (fP x, 0) := by
      change e.symm (f (x.1 + (0 : q).1)) = (fP x, 0)
      rw [Submodule.coe_zero, add_zero]
      exact Submodule.prodEquivOfIsCompl_symm_apply_left (p := p) (q := q) hCompl (fP x)
    have hSplit : g (x, y) = g (x, 0) + g (0, y) := by rw [← map_add]; simp
    refine Prod.ext ?_ ?_ <;> simp [hSplit, hx, fQ, off, LinearMap.prodMap_apply]
  have hOffNil : IsNilpotent off := ⟨2, by
    rw [pow_two]; refine LinearMap.ext fun ⟨x, y⟩ => Prod.ext ?_ ?_
    · simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.zero_apply,
        Prod.fst_zero, off]
      exact congrArg Prod.fst (map_zero g)
    · simp [Module.End.mul_eq_comp, off]⟩
  let eQ : (V ⧸ p) ≃ₗ[K] q := Submodule.quotientEquivOfIsCompl p q hCompl
  have hConjQ : eQ.conj (Submodule.mapQ p p f (fun x hx => hInv x hx)) = fQ := by
    ext y
    change (eQ (Submodule.mapQ p p f (fun x hx => hInv x hx) (eQ.symm y))).val = (fQ y).val
    change (q.projectionOnto p hCompl.symm (f y.val)).val = (e.symm (f (e (0, y)))).2.val
    have hE0 : e (0, y) = y.val := by change (0 : p).val + y.val = y.val; simp
    rw [hE0]
    have hProj : (e.symm (f y.val)).2 = q.projectionOnto p hCompl.symm (f y.val) := by
      have hSum : ((e.symm (f y.val)).1 : V) + (e.symm (f y.val)).2 = f y.val :=
        e.apply_symm_apply (f y.val)
      have hApp := congrArg (q.projectionOnto p hCompl.symm) hSum
      rw [map_add, Submodule.projectionOnto_apply_right hCompl.symm, zero_add,
        Submodule.projectionOnto_apply_left hCompl.symm] at hApp
      exact hApp
    rw [hProj]
  rw [hTrG, hgEq, map_add, LinearMap.trace_prodMap', trace_eq_zero_of_isNilpotent' hOffNil,
    add_zero, ← hConjQ, LinearMap.trace_conj']

private lemma exists_leftInverse_of_inj' {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) :
    ∃ r : W →ₗ[K] V, r.comp f = LinearMap.id := by
  obtain ⟨q, hCompl⟩ := Submodule.exists_isCompl (LinearMap.range f)
  refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    ((LinearMap.range f).projectionOnto q hCompl), ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  have hMem : f x = (LinearEquiv.ofInjective f hf x : W) := rfl
  rw [hMem, Submodule.projectionOnto_apply_left hCompl]
  exact (LinearEquiv.ofInjective f hf).symm_apply_apply x

private lemma exists_rightInverse_mkQ' {V : Type} [AddCommGroup V] [Module K V]
    (p : Submodule K V) : ∃ s : (V ⧸ p) →ₗ[K] V, p.mkQ.comp s = LinearMap.id := by
  obtain ⟨q, hCompl⟩ := Submodule.exists_isCompl p
  refine ⟨q.subtype.comp (Submodule.quotientEquivOfIsCompl p q hCompl).toLinearMap, ?_⟩
  ext v
  change p.mkQ ((Submodule.quotientEquivOfIsCompl p q hCompl (p.mkQ v)).val) = p.mkQ v
  exact (Submodule.quotientEquivOfIsCompl p q hCompl).symm_apply_apply (p.mkQ v)

private def eqLinEquiv' {U : Fin 5 → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    {i j : Fin 5} (h : i = j) : U i ≃ₗ[K] U j := by
  subst h; exact LinearEquiv.refl K (U i)

private lemma pushHub_id' {S : Fin 5 → Type} [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    (H : HubTensor K S) : pushHub (fun _ => LinearMap.id) H = H := by ext φ; rfl

private lemma pushHub_comp' {S T W : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (g : ∀ i : Fin 5, T i →ₗ[K] W i) (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) :
    pushHub (fun i => (g i).comp (f i)) H = pushHub g (pushHub f H) := by ext φ; rfl

private lemma pushHub_injective' {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    {f : ∀ i : Fin 5, S i →ₗ[K] T i} (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (pushHub (K := K) f) := by
  choose r hr using fun i => exists_leftInverse_of_inj' (K := K) (hf i)
  intro H₁ H₂ hEq
  have h1 := congrArg (pushHub r) hEq
  rw [← pushHub_comp', ← pushHub_comp'] at h1
  simpa [hr, pushHub_id'] using h1

private lemma apply_sliceVec' {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) (i : Fin 5) (φ : ∀ j : Fin 5, Module.Dual K (S j))
    (ψ : Module.Dual K (S i)) :
    ψ (sliceVec H i φ) = H (Function.update φ i ψ) := by
  unfold sliceVec; rw [Module.apply_evalEquiv_symm_apply]; rfl

private lemma sliceVec_pushHub' {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module.Finite K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (i : Fin 5)
    (φ : ∀ j : Fin 5, Module.Dual K (T j)) :
    sliceVec (pushHub f H) i φ = f i (sliceVec H i (fun j => (φ j).comp (f j))) := by
  apply (Module.evalEquiv K (T i)).injective; ext ψ
  change ψ (sliceVec (pushHub f H) i φ) = ψ (f i (sliceVec H i (fun j => (φ j).comp (f j))))
  rw [apply_sliceVec', show ψ (f i _) = (ψ.comp (f i)) _ from rfl, apply_sliceVec']
  change H (fun j => (Function.update φ i ψ j).comp (f j)) = _
  congr 1; funext j; by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma hubSupport_pushHub' {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module.Finite K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (i : Fin 5)
    (hInjOther : ∀ j : Fin 5, j ≠ i → Function.Injective (f j)) :
    hubSupport (pushHub f H) i = (hubSupport H i).map (f i) := by
  unfold hubSupport; rw [Submodule.map_span]; congr 1; ext y; constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨sliceVec H i (fun j => (φ j).comp (f j)), ⟨_, rfl⟩, (sliceVec_pushHub' f H i φ).symm⟩
  · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
    let φ : ∀ j : Fin 5, Module.Dual K (T j) := fun j =>
      if h : j = i then 0
      else (α j).comp (Classical.choose (exists_leftInverse_of_inj' (K := K) (hInjOther j h)))
    refine ⟨φ, ?_⟩
    rw [sliceVec_pushHub']; congr 1
    apply (Module.evalEquiv K (S i)).injective; ext ψ
    change ψ (sliceVec H i _) = ψ (sliceVec H i α)
    rw [apply_sliceVec', apply_sliceVec']; congr 1; funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj, φ, hj, ↓reduceDIte]
      rw [LinearMap.comp_assoc,
        Classical.choose_spec (exists_leftInverse_of_inj' (K := K) (hInjOther j hj)),
        LinearMap.comp_id]

private lemma exists_corestrictHub' {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    (H : HubTensor K S) :
    ∃ H' : HubTensor K (fun i => hubSupport H i),
      pushHub (fun i => (hubSupport H i).subtype) H' = H ∧
      ∀ i : Fin 5, hubSupport H' i = ⊤ := by
  choose r hr using fun i =>
    exists_leftInverse_of_inj' (K := K) (hubSupport H i).injective_subtype
  let H' : HubTensor K (fun i => hubSupport H i) := pushHub r H
  let π : ∀ i : Fin 5, S i →ₗ[K] S i := fun i => (hubSupport H i).subtype.comp (r i)
  have hPiFix : ∀ i (v : S i), v ∈ hubSupport H i → π i v = v := fun i v hv =>
    congrArg Subtype.val (LinearMap.congr_fun (hr i) ⟨v, hv⟩)
  have hStep : ∀ (i : Fin 5) (φ : ∀ j : Fin 5, Module.Dual K (S j)),
      H (Function.update φ i ((φ i).comp (π i))) = H φ := fun i φ => by
    rw [← apply_sliceVec']
    change φ i (π i (sliceVec H i φ)) = H φ
    rw [hPiFix i _ (Submodule.subset_span ⟨φ, rfl⟩), apply_sliceVec', Function.update_eq_self]
  have hPush : pushHub (fun i => (hubSupport H i).subtype) H' = H := by
    ext φ; change H (fun j => (φ j).comp (π j)) = H φ
    let φ1 := Function.update φ 0 ((φ 0).comp (π 0))
    let φ2 := Function.update φ1 1 ((φ 1).comp (π 1))
    let φ3 := Function.update φ2 2 ((φ 2).comp (π 2))
    let φ4 := Function.update φ3 3 ((φ 3).comp (π 3))
    let φ5 := Function.update φ4 4 ((φ 4).comp (π 4))
    have hEq5 : (fun j => (φ j).comp (π j)) = φ5 := by funext j; fin_cases j <;> rfl
    rw [hEq5]
    exact (hStep 4 φ4).trans ((hStep 3 φ3).trans ((hStep 2 φ2).trans ((hStep 1 φ1).trans (hStep 0 φ))))
  refine ⟨H', hPush, fun i => ?_⟩
  have hMap := hubSupport_pushHub' (fun j => (hubSupport H j).subtype) H' i
    (fun j _ => (hubSupport H j).injective_subtype)
  rw [hPush] at hMap
  apply Submodule.map_injective_of_injective (hubSupport H i).injective_subtype
  rw [← hMap, Submodule.map_top, Submodule.range_subtype]

private lemma evalHubWithBasis_pushHub' {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    {ιS ιT : Fin 5 → Type} [∀ i, Fintype (ιS i)] [∀ i, Fintype (ιT i)]
    (bS : ∀ i : Fin 5, Module.Basis (ιS i) K (S i))
    (bT : ∀ i : Fin 5, Module.Basis (ιT i) K (T i))
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (L : (∀ i : Fin 5, T i) →ₘₗ[K] K) :
    evalHubWithBasis bT (pushHub f H) L = evalHubWithBasis bS H (L.compLinearMap f) := by
  classical
  let c (i : Fin 5) (u : ιS i) (v : ιT i) : K := (bT i).repr (f i (bS i u)) v
  have hfExp : ∀ i u, f i (bS i u) = ∑ v : ιT i, c i u v • bT i v := fun i u =>
    ((bT i).sum_repr (f i (bS i u))).symm
  have hDualExp : ∀ i v, ((bT i).coord v).comp (f i) = ∑ u : ιS i, c i u v • (bS i).coord u := by
    intro i v; apply (bS i).ext; intro u'
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, c]
  unfold evalHubWithBasis
  have hLHS : (∑ v : (∀ i, ιT i), pushHub f H (fun i => (bT i).coord (v i)) * L (fun i => bT i (v i))) =
      ∑ v : (∀ i, ιT i), ∑ u : (∀ i, ιS i),
        (∏ i : Fin 5, c i (u i) (v i)) * H (fun i => (bS i).coord (u i)) * L (fun i => bT i (v i)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    change H (fun i => ((bT i).coord (v i)).comp (f i)) * _ = _
    have hFun : (fun i => ((bT i).coord (v i)).comp (f i)) =
        (fun i => ∑ u : ιS i, c i u (v i) • (bS i).coord u) := funext fun i => hDualExp i (v i)
    rw [hFun, H.map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by rw [H.map_smul_univ]; rfl
  have hRHS : (∑ u : (∀ i, ιS i), H (fun i => (bS i).coord (u i)) * (L.compLinearMap f) (fun i => bS i (u i))) =
      ∑ u : (∀ i, ιS i), ∑ v : (∀ i, ιT i),
        (∏ i : Fin 5, c i (u i) (v i)) * H (fun i => (bS i).coord (u i)) * L (fun i => bT i (v i)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    change H (fun i => (bS i).coord (u i)) * L (fun i => f i (bS i (u i))) = _
    have hFun : (fun i => f i (bS i (u i))) = (fun i => ∑ v : ιT i, c i (u i) v • bT i v) :=
      funext fun i => hfExp i (u i)
    rw [hFun, L.map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [L.map_smul_univ]; simp only [smul_eq_mul, RingHom.id_apply]; ring
  rw [hLHS, hRHS, Finset.sum_comm]

lemma evalHub_eq_withBasis' {S : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    {ι : Fin 5 → Type} [∀ i, Fintype (ι i)]
    (b : ∀ i : Fin 5, Module.Basis (ι i) K (S i))
    (H : HubTensor K S) (L : (∀ i : Fin 5, S i) →ₘₗ[K] K) :
    evalHub H L = evalHubWithBasis b H L := by
  have h := evalHubWithBasis_pushHub' (K := K) b (fun i => Module.Free.chooseBasis K (S i))
    (fun _ => LinearMap.id) H L
  simpa [evalHub, pushHub_id'] using h

private lemma evalHub_pushHub' {S T : Fin 5 → Type}
    [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module.Finite K (S i)]
    [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)] [∀ i, Module.Finite K (T i)]
    (f : ∀ i : Fin 5, S i →ₗ[K] T i) (H : HubTensor K S) (L : (∀ i : Fin 5, T i) →ₘₗ[K] K) :
    evalHub (pushHub f H) L = evalHub H (L.compLinearMap f) :=
  evalHubWithBasis_pushHub' (K := K) (fun i => Module.Free.chooseBasis K (S i))
    (fun i => Module.Free.chooseBasis K (T i)) f H L

/-! ### 1b. Unified 3-Star Gauge Extraction & 4-Face Signed Cover Theorem -/

/-- Conditional type branching on a `Bool` (reducible on `true`/`false`). -/
abbrev BCond (b : Bool) (A B : Type) : Type :=
  match b with | true => A | false => B

instance instACG_BCond (b : Bool) (A B : Type) [hA : AddCommGroup A] [hB : AddCommGroup B] :
    AddCommGroup (BCond b A B) := match b with | true => hA | false => hB

instance instMod_BCond (b : Bool) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [hA : Module K A] [hB : Module K B] : Module K (BCond b A B) :=
  match b with | true => hA | false => hB

instance instFin_BCond (b : Bool) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Module K A] [Module K B] [hA : Module.Finite K A] [hB : Module.Finite K B] :
    Module.Finite K (BCond b A B) := match b with | true => hA | false => hB

instance instFintype_BCond (b : Bool) (A B : Type) [hA : Fintype A] [hB : Fintype B] :
    Fintype (BCond b A B) := match b with | true => hA | false => hB

private def bcondMap (b : Bool) {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    (f : A₁ →ₗ[K] A₂) (g : B₁ →ₗ[K] B₂) : BCond b A₁ B₁ →ₗ[K] BCond b A₂ B₂ :=
  match b with | true => f | false => g

private def bcondStarMap (b : Bool) {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : B →ₗ[K] A) : B →ₗ[K] BCond b A B :=
  match b with | true => f | false => LinearMap.id

private lemma bcondMap_injective (b : Bool) {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
    {f : A₁ →ₗ[K] A₂} {g : B₁ →ₗ[K] B₂} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (bcondMap (K := K) b f g) := by
  cases b <;> assumption

private lemma bcondStarMap_injective (b : Bool) {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {f : B →ₗ[K] A} (hf : Function.Injective f) :
    Function.Injective (bcondStarMap (K := K) b f) := by
  cases b
  · exact Function.injective_id
  · exact hf

private lemma bcondMap_left_comp_bcondStarMap (b : Bool) {A₁ A₂ B : Type}
    [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂]
    [AddCommGroup B] [Module K B] (f : A₁ →ₗ[K] A₂) (a : B →ₗ[K] A₁) :
    (bcondMap (K := K) b f LinearMap.id).comp (bcondStarMap b a) = bcondStarMap b (f.comp a) := by
  cases b <;> rfl

private lemma bcondMap_right_comp_bcondStarMap (b : Bool) {A B₁ B₂ : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B₁] [Module K B₁]
    [AddCommGroup B₂] [Module K B₂] (g : B₁ →ₗ[K] B₂) (a : B₂ →ₗ[K] A) :
    (bcondMap (K := K) b LinearMap.id g).comp (bcondStarMap b (a.comp g)) =
      (bcondStarMap b a).comp g := by
  cases b <;> rfl

private lemma bcondStarMap_comp_ite (b : Bool) {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f₀ f₁ : B →ₗ[K] A) (g : B →ₗ[K] B) (h : f₀.comp g = f₁) :
    (bcondStarMap (K := K) b f₀).comp (if b then g else LinearMap.id) = bcondStarMap b f₁ := by
  cases b
  · simp [bcondStarMap]
  · simp [bcondStarMap, h]

/-- Codomain family of a generalized open star observation determined by mask `hit : Fin 5 → Bool`. -/
abbrev GenStarCod (R S : Fin 5 → Type) (hit : Fin 5 → Bool) (k : Fin 5) : Type :=
  BCond (hit k) (R k) (S k)

/-- Factorwise linear maps defining a generalized open star observation. -/
def genStarFactorMap {R S : Fin 5 → Type}
    [∀ k, AddCommGroup (R k)] [∀ k, Module K (R k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (hit : Fin 5 → Bool) (A : ∀ k : Fin 5, S k →ₗ[K] R k) (k : Fin 5) :
    S k →ₗ[K] GenStarCod R S hit k :=
  bcondStarMap (hit k) (A k)

/-- Generalized open star tensor: applies `A k` on legs with `hit k = true` and leaves legs with
`hit k = false` open. -/
def genStarObs {R S : Fin 5 → Type}
    [∀ k, AddCommGroup (R k)] [∀ k, Module K (R k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (hit : Fin 5 → Bool) (A : ∀ k : Fin 5, S k →ₗ[K] R k) (H : HubTensor K S) :
    HubTensor K (GenStarCod R S hit) :=
  pushHub (genStarFactorMap hit A) H

/-- **Unified 3-Star Gauge Recovery & 4-Face Signed Cover Theorem (`threeStar_gauge_and_signedCover`):**
Given injective rim maps `A₀, A₁ : S k →ₗ[K] R k`, any 3 star masks `hit 0, hit 1, hit 2` that
cover and avoid every rim site `k : Fin 5` extract common hub supports `P k` and invertible spoke
gauges `g k : P k ≃ₗ[K] P k` with `A₀ k ∘ g k = A₁ k` on `P k`. Any 4-face signed incidence cover
`+hit s₀ + C₁ + C₂ - C₃ = 1` then forces `evalHub H₀ L₀ = evalHub H₁ L₁` over EVERY field `K`. -/
theorem threeStar_gauge_and_signedCover {S R : Fin 5 → Type}
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    [∀ k, AddCommGroup (R k)] [∀ k, Module K (R k)] [∀ k, Module.Finite K (R k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] R k)
    (H₀ H₁ : HubTensor K S)
    (L₀ L₁ : (∀ k : Fin 5, S k) →ₘₗ[K] K)
    (hInj₀ : ∀ k, Function.Injective (A₀ k))
    (hInj₁ : ∀ k, Function.Injective (A₁ k))
    (hit : Fin 3 → Fin 5 → Bool)
    (hCover : ∀ k : Fin 5, ∃ s : Fin 3, hit s k = true)
    (hAvoid : ∀ k : Fin 5, ∃ s : Fin 3, hit s k = false)
    (hStar : ∀ s : Fin 3, genStarObs (hit s) A₀ H₀ = genStarObs (hit s) A₁ H₁)
    (s₀ : Fin 3) (C₁ C₂ C₃ : Fin 5 → Bool)
    (hSigned : ∀ k : Fin 5,
      (if hit s₀ k then (1 : ℤ) else 0) + (if C₁ k then 1 else 0) +
      (if C₂ k then 1 else 0) - (if C₃ k then 1 else 0) = 1)
    (hLC₁ : ∀ (P : ∀ k, Submodule K (S k)) (g : ∀ k, P k ≃ₗ[K] P k),
      (∀ k, (A₀ k).comp ((P k).subtype.comp (g k).toLinearMap) = (A₁ k).comp (P k).subtype) →
      (L₀.compLinearMap (fun k => (P k).subtype)).compLinearMap
        (fun k => if C₁ k then (g k).toLinearMap else LinearMap.id) =
      L₀.compLinearMap (fun k => (P k).subtype))
    (hLC₂ : ∀ (P : ∀ k, Submodule K (S k)) (g : ∀ k, P k ≃ₗ[K] P k),
      (∀ k, (A₀ k).comp ((P k).subtype.comp (g k).toLinearMap) = (A₁ k).comp (P k).subtype) →
      (L₀.compLinearMap (fun k => (P k).subtype)).compLinearMap
        (fun k => if C₂ k then (g k).toLinearMap else LinearMap.id) =
      L₀.compLinearMap (fun k => (P k).subtype))
    (hLC₃ : ∀ (P : ∀ k, Submodule K (S k)) (g : ∀ k, P k ≃ₗ[K] P k),
      (∀ k, (A₀ k).comp ((P k).subtype.comp (g k).toLinearMap) = (A₁ k).comp (P k).subtype) →
      (L₀.compLinearMap (fun k => (P k).subtype)).compLinearMap
        (fun k => if C₃ k then (g k).toLinearMap else LinearMap.id) =
      L₀.compLinearMap (fun k => (P k).subtype))
    (hLall : ∀ (P : ∀ k, Submodule K (S k)) (g : ∀ k, P k ≃ₗ[K] P k),
      (∀ k, (A₀ k).comp ((P k).subtype.comp (g k).toLinearMap) = (A₁ k).comp (P k).subtype) →
      (L₀.compLinearMap (fun k => (P k).subtype)).compLinearMap (fun k => (g k).toLinearMap) =
      L₁.compLinearMap (fun k => (P k).subtype)) :
    evalHub H₀ L₀ = evalHub H₁ L₁ := by
  have hFactorInj : ∀ (A : ∀ k, S k →ₗ[K] R k) (hA : ∀ k, Function.Injective (A k))
      (m : Fin 5 → Bool) (k : Fin 5), Function.Injective (genStarFactorMap m A k) :=
    fun A hA m k => bcondStarMap_injective (m k) (hA k)
  -- Step 1: Common hub supports `P k = hubSupport H₀ k = hubSupport H₁ k` from avoiding stars.
  have hSuppEq : ∀ k : Fin 5, hubSupport H₀ k = hubSupport H₁ k := by
    intro k
    rcases hAvoid k with ⟨s, hs⟩
    have h0 := hubSupport_pushHub' (genStarFactorMap (hit s) A₀) H₀ k
      (fun j _ => hFactorInj A₀ hInj₀ (hit s) j)
    have h1 := hubSupport_pushHub' (genStarFactorMap (hit s) A₁) H₁ k
      (fun j _ => hFactorInj A₁ hInj₁ (hit s) j)
    have hEq := congrArg (fun X => hubSupport X k) (hStar s)
    change hubSupport (pushHub (genStarFactorMap (hit s) A₀) H₀) k =
      hubSupport (pushHub (genStarFactorMap (hit s) A₁) H₁) k at hEq
    rw [h0, h1] at hEq
    have hAux : ∀ {b : Bool} (_ : b = false) (f₀ f₁ : S k →ₗ[K] R k) (P₀ P₁ : Submodule K (S k)),
        P₀.map (bcondStarMap (K := K) b f₀) = P₁.map (bcondStarMap (K := K) b f₁) → P₀ = P₁ := by
      intro b hb f₀ f₁ P₀ P₁ h; subst hb; simpa [bcondStarMap] using h
    exact hAux hs (A₀ k) (A₁ k) _ _ hEq
  let P (k : Fin 5) : Submodule K (S k) := hubSupport H₀ k
  rcases exists_corestrictHub' H₀ with ⟨Hr₀, hPush₀, hFull₀⟩
  rcases exists_corestrictHub' H₁ with ⟨Hr₁', hPush₁', hFull₁'⟩
  let eqP (k : Fin 5) : hubSupport H₁ k ≃ₗ[K] P k := LinearEquiv.ofEq _ _ (hSuppEq k).symm
  let Hr₁ : HubTensor K (fun k => P k) := pushHub (fun k => (eqP k).toLinearMap) Hr₁'
  have hPush₁ : pushHub (fun k => (P k).subtype) Hr₁ = H₁ := by
    dsimp only [Hr₁]; rw [← pushHub_comp']
    have hF : (fun k => (P k).subtype.comp (eqP k).toLinearMap) =
        fun k => (hubSupport H₁ k).subtype := by funext k; ext v; rfl
    rw [hF]; exact hPush₁'
  have hFull₁ : ∀ k, hubSupport Hr₁ k = ⊤ := fun k => by
    dsimp only [Hr₁]
    rw [hubSupport_pushHub' _ Hr₁' k (fun j _ => (eqP j).injective), hFull₁' k,
      Submodule.map_top, LinearEquiv.range]
  let D₀ (k : Fin 5) : P k →ₗ[K] R k := (A₀ k).comp (P k).subtype
  let D₁ (k : Fin 5) : P k →ₗ[K] R k := (A₁ k).comp (P k).subtype
  have hInjD₀ : ∀ k, Function.Injective (D₀ k) := fun k => (hInj₀ k).comp (P k).injective_subtype
  have hInjD₁ : ∀ k, Function.Injective (D₁ k) := fun k => (hInj₁ k).comp (P k).injective_subtype
  let Lr₀ := L₀.compLinearMap (fun k => (P k).subtype)
  let Lr₁ := L₁.compLinearMap (fun k => (P k).subtype)
  have hEv₀ : evalHub Hr₀ Lr₀ = evalHub H₀ L₀ := by
    conv_rhs => rw [← hPush₀, evalHub_pushHub']
  have hEv₁ : evalHub Hr₁ Lr₁ = evalHub H₁ L₁ := by
    conv_rhs => rw [← hPush₁, evalHub_pushHub']
  rw [← hEv₀, ← hEv₁]
  -- Transport the 3 star equalities down to `P`.
  have hStarD : ∀ s : Fin 3, genStarObs (hit s) D₀ Hr₀ = genStarObs (hit s) D₁ Hr₁ := by
    intro s
    let incl (k : Fin 5) : GenStarCod R (fun j => P j) (hit s) k →ₗ[K] GenStarCod R S (hit s) k :=
      bcondMap (hit s k) LinearMap.id (P k).subtype
    have hInclInj : ∀ k, Function.Injective (incl k) := fun k =>
      bcondMap_injective (hit s k) Function.injective_id (P k).injective_subtype
    apply pushHub_injective' hInclInj
    have hComp : ∀ (A : ∀ k, S k →ₗ[K] R k) (Hr : HubTensor K (fun k => P k)),
        pushHub incl (genStarObs (hit s) (fun k => (A k).comp (P k).subtype) Hr) =
          genStarObs (hit s) A (pushHub (fun k => (P k).subtype) Hr) := by
      intro A Hr; unfold genStarObs; rw [← pushHub_comp', ← pushHub_comp']
      congr 1; funext k; exact bcondMap_right_comp_bcondStarMap (hit s k) (P k).subtype (A k)
    rw [hComp A₀ Hr₀, hComp A₁ Hr₁, hPush₀, hPush₁, hStar s]
  -- Step 2: Recover common ranges and invertible spoke gauges `g k : P k ≃ₗ[K] P k`.
  have hDFactorInj : ∀ (D : ∀ k, P k →ₗ[K] R k) (hD : ∀ k, Function.Injective (D k))
      (m : Fin 5 → Bool) (k : Fin 5), Function.Injective (genStarFactorMap m D k) :=
    fun D hD m k => bcondStarMap_injective (m k) (hD k)
  have hRangeEq : ∀ k : Fin 5, LinearMap.range (D₀ k) = LinearMap.range (D₁ k) := by
    intro k
    rcases hCover k with ⟨s, hs⟩
    have h0 := hubSupport_pushHub' (genStarFactorMap (hit s) D₀) Hr₀ k
      (fun j _ => hDFactorInj D₀ hInjD₀ (hit s) j)
    have h1 := hubSupport_pushHub' (genStarFactorMap (hit s) D₁) Hr₁ k
      (fun j _ => hDFactorInj D₁ hInjD₁ (hit s) j)
    have hEq := congrArg (fun X => hubSupport X k) (hStarD s)
    change hubSupport (pushHub (genStarFactorMap (hit s) D₀) Hr₀) k =
      hubSupport (pushHub (genStarFactorMap (hit s) D₁) Hr₁) k at hEq
    rw [h0, h1, hFull₀ k, hFull₁ k] at hEq
    have hAux : ∀ {b : Bool} (_ : b = true) (f₀ f₁ : P k →ₗ[K] R k),
        (⊤ : Submodule K (P k)).map (bcondStarMap (K := K) b f₀) =
        (⊤ : Submodule K (P k)).map (bcondStarMap (K := K) b f₁) →
        LinearMap.range f₀ = LinearMap.range f₁ := by
      intro b hb f₀ f₁ h; subst hb; simpa [bcondStarMap, Submodule.map_top] using h
    exact hAux hs (D₀ k) (D₁ k) hEq
  let g (k : Fin 5) : P k ≃ₗ[K] P k :=
    (LinearEquiv.ofInjective (D₁ k) (hInjD₁ k)).trans
      ((LinearEquiv.ofEq _ _ (hRangeEq k).symm).trans
        (LinearEquiv.ofInjective (D₀ k) (hInjD₀ k)).symm)
  have hGauge : ∀ k : Fin 5, (D₀ k).comp (g k).toLinearMap = D₁ k := fun k => by
    refine LinearMap.ext fun x => ?_
    change D₀ k ((LinearEquiv.ofInjective (D₀ k) (hInjD₀ k)).symm
      ⟨D₁ k x, (hRangeEq k).symm ▸ LinearMap.mem_range_self (D₁ k) x⟩) = D₁ k x
    exact LinearEquiv.ofInjective_symm_apply _ _
  have hGaugeA : ∀ k : Fin 5,
      (A₀ k).comp ((P k).subtype.comp (g k).toLinearMap) = (A₁ k).comp (P k).subtype := fun k => by
    rw [← LinearMap.comp_assoc]; exact hGauge k
  -- Step 3: Cancel star `s₀` to get `pushHub Gstar Hr₁ = Hr₀`.
  let Gmask (m : Fin 5 → Bool) (k : Fin 5) : P k →ₗ[K] P k :=
    if m k then (g k).toLinearMap else LinearMap.id
  let GmaskInv (m : Fin 5 → Bool) (k : Fin 5) : P k →ₗ[K] P k :=
    if m k then (g k).symm.toLinearMap else LinearMap.id
  have hStarFix : pushHub (Gmask (hit s₀)) Hr₁ = Hr₀ := by
    apply pushHub_injective' (hDFactorInj D₀ hInjD₀ (hit s₀))
    rw [← pushHub_comp']
    have hEq : (fun k => (genStarFactorMap (hit s₀) D₀ k).comp (Gmask (hit s₀) k)) =
        genStarFactorMap (hit s₀) D₁ := by
      funext k; exact bcondStarMap_comp_ite (hit s₀ k) (D₀ k) (D₁ k) (g k).toLinearMap (hGauge k)
    rw [hEq]; exact (hStarD s₀).symm
  -- Step 4: Invert `C₃` invariance and compose `G_{C₁} ∘ G_{C₂} ∘ G_{C₃}⁻¹ ∘ G_{hit s₀} = g`.
  have hInv1 : Lr₀.compLinearMap (Gmask C₁) = Lr₀ := hLC₁ P g hGaugeA
  have hInv2 : Lr₀.compLinearMap (Gmask C₂) = Lr₀ := hLC₂ P g hGaugeA
  have hInv3 : Lr₀.compLinearMap (Gmask C₃) = Lr₀ := hLC₃ P g hGaugeA
  have hInv3' : Lr₀.compLinearMap (GmaskInv C₃) = Lr₀ := by
    ext x
    have hComp : (Lr₀.compLinearMap (Gmask C₃)).compLinearMap (GmaskInv C₃) = Lr₀ := by
      ext y; change Lr₀ (fun k => Gmask C₃ k (GmaskInv C₃ k (y k))) = Lr₀ y
      congr 1; funext k; dsimp only [Gmask, GmaskInv]; split_ifs <;> simp
    rw [hInv3] at hComp
    exact congrFun (congrArg DFunLike.coe hComp) x
  have hAllEq : (fun k => (g k).toLinearMap) =
      fun k => (Gmask C₁ k).comp ((Gmask C₂ k).comp ((GmaskInv C₃ k).comp (Gmask (hit s₀) k))) := by
    funext k; ext x
    have hk := hSigned k
    dsimp only [Gmask, GmaskInv]
    cases h0 : hit s₀ k <;> cases h1 : C₁ k <;> cases h2 : C₂ k <;> cases h3 : C₃ k <;>
      simp [h0, h1, h2, h3] at hk ⊢
  calc evalHub Hr₀ Lr₀
      = evalHub Hr₀ (Lr₀.compLinearMap (Gmask C₁)) := by rw [hInv1]
    _ = evalHub (pushHub (Gmask C₁) Hr₀) Lr₀ := (evalHub_pushHub' _ _ _).symm
    _ = evalHub (pushHub (Gmask C₁) Hr₀) (Lr₀.compLinearMap (Gmask C₂)) := by rw [hInv2]
    _ = evalHub (pushHub (Gmask C₂) (pushHub (Gmask C₁) Hr₀)) Lr₀ := (evalHub_pushHub' _ _ _).symm
    _ = evalHub (pushHub (Gmask C₂) (pushHub (Gmask C₁) Hr₀)) (Lr₀.compLinearMap (GmaskInv C₃)) := by rw [hInv3']
    _ = evalHub (pushHub (GmaskInv C₃) (pushHub (Gmask C₂) (pushHub (Gmask C₁) Hr₀))) Lr₀ :=
          (evalHub_pushHub' _ _ _).symm
    _ = evalHub (pushHub (GmaskInv C₃) (pushHub (Gmask C₂) (pushHub (Gmask C₁) (pushHub (Gmask (hit s₀)) Hr₁)))) Lr₀ := by
          rw [hStarFix]
    _ = evalHub (pushHub (fun k => (g k).toLinearMap) Hr₁) Lr₀ := by
          have hComm :
              pushHub (GmaskInv C₃) (pushHub (Gmask C₂) (pushHub (Gmask C₁) (pushHub (Gmask (hit s₀)) Hr₁))) =
              pushHub (fun k => (Gmask C₁ k).comp ((Gmask C₂ k).comp ((GmaskInv C₃ k).comp (Gmask (hit s₀) k)))) Hr₁ := by
            rw [← pushHub_comp', ← pushHub_comp', ← pushHub_comp']
            congr 1; funext k; ext x
            dsimp only [Gmask, GmaskInv]
            cases hit s₀ k <;> cases C₁ k <;> cases C₂ k <;> cases C₃ k <;> simp
          rw [hComm, ← hAllEq]
    _ = evalHub Hr₁ (Lr₀.compLinearMap (fun k => (g k).toLinearMap)) := evalHub_pushHub' _ _ _
    _ = evalHub Hr₁ Lr₁ := by rw [hLall P g hGaugeA]

/-! ### 1c. 3-Star 5-Wheel All-Field Entailment (`wheel5_threeStars_entails_allFields`) -/

private noncomputable def totalDim5 {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (P : ∀ i : Fin 5, Submodule K (U i)) : ℕ :=
  ∑ i : Fin 5, Module.finrank K (P i)

private lemma tuple_eq_of_le_dim {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    {P Q : ∀ i : Fin 5, Submodule K (U i)} (h : P ≤ Q)
    (hEq : totalDim5 (K := K) P = totalDim5 (K := K) Q) : P = Q := by
  funext i; refine Submodule.eq_of_le_of_finrank_eq (h i) ?_
  by_contra hNe
  have hLt := Finset.sum_lt_sum (fun j _ => Submodule.finrank_mono (h j))
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (Submodule.finrank_mono (h i)) hNe⟩
  exact ne_of_lt hLt hEq

private lemma antitone_stab5 {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (F : (∀ i : Fin 5, Submodule K (U i)) → (∀ i : Fin 5, Submodule K (U i))) (hMono : Monotone F) :
    let N := totalDim5 (K := K) (fun i => (⊤ : Submodule K (U i)))
    ∀ m : ℕ, N ≤ m → F^[m] (fun _ => ⊤) = F^[N] (fun _ => ⊤) := by
  intro N
  have hAnti : ∀ n, F^[n + 1] (fun _ => ⊤) ≤ F^[n] (fun _ => ⊤) := by
    intro n; induction n with
    | zero => intro _; exact le_top
    | succ n ih =>
      calc F^[n + 2] (fun _ => ⊤) = F (F^[n + 1] (fun _ => ⊤)) := Function.iterate_succ_apply' F (n + 1) _
        _ ≤ F (F^[n] (fun _ => ⊤)) := hMono ih
        _ = F^[n + 1] (fun _ => ⊤) := (Function.iterate_succ_apply' F n _).symm
  have hFix : ∀ k, F^[k + 1] (fun _ => ⊤) = F^[k] (fun _ => ⊤) →
      ∀ d, F^[k + d] (fun _ => ⊤) = F^[k] (fun _ => ⊤) := by
    intro k hk d; induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply' F (k + d), ih,
        ← Function.iterate_succ_apply' F k, hk]
  have hEx : ∃ k ≤ N, F^[k + 1] (fun _ => ⊤) = F^[k] (fun _ => ⊤) := by
    by_contra hNo; push Not at hNo
    have hDrop : ∀ n ≤ N + 1, totalDim5 (K := K) (F^[n] (fun _ => ⊤)) + n ≤ N := by
      intro n; induction n with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro hn; have := ih (by omega); have hLe := hAnti n; have hNe := hNo n (by omega)
        have hDimLt : totalDim5 (K := K) (F^[n + 1] (fun _ => ⊤)) < totalDim5 (K := K) (F^[n] (fun _ => ⊤)) :=
          lt_of_le_of_ne (Finset.sum_le_sum fun i _ => Submodule.finrank_mono (hLe i))
            (fun hEq => hNe (tuple_eq_of_le_dim hLe hEq))
        omega
    have := hDrop (N + 1) le_rfl; omega
  rcases hEx with ⟨k, hkLe, hkFix⟩
  intro m hm
  rw [show m = k + (m - k) by omega, hFix k hkFix (m - k),
    show N = k + (N - k) by omega, hFix k hkFix (N - k)]

private lemma monotone_bot_stab5 {U : Fin 5 → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] [∀ i, Module.Finite K (U i)]
    (F : (∀ i : Fin 5, Submodule K (U i)) → (∀ i : Fin 5, Submodule K (U i))) (hMono : Monotone F) :
    let N := totalDim5 (K := K) (fun i => (⊤ : Submodule K (U i)))
    ∀ m : ℕ, N ≤ m → F^[m] (fun _ => ⊥) = F^[N] (fun _ => ⊥) := by
  intro N
  have hInc : ∀ n, F^[n] (fun _ => ⊥) ≤ F^[n + 1] (fun _ => ⊥) := by
    intro n; induction n with
    | zero => intro _; exact bot_le
    | succ n ih =>
      rw [Function.iterate_succ_apply' F n, Function.iterate_succ_apply' F (n + 1)]
      exact hMono ih
  have hFix : ∀ k, F^[k + 1] (fun _ => ⊥) = F^[k] (fun _ => ⊥) →
      ∀ d, F^[k + d] (fun _ => ⊥) = F^[k] (fun _ => ⊥) := by
    intro k hk d; induction d with
    | zero => simp
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, Function.iterate_succ_apply' F (k + d), ih,
        ← Function.iterate_succ_apply' F k, hk]
  have hEx : ∃ k ≤ N, F^[k + 1] (fun _ => ⊥) = F^[k] (fun _ => ⊥) := by
    by_contra hNo; push Not at hNo
    have hRise : ∀ n ≤ N + 1, n ≤ totalDim5 (K := K) (F^[n] (fun _ => ⊥)) := by
      intro n; induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn; have := ih (by omega); have hLe := hInc n; have hNe := hNo n (by omega)
        have hDimLt : totalDim5 (K := K) (F^[n] (fun _ => ⊥)) < totalDim5 (K := K) (F^[n + 1] (fun _ => ⊥)) :=
          lt_of_le_of_ne (Finset.sum_le_sum fun i _ => Submodule.finrank_mono (hLe i))
            (fun hEq => hNe (tuple_eq_of_le_dim hLe hEq).symm)
        omega
    have := hRise (N + 1) le_rfl
    have hTop : totalDim5 (K := K) (F^[N + 1] (fun _ => ⊥)) ≤ N :=
      Finset.sum_le_sum fun i _ => Submodule.finrank_mono le_top
    omega
  rcases hEx with ⟨k, hkLe, hkFix⟩
  intro m hm
  rw [show m = k + (m - k) by omega, hFix k hkFix (m - k),
    show N = k + (N - k) by omega, hFix k hkFix (N - k)]

private def stepR' {U S : Fin 5 → Type} [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) : Submodule K (U i) :=
  ⨆ x : S (i - 1), ((P (i - 1)).map (A (i - 1) x)).map
    (eqLinEquiv' (K := K) (U := U) (sub_add_cancel i 1)).toLinearMap

private def stepN' {U S : Fin 5 → Type} [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) : Submodule K (U i) :=
  ⨅ x : S i, (P (i + 1)).comap (A i x)

private lemma stepR'_apply_add_one {U S : Fin 5 → Type} [∀ k, AddCommGroup (U k)]
    [∀ k, Module K (U k)] [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (P : ∀ k : Fin 5, Submodule K (U k)) (i : Fin 5) :
    stepR' A P (i + 1) = ⨆ x : S i, (P i).map (A i x) := by
  have hAux : ∀ (a b : Fin 5) (h : a = b) (Q : Submodule K (U (a + 1))),
      ⨆ x : S a, ((P a).map (A a x)).map (eqLinEquiv' (K := K) (U := U) (congrArg (· + 1) h)).toLinearMap =
      ⨆ x : S b, (P b).map (A b x) := by
    intro a b h _; subst h
    refine iSup_congr fun x => by simp [eqLinEquiv']
  exact hAux ((i + 1) - 1) i (add_sub_cancel_right i 1) ⊥

/-- Length-3 consecutive rim product `A(i+2)(x₂) ∘ A(i+1)(x₁) ∘ A(i)(x₀) : U i →ₗ[K] U (i + 3)`. -/
def wheelRimProd3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    (A : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (i : Fin 5)
    (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S (i + 2)) : U i →ₗ[K] U (i + 3) :=
  (eqLinEquiv' (K := K) (U := U) (by abel : (i + 2) + 1 = i + 3)).toLinearMap.comp
    ((A (i + 2) x₂).comp
      ((eqLinEquiv' (K := K) (U := U) (by abel : (i + 1) + 1 = i + 2)).toLinearMap.comp
        ((A (i + 1) x₁).comp (A i x₀))))

private lemma stepR'_iter3_eq {U S : Fin 5 → Type} [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    {A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))}
    (hRim3 : ∀ i x₀ x₁ x₂, wheelRimProd3 A₀ i x₀ x₁ x₂ = wheelRimProd3 A₁ i x₀ x₁ x₂)
    (P : ∀ k : Fin 5, Submodule K (U k)) :
    (stepR' A₀)^[3] P = (stepR' A₁)^[3] P := by
  have h3 : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (i : Fin 5),
      stepR' A (stepR' A (stepR' A P)) (i + 3) =
        ⨆ x₀ : S i, ⨆ x₁ : S (i + 1), ⨆ x₂ : S (i + 2), (P i).map (wheelRimProd3 A i x₀ x₁ x₂) := by
    intro A i
    have hMapEq : ∀ (a b : Fin 5) (h : a = b) (Q : ∀ k, Submodule K (U k)),
        Q b = (Q a).map (eqLinEquiv' (K := K) (U := U) h).toLinearMap := by
      intro a b h Q; subst h; simp [eqLinEquiv']
    rw [hMapEq ((i + 2) + 1) (i + 3) (by abel) (stepR' A (stepR' A (stepR' A P))),
      stepR'_apply_add_one A (stepR' A (stepR' A P)) (i + 2)]
    simp only [Submodule.map_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun x₂ => ?_
      rw [hMapEq ((i + 1) + 1) (i + 2) (by abel) (stepR' A (stepR' A P)),
        stepR'_apply_add_one A (stepR' A P) (i + 1)]
      simp only [Submodule.map_iSup]
      refine iSup_le fun x₁ => ?_
      rw [stepR'_apply_add_one A P i]; simp only [Submodule.map_iSup]
      refine iSup_le fun x₀ => le_iSup_of_le x₀ (le_iSup_of_le x₁ (le_iSup_of_le x₂ ?_))
      simp only [wheelRimProd3, Submodule.map_comp, le_rfl]
    · refine iSup_le fun x₀ => iSup_le fun x₁ => iSup_le fun x₂ => ?_
      refine le_iSup_of_le x₂ ?_
      rw [hMapEq ((i + 1) + 1) (i + 2) (by abel) (stepR' A (stepR' A P)),
        stepR'_apply_add_one A (stepR' A P) (i + 1)]
      simp only [Submodule.map_iSup]
      refine le_iSup_of_le x₁ ?_
      rw [stepR'_apply_add_one A P i]; simp only [Submodule.map_iSup]
      refine le_iSup_of_le x₀ ?_
      simp only [wheelRimProd3, Submodule.map_comp, le_rfl]
  funext k; rw [show k = (k - 3) + 3 by abel]
  change stepR' A₀ (stepR' A₀ (stepR' A₀ P)) ((k - 3) + 3) =
    stepR' A₁ (stepR' A₁ (stepR' A₁ P)) ((k - 3) + 3)
  rw [h3 A₀, h3 A₁]
  exact iSup_congr fun x₀ => iSup_congr fun x₁ => iSup_congr fun x₂ => by rw [hRim3]

private lemma stepN'_iter3_eq {U S : Fin 5 → Type} [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)]
    {A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1))}
    (hRim3 : ∀ i x₀ x₁ x₂, wheelRimProd3 A₀ i x₀ x₁ x₂ = wheelRimProd3 A₁ i x₀ x₁ x₂)
    (P : ∀ k : Fin 5, Submodule K (U k)) :
    (stepN' A₀)^[3] P = (stepN' A₁)^[3] P := by
  have h3 : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (i : Fin 5),
      stepN' A (stepN' A (stepN' A P)) i =
        ⨅ x₀ : S i, ⨅ x₁ : S (i + 1), ⨅ x₂ : S (i + 2), (P (i + 3)).comap (wheelRimProd3 A i x₀ x₁ x₂) := by
    intro A i; ext u
    simp only [stepN', Submodule.mem_iInf, Submodule.mem_comap, wheelRimProd3, LinearMap.comp_apply]
    have hAux : ∀ (j2 j3 : Fin 5) (h2 : (i + 1) + 1 = j2) (h3 : j2 + 1 = j3),
        (∀ (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S ((i + 1) + 1)),
          A ((i + 1) + 1) x₂ (A (i + 1) x₁ (A i x₀ u)) ∈ P (((i + 1) + 1) + 1)) ↔
        (∀ (x₀ : S i) (x₁ : S (i + 1)) (x₂ : S j2),
          (eqLinEquiv' (K := K) (U := U) h3).toLinearMap
            (A j2 x₂ ((eqLinEquiv' (K := K) (U := U) h2).toLinearMap (A (i + 1) x₁ (A i x₀ u)))) ∈ P j3) := by
      intro j2 j3 h2 h3; subst h2; subst h3; rfl
    exact hAux (i + 2) (i + 3) (by abel) (by abel)
  funext i; change stepN' A₀ (stepN' A₀ (stepN' A₀ P)) i = stepN' A₁ (stepN' A₁ (stepN' A₁ P)) i
  rw [h3 A₀, h3 A₁]
  exact iInf_congr fun x₀ => iInf_congr fun x₁ => iInf_congr fun x₂ => by rw [hRim3]

private lemma iter3_mul {α : Type*} (f g : α → α) (h3 : ∀ x, f^[3] x = g^[3] x) (n : ℕ) (x : α) :
    f^[3 * n] x = g^[3 * n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 + 3 * n by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, ih, h3]

private lemma wheel5_trimR3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hRim3 : ∀ i x₀ x₁ x₂, wheelRimProd3 A₀ i x₀ x₁ x₂ = wheelRimProd3 A₁ i x₀ x₁ x₂)
    (hStar3 : ∀ s : Fin 3,
      genStarObs (starHit (Fin.castLE (by decide) s)) A₀ H₀ =
      genStarObs (starHit (Fin.castLE (by decide) s)) A₁ H₁) :
    ∃ (R : ∀ k : Fin 5, Submodule K (U k))
      (B₀ B₁ : ∀ k : Fin 5, S k →ₗ[K] (R k →ₗ[K] R (k + 1))),
      (∀ k, (⨆ x : S k, LinearMap.range (B₀ k x)) = ⊤) ∧
      (∀ k, (⨆ x : S k, LinearMap.range (B₁ k x)) = ⊤) ∧
      (∀ i x₀ x₁ x₂, wheelRimProd3 B₀ i x₀ x₁ x₂ = wheelRimProd3 B₁ i x₀ x₁ x₂) ∧
      (∀ s : Fin 3,
        genStarObs (starHit (Fin.castLE (by decide) s)) B₀ H₀ =
        genStarObs (starHit (Fin.castLE (by decide) s)) B₁ H₁) ∧
      rimFunc B₀ = rimFunc A₀ ∧ rimFunc B₁ = rimFunc A₁ := by
  let N := totalDim5 (K := K) (fun i => (⊤ : Submodule K (U i)))
  have hRMono : ∀ A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)), Monotone (stepR' A) := fun A P Q hPQ i =>
    iSup_mono fun x => Submodule.map_mono (Submodule.map_mono (hPQ (i - 1)))
  obtain ⟨R, hR0⟩ : ∃ R : ∀ k : Fin 5, Submodule K (U k), R = (stepR' A₀)^[3 * N] (fun _ => ⊤) := ⟨_, rfl⟩
  have hR1 : R = (stepR' A₁)^[3 * N] (fun _ => ⊤) :=
    hR0.trans (iter3_mul (stepR' A₀) (stepR' A₁) (stepR'_iter3_eq hRim3) N _)
  have hFixR0 : stepR' A₀ R = R := by
    rw [hR0, ← Function.iterate_succ_apply' (stepR' A₀) (3 * N),
      antitone_stab5 (stepR' A₀) (hRMono A₀) (3 * N + 1) (by omega),
      antitone_stab5 (stepR' A₀) (hRMono A₀) (3 * N) (by omega)]
  have hFixR1 : stepR' A₁ R = R := by
    rw [hR1, ← Function.iterate_succ_apply' (stepR' A₁) (3 * N),
      antitone_stab5 (stepR' A₁) (hRMono A₁) (3 * N + 1) (by omega),
      antitone_stab5 (stepR' A₁) (hRMono A₁) (3 * N) (by omega)]
  have hInvR0 : ∀ k x v, v ∈ R k → A₀ k x v ∈ R (k + 1) := fun k x v hv => by
    rw [← hFixR0, stepR'_apply_add_one]; exact Submodule.mem_iSup_of_mem x ⟨v, hv, rfl⟩
  have hInvR1 : ∀ k x v, v ∈ R k → A₁ k x v ∈ R (k + 1) := fun k x v hv => by
    rw [← hFixR1, stepR'_apply_add_one]; exact Submodule.mem_iSup_of_mem x ⟨v, hv, rfl⟩
  let B₀ (k : Fin 5) : S k →ₗ[K] (R k →ₗ[K] R (k + 1)) :=
    { toFun := fun x => (A₀ k x).restrict (hInvR0 k x)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let B₁ (k : Fin 5) : S k →ₗ[K] (R k →ₗ[K] R (k + 1)) :=
    { toFun := fun x => (A₁ k x).restrict (hInvR1 k x)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hSpanB : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hI : ∀ k x v, v ∈ R k → A k x v ∈ R (k + 1)) (hF : stepR' A R = R) (k : Fin 5),
      (⨆ x : S k, LinearMap.range ((A k x).restrict (hI k x))) = ⊤ := by
    intro A hI hF k
    apply Submodule.map_injective_of_injective (R (k + 1)).injective_subtype
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    conv_rhs => rw [← hF, stepR'_apply_add_one]
    refine iSup_congr fun x => ?_; ext w; constructor
    · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨⟨A k x v, hI k x v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
  have hFunB : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (B : ∀ k, S k →ₗ[K] (R k →ₗ[K] R (k + 1)))
      (hI : ∀ k x v, v ∈ R k → A k x v ∈ R (k + 1))
      (hStab : (stepR' A)^[5 * N] (fun _ => ⊤) = R)
      (hBv : ∀ k x (v : R k), (B k x v).val = A k x v.val), rimFunc B = rimFunc A := by
    intro A B hI hStab hBv; ext x
    change LinearMap.trace K (R 0) (rimMonodromy B x) = LinearMap.trace K (U 0) (rimMonodromy A x)
    have hMI : ∀ v ∈ R 0, rimMonodromy A x v ∈ R 0 := fun v hv =>
      hI 4 (x 4) _ (hI 3 (x 3) _ (hI 2 (x 2) _ (hI 1 (x 1) _ (hI 0 (x 0) _ hv))))
    have hMEq : rimMonodromy B x = (rimMonodromy A x).restrict hMI := by
      ext v; change (B 4 (x 4) (B 3 (x 3) (B 2 (x 2) (B 1 (x 1) (B 0 (x 0) v))))).val = _
      simp only [hBv]; rfl
    rw [hMEq, trace_add_of_invariant' (R 0) (rimMonodromy A x) hMI]
    have hNil : IsNilpotent (Submodule.mapQ (R 0) (R 0) (rimMonodromy A x) (fun y hy => hMI y hy)) := by
      refine ⟨N, ?_⟩; ext v
      have hPowQ : ∀ (k : ℕ) (u : U 0),
          ((Submodule.mapQ (R 0) (R 0) (rimMonodromy A x) (fun y hy => hMI y hy)) ^ k) ((R 0).mkQ u) =
          (R 0).mkQ (((rimMonodromy A x) ^ k) u) := by
        intro k; induction k with
        | zero => intro u; simp
        | succ k ih =>
          intro u; rw [pow_succ', mul_apply_eq_comp, ih, Submodule.mkQ_apply, Submodule.mapQ_apply,
            pow_succ', mul_apply_eq_comp]; rfl
      have hPowMem : ∀ (k : ℕ) (u : U 0), ((rimMonodromy A x) ^ k) u ∈ (stepR' A)^[5 * k] (fun _ => ⊤) 0 := by
        have hS : ∀ (n : ℕ) (j : Fin 5) (y : S j) (u : U j),
            u ∈ (stepR' A)^[n] (fun _ => ⊤) j → A j y u ∈ (stepR' A)^[n + 1] (fun _ => ⊤) (j + 1) := by
          intro n j y u hu; rw [Function.iterate_succ_apply', stepR'_apply_add_one]
          exact Submodule.mem_iSup_of_mem y ⟨u, hu, rfl⟩
        intro k; induction k with
        | zero => intro u; simp
        | succ k ih =>
          intro u; rw [pow_succ', mul_apply_eq_comp]
          simpa [rimMonodromy, show 5 * (k + 1) = 5 * k + 4 + 1 by omega] using
            hS (5*k+4) 4 (x 4) _ (hS (5*k+3) 3 (x 3) _ (hS (5*k+2) 2 (x 2) _
              (hS (5*k+1) 1 (x 1) _ (hS (5*k) 0 (x 0) _ (ih u)))))
      change ((Submodule.mapQ (R 0) (R 0) (rimMonodromy A x) (fun y hy => hMI y hy)) ^ N) ((R 0).mkQ v) = 0
      rw [hPowQ N v, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hStab ▸ hPowMem N v
    rw [trace_eq_zero_of_isNilpotent' hNil, add_zero]
  choose ret hRet using fun k => exists_leftInverse_of_inj' (K := K) (R k).injective_subtype
  let rHom (k : Fin 5) : (U k →ₗ[K] U (k + 1)) →ₗ[K] (R k →ₗ[K] R (k + 1)) :=
    { toFun := fun f => (ret (k + 1)).comp (f.comp (R k).subtype)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  refine ⟨R, B₀, B₁, hSpanB A₀ hInvR0 hFixR0, hSpanB A₁ hInvR1 hFixR1, ?_, ?_, ?_, ?_⟩
  · intro i x₀ x₁ x₂; ext v
    have hCast : ∀ (a b : Fin 5) (h : a = b) (u : R a),
        (eqLinEquiv' (K := K) (U := fun j => R j) h u).val = eqLinEquiv' (K := K) (U := U) h u.val := by
      intro a b h u; subst h; rfl
    simpa [wheelRimProd3, hCast, B₀, B₁] using LinearMap.congr_fun (hRim3 i x₀ x₁ x₂) v.val
  · intro s
    let sf : Fin 5 := Fin.castLE (by decide) s
    have hRB : ∀ (A : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1))) (B : ∀ k, S k →ₗ[K] (R k →ₗ[K] R (k + 1)))
        (hI : ∀ k x v, v ∈ R k → A k x v ∈ R (k + 1)) (hBv : ∀ k x (v : R k), (B k x v).val = A k x v.val)
        (H : HubTensor K S),
        pushHub (fun k => bcondMap (starHit sf k) (rHom k) LinearMap.id) (genStarObs (starHit sf) A H) =
          genStarObs (starHit sf) B H := by
      intro A B hI hBv H; unfold genStarObs; rw [← pushHub_comp']; congr 1; funext k
      have hF : (rHom k).comp (A k) = B k := by
        ext x v
        have := congrArg Subtype.val (LinearMap.congr_fun (hRet (k + 1)) ⟨A k x v.val, hI k x v.val v.2⟩)
        simpa [rHom, hBv] using this
      change (bcondMap (starHit sf k) (rHom k) LinearMap.id).comp (bcondStarMap (starHit sf k) (A k)) =
        bcondStarMap (starHit sf k) (B k)
      rw [bcondMap_left_comp_bcondStarMap, hF]
    rw [← hRB A₀ B₀ hInvR0 (fun _ _ _ => rfl) H₀, ← hRB A₁ B₁ hInvR1 (fun _ _ _ => rfl) H₁, hStar3 s]
  · exact hFunB A₀ B₀ hInvR0 (by
      rw [hR0, antitone_stab5 _ (hRMono A₀) (5 * N) (by omega),
        antitone_stab5 _ (hRMono A₀) (3 * N) (by omega)]) (fun _ _ _ => rfl)
  · exact hFunB A₁ B₁ hInvR1 (by
      rw [hR1, antitone_stab5 _ (hRMono A₁) (5 * N) (by omega),
        antitone_stab5 _ (hRMono A₁) (3 * N) (by omega)]) (fun _ _ _ => rfl)

private lemma wheel5_trimN3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (B₀ B₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hSpan₀ : ∀ k, (⨆ x : S k, LinearMap.range (B₀ k x)) = ⊤)
    (hSpan₁ : ∀ k, (⨆ x : S k, LinearMap.range (B₁ k x)) = ⊤)
    (hRim3B : ∀ i x₀ x₁ x₂, wheelRimProd3 B₀ i x₀ x₁ x₂ = wheelRimProd3 B₁ i x₀ x₁ x₂)
    (hStarB : ∀ s : Fin 3,
      genStarObs (starHit (Fin.castLE (by decide) s)) B₀ H₀ =
      genStarObs (starHit (Fin.castLE (by decide) s)) B₁ H₁) :
    ∃ (N' : ∀ k : Fin 5, Submodule K (U k))
      (Q₀ Q₁ : ∀ k : Fin 5, S k →ₗ[K] ((U k ⧸ N' k) →ₗ[K] (U (k + 1) ⧸ N' (k + 1)))),
      (∀ k, (⨆ x : S k, LinearMap.range (Q₀ k x)) = ⊤) ∧
      (∀ k, (⨆ x : S k, LinearMap.range (Q₁ k x)) = ⊤) ∧
      (∀ k, (⨅ x : S k, LinearMap.ker (Q₀ k x)) = ⊥) ∧
      (∀ k, (⨅ x : S k, LinearMap.ker (Q₁ k x)) = ⊥) ∧
      (∀ i x₀ x₁ x₂, wheelRimProd3 Q₀ i x₀ x₁ x₂ = wheelRimProd3 Q₁ i x₀ x₁ x₂) ∧
      (∀ s : Fin 3,
        genStarObs (starHit (Fin.castLE (by decide) s)) Q₀ H₀ =
        genStarObs (starHit (Fin.castLE (by decide) s)) Q₁ H₁) ∧
      rimFunc Q₀ = rimFunc B₀ ∧ rimFunc Q₁ = rimFunc B₁ := by
  let M := totalDim5 (K := K) (fun i => (⊤ : Submodule K (U i)))
  have hNMono : ∀ B : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)), Monotone (stepN' B) := fun B P Q hPQ i =>
    iInf_mono fun x => Submodule.comap_mono (hPQ (i + 1))
  obtain ⟨N', hN0⟩ : ∃ N' : ∀ k : Fin 5, Submodule K (U k), N' = (stepN' B₀)^[3 * M] (fun _ => ⊥) := ⟨_, rfl⟩
  have hN1 : N' = (stepN' B₁)^[3 * M] (fun _ => ⊥) :=
    hN0.trans (iter3_mul (stepN' B₀) (stepN' B₁) (stepN'_iter3_eq hRim3B) M _)
  have hFixN0 : stepN' B₀ N' = N' := by
    rw [hN0, ← Function.iterate_succ_apply' (stepN' B₀) (3 * M),
      monotone_bot_stab5 _ (hNMono B₀) (3 * M + 1) (by omega),
      monotone_bot_stab5 _ (hNMono B₀) (3 * M) (by omega)]
  have hFixN1 : stepN' B₁ N' = N' := by
    rw [hN1, ← Function.iterate_succ_apply' (stepN' B₁) (3 * M),
      monotone_bot_stab5 _ (hNMono B₁) (3 * M + 1) (by omega),
      monotone_bot_stab5 _ (hNMono B₁) (3 * M) (by omega)]
  have hInvN0 : ∀ k x, N' k ≤ (N' (k + 1)).comap (B₀ k x) := fun k x v hv => by
    rw [← hFixN0] at hv; exact ((Submodule.mem_iInf _).mp hv) x
  have hInvN1 : ∀ k x, N' k ≤ (N' (k + 1)).comap (B₁ k x) := fun k x v hv => by
    rw [← hFixN1] at hv; exact ((Submodule.mem_iInf _).mp hv) x
  let Q₀ (k : Fin 5) : S k →ₗ[K] ((U k ⧸ N' k) →ₗ[K] (U (k + 1) ⧸ N' (k + 1))) :=
    { toFun := fun x => Submodule.mapQ (N' k) (N' (k + 1)) (B₀ k x) (hInvN0 k x)
      map_add' := fun _ _ => by ext; simp [Submodule.mapQ_apply]
      map_smul' := fun _ _ => by ext; simp [Submodule.mapQ_apply] }
  let Q₁ (k : Fin 5) : S k →ₗ[K] ((U k ⧸ N' k) →ₗ[K] (U (k + 1) ⧸ N' (k + 1))) :=
    { toFun := fun x => Submodule.mapQ (N' k) (N' (k + 1)) (B₁ k x) (hInvN1 k x)
      map_add' := fun _ _ => by ext; simp [Submodule.mapQ_apply]
      map_smul' := fun _ _ => by ext; simp [Submodule.mapQ_apply] }
  have hFunQ : ∀ (B : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (Q : ∀ k, S k →ₗ[K] ((U k ⧸ N' k) →ₗ[K] (U (k + 1) ⧸ N' (k + 1))))
      (hI : ∀ k x, N' k ≤ (N' (k + 1)).comap (B k x))
      (hStab : (stepN' B)^[5 * M] (fun _ => ⊥) = N')
      (hQmk : ∀ k x v, Q k x ((N' k).mkQ v) = (N' (k + 1)).mkQ (B k x v)), rimFunc Q = rimFunc B := by
    intro B Q hI hStab hQmk; ext x
    change LinearMap.trace K (U 0 ⧸ N' 0) (rimMonodromy Q x) = LinearMap.trace K (U 0) (rimMonodromy B x)
    have hMI : ∀ v ∈ N' 0, rimMonodromy B x v ∈ N' 0 := fun v hv =>
      hI 4 (x 4) (hI 3 (x 3) (hI 2 (x 2) (hI 1 (x 1) (hI 0 (x 0) hv))))
    have hMEq : rimMonodromy Q x = Submodule.mapQ (N' 0) (N' 0) (rimMonodromy B x) hMI := by
      ext v
      change Q 4 (x 4) (Q 3 (x 3) (Q 2 (x 2) (Q 1 (x 1) (Q 0 (x 0) ((N' 0).mkQ v))))) = _
      rw [hQmk 0]
      change Q 4 (x 4) (Q 3 (x 3) (Q 2 (x 2) (Q 1 (x 1) ((N' 1).mkQ (B 0 (x 0) v))))) = _
      rw [hQmk 1]
      change Q 4 (x 4) (Q 3 (x 3) (Q 2 (x 2) ((N' 2).mkQ (B 1 (x 1) (B 0 (x 0) v))))) = _
      rw [hQmk 2]
      change Q 4 (x 4) (Q 3 (x 3) ((N' 3).mkQ (B 2 (x 2) (B 1 (x 1) (B 0 (x 0) v))))) = _
      rw [hQmk 3]
      change Q 4 (x 4) ((N' 4).mkQ (B 3 (x 3) (B 2 (x 2) (B 1 (x 1) (B 0 (x 0) v))))) = _
      rw [hQmk 4]; rfl
    rw [hMEq, trace_add_of_invariant' (N' 0) (rimMonodromy B x) hMI]
    have hNil : IsNilpotent ((rimMonodromy B x).restrict hMI) := by
      refine ⟨M, ?_⟩; ext v
      have hPowR : ∀ (k : ℕ) (u : N' 0),
          ((((rimMonodromy B x).restrict hMI) ^ k) u).val = ((rimMonodromy B x) ^ k) u.val := by
        intro k; induction k with
        | zero => intro u; simp
        | succ k ih =>
          intro u; rw [pow_succ', mul_apply_eq_comp, LinearMap.coe_restrict_apply, ih,
            pow_succ', mul_apply_eq_comp]
      have hPow0 : ∀ (k : ℕ) (u : U 0), u ∈ (stepN' B)^[5 * k] (fun _ => ⊥) 0 → ((rimMonodromy B x) ^ k) u = 0 := by
        have hS : ∀ (n : ℕ) (j : Fin 5) (y : S j) (u : U j),
            u ∈ (stepN' B)^[n + 1] (fun _ => ⊥) j → B j y u ∈ (stepN' B)^[n] (fun _ => ⊥) (j + 1) := by
          intro n j y u hu; rw [Function.iterate_succ_apply'] at hu
          exact ((Submodule.mem_iInf _).mp hu) y
        intro k; induction k with
        | zero => intro u hu; simp at hu; simp [hu]
        | succ k ih =>
          intro u hu; rw [show 5 * (k + 1) = (5 * k + 4) + 1 by omega] at hu
          rw [pow_succ, mul_apply_eq_comp]
          exact ih _ (hS (5*k) 4 (x 4) _ (hS (5*k+1) 3 (x 3) _ (hS (5*k+2) 2 (x 2) _
            (hS (5*k+3) 1 (x 1) _ (hS (5*k+4) 0 (x 0) u hu)))))
      rw [hPowR M v]; exact hPow0 M v.val (hStab.symm ▸ v.2)
    rw [trace_eq_zero_of_isNilpotent' hNil, zero_add]
  have hSpanQ : ∀ (B : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hI : ∀ k x, N' k ≤ (N' (k + 1)).comap (B k x))
      (hSp : ∀ k, (⨆ x : S k, LinearMap.range (B k x)) = ⊤) (k : Fin 5),
      (⨆ x : S k, LinearMap.range (Submodule.mapQ (N' k) (N' (k + 1)) (B k x) (hI k x))) = ⊤ := by
    intro B hI hSp k
    have hEq : (⨆ x : S k, LinearMap.range (Submodule.mapQ (N' k) (N' (k + 1)) (B k x) (hI k x))) =
        (⨆ x : S k, LinearMap.range (B k x)).map (N' (k + 1)).mkQ := by
      rw [Submodule.map_iSup]; refine iSup_congr fun x => ?_; ext q; constructor
      · rintro ⟨q', rfl⟩; obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (N' k) q'
        exact ⟨B k x v, ⟨v, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨(N' k).mkQ v, rfl⟩
    rw [hEq, hSp k, Submodule.map_top, Submodule.range_mkQ]
  have hKerQ : ∀ (B : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (hI : ∀ k x, N' k ≤ (N' (k + 1)).comap (B k x)) (hF : stepN' B N' = N') (k : Fin 5),
      (⨅ x : S k, LinearMap.ker (Submodule.mapQ (N' k) (N' (k + 1)) (B k x) (hI k x))) = ⊥ := by
    intro B hI hF k; rw [eq_bot_iff]; intro q hq
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (N' k) q
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hF]
    refine (Submodule.mem_iInf _).mpr fun x => ?_
    have hqx := ((Submodule.mem_iInf _).mp hq) x
    rwa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.mapQ_apply,
      Submodule.Quotient.mk_eq_zero] at hqx
  choose sec hSec using fun k => exists_rightInverse_mkQ' (K := K) (N' k)
  let qHom (k : Fin 5) : (U k →ₗ[K] U (k + 1)) →ₗ[K] ((U k ⧸ N' k) →ₗ[K] (U (k + 1) ⧸ N' (k + 1))) :=
    { toFun := fun f => (N' (k + 1)).mkQ.comp (f.comp (sec k))
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  refine ⟨N', Q₀, Q₁, hSpanQ B₀ hInvN0 hSpan₀, hSpanQ B₁ hInvN1 hSpan₁,
    hKerQ B₀ hInvN0 hFixN0, hKerQ B₁ hInvN1 hFixN1, ?_, ?_, ?_, ?_⟩
  · intro i x₀ x₁ x₂; ext v
    have hCastMk : ∀ (a b : Fin 5) (h : a = b) (u : U a),
        eqLinEquiv' (K := K) (U := fun j => U j ⧸ N' j) h (Submodule.Quotient.mk u) =
          Submodule.Quotient.mk (eqLinEquiv' (K := K) (U := U) h u) := by
      intro a b h u; subst h; rfl
    simpa [wheelRimProd3, Q₀, Q₁, Submodule.mkQ_apply, Submodule.mapQ_apply, hCastMk] using
      congrArg (N' (i + 3)).mkQ (LinearMap.congr_fun (hRim3B i x₀ x₁ x₂) v)
  · intro s
    let sf : Fin 5 := Fin.castLE (by decide) s
    have hBQ : ∀ (B : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
        (Q : ∀ k, S k →ₗ[K] ((U k ⧸ N' k) →ₗ[K] (U (k + 1) ⧸ N' (k + 1))))
        (hQmk : ∀ k x v, Q k x ((N' k).mkQ v) = (N' (k + 1)).mkQ (B k x v)) (H : HubTensor K S),
        pushHub (fun k => bcondMap (starHit sf k) (qHom k) LinearMap.id) (genStarObs (starHit sf) B H) =
          genStarObs (starHit sf) Q H := by
      intro B Q hQmk H; unfold genStarObs; rw [← pushHub_comp']; congr 1; funext k
      have hF : (qHom k).comp (B k) = Q k := by
        ext x v
        change (N' (k + 1)).mkQ (B k x (sec k ((N' k).mkQ v))) = Q k x ((N' k).mkQ v)
        have hLift : (N' k).mkQ (sec k ((N' k).mkQ v)) = (N' k).mkQ v :=
          LinearMap.congr_fun (hSec k) ((N' k).mkQ v)
        conv_rhs => rw [← hLift]
        exact (hQmk k x _).symm
      change (bcondMap (starHit sf k) (qHom k) LinearMap.id).comp (bcondStarMap (starHit sf k) (B k)) =
        bcondStarMap (starHit sf k) (Q k)
      rw [bcondMap_left_comp_bcondStarMap, hF]
    rw [← hBQ B₀ Q₀ (fun _ _ _ => rfl) H₀, ← hBQ B₁ Q₁ (fun _ _ _ => rfl) H₁, hStarB s]
  · exact hFunQ B₀ Q₀ hInvN0 (by
      rw [hN0, monotone_bot_stab5 _ (hNMono B₀) (5 * M) (by omega),
        monotone_bot_stab5 _ (hNMono B₀) (3 * M) (by omega)]) (fun _ _ _ => rfl)
  · exact hFunQ B₁ Q₁ hInvN1 (by
      rw [hN1, monotone_bot_stab5 _ (hNMono B₁) (5 * M) (by omega),
        monotone_bot_stab5 _ (hNMono B₁) (3 * M) (by omega)]) (fun _ _ _ => rfl)

private lemma wheel5_quotSpokes3 {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (Q₀ Q₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hSpan₀ : ∀ k, (⨆ x : S k, LinearMap.range (Q₀ k x)) = ⊤)
    (hSpan₁ : ∀ k, (⨆ x : S k, LinearMap.range (Q₁ k x)) = ⊤)
    (hKer₀ : ∀ k, (⨅ x : S k, LinearMap.ker (Q₀ k x)) = ⊥)
    (hKer₁ : ∀ k, (⨅ x : S k, LinearMap.ker (Q₁ k x)) = ⊥)
    (hRim3Q : ∀ i x₀ x₁ x₂, wheelRimProd3 Q₀ i x₀ x₁ x₂ = wheelRimProd3 Q₁ i x₀ x₁ x₂)
    (hStarQ : ∀ s : Fin 3,
      genStarObs (starHit (Fin.castLE (by decide) s)) Q₀ H₀ =
      genStarObs (starHit (Fin.castLE (by decide) s)) Q₁ H₁) :
    ∃ (Ksp : ∀ k : Fin 5, Submodule K (S k))
      (C₀ C₁ : ∀ k : Fin 5, (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (Hq₀ Hq₁ : HubTensor K (fun k => S k ⧸ Ksp k)),
      (∀ k, Function.Injective (C₀ k)) ∧
      (∀ k, Function.Injective (C₁ k)) ∧
      (∀ i x₀ x₁ x₂, wheelRimProd3 C₀ i x₀ x₁ x₂ = wheelRimProd3 C₁ i x₀ x₁ x₂) ∧
      (∀ s : Fin 3,
        genStarObs (starHit (Fin.castLE (by decide) s)) C₀ Hq₀ =
        genStarObs (starHit (Fin.castLE (by decide) s)) C₁ Hq₁) ∧
      evalHub Hq₀ (rimFunc C₀) = evalHub H₀ (rimFunc Q₀) ∧
      evalHub Hq₁ (rimFunc C₁) = evalHub H₁ (rimFunc Q₁) := by
  have hMidAnn : ∀ (Q : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
      (_ : ∀ k, (⨆ x : S k, LinearMap.range (Q k x)) = ⊤)
      (_ : ∀ k, (⨅ x : S k, LinearMap.ker (Q k x)) = ⊥) (i : Fin 5) (x : S i),
      Q i x = 0 ↔ ∀ (y : S (i - 1)) (z : S (i + 1)),
        wheelRimProd3 Q (i - 1) y ((eqLinEquiv' (K := K) (U := S) (sub_add_cancel i 1)).symm x)
          ((eqLinEquiv' (K := K) (U := S) (by abel : i - 1 + 2 = i + 1)).symm z) = 0 := by
    intro Q hSp hKr i x; constructor
    · intro hx y z
      have hM : ∀ (j : Fin 5) (hj : j = i), Q j ((eqLinEquiv' (K := K) (U := S) hj).symm x) = 0 := by
        intro j hj; subst hj; simpa [eqLinEquiv'] using hx
      ext u; simp [wheelRimProd3, hM ((i - 1) + 1) (sub_add_cancel i 1)]
    · intro hAll
      have h1 : (i - 1) + 1 = i := sub_add_cancel i 1
      have h2 : (i - 1) + 2 = i + 1 := by abel
      have hZC : ∀ (y : S (i - 1)) (z : S (i + 1)) (u : U (i - 1)),
          Q (i + 1) z (Q i x (eqLinEquiv' (K := K) (U := U) h1 (Q (i - 1) y u))) = 0 := by
        intro y z u
        have hAux : ∀ (j0 j1 j2 j3 a : Fin 5) (h01 : j0 + 1 = j1) (h12 : j1 + 1 = j2)
            (h23 : j2 + 1 = j3) (h1a : j1 = a) (h2a : j2 = a + 1)
            (xa : S a) (za : S (a + 1)) (w : U (j0 + 1)),
            (eqLinEquiv' (K := K) (U := U) h23).toLinearMap
              (Q j2 ((eqLinEquiv' (K := K) (U := S) h2a).symm za)
                ((eqLinEquiv' (K := K) (U := U) h12).toLinearMap
                  (Q j1 ((eqLinEquiv' (K := K) (U := S) h1a).symm xa)
                    ((eqLinEquiv' (K := K) (U := U) h01).toLinearMap w)))) = 0 →
            Q (a + 1) za (Q a xa (eqLinEquiv' (K := K) (U := U) (h01.trans h1a) w)) = 0 := by
          intro j0 j1 j2 j3 a h01 h12 h23 h1a h2a xa za w hw
          subst h01; subst h12; subst h23; subst h1a; simpa [eqLinEquiv'] using hw
        exact hAux (i - 1) ((i - 1) + 1) ((i - 1) + 2) ((i - 1) + 3) i
          rfl (by abel) (by abel) h1 h2 x z (Q (i - 1) y u)
          (by simpa [wheelRimProd3, eqLinEquiv'] using LinearMap.congr_fun (hAll y z) u)
      have hRangeLe : (⨆ y : S (i - 1), LinearMap.range (Q (i - 1) y)) ≤
          (LinearMap.ker (Q i x)).comap (eqLinEquiv' (K := K) (U := U) h1).toLinearMap := by
        refine iSup_le fun y => ?_; rintro _ ⟨u, rfl⟩
        have hInBot : Q i x (eqLinEquiv' (K := K) (U := U) h1 (Q (i - 1) y u)) ∈
            (⨅ z : S (i + 1), LinearMap.ker (Q (i + 1) z)) := (Submodule.mem_iInf _).mpr fun z => hZC y z u
        rwa [hKr (i + 1), Submodule.mem_bot] at hInBot
      rw [hSp (i - 1)] at hRangeLe; ext v
      have hMem := hRangeLe (show (eqLinEquiv' (K := K) (U := U) h1).symm v ∈ ⊤ from trivial)
      simpa using hMem
  let Ksp (k : Fin 5) : Submodule K (S k) := LinearMap.ker (Q₀ k)
  have hKerEq : ∀ k, LinearMap.ker (Q₁ k) = Ksp k := fun k => by
    ext x; change Q₁ k x = 0 ↔ Q₀ k x = 0
    rw [hMidAnn Q₁ hSpan₁ hKer₁, hMidAnn Q₀ hSpan₀ hKer₀]
    exact forall₂_congr fun y z => by rw [hRim3Q]
  let C₀ (k : Fin 5) : (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)) := (Ksp k).liftQ (Q₀ k) le_rfl
  let C₁ (k : Fin 5) : (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)) := (Ksp k).liftQ (Q₁ k) (hKerEq k).ge
  let qS (k : Fin 5) : S k →ₗ[K] (S k ⧸ Ksp k) := (Ksp k).mkQ
  refine ⟨Ksp, C₀, C₁, pushHub qS H₀, pushHub qS H₁,
    fun k => LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' (Ksp k) (Q₀ k) rfl),
    fun k => LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' (Ksp k) (Q₁ k) (hKerEq k).symm),
    ?_, ?_, ?_, ?_⟩
  · intro i x₀ x₁ x₂
    obtain ⟨y₀, rfl⟩ := Submodule.mkQ_surjective (Ksp i) x₀
    obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective (Ksp (i + 1)) x₁
    obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective (Ksp (i + 2)) x₂
    simpa [wheelRimProd3, C₀, C₁] using hRim3Q i y₀ y₁ y₂
  · intro s
    let sf : Fin 5 := Fin.castLE (by decide) s
    have hSQ : ∀ (Q : ∀ k, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
        (C : ∀ k, (S k ⧸ Ksp k) →ₗ[K] (U k →ₗ[K] U (k + 1)))
        (hFac : ∀ k, (C k).comp (qS k) = Q k) (H : HubTensor K S),
        pushHub (fun k => bcondMap (starHit sf k) LinearMap.id (qS k)) (genStarObs (starHit sf) Q H) =
          genStarObs (starHit sf) C (pushHub qS H) := by
      intro Q C hFac H; unfold genStarObs; rw [← pushHub_comp', ← pushHub_comp']
      congr 1; funext k
      have := bcondMap_right_comp_bcondStarMap (starHit sf k) (qS k) (C k)
      rwa [hFac k] at this
    rw [← hSQ Q₀ C₀ (fun k => Submodule.liftQ_mkQ (Ksp k) (Q₀ k) le_rfl) H₀,
      ← hSQ Q₁ C₁ (fun k => Submodule.liftQ_mkQ (Ksp k) (Q₁ k) (hKerEq k).ge) H₁, hStarQ s]
  · rw [evalHub_pushHub']; exact congrArg (evalHub H₀) (MultilinearMap.ext fun _ => rfl)
  · rw [evalHub_pushHub']; exact congrArg (evalHub H₁) (MultilinearMap.ext fun _ => rfl)

/-- **3-Star 5-Wheel All-Field Entailment Theorem (`wheel5_threeStars_entails_allFields`):**
Over ANY field `K` and arbitrary finite dimensions, agreement on all 5 consecutive rim triples
`wheelRimProd3` AND only the **3** hub stars `{0, 2}, {1, 3}, {2, 4}` (using `genStarObs` with
`starHit 0, starHit 1, starHit 2`) forces agreement on the closed contraction
`evalHub H₀ (rimFunc A₀) = evalHub H₁ (rimFunc A₁)`. -/
theorem wheel5_threeStars_entails_allFields {U S : Fin 5 → Type}
    [∀ k, AddCommGroup (U k)] [∀ k, Module K (U k)] [∀ k, Module.Finite K (U k)]
    [∀ k, AddCommGroup (S k)] [∀ k, Module K (S k)] [∀ k, Module.Finite K (S k)]
    (A₀ A₁ : ∀ k : Fin 5, S k →ₗ[K] (U k →ₗ[K] U (k + 1)))
    (H₀ H₁ : HubTensor K S)
    (hRim3 : ∀ i x₀ x₁ x₂, wheelRimProd3 A₀ i x₀ x₁ x₂ = wheelRimProd3 A₁ i x₀ x₁ x₂)
    (hStar3 : ∀ s : Fin 3,
      genStarObs (starHit (Fin.castLE (by decide) s)) A₀ H₀ =
      genStarObs (starHit (Fin.castLE (by decide) s)) A₁ H₁) :
    evalHub H₀ (rimFunc A₀) = evalHub H₁ (rimFunc A₁) := by
  rcases wheel5_trimR3 A₀ A₁ H₀ H₁ hRim3 hStar3 with
    ⟨R, B₀, B₁, hSpanB₀, hSpanB₁, hRim3B, hStarB, hFunB₀, hFunB₁⟩
  rcases wheel5_trimN3 B₀ B₁ H₀ H₁ hSpanB₀ hSpanB₁ hRim3B hStarB with
    ⟨N', Q₀, Q₁, hSpanQ₀, hSpanQ₁, hKerQ₀, hKerQ₁, hRim3Q, hStarQ, hFunQ₀, hFunQ₁⟩
  rcases wheel5_quotSpokes3 Q₀ Q₁ H₀ H₁ hSpanQ₀ hSpanQ₁ hKerQ₀ hKerQ₁ hRim3Q hStarQ with
    ⟨Ksp, C₀, C₁, Hq₀, Hq₁, hInjC₀, hInjC₁, hRim3C, hStarC, hEvQ₀, hEvQ₁⟩
  rw [← hFunB₀, ← hFunQ₀, ← hEvQ₀, ← hFunB₁, ← hFunQ₁, ← hEvQ₁]
  let m012 : Fin 5 → Bool := fun k => decide (k = 0 ∨ k = 1 ∨ k = 2)
  let m234 : Fin 5 → Bool := fun k => decide (k = 2 ∨ k = 3 ∨ k = 4)
  let m123 : Fin 5 → Bool := fun k => decide (k = 1 ∨ k = 2 ∨ k = 3)
  have hRimInv : ∀ (i : Fin 5) (hi : i = 0 ∨ i = 1 ∨ i = 2)
      (P : ∀ k, Submodule K (S k ⧸ Ksp k)) (g : ∀ k, P k ≃ₗ[K] P k),
      (∀ k, (C₀ k).comp ((P k).subtype.comp (g k).toLinearMap) = (C₁ k).comp (P k).subtype) →
      ((rimFunc C₀).compLinearMap (fun k => (P k).subtype)).compLinearMap
        (fun k => if decide (k = i ∨ k = i + 1 ∨ k = i + 2) then (g k).toLinearMap else LinearMap.id) =
      (rimFunc C₀).compLinearMap (fun k => (P k).subtype) := by
    intro i hi P g hG; ext x
    have hGk : ∀ k, C₀ k (g k (x k)).val = C₁ k (x k).val := fun k =>
      LinearMap.congr_fun (hG k) (x k)
    change LinearMap.trace K (R 0 ⧸ N' 0) (rimMonodromy C₀ _) =
      LinearMap.trace K (R 0 ⧸ N' 0) (rimMonodromy C₀ _)
    congr 1; refine LinearMap.ext fun v => ?_
    rcases hi with rfl | rfl | rfl
    · have h3 := LinearMap.congr_fun (hRim3C 0 (x 0).val (x 1).val (x 2).val).symm v
      simpa [rimMonodromy, wheelRimProd3, eqLinEquiv', hGk] using
        congrArg (fun w => C₀ 4 (x 4).val (C₀ 3 (x 3).val w)) h3
    · have h3 := LinearMap.congr_fun (hRim3C 1 (x 1).val (x 2).val (x 3).val).symm (C₀ 0 (x 0).val v)
      simpa [rimMonodromy, wheelRimProd3, eqLinEquiv', hGk] using
        congrArg (fun w => C₀ 4 (x 4).val w) h3
    · have h3 := LinearMap.congr_fun (hRim3C 2 (x 2).val (x 3).val (x 4).val).symm
        (C₀ 1 (x 1).val (C₀ 0 (x 0).val v))
      simpa [rimMonodromy, wheelRimProd3, eqLinEquiv', hGk] using h3
  refine threeStar_gauge_and_signedCover C₀ C₁ Hq₀ Hq₁ (rimFunc C₀) (rimFunc C₁) hInjC₀ hInjC₁
    (fun s => starHit (Fin.castLE (by decide) s))
    (by intro k; fin_cases k
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩)
    (by intro k; fin_cases k
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩)
    hStarC 1 m012 m234 m123
    (by intro k; fin_cases k <;> decide)
    (fun P g hG => by simpa [m012] using hRimInv 0 (Or.inl rfl) P g hG)
    (fun P g hG => by simpa [m234] using hRimInv 2 (Or.inr (Or.inr rfl)) P g hG)
    (fun P g hG => by simpa [m123] using hRimInv 1 (Or.inr (Or.inl rfl)) P g hG)
    (fun P g hG => by
      ext x
      have hGk : ∀ k, C₀ k (g k (x k)).val = C₁ k (x k).val := fun k =>
        LinearMap.congr_fun (hG k) (x k)
      change LinearMap.trace K (R 0 ⧸ N' 0) (rimMonodromy C₀ (fun k => (g k (x k)).val)) =
        LinearMap.trace K (R 0 ⧸ N' 0) (rimMonodromy C₁ (fun k => (x k).val))
      congr 1; unfold rimMonodromy; dsimp only; simp only [hGk])

end UnifiedThreeStarAndWheel5

/-! ==========================================================================
## Section 2 — `ℝP²` Chord-Bundled Wheel All-Field Rigidity (66 Masks across 10–12 Live Wires)
========================================================================== -/

section ChordBundledWheel

/-- Shifted rim vertex `wheelRim h (i + r)` for hub `h : Fin 6` and rim rotation `r : Fin 5`. -/
def rimV (h : Fin 6) (r i : Fin 5) : Fin 6 := wheelRim h (i + r)

/-- Shifted spoke edge `{h, rimV h r i}`. -/
def spE (h : Fin 6) (r i : Fin 5) : RP2Edge := spokeEdge h (i + r)

/-- Shifted rim edge `{rimV h r (i - 1), rimV h r i}`. -/
def rmE (h : Fin 6) (r i : Fin 5) : RP2Edge := rimEdge h (i + r)

/-- Shifted chord edge `{rimV h r i, rimV h r (i + 2)}`. -/
def chE (h : Fin 6) (r i : Fin 5) : RP2Edge := chordEdge h (i + r)

/-- The 3 deleted chord edges `{chE 0, chE 1, chE 2}` leaving two disjoint live chords
`W₁ = chE 3 = (3, 0)` and `W₂ = chE 4 = (4, 1)`. -/
def chordWheelDel (h : Fin 6) (r : Fin 5) : Finset RP2Edge :=
  {chE h r 0, chE h r 1, chE h r 2}

/-- 12-wire chord-bundled wheel live mask (wheel + two disjoint chords `W₁, W₂`; `0x1ffe` orbit). -/
def chordWheelLive (h : Fin 6) (r : Fin 5) : Finset RP2Edge :=
  Finset.univ \ chordWheelDel h r

/-- 11-wire single-chord wheel live mask (wheel + chord `W₁`; `0x1f7b` orbit). -/
def chordWheel1Live (h : Fin 6) (r : Fin 5) : Finset RP2Edge :=
  wheelLive h ∪ {chE h r 3}

/-- The complete set of 66 labelled `ℝP²` live-wire masks captured by Chord-Bundled Wheel Rigidity:
6 ten-wire wheel masks (`0x1f7a`), 30 eleven-wire wheel+chord masks (`0x1f7b`), and
30 twelve-wire wheel+two-disjoint-chords masks (`0x1ffe`). -/
def rp2ChordBundledMasks : Finset (Finset RP2Edge) :=
  (Finset.univ.image wheelLive) ∪
  (Finset.univ.image fun p : Fin 6 × Fin 5 => chordWheel1Live p.1 p.2) ∪
  (Finset.univ.image fun p : Fin 6 × Fin 5 => chordWheelLive p.1 p.2)

private lemma chordWheel_sub_live (h : Fin 6) (r : Fin 5) :
    wheelLive h ⊆ chordWheelLive h r ∧ chordWheel1Live h r ⊆ chordWheelLive h r := by
  revert h r; decide

private lemma rp2ChordBundledMasks_counts :
    (Finset.univ.image wheelLive).card = 6 ∧
    (Finset.univ.image fun p : Fin 6 × Fin 5 => chordWheel1Live p.1 p.2).card = 30 ∧
    (Finset.univ.image fun p : Fin 6 × Fin 5 => chordWheelLive p.1 p.2).card = 30 ∧
    rp2ChordBundledMasks.card = 66 := by
  decide

private lemma chordWheel_geom (h : Fin 6) (r : Fin 5) :
    (∀ i : Fin 5, rimV h r i ≠ h) ∧
    (∀ i j : Fin 5, rimV h r i = rimV h r j → i = j) ∧
    (∀ i j : Fin 5, spE h r i = spE h r j → i = j) ∧
    (∀ i j : Fin 5, rmE h r i = rmE h r j → i = j) ∧
    (∀ i j : Fin 5, chE h r i = chE h r j → i = j) ∧
    (∀ i j : Fin 5, spE h r i ≠ rmE h r j) ∧
    (∀ i j : Fin 5, spE h r i ≠ chE h r j) ∧
    (∀ i j : Fin 5, rmE h r i ≠ chE h r j) ∧
    (∀ e : RP2Edge, (∃ i, e = spE h r i) ∨ (∃ i, e = rmE h r i) ∨ (∃ i, e = chE h r i)) ∧
    (∀ i : Fin 5, spE h r i ∈ rp2Inc h) ∧
    (∀ e ∈ rp2Inc h, ∃ i : Fin 5, e = spE h r i) ∧
    (∀ i : Fin 5, wheelPathFace h (i + r) ∈ rp2Faces) ∧
    (∀ i : Fin 5, wheelStarFace h (i + r) ∈ rp2Faces) := by
  refine ⟨by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide⟩

private lemma chordRim_inc_cases (h : Fin 6) (r : Fin 5) :
    (∀ e ∈ rp2Inc (rimV h r 0), e = spE h r 0 ∨ e = rmE h r 0 ∨ e = rmE h r 1 ∨ e = chE h r 3 ∨ e ∈ chordWheelDel h r) ∧
    (∀ e ∈ rp2Inc (rimV h r 1), e = spE h r 1 ∨ e = rmE h r 1 ∨ e = rmE h r 2 ∨ e = chE h r 4 ∨ e ∈ chordWheelDel h r) ∧
    (∀ e ∈ rp2Inc (rimV h r 2), e = spE h r 2 ∨ e = rmE h r 2 ∨ e = rmE h r 3 ∨ e ∈ chordWheelDel h r) ∧
    (∀ e ∈ rp2Inc (rimV h r 3), e = spE h r 3 ∨ e = rmE h r 3 ∨ e = rmE h r 4 ∨ e = chE h r 3 ∨ e ∈ chordWheelDel h r) ∧
    (∀ e ∈ rp2Inc (rimV h r 4), e = spE h r 4 ∨ e = rmE h r 4 ∨ e = rmE h r 0 ∨ e = chE h r 4 ∨ e ∈ chordWheelDel h r) := by
  refine ⟨by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide⟩

private lemma chord_not_inc (h : Fin 6) (r : Fin 5) (i c : Fin 5)
    (hc : (c = 3 ∧ (i = 1 ∨ i = 2 ∨ i = 4)) ∨ (c = 4 ∧ (i = 0 ∨ i = 2 ∨ i = 3))) :
    chE h r c ∉ rp2Inc (rimV h r i) := by
  revert h r i c hc; decide

private lemma wheelPathFace_eq_rimV (h : Fin 6) (r i : Fin 5) :
    wheelPathFace h (i + r) = {rimV h r i, rimV h r (i + 1), rimV h r (i + 2)} := by
  revert h r i; decide

private lemma wheelStarFace_eq_rimV (h : Fin 6) (r i : Fin 5) :
    wheelStarFace h (i + r) = {h, rimV h r i, rimV h r (i + 2)} := by
  revert h r i; decide

/-- Augmented rim bond index spaces carrying spectator chords `W₁ = chE 3` and `W₂ = chE 4`:
`V₀ = U₀ × W₁ × W₂`, `V₁ = U₁ × W₂`, `V₂ = U₂`, `V₃ = U₃`, `V₄ = U₄ × W₁`. -/
abbrev AugIdx (Dom : RP2Edge → Type) (h : Fin 6) (r : Fin 5) : Fin 5 → Type
  | 0 => Dom (rmE h r 0) × Dom (chE h r 3) × Dom (chE h r 4)
  | 1 => Dom (rmE h r 1) × Dom (chE h r 4)
  | 2 => Dom (rmE h r 2)
  | 3 => Dom (rmE h r 3)
  | 4 => Dom (rmE h r 4) × Dom (chE h r 3)

private instance instFintype_AugIdx {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)]
    (h : Fin 6) (r : Fin 5) : ∀ i : Fin 5, Fintype (AugIdx Dom h r i)
  | 0 | 1 | 2 | 3 | 4 => inferInstance

private instance instDecEq_AugIdx {Dom : RP2Edge → Type} [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) : ∀ i : Fin 5, DecidableEq (AugIdx Dom h r i)
  | 0 | 1 | 2 | 3 | 4 => inferInstance

/-- Local leg assignment for site `rimV h r i` on `chordWheelLive h r`. -/
private def chordRimLeg {Dom : RP2Edge → Type} (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e)
    (i : Fin 5) (s : Dom (spE h r i)) (uIn : Dom (rmE h r i)) (uOut : Dom (rmE h r (i + 1)))
    (w₁ : Dom (chE h r 3)) (w₂ : Dom (chE h r 4)) : LegAssign Dom (rp2Inc (rimV h r i)) :=
  fun l =>
    if hs : l.val = spE h r i then hs ▸ s
    else if ha : l.val = rmE h r i then ha ▸ uIn
    else if hb : l.val = rmE h r (i + 1) then hb ▸ uOut
    else if h1 : l.val = chE h r 3 then h1 ▸ w₁
    else if h2 : l.val = chE h r 4 then h2 ▸ w₂
    else d₀ l.val

private lemma chordRimLeg_eq_of_vals {Dom : RP2Edge → Type} (h : Fin 6) (r : Fin 5)
    (d₀ : ∀ e, Dom e) (hSing : ∀ e ∈ chordWheelDel h r, ∀ a : Dom e, a = d₀ e)
    (i : Fin 5) (y : LegAssign Dom (rp2Inc (rimV h r i)))
    (w₁ : Dom (chE h r 3)) (w₂ : Dom (chE h r 4))
    (hw₁ : ∀ hMem : chE h r 3 ∈ rp2Inc (rimV h r i), y ⟨chE h r 3, hMem⟩ = w₁)
    (hw₂ : ∀ hMem : chE h r 4 ∈ rp2Inc (rimV h r i), y ⟨chE h r 4, hMem⟩ = w₂)
    (s : Dom (spE h r i)) (uIn : Dom (rmE h r i)) (uOut : Dom (rmE h r (i + 1)))
    (hs : ∀ hMem : spE h r i ∈ rp2Inc (rimV h r i), y ⟨spE h r i, hMem⟩ = s)
    (huIn : ∀ hMem : rmE h r i ∈ rp2Inc (rimV h r i), y ⟨rmE h r i, hMem⟩ = uIn)
    (huOut : ∀ hMem : rmE h r (i + 1) ∈ rp2Inc (rimV h r i), y ⟨rmE h r (i + 1), hMem⟩ = uOut) :
    y = chordRimLeg h r d₀ i s uIn uOut w₁ w₂ := by
  funext ⟨e, he⟩; unfold chordRimLeg
  split_ifs with hS hA hB h1 h2
  · cases hS; exact hs he
  · cases hA; exact huIn he
  · cases hB; exact huOut he
  · cases h1; exact hw₁ he
  · cases h2; exact hw₂ he
  · have hC := chordRim_inc_cases h r
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · rcases hC.1 e he with c | c | c | c | c <;> first | contradiction | exact hSing e c _
    · rcases hC.2.1 e he with c | c | c | c | c <;> first | contradiction | exact hSing e c _
    · rcases hC.2.2.1 e he with c | c | c | c <;> first | contradiction | exact hSing e c _
    · rcases hC.2.2.2.1 e he with c | c | c | c | c <;> first | contradiction | exact hSing e c _
    · rcases hC.2.2.2.2 e he with c | c | c | c | c <;> first | contradiction | exact hSing e c _

/-- Entry of the chord-bundled lifted rim map `Ã_i(s) : AugIdx i → AugIdx (i + 1)`. -/
private def augEntry {K : Type} [Field K] {Dom : RP2Edge → Type} [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    (i : Fin 5) → Dom (spE h r i) → AugIdx Dom h r i → AugIdx Dom h r (i + 1) → K
  | 0, s, (u0, w1, w2), (u1, w2') =>
      if w2 = w2' then T (rimV h r 0) (chordRimLeg h r d₀ 0 s u0 u1 w1 (d₀ _)) else 0
  | 1, s, (u1, w2), u2 =>
      T (rimV h r 1) (chordRimLeg h r d₀ 1 s u1 u2 (d₀ _) w2)
  | 2, s, u2, u3 =>
      T (rimV h r 2) (chordRimLeg h r d₀ 2 s u2 u3 (d₀ _) (d₀ _))
  | 3, s, u3, (u4, w1) =>
      T (rimV h r 3) (chordRimLeg h r d₀ 3 s u3 u4 w1 (d₀ _))
  | 4, s, (u4, w1), (u0, w1', w2) =>
      if w1 = w1' then T (rimV h r 4) (chordRimLeg h r d₀ 4 s u4 u0 (d₀ _) w2) else 0

/-- Lifted chord-bundled rim operator `Ã_i : (Dom (spE i) → K) →ₗ[K] ((AugIdx i → K) →ₗ[K] (AugIdx (i+1) → K))`. -/
noncomputable def augA {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (i : Fin 5) :
    (Dom (spE h r i) → K) →ₗ[K] ((AugIdx Dom h r i → K) →ₗ[K] (AugIdx Dom h r (i + 1) → K)) where
  toFun x :=
    { toFun := fun u b => ∑ s : Dom (spE h r i), ∑ a : AugIdx Dom h r i,
        x s * u a * augEntry h r d₀ T i s a b
      map_add' := fun u₁ u₂ => funext fun b => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
      map_smul' := fun c u => funext fun b => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring }
  map_add' x₁ x₂ := LinearMap.ext fun u => funext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  map_smul' c x := LinearMap.ext fun u => funext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring

private lemma augA_single {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (i : Fin 5) (s : Dom (spE h r i)) (u : AugIdx Dom h r i → K) (b : AugIdx Dom h r (i + 1)) :
    augA h r d₀ T i (Pi.single s 1) u b = ∑ a : AugIdx Dom h r i, u a * augEntry h r d₀ T i s a b := by
  simp [augA, Pi.single_apply]

private lemma augA_single_single {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (i : Fin 5) (s : Dom (spE h r i)) (a : AugIdx Dom h r i) (b : AugIdx Dom h r (i + 1)) :
    augA h r d₀ T i (Pi.single s 1) (Pi.single a 1) b = augEntry h r d₀ T i s a b := by
  simp [augA_single, Pi.single_apply]

private def shiftedHubLeg {Dom : RP2Edge → Type} (h : Fin 6) (r : Fin 5)
    (s : ∀ i : Fin 5, Dom (spE h r i)) : LegAssign Dom (rp2Inc h) :=
  fun l =>
    if h0 : l.val = spE h r 0 then h0 ▸ s 0
    else if h1 : l.val = spE h r 1 then h1 ▸ s 1
    else if h2 : l.val = spE h r 2 then h2 ▸ s 2
    else if h3 : l.val = spE h r 3 then h3 ▸ s 3
    else
      have h4 : l.val = spE h r 4 := by
        rcases (chordWheel_geom h r).2.2.2.2.2.2.2.2.2.2.1 l.val l.2 with ⟨i, hi⟩
        fin_cases i
        · exact (h0 hi).elim
        · exact (h1 hi).elim
        · exact (h2 hi).elim
        · exact (h3 hi).elim
        · exact hi
      h4 ▸ s 4

private lemma shiftedHubLeg_spoke {Dom : RP2Edge → Type} (h : Fin 6) (r : Fin 5)
    (s : ∀ i : Fin 5, Dom (spE h r i)) (i : Fin 5) :
    shiftedHubLeg h r s ⟨spE h r i, (chordWheel_geom h r).2.2.2.2.2.2.2.2.2.1 i⟩ = s i := by
  have hNe : ∀ a b : Fin 5, a ≠ b → spE h r a ≠ spE h r b :=
    fun a b hab hEq => hab ((chordWheel_geom h r).2.2.1 a b hEq)
  fin_cases i
  · change shiftedHubLeg h r s ⟨spE h r 0, _⟩ = s 0; simp [shiftedHubLeg]
  · change shiftedHubLeg h r s ⟨spE h r 1, _⟩ = s 1; simp [shiftedHubLeg, hNe 1 0 (by decide)]
  · change shiftedHubLeg h r s ⟨spE h r 2, _⟩ = s 2
    simp [shiftedHubLeg, hNe 2 0 (by decide), hNe 2 1 (by decide)]
  · change shiftedHubLeg h r s ⟨spE h r 3, _⟩ = s 3
    simp [shiftedHubLeg, hNe 3 0 (by decide), hNe 3 1 (by decide), hNe 3 2 (by decide)]
  · change shiftedHubLeg h r s ⟨spE h r 4, _⟩ = s 4
    simp [shiftedHubLeg, hNe 4 0 (by decide), hNe 4 1 (by decide), hNe 4 2 (by decide), hNe 4 3 (by decide)]

/-- Hub tensor `augH h r T` on the 5 shifted spoke spaces. -/
noncomputable def augH {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)] (h : Fin 6) (r : Fin 5)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    HubTensor K (fun i : Fin 5 => Dom (spE h r i) → K) where
  toFun φ := ∑ s : (∀ i : Fin 5, Dom (spE h r i)),
    T h (shiftedHubLeg h r s) * ∏ i : Fin 5, φ i (Pi.single (s i) 1)
  map_update_add' φ i ψ₁ ψ₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_add]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hR : ∀ ψ : Module.Dual K (Dom (spE h r i) → K),
        ∏ j ∈ Finset.univ.erase i, (Function.update φ i ψ j) (Pi.single (s j) 1) =
        ∏ j ∈ Finset.univ.erase i, φ j (Pi.single (s j) 1) := fun ψ =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, Function.update_self, hR, hR, hR,
      LinearMap.add_apply, add_mul]
  map_update_smul' φ i c ψ := by
    rw [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hR : ∀ α : Module.Dual K (Dom (spE h r i) → K),
        ∏ j ∈ Finset.univ.erase i, (Function.update φ i α j) (Pi.single (s j) 1) =
        ∏ j ∈ Finset.univ.erase i, φ j (Pi.single (s j) 1) := fun α =>
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [Function.update_self, Function.update_self, hR, hR, LinearMap.smul_apply, smul_eq_mul]
    simp only [RingHom.id_apply]; ring

private lemma rimMonodromy_augA_single {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e) (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (s : ∀ i : Fin 5, Dom (spE h r i)) (a0 : AugIdx Dom h r 0) :
    rimMonodromy (augA h r d₀ T) (fun i => Pi.single (s i) 1) (Pi.single a0 1) a0 =
      ∑ a4 : AugIdx Dom h r 4,
        (∑ a3 : AugIdx Dom h r 3,
          (∑ a2 : AugIdx Dom h r 2,
            (∑ a1 : AugIdx Dom h r 1,
              augEntry h r d₀ T 0 (s 0) a0 a1 * augEntry h r d₀ T 1 (s 1) a1 a2) *
            augEntry h r d₀ T 2 (s 2) a2 a3) *
          augEntry h r d₀ T 3 (s 3) a3 a4) *
        augEntry h r d₀ T 4 (s 4) a4 a0 := by
  unfold rimMonodromy
  change augA h r d₀ T 4 (Pi.single (s 4) 1)
    (augA h r d₀ T 3 (Pi.single (s 3) 1)
      (augA h r d₀ T 2 (Pi.single (s 2) 1)
        (augA h r d₀ T 1 (Pi.single (s 1) 1)
          (augA h r d₀ T 0 (Pi.single (s 0) 1) (Pi.single a0 1))))) a0 = _
  rw [augA_single h r d₀ T 4 (s 4) _ a0]
  refine Finset.sum_congr rfl fun a4 _ => congrArg (· * _) ?_
  rw [augA_single h r d₀ T 3 (s 3) _ a4]
  refine Finset.sum_congr rfl fun a3 _ => congrArg (· * _) ?_
  rw [augA_single h r d₀ T 2 (s 2) _ a3]
  refine Finset.sum_congr rfl fun a2 _ => congrArg (· * _) ?_
  rw [augA_single h r d₀ T 1 (s 1) _ a2]
  refine Finset.sum_congr rfl fun a1 _ => congrArg (· * _) ?_
  exact augA_single_single h r d₀ T 0 (s 0) a0 a1

/-- Universal global edge assignment for `chordWheelLive h r`. -/
private def wheelGlobalAssign {Dom : RP2Edge → Type} (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e)
    (s : ∀ k : Fin 5, Dom (spE h r k)) (u : ∀ k : Fin 5, Dom (rmE h r k))
    (w1 : Dom (chE h r 3)) (w2 : Dom (chE h r 4)) (e : RP2Edge) : Dom e :=
  if h0 : e = spE h r 0 then h0 ▸ s 0 else if h1 : e = spE h r 1 then h1 ▸ s 1
  else if h2 : e = spE h r 2 then h2 ▸ s 2 else if h3 : e = spE h r 3 then h3 ▸ s 3
  else if h4 : e = spE h r 4 then h4 ▸ s 4 else if r0 : e = rmE h r 0 then r0 ▸ u 0
  else if r1 : e = rmE h r 1 then r1 ▸ u 1 else if r2 : e = rmE h r 2 then r2 ▸ u 2
  else if r3 : e = rmE h r 3 then r3 ▸ u 3 else if r4 : e = rmE h r 4 then r4 ▸ u 4
  else if c1 : e = chE h r 3 then c1 ▸ w1 else if c2 : e = chE h r 4 then c2 ▸ w2 else d₀ e

private lemma wheelGlobalAssign_eval {Dom : RP2Edge → Type} (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e)
    (s : ∀ k : Fin 5, Dom (spE h r k)) (u : ∀ k : Fin 5, Dom (rmE h r k))
    (w1 : Dom (chE h r 3)) (w2 : Dom (chE h r 4)) :
    (∀ k, wheelGlobalAssign h r d₀ s u w1 w2 (spE h r k) = s k) ∧
    (∀ k, wheelGlobalAssign h r d₀ s u w1 w2 (rmE h r k) = u k) ∧
    wheelGlobalAssign h r d₀ s u w1 w2 (chE h r 3) = w1 ∧
    wheelGlobalAssign h r d₀ s u w1 w2 (chE h r 4) = w2 := by
  have hG := chordWheel_geom h r
  have hNeS : ∀ a b : Fin 5, a ≠ b → spE h r a ≠ spE h r b := fun a b hab hE => hab (hG.2.2.1 a b hE)
  have hNeR : ∀ a b : Fin 5, a ≠ b → rmE h r a ≠ rmE h r b := fun a b hab hE => hab (hG.2.2.2.1 a b hE)
  have hRS : ∀ a b, rmE h r a ≠ spE h r b := fun a b => (hG.2.2.2.2.2.1 b a).symm
  have hCS : ∀ a b, chE h r a ≠ spE h r b := fun a b => (hG.2.2.2.2.2.2.1 b a).symm
  have hCR : ∀ a b, chE h r a ≠ rmE h r b := fun a b => (hG.2.2.2.2.2.2.2.1 b a).symm
  have hNeC : chE h r 4 ≠ chE h r 3 := fun hE => (by decide : (4 : Fin 5) ≠ 3) (hG.2.2.2.2.1 4 3 hE)
  refine ⟨fun k => ?_, fun k => ?_, by simp [wheelGlobalAssign, hCS, hCR],
    by simp [wheelGlobalAssign, hCS, hCR, hNeC]⟩
  · fin_cases k <;> simp [wheelGlobalAssign, hNeS]
  · fin_cases k <;> simp [wheelGlobalAssign, hRS, hNeR]

/-- Closed trace of the chord-bundled 5-cycle equals the exact 12-wire `ℝP²` full contraction. -/
private lemma evalHub_augH_rimFunc {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e)
    (hSing : ∀ e ∈ chordWheelDel h r, ∀ a : Dom e, a = d₀ e)
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) :
    evalHub (augH h r T) (rimFunc (augA h r d₀ T)) = evalFullTNK rp2Inc T ∅ emptyLegAssign := by
  rw [evalHub_eq_withBasis' (fun i => Pi.basisFun K (Dom (spE h r i)))]
  unfold evalHubWithBasis
  have hHVal : ∀ s : (∀ i : Fin 5, Dom (spE h r i)),
      augH h r T (fun i => (Pi.basisFun K (Dom (spE h r i))).coord (s i)) =
        T h (shiftedHubLeg h r s) := by
    intro s
    change (∑ s' : (∀ i : Fin 5, Dom (spE h r i)),
      T h (shiftedHubLeg h r s') *
        ∏ i : Fin 5, (Pi.basisFun K (Dom (spE h r i))).coord (s i) (Pi.single (s' i) 1)) = _
    rw [Finset.sum_eq_single s]
    · simp [Pi.basisFun_repr]
    · intro s' _ hNe
      have hEx : ∃ i, s' i ≠ s i := by by_contra hA; push Not at hA; exact hNe (funext hA)
      rcases hEx with ⟨i, hi⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      simp [Pi.basisFun_repr, Ne.symm hi]
    · intro hN; exact (hN (Finset.mem_univ s)).elim
  simp_rw [hHVal]
  have hTr : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : (α → K) →ₗ[K] (α → K)),
      LinearMap.trace K (α → K) f = ∑ a : α, f (Pi.single a 1) a := fun f => by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K _) f]; simp [Matrix.trace]
  -- Evaluate `rimFunc (augA h r d₀ T)` on basis tuple `s`, collapsing the 2 spectator Kronecker deltas.
  let RimDom := Dom (rmE h r 0) × Dom (rmE h r 1) × Dom (rmE h r 2) ×
    Dom (rmE h r 3) × Dom (rmE h r 4) × Dom (chE h r 3) × Dom (chE h r 4)
  have hRimVal : ∀ s : (∀ i : Fin 5, Dom (spE h r i)),
      rimFunc (augA h r d₀ T) (fun i => Pi.basisFun K (Dom (spE h r i)) (s i)) =
        ∑ p : RimDom,
          T (rimV h r 0) (chordRimLeg h r d₀ 0 (s 0) p.1 p.2.1 p.2.2.2.2.2.1 (d₀ _)) *
          T (rimV h r 1) (chordRimLeg h r d₀ 1 (s 1) p.2.1 p.2.2.1 (d₀ _) p.2.2.2.2.2.2) *
          T (rimV h r 2) (chordRimLeg h r d₀ 2 (s 2) p.2.2.1 p.2.2.2.1 (d₀ _) (d₀ _)) *
          T (rimV h r 3) (chordRimLeg h r d₀ 3 (s 3) p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 (d₀ _)) *
          T (rimV h r 4) (chordRimLeg h r d₀ 4 (s 4) p.2.2.2.2.1 p.1 (d₀ _) p.2.2.2.2.2.2) := by
    intro s
    have hArg : (fun i : Fin 5 => Pi.basisFun K (Dom (spE h r i)) (s i)) =
        fun i => Pi.single (s i) (1 : K) := funext fun i => Pi.basisFun_apply K _ _
    rw [hArg]
    change LinearMap.trace K (AugIdx Dom h r 0 → K)
      (rimMonodromy (augA h r d₀ T) (fun i => Pi.single (s i) 1)) = _
    rw [hTr]
    simp_rw [rimMonodromy_augA_single h r d₀ T s]
    -- Collapse `w₂'` (from `augEntry 0`) and `w₁'` (from `augEntry 4`) before expanding sums!
    simp only [Fintype.sum_prod_type, augEntry, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.sum_mul]
    let eOrd : RimDom ≃ (Dom (rmE h r 0) × Dom (chE h r 3) × Dom (chE h r 4) ×
        Dom (rmE h r 4) × Dom (rmE h r 3) × Dom (rmE h r 2) × Dom (rmE h r 1)) :=
      { toFun := fun ⟨u0, u1, u2, u3, u4, w1, w2⟩ => (u0, w1, w2, u4, u3, u2, u1)
        invFun := fun ⟨u0, w1, w2, u4, u3, u2, u1⟩ => (u0, u1, u2, u3, u4, w1, w2)
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    conv_rhs => rw [← Equiv.sum_comp eOrd.symm]
    simp only [Fintype.sum_prod_type, eOrd, Equiv.coe_fn_symm_mk]
  simp_rw [hRimVal, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  have hCov : ∀ e : RP2Edge, e ∈ (Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅ := fun e =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩
  have hG := chordWheel_geom h r
  let mkU (u0 : Dom (rmE h r 0)) (u1 : Dom (rmE h r 1)) (u2 : Dom (rmE h r 2))
      (u3 : Dom (rmE h r 3)) (u4 : Dom (rmE h r 4)) : ∀ k : Fin 5, Dom (rmE h r k)
    | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4
  let eFull : ((∀ i : Fin 5, Dom (spE h r i)) × RimDom) ≃
      LegAssign Dom ((Finset.univ : Finset (Fin 6)).biUnion rp2Inc \ ∅) :=
    { toFun := fun ⟨s, u0, u1, u2, u3, u4, w1, w2⟩ l =>
        wheelGlobalAssign h r d₀ s (mkU u0 u1 u2 u3 u4) w1 w2 l.val
      invFun := fun w =>
        (fun i => w ⟨spE h r i, hCov _⟩, w ⟨rmE h r 0, hCov _⟩, w ⟨rmE h r 1, hCov _⟩,
         w ⟨rmE h r 2, hCov _⟩, w ⟨rmE h r 3, hCov _⟩, w ⟨rmE h r 4, hCov _⟩,
         w ⟨chE h r 3, hCov _⟩, w ⟨chE h r 4, hCov _⟩)
      left_inv := fun ⟨s, u0, u1, u2, u3, u4, w1, w2⟩ => by
        have hEv := wheelGlobalAssign_eval h r d₀ s (mkU u0 u1 u2 u3 u4) w1 w2
        refine Prod.ext (funext hEv.1) ?_
        simp only [hEv.2.1, hEv.2.2.1, hEv.2.2.2, mkU]
      right_inv := fun w => funext fun ⟨e, he⟩ => by
        dsimp only
        have hEv := wheelGlobalAssign_eval h r d₀ (fun i => w ⟨spE h r i, hCov _⟩)
          (mkU (w ⟨rmE h r 0, hCov _⟩) (w ⟨rmE h r 1, hCov _⟩) (w ⟨rmE h r 2, hCov _⟩)
            (w ⟨rmE h r 3, hCov _⟩) (w ⟨rmE h r 4, hCov _⟩))
          (w ⟨chE h r 3, hCov _⟩) (w ⟨chE h r 4, hCov _⟩)
        rcases hG.2.2.2.2.2.2.2.2.1 e with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hEv.1 i
        · rw [hEv.2.1 i]; fin_cases i <;> rfl
        · have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · exact (hSing _ (by simp [chordWheelDel]) _).trans (hSing _ (by simp [chordWheelDel]) _).symm
          · exact (hSing _ (by simp [chordWheelDel]) _).trans (hSing _ (by simp [chordWheelDel]) _).symm
          · exact (hSing _ (by simp [chordWheelDel]) _).trans (hSing _ (by simp [chordWheelDel]) _).symm
          · exact hEv.2.2.1
          · exact hEv.2.2.2 }
  unfold evalFullTNK evalSubTNK
  rw [← Equiv.sum_comp eFull]
  refine Finset.sum_congr rfl fun ⟨s, u0, u1, u2, u3, u4, w1, w2⟩ _ => ?_
  have hExV : ∀ v : Fin 6, v ≠ h → ∃ i : Fin 5, rimV h r i = v := fun v hv =>
    (by decide : ∀ a r0 b : Fin 6, b ≠ a → ∃ i : Fin 5, rimV a ⟨r0.val % 5, Nat.mod_lt _ (by decide)⟩ i = b)
      h ⟨r.val, by omega⟩ v hv |>.imp fun i hi => by
        simpa [Nat.mod_eq_of_lt r.isLt] using hi
  let eV : Option (Fin 5) ≃ (Finset.univ : Finset (Fin 6)) :=
    { toFun := fun o => match o with
        | none => ⟨h, Finset.mem_univ h⟩
        | some i => ⟨rimV h r i, Finset.mem_univ _⟩
      invFun := fun v => if hv : v.val = h then none else some (Classical.choose (hExV v.val hv))
      left_inv := fun o => by
        cases o with
        | none => simp
        | some i =>
          simp only [hG.1 i, ↓reduceDIte]; congr 1
          exact hG.2.1 _ i (Classical.choose_spec (hExV (rimV h r i) (hG.1 i)))
      right_inv := fun ⟨v, _⟩ => by
        by_cases hv : v = h
        · subst hv; simp
        · simp only [hv, ↓reduceDIte]; exact Subtype.ext (Classical.choose_spec (hExV v hv)) }
  rw [← Equiv.prod_comp eV, Fintype.prod_option, Fin.prod_univ_five]
  have hInv := eFull.left_inv (s, u0, u1, u2, u3, u4, w1, w2)
  have hS : ∀ i, eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨spE h r i, hCov _⟩ = s i :=
    fun i => congrFun (congrArg Prod.fst hInv) i
  have hU0 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨rmE h r 0, hCov _⟩ = u0 := congrArg (fun p => p.2.1) hInv
  have hU1 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨rmE h r 1, hCov _⟩ = u1 := congrArg (fun p => p.2.2.1) hInv
  have hU2 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨rmE h r 2, hCov _⟩ = u2 := congrArg (fun p => p.2.2.2.1) hInv
  have hU3 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨rmE h r 3, hCov _⟩ = u3 := congrArg (fun p => p.2.2.2.2.1) hInv
  have hU4 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨rmE h r 4, hCov _⟩ = u4 := congrArg (fun p => p.2.2.2.2.2.1) hInv
  have hW1 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨chE h r 3, hCov _⟩ = w1 := congrArg (fun p => p.2.2.2.2.2.2.1) hInv
  have hW2 : eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨chE h r 4, hCov _⟩ = w2 := congrArg (fun p => p.2.2.2.2.2.2.2) hInv
  have hHub : shiftedHubLeg h r s = fun l : rp2Inc h =>
      eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨l.val, hCov l.val⟩ := by
    funext ⟨e, he⟩; rcases hG.2.2.2.2.2.2.2.2.2.2.1 e he with ⟨i, hi⟩; subst hi
    rw [shiftedHubLeg_spoke, hS i]
  have hSite0 : chordRimLeg h r d₀ 0 (s 0) u0 u1 w1 (d₀ _) =
      fun l : rp2Inc (rimV h r 0) => eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨l.val, hCov l.val⟩ :=
    (chordRimLeg_eq_of_vals h r d₀ hSing 0 _ w1 (d₀ _) (fun _ => hW1)
      (fun hM => (chord_not_inc h r 0 4 (Or.inr ⟨rfl, Or.inl rfl⟩) hM).elim) (s 0) u0 u1
      (fun _ => hS 0) (fun _ => hU0) (fun _ => hU1)).symm
  have hSite1 : chordRimLeg h r d₀ 1 (s 1) u1 u2 (d₀ _) w2 =
      fun l : rp2Inc (rimV h r 1) => eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨l.val, hCov l.val⟩ :=
    (chordRimLeg_eq_of_vals h r d₀ hSing 1 _ (d₀ _) w2
      (fun hM => (chord_not_inc h r 1 3 (Or.inl ⟨rfl, Or.inl rfl⟩) hM).elim) (fun _ => hW2) (s 1) u1 u2
      (fun _ => hS 1) (fun _ => hU1) (fun _ => hU2)).symm
  have hSite2 : chordRimLeg h r d₀ 2 (s 2) u2 u3 (d₀ _) (d₀ _) =
      fun l : rp2Inc (rimV h r 2) => eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨l.val, hCov l.val⟩ :=
    (chordRimLeg_eq_of_vals h r d₀ hSing 2 _ (d₀ _) (d₀ _)
      (fun hM => (chord_not_inc h r 2 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim)
      (fun hM => (chord_not_inc h r 2 4 (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim) (s 2) u2 u3
      (fun _ => hS 2) (fun _ => hU2) (fun _ => hU3)).symm
  have hSite3 : chordRimLeg h r d₀ 3 (s 3) u3 u4 w1 (d₀ _) =
      fun l : rp2Inc (rimV h r 3) => eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨l.val, hCov l.val⟩ :=
    (chordRimLeg_eq_of_vals h r d₀ hSing 3 _ w1 (d₀ _) (fun _ => hW1)
      (fun hM => (chord_not_inc h r 3 4 (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim) (s 3) u3 u4
      (fun _ => hS 3) (fun _ => hU3) (fun _ => hU4)).symm
  have hSite4 : chordRimLeg h r d₀ 4 (s 4) u4 u0 (d₀ _) w2 =
      fun l : rp2Inc (rimV h r 4) => eFull (s, u0, u1, u2, u3, u4, w1, w2) ⟨l.val, hCov l.val⟩ :=
    (chordRimLeg_eq_of_vals h r d₀ hSing 4 _ (d₀ _) w2
      (fun hM => (chord_not_inc h r 4 3 (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim) (fun _ => hW2) (s 4) u4 u0
      (fun _ => hS 4) (fun _ => hU4) (fun _ => hU0)).symm
  simp only [Finset.notMem_empty, ↓reduceDIte, eV, Equiv.coe_fn_mk]
  rw [← hHub, ← hSite0, ← hSite1, ← hSite2, ← hSite3, ← hSite4]

/-! ### Helper for Boundary / Internal Classification on `rp2Faces` -/

lemma mem_rp2Bnd_bool (F : Finset (Fin 6)) (e : RP2Edge) :
    e ∈ boundaryLegs rp2Inc F ↔
      ((decide (e.val.1 ∈ F) && !decide (e.val.2 ∈ F)) ||
       (!decide (e.val.1 ∈ F) && decide (e.val.2 ∈ F))) = true := by
  simp only [boundaryLegs, rp2Inc, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨u, hu, h1 | h2⟩, ⟨w, hw, h3 | h4⟩⟩
    · exact (hw (h3 ▸ h1 ▸ hu)).elim
    · exact Or.inl ⟨h1 ▸ hu, h4 ▸ hw⟩
    · exact Or.inr ⟨h3 ▸ hw, h2 ▸ hu⟩
    · exact (hw (h4 ▸ h2 ▸ hu)).elim
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨⟨e.val.1, h1, Or.inl rfl⟩, ⟨e.val.2, h2, Or.inr rfl⟩⟩
    · exact ⟨⟨e.val.2, h2, Or.inr rfl⟩, ⟨e.val.1, h1, Or.inl rfl⟩⟩

lemma mem_rp2Int_bool' (F : Finset (Fin 6)) (e : RP2Edge) :
    e ∈ F.biUnion rp2Inc \ boundaryLegs rp2Inc F ↔
      (decide (e.val.1 ∈ F) && decide (e.val.2 ∈ F)) = true := by
  rw [Finset.mem_sdiff, Finset.mem_biUnion, mem_rp2Bnd_bool]
  simp only [rp2Inc, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨u, hu, rfl | rfl⟩, hN⟩
    · refine ⟨hu, by by_contra h2; exact hN (Or.inl ⟨hu, h2⟩)⟩
    · refine ⟨by by_contra h1; exact hN (Or.inr ⟨h1, hu⟩), hu⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨e.val.1, h1, Or.inl rfl⟩, by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> contradiction⟩


lemma evalSubTNK_triple {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (F : Finset (Fin 6)) (v₀ v₁ v₂ : Fin 6) (hF : F = {v₀, v₁, v₂})
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (x : LegAssign Dom (boundaryLegs rp2Inc F)) :
    evalSubTNK rp2Inc T F (boundaryLegs rp2Inc F) x =
      ∑ w : LegAssign Dom (F.biUnion rp2Inc \ boundaryLegs rp2Inc F),
        let f (v : Fin 6) (hv : v ∈ F) : LegAssign Dom (rp2Inc v) :=
          fun l => if hO : l.val ∈ boundaryLegs rp2Inc F then x ⟨l.val, hO⟩
            else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, l.2⟩, hO⟩⟩
        T v₀ (f v₀ (by rw [hF]; simp)) * T v₁ (f v₁ (by rw [hF]; simp)) * T v₂ (f v₂ (by rw [hF]; simp)) := by
  unfold evalSubTNK; refine Finset.sum_congr rfl fun w _ => ?_
  let eF : Fin 3 ≃ F :=
    { toFun := fun k => match k with
        | 0 => ⟨v₀, by rw [hF]; simp⟩ | 1 => ⟨v₁, by rw [hF]; simp⟩ | 2 => ⟨v₂, by rw [hF]; simp⟩
      invFun := fun v => if v.val = v₀ then 0 else if v.val = v₁ then 1 else 2
      left_inv := fun k => by fin_cases k <;> simp [h01.symm, h02.symm, h12.symm]
      right_inv := fun ⟨v, hv⟩ => by
        rw [hF] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [h01.symm, h02.symm, h12.symm] }
  rw [← Equiv.prod_comp eF, Fin.prod_univ_three]; rfl

/-- Generic 2-edge interior equivalence for faces whose non-deleted internal edges are `{e₁, e₂}`. -/
def twoIntEquiv {Dom : RP2Edge → Type} (d₀ : ∀ e, Dom e) {S del : Finset RP2Edge}
    (hSing : ∀ e ∈ del, ∀ a : Dom e, a = d₀ e)
    (e₁ e₂ : RP2Edge) (hNe : e₁ ≠ e₂) (h1 : e₁ ∈ S) (h2 : e₂ ∈ S)
    (hAll : ∀ e ∈ S, e = e₁ ∨ e = e₂ ∨ e ∈ del) :
    (Dom e₁ × Dom e₂) ≃ LegAssign Dom S :=
  { toFun := fun ⟨a, b⟩ l =>
      if h : l.val = e₁ then h ▸ a else if h' : l.val = e₂ then h' ▸ b else d₀ l.val
    invFun := fun w => (w ⟨e₁, h1⟩, w ⟨e₂, h2⟩)
    left_inv := fun ⟨_, _⟩ => by ext <;> simp [hNe.symm]
    right_inv := fun w => funext fun ⟨e, he⟩ => by
      by_cases ha : e = e₁; · subst ha; simp
      simp only [ha, ↓reduceDIte]
      by_cases hb : e = e₂; · subst hb; simp
      simp only [hb, ↓reduceDIte]
      rcases hAll e he with c | c | c
      · exact (ha c).elim
      · exact (hb c).elim
      · exact (hSing e c _).symm }

/-- Generic 3-edge interior equivalence for faces whose non-deleted internal edges are `{e₁, e₂, e₃}`. -/
private def threeIntEquiv {Dom : RP2Edge → Type} (d₀ : ∀ e, Dom e) {S del : Finset RP2Edge}
    (hSing : ∀ e ∈ del, ∀ a : Dom e, a = d₀ e)
    (e₁ e₂ e₃ : RP2Edge) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (h1 : e₁ ∈ S) (h2 : e₂ ∈ S) (h3 : e₃ ∈ S)
    (hAll : ∀ e ∈ S, e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e ∈ del) :
    (Dom e₁ × Dom e₂ × Dom e₃) ≃ LegAssign Dom S :=
  { toFun := fun ⟨a, b, c⟩ l =>
      if h : l.val = e₁ then h ▸ a else if h' : l.val = e₂ then h' ▸ b
      else if h'' : l.val = e₃ then h'' ▸ c else d₀ l.val
    invFun := fun w => (w ⟨e₁, h1⟩, w ⟨e₂, h2⟩, w ⟨e₃, h3⟩)
    left_inv := fun ⟨_, _, _⟩ => by simp [h12.symm, h13.symm, h23.symm]
    right_inv := fun w => funext fun ⟨e, he⟩ => by
      by_cases ha : e = e₁; · subst ha; simp
      simp only [ha, ↓reduceDIte]
      by_cases hb : e = e₂; · subst hb; simp
      simp only [hb, ↓reduceDIte]
      by_cases hc : e = e₃; · subst hc; simp
      simp only [hc, ↓reduceDIte]
      rcases hAll e he with d | d | d | d
      · exact (ha d).elim
      · exact (hb d).elim
      · exact (hc d).elim
      · exact (hSing e d _).symm }

/-! ### Top-Level Combinatorial Boundary/Interior Certificates for Chord-Bundled Wheel Faces -/

private lemma chordPath_bnd_012 (h : Fin 6) (r i : Fin 5) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    let F := wheelPathFace h (i + r); let B := boundaryLegs rp2Inc F
    spE h r i ∈ B ∧ spE h r (i + 1) ∈ B ∧ spE h r (i + 2) ∈ B ∧
    rmE h r i ∈ B ∧ rmE h r (i + 3) ∈ B ∧ chE h r 3 ∈ B ∧ chE h r 4 ∈ B ∧
    rmE h r (i + 1) ∈ F.biUnion rp2Inc \ B ∧ rmE h r (i + 2) ∈ F.biUnion rp2Inc \ B ∧
    ∀ e ∈ F.biUnion rp2Inc \ B, e = rmE h r (i + 1) ∨ e = rmE h r (i + 2) ∨ e ∈ chordWheelDel h r := by
  dsimp only; simp only [mem_rp2Bnd_bool, mem_rp2Int_bool']
  refine ⟨by revert h r i hi; decide, by revert h r i hi; decide, by revert h r i hi; decide,
    by revert h r i hi; decide, by revert h r i hi; decide, by revert h r i hi; decide,
    by revert h r i hi; decide, by revert h r i hi; decide, by revert h r i hi; decide,
    fun e he => by revert h r i hi e he; decide⟩

private lemma chordPath_bnd_34 (h : Fin 6) (r : Fin 5) :
    (let F := wheelPathFace h (3 + r); let B := boundaryLegs rp2Inc F
     spE h r 3 ∈ B ∧ spE h r 4 ∈ B ∧ spE h r 0 ∈ B ∧ rmE h r 3 ∈ B ∧ rmE h r 1 ∈ B ∧
     chE h r 4 ∈ B ∧ rmE h r 4 ∈ F.biUnion rp2Inc \ B ∧ chE h r 3 ∈ F.biUnion rp2Inc \ B ∧
     rmE h r 0 ∈ F.biUnion rp2Inc \ B ∧
     ∀ e ∈ F.biUnion rp2Inc \ B, e = rmE h r 4 ∨ e = chE h r 3 ∨ e = rmE h r 0 ∨ e ∈ chordWheelDel h r) ∧
    (let F := wheelPathFace h (4 + r); let B := boundaryLegs rp2Inc F
     spE h r 4 ∈ B ∧ spE h r 0 ∈ B ∧ spE h r 1 ∈ B ∧ rmE h r 4 ∈ B ∧ rmE h r 2 ∈ B ∧
     chE h r 3 ∈ B ∧ rmE h r 0 ∈ F.biUnion rp2Inc \ B ∧ chE h r 4 ∈ F.biUnion rp2Inc \ B ∧
     rmE h r 1 ∈ F.biUnion rp2Inc \ B ∧
     ∀ e ∈ F.biUnion rp2Inc \ B, e = rmE h r 0 ∨ e = chE h r 4 ∨ e = rmE h r 1 ∨ e ∈ chordWheelDel h r) := by
  dsimp only; simp only [mem_rp2Bnd_bool, mem_rp2Int_bool']
  refine ⟨⟨by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    fun e he => by revert h r e he; decide⟩,
   ⟨by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    by revert h r; decide, by revert h r; decide, by revert h r; decide,
    fun e he => by revert h r e he; decide⟩⟩

private lemma chordStar_bnd (h : Fin 6) (r i : Fin 5) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
    let F := wheelStarFace h (i + r); let B := boundaryLegs rp2Inc F
    (∀ k : Fin 5, k ≠ i → k ≠ i + 2 → spE h r k ∈ B) ∧
    rmE h r i ∈ B ∧ rmE h r (i + 1) ∈ B ∧ rmE h r (i + 2) ∈ B ∧ rmE h r (i + 3) ∈ B ∧
    (i = 0 → chE h r 3 ∈ B) ∧ (i = 1 → chE h r 3 ∈ B ∧ chE h r 4 ∈ B) ∧ (i = 2 → chE h r 4 ∈ B) ∧
    spE h r i ∈ F.biUnion rp2Inc \ B ∧ spE h r (i + 2) ∈ F.biUnion rp2Inc \ B ∧
    ∀ e ∈ F.biUnion rp2Inc \ B, e = spE h r i ∨ e = spE h r (i + 2) ∨ e ∈ chordWheelDel h r := by
  dsimp only; simp only [mem_rp2Bnd_bool, mem_rp2Int_bool']
  refine ⟨fun k hk1 hk2 => by revert h r i hi k hk1 hk2; decide,
    by revert h r i hi; decide, by revert h r i hi; decide, by revert h r i hi; decide,
    by revert h r i hi; decide, fun h0 => by revert h r i hi h0; decide,
    fun h1 => ⟨by revert h r i hi h1; decide, by revert h r i hi h1; decide⟩,
    fun h2 => by revert h r i hi h2; decide,
    by revert h r i hi; decide, by revert h r i hi; decide,
    fun e he => by revert h r i hi e he; decide⟩

/-- All 5 consecutive length-3 products of `augA` agree between `T₀` and `T₁` whenever the 5 rim
faces of `rp2Prem` agree. -/
private lemma augA_rimProd3_eq {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e)
    (hSing : ∀ e ∈ chordWheelDel h r, ∀ a : Dom e, a = d₀ e)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    ∀ i x₀ x₁ x₂, wheelRimProd3 (augA h r d₀ T₀) i x₀ x₁ x₂ =
      wheelRimProd3 (augA h r d₀ T₁) i x₀ x₁ x₂ := by
  have hG := chordWheel_geom h r
  have hNeR : ∀ a b : Fin 5, a ≠ b → rmE h r a ≠ rmE h r b := fun a b hab hE => hab (hG.2.2.2.1 a b hE)
  have hCR : ∀ a b, chE h r a ≠ rmE h r b := fun a b => (hG.2.2.2.2.2.2.2.1 b a).symm
  have hRimNe : ∀ a b : Fin 5, a ≠ b → rimV h r a ≠ rimV h r b := fun a b hab hE => hab (hG.2.1 a b hE)
  have hProdBasis : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) (j : Fin 5)
      (sj0 : Dom (spE h r j)) (sj1 : Dom (spE h r (j + 1))) (sj2 : Dom (spE h r (j + 2)))
      (aj : AugIdx Dom h r j) (bj : AugIdx Dom h r (j + 3)),
      wheelRimProd3 (augA h r d₀ T) j (Pi.single sj0 1) (Pi.single sj1 1) (Pi.single sj2 1) (Pi.single aj 1) bj =
      ∑ m1 : AugIdx Dom h r (j + 1), ∑ m2 : AugIdx Dom h r (j + 2),
        augEntry h r d₀ T j sj0 aj m1 *
        augEntry h r d₀ T (j + 1) sj1 m1 ((by abel : (j + 1) + 1 = j + 2).symm ▸ m2) *
        augEntry h r d₀ T (j + 2) sj2 m2 ((by abel : (j + 2) + 1 = j + 3).symm ▸ bj) := by
    intro T j sj0 sj1 sj2 aj bj
    have hCast : ∀ (p q : Fin 5) (hE : p = q) (f : AugIdx Dom h r p → K) (c : AugIdx Dom h r q),
        (eqLinEquiv' (K := K) (U := fun k => AugIdx Dom h r k → K) hE).toLinearMap f c = f (hE.symm ▸ c) := by
      intro p q hE f c; subst hE; rfl
    unfold wheelRimProd3
    simp only [LinearMap.comp_apply, hCast, augA_single, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hProd0 : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) s₀ s₁ s₂ a b,
      wheelRimProd3 (augA h r d₀ T) 0 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      ∑ m1 : AugIdx Dom h r 1, ∑ m2 : AugIdx Dom h r 2,
        augEntry h r d₀ T 0 s₀ a m1 * augEntry h r d₀ T 1 s₁ m1 m2 * augEntry h r d₀ T 2 s₂ m2 b :=
    fun T s₀ s₁ s₂ a b => hProdBasis T 0 s₀ s₁ s₂ a b
  have hProd1 : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) s₀ s₁ s₂ a b,
      wheelRimProd3 (augA h r d₀ T) 1 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      ∑ m1 : AugIdx Dom h r 2, ∑ m2 : AugIdx Dom h r 3,
        augEntry h r d₀ T 1 s₀ a m1 * augEntry h r d₀ T 2 s₁ m1 m2 * augEntry h r d₀ T 3 s₂ m2 b :=
    fun T s₀ s₁ s₂ a b => hProdBasis T 1 s₀ s₁ s₂ a b
  have hProd2 : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) s₀ s₁ s₂ a b,
      wheelRimProd3 (augA h r d₀ T) 2 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      ∑ m1 : AugIdx Dom h r 3, ∑ m2 : AugIdx Dom h r 4,
        augEntry h r d₀ T 2 s₀ a m1 * augEntry h r d₀ T 3 s₁ m1 m2 * augEntry h r d₀ T 4 s₂ m2 b :=
    fun T s₀ s₁ s₂ a b => hProdBasis T 2 s₀ s₁ s₂ a b
  have hProd3 : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) s₀ s₁ s₂ a b,
      wheelRimProd3 (augA h r d₀ T) 3 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      ∑ m1 : AugIdx Dom h r 4, ∑ m2 : AugIdx Dom h r 0,
        augEntry h r d₀ T 3 s₀ a m1 * augEntry h r d₀ T 4 s₁ m1 m2 * augEntry h r d₀ T 0 s₂ m2 b :=
    fun T s₀ s₁ s₂ a b => hProdBasis T 3 s₀ s₁ s₂ a b
  have hProd4 : ∀ (T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)) s₀ s₁ s₂ a b,
      wheelRimProd3 (augA h r d₀ T) 4 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      ∑ m1 : AugIdx Dom h r 0, ∑ m2 : AugIdx Dom h r 1,
        augEntry h r d₀ T 4 s₀ a m1 * augEntry h r d₀ T 0 s₁ m1 m2 * augEntry h r d₀ T 1 s₂ m2 b :=
    fun T s₀ s₁ s₂ a b => hProdBasis T 4 s₀ s₁ s₂ a b
  have hEntry : ∀ (i : Fin 5) (s₀ : Dom (spE h r i)) (s₁ : Dom (spE h r (i + 1)))
      (s₂ : Dom (spE h r (i + 2))) (a : AugIdx Dom h r i) (b : AugIdx Dom h r (i + 3)),
      wheelRimProd3 (augA h r d₀ T₀) i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b =
      wheelRimProd3 (augA h r d₀ T₁) i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b := by
    intro i s₀ s₁ s₂ a b
    let F := wheelPathFace h (i + r)
    let B := boundaryLegs rp2Inc F
    have hFEq : evalSubTNK rp2Inc T₀ F B = evalSubTNK rp2Inc T₁ F B :=
      hPrem (F, B) (Finset.mem_image.mpr ⟨F, hG.2.2.2.2.2.2.2.2.2.2.2.1 i, rfl⟩)
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · -- `i = 0`
      rcases a with ⟨u0, w1, w2⟩
      have hBnd := chordPath_bnd_012 h r 0 (Or.inl rfl)
      have hBnd' : spE h r 0 ∈ B ∧ spE h r 1 ∈ B ∧ spE h r 2 ∈ B ∧ rmE h r 0 ∈ B ∧ rmE h r 3 ∈ B ∧
          chE h r 3 ∈ B ∧ chE h r 4 ∈ B ∧ rmE h r 1 ∈ F.biUnion rp2Inc \ B ∧
          rmE h r 2 ∈ F.biUnion rp2Inc \ B ∧
          ∀ e ∈ F.biUnion rp2Inc \ B, e = rmE h r 1 ∨ e = rmE h r 2 ∨ e ∈ chordWheelDel h r := hBnd
      let sv : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
        if h0 : k = 0 then h0 ▸ s₀ else if h1 : k = 1 then h1 ▸ s₁ else if h2 : k = 2 then h2 ▸ s₂ else d₀ _
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h0 : k = 0 then h0 ▸ u0 else if h3 : k = 3 then h3 ▸ b else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv uv w1 w2 l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv uv w1 w2
      let eInt := twoIntEquiv d₀ hSing (rmE h r 1) (rmE h r 2) (hNeR 1 2 (by decide))
        hBnd'.2.2.2.2.2.2.2.1 hBnd'.2.2.2.2.2.2.2.2.1 hBnd'.2.2.2.2.2.2.2.2.2
      have hNB1 : rmE h r 1 ∉ B := (Finset.mem_sdiff.mp hBnd'.2.2.2.2.2.2.2.1).2
      have hNB2 : rmE h r 2 ∉ B := (Finset.mem_sdiff.mp hBnd'.2.2.2.2.2.2.2.2.1).2
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          wheelRimProd3 (augA h r d₀ T) 0 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1)
          (Pi.single (u0, w1, w2) 1) b = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [hProd0 T s₀ s₁ s₂ (u0, w1, w2) b, evalSubTNK_triple T F (rimV h r 0) (rimV h r 1) (rimV h r 2)
          (show F = _ from wheelPathFace_eq_rimV h r 0)
          (hRimNe 0 1 (by decide)) (hRimNe 0 2 (by decide)) (hRimNe 1 2 (by decide)) xB,
          ← Equiv.sum_comp eInt, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, augEntry, ite_mul, zero_mul]
        refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u2 _ => ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        · congr 1
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 0 _ w1 (d₀ _)
              (fun _ => by simp [B, hBnd'.2.2.2.2.2.1, xB, hxEv.2.2.1])
              (fun hM => (chord_not_inc h r 0 4 (Or.inr ⟨rfl, Or.inl rfl⟩) hM).elim) s₀ u0 u1
              (fun _ => by simp [B, hBnd'.1, xB, hxEv.1, sv])
              (fun _ => by simp [B, hBnd'.2.2.2.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [B, hNB1, eInt, twoIntEquiv])).symm
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 1 _ (d₀ _) w2
              (fun hM => (chord_not_inc h r 1 3 (Or.inl ⟨rfl, Or.inl rfl⟩) hM).elim)
              (fun _ => by simp [B, hBnd'.2.2.2.2.2.2.1, xB, hxEv.2.2.2]) s₁ u1 u2
              (fun _ => by simp [B, hBnd'.2.1, xB, hxEv.1, sv])
              (fun _ => by simp [B, hNB1, eInt, twoIntEquiv])
              (fun _ => by simp [B, hNB2, eInt, twoIntEquiv, hNeR 2 1 (by decide)])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 2 _ (d₀ _) (d₀ _)
            (fun hM => (chord_not_inc h r 2 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim)
            (fun hM => (chord_not_inc h r 2 4 (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim) s₂ u2 b
            (fun _ => by simp [B, hBnd'.2.2.1, xB, hxEv.1, sv])
            (fun _ => by simp [B, hNB2, eInt, twoIntEquiv, hNeR 2 1 (by decide)])
            (fun _ => by simp [B, hBnd'.2.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
    · -- `i = 1`
      rcases a with ⟨u1, w2⟩; rcases b with ⟨u4, w1⟩
      have hBnd : spE h r 1 ∈ B ∧ spE h r 2 ∈ B ∧ spE h r 3 ∈ B ∧ rmE h r 1 ∈ B ∧ rmE h r 4 ∈ B ∧
          chE h r 3 ∈ B ∧ chE h r 4 ∈ B ∧ rmE h r 2 ∈ F.biUnion rp2Inc \ B ∧
          rmE h r 3 ∈ F.biUnion rp2Inc \ B ∧
          ∀ e ∈ F.biUnion rp2Inc \ B, e = rmE h r 2 ∨ e = rmE h r 3 ∨ e ∈ chordWheelDel h r :=
        chordPath_bnd_012 h r 1 (Or.inr (Or.inl rfl))
      let sv : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
        if h1 : k = 1 then h1 ▸ s₀ else if h2 : k = 2 then h2 ▸ s₁ else if h3 : k = 3 then h3 ▸ s₂ else d₀ _
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h1 : k = 1 then h1 ▸ u1 else if h4 : k = 4 then h4 ▸ u4 else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv uv w1 w2 l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv uv w1 w2
      let eInt := twoIntEquiv d₀ hSing (rmE h r 2) (rmE h r 3) (hNeR 2 3 (by decide))
        hBnd.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2
      have hNB2 : rmE h r 2 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.1).2
      have hNB3 : rmE h r 3 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.2.1).2
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          wheelRimProd3 (augA h r d₀ T) 1 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1)
          (Pi.single (u1, w2) 1) (u4, w1) = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [hProd1 T s₀ s₁ s₂ (u1, w2) (u4, w1), evalSubTNK_triple T F (rimV h r 1) (rimV h r 2) (rimV h r 3)
          (show F = _ from wheelPathFace_eq_rimV h r 1)
          (hRimNe 1 2 (by decide)) (hRimNe 1 3 (by decide)) (hRimNe 2 3 (by decide)) xB,
          ← Equiv.sum_comp eInt, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u3 _ => ?_
        dsimp only [augEntry]; congr 1
        · congr 1
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 1 _ (d₀ _) w2
              (fun hM => (chord_not_inc h r 1 3 (Or.inl ⟨rfl, Or.inl rfl⟩) hM).elim)
              (fun _ => by simp [F, B, hBnd.2.2.2.2.2.2.1, xB, hxEv.2.2.2]) s₀ u1 u2
              (fun _ => by simp [F, B, hBnd.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hBnd.2.2.2.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [F, B, hNB2, eInt, twoIntEquiv])).symm
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 2 _ (d₀ _) (d₀ _)
              (fun hM => (chord_not_inc h r 2 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim)
              (fun hM => (chord_not_inc h r 2 4 (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim) s₁ u2 u3
              (fun _ => by simp [F, B, hBnd.2.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hNB2, eInt, twoIntEquiv])
              (fun _ => by simp [F, B, hNB3, eInt, twoIntEquiv, hNeR 3 2 (by decide)])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 3 _ w1 (d₀ _)
            (fun _ => by simp [F, B, hBnd.2.2.2.2.2.1, xB, hxEv.2.2.1])
            (fun hM => (chord_not_inc h r 3 4 (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim) s₂ u3 u4
            (fun _ => by simp [F, B, hBnd.2.2.1, xB, hxEv.1, sv])
            (fun _ => by simp [F, B, hNB3, eInt, twoIntEquiv, hNeR 3 2 (by decide)])
            (fun _ => by simp [F, B, hBnd.2.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
    · -- `i = 2`
      rcases b with ⟨u0, w1, w2⟩
      have hBnd : spE h r 2 ∈ B ∧ spE h r 3 ∈ B ∧ spE h r 4 ∈ B ∧ rmE h r 2 ∈ B ∧ rmE h r 0 ∈ B ∧
          chE h r 3 ∈ B ∧ chE h r 4 ∈ B ∧ rmE h r 3 ∈ F.biUnion rp2Inc \ B ∧
          rmE h r 4 ∈ F.biUnion rp2Inc \ B ∧
          ∀ e ∈ F.biUnion rp2Inc \ B, e = rmE h r 3 ∨ e = rmE h r 4 ∨ e ∈ chordWheelDel h r :=
        chordPath_bnd_012 h r 2 (Or.inr (Or.inr rfl))
      let sv : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
        if h2 : k = 2 then h2 ▸ s₀ else if h3 : k = 3 then h3 ▸ s₁ else if h4 : k = 4 then h4 ▸ s₂ else d₀ _
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h2 : k = 2 then h2 ▸ a else if h0 : k = 0 then h0 ▸ u0 else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv uv w1 w2 l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv uv w1 w2
      let eInt := twoIntEquiv d₀ hSing (rmE h r 3) (rmE h r 4) (hNeR 3 4 (by decide))
        hBnd.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2
      have hNB3 : rmE h r 3 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.1).2
      have hNB4 : rmE h r 4 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.2.1).2
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          wheelRimProd3 (augA h r d₀ T) 2 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1)
          (Pi.single a 1) (u0, w1, w2) = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [hProd2 T s₀ s₁ s₂ a (u0, w1, w2), evalSubTNK_triple T F (rimV h r 2) (rimV h r 3) (rimV h r 4)
          (show F = _ from wheelPathFace_eq_rimV h r 2)
          (hRimNe 2 3 (by decide)) (hRimNe 2 4 (by decide)) (hRimNe 3 4 (by decide)) xB,
          ← Equiv.sum_comp eInt, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, augEntry, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun u3 _ => Finset.sum_congr rfl fun u4 _ => ?_
        congr 1
        · congr 1
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 2 _ (d₀ _) (d₀ _)
              (fun hM => (chord_not_inc h r 2 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim)
              (fun hM => (chord_not_inc h r 2 4 (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim) s₀ a u3
              (fun _ => by simp [F, B, hBnd.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hBnd.2.2.2.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [F, B, hNB3, eInt, twoIntEquiv])).symm
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 3 _ w1 (d₀ _)
              (fun _ => by simp [F, B, hBnd.2.2.2.2.2.1, xB, hxEv.2.2.1])
              (fun hM => (chord_not_inc h r 3 4 (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim) s₁ u3 u4
              (fun _ => by simp [F, B, hBnd.2.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hNB3, eInt, twoIntEquiv])
              (fun _ => by simp [F, B, hNB4, eInt, twoIntEquiv, hNeR 4 3 (by decide)])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 4 _ (d₀ _) w2
            (fun hM => (chord_not_inc h r 4 3 (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim)
            (fun _ => by simp [F, B, hBnd.2.2.2.2.2.2.1, xB, hxEv.2.2.2]) s₂ u4 u0
            (fun _ => by simp [F, B, hBnd.2.2.1, xB, hxEv.1, sv])
            (fun _ => by simp [F, B, hNB4, eInt, twoIntEquiv, hNeR 4 3 (by decide)])
            (fun _ => by simp [F, B, hBnd.2.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
    · -- `i = 3` (chord `chE 3` summed internally!)
      rcases b with ⟨u1, w2⟩
      have hBnd := (chordPath_bnd_34 h r).1
      let sv : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
        if h3 : k = 3 then h3 ▸ s₀ else if h4 : k = 4 then h4 ▸ s₁ else if h0 : k = 0 then h0 ▸ s₂ else d₀ _
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h3 : k = 3 then h3 ▸ a else if h1 : k = 1 then h1 ▸ u1 else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv uv (d₀ _) w2 l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv uv (d₀ _) w2
      let eInt := threeIntEquiv d₀ hSing (rmE h r 4) (chE h r 3) (rmE h r 0)
        (hCR 3 4).symm (hNeR 4 0 (by decide)) (hCR 3 0)
        hBnd.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2
      have hNB4 : rmE h r 4 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.1).2
      have hNBC : chE h r 3 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.1).2
      have hNB0 : rmE h r 0 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.2.1).2
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          wheelRimProd3 (augA h r d₀ T) 3 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1)
          (Pi.single a 1) (u1, w2) = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [hProd3 T s₀ s₁ s₂ a (u1, w2), evalSubTNK_triple T F (rimV h r 3) (rimV h r 4) (rimV h r 0)
          (show F = _ from wheelPathFace_eq_rimV h r 3)
          (hRimNe 3 4 (by decide)) (hRimNe 3 0 (by decide)) (hRimNe 4 0 (by decide)) xB,
          ← Equiv.sum_comp eInt, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, augEntry, mul_ite, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun u4 _ => Finset.sum_congr rfl fun w1 _ => Finset.sum_congr rfl fun u0 _ => ?_
        congr 1
        · congr 1
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 3 _ w1 (d₀ _)
              (fun _ => by simp [F, B, hNBC, eInt, threeIntEquiv, hCR 3 4])
              (fun hM => (chord_not_inc h r 3 4 (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim) s₀ a u4
              (fun _ => by simp [F, B, hBnd.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hBnd.2.2.2.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [F, B, hNB4, eInt, threeIntEquiv])).symm
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 4 _ (d₀ _) w2
              (fun hM => (chord_not_inc h r 4 3 (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim)
              (fun _ => by simp [F, B, hBnd.2.2.2.2.2.1, xB, hxEv.2.2.2]) s₁ u4 u0
              (fun _ => by simp [F, B, hBnd.2.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hNB4, eInt, threeIntEquiv])
              (fun _ => by simp [F, B, hNB0, eInt, threeIntEquiv, hNeR 0 4 (by decide), (hCR 3 0).symm])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 0 _ w1 (d₀ _)
            (fun _ => by simp [F, B, hNBC, eInt, threeIntEquiv, hCR 3 4])
            (fun hM => (chord_not_inc h r 0 4 (Or.inr ⟨rfl, Or.inl rfl⟩) hM).elim) s₂ u0 u1
            (fun _ => by simp [F, B, hBnd.2.2.1, xB, hxEv.1, sv])
            (fun _ => by simp [F, B, hNB0, eInt, threeIntEquiv, hNeR 0 4 (by decide), (hCR 3 0).symm])
            (fun _ => by simp [F, B, hBnd.2.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
    · -- `i = 4` (chord `chE 4` summed internally!)
      rcases a with ⟨u4, w1⟩
      have hBnd := (chordPath_bnd_34 h r).2
      let sv : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
        if h4 : k = 4 then h4 ▸ s₀ else if h0 : k = 0 then h0 ▸ s₁ else if h1 : k = 1 then h1 ▸ s₂ else d₀ _
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h4 : k = 4 then h4 ▸ u4 else if h2 : k = 2 then h2 ▸ b else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv uv w1 (d₀ _) l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv uv w1 (d₀ _)
      let eInt := threeIntEquiv d₀ hSing (rmE h r 0) (chE h r 4) (rmE h r 1)
        (hCR 4 0).symm (hNeR 0 1 (by decide)) (hCR 4 1)
        hBnd.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2
      have hNB0 : rmE h r 0 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.1).2
      have hNBC : chE h r 4 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.1).2
      have hNB1 : rmE h r 1 ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.2.1).2
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          wheelRimProd3 (augA h r d₀ T) 4 (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1)
          (Pi.single (u4, w1) 1) b = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [hProd4 T s₀ s₁ s₂ (u4, w1) b, evalSubTNK_triple T F (rimV h r 4) (rimV h r 0) (rimV h r 1)
          (show F = _ from wheelPathFace_eq_rimV h r 4)
          (hRimNe 4 0 (by decide)) (hRimNe 4 1 (by decide)) (hRimNe 0 1 (by decide)) xB,
          ← Equiv.sum_comp eInt, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, augEntry, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun u0 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w2 _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u1 _ => ?_
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        · congr 1
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 4 _ (d₀ _) w2
              (fun hM => (chord_not_inc h r 4 3 (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim)
              (fun _ => by simp [F, B, hNBC, eInt, threeIntEquiv, hCR 4 0]) s₀ u4 u0
              (fun _ => by simp [F, B, hBnd.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hBnd.2.2.2.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [F, B, hNB0, eInt, threeIntEquiv])).symm
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 0 _ w1 (d₀ _)
              (fun _ => by simp [F, B, hBnd.2.2.2.2.2.1, xB, hxEv.2.2.1])
              (fun hM => (chord_not_inc h r 0 4 (Or.inr ⟨rfl, Or.inl rfl⟩) hM).elim) s₁ u0 u1
              (fun _ => by simp [F, B, hBnd.2.1, xB, hxEv.1, sv])
              (fun _ => by simp [F, B, hNB0, eInt, threeIntEquiv])
              (fun _ => by simp [F, B, hNB1, eInt, threeIntEquiv, hNeR 1 0 (by decide), (hCR 4 1).symm])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 1 _ (d₀ _) w2
            (fun hM => (chord_not_inc h r 1 3 (Or.inl ⟨rfl, Or.inl rfl⟩) hM).elim)
            (fun _ => by simp [F, B, hNBC, eInt, threeIntEquiv, hCR 4 0]) s₂ u1 b
            (fun _ => by simp [F, B, hBnd.2.2.1, xB, hxEv.1, sv])
            (fun _ => by simp [F, B, hNB1, eInt, threeIntEquiv, hNeR 1 0 (by decide), (hCR 4 1).symm])
            (fun _ => by simp [F, B, hBnd.2.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
  -- Extend from basis vectors to arbitrary `x₀, x₁, x₂, u` by multilinearity.
  intro i x₀ x₁ x₂
  refine LinearMap.ext fun u => funext fun b => ?_
  have hExp : ∀ {α : Type} [Fintype α] [DecidableEq α] (v : α → K),
      v = ∑ a : α, v a • Pi.single a 1 := fun v => funext fun a => by simp [Pi.single_apply]
  rw [hExp x₀, hExp x₁, hExp x₂, hExp u]
  have hLin : ∀ (A : ∀ k : Fin 5, (Dom (spE h r k) → K) →ₗ[K]
      ((AugIdx Dom h r k → K) →ₗ[K] (AugIdx Dom h r (k + 1) → K))),
      wheelRimProd3 A i (∑ s₀, x₀ s₀ • Pi.single s₀ 1) (∑ s₁, x₁ s₁ • Pi.single s₁ 1)
        (∑ s₂, x₂ s₂ • Pi.single s₂ 1) (∑ a, u a • Pi.single a 1) b =
      ∑ a, u a * ∑ s₀, x₀ s₀ * ∑ s₁, x₁ s₁ * ∑ s₂, x₂ s₂ *
        wheelRimProd3 A i (Pi.single s₀ 1) (Pi.single s₁ 1) (Pi.single s₂ 1) (Pi.single a 1) b := fun A => by
    simp only [wheelRimProd3, map_sum, map_smul, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hLin (augA h r d₀ T₀), hLin (augA h r d₀ T₁)]
  refine Finset.sum_congr rfl fun a _ => congrArg (u a * ·) <|
    Finset.sum_congr rfl fun s₀ _ => congrArg (x₀ s₀ * ·) <|
      Finset.sum_congr rfl fun s₁ _ => congrArg (x₁ s₁ * ·) <|
        Finset.sum_congr rfl fun s₂ _ => congrArg (x₂ s₂ * ·) (hEntry i s₀ s₁ s₂ a b)

/-! ### Dual-Basis Expansion & Agreement of the 3 Chord-Free Hub Stars -/

private noncomputable def singleLin {K α β : Type} [Field K] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) : (α → K) →ₗ[K] (β → K) where
  toFun u := u a • Pi.single b 1
  map_add' _ _ := funext fun _ => by simp [Pi.smul_apply, add_mul]
  map_smul' _ _ := funext fun _ => by simp [Pi.smul_apply, mul_assoc]

private def evalEntDual {K α β : Type} [Field K] [DecidableEq α] (a : α) (b : β) :
    Module.Dual K ((α → K) →ₗ[K] (β → K)) where
  toFun f := f (Pi.single a 1) b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dual_lin_span {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ψ : Module.Dual K ((α → K) →ₗ[K] (β → K))) :
    ψ = ∑ p : α × β, ψ (singleLin p.1 p.2) • evalEntDual p.1 p.2 := by
  refine LinearMap.ext fun f => ?_
  have hf : f = ∑ p : α × β, f (Pi.single p.1 1) p.2 • singleLin p.1 p.2 := by
    refine LinearMap.ext fun u => funext fun y => ?_
    conv_lhs => rw [show u = ∑ a : α, u a • Pi.single a 1 from funext fun a => by simp [Pi.single_apply]]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      LinearMap.sum_apply, LinearMap.smul_apply, singleLin, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ => by ring
  conv_lhs => rw [hf]
  simp [evalEntDual, mul_comm]

lemma dual_pi_span {K α : Type} [Field K] [Fintype α] [DecidableEq α]
    (ψ : Module.Dual K (α → K)) :
    ψ = ∑ a : α, ψ (Pi.single a 1) • (LinearMap.proj a : Module.Dual K (α → K)) := by
  refine LinearMap.ext fun u => ?_
  conv_lhs => rw [show u = ∑ a : α, u a • Pi.single a 1 from funext fun a => by simp [Pi.single_apply]]
  simp [mul_comm]

private def bcondDual {K α β γ : Type} [Field K] [DecidableEq α] [DecidableEq β] (b : Bool) :
    BCond b (α × β) γ → Module.Dual K (BCond b ((α → K) →ₗ[K] (β → K)) (γ → K)) :=
  match b with | true => fun p => evalEntDual p.1 p.2 | false => fun c => LinearMap.proj c

private noncomputable def bcondCoeff {K α β γ : Type} [Field K] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (b : Bool) :
    Module.Dual K (BCond b ((α → K) →ₗ[K] (β → K)) (γ → K)) → BCond b (α × β) γ → K :=
  match b with | true => fun ψ p => ψ (singleLin p.1 p.2) | false => fun ψ c => ψ (Pi.single c 1)

private lemma bcondDual_span {K α β γ : Type} [Field K] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (b : Bool)
    (ψ : Module.Dual K (BCond b ((α → K) →ₗ[K] (β → K)) (γ → K))) :
    ψ = ∑ t : BCond b (α × β) γ, bcondCoeff b ψ t • bcondDual b t := by
  cases b
  · exact dual_pi_span ψ
  · exact dual_lin_span ψ

def castBTrue {b : Bool} (hb : b = true) {A B : Type} (x : BCond b A B) : A := by subst hb; exact x
def castBFalse {b : Bool} (hb : b = false) {A B : Type} (x : BCond b A B) : B := by subst hb; exact x

private lemma bcondDual_comp_true {K α β γ : Type} [Field K] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {b : Bool} (hb : b = true) (f : (γ → K) →ₗ[K] ((α → K) →ₗ[K] (β → K)))
    (t : BCond b (α × β) γ) (s : γ) :
    ((bcondDual b t).comp (bcondStarMap b f)) (Pi.single s 1) =
      f (Pi.single s 1) (Pi.single (castBTrue hb t).1 1) (castBTrue hb t).2 := by subst hb; rfl

private lemma bcondDual_comp_false {K α β γ : Type} [Field K] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {b : Bool} (hb : b = false) (f : (γ → K) →ₗ[K] ((α → K) →ₗ[K] (β → K)))
    (t : BCond b (α × β) γ) (s : γ) :
    ((bcondDual b t).comp (bcondStarMap b f)) (Pi.single s 1) =
      if s = castBFalse hb t then 1 else 0 := by
  subst hb; change (Pi.single s (1 : K) : γ → K) t = if s = t then 1 else 0
  rw [Pi.single_apply]
  by_cases h : s = t
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The 3 chord-free hub stars (`s = 0, 1, 2`) agree for `augA` whenever the 3 hub faces agree. -/
private lemma augA_starObs_eq {K : Type} [Field K] {Dom : RP2Edge → Type}
    [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5) (d₀ : ∀ e, Dom e)
    (hSing : ∀ e ∈ chordWheelDel h r, ∀ a : Dom e, a = d₀ e)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    ∀ s : Fin 3,
      genStarObs (starHit (Fin.castLE (by decide) s)) (augA h r d₀ T₀) (augH h r T₀) =
      genStarObs (starHit (Fin.castLE (by decide) s)) (augA h r d₀ T₁) (augH h r T₁) := by
  have hG := chordWheel_geom h r
  have hNeS : ∀ a b : Fin 5, a ≠ b → spE h r a ≠ spE h r b := fun a b hab hE => hab (hG.2.2.1 a b hE)
  have hRimNe : ∀ a b : Fin 5, a ≠ b → rimV h r a ≠ rimV h r b := fun a b hab hE => hab (hG.2.1 a b hE)
  intro s
  suffices hMain : ∀ (i : Fin 5), (i = 0 ∨ i = 1 ∨ i = 2) →
      genStarObs (starHit i) (augA h r d₀ T₀) (augH h r T₀) =
      genStarObs (starHit i) (augA h r d₀ T₁) (augH h r T₁) by
    exact hMain (Fin.castLE (by decide) s) (by fin_cases s <;> decide)
  intro i hiMem
  let SIdx (k : Fin 5) : Type :=
    BCond (starHit i k) (AugIdx Dom h r k × AugIdx Dom h r (k + 1)) (Dom (spE h r k))
  let sDual (k : Fin 5) (tk : SIdx k) :
      Module.Dual K (GenStarCod (fun j => (AugIdx Dom h r j → K) →ₗ[K] (AugIdx Dom h r (j + 1) → K))
        (fun j => Dom (spE h r j) → K) (starHit i) k) :=
    bcondDual (K := K) (starHit i k) tk
  ext φ
  have hFun : φ = fun k => ∑ t : SIdx k, bcondCoeff (starHit i k) (φ k) t • sDual k t :=
    funext fun k => bcondDual_span (starHit i k) (φ k)
  rw [hFun, (genStarObs (starHit i) (augA h r d₀ T₀) (augH h r T₀)).map_sum,
    (genStarObs (starHit i) (augA h r d₀ T₁) (augH h r T₁)).map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [(genStarObs (starHit i) (augA h r d₀ T₀) (augH h r T₀)).map_smul_univ,
    (genStarObs (starHit i) (augA h r d₀ T₁) (augH h r T₁)).map_smul_univ]
  congr 1
  have hHitI : starHit i i = true := (by decide : ∀ k : Fin 5, starHit k k = true) i
  have hHitI2 : starHit i (i + 2) = true := (by decide : ∀ k : Fin 5, starHit k (k + 2) = true) i
  have hHitOther : ∀ k : Fin 5, k ≠ i → k ≠ i + 2 → starHit i k = false := fun k h1 h2 => by
    unfold starHit; simp [h1, h2]
  let pI := castBTrue hHitI (t i)
  let pI2 := castBTrue hHitI2 (t (i + 2))
  let sOther (k : Fin 5) (hk : starHit i k = false) : Dom (spE h r k) := castBFalse hk (t k)
  let mkS (si : Dom (spE h r i)) (si2 : Dom (spE h r (i + 2))) : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
    if h1 : k = i then h1 ▸ si else if h2 : k = i + 2 then h2 ▸ si2 else sOther k (hHitOther k h1 h2)
  have hNeI : i + 2 ≠ i := (by decide : ∀ k : Fin 5, k + 2 ≠ k) i
  have hLHS : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
      genStarObs (starHit i) (augA h r d₀ T) (augH h r T) (fun k => sDual k (t k)) =
      ∑ p : Dom (spE h r i) × Dom (spE h r (i + 2)),
        T h (shiftedHubLeg h r (mkS p.1 p.2)) *
        augEntry h r d₀ T i p.1 pI.1 pI.2 * augEntry h r d₀ T (i + 2) p.2 pI2.1 pI2.2 := by
    intro T
    have hFAt : ∀ (sv : ∀ k, Dom (spE h r k)) (k : Fin 5),
        ((sDual k (t k)).comp (genStarFactorMap (starHit i) (augA h r d₀ T) k)) (Pi.single (sv k) 1) =
          if h1 : k = i then augEntry h r d₀ T i (h1 ▸ sv k) pI.1 pI.2
          else if h2 : k = i + 2 then augEntry h r d₀ T (i + 2) (h2 ▸ sv k) pI2.1 pI2.2
          else if sv k = sOther k (hHitOther k h1 h2) then 1 else 0 := by
      intro sv k; by_cases h1 : k = i
      · subst h1; simp only [↓reduceDIte]; dsimp only [sDual, genStarFactorMap]
        rw [bcondDual_comp_true hHitI (augA h r d₀ T k) (t k) (sv k), augA_single_single]
      · by_cases h2 : k = i + 2
        · subst h2; simp only [h1, ↓reduceDIte]; dsimp only [sDual, genStarFactorMap]
          rw [bcondDual_comp_true hHitI2 (augA h r d₀ T (i + 2)) (t (i + 2)) (sv (i + 2)), augA_single_single]
        · simp only [h1, h2, ↓reduceDIte]
          exact bcondDual_comp_false (hHitOther k h1 h2) (augA h r d₀ T k) (t k) (sv k)
    change ∑ sv : (∀ k, Dom (spE h r k)),
        T h (shiftedHubLeg h r sv) *
          ∏ k : Fin 5, ((sDual k (t k)).comp (genStarFactorMap (starHit i) (augA h r d₀ T) k)) (Pi.single (sv k) 1) = _
    have hInjMk : Function.Injective (fun p : Dom (spE h r i) × Dom (spE h r (i + 2)) => mkS p.1 p.2) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ hEq
      have h1 := congrFun hEq i; have h2 := congrFun hEq (i + 2)
      simp only [mkS, ↓reduceDIte, hNeI] at h1 h2; exact Prod.ext h1 h2
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun p : Dom (spE h r i) × Dom (spE h r (i + 2)) => mkS p.1 p.2))]
    · rw [Finset.sum_image (fun _ _ _ _ hE => hInjMk hE)]
      refine Finset.sum_congr rfl fun ⟨si, si2⟩ _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hNeI, Finset.mem_univ (i + 2)⟩)]
      have hP1 : ((sDual i (t i)).comp (genStarFactorMap (starHit i) (augA h r d₀ T) i)) (Pi.single (mkS si si2 i) 1) =
          augEntry h r d₀ T i si pI.1 pI.2 := by rw [hFAt]; simp [mkS]
      have hP2 : ((sDual (i + 2) (t (i + 2))).comp (genStarFactorMap (starHit i) (augA h r d₀ T) (i + 2)))
          (Pi.single (mkS si si2 (i + 2)) 1) = augEntry h r d₀ T (i + 2) si2 pI2.1 pI2.2 := by
        rw [hFAt]; simp [mkS, hNeI]
      have hRest : (∏ k ∈ (Finset.univ.erase i).erase (i + 2),
          ((sDual k (t k)).comp (genStarFactorMap (starHit i) (augA h r d₀ T) k)) (Pi.single (mkS si si2 k) 1)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hk2 : k ≠ i + 2 := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          rw [hFAt]; simp [mkS, hk1, hk2]
      rw [hP1, hP2, hRest, mul_one, mul_assoc]
    · intro sv _ hNotMem
      have hBad : ∃ k : Fin 5, ∃ h1 : k ≠ i, ∃ h2 : k ≠ i + 2, sv k ≠ sOther k (hHitOther k h1 h2) := by
        by_contra hA; push Not at hA; apply hNotMem
        refine Finset.mem_image.mpr ⟨(sv i, sv (i + 2)), Finset.mem_univ _, funext fun k => ?_⟩
        by_cases h1 : k = i
        · subst h1; simp [mkS]
        · by_cases h2 : k = i + 2
          · subst h2; simp [mkS, h1]
          · simp [mkS, h1, h2, (hA k h1 h2).symm]
      rcases hBad with ⟨k, hk1, hk2, hNe⟩
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
      rw [hFAt]; simp [hk1, hk2, hNe]
  rw [hLHS T₀, hLHS T₁]
  let F := wheelStarFace h (i + r)
  let B := boundaryLegs rp2Inc F
  have hFEq : evalSubTNK rp2Inc T₀ F B = evalSubTNK rp2Inc T₁ F B :=
    hPrem (F, B) (Finset.mem_image.mpr ⟨F, hG.2.2.2.2.2.2.2.2.2.2.2.2 i, rfl⟩)
  have hBnd := chordStar_bnd h r i hiMem
  let eInt := twoIntEquiv d₀ hSing (spE h r i) (spE h r (i + 2)) (hNeS i (i + 2) hNeI.symm)
    hBnd.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2.1 hBnd.2.2.2.2.2.2.2.2.2.2
  have hNBS1 : spE h r i ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.2.1).2
  have hNBS2 : spE h r (i + 2) ∉ B := (Finset.mem_sdiff.mp hBnd.2.2.2.2.2.2.2.2.2.1).2
  let sv0 : ∀ k : Fin 5, Dom (spE h r k) := fun k =>
    if h1 : k = i then d₀ _ else if h2 : k = i + 2 then d₀ _ else sOther k (hHitOther k h1 h2)
  have hHubMatch : ∀ (uv : ∀ k, Dom (rmE h r k)) (w1 : Dom (chE h r 3)) (w2 : Dom (chE h r 4))
      (si : Dom (spE h r i)) (si2 : Dom (spE h r (i + 2))),
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv0 uv w1 w2 l.val
      shiftedHubLeg h r (mkS si si2) = fun l : rp2Inc h =>
        if hO : l.val ∈ B then xB ⟨l.val, hO⟩
        else eInt (si, si2) ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
          ⟨h, by simp [wheelStarFace], l.2⟩, hO⟩⟩ := by
    intro uv w1 w2 si si2 xB
    have hxEv := wheelGlobalAssign_eval h r d₀ sv0 uv w1 w2
    funext ⟨e, he⟩; rcases hG.2.2.2.2.2.2.2.2.2.2.1 e he with ⟨k, hk⟩; subst hk
    rw [shiftedHubLeg_spoke]
    by_cases h1 : k = i
    · subst h1; simp [mkS, hNBS1, eInt, twoIntEquiv]
    · by_cases h2 : k = i + 2
      · subst h2; simp [mkS, h1, hNBS2, eInt, twoIntEquiv, hNeS (i + 2) i hNeI]
      · simp only [B, F, hBnd.1 k h1 h2, ↓reduceDIte, mkS, h1, h2, xB, hxEv.1 k, sv0]
  rcases hiMem with rfl | rfl | rfl
  · -- `i = 0`
    rcases pI with ⟨⟨u0, w1, w2⟩, ⟨u1, w2'⟩⟩; rcases pI2 with ⟨u2, u3⟩
    by_cases hw : w2 = w2'
    · subst hw
      have hBnd' : (∀ k : Fin 5, k ≠ 0 → k ≠ 2 → spE h r k ∈ B) ∧
          rmE h r 0 ∈ B ∧ rmE h r 1 ∈ B ∧ rmE h r 2 ∈ B ∧ rmE h r 3 ∈ B ∧
          chE h r 3 ∈ B :=
        ⟨hBnd.1, hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.1 rfl⟩
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h0 : k = 0 then h0 ▸ u0 else if h1 : k = 1 then h1 ▸ u1
        else if h2 : k = 2 then h2 ▸ u2 else if h3 : k = 3 then h3 ▸ u3 else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv0 uv w1 (d₀ _) l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv0 uv w1 (d₀ _)
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          (∑ p : Dom (spE h r 0) × Dom (spE h r 2),
          T h (shiftedHubLeg h r (mkS p.1 p.2)) * augEntry h r d₀ T 0 p.1 (u0, w1, w2) (u1, w2) *
          augEntry h r d₀ T 2 p.2 u2 u3) = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [evalSubTNK_triple T F h (rimV h r 0) (rimV h r 2)
          (show F = _ from wheelStarFace_eq_rimV h r 0)
          (hG.1 0).symm (hG.1 2).symm (hRimNe 0 2 (by decide)) xB, ← Equiv.sum_comp eInt]
        refine Finset.sum_congr rfl fun ⟨si, si2⟩ _ => ?_
        dsimp only [augEntry]; simp only [↓reduceIte]; congr 1
        · congr 1
          · exact congrArg (T h) (hHubMatch uv w1 (d₀ _) si si2)
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 0 _ w1 (d₀ _)
              (fun _ => by simp [B, hBnd'.2.2.2.2.2, xB, hxEv.2.2.1])
              (fun hM => (chord_not_inc h r 0 4 (Or.inr ⟨rfl, Or.inl rfl⟩) hM).elim) si u0 u1
              (fun _ => by simp [B, hNBS1, eInt, twoIntEquiv])
              (fun _ => by simp [B, hBnd'.2.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [B, hBnd'.2.2.1, xB, hxEv.2.1, uv])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 2 _ (d₀ _) (d₀ _)
            (fun hM => (chord_not_inc h r 2 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim)
            (fun hM => (chord_not_inc h r 2 4 (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim) si2 u2 u3
            (fun _ => by simp [B, (show spE h r 2 ∉ B from hNBS2), eInt, twoIntEquiv, hNeS 2 0 (by decide)])
            (fun _ => by simp [B, hBnd'.2.2.2.1, xB, hxEv.2.1, uv])
            (fun _ => by simp [B, hBnd'.2.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
    · simp [augEntry, hw]
  · -- `i = 1`
    rcases pI with ⟨⟨u1, w2⟩, u2⟩; rcases pI2 with ⟨u3, ⟨u4, w1⟩⟩
    have hBnd' : rmE h r 1 ∈ B ∧ rmE h r 2 ∈ B ∧ rmE h r 3 ∈ B ∧ rmE h r 4 ∈ B ∧
        chE h r 3 ∈ B ∧ chE h r 4 ∈ B :=
      ⟨hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2.1, (hBnd.2.2.2.2.2.2.1 rfl).1,
       (hBnd.2.2.2.2.2.2.1 rfl).2⟩
    let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
      if h1 : k = 1 then h1 ▸ u1 else if h2 : k = 2 then h2 ▸ u2
      else if h3 : k = 3 then h3 ▸ u3 else if h4 : k = 4 then h4 ▸ u4 else d₀ _
    let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv0 uv w1 w2 l.val
    have hxEv := wheelGlobalAssign_eval h r d₀ sv0 uv w1 w2
    have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
        (∑ p : Dom (spE h r 1) × Dom (spE h r 3),
        T h (shiftedHubLeg h r (mkS p.1 p.2)) * augEntry h r d₀ T 1 p.1 (u1, w2) u2 *
        augEntry h r d₀ T 3 p.2 u3 (u4, w1)) = evalSubTNK rp2Inc T F B xB := fun T => by
      rw [evalSubTNK_triple T F h (rimV h r 1) (rimV h r 3)
        (show F = _ from wheelStarFace_eq_rimV h r 1)
        (hG.1 1).symm (hG.1 3).symm (hRimNe 1 3 (by decide)) xB, ← Equiv.sum_comp eInt]
      refine Finset.sum_congr rfl fun ⟨si, si2⟩ _ => ?_
      dsimp only [augEntry]; congr 1
      · congr 1
        · exact congrArg (T h) (hHubMatch uv w1 w2 si si2)
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 1 _ (d₀ _) w2
            (fun hM => (chord_not_inc h r 1 3 (Or.inl ⟨rfl, Or.inl rfl⟩) hM).elim)
            (fun _ => by simp [B, hBnd'.2.2.2.2.2, xB, hxEv.2.2.2]) si u1 u2
            (fun _ => by simp [B, hNBS1, eInt, twoIntEquiv])
            (fun _ => by simp [B, hBnd'.1, xB, hxEv.2.1, uv])
            (fun _ => by simp [B, hBnd'.2.1, xB, hxEv.2.1, uv])).symm
      · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 3 _ w1 (d₀ _)
          (fun _ => by simp [B, hBnd'.2.2.2.2.1, xB, hxEv.2.2.1])
          (fun hM => (chord_not_inc h r 3 4 (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim) si2 u3 u4
          (fun _ => by simp [B, (show spE h r 3 ∉ B from hNBS2), eInt, twoIntEquiv, hNeS 3 1 (by decide)])
          (fun _ => by simp [B, hBnd'.2.2.1, xB, hxEv.2.1, uv])
          (fun _ => by simp [B, hBnd'.2.2.2.1, xB, hxEv.2.1, uv])).symm
    exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
  · -- `i = 2`
    rcases pI with ⟨u2, u3⟩; rcases pI2 with ⟨⟨u4, w1⟩, ⟨u0, w1', w2⟩⟩
    by_cases hw : w1 = w1'
    · subst hw
      have hBnd' : rmE h r 2 ∈ B ∧ rmE h r 3 ∈ B ∧ rmE h r 4 ∈ B ∧ rmE h r 0 ∈ B ∧ chE h r 4 ∈ B :=
        ⟨hBnd.2.1, hBnd.2.2.1, hBnd.2.2.2.1, hBnd.2.2.2.2.1, hBnd.2.2.2.2.2.2.2.1 rfl⟩
      let uv : ∀ k : Fin 5, Dom (rmE h r k) := fun k =>
        if h2 : k = 2 then h2 ▸ u2 else if h3 : k = 3 then h3 ▸ u3
        else if h4 : k = 4 then h4 ▸ u4 else if h0 : k = 0 then h0 ▸ u0 else d₀ _
      let xB : LegAssign Dom B := fun l => wheelGlobalAssign h r d₀ sv0 uv (d₀ _) w2 l.val
      have hxEv := wheelGlobalAssign_eval h r d₀ sv0 uv (d₀ _) w2
      have hEv : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
          (∑ p : Dom (spE h r 2) × Dom (spE h r 4),
          T h (shiftedHubLeg h r (mkS p.1 p.2)) * augEntry h r d₀ T 2 p.1 u2 u3 *
          augEntry h r d₀ T 4 p.2 (u4, w1) (u0, w1, w2)) = evalSubTNK rp2Inc T F B xB := fun T => by
        rw [evalSubTNK_triple T F h (rimV h r 2) (rimV h r 4)
          (show F = _ from wheelStarFace_eq_rimV h r 2)
          (hG.1 2).symm (hG.1 4).symm (hRimNe 2 4 (by decide)) xB, ← Equiv.sum_comp eInt]
        refine Finset.sum_congr rfl fun ⟨si, si2⟩ _ => ?_
        dsimp only [augEntry]; simp only [↓reduceIte]; congr 1
        · congr 1
          · exact congrArg (T h) (hHubMatch uv (d₀ _) w2 si si2)
          · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 2 _ (d₀ _) (d₀ _)
              (fun hM => (chord_not_inc h r 2 3 (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim)
              (fun hM => (chord_not_inc h r 2 4 (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hM).elim) si u2 u3
              (fun _ => by simp [B, hNBS1, eInt, twoIntEquiv])
              (fun _ => by simp [B, hBnd'.1, xB, hxEv.2.1, uv])
              (fun _ => by simp [B, hBnd'.2.1, xB, hxEv.2.1, uv])).symm
        · congr 1; exact (chordRimLeg_eq_of_vals h r d₀ hSing 4 _ (d₀ _) w2
            (fun hM => (chord_not_inc h r 4 3 (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩) hM).elim)
            (fun _ => by simp [B, hBnd'.2.2.2.2, xB, hxEv.2.2.2]) si2 u4 u0
            (fun _ => by simp [B, (show spE h r 4 ∉ B from hNBS2), eInt, twoIntEquiv, hNeS 4 2 (by decide)])
            (fun _ => by simp [B, hBnd'.2.2.1, xB, hxEv.2.1, uv])
            (fun _ => by simp [B, hBnd'.2.2.2.1, xB, hxEv.2.1, uv])).symm
      exact (hEv T₀).trans ((congrFun hFEq xB).trans (hEv T₁).symm)
    · simp [augEntry, hw]

/-- **HEADLINE THEOREM 1A (`rp2_chordBundledWheel_entails_allFields`, `19a-char-p-frontier.md` Theorem 1):**
Over EVERY field `K` (every characteristic, arbitrary finite wire dimensions), whenever the live
wires (`card ≥ 2`) of `Dom` are contained in any chord-bundled 12-wire wheel `chordWheelLive h r`,
agreement on the 10 exact-boundary `ℝP²` faces forces full target equality! -/
theorem rp2_chordBundledWheel_entails_allFields {K : Type} [Field K]
    {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)]
    (h : Fin 6) (r : Fin 5)
    (hSub : rp2LiveEdges Dom ⊆ chordWheelLive h r)
    (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v))
    (hPrem : ∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) :
    evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  by_cases hNE : ∀ e : RP2Edge, Nonempty (Dom e)
  · let d₀ : ∀ e : RP2Edge, Dom e := fun e => Classical.choice (hNE e)
    have hSing : ∀ e ∈ chordWheelDel h r, ∀ a : Dom e, a = d₀ e := fun e he a => by
      have hNotLive : ¬ (2 ≤ Fintype.card (Dom e)) := fun h2 =>
        (Finset.mem_sdiff.mp (hSub (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h2⟩))).2 he
      have hSubS : Subsingleton (Dom e) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim a (d₀ e)
    have hWheel := wheel5_threeStars_entails_allFields
      (augA h r d₀ T₀) (augA h r d₀ T₁) (augH h r T₀) (augH h r T₁)
      (augA_rimProd3_eq h r d₀ hSing T₀ T₁ hPrem)
      (augA_starObs_eq h r d₀ hSing T₀ T₁ hPrem)
    rw [evalHub_augH_rimFunc h r d₀ hSing T₀, evalHub_augH_rimFunc h r d₀ hSing T₁] at hWheel
    funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx]; exact hWheel
  · push Not at hNE; rcases hNE with ⟨e, hEmp⟩
    have h0 : ∀ T : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v),
        evalFullTNK rp2Inc T ∅ emptyLegAssign = 0 := fun T => by
      unfold evalFullTNK evalSubTNK
      exact Finset.sum_eq_zero fun w _ => (hEmp.false (w ⟨e, Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨e.val.1, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl rfl⟩⟩, Finset.notMem_empty e⟩⟩)).elim
    funext x
    have hx : x = emptyLegAssign := funext fun l => (Finset.notMem_empty l.val l.2).elim
    rw [hx, h0 T₀, h0 T₁]

/-- **HEADLINE THEOREM 1B (`rp2_chordBundledWheel_66_masks_rigid`):**
The chord-bundled wheel family `rp2ChordBundledMasks` contains **66** distinct labelled `ℝP²` masks
(`6` ten-wire wheel masks + `30` eleven-wire wheel-plus-chord masks + `30` twelve-wire
wheel-plus-two-disjoint-chords masks), and EVERY mask `M ∈ rp2ChordBundledMasks` satisfies
unconditional all-field rigidity over EVERY field `K` and arbitrary finite dimensions! -/
theorem rp2_chordBundledWheel_66_masks_rigid :
    rp2ChordBundledMasks.card = 66 ∧
    ∀ (M : Finset RP2Edge), M ∈ rp2ChordBundledMasks →
      ∀ (K : Type) [Field K] {Dom : RP2Edge → Type} [∀ e, Fintype (Dom e)] [∀ e, DecidableEq (Dom e)],
        rp2LiveEdges Dom ⊆ M →
        ∀ (T₀ T₁ : ∀ v : Fin 6, HNTensorK K Dom (rp2Inc v)),
          (∀ p ∈ rp2Prem, evalSubTNK rp2Inc T₀ p.1 p.2 = evalSubTNK rp2Inc T₁ p.1 p.2) →
          evalFullTNK rp2Inc T₀ ∅ = evalFullTNK rp2Inc T₁ ∅ := by
  refine ⟨rp2ChordBundledMasks_counts.2.2.2, fun M hM K _ Dom _ _ hLive T₀ T₁ hPrem => ?_⟩
  rcases Finset.mem_union.mp hM with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨h, _, rfl⟩
      exact rp2_chordBundledWheel_entails_allFields h 0
        (hLive.trans (chordWheel_sub_live h 0).1) T₀ T₁ hPrem
    · rcases Finset.mem_image.mp h2 with ⟨⟨h, r⟩, _, rfl⟩
      exact rp2_chordBundledWheel_entails_allFields h r
        (hLive.trans (chordWheel_sub_live h r).2) T₀ T₁ hPrem
  · rcases Finset.mem_image.mp h3 with ⟨⟨h, r⟩, _, rfl⟩
    exact rp2_chordBundledWheel_entails_allFields h r hLive T₀ T₁ hPrem

end ChordBundledWheel


end Causality.R19.RP2ChordWheelEngine
