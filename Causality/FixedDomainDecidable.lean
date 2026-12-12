import Causality.SEM
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Decidability of fixed-domain identifiability (Case 3: `PGIdentifiableOn`)

Quadrants Q2, Q4, Q6, Q8 of `TODO_QUADRANTS.md`.

Latent alphabets `DomU u` are part of a `CausalModel` and may have any finite size, so
`PGIdentifiableOn G D 𝒟 X Y` quantifies over an infinite-dimensional family of models.  This file
proves that the latent sizes can be bounded **without changing any c-factor table**, which turns
`PGIdentifiableOn` into a universal first-order sentence over `(ℝ, +, ×, <)` with integer
coefficients.  Decidability then follows from Tarski–Seidenberg (cited; not formalised here).

## Main results
* Part 1, `sum_pullback`, `pullback`, `pullback_Q`: a latent reparametrisation along maps
  `r u : A u → DomU u` with new priors `ν u`; its c-factors are those of `M` with prior replaced by
  the push-forward of `ν`.
* Part 2, `Qp_update`: every c-factor is affine (a mixture) in the prior of one latent `u₀`, the
  other priors fixed; the mixture components are the models with `u₀` clamped to one value.
* Part 3, `exists_reweight` (**Carathéodory**): for any finite family `𝒮` of vertex sets, the prior
  of `u₀` can be replaced by one with at most `|𝒮|·|ObsAssign D| + 1` support points without
  changing `Q[S]` for `S ∈ 𝒮`.
* Part 4, `exists_bounded_fam`, **`exists_bounded_latent_equiv`**: every model `M` has a model `M'`
  with `|DomU' u| ≤ latentBound V D = 2^|V|·|ObsAssign D| + 1` for all `u` and *exactly* the same
  `Q[S]` for every `S` (hence the same `QXY X Y` for every `X, Y`, and the same positivity).
* Part 5, **`PGIdentifiableOn_iff_bounded`**: `PGIdentifiableOn` holds iff it holds among models with
  latent sizes `≤ N`, for any `N ≥ pgBound 𝒟 X Y` (`≤ (|𝒟|+2)·|ObsAssign D| + 1`).
* Part 6, `FinParams`, `exists_finParams_equiv`, **`PGIdentifiableOn_iff_finParams`**: the same with
  every latent alphabet exactly `Fin N`, i.e. over the finite-dimensional real parameter space of
  tables `(pU, pV)`.
* Part 7, **`PGIdentifiableOn_iff_polySentence`**: `PGIdentifiableOn G D 𝒟 X Y` is equivalent to an
  explicit universal sentence `∀ x₁ x₂ ∈ ℝ^σ, (constraints x₁) ∧ (constraints x₂) ∧ (inputs agree)
  → (target agrees)` whose atoms are polynomial equations / inequalities with **integer**
  coefficients (`MvPolynomial σ ℤ`), over a finite variable type `σ`.
* Part 8, `PGIdentifiableOn_mono`: monotonicity in the input family.

## Decidability (paper theorem, depends on Tarski–Seidenberg)
For a finite graph `G`, domain sizes `d`, family `𝒟` and target `(X, Y)`, the sentence of Part 7 is
computable from `(G, d, 𝒟, X, Y)`; it is a purely universal sentence in the language of ordered
rings with integer constants.  By Tarski's theorem (decidability of the first-order theory of real
closed fields), its truth is decidable.  Hence `PGIdentifiableOn` (Q6), and its specialisations
`Q[S] = Q(S, V∖S)` (Q2, Q8 via `QXY_eq_Q_of_compl`), are decidable; min-cost input selection on fixed
domains (Q4) is decidable by enumerating the finitely many sub-families.
See `research/fixed_domain_decidability_report.md`.
-/

open scoped BigOperators

namespace Causality
namespace FixedDomain

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U} {D : ObsDomain V}

/-! ## Part 1: latent pullback -/

section Pullback

/-- Summation along latent maps: pulling a function of the latent configuration back along `r`
and integrating against the product prior `ν` is integration against the push-forward prior. -/
lemma sum_pullback {A B : U → Type} [∀ u, Fintype (A u)] [∀ u, Fintype (B u)]
    [∀ u, DecidableEq (B u)] (r : ∀ u, A u → B u) (ν : ∀ u, A u → ℝ) (f : (∀ u, B u) → ℝ) :
    ∑ b : (∀ u, A u), f (fun u => r u (b u)) * ∏ u, ν u (b u) =
      ∑ a : (∀ u, B u), f a * ∏ u, ∑ x ∈ Finset.univ.filter (fun x => r u x = a u), ν u x := by
  rw [← Finset.sum_fiberwise Finset.univ (fun b : (∀ u, A u) => fun u => r u (b u))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  have hset : (Finset.univ.filter (fun b : (∀ u, A u) => (fun u => r u (b u)) = a)) =
      Fintype.piFinset (fun u => Finset.univ.filter (fun x => r u x = a u)) := by
    ext b
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hb' : (fun u => r u (b u)) = a := by
    funext u
    have := Fintype.mem_piFinset.mp hb u
    simpa using this
  rw [hb']

/-- The c-factor formula of `M` with an arbitrary latent prior `p` in place of `M.pU`. -/
noncomputable def Qp (M : CausalModel G D) (p : ∀ u, M.DomU u → ℝ) (S : Finset V)
    (obs : ObsAssign D) : ℝ :=
  ∑ lat : (∀ u, M.DomU u), (∏ v ∈ S, M.pV v obs lat) * ∏ u, p u (lat u)

lemma Q_eq_Qp (M : CausalModel G D) (S : Finset V) (obs : ObsAssign D) :
    M.Q S obs = Qp M M.pU S obs := rfl

/-- **Latent pullback.**  New latent alphabets `A u`, maps `r u : A u → M.DomU u`, priors `ν u`;
mechanisms read the latents through `r`. -/
noncomputable def pullback (M : CausalModel G D) (A : U → Type) (finA : ∀ u, Fintype (A u))
    (decA : ∀ u, DecidableEq (A u)) (neA : ∀ u, Nonempty (A u)) (r : ∀ u, A u → M.DomU u)
    (ν : ∀ u, A u → ℝ) (hν0 : ∀ u x, 0 ≤ ν u x) (hν1 : ∀ u, ∑ x, ν u x = 1) :
    CausalModel G D where
  DomU := A
  finU := finA
  decU := decA
  nonemptyU := neA
  pU := ν
  pU_nonneg := hν0
  pU_sum_one := hν1
  pV := fun v obs lat => M.pV v obs (fun u => r u (lat u))
  pV_nonneg := fun v obs lat => M.pV_nonneg v obs _
  pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat =>
    M.pV_local v o₁ o₂ _ _ hv hdir (fun u hu => by rw [hlat u hu])
  pV_sum_one := fun v obs lat => M.pV_sum_one v obs _

/-- c-factors of a pullback: those of `M` with the push-forward prior. -/
theorem pullback_Q (M : CausalModel G D) (A : U → Type) (finA : ∀ u, Fintype (A u))
    (decA : ∀ u, DecidableEq (A u)) (neA : ∀ u, Nonempty (A u)) (r : ∀ u, A u → M.DomU u)
    (ν : ∀ u, A u → ℝ) (hν0 : ∀ u x, 0 ≤ ν u x) (hν1 : ∀ u, ∑ x, ν u x = 1)
    (S : Finset V) (obs : ObsAssign D) :
    (pullback M A finA decA neA r ν hν0 hν1).Q S obs =
      Qp M (fun u a => ∑ x ∈ Finset.univ.filter (fun x => r u x = a), ν u x) S obs := by
  unfold CausalModel.Q Qp
  exact sum_pullback (A := A) (B := M.DomU) r ν (fun a => ∏ v ∈ S, M.pV v obs a)

end Pullback

/-! ## Part 2: support restriction and the mixture structure in one latent -/

section Support

lemma exists_pos_of_sum_one {α : Type} [Fintype α] (p : α → ℝ) (h : ∑ x, p x = 1) :
    ∃ x, 0 < p x := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have : ∑ x, p x ≤ 0 := Finset.sum_nonpos (fun x _ => hno x)
  linarith

/-- Restrict every latent alphabet to the support of a prior `p` (a model with prior `p`). -/
noncomputable def supportModel (M : CausalModel G D) (p : ∀ u, M.DomU u → ℝ)
    (hp0 : ∀ u x, 0 ≤ p u x) (hp1 : ∀ u, ∑ x, p u x = 1) : CausalModel G D :=
  pullback M (fun u => {x : M.DomU u // 0 < p u x}) (fun _ => inferInstance)
    (fun _ => inferInstance)
    (fun u => by
      obtain ⟨x, hx⟩ := exists_pos_of_sum_one (p u) (hp1 u)
      exact ⟨⟨x, hx⟩⟩)
    (fun _ x => x.1) (fun u x => p u x.1) (fun u x => hp0 u x.1)
    (fun u => by
      rw [← hp1 u]
      rw [← Finset.sum_subtype (Finset.univ.filter (fun x => 0 < p u x))
        (by intro x; simp) (fun x => p u x)]
      refine Finset.sum_filter_of_ne (fun x _ hx => ?_)
      exact lt_of_le_of_ne (hp0 u x) (Ne.symm hx))

theorem supportModel_Q (M : CausalModel G D) (p : ∀ u, M.DomU u → ℝ)
    (hp0 : ∀ u x, 0 ≤ p u x) (hp1 : ∀ u, ∑ x, p u x = 1) (S : Finset V) (obs : ObsAssign D) :
    (supportModel M p hp0 hp1).Q S obs = Qp M p S obs := by
  unfold supportModel
  rw [pullback_Q]
  congr 1
  funext u a
  by_cases ha : 0 < p u a
  · have hset : (Finset.univ.filter (fun x : {x : M.DomU u // 0 < p u x} => x.1 = a)) =
        {⟨a, ha⟩} := by
      ext x
      simp [Subtype.ext_iff]
    rw [hset, Finset.sum_singleton]
  · have hset : (Finset.univ.filter (fun x : {x : M.DomU u // 0 < p u x} => x.1 = a)) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hx
      exact ha (hx ▸ x.2)
    rw [hset, Finset.sum_empty]
    exact (le_antisymm (not_lt.mp ha) (hp0 u a)).symm

theorem supportModel_card (M : CausalModel G D) (p : ∀ u, M.DomU u → ℝ)
    (hp0 : ∀ u x, 0 ≤ p u x) (hp1 : ∀ u, ∑ x, p u x = 1) (u : U) :
    Fintype.card ((supportModel M p hp0 hp1).DomU u) =
      (Finset.univ.filter (fun x => 0 < p u x)).card := by
  show Fintype.card {x : M.DomU u // 0 < p u x} = _
  rw [Fintype.card_subtype]

/-- Product of priors with the `u₀` coordinate replaced. -/
lemma prod_update_split (M : CausalModel G D) (p : ∀ u, M.DomU u → ℝ) (u₀ : U)
    (g : M.DomU u₀ → ℝ) (lat : ∀ u, M.DomU u) :
    ∏ u, Function.update p u₀ g u (lat u) = g (lat u₀) * ∏ u ∈ Finset.univ.erase u₀, p u (lat u) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl (fun u hu => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]

/-- The point mass at `x`. -/
noncomputable def pt {α : Type} [DecidableEq α] (x : α) : α → ℝ := fun y => if y = x then 1 else 0

/-- **Mixture structure.**  Every c-factor is a mixture, over the value `x` of the latent `u₀`, of the
c-factors of the model with `u₀` clamped to `x` (all other priors unchanged). -/
theorem Qp_update (M : CausalModel G D) (p : ∀ u, M.DomU u → ℝ) (u₀ : U) (w : M.DomU u₀ → ℝ)
    (S : Finset V) (obs : ObsAssign D) :
    Qp M (Function.update p u₀ w) S obs =
      ∑ x, w x * Qp M (Function.update p u₀ (pt x)) S obs := by
  unfold Qp
  simp_rw [prod_update_split, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun lat _ => ?_)
  have h1 : ∀ x, w x * ((∏ v ∈ S, M.pV v obs lat) *
      (pt x (lat u₀) * ∏ u ∈ Finset.univ.erase u₀, p u (lat u))) =
      (if lat u₀ = x then w x else 0) *
        ((∏ v ∈ S, M.pV v obs lat) * ∏ u ∈ Finset.univ.erase u₀, p u (lat u)) := by
    intro x
    unfold pt
    split_ifs <;> ring
  simp_rw [h1, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

end Support

/-! ## Part 3: Carathéodory reduction of one latent -/

section Caratheodory

/-- Carathéodory bound for a family `𝒮` of vertex sets: `|𝒮| · |ObsAssign D| + 1`. -/
def famBound (D : ObsDomain V) (𝒮 : Finset (Finset V)) : ℕ :=
  𝒮.card * Fintype.card (ObsAssign D) + 1

/-- **Carathéodory step.**  The prior of the latent `u₀` can be replaced by a prior with at most
`famBound D 𝒮` support points, all other priors and all mechanisms unchanged, without changing any
`Q[S]` with `S ∈ 𝒮`.  The vector `(Q[S](obs))_{S ∈ 𝒮, obs}` is a convex combination of the vectors
`F x` of the models with `u₀` clamped to `x` (`Qp_update`); Carathéodory's theorem in the
`|𝒮|·|ObsAssign D|`-dimensional space of such vectors gives the support bound.  The joint
dependence on `u₀` through both of its children is inside `F x`. -/
theorem exists_reweight (M : CausalModel G D) (𝒮 : Finset (Finset V)) (u₀ : U) :
    ∃ w : M.DomU u₀ → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧
      (Finset.univ.filter (fun x => 0 < w x)).card ≤ famBound D 𝒮 ∧
      ∀ S ∈ 𝒮, ∀ obs, Qp M (Function.update M.pU u₀ w) S obs = M.Q S obs := by
  classical
  let F : M.DomU u₀ → (↥𝒮 × ObsAssign D → ℝ) :=
    fun x i => Qp M (Function.update M.pU u₀ (pt x)) i.1.1 i.2
  let t : ↥𝒮 × ObsAssign D → ℝ := fun i => M.Q i.1.1 i.2
  have ht : t = ∑ x, M.pU u₀ x • F x := by
    funext i
    simp only [t, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Q_eq_Qp, ← Qp_update, Function.update_eq_self]
  have hmem : t ∈ convexHull ℝ (Set.range F) := by
    rw [ht]
    exact (convex_convexHull ℝ _).sum_mem (fun x _ => M.pU_nonneg u₀ x) (M.pU_sum_one u₀)
      (fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩)
  obtain ⟨ι, hι, z, c, hz, hai, hc0, hc1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hpick : ∀ i, ∃ x, F x = z i := fun i => hz ⟨i, rfl⟩
  choose pick hpick using hpick
  let w : M.DomU u₀ → ℝ := fun x => ∑ i ∈ Finset.univ.filter (fun i => pick i = x), c i
  have hw0 : ∀ x, 0 ≤ w x := fun x => Finset.sum_nonneg (fun i _ => (hc0 i).le)
  have hmix : ∀ g : M.DomU u₀ → ℝ, ∑ x, w x * g x = ∑ i, c i * g (pick i) := by
    intro g
    simp only [w, Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ pick (fun i => c i * g (pick i))]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun i hi => ?_))
    rw [(Finset.mem_filter.mp hi).2]
  refine ⟨w, hw0, ?_, ?_, ?_⟩
  · have h := hmix (fun _ => 1)
    simp only [mul_one] at h
    rw [h, hc1]
  · have hsub : Finset.univ.filter (fun x => 0 < w x) ⊆ Finset.univ.image pick := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_image]
      by_contra hno
      have hzero : w x = 0 := Finset.sum_eq_zero (fun i hi =>
        absurd ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩ hno)
      linarith
    calc (Finset.univ.filter (fun x => 0 < w x)).card
        ≤ (Finset.univ.image pick).card := Finset.card_le_card hsub
      _ ≤ Fintype.card ι := Finset.card_image_le.trans (by rw [Finset.card_univ])
      _ ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := hai.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (↥𝒮 × ObsAssign D → ℝ) + 1 := by
          gcongr
          exact Submodule.finrank_le _
      _ = famBound D 𝒮 := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe]
          rfl
  · intro S hS obs
    calc Qp M (Function.update M.pU u₀ w) S obs
        = ∑ x, w x * F x (⟨S, hS⟩, obs) := Qp_update M M.pU u₀ w S obs
      _ = ∑ i, c i * F (pick i) (⟨S, hS⟩, obs) := hmix _
      _ = ∑ i, c i * z i (⟨S, hS⟩, obs) := by simp_rw [hpick]
      _ = (∑ i, c i • z i) (⟨S, hS⟩, obs) := by simp [Finset.sum_apply]
      _ = M.Q S obs := by rw [hsum]

/-- One latent at a time: bound `u₀`, never enlarge any other alphabet, keep `Q[S]` on `𝒮`. -/
theorem exists_step (M : CausalModel G D) (𝒮 : Finset (Finset V)) (u₀ : U) :
    ∃ M' : CausalModel G D, (∀ S ∈ 𝒮, ∀ obs, M'.Q S obs = M.Q S obs) ∧
      Fintype.card (M'.DomU u₀) ≤ famBound D 𝒮 ∧
      ∀ u, Fintype.card (M'.DomU u) ≤ Fintype.card (M.DomU u) := by
  obtain ⟨w, hw0, hw1, hcard, hQ⟩ := exists_reweight M 𝒮 u₀
  have hp0 : ∀ u x, 0 ≤ Function.update M.pU u₀ w u x := by
    intro u x
    by_cases h : u = u₀
    · subst h; simp [hw0]
    · rw [Function.update_of_ne h]; exact M.pU_nonneg u x
  have hp1 : ∀ u, ∑ x, Function.update M.pU u₀ w u x = 1 := by
    intro u
    by_cases h : u = u₀
    · subst h; simp [hw1]
    · rw [Function.update_of_ne h]; exact M.pU_sum_one u
  refine ⟨supportModel M _ hp0 hp1, fun S hS obs => ?_, ?_, fun u => ?_⟩
  · rw [supportModel_Q]; exact hQ S hS obs
  · rw [supportModel_card]; simpa using hcard
  · show Fintype.card {x : M.DomU u // 0 < Function.update M.pU u₀ w u x} ≤ _
    exact Fintype.card_subtype_le _

end Caratheodory

/-! ## Part 4: bounding all latents simultaneously -/

section Bounded

theorem exists_bounded_fam_aux (𝒮 : Finset (Finset V)) (s : Finset U) :
    ∀ M : CausalModel G D, ∃ M' : CausalModel G D, (∀ S ∈ 𝒮, ∀ obs, M'.Q S obs = M.Q S obs) ∧
      (∀ u ∈ s, Fintype.card (M'.DomU u) ≤ famBound D 𝒮) ∧
      ∀ u, Fintype.card (M'.DomU u) ≤ Fintype.card (M.DomU u) := by
  induction s using Finset.induction_on with
  | empty => intro M; exact ⟨M, fun _ _ _ => rfl, by simp, fun _ => le_rfl⟩
  | @insert a s ha ih =>
    intro M
    obtain ⟨M₁, hQ₁, hb₁, hc₁⟩ := ih M
    obtain ⟨M₂, hQ₂, hb₂, hc₂⟩ := exists_step M₁ 𝒮 a
    refine ⟨M₂, fun S hS obs => (hQ₂ S hS obs).trans (hQ₁ S hS obs), ?_,
      fun u => (hc₂ u).trans (hc₁ u)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hb₂
    · exact (hc₂ u).trans (hb₁ u hu)

/-- **Latent-size bound for a family.**  Every model has a model with every latent alphabet of size
`≤ |𝒮| · |ObsAssign D| + 1` and the same `Q[S]` for all `S ∈ 𝒮`. -/
theorem exists_bounded_fam (𝒮 : Finset (Finset V)) (M : CausalModel G D) :
    ∃ M' : CausalModel G D, (∀ S ∈ 𝒮, ∀ obs, M'.Q S obs = M.Q S obs) ∧
      ∀ u, Fintype.card (M'.DomU u) ≤ famBound D 𝒮 := by
  obtain ⟨M', hQ, hb, -⟩ := exists_bounded_fam_aux 𝒮 Finset.univ M
  exact ⟨M', hQ, fun u => hb u (Finset.mem_univ u)⟩

/-- The uniform latent bound `N(G, D) = 2^|V| · ∏_v |D_v| + 1` (independent of `G` and of `U`). -/
def latentBound (V : Type) [Fintype V] [DecidableEq V] (D : ObsDomain V) : ℕ :=
  Fintype.card (Finset V) * Fintype.card (ObsAssign D) + 1

lemma latentBound_eq :
    latentBound V D = 2 ^ Fintype.card V * ∏ v, Fintype.card (D.Dom v) + 1 := by
  unfold latentBound
  rw [Fintype.card_finset, Fintype.card_pi]

/-- `QXY X Y` depends only on the c-factor table `Q[V ∖ Y]`. -/
lemma QXY_congr {M M' : CausalModel G D} {X Y : Finset V}
    (h : ∀ obs, M'.Q (Finset.univ \ Y) obs = M.Q (Finset.univ \ Y) obs) (obs : ObsAssign D) :
    M'.QXY X Y obs = M.QXY X Y obs := by
  unfold CausalModel.QXY
  exact Finset.sum_congr rfl (fun o _ => h o)

/-- Positivity depends only on `Q[V] = P(V)`. -/
lemma isPositive_congr {M M' : CausalModel G D}
    (h : ∀ obs, M'.Q Finset.univ obs = M.Q Finset.univ obs) : M'.IsPositive ↔ M.IsPositive := by
  unfold CausalModel.IsPositive CausalModel.Pobs
  simp_rw [h]

/-- **Main latent-size bound (Carathéodory).**  Every model `M` (any latent sizes) can be replaced by
a model `M'` whose latent alphabets all have size `≤ latentBound V D = 2^|V|·|ObsAssign D| + 1`
and which has **exactly** the same c-factor `Q[S]` for every `S ⊆ V`, hence exactly the same
`Q(X, Y)` table for every `X, Y ⊆ V`, and is positive iff `M` is. -/
theorem exists_bounded_latent_equiv (M : CausalModel G D) :
    ∃ M' : CausalModel G D, (∀ u, Fintype.card (M'.DomU u) ≤ latentBound V D) ∧
      (∀ S obs, M'.Q S obs = M.Q S obs) ∧
      (∀ X Y obs, M'.QXY X Y obs = M.QXY X Y obs) ∧
      (M'.IsPositive ↔ M.IsPositive) := by
  obtain ⟨M', hQ, hb⟩ := exists_bounded_fam (Finset.univ : Finset (Finset V)) M
  have hQ' : ∀ S obs, M'.Q S obs = M.Q S obs := fun S obs => hQ S (Finset.mem_univ S) obs
  refine ⟨M', fun u => ?_, hQ', fun X Y obs => QXY_congr (fun o => hQ' _ o) obs,
    isPositive_congr (fun o => hQ' _ o)⟩
  have := hb u
  unfold famBound at this
  rwa [Finset.card_univ] at this

end Bounded

/-! ## Part 5: `PGIdentifiableOn` over bounded latent alphabets -/

section PGBounded

/-- The c-factor tables that matter for `PGIdentifiableOn G D 𝒟 X Y`: `Q[V]` (positivity) and
`Q[V ∖ Y']` for every input `(X', Y') ∈ 𝒟` and for the target. -/
def pgFamily (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Finset (Finset V) :=
  insert Finset.univ ((insert (X, Y) 𝒟).image (fun p => Finset.univ \ p.2))

/-- The latent bound for `PGIdentifiableOn`. -/
def pgBound (D : ObsDomain V) (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : ℕ :=
  famBound D (pgFamily 𝒟 X Y)

lemma pgBound_le (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) :
    pgBound D 𝒟 X Y ≤ (𝒟.card + 2) * Fintype.card (ObsAssign D) + 1 := by
  unfold pgBound famBound pgFamily
  have h1 : (insert Finset.univ ((insert (X, Y) 𝒟).image (fun p => Finset.univ \ p.2))).card
      ≤ 𝒟.card + 2 := by
    calc _ ≤ ((insert (X, Y) 𝒟).image (fun p => Finset.univ \ p.2)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (insert (X, Y) 𝒟).card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ 𝒟.card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
  gcongr

/-- Bounded representative for `PGIdentifiableOn`: same inputs, same target, same positivity. -/
theorem exists_bounded_pg (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (M : CausalModel G D) :
    ∃ M' : CausalModel G D, (∀ u, Fintype.card (M'.DomU u) ≤ pgBound D 𝒟 X Y) ∧
      (∀ p ∈ 𝒟, ∀ obs, M'.QXY p.1 p.2 obs = M.QXY p.1 p.2 obs) ∧
      (∀ obs, M'.QXY X Y obs = M.QXY X Y obs) ∧ (M'.IsPositive ↔ M.IsPositive) := by
  obtain ⟨M', hQ, hb⟩ := exists_bounded_fam (pgFamily 𝒟 X Y) M
  have hmem : ∀ p ∈ insert (X, Y) 𝒟, Finset.univ \ p.2 ∈ pgFamily 𝒟 X Y := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
  refine ⟨M', hb, fun p hp obs => ?_, fun obs => ?_, ?_⟩
  · exact QXY_congr (fun o => hQ _ (hmem p (Finset.mem_insert_of_mem hp)) o) obs
  · exact QXY_congr (fun o => hQ _ (hmem (X, Y) (Finset.mem_insert_self _ _)) o) obs
  · exact isPositive_congr (fun o => hQ _ (Finset.mem_insert_self _ _) o)

/-- `PGIdentifiableOn` restricted to models whose latent alphabets have size `≤ N`. -/
def PGIdentifiableOnBounded (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (N : ℕ) : Prop :=
  ∀ (M₁ M₂ : CausalModel G D),
    (∀ u, Fintype.card (M₁.DomU u) ≤ N) → (∀ u, Fintype.card (M₂.DomU u) ≤ N) →
    M₁.IsPositive → M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
    ∀ obs, M₁.QXY X Y obs = M₂.QXY X Y obs

/-- **Fixed-domain identifiability only needs bounded latents.** -/
theorem PGIdentifiableOn_iff_bounded (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (N : ℕ) (hN : pgBound D 𝒟 X Y ≤ N) :
    PGIdentifiableOn G D 𝒟 X Y ↔ PGIdentifiableOnBounded G D 𝒟 X Y N := by
  constructor
  · intro h M₁ M₂ _ _ h₁ h₂ heq obs
    exact h M₁ M₂ h₁ h₂ heq obs
  · intro h M₁ M₂ h₁ h₂ heq obs
    obtain ⟨M₁', hb₁, hin₁, ht₁, hp₁⟩ := exists_bounded_pg 𝒟 X Y M₁
    obtain ⟨M₂', hb₂, hin₂, ht₂, hp₂⟩ := exists_bounded_pg 𝒟 X Y M₂
    have := h M₁' M₂' (fun u => (hb₁ u).trans hN) (fun u => (hb₂ u).trans hN)
      (hp₁.mpr h₁) (hp₂.mpr h₂)
      (fun p hp o => by rw [hin₁ p hp, hin₂ p hp]; exact heq p hp o) obs
    rwa [ht₁, ht₂] at this

/-- The same with the uniform bound `latentBound V D` (all c-factor tables preserved). -/
theorem PGIdentifiableOn_iff_latentBound (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) :
    PGIdentifiableOn G D 𝒟 X Y ↔ PGIdentifiableOnBounded G D 𝒟 X Y (latentBound V D) := by
  constructor
  · intro h M₁ M₂ _ _ h₁ h₂ heq obs
    exact h M₁ M₂ h₁ h₂ heq obs
  · intro h M₁ M₂ h₁ h₂ heq obs
    obtain ⟨M₁', hb₁, -, hq₁, hp₁⟩ := exists_bounded_latent_equiv M₁
    obtain ⟨M₂', hb₂, -, hq₂, hp₂⟩ := exists_bounded_latent_equiv M₂
    have := h M₁' M₂' hb₁ hb₂ (hp₁.mpr h₁) (hp₂.mpr h₂)
      (fun p hp o => by rw [hq₁, hq₂]; exact heq p hp o) obs
    rwa [hq₁, hq₂] at this

end PGBounded

/-! ## Part 6: the finite-dimensional parameter space (latent alphabets exactly `Fin N`) -/

section FinParamsSec

/-- Real parameter tables of a model whose latent alphabets are all `Fin N`: priors `pU u k` and
mechanism tables `pV v obs l`.  For fixed `(V, U, D, N)` this is `ℝ^k` with
`k = |U|·N + |V|·|ObsAssign D|·N^|U|`. -/
structure FinParams (V U : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    (D : ObsDomain V) (N : ℕ) where
  pU : U → Fin N → ℝ
  pV : V → ObsAssign D → (U → Fin N) → ℝ

namespace FinParams

variable {N : ℕ}

/-- The constraints making a parameter point a causal model of `G`: nonnegativity, normalisation,
and Markov locality (all polynomial, in fact linear, in the parameters). -/
def Valid (G : SemiMarkovianGraph V U) (θ : FinParams V U D N) : Prop :=
  (∀ u k, 0 ≤ θ.pU u k) ∧ (∀ u, ∑ k, θ.pU u k = 1) ∧ (∀ v obs l, 0 ≤ θ.pV v obs l) ∧
  (∀ v (obs₁ obs₂ : ObsAssign D) (l₁ l₂ : U → Fin N), obs₁ v = obs₂ v →
    (∀ w, G.dir w v → obs₁ w = obs₂ w) → (∀ u, G.uHasChild u v → l₁ u = l₂ u) →
    θ.pV v obs₁ l₁ = θ.pV v obs₂ l₂) ∧
  (∀ v obs l, ∑ val : D.Dom v, θ.pV v (Function.update obs v val) l = 1)

/-- The c-factor formula on the parameter space (a polynomial in the parameters). -/
noncomputable def Q (θ : FinParams V U D N) (S : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ l : U → Fin N, (∏ v ∈ S, θ.pV v obs l) * ∏ u, θ.pU u (l u)

/-- `Q(X, Y)` on the parameter space. -/
noncomputable def QXY (θ : FinParams V U D N) (X Y : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    θ.Q (Finset.univ \ Y) obs'

/-- The causal model of a valid parameter point. -/
noncomputable def toModel (θ : FinParams V U D N) (hθ : θ.Valid G) (hN : 0 < N) :
    CausalModel G D where
  DomU := fun _ => Fin N
  finU := fun _ => inferInstance
  decU := fun _ => inferInstance
  nonemptyU := fun _ => ⟨⟨0, hN⟩⟩
  pU := θ.pU
  pU_nonneg := hθ.1
  pU_sum_one := hθ.2.1
  pV := θ.pV
  pV_nonneg := hθ.2.2.1
  pV_local := hθ.2.2.2.1
  pV_sum_one := hθ.2.2.2.2

lemma toModel_Q (θ : FinParams V U D N) (hθ : θ.Valid G) (hN : 0 < N) (S : Finset V)
    (obs : ObsAssign D) : (θ.toModel hθ hN).Q S obs = θ.Q S obs := rfl

lemma toModel_QXY (θ : FinParams V U D N) (hθ : θ.Valid G) (hN : 0 < N) (X Y : Finset V)
    (obs : ObsAssign D) : (θ.toModel hθ hN).QXY X Y obs = θ.QXY X Y obs := rfl

lemma QXY_eq_of_Q {θ : FinParams V U D N} {M : CausalModel G D}
    (h : ∀ S obs, θ.Q S obs = M.Q S obs) (X Y : Finset V) (obs : ObsAssign D) :
    θ.QXY X Y obs = M.QXY X Y obs := by
  unfold QXY CausalModel.QXY
  exact Finset.sum_congr rfl (fun o _ => h _ o)

end FinParams

/-- **Padding.**  A model whose latent alphabets have size `≤ N` has a parameter point over `Fin N`
with exactly the same c-factors.  (Embed each alphabet into `Fin N`; the extra points get prior `0`
and are read through a retraction.) -/
theorem exists_finParams_equiv (M : CausalModel G D) (N : ℕ)
    (hN : ∀ u, Fintype.card (M.DomU u) ≤ N) :
    ∃ θ : FinParams V U D N, θ.Valid G ∧ ∀ S obs, θ.Q S obs = M.Q S obs := by
  classical
  let s : ∀ u, M.DomU u → Fin N := fun u x => Fin.castLE (hN u) (Fintype.equivFin (M.DomU u) x)
  have hs : ∀ u, Function.Injective (s u) := fun u a b h =>
    (Fintype.equivFin _).injective (Fin.castLE_injective _ h)
  let r : ∀ u, Fin N → M.DomU u := fun u => Function.invFun (s u)
  have hrs : ∀ u x, r u (s u x) = x := fun u x => Function.leftInverse_invFun (hs u) x
  let ν : ∀ u, Fin N → ℝ := fun u k => ∑ x ∈ Finset.univ.filter (fun x => s u x = k), M.pU u x
  have hμ : ∀ u a, ∑ k ∈ Finset.univ.filter (fun k => r u k = a), ν u k = M.pU u a := by
    intro u a
    calc ∑ k ∈ Finset.univ.filter (fun k => r u k = a), ν u k
        = ∑ k ∈ Finset.univ.filter (fun k => r u k = a),
            ∑ x ∈ (Finset.univ.filter (fun x => r u (s u x) = a)).filter (fun x => s u x = k),
              M.pU u x := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk' : r u k = a := (Finset.mem_filter.mp hk).2
          simp only [ν]
          congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; exact ⟨by rw [h]; exact hk', h⟩
          · exact fun h => h.2
      _ = ∑ x ∈ Finset.univ.filter (fun x => r u (s u x) = a), M.pU u x :=
          Finset.sum_fiberwise_of_maps_to (fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx) _
      _ = M.pU u a := by
          have : Finset.univ.filter (fun x => r u (s u x) = a) = {a} := by
            ext x; simp [hrs]
          rw [this, Finset.sum_singleton]
  refine ⟨⟨ν, fun v obs l => M.pV v obs (fun u => r u (l u))⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro u k; exact Finset.sum_nonneg (fun x _ => M.pU_nonneg u x)
  · intro u
    show ∑ k, ν u k = 1
    simp only [ν]
    rw [Finset.sum_fiberwise Finset.univ (s u) (M.pU u)]
    exact M.pU_sum_one u
  · intro v obs l; exact M.pV_nonneg v obs _
  · intro v o₁ o₂ l₁ l₂ hv hdir hlat
    exact M.pV_local v o₁ o₂ _ _ hv hdir (fun u hu => by rw [hlat u hu])
  · intro v obs l; exact M.pV_sum_one v obs _
  · intro S obs
    show ∑ l : U → Fin N, (∏ v ∈ S, M.pV v obs (fun u => r u (l u))) * ∏ u, ν u (l u) = M.Q S obs
    rw [sum_pullback (A := fun _ => Fin N) (B := M.DomU) r ν (fun a => ∏ v ∈ S, M.pV v obs a)]
    unfold CausalModel.Q
    simp_rw [hμ]

/-- `PGIdentifiableOn` over the parameter space `FinParams V U D N`. -/
def PGIdentifiableOnFin (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) (N : ℕ) : Prop :=
  ∀ θ₁ θ₂ : FinParams V U D N, θ₁.Valid G → θ₂.Valid G →
    (∀ obs, 0 < θ₁.Q Finset.univ obs) → (∀ obs, 0 < θ₂.Q Finset.univ obs) →
    (∀ p ∈ 𝒟, ∀ obs, θ₁.QXY p.1 p.2 obs = θ₂.QXY p.1 p.2 obs) →
    ∀ obs, θ₁.QXY X Y obs = θ₂.QXY X Y obs

/-- **Soundness of small witnesses**: identifiability implies the parameter-space statement at
*every* latent size `N ≥ 1`.  So a violating pair at any `N` (e.g. an exact rational pair found by
search) refutes `PGIdentifiableOn`.  (The converse needs `N ≥ pgBound`; see below.) -/
theorem PGIdentifiableOn.finParams {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (h : PGIdentifiableOn G D 𝒟 X Y) (N : ℕ) (hN : 0 < N) : PGIdentifiableOnFin G D 𝒟 X Y N := by
  intro θ₁ θ₂ h₁ h₂ hp₁ hp₂ heq obs
  exact h (θ₁.toModel h₁ hN) (θ₂.toModel h₂ hN) hp₁ hp₂ heq obs

/-- **Finite-dimensional reduction.**  For `N ≥ pgBound D 𝒟 X Y`, `PGIdentifiableOn G D 𝒟 X Y` holds iff
it holds over the real parameter space with every latent alphabet `Fin N`. -/
theorem PGIdentifiableOn_iff_finParams (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V)
    (N : ℕ) (hN : pgBound D 𝒟 X Y ≤ N) :
    PGIdentifiableOn G D 𝒟 X Y ↔ PGIdentifiableOnFin G D 𝒟 X Y N := by
  have hN0 : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) hN
  refine ⟨fun h => PGIdentifiableOn.finParams h N hN0, fun h M₁ M₂ h₁ h₂ heq obs => ?_⟩
  obtain ⟨M₁', hb₁, hin₁, ht₁, hp₁⟩ := exists_bounded_pg 𝒟 X Y M₁
  obtain ⟨M₂', hb₂, hin₂, ht₂, hp₂⟩ := exists_bounded_pg 𝒟 X Y M₂
  obtain ⟨θ₁, hv₁, hq₁⟩ := exists_finParams_equiv M₁' N (fun u => (hb₁ u).trans hN)
  obtain ⟨θ₂, hv₂, hq₂⟩ := exists_finParams_equiv M₂' N (fun u => (hb₂ u).trans hN)
  have hpos₁ := hp₁.mpr h₁
  have hpos₂ := hp₂.mpr h₂
  have := h θ₁ θ₂ hv₁ hv₂ (fun o => by rw [hq₁]; exact hpos₁ o) (fun o => by rw [hq₂]; exact hpos₂ o)
    (fun p hp o => by
      rw [FinParams.QXY_eq_of_Q hq₁, FinParams.QXY_eq_of_Q hq₂, hin₁ p hp, hin₂ p hp]
      exact heq p hp o) obs
  rwa [FinParams.QXY_eq_of_Q hq₁, FinParams.QXY_eq_of_Q hq₂, ht₁, ht₂] at this

end FinParamsSec

/-! ## Part 7: the polynomial sentence -/

section Poly

open MvPolynomial

variable (V U D) in
/-- The finite set of real variables: priors `(u, k)` and mechanism entries `(v, obs, l)`. -/
abbrev PVar (N : ℕ) := (U × Fin N) ⊕ (V × ObsAssign D × (U → Fin N))

/-- Number of variables of the sentence (per model; the sentence has two copies). -/
lemma card_PVar (N : ℕ) : Fintype.card (PVar V U D N) =
    Fintype.card U * N + Fintype.card V * Fintype.card (ObsAssign D) * N ^ Fintype.card U := by
  simp [PVar, Fintype.card_sum, Fintype.card_prod, mul_assoc]

variable {N : ℕ}

/-- Reading a real assignment of the variables as parameter tables. -/
def ofAssign (x : PVar V U D N → ℝ) : FinParams V U D N :=
  ⟨fun u k => x (Sum.inl (u, k)), fun v obs l => x (Sum.inr (v, obs, l))⟩

/-- Writing parameter tables as a real assignment. -/
def toAssign (θ : FinParams V U D N) : PVar V U D N → ℝ
  | Sum.inl (u, k) => θ.pU u k
  | Sum.inr (v, obs, l) => θ.pV v obs l

lemma ofAssign_toAssign (θ : FinParams V U D N) : ofAssign (toAssign θ) = θ := by
  cases θ; rfl

/-- The c-factor polynomial `Q[S](obs) ∈ ℤ[σ]`. -/
noncomputable def qPoly (S : Finset V) (obs : ObsAssign D) : MvPolynomial (PVar V U D N) ℤ :=
  ∑ l : U → Fin N, (∏ v ∈ S, X (Sum.inr (v, obs, l))) * ∏ u, X (Sum.inl (u, l u))

/-- The query polynomial `Q(X, Y)(obs) ∈ ℤ[σ]`. -/
noncomputable def qxyPoly (X' Y : Finset V) (obs : ObsAssign D) : MvPolynomial (PVar V U D N) ℤ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X' ∪ Y) obs' obs),
    qPoly (N := N) (Finset.univ \ Y) obs'

lemma aeval_qPoly (x : PVar V U D N → ℝ) (S : Finset V) (obs : ObsAssign D) :
    aeval x (qPoly (N := N) S obs) = (ofAssign x).Q S obs := by
  simp [qPoly, FinParams.Q, ofAssign, map_sum, map_prod, map_mul, aeval_X]

lemma aeval_qxyPoly (x : PVar V U D N → ℝ) (X' Y : Finset V) (obs : ObsAssign D) :
    aeval x (qxyPoly (N := N) X' Y obs) = (ofAssign x).QXY X' Y obs := by
  simp only [qxyPoly, map_sum, aeval_qPoly, FinParams.QXY]

variable (G) in
/-- Index of the locality equations: `(v, obs₁, obs₂, l₁, l₂)` with equal local arguments. -/
def LocPremise (t : V × ObsAssign D × ObsAssign D × (U → Fin N) × (U → Fin N)) : Prop :=
  t.2.1 t.1 = t.2.2.1 t.1 ∧ (∀ w, G.dir w t.1 → t.2.1 w = t.2.2.1 w) ∧
    (∀ u, G.uHasChild u t.1 → t.2.2.2.1 u = t.2.2.2.2 u)

instance : DecidablePred (LocPremise (N := N) (D := D) G) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable (G D) in
/-- Index type of the equality atoms (finite). -/
abbrev EqIdx (N : ℕ) :=
  U ⊕ ((V × ObsAssign D × (U → Fin N)) ⊕
    {t : V × ObsAssign D × ObsAssign D × (U → Fin N) × (U → Fin N) // LocPremise G t})

/-- The equality atoms `p = 0`: normalisation of priors and mechanisms, and locality. -/
noncomputable def eqPoly : EqIdx G D N → MvPolynomial (PVar V U D N) ℤ
  | Sum.inl u => (∑ k : Fin N, X (Sum.inl (u, k))) - 1
  | Sum.inr (Sum.inl (v, obs, l)) =>
      (∑ val : D.Dom v, X (Sum.inr (v, Function.update obs v val, l))) - 1
  | Sum.inr (Sum.inr t) => X (Sum.inr (t.1.1, t.1.2.1, t.1.2.2.2.1)) -
      X (Sum.inr (t.1.1, t.1.2.2.1, t.1.2.2.2.2))

variable (G) in
/-- The semialgebraic constraints on one model, as integer-polynomial atoms:
`eqPoly i = 0` for all `i`, `x_j ≥ 0` for all variables `j`, `qPoly V obs > 0` for all `obs`. -/
def PolyConstraints (x : PVar V U D N → ℝ) : Prop :=
  (∀ i : EqIdx G D N, aeval x (eqPoly i) = 0) ∧ (∀ j, 0 ≤ aeval x (X j : MvPolynomial _ ℤ)) ∧
    (∀ obs, 0 < aeval x (qPoly (N := N) Finset.univ obs))

lemma polyConstraints_iff (x : PVar V U D N → ℝ) :
    PolyConstraints G x ↔ (ofAssign x).Valid G ∧ ∀ obs, 0 < (ofAssign x).Q Finset.univ obs := by
  simp only [PolyConstraints, aeval_qPoly]
  constructor
  · rintro ⟨heq, hnn, hpos⟩
    refine ⟨⟨fun u k => ?_, fun u => ?_, fun v obs l => ?_, ?_, fun v obs l => ?_⟩, hpos⟩
    · simpa [aeval_X, ofAssign] using hnn (Sum.inl (u, k))
    · have := heq (Sum.inl u)
      simp only [eqPoly, map_sub, map_sum, aeval_X, map_one] at this
      simpa [ofAssign] using sub_eq_zero.mp this
    · simpa [aeval_X, ofAssign] using hnn (Sum.inr (v, obs, l))
    · intro v o₁ o₂ l₁ l₂ hv hdir hlat
      have := heq (Sum.inr (Sum.inr ⟨(v, o₁, o₂, l₁, l₂), hv, hdir, hlat⟩))
      simp only [eqPoly, map_sub, aeval_X] at this
      simpa [ofAssign] using sub_eq_zero.mp this
    · have := heq (Sum.inr (Sum.inl (v, obs, l)))
      simp only [eqPoly, map_sub, map_sum, aeval_X, map_one] at this
      simpa [ofAssign] using sub_eq_zero.mp this
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, hpos⟩
    refine ⟨fun i => ?_, fun j => ?_, hpos⟩
    · rcases i with u | ⟨v, obs, l⟩ | ⟨⟨v, o₁, o₂, l₁, l₂⟩, hv, hdir, hlat⟩
      · simp only [eqPoly, map_sub, map_sum, aeval_X, map_one]
        exact sub_eq_zero.mpr (h1 u)
      · simp only [eqPoly, map_sub, map_sum, aeval_X, map_one]
        exact sub_eq_zero.mpr (h4 v obs l)
      · simp only [eqPoly, map_sub, aeval_X]
        exact sub_eq_zero.mpr (h3 v o₁ o₂ l₁ l₂ hv hdir hlat)
    · rcases j with ⟨u, k⟩ | ⟨v, obs, l⟩
      · simpa [aeval_X, ofAssign] using h0 u k
      · simpa [aeval_X, ofAssign] using h2 v obs l

variable (G D) in
/-- **The universal sentence.**  `∀ x₁ x₂ ∈ ℝ^σ`, if both satisfy the constraint atoms and agree on
every input polynomial, then they agree on every target polynomial.  All atoms are polynomials with
integer coefficients in `2·|σ|` real variables; the sentence is purely universal. -/
def PolySentence (𝒟 : Finset (Finset V × Finset V)) (X' Y : Finset V) (N : ℕ) : Prop :=
  ∀ x₁ x₂ : PVar V U D N → ℝ, PolyConstraints G x₁ → PolyConstraints G x₂ →
    (∀ p ∈ 𝒟, ∀ obs, aeval x₁ (qxyPoly (N := N) p.1 p.2 obs) = aeval x₂ (qxyPoly p.1 p.2 obs)) →
    ∀ obs, aeval x₁ (qxyPoly (N := N) X' Y obs) = aeval x₂ (qxyPoly X' Y obs)

theorem polySentence_iff_fin (𝒟 : Finset (Finset V × Finset V)) (X' Y : Finset V) (N : ℕ) :
    PolySentence G D 𝒟 X' Y N ↔ PGIdentifiableOnFin G D 𝒟 X' Y N := by
  constructor
  · intro h θ₁ θ₂ h₁ h₂ hp₁ hp₂ heq obs
    have c₁ : PolyConstraints G (toAssign θ₁) :=
      (polyConstraints_iff _).mpr (by rw [ofAssign_toAssign]; exact ⟨h₁, hp₁⟩)
    have c₂ : PolyConstraints G (toAssign θ₂) :=
      (polyConstraints_iff _).mpr (by rw [ofAssign_toAssign]; exact ⟨h₂, hp₂⟩)
    have := h _ _ c₁ c₂ (fun p hp o => by
      rw [aeval_qxyPoly, aeval_qxyPoly, ofAssign_toAssign, ofAssign_toAssign]
      exact heq p hp o) obs
    rwa [aeval_qxyPoly, aeval_qxyPoly, ofAssign_toAssign, ofAssign_toAssign] at this
  · intro h x₁ x₂ c₁ c₂ heq obs
    obtain ⟨v₁, p₁⟩ := (polyConstraints_iff x₁).mp c₁
    obtain ⟨v₂, p₂⟩ := (polyConstraints_iff x₂).mp c₂
    rw [aeval_qxyPoly, aeval_qxyPoly]
    exact h _ _ v₁ v₂ p₁ p₂ (fun p hp o => by
      have := heq p hp o
      rwa [aeval_qxyPoly, aeval_qxyPoly] at this) obs

/-- **Semialgebraic reduction (main theorem of the file).**  For every `N ≥ pgBound D 𝒟 X Y`
(e.g. `N = (|𝒟| + 2)·|ObsAssign D| + 1`), fixed-domain identifiability is equivalent to the explicit
universal sentence `PolySentence` over `(ℝ, +, ×, <)` with integer-coefficient polynomial atoms in
`2·(|U|·N + |V|·|ObsAssign D|·N^|U|)` variables. -/
theorem PGIdentifiableOn_iff_polySentence (𝒟 : Finset (Finset V × Finset V)) (X' Y : Finset V)
    (N : ℕ) (hN : pgBound D 𝒟 X' Y ≤ N) :
    PGIdentifiableOn G D 𝒟 X' Y ↔ PolySentence G D 𝒟 X' Y N :=
  (PGIdentifiableOn_iff_finParams 𝒟 X' Y N hN).trans (polySentence_iff_fin 𝒟 X' Y N).symm

/-- The canonical instance of the sentence, at `N = pgBound D 𝒟 X Y`. -/
theorem PGIdentifiableOn_iff_polySentence_pgBound (𝒟 : Finset (Finset V × Finset V))
    (X' Y : Finset V) :
    PGIdentifiableOn G D 𝒟 X' Y ↔ PolySentence G D 𝒟 X' Y (pgBound D 𝒟 X' Y) :=
  PGIdentifiableOn_iff_polySentence 𝒟 X' Y _ le_rfl

end Poly

/-! ## Part 8: monotonicity in the inputs (used by the practical procedure) -/

/-- More inputs never hurt: identifiability from `𝒟` implies identifiability from any `𝒟' ⊇ 𝒟`.
(Contrapositively, a non-identifiability witness for `𝒟'` refutes every `𝒟 ⊆ 𝒟'`.) -/
theorem PGIdentifiableOn_mono {𝒟 𝒟' : Finset (Finset V × Finset V)} (h𝒟 : 𝒟 ⊆ 𝒟')
    {X Y : Finset V} (h : PGIdentifiableOn G D 𝒟 X Y) : PGIdentifiableOn G D 𝒟' X Y :=
  fun M₁ M₂ h₁ h₂ heq obs => h M₁ M₂ h₁ h₂ (fun p hp o => heq p (h𝒟 hp) o) obs

end FixedDomain
end Causality
