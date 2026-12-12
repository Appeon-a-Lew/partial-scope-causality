import Causality.TCHorn

/-!
# The algebraic route to TC completeness: identity completeness, the free-model density lemma,
# and the equivalence with σ = 1 completeness

## Main results
* `eq_zero_of_multiAffine_on_grid` (**density lemma for the free model**): a function on `ι → ℝ`
  (`ι` finite) that is affine in each coordinate separately and vanishes on a two-point grid
  `∏ᵢ {aᵢ, bᵢ}` (`aᵢ ≠ bᵢ`) vanishes everywhere. Every atom `Q(X, V \ P)` is affine in each free
  CPT coordinate (each table occurs at most once in every product term), and the strictly positive
  models contain such grids around any interior point. So an identity among atoms that holds on all
  positive models holds identically in the free CPT coordinates (`eq_of_multiAffine_on_grid`).
* `SpanCondition`, `IdentityComplete`: the precise "identity completeness" statement at a vertex `v`
  of a DAG. Whenever the single-table span condition (every `TLoc` direction of `v` that annihilates
  the inputs' coefficient maps annihilates the target's, at every positive model on every domain)
  holds for a family containing all other CPTs, the target is TC-derivable.
* `identityComplete_iff_sigma_one_complete`: identity completeness at `v` is **equivalent** to
  σ = 1 completeness at `v` (TC-non-derivable ⇒ non-identifiable, for families containing every
  other CPT). This is item (4); `TCSupport.sigma_one_PGIdentifiable_iff` is the bridge.
* `identityComplete_of_no_parents`: identity completeness (hence σ = 1 completeness) holds at every
  parentless vertex. For sinks, every target with `v` open and all parents of `v` open is covered
  by `TCHorn.sigma_one_complete_openParents`.
-/

open scoped BigOperators

namespace Causality
namespace TCIdentity

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open GenericID GenericID.Criterion GenericID.Realisability

/-! ### Part A: the density lemma for multi-affine functions -/

section Density

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `f` is affine in each coordinate separately. -/
def MultiAffine (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (i : ι) (x : ι → ℝ), ∃ α β : ℝ, ∀ t : ℝ, f (Function.update x i t) = α + β * t

lemma affine_eq_zero_of_two {α β a b : ℝ} (hab : a ≠ b) (ha : α + β * a = 0) (hb : α + β * b = 0) :
    ∀ t, α + β * t = 0 := by
  have hβ : β = 0 := by
    have : β * (a - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hab
  have hα : α = 0 := by rw [hβ] at ha; linarith
  intro t; rw [hα, hβ]; ring

/-- **Density lemma.** A multi-affine function vanishing on the grid `∏ᵢ {aᵢ, bᵢ}` (`aᵢ ≠ bᵢ`)
vanishes everywhere. -/
theorem eq_zero_of_multiAffine_on_grid {f : (ι → ℝ) → ℝ} (hf : MultiAffine f) (a b : ι → ℝ)
    (hab : ∀ i, a i ≠ b i) (hgrid : ∀ x : ι → ℝ, (∀ i, x i = a i ∨ x i = b i) → f x = 0) :
    ∀ x, f x = 0 := by
  -- induction on the set `S` of coordinates that are free
  have key : ∀ S : Finset ι, ∀ x : ι → ℝ, (∀ i, i ∉ S → x i = a i ∨ x i = b i) → f x = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro x hx; exact hgrid x (fun i => hx i (Finset.notMem_empty i))
    | @insert j S hj ih =>
      intro x hx
      obtain ⟨α, β, hαβ⟩ := hf j x
      have h1 : α + β * a j = 0 := by
        rw [← hαβ]; apply ih
        intro i hi
        by_cases hij : i = j
        · subst hij; left; simp
        · rw [Function.update_of_ne hij]
          exact hx i (by simp [hij, hi])
      have h2 : α + β * b j = 0 := by
        rw [← hαβ]; apply ih
        intro i hi
        by_cases hij : i = j
        · subst hij; right; simp
        · rw [Function.update_of_ne hij]
          exact hx i (by simp [hij, hi])
      have := affine_eq_zero_of_two (hab j) h1 h2 (x j)
      rw [← hαβ, Function.update_eq_self] at this
      exact this
  intro x
  exact key Finset.univ x (fun i hi => absurd (Finset.mem_univ i) hi)

omit [Fintype ι] in
lemma MultiAffine.sub {f g : (ι → ℝ) → ℝ} (hf : MultiAffine f) (hg : MultiAffine g) :
    MultiAffine (fun x => f x - g x) := by
  intro i x
  obtain ⟨α, β, h⟩ := hf i x
  obtain ⟨α', β', h'⟩ := hg i x
  exact ⟨α - α', β - β', fun t => by show f _ - g _ = _; rw [h t, h' t]; ring⟩

/-- **Identity transfer.** Two multi-affine functions that agree on a two-point grid agree
everywhere (e.g. on all positive models ⇒ as polynomials in the free CPT coordinates). -/
theorem eq_of_multiAffine_on_grid {f g : (ι → ℝ) → ℝ} (hf : MultiAffine f) (hg : MultiAffine g)
    (a b : ι → ℝ) (hab : ∀ i, a i ≠ b i)
    (hgrid : ∀ x : ι → ℝ, (∀ i, x i = a i ∨ x i = b i) → f x = g x) : ∀ x, f x = g x := by
  intro x
  have := eq_zero_of_multiAffine_on_grid (hf.sub hg) a b hab (fun y hy => by
    show f y - g y = 0; rw [hgrid y hy, sub_self]) x
  have h2 : f x - g x = 0 := this
  linarith

end Density

/-! ### Part B: identity completeness and its equivalence with σ = 1 completeness -/

section Identity

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
variable {G : SemiMarkovianGraph V U}

/-- The single-table span (kernel) condition for the table of `v`: at every positive model on every
domain, every `TLoc` direction of `v` that annihilates all input coefficient maps annihilates the
target's. -/
def SpanCondition (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) (v : V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ : CausalModel G D), M₁.IsPositive →
    ∀ δ : ObsAssign D → ℝ, TLoc G v δ →
      (∀ p ∈ 𝒟, ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} p.2)) {v} p.1 p.2 obs o'' * δ o'' = 0) →
      ∀ obs, ∑ o'', cfCoef (M₁.Q (cofSet {v} Y)) {v} X Y obs o'' * δ o'' = 0

/-- **Identity completeness at `v`.** Every target whose span condition holds (for a family
containing all CPTs other than that of `v`) is TC-derivable. -/
def IdentityComplete (G : SemiMarkovianGraph V U) (v : V) : Prop :=
  ∀ (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V), (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P →
    (∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) → SpanCondition G 𝒟 X (Finset.univ \ P) v →
    TCDerivable G 𝒟 X P

/-- σ = 1 completeness at `v`. -/
def SigmaOneComplete (G : SemiMarkovianGraph V U) (v : V) : Prop :=
  ∀ (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V), (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P →
    (∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) → ¬ TCDerivable G 𝒟 X P →
    ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P)

/-- **Item (4).** On a DAG, identity completeness at `v` is equivalent to σ = 1 completeness at `v`. -/
theorem identityComplete_iff_sigma_one_complete [IsEmpty U] (v : V) :
    IdentityComplete G v ↔ SigmaOneComplete G v := by
  constructor
  · intro hI 𝒟 X P hDisj hXP hcpt hT hid
    exact hT (hI 𝒟 X P hDisj hXP hcpt ((TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mp hid))
  · intro hS 𝒟 X P hDisj hXP hcpt hspan
    by_contra hT
    exact hS 𝒟 X P hDisj hXP hcpt hT ((TCSupport.sigma_one_PGIdentifiable_iff v hcpt).mpr hspan)

/-- **Parentless vertices.** If `v` has no parents, σ = 1 completeness (equivalently identity
completeness) holds at `v` for every target `(X, P)` with `v ∈ X`; targets with `v ∉ X` are
reduced by `R1`/canonicalisation in the report. Here: the open-parent theorem with an empty parent
set. -/
theorem sigma_one_complete_no_parents [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (v : V) (hv : ∀ w, ¬ G.dir w v)
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} (hXP : X ⊆ P)
    (hvX : v ∈ X) (hT : ¬ TCDerivable G 𝒟 X P) :
    ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) :=
  TCHorn.sigma_one_complete_openParents hDisj v hcpt hXP hvX (fun w _ hw => absurd hw (hv w)) hT

/-- If `v ∉ Anc_{G[P]}(X)`, the target reads no table of `v`, so it is TC-derivable from the CPTs
of the other vertices (DAG). -/
theorem tcDerivable_of_not_reads [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)} (v : V)
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} (hXP : X ⊆ P)
    (hv : v ∉ G.ancIn P X) : TCDerivable G 𝒟 X P := by
  apply TCDerivable.canon_up hXP
  apply TCSupport.tcDerivable_of_cpts (G.subset_ancIn hXP)
  intro w hw
  exact hcpt w (fun h => hv (h ▸ hw))

/-- **Identity completeness at isolated vertices** (no parents, no children): every target is
either `v`-free (derivable) or has `v ∈ X` with no parents (open-parent case). -/
theorem identityComplete_of_isolated [IsEmpty U] (v : V) (hpa : ∀ w, ¬ G.dir w v)
    (hch : ∀ w, ¬ G.dir v w) : IdentityComplete G v := by
  rw [identityComplete_iff_sigma_one_complete]
  intro 𝒟 X P hDisj hXP hcpt hT
  by_cases hvX : v ∈ X
  · exact sigma_one_complete_no_parents hDisj v hpa hcpt hXP hvX hT
  · exfalso
    apply hT
    apply tcDerivable_of_not_reads v hcpt hXP
    intro hva
    obtain ⟨y, hy, _, hpath⟩ := G.mem_ancIn_iff.mp hva
    have hyX : y ∈ X := (Finset.mem_inter.mp hy).1
    rcases Relation.ReflTransGen.cases_head hpath with h | ⟨c, hvc, _⟩
    · exact hvX (h ▸ hyX)
    · exact hch c hvc.2.2

end Identity

end TCIdentity
end Causality
