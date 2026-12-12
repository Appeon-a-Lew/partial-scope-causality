import Causality.TCFactorSwapProj
import Causality.TCWalshMultiChar

/-!
# Universal Signed-to-Positive Lift & Group-Gauge / Intertwiner Obstruction Engine (`TCGroupGaugeObstruction`)

Unifies the negative (non-identifiability) side of partial-scope causal identifiability on all
`k`-branch diamond networks (`diamondGraph k`, `k ≥ 1`) with arbitrary premise hypergraphs
`ℱ ⊆ 2^{Fin k}` (`∅ ∉ ℱ`):

## Headline Theorems
1. **`signed_twin_to_positive_diamond` (Universal Signed-to-Positive Walsh Carrier Lift):**
   For EVERY `k ≥ 1`, EVERY hypergraph `ℱ` (`∅ ∉ ℱ`), EVERY finite index types `I_A` and
   `I : Fin k → Type`, and ANY **unconstrained signed real tensors** `(p₁, B₁, W₁)` vs
   `(p₂, B₂, W₂)` (ZERO positivity, ZERO normalization, ZERO zero-sum assumptions!):
   if `K₁ = K₂`, `X_{S,1} = X_{S,2}` (`∀ S ∈ ℱ`), and `T₁ ≠ T₂`, then
   `¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅` over strictly positive
   finite `CausalModel`s!

2. **`diamond_PGIdentifiable_iff_signedTensorID` (Zero Positivity/Stochasticity Gap on Diamonds):**
   For EVERY `k ≥ 1` and EVERY hypergraph `ℱ` with `∅ ∉ ℱ`:
   `PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔ SignedDiamondIdentifiable k ℱ`.

3. **`not_PGIdentifiable_of_linear_gauge` & `not_PGIdentifiable_of_group_gauge` (General Linear /
   Group-Gauge Intertwiner Non-Identifiability Engine):**
   Given linear gauge operators `G : ∀ i : Fin k, Matrix (I i) (I i) ℝ` (or a group `H` with
   matrix representations `ρ : ∀ i, H →* Matrix (I i) (I i) ℝ`), if `B₂ i = B₁ i * G i` preserves
   `K`, the `S`-leg intertwiner operator `gaugeAct G S W₂` matches `W₁` on `B₁` for every `S ∈ ℱ`,
   and the target holonomy `⟨K₁, W₁ - W₂⟩ ≠ 0`, then `¬ PGIdentifiable`!

4. **`not_PGIdentifiable_of_monomial_gauge` (Monomial / Signed-Permutation Group Gauge):**
   Specializes to `I_A = I i = V`, `B₁ i = I`, and monomial matrices `(π, σ i)` (`∏ i, σ i a = 1`),
   satisfying `K`-invariance **automatically** via `p₂ := p₁ ∘ π` — directly subsuming `ℤ_d`
   Fourier shifts, `ℤ_2` Walsh flips, and orthogonal/signed-permutation (`rot-90`) gauges!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCGroupGaugeObstruction

open CausalModel GeneralizedQ PartialScope TCSwapProj TCFourierObstruction TCWalshMultiChar

set_option linter.unusedSectionVars false

/-! ### Part 1: Signed Real-Tensor Contractions on `diamondGraph k` -/

section SignedDiamond

/-- Signed `K`-contraction `K(b) = ∑_a p(a) ∏_i B_i(a, b_i)`. -/
def signedK {k : ℕ} {I_A : Type} [Fintype I_A] {I : Fin k → Type}
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (b : ∀ i : Fin k, I i) : ℝ :=
  ∑ a : I_A, p a * ∏ i : Fin k, B i a (b i)

/-- Signed `X_S`-contraction `X_S(a, b_{S^c}) = ∑_{b_S} (∏_{i ∈ S} B_i(a, b_i)) W(b_S, b_{S^c})`. -/
def signedXS {k : ℕ} {I_A : Type} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (S : Finset (Fin k)) (a : I_A) (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i) : ℝ :=
  ∑ bS : (∀ i : S, I i), (∏ i : S, B i.val a (bS i)) * W (mergeSub (I := I) S bS bR)

/-- Signed target contraction `T = ∑_a ∑_b p(a) (∏_i B_i(a, b_i)) W(b)`. -/
def signedT {k : ℕ} {I_A : Type} [Fintype I_A] {I : Fin k → Type} [∀ i, Fintype (I i)]
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ) : ℝ :=
  ∑ a : I_A, ∑ b : (∀ i : Fin k, I i), p a * (∏ i : Fin k, B i a (b i)) * W b

lemma signedT_eq_sum_K {k : ℕ} {I_A : Type} [Fintype I_A] {I : Fin k → Type} [∀ i, Fintype (I i)]
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ) :
    signedT p B W = ∑ b : (∀ i : Fin k, I i), signedK p B b * W b := by
  unfold signedT signedK
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  rw [Finset.sum_mul]

/-- Unconstrained signed real-tensor identifiability on `diamondGraph k` for hypergraph `ℱ`. -/
def SignedDiamondIdentifiable (k : ℕ) (ℱ : Finset (Finset (Fin k))) : Prop :=
  ∀ (I_A : Type) [Fintype I_A] [DecidableEq I_A]
    (I : Fin k → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ),
    (∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b) →
    (∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR) →
    signedT p₁ B₁ W₁ = signedT p₂ B₂ W₂

end SignedDiamond

/-! ### Part 2: Exact `ℤ₂`-Walsh Carrier Lift to Strictly Positive `CausalModel`s -/

section WalshCarrierLift

variable {k : ℕ} {I_A : Type} [Fintype I_A] [DecidableEq I_A] [Nonempty I_A]
variable {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]

/-- Anchor carrier normalization constant `|I_A| · 2^k`. -/
noncomputable def cA (k : ℕ) (I_A : Type) [Fintype I_A] : ℝ :=
  (Fintype.card I_A : ℝ) * (2 : ℝ) ^ k

/-- Branch `i` carrier normalization constant `|I i| · 2`. -/
noncomputable def cB {k : ℕ} (I : Fin k → Type) [∀ i, Fintype (I i)] (i : Fin k) : ℝ :=
  (Fintype.card (I i) : ℝ) * 2

private lemma cA_pos : 0 < cA k I_A := by
  unfold cA
  have h1 : (0 : ℝ) < Fintype.card I_A := Nat.cast_pos.mpr Fintype.card_pos
  positivity

private lemma cB_pos (i : Fin k) : 0 < cB I i := by
  unfold cB
  have h1 : (0 : ℝ) < Fintype.card (I i) := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- Lifted anchor prior on `I_A × (Fin k → Bool)`. -/
noncomputable def aKernL (δ : ℝ) (p : I_A → ℝ) (a : I_A × (Fin k → Bool)) : ℝ :=
  1 / cA k I_A + δ * (∏ i : Fin k, wchi (a.2 i)) * p a.1

/-- Lifted branch kernel on `I i × Bool` given anchor `(a₁, τ)`. -/
noncomputable def bKernL (ε : ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ)
    (a : I_A × (Fin k → Bool)) (i : Fin k) (b : I i × Bool) : ℝ :=
  1 / cB I i + ε * wchi (a.2 i) * wchi b.2 * B i a.1 b.1

/-- Lifted sink kernel on `Bool` given branches `(b_i, s_i)`. -/
noncomputable def wKernL (η : ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (b : ∀ i : Fin k, I i × Bool) (e : Bool) : ℝ :=
  1 / 2 + η * wchi e * (∏ i : Fin k, wchi (b i).2) * W (fun i => (b i).1)

private lemma aKernL_pos {δ : ℝ} {p : I_A → ℝ}
    (hbound : ∀ a₁, |δ * p a₁| < 1 / cA k I_A) (a : I_A × (Fin k → Bool)) :
    0 < aKernL δ p a := by
  unfold aKernL
  have hprod : |∏ i : Fin k, wchi (a.2 i)| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun i _ => abs_wchi _)
  have habs : |δ * (∏ i : Fin k, wchi (a.2 i)) * p a.1| < 1 / cA k I_A := by
    have hrw : δ * (∏ i : Fin k, wchi (a.2 i)) * p a.1 =
        (∏ i : Fin k, wchi (a.2 i)) * (δ * p a.1) := by ring
    rw [hrw, abs_mul, hprod, one_mul]
    exact hbound a.1
  linarith [(abs_lt.mp habs).1]

private lemma bKernL_pos {ε : ℝ} {B : ∀ i : Fin k, I_A → I i → ℝ}
    (hbound : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (a : I_A × (Fin k → Bool)) (i : Fin k) (b : I i × Bool) :
    0 < bKernL ε B a i b := by
  unfold bKernL
  have habs : |ε * wchi (a.2 i) * wchi b.2 * B i a.1 b.1| < 1 / cB I i := by
    have hrw : ε * wchi (a.2 i) * wchi b.2 * B i a.1 b.1 =
        wchi (a.2 i) * wchi b.2 * (ε * B i a.1 b.1) := by ring
    rw [hrw, abs_mul, abs_mul, abs_wchi, abs_wchi, one_mul, one_mul]
    exact hbound i a.1 b.1
  linarith [(abs_lt.mp habs).1]

private lemma wKernL_pos {η : ℝ} {W : (∀ i : Fin k, I i) → ℝ}
    (hbound : ∀ b₁, |η * W b₁| < 1 / 2)
    (b : ∀ i : Fin k, I i × Bool) (e : Bool) :
    0 < wKernL η W b e := by
  unfold wKernL
  have hprod : |∏ i : Fin k, wchi (b i).2| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun i _ => abs_wchi _)
  have habs : |η * wchi e * (∏ i : Fin k, wchi (b i).2) * W (fun i => (b i).1)| < 1 / 2 := by
    have hrw : η * wchi e * (∏ i : Fin k, wchi (b i).2) * W (fun i => (b i).1) =
        wchi e * (∏ i : Fin k, wchi (b i).2) * (η * W (fun i => (b i).1)) := by ring
    rw [hrw, abs_mul, abs_mul, abs_wchi, hprod, one_mul, one_mul]
    exact hbound (fun i => (b i).1)
  linarith [(abs_lt.mp habs).1]

private lemma sum_prod_wchi_zero (hk : 1 ≤ k) :
    ∑ τ : Fin k → Bool, ∏ i : Fin k, wchi (τ i) = 0 := by
  rw [(Fintype.prod_sum (fun (_ : Fin k) (t : Bool) => wchi t)).symm]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) sum_wchi_bool

private lemma aKernL_sum_one (hk : 1 ≤ k) (δ : ℝ) (p : I_A → ℝ) :
    ∑ a : I_A × (Fin k → Bool), aKernL δ p a = 1 := by
  unfold aKernL
  rw [Finset.sum_add_distrib]
  have h1 : ∑ _ : I_A × (Fin k → Bool), (1 / cA k I_A) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have hne : cA k I_A ≠ 0 := ne_of_gt (cA_pos (k := k) (I_A := I_A))
    unfold cA at hne ⊢
    push_cast
    field_simp [hne]
  have h2 : ∑ a : I_A × (Fin k → Bool), δ * (∏ i : Fin k, wchi (a.2 i)) * p a.1 = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro a₁ _
    have hrw : ∀ τ : Fin k → Bool, δ * (∏ i : Fin k, wchi (τ i)) * p a₁ =
        (δ * p a₁) * ∏ i : Fin k, wchi (τ i) := fun _ => by ring
    simp_rw [hrw, ← Finset.mul_sum, sum_prod_wchi_zero hk, mul_zero]
  rw [h1, h2, add_zero]

private lemma bKernL_sum_one (ε : ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ)
    (a : I_A × (Fin k → Bool)) (i : Fin k) :
    ∑ b : I i × Bool, bKernL ε B a i b = 1 := by
  unfold bKernL
  rw [Finset.sum_add_distrib]
  have h1 : ∑ _ : I i × Bool, (1 / cB I i) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    have hne : cB I i ≠ 0 := ne_of_gt (cB_pos (I := I) i)
    unfold cB at hne ⊢
    push_cast
    field_simp [hne]
  have h2 : ∑ b : I i × Bool, ε * wchi (a.2 i) * wchi b.2 * B i a.1 b.1 = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro b₁ _
    have hrw : ∀ s : Bool, ε * wchi (a.2 i) * wchi s * B i a.1 b₁ =
        (ε * wchi (a.2 i) * B i a.1 b₁) * wchi s := fun _ => by ring
    simp_rw [hrw, ← Finset.mul_sum, sum_wchi_bool, mul_zero]
  rw [h1, h2, add_zero]

private lemma wKernL_sum_one (η : ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (b : ∀ i : Fin k, I i × Bool) :
    ∑ e : Bool, wKernL η W b e = 1 := by
  rw [Fintype.sum_bool]
  simp only [wKernL, wchi, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Key Walsh orthogonality identity over `τ : Fin k → Bool` for any subset `U : Finset (Fin k)`. -/
private lemma sum_prod_wchi_subset (U : Finset (Fin k)) :
    ∑ τ : Fin k → Bool, ∏ i ∈ U, wchi (τ i) = if U = ∅ then (2 : ℝ) ^ k else 0 := by
  have hrew : ∀ τ : Fin k → Bool,
      ∏ i ∈ U, wchi (τ i) = ∏ i : Fin k, (if i ∈ U then wchi (τ i) else 1) := by
    intro τ
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext i; simp
  simp_rw [hrew]
  rw [(Fintype.prod_sum (fun (i : Fin k) (t : Bool) => if i ∈ U then wchi t else 1)).symm]
  by_cases hU : U = ∅
  · subst hU
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    norm_cast
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hU)]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp_rw [ite_eq_left_iff.mpr (fun h => absurd hi₀ h)]
    exact sum_wchi_bool

/-- Key complementary Walsh orthogonality over `τ : Fin k → Bool` against full parity `∏ i, wchi (τ i)`. -/
private lemma sum_prod_wchi_full_mul_subset (U : Finset (Fin k)) :
    ∑ τ : Fin k → Bool, (∏ i : Fin k, wchi (τ i)) * (∏ i ∈ U, wchi (τ i)) =
      if U = Finset.univ then (2 : ℝ) ^ k else 0 := by
  have hrew : ∀ τ : Fin k → Bool,
      (∏ i : Fin k, wchi (τ i)) * (∏ i ∈ U, wchi (τ i)) =
        ∏ i ∈ Finset.univ \ U, wchi (τ i) := by
    intro τ
    rw [← Finset.prod_sdiff (Finset.subset_univ U), mul_assoc, ← Finset.prod_mul_distrib]
    have hsq : ∏ i ∈ U, wchi (τ i) * wchi (τ i) = 1 :=
      Finset.prod_eq_one (fun i _ => wchi_mul_self _)
    rw [hsq, mul_one]
  simp_rw [hrew, sum_prod_wchi_subset]
  by_cases hU : U = Finset.univ
  · subst hU; simp
  · have hne : Finset.univ \ U ≠ ∅ := by
      intro h
      exact hU (Finset.Subset.antisymm (Finset.subset_univ U) (Finset.sdiff_eq_empty_iff_subset.mp h))
    simp [hU, hne]

/-- **Exact Closed-Form `K`-Contraction of the Walsh Carrier Lift (ZERO cross-terms!):** -/
lemma sum_K_lift (δ ε : ℝ) (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ)
    (b : ∀ i : Fin k, I i × Bool) :
    ∑ a : I_A × (Fin k → Bool), aKernL δ p a * ∏ i : Fin k, bKernL ε B a i (b i) =
      (∏ i : Fin k, 1 / cB I i) +
      δ * (2 * ε) ^ k * (∏ i : Fin k, wchi (b i).2) * signedK p B (fun i => (b i).1) := by
  have hexp : ∀ (a₁ : I_A) (τ : Fin k → Bool),
      ∏ i : Fin k, bKernL ε B (a₁, τ) i (b i) =
      ∑ U ∈ (Finset.univ : Finset (Fin k)).powerset,
        (∏ j ∈ Finset.univ \ U, 1 / cB I j) *
        (∏ i ∈ U, ε * wchi (b i).2 * B i a₁ (b i).1) *
        (∏ i ∈ U, wchi (τ i)) := by
    intro a₁ τ
    have hcomm : ∀ i : Fin k, bKernL ε B (a₁, τ) i (b i) =
        ε * wchi (τ i) * wchi (b i).2 * B i a₁ (b i).1 + 1 / cB I i := fun i => by
      unfold bKernL; ring
    simp_rw [hcomm]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl; intro U _
    have hfac : ∏ i ∈ U, (ε * wchi (τ i) * wchi (b i).2 * B i a₁ (b i).1) =
        (∏ i ∈ U, ε * wchi (b i).2 * B i a₁ (b i).1) * (∏ i ∈ U, wchi (τ i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; ring
    rw [hfac]; ring
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a₁ : I_A,
      ∑ τ : Fin k → Bool, aKernL δ p (a₁, τ) * ∏ i : Fin k, bKernL ε B (a₁, τ) i (b i) =
      (1 / (Fintype.card I_A : ℝ)) * (∏ i : Fin k, 1 / cB I i) +
      δ * (2 * ε) ^ k * (∏ i : Fin k, wchi (b i).2) * (p a₁ * ∏ i : Fin k, B i a₁ (b i).1) := by
    intro a₁
    simp_rw [aKernL, add_mul, Finset.sum_add_distrib]
    congr 1
    · -- Uniform `1 / cA` part: only `U = ∅` survives!
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (∅ : Finset (Fin k))]
      · simp only [Finset.sdiff_empty, Finset.prod_empty, mul_one, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        have hne : cA k I_A ≠ 0 := ne_of_gt (cA_pos (k := k) (I_A := I_A))
        have hneA : (Fintype.card I_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        unfold cA at hne ⊢
        push_cast; field_simp [hne, hneA]
      · intro U _ hUne
        have hrw : ∀ τ : Fin k → Bool,
            1 / cA k I_A * ((∏ j ∈ Finset.univ \ U, 1 / cB I j) *
              (∏ i ∈ U, ε * wchi (b i).2 * B i a₁ (b i).1) * ∏ i ∈ U, wchi (τ i)) =
            (1 / cA k I_A * ((∏ j ∈ Finset.univ \ U, 1 / cB I j) *
              (∏ i ∈ U, ε * wchi (b i).2 * B i a₁ (b i).1))) * ∏ i ∈ U, wchi (τ i) := fun _ => by ring
        simp_rw [hrw, ← Finset.mul_sum, sum_prod_wchi_subset]
        simp [hUne]
      · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
    · -- Perturbation `δ * (∏ wchi τ) * p a₁` part: only `U = univ` survives!
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
      · have hrw : ∀ τ : Fin k → Bool,
            δ * (∏ i : Fin k, wchi (τ i)) * p a₁ *
              ((∏ j ∈ Finset.univ \ Finset.univ, 1 / cB I j) *
                (∏ i : Fin k, ε * wchi (b i).2 * B i a₁ (b i).1) *
                ∏ i : Fin k, wchi (τ i)) =
            (δ * p a₁ * (∏ i : Fin k, ε * wchi (b i).2 * B i a₁ (b i).1)) *
              ((∏ i : Fin k, wchi (τ i)) * (∏ i : Fin k, wchi (τ i))) := fun τ => by
          simp only [Finset.sdiff_self, Finset.prod_empty, one_mul]; ring
        simp_rw [hrw, ← Finset.mul_sum, sum_prod_wchi_full_mul_subset]
        simp only [↓reduceIte]
        have hprod : ∏ i : Fin k, (ε * wchi (b i).2 * B i a₁ (b i).1) =
            ε ^ k * (∏ i : Fin k, wchi (b i).2) * (∏ i : Fin k, B i a₁ (b i).1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        rw [hprod, mul_pow]; ring
      · intro U _ hUne
        have hrw : ∀ τ : Fin k → Bool,
            δ * (∏ i : Fin k, wchi (τ i)) * p a₁ *
              ((∏ j ∈ Finset.univ \ U, 1 / cB I j) *
                (∏ i ∈ U, ε * wchi (b i).2 * B i a₁ (b i).1) *
                ∏ i ∈ U, wchi (τ i)) =
            (δ * p a₁ * ((∏ j ∈ Finset.univ \ U, 1 / cB I j) *
              (∏ i ∈ U, ε * wchi (b i).2 * B i a₁ (b i).1))) *
              ((∏ i : Fin k, wchi (τ i)) * (∏ i ∈ U, wchi (τ i))) := fun _ => by ring
        simp_rw [hrw, ← Finset.mul_sum, sum_prod_wchi_full_mul_subset]
        simp [hUne]
      · intro h; exact absurd (Finset.mem_powerset_self _) h
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hneA : (Fintype.card I_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hneA]
  · rw [← Finset.mul_sum]; rfl

/-- **Exact Closed-Form `X_S`-Contraction of the Walsh Carrier Lift (ZERO cross-terms!):** -/
lemma sum_XS_lift (ε η : ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (S : Finset (Fin k)) (a : I_A × (Fin k → Bool))
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i × Bool) (e : Bool) :
    ∑ bS : (∀ i : S, I i × Bool),
      (∏ i : S, bKernL ε B a i.val (bS i)) *
        wKernL η W (mergeSub (I := fun i => I i × Bool) S bS bR) e =
    1 / 2 +
    η * wchi e * (2 * ε) ^ S.card * (∏ i : S, wchi (a.2 i.val)) *
      (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
      signedXS B W S a.1 (fun j => (bR j).1) := by
  have hw_split : ∀ bS : (∀ i : S, I i × Bool),
      wKernL η W (mergeSub (I := fun i => I i × Bool) S bS bR) e =
      1 / 2 + η * wchi e * (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
        W (mergeSub (I := I) S (fun i => (bS i).1) (fun j => (bR j).1)) *
        (∏ i : S, wchi (bS i).2) := by
    intro bS
    unfold wKernL
    have hm1 : (fun i : Fin k => (mergeSub (I := fun j => I j × Bool) S bS bR i).1) =
        mergeSub (I := I) S (fun i => (bS i).1) (fun j => (bR j).1) := by
      funext i; by_cases hi : i ∈ S <;> simp [mergeSub, hi]
    have hprod_s : ∏ i : Fin k, wchi (mergeSub (I := fun j => I j × Bool) S bS bR i).2 =
        (∏ i : S, wchi (bS i).2) *
        (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · rw [← Finset.prod_attach S]
        apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
      · rw [← Finset.prod_attach (Finset.univ \ S)]
        apply Finset.prod_congr rfl; intro j _
        have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [mergeSub, hj]
    rw [hm1, hprod_s]; ring
  simp_rw [hw_split, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, ← Fintype.prod_sum]
    have h1 : ∏ i : S, ∑ b : I i.val × Bool, bKernL ε B a i.val b = 1 :=
      Finset.prod_eq_one (fun i _ => bKernL_sum_one ε B a i.val)
    rw [h1, one_mul]
  · let eS : (∀ i : S, I i × Bool) ≃ ((∀ i : S, I i) × (∀ _ : S, Bool)) :=
      { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun f => by funext i; ext <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    have hinner : ∀ bS₁ : (∀ i : S, I i),
        ∑ sS : (∀ _ : S, Bool),
          (∏ i : S, bKernL ε B a i.val (bS₁ i, sS i)) *
          (η * wchi e * (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
            W (mergeSub (I := I) S bS₁ (fun j => (bR j).1)) * (∏ i : S, wchi (sS i))) =
        η * wchi e * (2 * ε) ^ S.card * (∏ i : S, wchi (a.2 i.val)) *
          (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
          ((∏ i : S, B i.val a.1 (bS₁ i)) * W (mergeSub (I := I) S bS₁ (fun j => (bR j).1))) := by
      intro bS₁
      have hpull : ∀ sS : (∀ _ : S, Bool),
          (∏ i : S, bKernL ε B a i.val (bS₁ i, sS i)) *
          (η * wchi e * (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
            W (mergeSub (I := I) S bS₁ (fun j => (bR j).1)) * (∏ i : S, wchi (sS i))) =
          (η * wchi e * (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
            W (mergeSub (I := I) S bS₁ (fun j => (bR j).1))) *
            ∏ i : S, (bKernL ε B a i.val (bS₁ i, sS i) * wchi (sS i)) := fun sS => by
        rw [Finset.prod_mul_distrib]; ring
      simp_rw [hpull, ← Finset.mul_sum]
      rw [(Fintype.prod_sum (fun (i : S) (s : Bool) => bKernL ε B a i.val (bS₁ i, s) * wchi s)).symm]
      have hone : ∀ i : S,
          ∑ s : Bool, bKernL ε B a i.val (bS₁ i, s) * wchi s =
            2 * ε * wchi (a.2 i.val) * B i.val a.1 (bS₁ i) := fun i => by
        rw [Fintype.sum_bool]; unfold bKernL; cases a.2 i.val <;> simp [wchi] <;> ring
      simp_rw [hone, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      ring
    have hinner' : ∀ bS₁ : (∀ i : S, I i),
        ∑ sS : (∀ _ : S, Bool),
          (∏ i : S, bKernL ε B a i.val (eS.symm (bS₁, sS) i)) *
          (η * wchi e * (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
            W (mergeSub (I := I) S (fun i => (eS.symm (bS₁, sS) i).1) (fun j => (bR j).1)) *
            (∏ i : S, wchi (eS.symm (bS₁, sS) i).2)) =
        η * wchi e * (2 * ε) ^ S.card * (∏ i : S, wchi (a.2 i.val)) *
          (∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j).2) *
          ((∏ i : S, B i.val a.1 (bS₁ i)) * W (mergeSub (I := I) S bS₁ (fun j => (bR j).1))) := hinner
    simp_rw [hinner', ← Finset.mul_sum]
    rfl

/-- **Exact Closed-Form Target Contraction of the Walsh Carrier Lift:** -/
lemma sum_T_lift (hk : 1 ≤ k) (δ ε η : ℝ) (p : I_A → ℝ)
    (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ) :
    ∑ b : (∀ i : Fin k, I i × Bool),
      (∑ a : I_A × (Fin k → Bool), aKernL δ p a * ∏ i : Fin k, bKernL ε B a i (b i)) *
        wKernL η W b false =
    1 / 2 + η * δ * (4 * ε) ^ k * signedT p B W := by
  simp_rw [sum_K_lift]
  let eB : (∀ i : Fin k, I i × Bool) ≃ ((∀ i : Fin k, I i) × (Fin k → Bool)) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun f => by funext i; ext <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type]
  have hinner : ∀ b₁ : (∀ i : Fin k, I i),
      ∑ s : Fin k → Bool,
        ((∏ i : Fin k, 1 / cB I i) +
          δ * (2 * ε) ^ k * (∏ i : Fin k, wchi (s i)) * signedK p B b₁) *
        wKernL η W (eB.symm (b₁, s)) false =
      (1 / 2) * (∏ i : Fin k, 1 / (Fintype.card (I i) : ℝ)) +
      η * δ * (4 * ε) ^ k * (signedK p B b₁ * W b₁) := by
    intro b₁
    have hexp : ∀ s : Fin k → Bool,
        ((∏ i : Fin k, 1 / cB I i) +
          δ * (2 * ε) ^ k * (∏ i : Fin k, wchi (s i)) * signedK p B b₁) *
        wKernL η W (eB.symm (b₁, s)) false =
        (1 / 2) * (∏ i : Fin k, 1 / cB I i) +
        ((∏ i : Fin k, 1 / cB I i) * η * W b₁ +
          (1 / 2) * δ * (2 * ε) ^ k * signedK p B b₁) * (∏ i : Fin k, wchi (s i)) +
        η * δ * (2 * ε) ^ k * (signedK p B b₁ * W b₁) := by
      intro s
      have hw : wKernL η W (eB.symm (b₁, s)) false =
          1 / 2 + η * (∏ i : Fin k, wchi (s i)) * W b₁ := by
        simp [wKernL, eB, wchi]
      rw [hw]
      have hsq : (∏ i : Fin k, wchi (s i)) * (∏ i : Fin k, wchi (s i)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one (fun i _ => wchi_mul_self _)
      calc ((∏ i : Fin k, 1 / cB I i) +
            δ * (2 * ε) ^ k * (∏ i : Fin k, wchi (s i)) * signedK p B b₁) *
            (1 / 2 + η * (∏ i : Fin k, wchi (s i)) * W b₁)
          = (1 / 2) * (∏ i : Fin k, 1 / cB I i) +
            ((∏ i : Fin k, 1 / cB I i) * η * W b₁ +
              (1 / 2) * δ * (2 * ε) ^ k * signedK p B b₁) * (∏ i : Fin k, wchi (s i)) +
            η * δ * (2 * ε) ^ k * (signedK p B b₁ * W b₁) *
              ((∏ i : Fin k, wchi (s i)) * (∏ i : Fin k, wchi (s i))) := by ring
        _ = _ := by rw [hsq, mul_one]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_prod_wchi_zero hk, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    congr 1
    · have hcB_prod : ∏ i : Fin k, 1 / cB I i =
          (1 / (2 : ℝ) ^ k) * ∏ i : Fin k, 1 / (Fintype.card (I i) : ℝ) := by
        have h1 : ∀ i : Fin k, 1 / cB I i = (1 / 2) * (1 / (Fintype.card (I i) : ℝ)) := fun i => by
          unfold cB; ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, one_div, inv_pow]
      rw [hcB_prod]; push_cast
      have h2ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2ne]
    · push_cast
      have h4 : (4 * ε) ^ k = (2 : ℝ) ^ k * (2 * ε) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [h4]; ring
  have hinner' : ∀ b₁ : (∀ i : Fin k, I i),
      ∑ s : Fin k → Bool,
        ((∏ i : Fin k, 1 / cB I i) +
          δ * (2 * ε) ^ k * (∏ i : Fin k, wchi (eB.symm (b₁, s) i).2) *
            signedK p B (fun i => (eB.symm (b₁, s) i).1)) *
        wKernL η W (eB.symm (b₁, s)) false =
      (1 / 2) * (∏ i : Fin k, 1 / (Fintype.card (I i) : ℝ)) +
      η * δ * (4 * ε) ^ k * (signedK p B b₁ * W b₁) := hinner
  simp_rw [hinner', Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
    have hprod_card : ((∏ i : Fin k, Fintype.card (I i) : ℕ) : ℝ) *
        (∏ i : Fin k, 1 / (Fintype.card (I i) : ℝ)) = 1 := by
      rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one (fun i _ => ?_)
      have hne : (Fintype.card (I i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hne]
    calc ((∏ i : Fin k, Fintype.card (I i) : ℕ) : ℝ) *
          (1 / 2 * ∏ i : Fin k, 1 / (Fintype.card (I i) : ℝ))
        = (1 / 2) * (((∏ i : Fin k, Fintype.card (I i) : ℕ) : ℝ) *
            (∏ i : Fin k, 1 / (Fintype.card (I i) : ℝ))) := by ring
      _ = 1 / 2 := by rw [hprod_card, mul_one]
  · rw [← Finset.mul_sum, signedT_eq_sum_K]

/-- Lifted `ObsDomain` on `diamondGraph k`:
- `0` (`A`): `I_A × (Fin k → Bool)`
- `1..k` (`B_i`): `I i × Bool`
- `k + 1` (`E`): `Bool`. -/
noncomputable def liftDom (k : ℕ) (I_A : Type) [Fintype I_A] [DecidableEq I_A] [Nonempty I_A]
    (I : Fin k → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] :
    ObsDomain (Fin (k + 2)) where
  Dom v :=
    if hv0 : v.val = 0 then I_A × (Fin k → Bool)
    else if hvE : v.val = k + 1 then Bool
    else I ⟨v.val - 1, by omega⟩ × Bool
  fin v := by
    by_cases hv0 : v.val = 0
    · rw [dif_pos hv0]; infer_instance
    · by_cases hvE : v.val = k + 1
      · rw [dif_neg hv0, dif_pos hvE]; infer_instance
      · rw [dif_neg hv0, dif_neg hvE]; infer_instance
  dec v := by
    by_cases hv0 : v.val = 0
    · rw [dif_pos hv0]; infer_instance
    · by_cases hvE : v.val = k + 1
      · rw [dif_neg hv0, dif_pos hvE]; infer_instance
      · rw [dif_neg hv0, dif_neg hvE]; infer_instance
  nonempty v := by
    by_cases hv0 : v.val = 0
    · rw [dif_pos hv0]; infer_instance
    · by_cases hvE : v.val = k + 1
      · rw [dif_neg hv0, dif_pos hvE]; exact ⟨false⟩
      · rw [dif_neg hv0, dif_neg hvE]; infer_instance

private lemma cast_cast_eq' {α β : Type} (h1 : α = β) (h2 : β = α) (x : α) :
    cast h2 (cast h1 x) = x := by subst h1; rfl

private lemma cast_eq_inj' {α β : Type} {h : α = β} {x y : α} (heq : cast h x = cast h y) :
    x = y := by subst h; exact heq

private lemma cast_equivCast_symm' {α β : Type} (h1 : α = β) (h2 : α = β) (x : β) :
    cast h2 ((Equiv.cast h1).symm x) = x := by subst h1; rfl

private lemma liftDom_vA : (liftDom k I_A I).Dom (vA k) = (I_A × (Fin k → Bool)) := by
  dsimp only [liftDom]; rw [dif_pos (by simp [vA])]

private lemma liftDom_vE : (liftDom k I_A I).Dom (vE k) = Bool := by
  dsimp only [liftDom]; rw [dif_neg (by simp [vE]), dif_pos (by simp [vE])]

private lemma liftDom_vB (i : Fin k) : (liftDom k I_A I).Dom (vB i) = (I i × Bool) := by
  dsimp only [liftDom]
  rw [dif_neg (by simp [vB]), dif_neg (by simp [vB]; omega)]
  have hi : (⟨(vB i).val - 1, by simp [vB]⟩ : Fin k) = i := Fin.ext (by simp [vB])
  rw [hi]

private def getAL (o : ObsAssign (liftDom k I_A I)) : I_A × (Fin k → Bool) :=
  cast liftDom_vA (o (vA k))

private def getBL (o : ObsAssign (liftDom k I_A I)) (i : Fin k) : I i × Bool :=
  cast (liftDom_vB i) (o (vB i))

private def getEL (o : ObsAssign (liftDom k I_A I)) : Bool :=
  cast liftDom_vE (o (vE k))

private def mkAssignL (a : I_A × (Fin k → Bool)) (b : ∀ i : Fin k, I i × Bool) (e : Bool) :
    ObsAssign (liftDom k I_A I) := fun v =>
  if hv0 : v.val = 0 then cast (by dsimp only [liftDom]; simp only [hv0, ↓reduceDIte]) a
  else if hvE : v.val = k + 1 then
    cast (by dsimp only [liftDom]; simp only [hv0, ↓reduceDIte]; simp only [hvE, ↓reduceDIte]) e
  else
    let i : Fin k := ⟨v.val - 1, by omega⟩
    cast (by
      have hv : v = vB i := Fin.ext (by simp [vB, i]; omega)
      rw [hv]; exact (liftDom_vB i).symm) (b i)

private lemma getAL_mkAssignL (a : I_A × (Fin k → Bool)) (b : ∀ i : Fin k, I i × Bool) (e : Bool) :
    getAL (mkAssignL a b e) = a := by
  unfold getAL mkAssignL
  simp only [vA, ↓reduceDIte]
  exact cast_cast_eq' _ _ a

private lemma getBL_mkAssignL (a : I_A × (Fin k → Bool)) (b : ∀ i : Fin k, I i × Bool) (e : Bool)
    (i : Fin k) : getBL (mkAssignL a b e) i = b i := by
  unfold getBL mkAssignL
  have h1 : (vB i).val ≠ 0 := by simp [vB]
  have h2 : (vB i).val ≠ k + 1 := by simp [vB]; omega
  simp only [h1, h2, ↓reduceDIte]
  exact cast_cast_eq' _ _ (b i)

private lemma getEL_mkAssignL (a : I_A × (Fin k → Bool)) (b : ∀ i : Fin k, I i × Bool) (e : Bool) :
    getEL (mkAssignL a b e) = e := by
  unfold getEL mkAssignL
  have h1 : (vE k).val ≠ 0 := by simp [vE]
  have h2 : (vE k).val = k + 1 := by simp [vE]
  simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
  exact cast_cast_eq' _ _ e

private noncomputable def assignEquivL :
    ObsAssign (liftDom k I_A I) ≃
      ((I_A × (Fin k → Bool)) × (∀ i : Fin k, I i × Bool) × Bool) where
  toFun o := (getAL o, getBL o, getEL o)
  invFun p := mkAssignL p.1 p.2.1 p.2.2
  left_inv o := by
    funext v
    by_cases hv0 : v.val = 0
    · have hv : v = vA k := Fin.ext hv0
      subst hv
      exact cast_eq_inj' (h := liftDom_vA) (getAL_mkAssignL (getAL o) (getBL o) (getEL o))
    · by_cases hvE : v.val = k + 1
      · have hv : v = vE k := Fin.ext hvE
        subst hv
        exact cast_eq_inj' (h := liftDom_vE) (getEL_mkAssignL (getAL o) (getBL o) (getEL o))
      · let i : Fin k := ⟨v.val - 1, by omega⟩
        have hv : v = vB i := Fin.ext (by simp [vB, i]; omega)
        rw [hv]
        exact cast_eq_inj' (h := liftDom_vB i) (getBL_mkAssignL (getAL o) (getBL o) (getEL o) i)
  right_inv := fun ⟨a, b, e⟩ =>
    Prod.ext (getAL_mkAssignL a b e)
      (Prod.ext (funext (getBL_mkAssignL a b e)) (getEL_mkAssignL a b e))

/-- Build a strictly positive `CausalModel` on `diamondGraph k` from any bounded signed tensor. -/
noncomputable def walshLiftModel (hk : 1 ≤ k) (δ ε η : ℝ)
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (hbp : ∀ a₁, |δ * p a₁| < 1 / cA k I_A)
    (hbB : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (hbW : ∀ b₁, |η * W b₁| < 1 / 2) :
    CausalModel (diamondGraph k) (liftDom k I_A I) where
  DomU u := u.elim
  finU u := u.elim
  decU u := u.elim
  nonemptyU u := u.elim
  pU u := u.elim
  pU_nonneg u := u.elim
  pU_sum_one u := u.elim
  pV v obs _ :=
    if hv0 : v.val = 0 then aKernL (k := k) δ p (cast (by dsimp only [liftDom]; rw [dif_pos hv0]) (obs v))
    else if hvE : v.val = k + 1 then wKernL η W (getBL obs) (getEL obs)
    else bKernL ε B (getAL obs) ⟨v.val - 1, by omega⟩
      (cast (by dsimp only [liftDom]; rw [dif_neg hv0, dif_neg hvE]) (obs v))
  pV_nonneg v obs _ := by
    by_cases hv0 : v.val = 0
    · rw [dif_pos hv0]; exact le_of_lt (aKernL_pos hbp _)
    · by_cases hvE : v.val = k + 1
      · rw [dif_neg hv0, dif_pos hvE]; exact le_of_lt (wKernL_pos hbW _ _)
      · rw [dif_neg hv0, dif_neg hvE]; exact le_of_lt (bKernL_pos hbB _ _ _)
  pV_sum_one v obs _ := by
    by_cases hv0 : v.val = 0
    · simp_rw [dif_pos hv0]
      have heq_dom : (liftDom k I_A I).Dom v = (I_A × (Fin k → Bool)) := by
        dsimp only [liftDom]; rw [dif_pos hv0]
      rw [← Equiv.sum_comp (Equiv.cast heq_dom).symm]
      have hstep : ∀ a : I_A × (Fin k → Bool),
          aKernL (k := k) δ p (cast (by dsimp only [liftDom]; rw [dif_pos hv0])
            (Function.update obs v ((Equiv.cast heq_dom).symm a) v)) = aKernL (k := k) δ p a := fun a => by
        simp only [Function.update_self]; congr 1; exact cast_equivCast_symm' _ _ a
      simp_rw [hstep]
      exact aKernL_sum_one hk δ p
    · by_cases hvE : v.val = k + 1
      · simp_rw [dif_neg hv0, dif_pos hvE]
        have heq_dom : (liftDom k I_A I).Dom v = Bool := by
          dsimp only [liftDom]; rw [dif_neg hv0, dif_pos hvE]
        have hv_eq : v = vE k := Fin.ext hvE
        rw [← Equiv.sum_comp (Equiv.cast heq_dom).symm]
        have hstep : ∀ e : Bool,
            wKernL η W (getBL (Function.update obs v ((Equiv.cast heq_dom).symm e)))
              (getEL (Function.update obs v ((Equiv.cast heq_dom).symm e))) =
            wKernL η W (getBL obs) e := fun e => by
          congr 1
          · funext i
            have hne : vB i ≠ v := fun h => by have := congrArg Fin.val h; simp [vB] at this; omega
            simp [getBL, Function.update_of_ne hne]
          · subst hv_eq; simp only [getEL, Function.update_self]; exact cast_equivCast_symm' _ _ e
        simp_rw [hstep]
        exact wKernL_sum_one η W (getBL obs)
      · simp_rw [dif_neg hv0, dif_neg hvE]
        have heq_dom : (liftDom k I_A I).Dom v = (I ⟨v.val - 1, by omega⟩ × Bool) := by
          dsimp only [liftDom]; rw [dif_neg hv0, dif_neg hvE]
        rw [← Equiv.sum_comp (Equiv.cast heq_dom).symm]
        have hstep : ∀ x : I ⟨v.val - 1, by omega⟩ × Bool,
            bKernL ε B (getAL (Function.update obs v ((Equiv.cast heq_dom).symm x)))
              ⟨v.val - 1, by omega⟩
              (cast (by dsimp only [liftDom]; rw [dif_neg hv0, dif_neg hvE])
                (Function.update obs v ((Equiv.cast heq_dom).symm x) v)) =
            bKernL ε B (getAL obs) ⟨v.val - 1, by omega⟩ x := fun x => by
          have hneA : vA k ≠ v := fun h => hv0 (by simpa [vA] using congrArg Fin.val h.symm)
          simp only [getAL, Function.update_of_ne hneA, Function.update_self]
          congr 1; exact cast_equivCast_symm' _ _ x
        simp_rw [hstep]
        exact bKernL_sum_one ε B (getAL obs) ⟨v.val - 1, by omega⟩
  pV_local v o₁ o₂ _ _ ho hpa _ := by
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceDIte, ho]
    · by_cases hvE : v.val = k + 1
      · simp only [hv0, ↓reduceDIte]; simp only [hvE, ↓reduceDIte]
        have hB : getBL o₁ = getBL o₂ := by
          funext i
          have hdir : (diamondGraph k).dir (vB i) v := by
            simp [diamondGraph, diamondDir, vB, hvE]
          simp [getBL, hpa (vB i) hdir]
        have hE : getEL o₁ = getEL o₂ := by
          have hv_eq : v = vE k := Fin.ext hvE
          subst hv_eq; simp [getEL, ho]
        rw [hB, hE]
      · simp only [hv0, hvE, ↓reduceDIte]
        have hA : getAL o₁ = getAL o₂ := by
          have hdir : (diamondGraph k).dir (vA k) v := by
            simp [diamondGraph, diamondDir, vA]; omega
          simp [getAL, hpa (vA k) hdir]
        rw [hA, ho]

private lemma walshLiftModel_isPositive (hk : 1 ≤ k) (δ ε η : ℝ)
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (hbp : ∀ a₁, |δ * p a₁| < 1 / cA k I_A)
    (hbB : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (hbW : ∀ b₁, |η * W b₁| < 1 / 2) :
    (walshLiftModel hk δ ε η p B W hbp hbB hbW).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  rw [Fintype.sum_unique]
  have hpu : (∏ u : Empty, (walshLiftModel hk δ ε η p B W hbp hbB hbW).pU u (Empty.elim u)) = 1 :=
    Finset.prod_empty
  have hdef : (default : ∀ u : Empty, (walshLiftModel hk δ ε η p B W hbp hbB hbW).DomU u) =
      fun u => u.elim := funext (fun u => u.elim)
  rw [hdef, hpu, mul_one]
  refine Finset.prod_pos (fun v _ => ?_)
  dsimp only [walshLiftModel]
  by_cases hv0 : v.val = 0
  · rw [dif_pos hv0]; exact aKernL_pos hbp _
  · by_cases hvE : v.val = k + 1
    · rw [dif_neg hv0, dif_pos hvE]; exact wKernL_pos hbW _ _
    · rw [dif_neg hv0, dif_neg hvE]; exact bKernL_pos hbB _ _ _

private lemma Q_walshLiftModel (hk : 1 ≤ k) (δ ε η : ℝ)
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (hbp : ∀ a₁, |δ * p a₁| < 1 / cA k I_A)
    (hbB : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (hbW : ∀ b₁, |η * W b₁| < 1 / 2)
    (P : Finset (Fin (k + 2))) (a : I_A × (Fin k → Bool)) (b : ∀ i : Fin k, I i × Bool) (e : Bool) :
    (walshLiftModel hk δ ε η p B W hbp hbB hbW).Q P (mkAssignL a b e) =
      (if vA k ∈ P then aKernL δ p a else 1) *
      (∏ i : Fin k, if vB i ∈ P then bKernL ε B a i (b i) else 1) *
      (if vE k ∈ P then wKernL η W b e else 1) := by
  let M := walshLiftModel hk δ ε η p B W hbp hbB hbW
  change M.Q P (mkAssignL a b e) = _
  unfold CausalModel.Q
  rw [Fintype.sum_unique]
  have hdef : (default : ∀ u : Empty, M.DomU u) = fun u => u.elim := funext (fun u => u.elim)
  rw [hdef, Fintype.prod_empty, mul_one]
  let f : Fin (k + 2) → ℝ := fun v =>
    if v ∈ P then M.pV v (mkAssignL a b e) (fun u => u.elim) else 1
  have hprod_eq : ∏ v ∈ P, M.pV v (mkAssignL a b e) (fun u => u.elim) =
      ∏ v : Fin (k + 2), f v := by
    simp only [f, Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1; ext v; simp
  rw [hprod_eq]
  have huniv : (Finset.univ : Finset (Fin (k + 2))) = insert (vA k) (insert (vE k) (branchSet k)) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, branchSet, Finset.mem_image, true_and, true_iff]
    by_cases hv0 : v.val = 0
    · left; exact Fin.ext hv0
    · by_cases hvE : v.val = k + 1
      · right; left; exact Fin.ext hvE
      · right; right; exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  have hA_not : vA k ∉ insert (vE k) (branchSet k) := by
    simp only [Finset.mem_insert, branchSet, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun h => by have := congrArg Fin.val h; simp [vA, vE] at this, fun i h => ?_⟩
    have := congrArg Fin.val h; simp [vA, vB] at this
  have hE_not : vE k ∉ branchSet k := by
    simp only [branchSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h; have := congrArg Fin.val h; simp [vE, vB] at this; omega
  have hvB_inj : Function.Injective (vB (k := k)) := fun i j h => by
    have := congrArg Fin.val h; simp [vB] at this; exact Fin.ext this
  rw [huniv, Finset.prod_insert hA_not, Finset.prod_insert hE_not, branchSet,
    Finset.prod_image (fun i _ j _ h => hvB_inj h)]
  have hfA : f (vA k) = if vA k ∈ P then aKernL δ p a else 1 := by
    dsimp only [f, M, walshLiftModel]
    by_cases h : vA k ∈ P
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      simp only [vA, ↓reduceDIte]
      exact congrArg (aKernL δ p) (getAL_mkAssignL a b e)
    · simp [h]
  have hfE : f (vE k) = if vE k ∈ P then wKernL η W b e else 1 := by
    dsimp only [f, M, walshLiftModel]
    by_cases h : vE k ∈ P
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      have h1 : (vE k).val ≠ 0 := by simp [vE]
      have h2 : (vE k).val = k + 1 := by simp [vE]
      simp only [h1, ↓reduceDIte]; simp only [h2, ↓reduceDIte]
      rw [funext (getBL_mkAssignL a b e), getEL_mkAssignL]
    · simp [h]
  have hfB : ∀ i : Fin k, f (vB i) = if vB i ∈ P then bKernL ε B a i (b i) else 1 := fun i => by
    dsimp only [f, M, walshLiftModel]
    by_cases h : vB i ∈ P
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      have h1 : (vB i).val ≠ 0 := by simp [vB]
      have h2 : (vB i).val ≠ k + 1 := by simp [vB]; omega
      simp only [h1, h2, ↓reduceDIte, getAL_mkAssignL]
      exact congrArg (bKernL ε B a i) (getBL_mkAssignL a b e i)
    · simp [h]
  rw [hfA, hfE]; simp_rw [hfB]; ring

/-- Evaluate `QXY (branchSet k) {vE k}` on `walshLiftModel`. -/
private lemma QXY_K_walshLiftModel (hk : 1 ≤ k) (δ ε η : ℝ)
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (hbp : ∀ a₁, |δ * p a₁| < 1 / cA k I_A)
    (hbB : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (hbW : ∀ b₁, |η * W b₁| < 1 / 2)
    (obs : ObsAssign (liftDom k I_A I)) :
    (walshLiftModel hk δ ε η p B W hbp hbB hbW).QXY (branchSet k) {vE k} obs =
      ∑ a : I_A × (Fin k → Bool), aKernL δ p a * ∏ i : Fin k, bKernL ε B a i (getBL obs i) := by
  let b0 := getBL obs
  let e0 := getEL obs
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (assignEquivL (k := k) (I_A := I_A) (I := I)).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b0]
  · rw [Finset.sum_eq_single e0]
    · have hag : AgreeOn (branchSet k ∪ {vE k}) (mkAssignL a b0 e0) obs := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvB | hvE
        · rcases Finset.mem_image.mp hvB with ⟨i, _, rfl⟩
          have hget : getBL (mkAssignL a b0 e0) i = getBL obs i := getBL_mkAssignL a b0 e0 i
          exact cast_eq_inj' hget
        · rw [Finset.mem_singleton.mp hvE]
          have hget : getEL (mkAssignL a b0 e0) = getEL obs := getEL_mkAssignL a b0 e0
          exact cast_eq_inj' hget
      change (if AgreeOn (branchSet k ∪ {vE k}) (mkAssignL a b0 e0) obs then
        (walshLiftModel hk δ ε η p B W hbp hbB hbW).Q (Finset.univ \ {vE k}) (mkAssignL a b0 e0) else 0) = _
      rw [ite_eq_left_iff.mpr (fun h => absurd hag h), Q_walshLiftModel]
      have hA_in : vA k ∈ Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by simp [vA, vE]
      have hE_not : vE k ∉ Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by simp
      have hB_in : ∀ i : Fin k, vB i ∈ Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := fun i => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
        intro h; have := congrArg Fin.val h; simp [vB, vE] at this; omega
      simp [hA_in, hE_not, hB_in, b0]
    · intro e _ hne
      have hnot : ¬ AgreeOn (branchSet k ∪ {vE k}) (mkAssignL a b0 e) obs := fun hag => by
        apply hne
        have := hag (vE k) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
        have hget : getEL (mkAssignL a b0 e) = getEL obs := by simp [getEL, this]
        rwa [getEL_mkAssignL] at hget
      exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
    · intro h; exact absurd (Finset.mem_univ e0) h
  · intro b _ hne
    apply Finset.sum_eq_zero; intro e _
    have hnot : ¬ AgreeOn (branchSet k ∪ {vE k}) (mkAssignL a b e) obs := fun hag => by
      apply hne; funext i
      have := hag (vB i) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
      have hget : getBL (mkAssignL a b e) i = getBL obs i := by simp [getBL, this]
      rwa [getBL_mkAssignL] at hget
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ b0) h

/-- Evaluate `QXY {vE k} (univ \ (S.image vB ∪ {vE k}))` on `walshLiftModel`. -/
private lemma QXY_XS_walshLiftModel (hk : 1 ≤ k) (δ ε η : ℝ)
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (hbp : ∀ a₁, |δ * p a₁| < 1 / cA k I_A)
    (hbB : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (hbW : ∀ b₁, |η * W b₁| < 1 / 2)
    (S : Finset (Fin k)) (obs : ObsAssign (liftDom k I_A I)) :
    (walshLiftModel hk δ ε η p B W hbp hbB hbW).QXY {vE k}
      (Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})) obs =
      ∑ bS : (∀ i : S, I i × Bool),
        (∏ i : S, bKernL ε B (getAL obs) i.val (bS i)) *
        wKernL η W (mergeSub (I := fun i => I i × Bool) S bS (fun j => getBL obs j.val)) (getEL obs) := by
  let a0 := getAL obs
  let b0 := getBL obs
  let e0 := getEL obs
  set Y_S := Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})
  have hvB_inj : Function.Injective (vB (k := k)) := fun i j h => by
    have := congrArg Fin.val h; simp [vB] at this; exact Fin.ext this
  have hP_eq : Finset.univ \ Y_S = S.image (vB (k := k)) ∪ {vE k} := by
    simp [Y_S, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  have hA_in_Y : vA k ∈ Y_S := by
    simp only [Y_S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, not_or, not_exists]
    refine ⟨fun i ⟨_, h⟩ => by have := congrArg Fin.val h; simp [vA, vB] at this,
      fun h => by have := congrArg Fin.val h; simp [vA, vE] at this⟩
  have hB_notS_in_Y : ∀ j : Fin k, j ∉ S → vB j ∈ Y_S := fun j hj => by
    simp only [Y_S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, not_or, not_exists]
    refine ⟨fun i ⟨hiS, h⟩ => hj (hvB_inj h ▸ hiS),
      fun h => by have := congrArg Fin.val h; simp [vB, vE] at this; omega⟩
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (assignEquivL (k := k) (I_A := I_A) (I := I)).symm,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a0]
  · rw [Fintype.sum_prod_type, ← Equiv.sum_comp (splitPi (I := fun i => I i × Bool) S).symm,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro bS _
    let bR0 : ∀ j : (Finset.univ \ S : Finset (Fin k)), I j × Bool := fun j => b0 j.val
    rw [Finset.sum_eq_single bR0]
    · rw [Finset.sum_eq_single e0]
      · have hag : AgreeOn ({vE k} ∪ Y_S)
            (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR0) e0) obs := by
          intro v hv
          by_cases hv0 : v.val = 0
          · have hvA : v = vA k := Fin.ext hv0
            subst hvA; exact cast_eq_inj' (getAL_mkAssignL a0 _ e0)
          · by_cases hvE : v.val = k + 1
            · have hve : v = vE k := Fin.ext hvE
              subst hve; exact cast_eq_inj' (getEL_mkAssignL a0 _ e0)
            · let j : Fin k := ⟨v.val - 1, by omega⟩
              have hvj : v = vB j := Fin.ext (by simp [vB, j]; omega)
              rw [hvj]
              have hjNotS : j ∉ S := by
                intro hjS
                rw [hvj] at hv
                rcases Finset.mem_union.mp hv with hvE' | hvY
                · have := congrArg Fin.val (Finset.mem_singleton.mp hvE'); simp [vB, vE] at this; omega
                · exact (Finset.mem_sdiff.mp hvY).2
                    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjS, rfl⟩))
              have hget : getBL (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR0) e0) j =
                  getBL obs j := by
                rw [getBL_mkAssignL]; simp [mergeSub, hjNotS, bR0, b0]
              exact cast_eq_inj' hget
        change (if AgreeOn ({vE k} ∪ Y_S)
            (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR0) e0) obs then
          (walshLiftModel hk δ ε η p B W hbp hbB hbW).Q (Finset.univ \ Y_S)
            (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR0) e0) else 0) = _
        rw [ite_eq_left_iff.mpr (fun h => absurd hag h), hP_eq, Q_walshLiftModel]
        have hA_not : vA k ∉ S.image (vB (k := k)) ∪ {vE k} := (Finset.mem_sdiff.mp hA_in_Y).2
        have hE_in : vE k ∈ S.image (vB (k := k)) ∪ {vE k} :=
          Finset.mem_union_right _ (Finset.mem_singleton_self _)
        have hB_iff : ∀ i : Fin k, vB i ∈ S.image (vB (k := k)) ∪ {vE k} ↔ i ∈ S := fun i => by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro (⟨j, hjS, hij⟩ | h)
            · exact hvB_inj hij ▸ hjS
            · have := congrArg Fin.val h; simp [vB, vE] at this; omega
          · intro hiS; exact Or.inl ⟨i, hiS, rfl⟩
        simp only [hA_not, hE_in, ↓reduceIte, one_mul, hB_iff]
        congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
          show Finset.univ.filter (fun i : Fin k => i ∈ S) = S from by ext i; simp,
          ← Finset.prod_attach S]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        simp [mergeSub, i.2, a0]
      · intro e _ hne
        have hnot : ¬ AgreeOn ({vE k} ∪ Y_S)
            (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR0) e) obs := fun hag => by
          apply hne
          have := hag (vE k) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          have hget : getEL (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR0) e) =
              getEL obs := by simp [getEL, this]
          rwa [getEL_mkAssignL] at hget
        exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
      · intro h; exact absurd (Finset.mem_univ e0) h
    · intro bR _ hne
      apply Finset.sum_eq_zero; intro e _
      have hnot : ¬ AgreeOn ({vE k} ∪ Y_S)
          (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR) e) obs := fun hag => by
        apply hne; funext j
        have hjNotS : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
        have := hag (vB j.val) (Finset.mem_union_right _ (hB_notS_in_Y j.val hjNotS))
        have hget : getBL (mkAssignL a0 (mergeSub (I := fun i => I i × Bool) S bS bR) e) j.val =
            getBL obs j.val := by simp [getBL, this]
        rw [getBL_mkAssignL] at hget
        simpa [mergeSub, hjNotS, bR0, b0] using hget
      exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
    · intro h; exact absurd (Finset.mem_univ bR0) h
  · intro a _ hne
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero; intro b _
    apply Finset.sum_eq_zero; intro e _
    have hnot : ¬ AgreeOn ({vE k} ∪ Y_S) (mkAssignL a b e) obs := fun hag => by
      apply hne
      have := hag (vA k) (Finset.mem_union_right _ hA_in_Y)
      have hget : getAL (mkAssignL a b e) = getAL obs := by simp [getAL, this]
      rwa [getAL_mkAssignL] at hget
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ a0) h

/-- Evaluate target `QXY {vE k} ∅` at `obs` with `getEL obs = false` on `walshLiftModel`. -/
private lemma QXY_T_walshLiftModel (hk : 1 ≤ k) (δ ε η : ℝ)
    (p : I_A → ℝ) (B : ∀ i : Fin k, I_A → I i → ℝ) (W : (∀ i : Fin k, I i) → ℝ)
    (hbp : ∀ a₁, |δ * p a₁| < 1 / cA k I_A)
    (hbB : ∀ i a₁ b₁, |ε * B i a₁ b₁| < 1 / cB I i)
    (hbW : ∀ b₁, |η * W b₁| < 1 / 2)
    (obs : ObsAssign (liftDom k I_A I)) (he : getEL obs = false) :
    (walshLiftModel hk δ ε η p B W hbp hbB hbW).QXY {vE k} ∅ obs =
      1 / 2 + η * δ * (4 * ε) ^ k * signedT p B W := by
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (assignEquivL (k := k) (I_A := I_A) (I := I)).symm,
    Fintype.sum_prod_type]
  have hinner : ∀ a : I_A × (Fin k → Bool),
      ∑ p' : (∀ i : Fin k, I i × Bool) × Bool,
        (if AgreeOn ({vE k} ∪ ∅) (mkAssignL a p'.1 p'.2) obs then
          (walshLiftModel hk δ ε η p B W hbp hbB hbW).Q (Finset.univ \ ∅) (mkAssignL a p'.1 p'.2) else 0) =
      ∑ b : (∀ i : Fin k, I i × Bool),
        aKernL δ p a * (∏ i : Fin k, bKernL ε B a i (b i)) * wKernL η W b false := by
    intro a
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single false]
    · have hag : AgreeOn ({vE k} ∪ ∅) (mkAssignL a b false) obs := by
        intro v hv
        rw [Finset.union_empty, Finset.mem_singleton] at hv
        subst hv
        have hget : getEL (mkAssignL a b false) = getEL obs := by rw [getEL_mkAssignL, he]
        exact cast_eq_inj' hget
      rw [ite_eq_left_iff.mpr (fun h => absurd hag h), Finset.sdiff_empty, Q_walshLiftModel]
      simp only [Finset.mem_univ, ↓reduceIte]
    · intro e _ hne
      have hnot : ¬ AgreeOn ({vE k} ∪ ∅) (mkAssignL a b e) obs := fun hag => by
        apply hne
        have := hag (vE k) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        have hget : getEL (mkAssignL a b e) = getEL obs := by simp [getEL, this]
        rw [getEL_mkAssignL, he] at hget; exact hget
      exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
    · intro h; exact absurd (Finset.mem_univ false) h
  have hinner' : ∀ a : I_A × (Fin k → Bool),
      ∑ p' : (∀ i : Fin k, I i × Bool) × Bool,
        (if AgreeOn ({vE k} ∪ ∅) (assignEquivL.symm (a, p')) obs then
          (walshLiftModel hk δ ε η p B W hbp hbB hbW).Q (Finset.univ \ ∅)
            (assignEquivL.symm (a, p')) else 0) =
      ∑ b : (∀ i : Fin k, I i × Bool),
        aKernL δ p a * (∏ i : Fin k, bKernL ε B a i (b i)) * wKernL η W b false := hinner
  simp_rw [hinner']
  rw [Finset.sum_comm]
  have hpull : ∀ b : (∀ i : Fin k, I i × Bool),
      ∑ a : I_A × (Fin k → Bool),
        aKernL δ p a * (∏ i : Fin k, bKernL ε B a i (b i)) * wKernL η W b false =
      (∑ a : I_A × (Fin k → Bool), aKernL δ p a * ∏ i : Fin k, bKernL ε B a i (b i)) *
        wKernL η W b false := fun _ => (Finset.sum_mul _ _ _).symm
  simp_rw [hpull]
  exact sum_T_lift hk δ ε η p B W

end WalshCarrierLift

/-! ### Part 3: Headline Signed-to-Positive & Equivalence Theorems -/

section EquivalenceTheorems

/-- **HEADLINE THEOREM 1 — Universal Signed-to-Positive Walsh Carrier Lift (`signed_twin_to_positive_diamond`):**
For EVERY `k ≥ 1`, EVERY premise hypergraph `ℱ` with `∅ ∉ ℱ`, EVERY finite types `I_A` and
`I : Fin k → Type`, and ANY unconstrained signed real tensors `(p₁, B₁, W₁)` vs `(p₂, B₂, W₂)`:
if `K₁ = K₂`, `X_{S,1} = X_{S,2}` (`∀ S ∈ ℱ`), and `T₁ ≠ T₂`, then
`¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅`! -/
theorem signed_twin_to_positive_diamond {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ B₂ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b)
    (hX : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR)
    (hT : signedT p₁ B₁ W₁ ≠ signedT p₂ B₂ W₂) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  have hneA : Nonempty I_A := by
    by_contra h
    have : IsEmpty I_A := not_nonempty_iff.mp h
    apply hT; unfold signedT; simp
  have hneI : ∀ i : Fin k, Nonempty (I i) := by
    intro i; by_contra h
    have : IsEmpty (I i) := not_nonempty_iff.mp h
    have : IsEmpty (∀ j : Fin k, I j) := ⟨fun f => isEmptyElim (f i)⟩
    apply hT; unfold signedT; simp
  let Mp : ℝ := (∑ a : I_A, (|p₁ a| + |p₂ a|)) + 1
  let MB : ℝ := (∑ i : Fin k, ∑ a : I_A, ∑ b : I i, (|B₁ i a b| + |B₂ i a b|)) + 1
  let MW : ℝ := (∑ b : (∀ i : Fin k, I i), (|W₁ b| + |W₂ b|)) + 1
  let cBmax : ℝ := (∑ i : Fin k, cB I i) + 1
  have hMp_pos : 0 < Mp := by
    have : 0 ≤ ∑ a : I_A, (|p₁ a| + |p₂ a|) := Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hMB_pos : 0 < MB := by
    have : 0 ≤ ∑ i : Fin k, ∑ a : I_A, ∑ b : I i, (|B₁ i a b| + |B₂ i a b|) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
    linarith
  have hMW_pos : 0 < MW := by
    have : 0 ≤ ∑ b : (∀ i : Fin k, I i), (|W₁ b| + |W₂ b|) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hcBmax_gt : ∀ i : Fin k, cB I i < cBmax := fun i => by
    have hle : cB I i ≤ ∑ j : Fin k, cB I j :=
      Finset.single_le_sum (fun j _ => le_of_lt (cB_pos j)) (Finset.mem_univ i)
    linarith
  have hcBmax_pos : 0 < cBmax := lt_trans (cB_pos ⟨0, hk⟩) (hcBmax_gt ⟨0, hk⟩)
  let δ : ℝ := 1 / (2 * cA k I_A * Mp)
  let ε : ℝ := 1 / (2 * cBmax * MB)
  let η : ℝ := 1 / (4 * MW)
  have hcA_pos' : 0 < cA k I_A := cA_pos (k := k) (I_A := I_A)
  have hδ_pos : 0 < δ := by positivity
  have hε_pos : 0 < ε := by positivity
  have hη_pos : 0 < η := by positivity
  have hbp1 : ∀ a₁, |δ * p₁ a₁| < 1 / cA k I_A := fun a₁ => by
    rw [abs_mul, abs_of_pos hδ_pos]
    have hle : |p₁ a₁| ≤ ∑ a : I_A, (|p₁ a| + |p₂ a|) :=
      le_trans (le_add_of_nonneg_right (abs_nonneg (p₂ a₁)))
        (Finset.single_le_sum (f := fun a => |p₁ a| + |p₂ a|) (fun _ _ => by positivity) (Finset.mem_univ a₁))
    have hlt : |p₁ a₁| < Mp := by linarith
    calc δ * |p₁ a₁| < δ * Mp := mul_lt_mul_of_pos_left hlt hδ_pos
      _ = 1 / (2 * cA k I_A) := by unfold δ; field_simp
      _ < 1 / cA k I_A := by
        have : 1 / (2 * cA k I_A) = (1 / 2) * (1 / cA k I_A) := by ring
        rw [this]; linarith [one_div_pos.mpr hcA_pos']
  have hbp2 : ∀ a₁, |δ * p₂ a₁| < 1 / cA k I_A := fun a₁ => by
    rw [abs_mul, abs_of_pos hδ_pos]
    have hle : |p₂ a₁| ≤ ∑ a : I_A, (|p₁ a| + |p₂ a|) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg (p₁ a₁)))
        (Finset.single_le_sum (f := fun a => |p₁ a| + |p₂ a|) (fun _ _ => by positivity) (Finset.mem_univ a₁))
    have hlt : |p₂ a₁| < Mp := by linarith
    calc δ * |p₂ a₁| < δ * Mp := mul_lt_mul_of_pos_left hlt hδ_pos
      _ = 1 / (2 * cA k I_A) := by unfold δ; field_simp
      _ < 1 / cA k I_A := by
        have : 1 / (2 * cA k I_A) = (1 / 2) * (1 / cA k I_A) := by ring
        rw [this]; linarith [one_div_pos.mpr hcA_pos']
  have hbB1 : ∀ i a₁ b₁, |ε * B₁ i a₁ b₁| < 1 / cB I i := fun i a₁ b₁ => by
    rw [abs_mul, abs_of_pos hε_pos]
    have h1 : |B₁ i a₁ b₁| ≤ ∑ b : I i, (|B₁ i a₁ b| + |B₂ i a₁ b|) :=
      le_trans (le_add_of_nonneg_right (abs_nonneg (B₂ i a₁ b₁)))
        (Finset.single_le_sum (f := fun b => |B₁ i a₁ b| + |B₂ i a₁ b|) (fun _ _ => by positivity) (Finset.mem_univ b₁))
    have h2 : ∑ b : I i, (|B₁ i a₁ b| + |B₂ i a₁ b|) ≤
        ∑ a : I_A, ∑ b : I i, (|B₁ i a b| + |B₂ i a b|) :=
      Finset.single_le_sum (f := fun a => ∑ b : I i, (|B₁ i a b| + |B₂ i a b|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ a₁)
    have h3 : ∑ a : I_A, ∑ b : I i, (|B₁ i a b| + |B₂ i a b|) ≤
        ∑ j : Fin k, ∑ a : I_A, ∑ b : I j, (|B₁ j a b| + |B₂ j a b|) :=
      Finset.single_le_sum (f := fun j => ∑ a : I_A, ∑ b : I j, (|B₁ j a b| + |B₂ j a b|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
        (Finset.mem_univ i)
    have hlt : |B₁ i a₁ b₁| < MB := by linarith
    calc ε * |B₁ i a₁ b₁| < ε * MB := mul_lt_mul_of_pos_left hlt hε_pos
      _ = 1 / (2 * cBmax) := by unfold ε; field_simp
      _ < 1 / cB I i := by
        have hpos_i : 0 < cB I i := cB_pos i
        have hlt2 : cB I i < 2 * cBmax := by linarith [hcBmax_gt i]
        exact one_div_lt_one_div_of_lt hpos_i hlt2
  have hbB2 : ∀ i a₁ b₁, |ε * B₂ i a₁ b₁| < 1 / cB I i := fun i a₁ b₁ => by
    rw [abs_mul, abs_of_pos hε_pos]
    have h1 : |B₂ i a₁ b₁| ≤ ∑ b : I i, (|B₁ i a₁ b| + |B₂ i a₁ b|) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg (B₁ i a₁ b₁)))
        (Finset.single_le_sum (f := fun b => |B₁ i a₁ b| + |B₂ i a₁ b|) (fun _ _ => by positivity) (Finset.mem_univ b₁))
    have h2 : ∑ b : I i, (|B₁ i a₁ b| + |B₂ i a₁ b|) ≤
        ∑ a : I_A, ∑ b : I i, (|B₁ i a b| + |B₂ i a b|) :=
      Finset.single_le_sum (f := fun a => ∑ b : I i, (|B₁ i a b| + |B₂ i a b|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ a₁)
    have h3 : ∑ a : I_A, ∑ b : I i, (|B₁ i a b| + |B₂ i a b|) ≤
        ∑ j : Fin k, ∑ a : I_A, ∑ b : I j, (|B₁ j a b| + |B₂ j a b|) :=
      Finset.single_le_sum (f := fun j => ∑ a : I_A, ∑ b : I j, (|B₁ j a b| + |B₂ j a b|))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
        (Finset.mem_univ i)
    have hlt : |B₂ i a₁ b₁| < MB := by linarith
    calc ε * |B₂ i a₁ b₁| < ε * MB := mul_lt_mul_of_pos_left hlt hε_pos
      _ = 1 / (2 * cBmax) := by unfold ε; field_simp
      _ < 1 / cB I i := by
        have hpos_i : 0 < cB I i := cB_pos i
        have hlt2 : cB I i < 2 * cBmax := by linarith [hcBmax_gt i]
        exact one_div_lt_one_div_of_lt hpos_i hlt2
  have hbW1 : ∀ b₁, |η * W₁ b₁| < 1 / 2 := fun b₁ => by
    rw [abs_mul, abs_of_pos hη_pos]
    have hle : |W₁ b₁| ≤ ∑ b : (∀ i : Fin k, I i), (|W₁ b| + |W₂ b|) :=
      le_trans (le_add_of_nonneg_right (abs_nonneg (W₂ b₁)))
        (Finset.single_le_sum (f := fun b => |W₁ b| + |W₂ b|) (fun _ _ => by positivity) (Finset.mem_univ b₁))
    have hlt : |W₁ b₁| < MW := by linarith
    calc η * |W₁ b₁| < η * MW := mul_lt_mul_of_pos_left hlt hη_pos
      _ = 1 / 4 := by unfold η; field_simp
      _ < 1 / 2 := by norm_num
  have hbW2 : ∀ b₁, |η * W₂ b₁| < 1 / 2 := fun b₁ => by
    rw [abs_mul, abs_of_pos hη_pos]
    have hle : |W₂ b₁| ≤ ∑ b : (∀ i : Fin k, I i), (|W₁ b| + |W₂ b|) :=
      le_trans (le_add_of_nonneg_left (abs_nonneg (W₁ b₁)))
        (Finset.single_le_sum (f := fun b => |W₁ b| + |W₂ b|) (fun _ _ => by positivity) (Finset.mem_univ b₁))
    have hlt : |W₂ b₁| < MW := by linarith
    calc η * |W₂ b₁| < η * MW := mul_lt_mul_of_pos_left hlt hη_pos
      _ = 1 / 4 := by unfold η; field_simp
      _ < 1 / 2 := by norm_num
  intro hid
  let M₁ := walshLiftModel hk δ ε η p₁ B₁ W₁ hbp1 hbB1 hbW1
  let M₂ := walshLiftModel hk δ ε η p₂ B₂ W₂ hbp2 hbB2 hbW2
  have hpos₁ : M₁.IsPositive := walshLiftModel_isPositive hk δ ε η p₁ B₁ W₁ hbp1 hbB1 hbW1
  have hpos₂ : M₂.IsPositive := walshLiftModel_isPositive hk δ ε η p₂ B₂ W₂ hbp2 hbB2 hbW2
  have heq : ∀ q ∈ diamondPremises k ℱ, ∀ obs, M₁.QXY q.1 q.2 obs = M₂.QXY q.1 q.2 obs := by
    intro q hq obs
    simp only [diamondPremises, Finset.mem_insert, Finset.mem_image] at hq
    rcases hq with rfl | ⟨S, hS, rfl⟩
    · rw [QXY_K_walshLiftModel, QXY_K_walshLiftModel, sum_K_lift, sum_K_lift, hK]
    · rw [QXY_XS_walshLiftModel, QXY_XS_walshLiftModel, sum_XS_lift, sum_XS_lift, hX S hS]
  let obs0 : ObsAssign (liftDom k I_A I) :=
    mkAssignL (Classical.arbitrary I_A, fun _ => false)
      (fun i => (Classical.arbitrary (I i), false)) false
  have hTarget := hid (liftDom k I_A I) M₁ M₂ hpos₁ hpos₂ heq obs0
  have he0 : getEL obs0 = false := getEL_mkAssignL _ _ false
  rw [QXY_T_walshLiftModel hk δ ε η p₁ B₁ W₁ hbp1 hbB1 hbW1 obs0 he0,
      QXY_T_walshLiftModel hk δ ε η p₂ B₂ W₂ hbp2 hbB2 hbW2 obs0 he0] at hTarget
  have hcoeff_ne : η * δ * (4 * ε) ^ k ≠ 0 := by positivity
  have hmul : η * δ * (4 * ε) ^ k * signedT p₁ B₁ W₁ = η * δ * (4 * ε) ^ k * signedT p₂ B₂ W₂ := by
    linarith
  exact hT (mul_left_cancel₀ hcoeff_ne hmul)

/-- **HEADLINE THEOREM 2 — Exact Equivalence Between Positive-Model and Signed-Tensor Identifiability
on ALL `k`-Branch Diamonds (`diamond_PGIdentifiable_iff_signedTensorID`):**
For EVERY `k ≥ 1` and EVERY hypergraph `ℱ` with `∅ ∉ ℱ`, positivity and stochastic normalization
give ZERO additional identifiability power on `diamondGraph k`! -/
theorem diamond_PGIdentifiable_iff_signedTensorID {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      SignedDiamondIdentifiable k ℱ := by
  constructor
  · intro hid I_A _ _ I _ _ p₁ p₂ B₁ B₂ W₁ W₂ hK hX
    by_contra hT
    exact signed_twin_to_positive_diamond hk ℱ p₁ p₂ B₁ B₂ W₁ W₂ hK hX hT hid
  · intro hSigned D M₁ M₂ _ _ heq obs
    let I_A := D.Dom (vA k)
    let I : Fin k → Type := fun i => D.Dom (vB i)
    let mkObs : I_A → (∀ i : Fin k, I i) → D.Dom (vE k) → ObsAssign D := fun a b e v =>
      if hv0 : v.val = 0 then cast (congrArg D.Dom (Fin.ext hv0 : v = vA k).symm) a
      else if hvE : v.val = k + 1 then cast (congrArg D.Dom (Fin.ext hvE : v = vE k).symm) e
      else cast (congrArg D.Dom (Fin.ext (by simp [vB]; omega) : vB ⟨v.val - 1, by omega⟩ = v))
        (b ⟨v.val - 1, by omega⟩)
    have hmkA : ∀ a b e, mkObs a b e (vA k) = a := fun a b e => by
      dsimp only [mkObs]; rw [dif_pos (by simp [vA])]; rfl
    have hmkE : ∀ a b e, mkObs a b e (vE k) = e := fun a b e => by
      dsimp only [mkObs]; rw [dif_neg (by simp [vE]), dif_pos (by simp [vE])]; rfl
    have hmkB : ∀ a b e (i : Fin k), mkObs a b e (vB i) = b i := fun a b e i => by
      dsimp only [mkObs]
      rw [dif_neg (by simp [vB]), dif_neg (by simp [vB]; omega)]
      have hi : (⟨(vB i).val - 1, by simp [vB]⟩ : Fin k) = i := Fin.ext (by simp [vB])
      cases hi; rfl
    let eObs : ObsAssign D ≃ (I_A × (∀ i : Fin k, I i) × D.Dom (vE k)) :=
      { toFun := fun o => (o (vA k), fun i => o (vB i), o (vE k))
        invFun := fun t => mkObs t.1 t.2.1 t.2.2
        left_inv := fun o => by
          funext v
          by_cases hv0 : v.val = 0
          · have hv : v = vA k := Fin.ext hv0; subst hv; exact hmkA _ _ _
          · by_cases hvE : v.val = k + 1
            · have hv : v = vE k := Fin.ext hvE; subst hv; exact hmkE _ _ _
            · let i : Fin k := ⟨v.val - 1, by omega⟩
              have hv : v = vB i := Fin.ext (by simp [vB, i]; omega)
              rw [hv]; exact hmkB _ _ _ i
        right_inv := fun ⟨a, b, e⟩ =>
          Prod.ext (hmkA a b e) (Prod.ext (funext (hmkB a b e)) (hmkE a b e)) }
    let e0 := obs (vE k)
    let p₁ : I_A → ℝ := fun a => M₁.pV (vA k) (mkObs a (fun i => obs (vB i)) e0) (fun u => u.elim)
    let p₂ : I_A → ℝ := fun a => M₂.pV (vA k) (mkObs a (fun i => obs (vB i)) e0) (fun u => u.elim)
    let B₁ : ∀ i : Fin k, I_A → I i → ℝ := fun i a bi =>
      M₁.pV (vB i) (mkObs a (Function.update (fun j => obs (vB j)) i bi) e0) (fun u => u.elim)
    let B₂ : ∀ i : Fin k, I_A → I i → ℝ := fun i a bi =>
      M₂.pV (vB i) (mkObs a (Function.update (fun j => obs (vB j)) i bi) e0) (fun u => u.elim)
    let W₁ : (∀ i : Fin k, I i) → ℝ := fun b => M₁.pV (vE k) (mkObs (obs (vA k)) b e0) (fun u => u.elim)
    let W₂ : (∀ i : Fin k, I i) → ℝ := fun b => M₂.pV (vE k) (mkObs (obs (vA k)) b e0) (fun u => u.elim)
    have hQ_eval : ∀ (M : CausalModel (diamondGraph k) D) (P : Finset (Fin (k + 2))) a b e,
        M.Q P (mkObs a b e) =
          (if vA k ∈ P then M.pV (vA k) (mkObs a (fun i => obs (vB i)) e0) (fun u => u.elim) else 1) *
          (∏ i : Fin k, if vB i ∈ P then
            M.pV (vB i) (mkObs a (Function.update (fun j => obs (vB j)) i (b i)) e0) (fun u => u.elim) else 1) *
          (if vE k ∈ P then M.pV (vE k) (mkObs (obs (vA k)) b e) (fun u => u.elim) else 1) := by
      intro M P a b e
      unfold CausalModel.Q
      rw [Fintype.sum_unique]
      have hdef : (default : ∀ u : Empty, M.DomU u) = fun u => u.elim := funext (fun u => u.elim)
      rw [hdef, Fintype.prod_empty, mul_one]
      let f : Fin (k + 2) → ℝ := fun v => if v ∈ P then M.pV v (mkObs a b e) (fun u => u.elim) else 1
      have hpeq : ∏ v ∈ P, M.pV v (mkObs a b e) (fun u => u.elim) = ∏ v : Fin (k + 2), f v := by
        simp only [f, Finset.prod_ite, Finset.prod_const_one, mul_one]; congr 1; ext v; simp
      rw [hpeq]
      have huniv : (Finset.univ : Finset (Fin (k + 2))) = insert (vA k) (insert (vE k) (branchSet k)) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_insert, branchSet, Finset.mem_image, true_and, true_iff]
        by_cases hv0 : v.val = 0
        · left; exact Fin.ext hv0
        · by_cases hvE : v.val = k + 1
          · right; left; exact Fin.ext hvE
          · right; right; exact ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
      have hA_not : vA k ∉ insert (vE k) (branchSet k) := by
        simp only [Finset.mem_insert, branchSet, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        refine ⟨fun h => by have := congrArg Fin.val h; simp [vA, vE] at this, fun i h => ?_⟩
        have := congrArg Fin.val h; simp [vA, vB] at this
      have hE_not : vE k ∉ branchSet k := by
        simp only [branchSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i h; have := congrArg Fin.val h; simp [vE, vB] at this; omega
      have hvB_inj : Function.Injective (vB (k := k)) := fun i j h => by
        have := congrArg Fin.val h; simp [vB] at this; exact Fin.ext this
      rw [huniv, Finset.prod_insert hA_not, Finset.prod_insert hE_not, branchSet,
        Finset.prod_image (fun i _ j _ h => hvB_inj h)]
      have hlocA : M.pV (vA k) (mkObs a b e) (fun u => u.elim) =
          M.pV (vA k) (mkObs a (fun i => obs (vB i)) e0) (fun u => u.elim) := by
        refine M.pV_local (vA k) _ _ _ _ (by rw [hmkA a b e, hmkA a (fun i => obs (vB i)) e0])
          (fun w hw => ?_) (fun u => u.elim)
        simp [diamondGraph, diamondDir, vA] at hw
      have hlocB : ∀ i : Fin k, M.pV (vB i) (mkObs a b e) (fun u => u.elim) =
          M.pV (vB i) (mkObs a (Function.update (fun j => obs (vB j)) i (b i)) e0) (fun u => u.elim) := by
        intro i
        refine M.pV_local (vB i) _ _ _ _
          (by rw [hmkB a b e i, hmkB a (Function.update (fun j => obs (vB j)) i (b i)) e0 i, Function.update_self])
          (fun w hw => ?_) (fun u => u.elim)
        simp only [diamondGraph, diamondDir, vB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hw
        have hw0 : w = vA k := Fin.ext (by simp only [vA]; rcases hw with ⟨⟨h1, _⟩, _⟩ | ⟨_, h2⟩ <;> omega)
        subst hw0; rw [hmkA a b e, hmkA a (Function.update (fun j => obs (vB j)) i (b i)) e0]
      have hlocE : M.pV (vE k) (mkObs a b e) (fun u => u.elim) =
          M.pV (vE k) (mkObs (obs (vA k)) b e) (fun u => u.elim) := by
        refine M.pV_local (vE k) _ _ _ _ (by rw [hmkE a b e, hmkE (obs (vA k)) b e])
          (fun w hw => ?_) (fun u => u.elim)
        simp only [diamondGraph, diamondDir, vE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hw
        have hwb : 1 ≤ w.val ∧ w.val ≤ k := by rcases hw with ⟨⟨_, _⟩, h⟩ | ⟨h, _⟩ <;> omega
        let j : Fin k := ⟨w.val - 1, by omega⟩
        have hwj : w = vB j := Fin.ext (by simp [vB, j]; omega)
        rw [hwj, hmkB, hmkB]
      dsimp only [f]
      simp_rw [hlocA, hlocB, hlocE]; ring
    have hK_eq : ∀ b, signedK p₁ B₁ b = signedK p₂ B₂ b := by
      intro b
      have hQ := heq (branchSet k, {vE k}) (Finset.mem_insert_self _ _) (mkObs (obs (vA k)) b e0)
      have heval : ∀ (M : CausalModel (diamondGraph k) D),
          M.QXY (branchSet k) {vE k} (mkObs (obs (vA k)) b e0) =
          ∑ a : I_A, M.pV (vA k) (mkObs a (fun i => obs (vB i)) e0) (fun u => u.elim) *
            ∏ i : Fin k, M.pV (vB i) (mkObs a (Function.update (fun j => obs (vB j)) i (b i)) e0) (fun u => u.elim) := by
        intro M
        unfold CausalModel.QXY
        rw [Finset.sum_filter, ← Equiv.sum_comp eObs.symm, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro a _
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single e0]
          · have hag : AgreeOn (branchSet k ∪ {vE k}) (mkObs a b e0) (mkObs (obs (vA k)) b e0) := by
              intro v hv
              rcases Finset.mem_union.mp hv with hvB | hvE
              · rcases Finset.mem_image.mp hvB with ⟨i, _, rfl⟩; rw [hmkB, hmkB]
              · rw [Finset.mem_singleton.mp hvE, hmkE, hmkE]
            change (if AgreeOn (branchSet k ∪ {vE k}) (mkObs a b e0) (mkObs (obs (vA k)) b e0) then
              M.Q (Finset.univ \ {vE k}) (mkObs a b e0) else 0) = _
            rw [ite_eq_left_iff.mpr (fun h => absurd hag h), hQ_eval]
            have hA_in : vA k ∈ Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by simp [vA, vE]
            have hE_not : vE k ∉ Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := by simp
            have hB_in : ∀ i : Fin k, vB i ∈ Finset.univ \ ({vE k} : Finset (Fin (k + 2))) := fun i => by
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
              intro h; have := congrArg Fin.val h; simp [vB, vE] at this; omega
            simp [hA_in, hE_not, hB_in]
          · intro e _ hne
            have hnot : ¬ AgreeOn (branchSet k ∪ {vE k}) (mkObs a b e) (mkObs (obs (vA k)) b e0) := fun hag => by
              have := hag (vE k) (Finset.mem_union_right _ (Finset.mem_singleton_self _))
              rw [hmkE, hmkE] at this; exact hne this
            exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
          · intro h; exact absurd (Finset.mem_univ e0) h
        · intro b' _ hne
          apply Finset.sum_eq_zero; intro e _
          have hnot : ¬ AgreeOn (branchSet k ∪ {vE k}) (mkObs a b' e) (mkObs (obs (vA k)) b e0) := fun hag => by
            apply hne; funext i
            have := hag (vB i) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
            rwa [hmkB, hmkB] at this
          exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [heval M₁, heval M₂] at hQ
      exact hQ
    have hX_eq : ∀ S ∈ ℱ, ∀ a bR, signedXS B₁ W₁ S a bR = signedXS B₂ W₂ S a bR := by
      intro S hS a bR
      set Y_S := Finset.univ \ (S.image (vB (k := k)) ∪ {vE k})
      have hvB_inj : Function.Injective (vB (k := k)) := fun i j h => by
        have := congrArg Fin.val h; simp [vB] at this; exact Fin.ext this
      have hP_eq : Finset.univ \ Y_S = S.image (vB (k := k)) ∪ {vE k} := by
        simp [Y_S, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
      have hA_in_Y : vA k ∈ Y_S := by
        simp only [Y_S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton, not_or, not_exists]
        refine ⟨fun i ⟨_, h⟩ => by have := congrArg Fin.val h; simp [vA, vB] at this,
          fun h => by have := congrArg Fin.val h; simp [vA, vE] at this⟩
      have hB_notS_in_Y : ∀ j : Fin k, j ∉ S → vB j ∈ Y_S := fun j hj => by
        simp only [Y_S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_singleton, not_or, not_exists]
        refine ⟨fun i ⟨hiS, h⟩ => hj (hvB_inj h ▸ hiS),
          fun h => by have := congrArg Fin.val h; simp [vB, vE] at this; omega⟩
      let b0 : ∀ i : Fin k, I i := mergeSub (I := I) S (fun i => obs (vB i.val)) bR
      have hQ := heq ({vE k}, Y_S)
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩)) (mkObs a b0 e0)
      have heval : ∀ (M : CausalModel (diamondGraph k) D),
          M.QXY {vE k} Y_S (mkObs a b0 e0) =
          ∑ bS : (∀ i : S, I i),
            (∏ i : S, M.pV (vB i.val) (mkObs a (Function.update (fun j => obs (vB j)) i.val (bS i)) e0) (fun u => u.elim)) *
            M.pV (vE k) (mkObs (obs (vA k)) (mergeSub (I := I) S bS bR) e0) (fun u => u.elim) := by
        intro M
        unfold CausalModel.QXY
        rw [Finset.sum_filter, ← Equiv.sum_comp eObs.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single a]
        · rw [Fintype.sum_prod_type, ← Equiv.sum_comp (splitPi (I := I) S).symm, Fintype.sum_prod_type]
          apply Finset.sum_congr rfl; intro bS _
          rw [Finset.sum_eq_single bR]
          · rw [Finset.sum_eq_single e0]
            · have hag : AgreeOn ({vE k} ∪ Y_S) (mkObs a (mergeSub (I := I) S bS bR) e0) (mkObs a b0 e0) := by
                intro v hv
                by_cases hv0 : v.val = 0
                · have hvA : v = vA k := Fin.ext hv0; subst hvA; rw [hmkA, hmkA]
                · by_cases hvE : v.val = k + 1
                  · have hve : v = vE k := Fin.ext hvE; subst hve; rw [hmkE, hmkE]
                  · let j : Fin k := ⟨v.val - 1, by omega⟩
                    have hvj : v = vB j := Fin.ext (by simp [vB, j]; omega)
                    rw [hvj]
                    have hjNotS : j ∉ S := by
                      intro hjS
                      rw [hvj] at hv
                      rcases Finset.mem_union.mp hv with hvE' | hvY
                      · have := congrArg Fin.val (Finset.mem_singleton.mp hvE'); simp [vB, vE] at this; omega
                      · exact (Finset.mem_sdiff.mp hvY).2
                          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hjS, rfl⟩))
                    rw [hmkB, hmkB]; simp [mergeSub, hjNotS, b0]
              change (if AgreeOn ({vE k} ∪ Y_S) (mkObs a (mergeSub (I := I) S bS bR) e0) (mkObs a b0 e0) then
                M.Q (Finset.univ \ Y_S) (mkObs a (mergeSub (I := I) S bS bR) e0) else 0) = _
              rw [ite_eq_left_iff.mpr (fun h => absurd hag h), hP_eq, hQ_eval]
              have hA_not : vA k ∉ S.image (vB (k := k)) ∪ {vE k} := (Finset.mem_sdiff.mp hA_in_Y).2
              have hE_in : vE k ∈ S.image (vB (k := k)) ∪ {vE k} :=
                Finset.mem_union_right _ (Finset.mem_singleton_self _)
              have hB_iff : ∀ i : Fin k, vB i ∈ S.image (vB (k := k)) ∪ {vE k} ↔ i ∈ S := fun i => by
                simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
                constructor
                · rintro (⟨j, hjS, hij⟩ | h)
                  · exact hvB_inj hij ▸ hjS
                  · have := congrArg Fin.val h; simp [vB, vE] at this; omega
                · intro hiS; exact Or.inl ⟨i, hiS, rfl⟩
              simp only [hA_not, hE_in, ↓reduceIte, one_mul, hB_iff]
              congr 1
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
                show Finset.univ.filter (fun i : Fin k => i ∈ S) = S from by ext i; simp,
                ← Finset.prod_attach S]
              refine Finset.prod_congr rfl (fun i _ => ?_)
              simp [mergeSub, i.2]
            · intro e _ hne
              have hnot : ¬ AgreeOn ({vE k} ∪ Y_S) (mkObs a (mergeSub (I := I) S bS bR) e) (mkObs a b0 e0) := fun hag => by
                have := hag (vE k) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
                rw [hmkE, hmkE] at this; exact hne this
              exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
            · intro h; exact absurd (Finset.mem_univ e0) h
          · intro bR' _ hne
            apply Finset.sum_eq_zero; intro e _
            have hnot : ¬ AgreeOn ({vE k} ∪ Y_S) (mkObs a (mergeSub (I := I) S bS bR') e) (mkObs a b0 e0) := fun hag => by
              apply hne; funext j
              have hjNotS : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
              have := hag (vB j.val) (Finset.mem_union_right _ (hB_notS_in_Y j.val hjNotS))
              rw [hmkB, hmkB] at this
              simpa [mergeSub, hjNotS, b0] using this
            exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
          · intro h; exact absurd (Finset.mem_univ bR) h
        · intro a' _ hne
          rw [Fintype.sum_prod_type]
          apply Finset.sum_eq_zero; intro b _
          apply Finset.sum_eq_zero; intro e _
          have hnot : ¬ AgreeOn ({vE k} ∪ Y_S) (mkObs a' b e) (mkObs a b0 e0) := fun hag => by
            have := hag (vA k) (Finset.mem_union_right _ hA_in_Y)
            rw [hmkA, hmkA] at this; exact hne this
          exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [heval M₁, heval M₂] at hQ
      exact hQ
    have hT_eval : ∀ (M : CausalModel (diamondGraph k) D),
        M.QXY {vE k} ∅ obs =
        ∑ a : I_A, ∑ b : (∀ i : Fin k, I i),
          M.pV (vA k) (mkObs a (fun i => obs (vB i)) e0) (fun u => u.elim) *
          (∏ i : Fin k, M.pV (vB i) (mkObs a (Function.update (fun j => obs (vB j)) i (b i)) e0) (fun u => u.elim)) *
          M.pV (vE k) (mkObs (obs (vA k)) b e0) (fun u => u.elim) := by
      intro M
      unfold CausalModel.QXY
      rw [Finset.sum_filter, ← Equiv.sum_comp eObs.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro a _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_eq_single e0]
      · have hag : AgreeOn ({vE k} ∪ ∅) (mkObs a b e0) obs := by
          intro v hv; rw [Finset.union_empty, Finset.mem_singleton] at hv
          subst hv; exact hmkE a b e0
        change (if AgreeOn ({vE k} ∪ ∅) (mkObs a b e0) obs then
          M.Q (Finset.univ \ ∅) (mkObs a b e0) else 0) = _
        rw [ite_eq_left_iff.mpr (fun h => absurd hag h), Finset.sdiff_empty, hQ_eval]
        simp only [Finset.mem_univ, ↓reduceIte]
      · intro e _ hne
        have hnot : ¬ AgreeOn ({vE k} ∪ ∅) (mkObs a b e) obs := fun hag => by
          have := hag (vE k) (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          rw [hmkE] at this; exact hne this
        exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
      · intro h; exact absurd (Finset.mem_univ e0) h
    rw [hT_eval M₁, hT_eval M₂]
    exact hSigned I_A I p₁ p₂ B₁ B₂ W₁ W₂ hK_eq hX_eq

end EquivalenceTheorems

/-! ### Part 4: Universal Linear / Group-Gauge & Monomial Intertwiner Obstruction Engine -/

section GroupGaugeEngine

/-- Apply linear gauge operators `G i : Matrix (I i) (I i) ℝ` to branch `i`'s matrix `B i`:
`(gaugeBranch B G i) a b = ∑ b', B i a b' * G i b' b`. -/
def gaugeBranch {k : ℕ} {I_A : Type} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (B : ∀ i : Fin k, I_A → I i → ℝ) (G : ∀ i : Fin k, Matrix (I i) (I i) ℝ) :
    ∀ i : Fin k, I_A → I i → ℝ :=
  fun i a b => ∑ b' : I i, B i a b' * G i b' b

/-- `S`-leg intertwiner action of gauge matrices `G` on a sink tensor `W`:
`(gaugeAct G S W) b = ∑_{b'_S} (∏_{i ∈ S} G i (b i) (b'_S i)) * W (mergeSub S b'_S b_{S^c})`. -/
def gaugeAct {k : ℕ} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (G : ∀ i : Fin k, Matrix (I i) (I i) ℝ) (S : Finset (Fin k))
    (W : (∀ i : Fin k, I i) → ℝ) (b : ∀ i : Fin k, I i) : ℝ :=
  ∑ b'S : (∀ i : S, I i),
    (∏ i : S, G i.val (b i.val) (b'S i)) *
      W (mergeSub (I := I) S b'S (fun j => b j.val))

/-- Adjointness of `gaugeBranch` and `gaugeAct`: contracting `B · G` against `W` along `S`
equals contracting `B` against `gaugeAct G S W` along `S`! -/
lemma signedXS_gaugeBranch_eq {k : ℕ} {I_A : Type} {I : Fin k → Type} [∀ i, Fintype (I i)]
    (B : ∀ i : Fin k, I_A → I i → ℝ) (G : ∀ i : Fin k, Matrix (I i) (I i) ℝ)
    (W : (∀ i : Fin k, I i) → ℝ) (S : Finset (Fin k)) (a : I_A)
    (bR : ∀ i : (Finset.univ \ S : Finset (Fin k)), I i) :
    signedXS (gaugeBranch B G) W S a bR = signedXS B (gaugeAct G S W) S a bR := by
  unfold signedXS gaugeBranch gaugeAct
  have hL : ∀ bS : (∀ i : S, I i),
      (∏ i : S, ∑ b' : I i.val, B i.val a b' * G i.val b' (bS i)) * W (mergeSub (I := I) S bS bR) =
      ∑ b'S : (∀ i : S, I i),
        (∏ i : S, B i.val a (b'S i)) * (∏ i : S, G i.val (b'S i) (bS i)) * W (mergeSub (I := I) S bS bR) := by
    intro bS
    rw [Fintype.prod_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b'S _
    rw [Finset.prod_mul_distrib]
  simp_rw [hL]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b'S _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro bS _
  have hm : ∀ i : S, mergeSub (I := I) S b'S bR i.val = b'S i := fun i => by simp [mergeSub, i.2]
  have hmR : (fun j : (Finset.univ \ S : Finset (Fin k)) => mergeSub (I := I) S b'S bR j.val) = bR := by
    funext j; have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2; simp [mergeSub, hj]
  simp_rw [hm, hmR]; ring

/-- **HEADLINE THEOREM 3 — General Linear-Gauge / Intertwiner Non-Identifiability Theorem
(`not_PGIdentifiable_of_linear_gauge`):**
Given ANY linear gauge operators `G : ∀ i : Fin k, Matrix (I i) (I i) ℝ` on a signed base model
`(p₁, B₁, W₁)` with transformed `(p₂, B₂ := gaugeBranch B₁ G, W₂)`:
if `K` is invariant, every `S ∈ ℱ` intertwines `W₂` to `W₁` on `B₁` (in particular, if
`gaugeAct G S W₂ = W₁`!), and the target holonomy `⟨K₁, W₁ - W₂⟩ ≠ 0`, then
`¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅`! -/
theorem not_PGIdentifiable_of_linear_gauge {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (p₁ p₂ : I_A → ℝ) (B₁ : ∀ i : Fin k, I_A → I i → ℝ)
    (G : ∀ i : Fin k, Matrix (I i) (I i) ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ (gaugeBranch B₁ G) b)
    (hIntertwine : ∀ S ∈ ℱ, ∀ a bR,
      signedXS B₁ W₁ S a bR = signedXS B₁ (gaugeAct G S W₂) S a bR)
    (hHolonomy : ∑ b : (∀ i : Fin k, I i), signedK p₁ B₁ b * (W₁ b - W₂ b) ≠ 0) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  refine signed_twin_to_positive_diamond hk ℱ p₁ p₂ B₁ (gaugeBranch B₁ G) W₁ W₂ hK
    (fun S hS a bR => by rw [signedXS_gaugeBranch_eq]; exact hIntertwine S hS a bR) ?_
  rw [signedT_eq_sum_K, signedT_eq_sum_K]
  intro heq
  apply hHolonomy
  have hK2 : ∑ b : (∀ i : Fin k, I i), signedK p₂ (gaugeBranch B₁ G) b * W₂ b =
      ∑ b : (∀ i : Fin k, I i), signedK p₁ B₁ b * W₂ b :=
    Finset.sum_congr rfl (fun b _ => by rw [← hK b])
  rw [hK2] at heq
  calc ∑ b : (∀ i : Fin k, I i), signedK p₁ B₁ b * (W₁ b - W₂ b)
      = (∑ b : (∀ i : Fin k, I i), signedK p₁ B₁ b * W₁ b) -
        (∑ b : (∀ i : Fin k, I i), signedK p₁ B₁ b * W₂ b) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; ring
    _ = 0 := sub_eq_zero.mpr heq

/-- **HEADLINE THEOREM 4 — Group-Representation Gauge Non-Identifiability Theorem
(`not_PGIdentifiable_of_group_gauge`):**
For ANY group `H`, ANY family of matrix representations `ρ : ∀ i : Fin k, H →* Matrix (I i) (I i) ℝ`,
and ANY group elements `g : Fin k → H`, if `(ρ i (g i))` preserves `K`, intertwines every `S ∈ ℱ`,
and shifts the target holonomy `⟨K₁, W₁ - W₂⟩ ≠ 0`, then `¬ PGIdentifiable`! -/
theorem not_PGIdentifiable_of_group_gauge {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    {H : Type*} [Group H]
    {I_A : Type} [Fintype I_A] [DecidableEq I_A]
    {I : Fin k → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (ρ : ∀ i : Fin k, H →* Matrix (I i) (I i) ℝ) (g : Fin k → H)
    (p₁ p₂ : I_A → ℝ) (B₁ : ∀ i : Fin k, I_A → I i → ℝ)
    (W₁ W₂ : (∀ i : Fin k, I i) → ℝ)
    (hK : ∀ b, signedK p₁ B₁ b = signedK p₂ (gaugeBranch B₁ (fun i => ρ i (g i))) b)
    (hIntertwine : ∀ S ∈ ℱ, ∀ a bR,
      signedXS B₁ W₁ S a bR = signedXS B₁ (gaugeAct (fun i => ρ i (g i)) S W₂) S a bR)
    (hHolonomy : ∑ b : (∀ i : Fin k, I i), signedK p₁ B₁ b * (W₁ b - W₂ b) ≠ 0) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  not_PGIdentifiable_of_linear_gauge hk ℱ p₁ p₂ B₁ (fun i => ρ i (g i)) W₁ W₂
    hK hIntertwine hHolonomy

/-- **HEADLINE THEOREM 5 — Monomial / Signed-Permutation Group Gauge (`not_PGIdentifiable_of_monomial_gauge`):**
When all branches share a finite index type `V`, `B₁ i = I` (identity), and each branch gauge is a
monomial (signed-permutation) matrix `G i a b = if b = π a then σ i a else 0` with a shared
bijection `π : V ≃ V` and signs satisfying `∀ a, ∏ i, σ i a = 1`:
**`K`-invariance holds AUTOMATICALLY** via `p₂ a := p₁ (π a)`!
Hence ANY `(W₁, W₂)` satisfying the pointwise intertwiner identity on every `S ∈ ℱ` and shifting
the diagonal target `∑ a, p₁ a * (W₁ (fun _ => a) - W₂ (fun _ => a)) ≠ 0` refutes `PGIdentifiable`! -/
theorem not_PGIdentifiable_of_monomial_gauge {k : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k)))
    {V : Type} [Fintype V] [DecidableEq V]
    (π : V ≃ V) (σ : Fin k → V → ℝ) (hσ : ∀ a : V, ∏ i : Fin k, σ i a = 1)
    (p₁ : V → ℝ) (W₁ W₂ : (Fin k → V) → ℝ)
    (hIntertwine : ∀ S ∈ ℱ, ∀ (a : V) (bR : ∀ _ : (Finset.univ \ S : Finset (Fin k)), V),
      W₁ (mergeSub (I := fun _ => V) S (fun _ => a) bR) =
        (∏ i : S, σ i.val a) * W₂ (mergeSub (I := fun _ => V) S (fun _ => π a) bR))
    (hHolonomy : ∑ a : V, p₁ a * (W₁ (fun _ => a) - W₂ (fun _ => a)) ≠ 0) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let B₁ : ∀ _ : Fin k, V → V → ℝ := fun _ a b => if b = a then 1 else 0
  let G : ∀ _ : Fin k, Matrix V V ℝ := fun i a b => if b = π a then σ i a else 0
  let p₂ : V → ℝ := fun a => p₁ (π a)
  have hGB : ∀ i a b, gaugeBranch B₁ G i a b = if b = π a then σ i a else 0 := by
    intro i a b
    unfold gaugeBranch
    rw [Finset.sum_eq_single a]
    · simp [B₁, G]
    · intro a' _ hne; simp [B₁, hne]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hK1 : ∀ b : Fin k → V,
      signedK p₁ B₁ b = if (∀ i : Fin k, b i = b ⟨0, hk⟩) then p₁ (b ⟨0, hk⟩) else 0 := by
    intro b
    unfold signedK
    by_cases hall : ∀ i : Fin k, b i = b ⟨0, hk⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), Finset.sum_eq_single (b ⟨0, hk⟩)]
      · have hprod : ∏ i : Fin k, B₁ i (b ⟨0, hk⟩) (b i) = 1 :=
          Finset.prod_eq_one (fun i _ => by simp [B₁, hall i])
        rw [hprod, mul_one]
      · intro a _ hne
        have h0 : B₁ ⟨0, hk⟩ a (b ⟨0, hk⟩) = 0 := by simp [B₁, Ne.symm hne]
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      apply Finset.sum_eq_zero; intro a _
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      by_cases ha : b ⟨0, hk⟩ = a
      · have hne : b i₀ ≠ a := ha ▸ hi₀
        have h0 : B₁ i₀ a (b i₀) = 0 := by simp [B₁, hne]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
      · have h0 : B₁ ⟨0, hk⟩ a (b ⟨0, hk⟩) = 0 := by simp [B₁, ha]
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) h0, mul_zero]
  have hK_eq : ∀ b : Fin k → V, signedK p₁ B₁ b = signedK p₂ (gaugeBranch B₁ G) b := by
    intro b
    rw [hK1 b]
    unfold signedK
    simp_rw [hGB]
    by_cases hall : ∀ i : Fin k, b i = b ⟨0, hk⟩
    · rw [ite_eq_left_iff.mpr (fun h => absurd hall h), Finset.sum_eq_single (π.symm (b ⟨0, hk⟩))]
      · have hprod : ∏ i : Fin k,
            (if b i = π (π.symm (b ⟨0, hk⟩)) then σ i (π.symm (b ⟨0, hk⟩)) else 0) = 1 := by
          have h1 : ∀ i : Fin k,
              (if b i = π (π.symm (b ⟨0, hk⟩)) then σ i (π.symm (b ⟨0, hk⟩)) else 0) =
              σ i (π.symm (b ⟨0, hk⟩)) := fun i => by simp [hall i]
          simp_rw [h1]; exact hσ _
        rw [hprod, mul_one]; simp [p₂]
      · intro a _ hne
        have hne' : b ⟨0, hk⟩ ≠ π a := fun h => hne (by rw [h, π.symm_apply_apply])
        have h0 : (if b ⟨0, hk⟩ = π a then σ ⟨0, hk⟩ a else 0) = 0 := by simp [hne']
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hall)]
      symm; apply Finset.sum_eq_zero; intro a _
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      by_cases ha : b ⟨0, hk⟩ = π a
      · have hne : b i₀ ≠ π a := ha ▸ hi₀
        have h0 : (if b i₀ = π a then σ i₀ a else 0) = 0 := by simp [hne]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, mul_zero]
      · have h0 : (if b ⟨0, hk⟩ = π a then σ ⟨0, hk⟩ a else 0) = 0 := by simp [ha]
        rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) h0, mul_zero]
  have hXS_eq : ∀ S ∈ ℱ, ∀ (a : V) (bR : ∀ _ : (Finset.univ \ S : Finset (Fin k)), V),
      signedXS B₁ W₁ S a bR = signedXS B₁ (gaugeAct G S W₂) S a bR := by
    intro S hS a bR
    have eval_id : ∀ W : (Fin k → V) → ℝ,
        signedXS B₁ W S a bR = W (mergeSub (I := fun _ => V) S (fun _ => a) bR) := by
      intro W; unfold signedXS
      rw [Finset.sum_eq_single (fun _ : S => a)]
      · simp [B₁]
      · intro bS _ hne
        have hex : ∃ i : S, bS i ≠ a := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        have h0 : B₁ i₀.val a (bS i₀) = 0 := by simp [B₁, hi₀]
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [eval_id W₁, eval_id (gaugeAct G S W₂)]
    unfold gaugeAct
    rw [Finset.sum_eq_single (fun _ : S => π a)]
    · have hm : ∀ i : S, mergeSub (I := fun _ => V) S (fun _ => a) bR i.val = a :=
        fun i => by simp [mergeSub, i.2]
      have hmR : (fun j : (Finset.univ \ S : Finset (Fin k)) =>
          mergeSub (I := fun _ => V) S (fun _ => a) bR j.val) = bR := by
        funext j; have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2; simp [mergeSub, hj]
      simp_rw [hm, hmR, G]; simp only [↓reduceIte]
      exact hIntertwine S hS a bR
    · intro b'S _ hne
      have hex : ∃ i : S, b'S i ≠ π a := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hm : mergeSub (I := fun _ => V) S (fun _ => a) bR i₀.val = a := by simp [mergeSub, i₀.2]
      have h0 : G i₀.val (mergeSub (I := fun _ => V) S (fun _ => a) bR i₀.val) (b'S i₀) = 0 := by
        rw [hm]; simp [G, hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine not_PGIdentifiable_of_linear_gauge hk ℱ p₁ p₂ B₁ G W₁ W₂ hK_eq hXS_eq ?_
  have hsum : ∑ b : Fin k → V, signedK p₁ B₁ b * (W₁ b - W₂ b) =
      ∑ a : V, p₁ a * (W₁ (fun _ => a) - W₂ (fun _ => a)) := by
    simp_rw [hK1]
    have hrew : ∀ b : Fin k → V,
        (if (∀ i : Fin k, b i = b ⟨0, hk⟩) then p₁ (b ⟨0, hk⟩) else 0) * (W₁ b - W₂ b) =
        if b = (fun _ => b ⟨0, hk⟩) then p₁ (b ⟨0, hk⟩) * (W₁ b - W₂ b) else 0 := by
      intro b
      by_cases hall : ∀ i : Fin k, b i = b ⟨0, hk⟩
      · have hbe : b = fun _ => b ⟨0, hk⟩ := funext hall
        rw [ite_eq_left_iff.mpr (fun h => absurd hall h), ite_eq_left_iff.mpr (fun h => absurd hbe h)]
      · have hbe : b ≠ fun _ => b ⟨0, hk⟩ := fun h => hall (fun i => congrFun h i)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hall), ite_eq_right_iff.mpr (fun h => absurd h hbe), zero_mul]
    simp_rw [hrew]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun b _ => b ⟨0, hk⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ heq
      have h1 : b₁ = fun _ => b₁ ⟨0, hk⟩ := (Finset.mem_filter.mp hb₁).2
      have h2 : b₂ = fun _ => b₂ ⟨0, hk⟩ := (Finset.mem_filter.mp hb₂).2
      rw [h1, h2, heq]
    · intro a _
      exact ⟨fun _ => a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro b hb
      have h1 : b = fun _ => b ⟨0, hk⟩ := (Finset.mem_filter.mp hb).2
      conv_lhs => rw [h1]
  rw [hsum]
  exact hHolonomy

/-- **Instant Verification Corollary (`odd_subsets_not_PGIdentifiable_of_monomial_gauge`):**
For EVERY `k ≥ 1`, ALL odd-cardinality branch subsets `S` (`Odd S.card`) on `diamondGraph k`
fail to identify `P(E)` — proved in 15 lines as a direct instantiation of
`not_PGIdentifiable_of_monomial_gauge` with `V = Bool`, `π = (!·)`, `σ = 1`! -/
theorem odd_subsets_not_PGIdentifiable_of_monomial_gauge (k : ℕ) (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) (hOdd : ∀ S ∈ ℱ, Odd S.card) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  let π : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
  let σ : Fin k → Bool → ℝ := fun _ _ => 1
  let p₁ : Bool → ℝ := fun a => if a then 0 else 1
  let W₁ : (Fin k → Bool) → ℝ := fun b => ∏ i : Fin k, wchi (b i)
  let W₂ : (Fin k → Bool) → ℝ := fun b => - ∏ i : Fin k, wchi (b i)
  refine not_PGIdentifiable_of_monomial_gauge hk ℱ π σ (fun _ => Finset.prod_const_one)
    p₁ W₁ W₂ ?_ ?_
  · intro S hS a bR
    rw [Finset.prod_const_one, one_mul]
    have hpi : π a = !a := rfl
    rw [hpi]
    dsimp only [W₁, W₂]
    have hsplit : ∀ x : Bool,
        ∏ i : Fin k, wchi (mergeSub (I := fun _ => Bool) S (fun _ => x) bR i) =
        (wchi x) ^ S.card * ∏ j : (Finset.univ \ S : Finset (Fin k)), wchi (bR j) := by
      intro x
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · have h1 : ∏ i ∈ S, wchi (mergeSub (I := fun _ => Bool) S (fun _ => x) bR i) =
            ∏ _ ∈ S, wchi x :=
          Finset.prod_congr rfl (fun i hi => by simp [mergeSub, hi])
        rw [h1, Finset.prod_const]
      · rw [← Finset.prod_attach (Finset.univ \ S)]
        apply Finset.prod_congr rfl; intro j _
        have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.2).2
        simp [mergeSub, hj]
    rw [hsplit a, hsplit (!a), wchi_not, (hOdd S hS).neg_pow]; ring
  · rw [Fintype.sum_bool]
    have h1 : W₁ (fun _ => false) = 1 := by simp [W₁, wchi]
    have h2 : W₂ (fun _ => false) = -1 := by simp [W₂, wchi]
    simp [p₁, h1, h2]

end GroupGaugeEngine

end TCGroupGaugeObstruction
end Causality
