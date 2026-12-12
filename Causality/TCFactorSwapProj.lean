import Causality.TCSwapProj
import Causality.TCFourierObstruction

/-!
# Grand Unification of All-Models Causal Identifiability (`TCFactorSwapProj`)

This module achieves two structural breakthroughs toward settling general all-domain
partial-scope identifiability (`PGIdentifiable`):

1. **Grand Unification of ALL Known Non-`TC` All-Models Rules (`admgFactorSwapProj_PGIdentifiable` &
   `admgSplitFactorSwapProj_PGIdentifiable`):**
   By decoupling the c-component **factor partition** `P_T = F_A ⊔ (⋃_i F i) ⊔ F_W` from the
   **summed-variable partition** `P_T \ X_T = I_A ⊔ (⋃_i I i) ⊔ I_W` on an arbitrary semi-Markovian
   ADMG `G`, **ONE** multilinear Swap-and-Projection mechanism unifies **EVERY** known all-models
   identifiability rule beyond `TC`:
   - `ADMG SwapProj` (`TCSwapProj.admgSwapProj_PGIdentifiable`, incl. `G9`, `G9_confB`, `G_diamond7`,
     and all coprime diamonds `k = 2p + 1`) — shared-anchor mode;
   - **Tensor-network duals** such as `G37` (`g37_target_of_factorSwapProj`) — previously outside
     the vertex-aligned `admgSwapProj`, now directly derived from `admgFactorSwapProj_PGIdentifiable`;
   - **Matrix-Chain Trace (`MCT` / `Gen-MCT` / `ADMG Gen-MCT`)** — proved to be literally the
     `K = Fin 2` **split-anchor** (`I_A = I_AL × I_AR`) specialization (`tensorSplitSwapProj_eq`,
     `mct_trace_eq_of_splitSwapProj`, `g18_5_target_of_splitFactorSwapProj`,
     `g5_conf_target_of_splitFactorSwapProj`)!
   This yields a single unified calculus `TCUnified := TC + ADMG FactorSwapProj` (shared & split anchor)
   that is sound on ALL semi-Markovian ADMGs (`TCUnifiedDerivable.sound`, `TCUnifiedIdentifies.sound`)
   and derives all 7 benchmark witnesses (`G5`, `G18_5`, `G5_conf`, `G9`, `G37`, `G9_confB`, `G_diamond7`).

2. **General Disjoint-Coprime Euclidean Swap Theorem & Diamond Arithmetic Dichotomy:**
   - `disjointCoprimeSwapPath`: For ANY finite `K` and ANY disjoint nonempty `S₁, S₂ ⊆ K` with
     `Nat.Coprime (S₁.card - 1) (S₂.card - 1)` (and `S₁.card + S₂.card ≥ 3`), constructs an explicit
     `SwapStep S₁ ℱ` path via a cyclic Euclidean walk on `ZMod ((S₁.card - 1) + (S₂.card - 1))`.
   - `diamond_PGIdentifiable_of_disjoint_coprime`: On ANY `k`-branch diamond `diamondGraph k`,
     `diamondPremises k ℱ` identifies `P(E)` whenever `ℱ` contains all singletons plus ANY disjoint
     pair `S₁, S₂` with `Nat.Coprime (S₁.card - 1) (S₂.card - 1)` (and `S₁.card + S₂.card ≥ 3`).
   - Paired with the unconditional all-`k` `ℤ_d` Fourier obstruction
     (`TCFourierObstruction.diamond_not_PGIdentifiable_of_mod_dvd`), this gives a sharp
     **iff arithmetic characterization** (`diamond_dichotomy_disjoint_pair`) for all disjoint pairs!
-/

open scoped BigOperators Classical Matrix

namespace Causality
namespace TCFactorSwapProj

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCMCTIncompleteness TCGenMCT TCPlus TCT3MCT TCSwapProj TCFourierObstruction

/-! ### Part 1: Split-Anchor Multilinear Swap-and-Projection (`tensorSplitSwapProj_eq`) -/

section SplitTensorAlgebra

/-- Unrestricted alternating swap step (valid when the anchor splits across `J` and `univ \ J`,
so every subset `S ∈ ℱ` evaluates at the combined anchor point `(aL', aR)`!). -/
def FullSwapStep {K : Type} [DecidableEq K] (ℱ : Finset (Finset K))
    (st₁ st₂ : (K → Bool) × Bool) : Prop :=
  ∃ S ∈ ℱ, (∀ i ∈ S, st₁.1 i = st₁.2) ∧
    st₂.2 = !st₁.2 ∧ st₂.1 = fun i => if i ∈ S then !st₁.2 else st₁.1 i

/-- **Split-Anchor Universal Multilinear Swap-and-Projection Theorem (`tensorSplitSwapProj_eq`):**
When the anchor space is a product `I_AL × I_AR` such that branches `i ∈ J` depend only on `I_AL`
and branches `i ∉ J` depend only on `I_AR`, EVERY subset `S ∈ ℱ` (even straddling `J` and `univ \ J`!)
can be swapped in `FullSwapStep`, and any path from `(· ∈ J, false)` to `(· ∈ J, true)` forces
the full multilinear contraction to agree (ZERO positivity, ZERO rank assumptions!). -/
theorem tensorSplitSwapProj_eq
    {K : Type} [Fintype K] [DecidableEq K]
    {I_AL I_AR : Type} [Fintype I_AL] [DecidableEq I_AL] [Fintype I_AR] [DecidableEq I_AR]
    {I : K → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (J : Finset K) (ℱ : Finset (Finset K))
    (p1 p2 : I_AL → I_AR → ℝ)
    (B1 B2 : ∀ i : K, I_AL → I_AR → I i → ℝ)
    (hBL1 : ∀ i ∈ J, ∀ aL aR₁ aR₂ bi, B1 i aL aR₁ bi = B1 i aL aR₂ bi)
    (hBL2 : ∀ i ∈ J, ∀ aL aR₁ aR₂ bi, B2 i aL aR₁ bi = B2 i aL aR₂ bi)
    (hBR1 : ∀ i ∉ J, ∀ aL₁ aL₂ aR bi, B1 i aL₁ aR bi = B1 i aL₂ aR bi)
    (hBR2 : ∀ i ∉ J, ∀ aL₁ aL₂ aR bi, B2 i aL₁ aR bi = B2 i aL₂ aR bi)
    (W1 W2 : (∀ i : K, I i) → ℝ)
    (hK : ∀ b : (∀ i : K, I i),
      ∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (b i)) =
      ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR * (∏ i : K, B2 i aL aR (b i)))
    (hX : ∀ S ∈ ℱ, ∀ (aL : I_AL) (aR : I_AR) (bR : ∀ i : (Finset.univ \ S : Finset K), I i),
      ∑ bS : (∀ i : S, I i), (∏ i : S, B1 i.val aL aR (bS i)) * W1 (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, I i), (∏ i : S, B2 i.val aL aR (bS i)) * W2 (mergeSub S bS bR))
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    ∑ aL : I_AL, ∑ aR : I_AR, ∑ b : (∀ i : K, I i), p1 aL aR * (∏ i : K, B1 i aL aR (b i)) * W1 b =
    ∑ aL : I_AL, ∑ aR : I_AR, ∑ b : (∀ i : K, I i), p2 aL aR * (∏ i : K, B2 i aL aR (b i)) * W2 b := by
  let evalSt : I_AL → I_AR → ((K → Bool) × Bool) → ℝ := fun aL aR st =>
    ∑ b : (∀ i : K, I i),
      (∏ i : K, (if st.1 i then B2 i else B1 i) aL aR (b i)) *
      (if st.2 then W2 b else W1 b)
  -- Step 1: Every `FullSwapStep` preserves `evalSt aL aR`!
  have hstep : ∀ (aL : I_AL) (aR : I_AR) {st₁ st₂}, FullSwapStep ℱ st₁ st₂ →
      evalSt aL aR st₁ = evalSt aL aR st₂ := by
    intro aL aR st₁ st₂ ⟨S, hS, hmatch, hw2, hs2⟩
    have hsplit : ∀ (st : (K → Bool) × Bool),
        evalSt aL aR st =
        ∑ bR : (∀ i : (Finset.univ \ S : Finset K), I i),
          (∏ i : (Finset.univ \ S : Finset K),
            (if st.1 i.val then B2 i.val else B1 i.val) aL aR (bR i)) *
          (∑ bS : (∀ i : S, I i),
            (∏ i : S, (if st.1 i.val then B2 i.val else B1 i.val) aL aR (bS i)) *
            (if st.2 then W2 (mergeSub S bS bR) else W1 (mergeSub S bS bR))) := by
      intro st
      dsimp only [evalSt]
      rw [← Equiv.sum_comp (splitPi S).symm, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro bR _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro bS _
      have hprod : (∏ i : K, (if st.1 i then B2 i else B1 i) aL aR (mergeSub S bS bR i)) =
          (∏ i : (Finset.univ \ S : Finset K),
            (if st.1 i.val then B2 i.val else B1 i.val) aL aR (bR i)) *
          (∏ i : S, (if st.1 i.val then B2 i.val else B1 i.val) aL aR (bS i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S)]
        congr 1
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
      change (∏ i : K, (if st.1 i then B2 i else B1 i) aL aR (mergeSub S bS bR i)) *
        (if st.2 then W2 (mergeSub S bS bR) else W1 (mergeSub S bS bR)) = _
      rw [hprod, mul_assoc]
    rw [hsplit st₁, hsplit st₂]
    apply Finset.sum_congr rfl; intro bR _
    have hout :
        (∏ i : (Finset.univ \ S : Finset K), (if st₁.1 i.val then B2 i.val else B1 i.val) aL aR (bR i)) =
        (∏ i : (Finset.univ \ S : Finset K), (if st₂.1 i.val then B2 i.val else B1 i.val) aL aR (bR i)) := by
      apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
      rw [hs2]; simp [hi]
    rw [hout]; congr 1
    have hin1 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₁.1 i.val then B2 i.val else B1 i.val) aL aR (bS i)) =
        (∏ i : S, (if st₁.2 then B2 i.val else B1 i.val) aL aR (bS i)) := by
      intro bS; apply Finset.prod_congr rfl; intro i _; rw [hmatch i.val i.2]
    have hin2 : ∀ bS : (∀ i : S, I i),
        (∏ i : S, (if st₂.1 i.val then B2 i.val else B1 i.val) aL aR (bS i)) =
        (∏ i : S, (if !st₁.2 then B2 i.val else B1 i.val) aL aR (bS i)) := by
      intro bS; apply Finset.prod_congr rfl; intro i _; rw [hs2]; simp [i.2]
    simp_rw [hin1, hin2, hw2]
    cases hst : st₁.2
    · simpa [hst] using hX S hS aL aR bR
    · simpa [hst] using (hX S hS aL aR bR).symm
  -- Step 2: Induction along `hpath` gives `hswap` for ALL `(aL', aR')` and `(aL, aR)`!
  have hswap : ∀ (aL aL' : I_AL) (aR aR' : I_AR),
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : J, B2 i.val aL' aR' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
        W1 (mergeSub J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        (∏ i : J, B2 i.val aL' aR' (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
        W2 (mergeSub J bJ bR) := by
    intro aL aL' aR aR'
    have heq_gen : ∀ st, Relation.ReflTransGen (FullSwapStep ℱ) (fun i => decide (i ∈ J), false) st →
        evalSt aL' aR (fun i => decide (i ∈ J), false) = evalSt aL' aR st := by
      intro st hp; induction hp with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hstep aL' aR hst)
    have heq : evalSt aL' aR (fun i => decide (i ∈ J), false) =
        evalSt aL' aR (fun i => decide (i ∈ J), true) := heq_gen _ hpath
    have hrewrite : ∀ (W : (∀ i : K, I i) → ℝ) (w : Bool) (hW : (if w then W2 else W1) = W),
        evalSt aL' aR (fun i => decide (i ∈ J), w) =
        ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          (∏ i : J, B2 i.val aL' aR' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
          W (mergeSub J bJ bR) := by
      intro W w hW
      dsimp only [evalSt]
      rw [← Equiv.sum_comp (splitPi J).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro bJ _
      apply Finset.sum_congr rfl; intro bR _
      have hprod :
          (∏ i : K, (if decide (i ∈ J) then B2 i else B1 i) aL' aR (mergeSub J bJ bR i)) =
          (∏ i : J, B2 i.val aL' aR' (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
        congr 1
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          simp only [i.2, decide_true, ↓reduceIte, mergeSub]
          exact hBL2 i.val i.2 aL' aR aR' (bJ i)
        · rw [← Finset.prod_coe_sort]
          apply Finset.prod_congr rfl; intro i _
          have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2
          simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, mergeSub, ↓reduceDIte]
          exact hBR1 i.val hi aL' aL aR (bR i)
      have hWval : (if w then W2 (mergeSub J bJ bR) else W1 (mergeSub J bJ bR)) =
          W (mergeSub J bJ bR) := by
        cases w <;> simpa using congrFun hW (mergeSub J bJ bR)
      change (∏ i : K, (if decide (i ∈ J) then B2 i else B1 i) aL' aR (mergeSub J bJ bR i)) *
        (if w then W2 (mergeSub J bJ bR) else W1 (mergeSub J bJ bR)) = _
      rw [hprod, hWval]
    rw [← hrewrite W1 false rfl, ← hrewrite W2 true rfl]
    exact heq
  -- Step 3: Extend by linearity to `V := span ℝ { bJ ↦ ∏ i : J, B2 i aL' aR' (bJ i) }`!
  let gen : (I_AL × I_AR) → (∀ i : J, I i) → ℝ := fun a' bJ => ∏ i : J, B2 i.val a'.1 a'.2 (bJ i)
  let V : Submodule ℝ ((∀ i : J, I i) → ℝ) := Submodule.span ℝ (Set.range gen)
  have hspan : ∀ (aL : I_AL) (aR : I_AR) (y : (∀ i : J, I i) → ℝ), y ∈ V →
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        y bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) * W1 (mergeSub J bJ bR) =
      ∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
        y bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) * W2 (mergeSub J bJ bR) := by
    intro aL aR y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨aL', aR'⟩, rfl⟩
      exact hswap aL aL' aR aR'
    | zero => simp
    | add x z _ _ ihx ihz =>
      have hl : ∀ W : (∀ i : K, I i) → ℝ,
          (∑ bJ, ∑ bR, (x + z) bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
            W (mergeSub J bJ bR)) =
          (∑ bJ, ∑ bR, x bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
            W (mergeSub J bJ bR)) +
          (∑ bJ, ∑ bR, z bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
            W (mergeSub J bJ bR)) := fun W => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [hl W1, hl W2, ihx, ihz]
    | smul r x _ ihx =>
      have hl : ∀ W : (∀ i : K, I i) → ℝ,
          (∑ bJ, ∑ bR, (r • x) bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
            W (mergeSub J bJ bR)) =
          r * (∑ bJ, ∑ bR, x bJ * (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
            W (mergeSub J bJ bR)) := fun W => by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bJ _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bR _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hl W1, hl W2, ihx]
  -- Step 4: Projection onto `V` preserves every `bJ`-fiber of `K`!
  obtain ⟨V', hcompl⟩ := Submodule.exists_isCompl V
  let π : ((∀ i : J, I i) → ℝ) →ₗ[ℝ] V := Submodule.projectionOnto V V' hcompl
  let Mπ : (∀ i : J, I i) → (∀ i : J, I i) → ℝ := fun bJ bJ' => (π (Pi.single bJ' (1 : ℝ))).val bJ
  have hπ_eval : ∀ (f : (∀ i : J, I i) → ℝ) (bJ : ∀ i : J, I i),
      (π f).val bJ = ∑ bJ', Mπ bJ bJ' * f bJ' := by
    intro f bJ
    have hf : f = ∑ bJ' : (∀ i : J, I i), f bJ' • Pi.single bJ' (1 : ℝ) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hf]
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro bJ' _
    rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hprod_split : ∀ (B : ∀ i : K, I_AL → I_AR → I i → ℝ) (aL : I_AL) (aR : I_AR)
      (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (∏ i : K, B i aL aR (mergeSub J bJ bR i)) =
      (∏ i : J, B i.val aL aR (bJ i)) *
      (∏ i : (Finset.univ \ J : Finset K), B i.val aL aR (bR i)) := by
    intro B aL aR bJ bR
    rw [← Finset.prod_sdiff (Finset.subset_univ J), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _; simp [mergeSub, i.2]
    · rw [← Finset.prod_coe_sort]; apply Finset.prod_congr rfl; intro i _
      have hi : i.val ∉ J := (Finset.mem_sdiff.mp i.2).2; simp [mergeSub, hi]
  have hK_mem : ∀ (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (fun bJ => ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
        (∏ i : J, B2 i.val aL aR (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i))) ∈ V := by
    intro bR
    have heq : (fun bJ => ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
        (∏ i : J, B2 i.val aL aR (bJ i)) *
        (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i))) =
        ∑ aL : I_AL, ∑ aR : I_AR,
          (p2 aL aR * ∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i)) • gen (aL, aR) := by
      funext bJ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen]
      apply Finset.sum_congr rfl; intro aL _
      apply Finset.sum_congr rfl; intro aR _; ring
    rw [heq]
    exact Submodule.sum_mem V fun aL _ => Submodule.sum_mem V fun aR _ =>
      Submodule.smul_mem V _ (Submodule.subset_span ⟨(aL, aR), rfl⟩)
  have hK_proj : ∀ (bJ : ∀ i : J, I i) (bR : ∀ i : (Finset.univ \ J : Finset K), I i),
      (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (mergeSub J bJ bR i))) =
      ∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR *
        (π (fun bJ' => ∏ i : J, B1 i.val aL aR (bJ' i))).val bJ *
        (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) := by
    intro bJ bR
    have hK_split : ∀ bJ',
        (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (mergeSub J bJ' bR i))) =
        ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
          (∏ i : J, B2 i.val aL aR (bJ' i)) *
          (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i)) := fun bJ' => by
      rw [hK (mergeSub J bJ' bR)]
      apply Finset.sum_congr rfl; intro aL _
      apply Finset.sum_congr rfl; intro aR _
      rw [hprod_split B2 aL aR bJ' bR]; ring
    have hfix : (π (fun bJ' => ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
        (∏ i : J, B2 i.val aL aR (bJ' i)) *
        (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i)))).val bJ =
        ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
          (∏ i : J, B2 i.val aL aR (bJ i)) *
          (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i)) :=
      congrArg (fun (v : V) => v.val bJ)
        (Submodule.projectionOnto_apply_left hcompl ⟨_, hK_mem bR⟩)
    calc (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (mergeSub J bJ bR i)))
        = ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
            (∏ i : J, B2 i.val aL aR (bJ i)) *
            (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i)) := hK_split bJ
      _ = (π (fun bJ' => ∑ aL : I_AL, ∑ aR : I_AR, p2 aL aR *
            (∏ i : J, B2 i.val aL aR (bJ' i)) *
            (∏ i : (Finset.univ \ J : Finset K), B2 i.val aL aR (bR i)))).val bJ := hfix.symm
      _ = ∑ bJ', Mπ bJ bJ' * (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR *
            (∏ i : K, B1 i aL aR (mergeSub J bJ' bR i))) := by
          rw [hπ_eval]; apply Finset.sum_congr rfl; intro bJ' _; rw [hK_split bJ']
      _ = ∑ aL : I_AL, ∑ aR : I_AR, ∑ bJ',
            p1 aL aR * (Mπ bJ bJ' * (∏ i : J, B1 i.val aL aR (bJ' i))) *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) := by
          have h1 : ∀ bJ', Mπ bJ bJ' * (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR *
              (∏ i : K, B1 i aL aR (mergeSub J bJ' bR i))) =
              ∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (Mπ bJ bJ' * (∏ i : J, B1 i.val aL aR (bJ' i))) *
                (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) := fun bJ' => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro aL _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro aR _
            rw [hprod_split B1 aL aR bJ' bR]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro aL _
          rw [Finset.sum_comm]
      _ = ∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR *
            (π (fun bJ' => ∏ i : J, B1 i.val aL aR (bJ' i))).val bJ *
            (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) := by
          apply Finset.sum_congr rfl; intro aL _
          apply Finset.sum_congr rfl; intro aR _
          rw [hπ_eval, Finset.mul_sum, Finset.sum_mul]
  -- Step 5: Contract `K` with `W1` vs `W2` using `hK_proj` and `hspan`!
  have hcontract : ∀ (W : (∀ i : K, I i) → ℝ),
      (∑ b : (∀ i : K, I i), (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (b i))) * W b) =
      ∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR *
        (∑ bJ : (∀ i : J, I i), ∑ bR : (∀ i : (Finset.univ \ J : Finset K), I i),
          (π (fun bJ' => ∏ i : J, B1 i.val aL aR (bJ' i))).val bJ *
          (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
          W (mergeSub J bJ bR)) := by
    intro W
    rw [← Equiv.sum_comp (splitPi J).symm, Fintype.sum_prod_type]
    dsimp only [splitPi, Equiv.coe_fn_symm_mk]
    have h1 : ∀ bJ bR,
        (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (mergeSub J bJ bR i))) *
          W (mergeSub J bJ bR) =
        ∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR *
          ((π (fun bJ' => ∏ i : J, B1 i.val aL aR (bJ' i))).val bJ *
           (∏ i : (Finset.univ \ J : Finset K), B1 i.val aL aR (bR i)) *
           W (mergeSub J bJ bR)) := fun bJ bR => by
      rw [hK_proj bJ bR, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro aL _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro aR _; ring
    simp_rw [h1]
    have hswap1 : ∀ f : (∀ i : J, I i) → (∀ i : (Finset.univ \ J : Finset K), I i) → I_AL → I_AR → ℝ,
        (∑ bJ, ∑ bR, ∑ aL, ∑ aR, f bJ bR aL aR) = ∑ aL, ∑ aR, ∑ bJ, ∑ bR, f bJ bR aL aR := by
      intro f
      calc (∑ bJ, ∑ bR, ∑ aL, ∑ aR, f bJ bR aL aR)
          = ∑ bJ, ∑ aL, ∑ bR, ∑ aR, f bJ bR aL aR := by
            apply Finset.sum_congr rfl; intro bJ _; exact Finset.sum_comm
        _ = ∑ aL, ∑ bJ, ∑ bR, ∑ aR, f bJ bR aL aR := Finset.sum_comm
        _ = ∑ aL, ∑ bJ, ∑ aR, ∑ bR, f bJ bR aL aR := by
            apply Finset.sum_congr rfl; intro aL _
            apply Finset.sum_congr rfl; intro bJ _; exact Finset.sum_comm
        _ = ∑ aL, ∑ aR, ∑ bJ, ∑ bR, f bJ bR aL aR := by
            apply Finset.sum_congr rfl; intro aL _; exact Finset.sum_comm
    rw [hswap1]
    apply Finset.sum_congr rfl; intro aL _
    apply Finset.sum_congr rfl; intro aR _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bJ _
    rw [Finset.mul_sum]
  have hL : (∑ aL : I_AL, ∑ aR : I_AR, ∑ b : (∀ i : K, I i),
        p1 aL aR * (∏ i : K, B1 i aL aR (b i)) * W1 b) =
      ∑ b : (∀ i : K, I i), (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (b i))) * W1 b := by
    calc (∑ aL, ∑ aR, ∑ b, p1 aL aR * (∏ i : K, B1 i aL aR (b i)) * W1 b)
        = ∑ aL, ∑ b, ∑ aR, p1 aL aR * (∏ i : K, B1 i aL aR (b i)) * W1 b := by
          apply Finset.sum_congr rfl; intro aL _; exact Finset.sum_comm
      _ = ∑ b, ∑ aL, ∑ aR, p1 aL aR * (∏ i : K, B1 i aL aR (b i)) * W1 b := Finset.sum_comm
      _ = ∑ b, (∑ aL, ∑ aR, p1 aL aR * (∏ i : K, B1 i aL aR (b i))) * W1 b := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro aL _; rw [Finset.sum_mul]
  have hR : (∑ aL : I_AL, ∑ aR : I_AR, ∑ b : (∀ i : K, I i),
        p2 aL aR * (∏ i : K, B2 i aL aR (b i)) * W2 b) =
      ∑ b : (∀ i : K, I i), (∑ aL : I_AL, ∑ aR : I_AR, p1 aL aR * (∏ i : K, B1 i aL aR (b i))) * W2 b := by
    calc (∑ aL, ∑ aR, ∑ b, p2 aL aR * (∏ i : K, B2 i aL aR (b i)) * W2 b)
        = ∑ aL, ∑ b, ∑ aR, p2 aL aR * (∏ i : K, B2 i aL aR (b i)) * W2 b := by
          apply Finset.sum_congr rfl; intro aL _; exact Finset.sum_comm
      _ = ∑ b, ∑ aL, ∑ aR, p2 aL aR * (∏ i : K, B2 i aL aR (b i)) * W2 b := Finset.sum_comm
      _ = ∑ b, (∑ aL, ∑ aR, p2 aL aR * (∏ i : K, B2 i aL aR (b i))) * W2 b := by
          apply Finset.sum_congr rfl; intro b _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro aL _; rw [Finset.sum_mul]
      _ = ∑ b, (∑ aL, ∑ aR, p1 aL aR * (∏ i : K, B1 i aL aR (b i))) * W2 b := by
          apply Finset.sum_congr rfl; intro b _; rw [hK b]
  rw [hL, hR, hcontract W1, hcontract W2]
  apply Finset.sum_congr rfl; intro aL _
  apply Finset.sum_congr rfl; intro aR _
  congr 1
  exact hspan aL aR _ (π (fun bJ' => ∏ i : J, B1 i.val aL aR (bJ' i))).property

/-- **Explicit 3-step `FullSwapStep` path for `MCT` (`K = Fin 2`, `J = {0}`, `ℱ = {{0}, {1}, {0, 1}}`):**
`(true, false; false) → (true, true; true) → (false, false; false) → (true, false; true)`. -/
theorem mctSwapPath :
    Relation.ReflTransGen
      (FullSwapStep ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset (Finset (Fin 2))))
      (fun i => decide (i ∈ ({0} : Finset (Fin 2))), false)
      (fun i => decide (i ∈ ({0} : Finset (Fin 2))), true) := by
  let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}
  let s0 : Fin 2 → Bool := fun i => decide (i ∈ ({0} : Finset (Fin 2)))
  let s1 : Fin 2 → Bool := fun _ => true
  let s2 : Fin 2 → Bool := fun _ => false
  have h1 : FullSwapStep ℱ (s0, false) (s1, true) :=
    ⟨{1}, by simp [ℱ], by intro i hi; fin_cases i <;> simp_all [s0], rfl,
      by funext i; fin_cases i <;> simp [s0, s1]⟩
  have h2 : FullSwapStep ℱ (s1, true) (s2, false) :=
    ⟨{0, 1}, by simp [ℱ], by intro i hi; fin_cases i <;> simp_all [s1], rfl,
      by funext i; fin_cases i <;> simp [s1, s2]⟩
  have h3 : FullSwapStep ℱ (s2, false) (s0, true) :=
    ⟨{0}, by simp [ℱ], by intro i hi; fin_cases i <;> simp_all [s2], rfl,
      by funext i; fin_cases i <;> simp [s0, s2]⟩
  exact Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2 (Relation.ReflTransGen.single h3))

set_option maxHeartbeats 600000 in
/-- **Theorem (`mct_trace_eq_of_splitSwapProj`):**
The Matrix-Chain Trace Theorem (`TCMCTIncompleteness.mct_trace_eq`) is literally the `K = Fin 2`
split-anchor specialization of `tensorSplitSwapProj_eq` + `mctSwapPath`! -/
theorem mct_trace_eq_of_splitSwapProj
    {I_A I_B I_C I_D : Type}
    [Fintype I_A] [DecidableEq I_A] [Fintype I_B] [DecidableEq I_B]
    [Fintype I_C] [DecidableEq I_C] [Fintype I_D] [DecidableEq I_D]
    (MB₁ MB₂ : Matrix I_A I_B ℝ)
    (MC₁ MC₂ : Matrix I_B I_C ℝ)
    (MD₁ MD₂ : Matrix I_C I_D ℝ)
    (V₁ V₂ : Matrix I_A I_D ℝ)
    (hBC : MB₁ * MC₁ = MB₂ * MC₂)
    (hCD : MC₁ * MD₁ = MC₂ * MD₂)
    (hBCD : MB₁ * MC₁ * MD₁ = MB₂ * MC₂ * MD₂)
    (hK : MB₁ᵀ * V₁ * MD₁ᵀ = MB₂ᵀ * V₂ * MD₂ᵀ) :
    (MB₁ᵀ * V₁ * MD₁ᵀ * MC₁ᵀ).trace = (MB₂ᵀ * V₂ * MD₂ᵀ * MC₂ᵀ).trace := by
  let I : Fin 2 → Type := fun i => match i with | ⟨0, _⟩ => I_B | ⟨1, _⟩ => I_C
  letI : ∀ i : Fin 2, Fintype (I i) := fun i => match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  letI : ∀ i : Fin 2, DecidableEq (I i) := fun i => match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance
  let Bfn : Matrix I_A I_B ℝ → Matrix I_C I_D ℝ → ∀ i : Fin 2, I_A → I_D → I i → ℝ :=
    fun MB MD i a d x => match i with
      | ⟨0, _⟩ => MB a x
      | ⟨1, _⟩ => MD x d
  let Wfn : Matrix I_B I_C ℝ → (∀ i : Fin 2, I i) → ℝ := fun MC x => MC (x 0) (x 1)
  have htr : ∀ (MB : Matrix I_A I_B ℝ) (MC : Matrix I_B I_C ℝ)
      (MD : Matrix I_C I_D ℝ) (V : Matrix I_A I_D ℝ),
      (MBᵀ * V * MDᵀ * MCᵀ).trace =
      ∑ a : I_A, ∑ d : I_D, ∑ x : (∀ i : Fin 2, I i),
        V a d * (∏ i : Fin 2, Bfn MB MD i a d (x i)) * Wfn MC x := by
    intro MB MC MD V
    let heq_pi : (∀ i : Fin 2, I i) ≃ I_B × I_C :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
        left_inv := fun x => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsum : (∑ a : I_A, ∑ d : I_D, ∑ x : (∀ i : Fin 2, I i),
        V a d * (∏ i : Fin 2, Bfn MB MD i a d (x i)) * Wfn MC x) =
        ∑ a : I_A, ∑ d : I_D, ∑ b : I_B, ∑ c : I_C, V a d * MB a b * MD c d * MC b c := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro d _
      rw [← Equiv.sum_comp heq_pi.symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      rw [Fin.prod_univ_two]
      dsimp only [heq_pi, Equiv.coe_fn_symm_mk, Bfn, Wfn]
      ring
    rw [hsum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    have hlhs : (∑ b : I_B, ∑ c : I_C, (∑ d : I_D, (∑ a : I_A, MB a b * V a d) * MD c d) * MC b c) =
        ∑ b : I_B, ∑ c : I_C, ∑ d : I_D, ∑ a : I_A, MB a b * V a d * MD c d * MC b c := by
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hlhs]
    calc ∑ b : I_B, ∑ c : I_C, ∑ d : I_D, ∑ a : I_A, MB a b * V a d * MD c d * MC b c
        = ∑ b : I_B, ∑ c : I_C, ∑ a : I_A, ∑ d : I_D, MB a b * V a d * MD c d * MC b c := by
          apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
          exact Finset.sum_comm
      _ = ∑ b : I_B, ∑ a : I_A, ∑ c : I_C, ∑ d : I_D, MB a b * V a d * MD c d * MC b c := by
          apply Finset.sum_congr rfl; intro b _; exact Finset.sum_comm
      _ = ∑ a : I_A, ∑ b : I_B, ∑ c : I_C, ∑ d : I_D, MB a b * V a d * MD c d * MC b c :=
          Finset.sum_comm
      _ = ∑ a : I_A, ∑ b : I_B, ∑ d : I_D, ∑ c : I_C, MB a b * V a d * MD c d * MC b c := by
          apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
          exact Finset.sum_comm
      _ = ∑ a : I_A, ∑ d : I_D, ∑ b : I_B, ∑ c : I_C, V a d * MB a b * MD c d * MC b c := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; apply Finset.sum_congr rfl; intro b _
          apply Finset.sum_congr rfl; intro c _; ring
  rw [htr MB₁ MC₁ MD₁ V₁, htr MB₂ MC₂ MD₂ V₂]
  refine tensorSplitSwapProj_eq ({0} : Finset (Fin 2))
    ({({0} : Finset (Fin 2)), {1}, {0, 1}} : Finset (Finset (Fin 2)))
    (fun a d => V₁ a d) (fun a d => V₂ a d)
    (Bfn MB₁ MD₁) (Bfn MB₂ MD₂)
    (fun i hi => by fin_cases i <;> simp_all [Bfn])
    (fun i hi => by fin_cases i <;> simp_all [Bfn])
    (fun i hi => by fin_cases i <;> simp_all [Bfn])
    (fun i hi => by fin_cases i <;> simp_all [Bfn])
    (Wfn MC₁) (Wfn MC₂) ?_ ?_ mctSwapPath
  · intro x
    have hKbc := congrFun (congrFun hK (x 0)) (x 1)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at hKbc
    have hev : ∀ (MB : Matrix I_A I_B ℝ) (MD : Matrix I_C I_D ℝ) (V : Matrix I_A I_D ℝ),
        (∑ a : I_A, ∑ d : I_D, V a d * ∏ i : Fin 2, Bfn MB MD i a d (x i)) =
        ∑ d : I_D, ∑ a : I_A, MB a (x 0) * V a d * MD (x 1) d := fun MB MD V => by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro a _
      rw [Fin.prod_univ_two]; simp [Bfn]; ring
    rw [hev MB₁ MD₁ V₁, hev MB₂ MD₂ V₂]; exact hKbc
  · intro S hS a d bR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · -- `S = {0}`: `(MB * MC) a c`
      let c : I_C := bR ⟨1, by decide⟩
      have hev : ∀ (MB : Matrix I_A I_B ℝ) (MC : Matrix I_B I_C ℝ) (MD : Matrix I_C I_D ℝ),
          (∑ bS : (∀ i : ({0} : Finset (Fin 2)), I i),
            (∏ i : ({0} : Finset (Fin 2)), Bfn MB MD i.val a d (bS i)) * Wfn MC (mergeSub {0} bS bR)) =
          (MB * MC) a c := fun MB MC MD => by
        let e0 : (∀ i : ({0} : Finset (Fin 2)), I i) ≃ I_B :=
          { toFun := fun f => f ⟨0, by decide⟩
            invFun := fun b i => by
              have hi : i.val = 0 := Finset.mem_singleton.mp i.2
              exact cast (by rw [hi]) b
            left_inv := fun f => funext fun ⟨i, hi⟩ => by
              have h0 : i = 0 := Finset.mem_singleton.mp hi; subst h0; rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp e0.symm, Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro b _
        have hprod : (∏ i : ({0} : Finset (Fin 2)), Bfn MB MD i.val a d (e0.symm b i)) = MB a b := by
          have huniv : (Finset.univ : Finset ({0} : Finset (Fin 2))) = {⟨0, by decide⟩} := by decide
          rw [huniv, Finset.prod_singleton]; rfl
        have hW : Wfn MC (mergeSub {0} (e0.symm b) bR) = MC b c := by
          simp [Wfn, mergeSub, e0, c]
        rw [hprod, hW]
      rw [hev MB₁ MC₁ MD₁, hev MB₂ MC₂ MD₂, hBC]
    · -- `S = {1}`: `(MC * MD) b d`
      let b : I_B := bR ⟨0, by decide⟩
      have hev : ∀ (MB : Matrix I_A I_B ℝ) (MC : Matrix I_B I_C ℝ) (MD : Matrix I_C I_D ℝ),
          (∑ bS : (∀ i : ({1} : Finset (Fin 2)), I i),
            (∏ i : ({1} : Finset (Fin 2)), Bfn MB MD i.val a d (bS i)) * Wfn MC (mergeSub {1} bS bR)) =
          (MC * MD) b d := fun MB MC MD => by
        let e1 : (∀ i : ({1} : Finset (Fin 2)), I i) ≃ I_C :=
          { toFun := fun f => f ⟨1, by decide⟩
            invFun := fun c i => by
              have hi : i.val = 1 := Finset.mem_singleton.mp i.2
              exact cast (by rw [hi]) c
            left_inv := fun f => funext fun ⟨i, hi⟩ => by
              have h1 : i = 1 := Finset.mem_singleton.mp hi; subst h1; rfl
            right_inv := fun _ => rfl }
        rw [← Equiv.sum_comp e1.symm, Matrix.mul_apply]
        apply Finset.sum_congr rfl; intro c _
        have hprod : (∏ i : ({1} : Finset (Fin 2)), Bfn MB MD i.val a d (e1.symm c i)) = MD c d := by
          have huniv : (Finset.univ : Finset ({1} : Finset (Fin 2))) = {⟨1, by decide⟩} := by decide
          rw [huniv, Finset.prod_singleton]; rfl
        have hW : Wfn MC (mergeSub {1} (e1.symm c) bR) = MC b c := by
          simp [Wfn, mergeSub, e1, b]
        rw [hprod, hW, mul_comm]
      rw [hev MB₁ MC₁ MD₁, hev MB₂ MC₂ MD₂, hCD]
    · -- `S = {0, 1}`: `(MB * MC * MD) a d`
      have hev : ∀ (MB : Matrix I_A I_B ℝ) (MC : Matrix I_B I_C ℝ) (MD : Matrix I_C I_D ℝ),
          (∑ bS : (∀ i : ({0, 1} : Finset (Fin 2)), I i),
            (∏ i : ({0, 1} : Finset (Fin 2)), Bfn MB MD i.val a d (bS i)) * Wfn MC (mergeSub {0, 1} bS bR)) =
          (MB * MC * MD) a d := fun MB MC MD => by
        let e01 : (∀ i : ({0, 1} : Finset (Fin 2)), I i) ≃ I_B × I_C :=
          { toFun := fun f => (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
            invFun := fun p i => match i with
              | ⟨⟨0, _⟩, _⟩ => p.1
              | ⟨⟨1, _⟩, _⟩ => p.2
            left_inv := fun f => funext fun ⟨i, hi⟩ => by fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Equiv.sum_comp e01.symm, Fintype.sum_prod_type]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro c _
        have hprod : (∏ i : ({0, 1} : Finset (Fin 2)), Bfn MB MD i.val a d (e01.symm (b, c) i)) =
            MB a b * MD c d := by
          have huniv : (Finset.univ : Finset ({0, 1} : Finset (Fin 2))) =
              {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
          rw [huniv, Finset.prod_pair (by decide)]; rfl
        have hW : Wfn MC (mergeSub {0, 1} (e01.symm (b, c)) bR) = MC b c := by
          simp [Wfn, mergeSub, e01]
        rw [hprod, hW]; ring
      rw [hev MB₁ MC₁ MD₁, hev MB₂ MC₂ MD₂, hBCD]

end SplitTensorAlgebra

/-! ### Part 2: Decoupled Factor-Variable Semi-Markovian ADMG Rules & `TCUnified` -/

section FactorADMGLifting

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def splitSubF {D : ObsDomain V} (A : Finset V) :
    ObsAssign D ≃ ((∀ v : A, D.Dom v.val) × (∀ v : (Finset.univ \ A : Finset V), D.Dom v.val)) where
  toFun o := (fun v => o v.val, fun v => o v.val)
  invFun p w :=
    if hw : w ∈ A then p.1 ⟨w, hw⟩
    else p.2 ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩⟩
  left_inv o := by funext w; by_cases hw : w ∈ A <;> simp [hw]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := (Finset.mem_sdiff.mp v.2).2; simp [hv]

private def patchF {D : ObsDomain V} (A : Finset V) (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) : ObsAssign D :=
  fun w => if hw : w ∈ A then x ⟨w, hw⟩ else o w

omit [Fintype V] in
private lemma patchF_notMem {D : ObsDomain V} {A : Finset V} (x : ∀ v : A, D.Dom v.val)
    (o : ObsAssign D) {w : V} (hw : w ∉ A) :
    patchF A x o w = o w := by simp [patchF, hw]

private def splitDisjF {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B) :
    (∀ v : (A ∪ B : Finset V), D.Dom v.val) ≃
      ((∀ v : A, D.Dom v.val) × (∀ v : B, D.Dom v.val)) where
  toFun f := (fun v => f ⟨v.val, Finset.mem_union_left B v.2⟩,
              fun v => f ⟨v.val, Finset.mem_union_right A v.2⟩)
  invFun p v :=
    if hv : v.val ∈ A then p.1 ⟨v.val, hv⟩
    else p.2 ⟨v.val, (Finset.mem_union.mp v.2).resolve_left hv⟩
  left_inv f := by funext ⟨w, hw⟩; by_cases hA : w ∈ A <;> simp [hA]
  right_inv := fun ⟨p1, p2⟩ => by
    ext v
    · simp [v.2]
    · have hv : v.val ∉ A := Finset.disjoint_right.mp hAB v.2; simp [hv]

omit [Fintype V] in
private lemma patchF_union {D : ObsDomain V} {A B : Finset V} (hAB : Disjoint A B)
    (xA : ∀ v : A, D.Dom v.val) (xB : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchF (A ∪ B) ((splitDisjF hAB).symm (xA, xB)) o = patchF A xA (patchF B xB o) := by
  funext w
  by_cases hwA : w ∈ A
  · have hwU : w ∈ A ∪ B := Finset.mem_union_left B hwA
    simp [patchF, splitDisjF, hwA, hwU]
  · by_cases hwB : w ∈ B
    · have hwU : w ∈ A ∪ B := Finset.mem_union_right A hwB
      simp [patchF, splitDisjF, hwA, hwB, hwU]
    · have hwU : w ∉ A ∪ B := by simp [hwA, hwB]
      simp [patchF, hwA, hwB, hwU]

private def equivSubF (D : ObsDomain V) {A B : Finset V} (hAB : A = B) :
    (∀ v : A, D.Dom v.val) ≃ (∀ v : B, D.Dom v.val) where
  toFun f v := f ⟨v.val, hAB.symm ▸ v.2⟩
  invFun g v := g ⟨v.val, hAB ▸ v.2⟩
  left_inv _ := funext fun ⟨_, _⟩ => rfl
  right_inv _ := funext fun ⟨_, _⟩ => rfl

omit [Fintype V] in
private lemma patchF_equivSub {D : ObsDomain V} {A B : Finset V} (hAB : A = B)
    (x : ∀ v : B, D.Dom v.val) (o : ObsAssign D) :
    patchF A ((equivSubF D hAB).symm x) o = patchF B x o := by
  subst hAB; funext w; by_cases hw : w ∈ A <;> simp [patchF, equivSubF, hw]

private lemma QXY_sum_patchF {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) :
    M.QXY X Y obs =
      ∑ x : ∀ v : (Finset.univ \ (X ∪ Y) : Finset V), D.Dom v.val,
        M.Q (Finset.univ \ Y) (patchF (Finset.univ \ (X ∪ Y)) x obs) := by
  set Uset := X ∪ Y
  set Comp := Finset.univ \ Uset
  unfold CausalModel.QXY
  rw [Finset.sum_filter, ← Equiv.sum_comp (splitSubF Comp).symm, Fintype.sum_prod_type_right]
  have hcomp_iff : ∀ w, w ∉ Comp ↔ w ∈ Uset := fun w => by simp [Comp]
  let oOut0 : ∀ v : (Finset.univ \ Comp : Finset V), D.Dom v.val := fun v => obs v.val
  rw [Finset.sum_eq_single oOut0]
  · apply Finset.sum_congr rfl; intro x _
    have heq : (splitSubF Comp).symm (x, oOut0) = patchF Comp x obs := by
      funext w; by_cases hw : w ∈ Comp <;> simp [splitSubF, patchF, oOut0, hw]
    have hag : AgreeOn Uset (patchF Comp x obs) obs := by
      intro w hw; exact patchF_notMem x obs ((hcomp_iff w).mpr hw)
    rw [heq, ite_eq_left_iff.mpr (fun h => absurd hag h)]
  · intro oOut _ hne
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ AgreeOn Uset ((splitSubF Comp).symm (x, oOut)) obs := by
      intro hag; apply hne; funext ⟨w, hw⟩
      have hwNotC : w ∉ Comp := (Finset.mem_sdiff.mp hw).2
      have hwU : w ∈ Uset := (hcomp_iff w).mp hwNotC
      have := hag w hwU
      simpa [splitSubF, oOut0, hwNotC] using this
    exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
  · intro h; exact absurd (Finset.mem_univ oOut0) h

private lemma noCrossLatent_biUnion_leftF {G : SemiMarkovianGraph V U} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V) (C : Finset V)
    (h : ∀ i ∈ S, NoCrossLatent G (B i) C) :
    NoCrossLatent G (S.biUnion B) C := by
  rintro u ⟨⟨v, hv, huv⟩, huC⟩
  rcases Finset.mem_biUnion.mp hv with ⟨i, hiS, hvi⟩
  exact h i hiS u ⟨⟨v, hvi, huv⟩, huC⟩

private lemma Q_biUnion_of_pairwiseF {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (hlat : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → NoCrossLatent G (B i) (B j))
    (obs : ObsAssign D) :
    M.Q (S.biUnion B) obs = ∏ i ∈ S, M.Q (B i) obs := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.prod_empty]
    unfold CausalModel.Q
    simp only [Finset.prod_empty, one_mul]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun u _ => M.pU_sum_one u
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hd : Disjoint (B a) (s.biUnion B) :=
      Finset.disjoint_left.mpr fun v hva hvs => by
        rcases Finset.mem_biUnion.mp hvs with ⟨j, hj, hvj⟩
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        exact Finset.disjoint_left.mp (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hne) hva hvj
    have hl : NoCrossLatent G (B a) (s.biUnion B) :=
      (noCrossLatent_biUnion_leftF s B (B a) fun j hj =>
        (hlat a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))).symm).symm
    rw [M.Q_union_of_no_cross_confounder hd hl obs,
      ih (fun i hi j hj hne => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
         (fun i hi j hj hne => hlat i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)]

private noncomputable def splitBiUnionF {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j)) :
    (∀ v : S.biUnion B, D.Dom v.val) ≃ (∀ i : S, ∀ v : B i.val, D.Dom v.val) where
  toFun f i v := f ⟨v.val, Finset.mem_biUnion.mpr ⟨i.val, i.2, v.2⟩⟩
  invFun g v := by
    have h : ∃ i ∈ S, v.val ∈ B i := Finset.mem_biUnion.mp v.2
    exact g ⟨Classical.choose h, (Classical.choose_spec h).1⟩ ⟨v.val, (Classical.choose_spec h).2⟩
  left_inv f := by funext ⟨w, hw⟩; rfl
  right_inv g := by
    funext ⟨i, hi⟩ ⟨w, hw⟩
    dsimp only
    have h : ∃ j ∈ S, w ∈ B j := ⟨i, hi, hw⟩
    set j := Classical.choose h
    have hjS : j ∈ S := (Classical.choose_spec h).1
    have hwj : w ∈ B j := (Classical.choose_spec h).2
    have hji : j = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j hjS i hi hne) hwj hw
    subst hji; rfl

private noncomputable def patchBiUnionF {D : ObsDomain V} {K : Type} [DecidableEq K]
    (S : Finset K) (B : K → Finset V)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D) : ObsAssign D :=
  patchF (S.biUnion B) ((splitBiUnionF S B hdisj).symm x) o

omit [Fintype V] in
private lemma patchBiUnionF_mem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {B : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D)
    {i : K} (hi : i ∈ S) {w : V} (hw : w ∈ B i) :
    patchBiUnionF S B hdisj x o w = x ⟨i, hi⟩ ⟨w, hw⟩ := by
  have hwU : w ∈ S.biUnion B := Finset.mem_biUnion.mpr ⟨i, hi, hw⟩
  simp only [patchBiUnionF, patchF, hwU, ↓reduceDIte, splitBiUnionF, Equiv.coe_fn_symm_mk]
  have h : ∃ j ∈ S, w ∈ B j := ⟨i, hi, hw⟩
  set j := Classical.choose h
  have hjS : j ∈ S := (Classical.choose_spec h).1
  have hwj : w ∈ B j := (Classical.choose_spec h).2
  have hji : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j hjS i hi hne) hwj hw
  subst hji; rfl

omit [Fintype V] in
private lemma patchBiUnionF_notMem {D : ObsDomain V} {K : Type} [DecidableEq K]
    {S : Finset K} {B : K → Finset V}
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (B i) (B j))
    (x : ∀ i : S, ∀ v : B i.val, D.Dom v.val) (o : ObsAssign D)
    {w : V} (hw : w ∉ S.biUnion B) :
    patchBiUnionF S B hdisj x o w = o w := by
  simp [patchBiUnionF, patchF, hw]

private lemma sdiff_sdiff_union_compl {A B : Finset V} (h : B ⊆ A) :
    Finset.univ \ ((A \ B) ∪ (Finset.univ \ A)) = B := by
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · intro hv; by_contra hB
    by_cases hA : v ∈ A
    · exact hv (Or.inl ⟨hA, hB⟩)
    · exact hv (Or.inr hA)
  · intro hv h1
    rcases h1 with ⟨_, hB⟩ | hA
    · exact hB hv
    · exact hA (h hv)

/-- Clean locality lemma: if `(S ∪ paSet G S) ∩ M ⊆ V_dep`, then `M'.Q S` agrees on any two
assignments agreeing on `V_dep ∪ (univ \ M)`. -/
private lemma Q_dep_of_inter_subset {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M' : CausalModel G D) {S M V_dep : Finset V}
    (hdep : (S ∪ paSet G S) ∩ M ⊆ V_dep)
    {o₁ o₂ : ObsAssign D} (hag : AgreeOn (V_dep ∪ (Finset.univ \ M)) o₁ o₂) :
    M'.Q S o₁ = M'.Q S o₂ := by
  apply Q_dep M' S o₁ o₂
  intro v hv
  apply hag v
  by_cases hvM : v ∈ M
  · exact Finset.mem_union_left _ (hdep (Finset.mem_inter.mpr ⟨hv, hvM⟩))
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvM⟩)

/-- **Decoupled Factor-Variable Semi-Markovian ADMG Swap-and-Projection Rule (`admgFactorSwapProj_PGIdentifiable`):**
Decouples the c-component factor partition `P_T = F_A ⊔ (⋃_i F i) ⊔ F_W` from the summed-variable
partition `P_T \ X_T = I_A ⊔ (⋃_i I i) ⊔ I_W`. Subsumes BOTH vertex-aligned star-diamonds
(`G9`, `G9_confB`, `G_diamond7`, `admgSwapProj_PGIdentifiable`) AND mixed-orientation tensor-network
duals such as `G37`! -/
theorem admgFactorSwapProj_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_A I_W : Finset V} {F I : K → Finset V}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hX_sub : X_T ⊆ P_T)
    -- Factor partition `P_T = F_A ⊔ (⋃ F i) ⊔ F_W` with pairwise `NoCrossLatent`
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i : K, Disjoint F_A (F i))
    (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j : K, i ≠ j → Disjoint (F i) (F j))
    (hF_FW : ∀ i : K, Disjoint (F i) F_W)
    (hlat_FA_F : ∀ i : K, NoCrossLatent G F_A (F i))
    (hlat_FA_FW : NoCrossLatent G F_A F_W)
    (hlat_F_F : ∀ i j : K, i ≠ j → NoCrossLatent G (F i) (F j))
    (hlat_F_FW : ∀ i : K, NoCrossLatent G (F i) F_W)
    -- Summed-variable partition `P_T \ X_T = I_A ⊔ (⋃ I i) ⊔ I_W`
    (hI_part : I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i : K, Disjoint I_A (I i))
    (hIA_IW : Disjoint I_A I_W)
    (hI_I : ∀ i j : K, i ≠ j → Disjoint (I i) (I j))
    (hI_IW : ∀ i : K, Disjoint (I i) I_W)
    -- Containment of marginalized indices in their premise factor blocks
    (hIA_sub_PK : I_A ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i : K, I i ⊆ F i ∪ F_W)
    (hIW_sub_FW : I_W ⊆ F_W)
    -- Factor-variable dependency separation
    (hdep_FA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A)
    (hdep_Fi : ∀ i : K, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i)
    (hdep_FW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    -- Premise identifiability
    (hK_id : PGIdentifiable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A)
      (Finset.univ \ (F_A ∪ Finset.univ.biUnion F)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (Finset.univ \ (S.biUnion F ∪ F_W)))
    -- SwapStep path
    (hpath : Relation.ReflTransGen (SwapStep J ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  set Fall : Finset V := Finset.univ.biUnion F
  set Iall : Finset V := Finset.univ.biUnion I
  set Msum : Finset V := P_T \ X_T
  have hFA_disj_Fall : Disjoint F_A Fall :=
    Finset.disjoint_left.mpr fun v hvA hvF => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hFA_F i) hvA hvi
  have hFall_disj_FW : Disjoint Fall F_W :=
    Finset.disjoint_left.mpr fun v hvF hvW => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
  have hIA_disj_Iall : Disjoint I_A Iall :=
    Finset.disjoint_left.mpr fun v hvA hvI => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
  have hIall_disj_IW : Disjoint Iall I_W :=
    Finset.disjoint_left.mpr fun v hvI hvW => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
  have hIA_sub_M : I_A ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hI_sub_M : ∀ i : K, I i ⊆ Msum := fun i =>
    (Finset.subset_biUnion_of_mem I (Finset.mem_univ i)).trans hIall_sub_M
  have hIW_sub_M : I_W ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right
  have hII_disj' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
  -- Factorizations of `Q`!
  have hQ_PK : ∀ {D : ObsDomain V} (M' : CausalModel G D) o,
      M'.Q (F_A ∪ Fall) o = M'.Q F_A o * ∏ i : K, M'.Q (F i) o := by
    intro D M' o
    have hl : NoCrossLatent G F_A Fall :=
      (noCrossLatent_biUnion_leftF Finset.univ F F_A fun i _ => (hlat_FA_F i).symm).symm
    rw [M'.Q_union_of_no_cross_confounder hFA_disj_Fall hl o,
      Q_biUnion_of_pairwiseF M' Finset.univ F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  have hQ_PT : ∀ {D : ObsDomain V} (M' : CausalModel G D) o,
      M'.Q P_T o = M'.Q F_A o * (∏ i : K, M'.Q (F i) o) * M'.Q F_W o := by
    intro D M' o
    have hl : NoCrossLatent G (F_A ∪ Fall) F_W := by
      rintro u ⟨⟨a, ha, hua⟩, hw⟩
      rcases Finset.mem_union.mp ha with hA | hF
      · exact hlat_FA_FW u ⟨⟨a, hA, hua⟩, hw⟩
      · rcases Finset.mem_biUnion.mp hF with ⟨i, _, hi⟩
        exact hlat_F_FW i u ⟨⟨a, hi, hua⟩, hw⟩
    rw [← hF_part, M'.Q_union_of_no_cross_confounder
      (Finset.disjoint_union_left.mpr ⟨hFA_FW, hFall_disj_FW⟩) hl o, hQ_PK]
  have hQ_PS : ∀ {D : ObsDomain V} (M' : CausalModel G D) (S : Finset K) o,
      M'.Q (S.biUnion F ∪ F_W) o = (∏ i ∈ S, M'.Q (F i) o) * M'.Q F_W o := by
    intro D M' S o
    have hd : Disjoint (S.biUnion F) F_W :=
      Finset.disjoint_left.mpr fun v hvS hvW => by
        rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hl : NoCrossLatent G (S.biUnion F) F_W :=
      noCrossLatent_biUnion_leftF S F F_W fun i _ => hlat_F_FW i
    rw [M'.Q_union_of_no_cross_confounder hd hl o,
      Q_biUnion_of_pairwiseF M' S F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  -- Begin semantic identifiability proof!
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  let T_A := ∀ v : I_A, D.Dom v.val
  let T_I : K → Type := fun i => ∀ v : I i, D.Dom v.val
  let patchI : (∀ i : K, T_I i) → ObsAssign D → ObsAssign D := fun b o =>
    patchBiUnionF Finset.univ I hII_disj' (fun i => b i.val) o
  let p_fn : CausalModel G D → T_A → ℝ := fun M' a =>
    M'.Q F_A (patchF I_A a obs)
  let B_fn : CausalModel G D → ∀ i : K, T_A → T_I i → ℝ := fun M' i a bi =>
    M'.Q (F i) (patchF (I i) bi (patchF I_A a obs))
  let W_fn : CausalModel G D → (∀ i : K, T_I i) → ℝ := fun M' b =>
    ∑ xw : (∀ v : I_W, D.Dom v.val), M'.Q F_W (patchF I_W xw (patchI b obs))
  -- Verify `hK`!
  have hK_sem : ∀ o, M₁.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) o =
      M₂.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) o :=
    hK_id D M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, T_I i),
      ∑ a : T_A, p_fn M₁ a * (∏ i : K, B_fn M₁ i a (b i)) =
      ∑ a : T_A, p_fn M₂ a * (∏ i : K, B_fn M₂ i a (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G D),
        M'.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) (patchI b obs) =
        ∑ a : T_A, p_fn M' a * (∏ i : K, B_fn M' i a (b i)) := by
      intro M'
      rw [QXY_sum_patchF]
      have hset1 : Finset.univ \ (((F_A ∪ Fall) \ I_A) ∪ (Finset.univ \ (F_A ∪ Fall))) = I_A :=
        sdiff_sdiff_union_compl hIA_sub_PK
      have hset2 : Finset.univ \ (Finset.univ \ (F_A ∪ Fall)) = F_A ∪ Fall := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubF D hset1).symm]
      apply Finset.sum_congr rfl; intro a _
      rw [patchF_equivSub hset1, hQ_PK]
      have hA_e : M'.Q F_A (patchF I_A a (patchI b obs)) = p_fn M' a := by
        apply Q_dep_of_inter_subset M' hdep_FA; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · simp [patchF, hvA]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchF, hvNotA, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
      have hB_e : ∀ i : K, M'.Q (F i) (patchF I_A a (patchI b obs)) = B_fn M' i a (b i) := by
        intro i; apply Q_dep_of_inter_subset M' (hdep_Fi i); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvA
            simp [patchF, hvA, hvNotIi]
          · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
            rw [patchF_notMem _ _ hvNotA]; simp only [patchF, hvIi, ↓reduceDIte]
            exact patchBiUnionF_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvIi
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchF, hvNotA, hvNotIi, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
      rw [hA_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hK_eval M₁, ← hK_eval M₂]
    exact hK_sem (patchI b obs)
  -- Verify `hX`!
  have hX_eq : ∀ S ∈ ℱ, ∀ (a : T_A) (bR : ∀ i : (Finset.univ \ S : Finset K), T_I i),
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₁ i.val a (bS i)) * W_fn M₁ (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₂ i.val a (bS i)) * W_fn M₂ (mergeSub S bS bR) := by
    intro S hS a bR
    have hX_sem : ∀ o, M₁.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          (Finset.univ \ (S.biUnion F ∪ F_W)) o =
        M₂.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          (Finset.univ \ (S.biUnion F ∪ F_W)) o :=
      hX_id S hS D M₁ M₂ hpos₁ hpos₂ heq
    have hS_disj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    have hR_disj' : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K),
        i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    let o0 : ObsAssign D := patchF I_A a (patchBiUnionF (Finset.univ \ S) I hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G D),
        M'.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (Finset.univ \ (S.biUnion F ∪ F_W)) o0 =
        ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M' i.val a (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patchF]
      have hSI_sub : S.biUnion I ∪ I_W ⊆ S.biUnion F ∪ F_W := by
        refine Finset.union_subset (Finset.biUnion_subset.mpr fun i hi => ?_) (hIW_sub_FW.trans Finset.subset_union_right)
        exact (hI_sub_PS i).trans (Finset.union_subset_union (Finset.subset_biUnion_of_mem F hi) le_rfl)
      have hset1 : Finset.univ \ (((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∪
          (Finset.univ \ (S.biUnion F ∪ F_W))) = S.biUnion I ∪ I_W :=
        sdiff_sdiff_union_compl hSI_sub
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F ∪ F_W)) = S.biUnion F ∪ F_W := by ext v; simp
      have hd_SI_IW : Disjoint (S.biUnion I) I_W :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
      rw [hset2, ← Equiv.sum_comp (equivSubF D hset1).symm,
        ← Equiv.sum_comp (splitDisjF hd_SI_IW).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnionF S I hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xw _
      rw [patchF_equivSub hset1, patchF_union hd_SI_IW, hQ_PS, ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (F i.val) (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0)) =
          B_fn M' i.val a (bS i) := by
        intro i; apply Q_dep_of_inter_subset M' (hdep_Fi i.val); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hIA_I j) hvA hj
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp hIA_IW hvA
            have hvNotIi : v ∉ I i.val := Finset.disjoint_left.mp (hIA_I i.val) hvA
            rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW]
            simp [o0, patchF, hvA, hvNotIi]
          · rw [patchBiUnionF_mem hS_disj' bS _ i.2 hvIi]; simp only [patchF, hvIi, ↓reduceDIte]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIi : v ∉ I i.val := fun h => hvNotM (hI_sub_M i.val h)
          rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW]
          simp [o0, patchF, hvNotA, hvNotIi, patchBiUnionF_notMem _ _ _ hvNotRI]
      have hW_e :
          M'.Q F_W (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0)) =
          M'.Q F_W (patchF I_W xw (patchI (mergeSub S bS bR) obs)) := by
        apply Q_dep_of_inter_subset M' hdep_FW; intro v hv
        rcases Finset.mem_union.mp hv with hvIW | hvOut
        · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
          · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
            have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
            rw [patchF_notMem _ _ hvNotIW]
            dsimp only [patchI]
            rw [patchBiUnionF_mem hII_disj' _ _ (Finset.mem_univ i) hvi]
            by_cases hiS : i ∈ S
            · rw [patchBiUnionF_mem hS_disj' bS _ hiS hvi]; simp [mergeSub, hiS]
            · have hvNotSI : v ∉ S.biUnion I := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                have hji : j ≠ i := fun h => hiS (h ▸ hjS)
                exact Finset.disjoint_left.mp (hI_I j i hji) hvj hvi
              have hiR : i ∈ (Finset.univ \ S : Finset K) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩
              rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW]
              dsimp only [o0]
              rw [patchF_notMem _ _ hvNotA, patchBiUnionF_mem hR_disj' bR _ hiR hvi]
              simp [mergeSub, hiS]
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩
              exact Finset.disjoint_left.mp (hI_IW j) hvj hvIW'
            rw [patchBiUnionF_notMem _ _ _ hvNotSI]; simp [patchF, hvIW']
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW,
            patchF_notMem _ _ hvNotIW]
          simp [o0, patchF, hvNotA, patchI, patchBiUnionF_notMem _ _ _ hvNotRI,
            patchBiUnionF_notMem _ _ _ hvNotI]
      change (∏ i : S, M'.Q (F i.val) (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0))) *
        M'.Q F_W (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0)) = _
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]
    exact hX_sem o0
  -- Evaluate target `M'.QXY X_T (univ \ P_T) obs`!
  have hT_eval : ∀ (M' : CausalModel G D),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ a : T_A, ∑ b : (∀ i : K, T_I i), p_fn M' a * (∏ i : K, B_fn M' i a (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patchF]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = I_A ∪ Iall ∪ I_W := by
      rw [hI_part]; ext v; simp only [Msum, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_AI_IW : Disjoint (I_A ∪ Iall) I_W := Finset.disjoint_union_left.mpr ⟨hIA_IW, hIall_disj_IW⟩
    rw [hset2, ← Equiv.sum_comp (equivSubF D hset1).symm,
      ← Equiv.sum_comp (splitDisjF hd_AI_IW).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjF hIA_disj_Iall).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [← Equiv.sum_comp (splitBiUnionF Finset.univ I hII_disj').symm]
    let hbiEquiv : (∀ i : (Finset.univ : Finset K), T_I i.val) ≃ (∀ i : K, T_I i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        invFun := fun g i => g i.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp hbiEquiv.symm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchF_equivSub hset1, patchF_union hd_AI_IW, patchF_union hIA_disj_Iall, hQ_PT]
    have hA_e : M'.Q F_A (patchF I_A a (patchI b (patchF I_W xw obs))) = p_fn M' a := by
      apply Q_dep_of_inter_subset M' hdep_FA; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · simp [patchF, hvA]
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchF, hvNotA, hvNotIW, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
    have hB_e : ∀ i : K, M'.Q (F i) (patchF I_A a (patchI b (patchF I_W xw obs))) = B_fn M' i a (b i) := by
      intro i; apply Q_dep_of_inter_subset M' (hdep_Fi i); intro v hv
      rcases Finset.mem_union.mp hv with hvAI | hvOut
      · rcases Finset.mem_union.mp hvAI with hvA | hvIi
        · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvA
          simp [patchF, hvA, hvNotIi]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvIi
          rw [patchF_notMem _ _ hvNotA]; simp only [patchF, hvIi, ↓reduceDIte]
          exact patchBiUnionF_mem hII_disj' (fun j => b j.val) _ (Finset.mem_univ i) hvIi
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchF, hvNotA, hvNotIi, hvNotIW, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
    have hW_e : M'.Q F_W (patchF I_A a (patchI b (patchF I_W xw obs))) =
        M'.Q F_W (patchF I_W xw (patchI b obs)) := by
      apply Q_dep_of_inter_subset M' hdep_FW; intro v hv
      rcases Finset.mem_union.mp hv with hvIIW | hvOut
      · rcases Finset.mem_union.mp hvIIW with hvIall | hvIW'
        · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
          have hvNotA : v ∉ I_A := Finset.disjoint_right.mp (hIA_I i) hvi
          have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
          rw [patchF_notMem _ _ hvNotA, patchF_notMem _ _ hvNotIW]
          dsimp only [patchI]
          rw [patchBiUnionF_mem hII_disj' _ _ (Finset.mem_univ i) hvi,
            patchBiUnionF_mem hII_disj' _ _ (Finset.mem_univ i) hvi]
        · have hvNotA : v ∉ I_A := Finset.disjoint_right.mp hIA_IW hvIW'
          have hvNotI : v ∉ Iall := Finset.disjoint_right.mp hIall_disj_IW hvIW'
          rw [patchF_notMem _ _ hvNotA]
          dsimp only [patchI]
          rw [patchBiUnionF_notMem _ _ _ hvNotI]; simp [patchF, hvIW']
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotA : v ∉ I_A := fun h => hvNotM (hIA_sub_M h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchF, hvNotA, hvNotIW, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
    change M'.Q F_A (patchF I_A a (patchI b (patchF I_W xw obs))) *
      (∏ i : K, M'.Q (F i) (patchF I_A a (patchI b (patchF I_W xw obs)))) *
      M'.Q F_W (patchF I_A a (patchI b (patchF I_W xw obs))) = _
    rw [hA_e, hW_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorSwapProj_eq J ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂) (W_fn M₁) (W_fn M₂)
    hK_eq hX_eq hpath

/-- **Split-Anchor Decoupled Factor-Variable Semi-Markovian ADMG Rule (`admgSplitFactorSwapProj_PGIdentifiable`):**
Same decoupled factor-variable setup as `admgFactorSwapProj_PGIdentifiable`, except the anchor
variables split as `I_A = I_AL ⊔ I_AR` with branches `i ∈ J` depending only on `I_AL ∪ I i` and
branches `i ∉ J` depending only on `I_AR ∪ I i` — dropping the `S ⊆ J ∨ Disjoint S J` restriction!
Subsumes `MCT` / `Gen-MCT` / `ADMG Gen-MCT` (`G5`, `G18_5`, `G5_conf`) at `K = Fin 2`! -/
theorem admgSplitFactorSwapProj_PGIdentifiable
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {K : Type} [Fintype K] [DecidableEq K]
    {X_T P_T F_A F_W I_AL I_AR I_W : Finset V} {F I : K → Finset V}
    (J : Finset K) (ℱ : Finset (Finset K))
    (hX_sub : X_T ⊆ P_T)
    (hF_part : F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T)
    (hFA_F : ∀ i : K, Disjoint F_A (F i))
    (hFA_FW : Disjoint F_A F_W)
    (hF_F : ∀ i j : K, i ≠ j → Disjoint (F i) (F j))
    (hF_FW : ∀ i : K, Disjoint (F i) F_W)
    (hlat_FA_F : ∀ i : K, NoCrossLatent G F_A (F i))
    (hlat_FA_FW : NoCrossLatent G F_A F_W)
    (hlat_F_F : ∀ i j : K, i ≠ j → NoCrossLatent G (F i) (F j))
    (hlat_F_FW : ∀ i : K, NoCrossLatent G (F i) F_W)
    (hIAL_IAR : Disjoint I_AL I_AR)
    (hI_part : (I_AL ∪ I_AR) ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T)
    (hIA_I : ∀ i : K, Disjoint (I_AL ∪ I_AR) (I i))
    (hIA_IW : Disjoint (I_AL ∪ I_AR) I_W)
    (hI_I : ∀ i j : K, i ≠ j → Disjoint (I i) (I j))
    (hI_IW : ∀ i : K, Disjoint (I i) I_W)
    (hIA_sub_PK : I_AL ∪ I_AR ⊆ F_A ∪ Finset.univ.biUnion F)
    (hI_sub_PS : ∀ i : K, I i ⊆ F i ∪ F_W)
    (hIW_sub_FW : I_W ⊆ F_W)
    (hdep_FA : (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_AL ∪ I_AR)
    (hdep_FiL : ∀ i ∈ J, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_AL ∪ I i)
    (hdep_FiR : ∀ i ∉ J, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_AR ∪ I i)
    (hdep_FW : (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W)
    (hK_id : PGIdentifiable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ (I_AL ∪ I_AR))
      (Finset.univ \ (F_A ∪ Finset.univ.biUnion F)))
    (hX_id : ∀ S ∈ ℱ, PGIdentifiable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
      (Finset.univ \ (S.biUnion F ∪ F_W)))
    (hpath : Relation.ReflTransGen (FullSwapStep ℱ)
      (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true)) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  set I_A : Finset V := I_AL ∪ I_AR
  set Fall : Finset V := Finset.univ.biUnion F
  set Iall : Finset V := Finset.univ.biUnion I
  set Msum : Finset V := P_T \ X_T
  have hdep_Fi : ∀ i : K, (F i ∪ paSet G (F i)) ∩ Msum ⊆ I_A ∪ I i := fun i => by
    by_cases hi : i ∈ J
    · exact (hdep_FiL i hi).trans (Finset.union_subset_union Finset.subset_union_left le_rfl)
    · exact (hdep_FiR i hi).trans (Finset.union_subset_union Finset.subset_union_right le_rfl)
  have hFA_disj_Fall : Disjoint F_A Fall :=
    Finset.disjoint_left.mpr fun v hvA hvF => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hFA_F i) hvA hvi
  have hFall_disj_FW : Disjoint Fall F_W :=
    Finset.disjoint_left.mpr fun v hvF hvW => by
      rcases Finset.mem_biUnion.mp hvF with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
  have hIA_disj_Iall : Disjoint I_A Iall :=
    Finset.disjoint_left.mpr fun v hvA hvI => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hIA_I i) hvA hvi
  have hIall_disj_IW : Disjoint Iall I_W :=
    Finset.disjoint_left.mpr fun v hvI hvW => by
      rcases Finset.mem_biUnion.mp hvI with ⟨i, _, hvi⟩
      exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
  have hIA_sub_M : I_A ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIall_sub_M : Iall ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hI_sub_M : ∀ i : K, I i ⊆ Msum := fun i =>
    (Finset.subset_biUnion_of_mem I (Finset.mem_univ i)).trans hIall_sub_M
  have hIW_sub_M : I_W ⊆ Msum := by
    rw [← hI_part]; exact Finset.subset_union_right
  have hII_disj' : ∀ i ∈ (Finset.univ : Finset K), ∀ j ∈ (Finset.univ : Finset K),
      i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
  have hQ_PK : ∀ {D : ObsDomain V} (M' : CausalModel G D) o,
      M'.Q (F_A ∪ Fall) o = M'.Q F_A o * ∏ i : K, M'.Q (F i) o := by
    intro D M' o
    have hl : NoCrossLatent G F_A Fall :=
      (noCrossLatent_biUnion_leftF Finset.univ F F_A fun i _ => (hlat_FA_F i).symm).symm
    rw [M'.Q_union_of_no_cross_confounder hFA_disj_Fall hl o,
      Q_biUnion_of_pairwiseF M' Finset.univ F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  have hQ_PT : ∀ {D : ObsDomain V} (M' : CausalModel G D) o,
      M'.Q P_T o = M'.Q F_A o * (∏ i : K, M'.Q (F i) o) * M'.Q F_W o := by
    intro D M' o
    have hl : NoCrossLatent G (F_A ∪ Fall) F_W := by
      rintro u ⟨⟨a, ha, hua⟩, hw⟩
      rcases Finset.mem_union.mp ha with hA | hF
      · exact hlat_FA_FW u ⟨⟨a, hA, hua⟩, hw⟩
      · rcases Finset.mem_biUnion.mp hF with ⟨i, _, hi⟩
        exact hlat_F_FW i u ⟨⟨a, hi, hua⟩, hw⟩
    rw [← hF_part, M'.Q_union_of_no_cross_confounder
      (Finset.disjoint_union_left.mpr ⟨hFA_FW, hFall_disj_FW⟩) hl o, hQ_PK]
  have hQ_PS : ∀ {D : ObsDomain V} (M' : CausalModel G D) (S : Finset K) o,
      M'.Q (S.biUnion F ∪ F_W) o = (∏ i ∈ S, M'.Q (F i) o) * M'.Q F_W o := by
    intro D M' S o
    have hd : Disjoint (S.biUnion F) F_W :=
      Finset.disjoint_left.mpr fun v hvS hvW => by
        rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
        exact Finset.disjoint_left.mp (hF_FW i) hvi hvW
    have hl : NoCrossLatent G (S.biUnion F) F_W :=
      noCrossLatent_biUnion_leftF S F F_W fun i _ => hlat_F_FW i
    rw [M'.Q_union_of_no_cross_confounder hd hl o,
      Q_biUnion_of_pairwiseF M' S F (fun i _ j _ h => hF_F i j h)
        (fun i _ j _ h => hlat_F_F i j h) o]
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  let T_AL := ∀ v : I_AL, D.Dom v.val
  let T_AR := ∀ v : I_AR, D.Dom v.val
  let T_I : K → Type := fun i => ∀ v : I i, D.Dom v.val
  let patchA : T_AL → T_AR → ObsAssign D → ObsAssign D := fun aL aR o =>
    patchF I_AL aL (patchF I_AR aR o)
  let patchI : (∀ i : K, T_I i) → ObsAssign D → ObsAssign D := fun b o =>
    patchBiUnionF Finset.univ I hII_disj' (fun i => b i.val) o
  let p_fn : CausalModel G D → T_AL → T_AR → ℝ := fun M' aL aR =>
    M'.Q F_A (patchA aL aR obs)
  let B_fn : CausalModel G D → ∀ i : K, T_AL → T_AR → T_I i → ℝ := fun M' i aL aR bi =>
    M'.Q (F i) (patchF (I i) bi (patchA aL aR obs))
  let W_fn : CausalModel G D → (∀ i : K, T_I i) → ℝ := fun M' b =>
    ∑ xw : (∀ v : I_W, D.Dom v.val), M'.Q F_W (patchF I_W xw (patchI b obs))
  -- Split-anchor independence!
  have hBL : ∀ (M' : CausalModel G D) i, i ∈ J → ∀ aL aR₁ aR₂ bi,
      B_fn M' i aL aR₁ bi = B_fn M' i aL aR₂ bi := by
    intro M' i hi aL aR₁ aR₂ bi
    apply Q_dep_of_inter_subset M' (hdep_FiL i hi); intro v hv
    rcases Finset.mem_union.mp hv with hvLI | hvOut
    · rcases Finset.mem_union.mp hvLI with hvL | hvIi
      · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_left _ hvL)
        simp [patchA, patchF, hvL, hvNotIi]
      · simp [patchF, hvIi]
    · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
      have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
      have hvNotAL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
      have hvNotAR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
      simp [patchA, patchF, hvNotIi, hvNotAL, hvNotAR]
  have hBR : ∀ (M' : CausalModel G D) i, i ∉ J → ∀ aL₁ aL₂ aR bi,
      B_fn M' i aL₁ aR bi = B_fn M' i aL₂ aR bi := by
    intro M' i hi aL₁ aL₂ aR bi
    apply Q_dep_of_inter_subset M' (hdep_FiR i hi); intro v hv
    rcases Finset.mem_union.mp hv with hvRI | hvOut
    · rcases Finset.mem_union.mp hvRI with hvR | hvIi
      · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_right _ hvR)
        have hvNotAL : v ∉ I_AL := Finset.disjoint_right.mp hIAL_IAR hvR
        simp [patchA, patchF, hvR, hvNotAL, hvNotIi]
      · simp [patchF, hvIi]
    · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
      have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
      have hvNotAL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
      have hvNotAR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
      simp [patchA, patchF, hvNotIi, hvNotAL, hvNotAR]
  -- Verify `hK`!
  have hK_sem : ∀ o, M₁.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) o =
      M₂.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) o :=
    hK_id D M₁ M₂ hpos₁ hpos₂ heq
  have hK_eq : ∀ b : (∀ i : K, T_I i),
      ∑ aL : T_AL, ∑ aR : T_AR, p_fn M₁ aL aR * (∏ i : K, B_fn M₁ i aL aR (b i)) =
      ∑ aL : T_AL, ∑ aR : T_AR, p_fn M₂ aL aR * (∏ i : K, B_fn M₂ i aL aR (b i)) := by
    intro b
    have hK_eval : ∀ (M' : CausalModel G D),
        M'.QXY ((F_A ∪ Fall) \ I_A) (Finset.univ \ (F_A ∪ Fall)) (patchI b obs) =
        ∑ aL : T_AL, ∑ aR : T_AR, p_fn M' aL aR * (∏ i : K, B_fn M' i aL aR (b i)) := by
      intro M'
      rw [QXY_sum_patchF]
      have hset1 : Finset.univ \ (((F_A ∪ Fall) \ I_A) ∪ (Finset.univ \ (F_A ∪ Fall))) = I_AL ∪ I_AR :=
        sdiff_sdiff_union_compl hIA_sub_PK
      have hset2 : Finset.univ \ (Finset.univ \ (F_A ∪ Fall)) = F_A ∪ Fall := by ext v; simp
      rw [hset2, ← Equiv.sum_comp (equivSubF D hset1).symm,
        ← Equiv.sum_comp (splitDisjF hIAL_IAR).symm, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro aL _
      apply Finset.sum_congr rfl; intro aR _
      rw [patchF_equivSub hset1, patchF_union hIAL_IAR, hQ_PK]
      have hA_e : M'.Q F_A (patchF I_AL aL (patchF I_AR aR (patchI b obs))) = p_fn M' aL aR := by
        apply Q_dep_of_inter_subset M' hdep_FA; intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvOut
        · rcases Finset.mem_union.mp hvA with hvL | hvR
          · simp [patchA, patchF, hvL]
          · have hvNotL : v ∉ I_AL := Finset.disjoint_right.mp hIAL_IAR hvR
            simp [patchA, patchF, hvNotL, hvR]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
          have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchA, patchF, hvNotL, hvNotR, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
      have hB_e : ∀ i : K, M'.Q (F i) (patchF I_AL aL (patchF I_AR aR (patchI b obs))) =
          B_fn M' i aL aR (b i) := by
        intro i; apply Q_dep_of_inter_subset M' (hdep_Fi i); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvA
            rcases Finset.mem_union.mp hvA with hvL | hvR
            · simp [patchA, patchF, hvL, hvNotIi]
            · have hvNotL : v ∉ I_AL := Finset.disjoint_right.mp hIAL_IAR hvR
              simp [patchA, patchF, hvNotL, hvR, hvNotIi]
          · have hvNotL : v ∉ I_AL := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_left _ h) hvIi
            have hvNotR : v ∉ I_AR := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_right _ h) hvIi
            rw [patchF_notMem _ _ hvNotL, patchF_notMem _ _ hvNotR]; simp only [patchF, hvIi, ↓reduceDIte]
            exact patchBiUnionF_mem hII_disj' (fun j => b j.val) obs (Finset.mem_univ i) hvIi
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
          have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
          have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          simp [patchA, patchF, hvNotL, hvNotR, hvNotIi, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
      rw [hA_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hK_eval M₁, ← hK_eval M₂]
    exact hK_sem (patchI b obs)
  -- Verify `hX`!
  have hX_eq : ∀ S ∈ ℱ, ∀ (aL : T_AL) (aR : T_AR) (bR : ∀ i : (Finset.univ \ S : Finset K), T_I i),
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₁ i.val aL aR (bS i)) * W_fn M₁ (mergeSub S bS bR) =
      ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M₂ i.val aL aR (bS i)) * W_fn M₂ (mergeSub S bS bR) := by
    intro S hS aL aR bR
    have hX_sem : ∀ o, M₁.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          (Finset.univ \ (S.biUnion F ∪ F_W)) o =
        M₂.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W))
          (Finset.univ \ (S.biUnion F ∪ F_W)) o :=
      hX_id S hS D M₁ M₂ hpos₁ hpos₂ heq
    have hS_disj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    have hR_disj' : ∀ i ∈ (Finset.univ \ S : Finset K), ∀ j ∈ (Finset.univ \ S : Finset K),
        i ≠ j → Disjoint (I i) (I j) := fun i _ j _ h => hI_I i j h
    let o0 : ObsAssign D := patchA aL aR (patchBiUnionF (Finset.univ \ S) I hR_disj' bR obs)
    have hX_eval : ∀ (M' : CausalModel G D),
        M'.QXY ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (Finset.univ \ (S.biUnion F ∪ F_W)) o0 =
        ∑ bS : (∀ i : S, T_I i), (∏ i : S, B_fn M' i.val aL aR (bS i)) * W_fn M' (mergeSub S bS bR) := by
      intro M'
      rw [QXY_sum_patchF]
      have hSI_sub : S.biUnion I ∪ I_W ⊆ S.biUnion F ∪ F_W := by
        refine Finset.union_subset (Finset.biUnion_subset.mpr fun i hi => ?_) (hIW_sub_FW.trans Finset.subset_union_right)
        exact (hI_sub_PS i).trans (Finset.union_subset_union (Finset.subset_biUnion_of_mem F hi) le_rfl)
      have hset1 : Finset.univ \ (((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) ∪
          (Finset.univ \ (S.biUnion F ∪ F_W))) = S.biUnion I ∪ I_W :=
        sdiff_sdiff_union_compl hSI_sub
      have hset2 : Finset.univ \ (Finset.univ \ (S.biUnion F ∪ F_W)) = S.biUnion F ∪ F_W := by ext v; simp
      have hd_SI_IW : Disjoint (S.biUnion I) I_W :=
        Finset.disjoint_left.mpr fun v hvS hvW => by
          rcases Finset.mem_biUnion.mp hvS with ⟨i, _, hvi⟩
          exact Finset.disjoint_left.mp (hI_IW i) hvi hvW
      rw [hset2, ← Equiv.sum_comp (equivSubF D hset1).symm,
        ← Equiv.sum_comp (splitDisjF hd_SI_IW).symm, Fintype.sum_prod_type,
        ← Equiv.sum_comp (splitBiUnionF S I hS_disj').symm]
      apply Finset.sum_congr rfl; intro bS _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro xw _
      rw [patchF_equivSub hset1, patchF_union hd_SI_IW, hQ_PS, ← Finset.prod_coe_sort]
      have hB_e : ∀ i : S,
          M'.Q (F i.val) (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0)) =
          B_fn M' i.val aL aR (bS i) := by
        intro i; apply Q_dep_of_inter_subset M' (hdep_Fi i.val); intro v hv
        rcases Finset.mem_union.mp hv with hvAI | hvOut
        · rcases Finset.mem_union.mp hvAI with hvA | hvIi
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩
              exact Finset.disjoint_left.mp (hIA_I j) hvA hj
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp hIA_IW hvA
            have hvNotIi : v ∉ I i.val := Finset.disjoint_left.mp (hIA_I i.val) hvA
            rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW]
            rcases Finset.mem_union.mp hvA with hvL | hvR
            · simp [o0, patchA, patchF, hvL, hvNotIi]
            · have hvNotL : v ∉ I_AL := Finset.disjoint_right.mp hIAL_IAR hvR
              simp [o0, patchA, patchF, hvNotL, hvR, hvNotIi]
          · rw [patchBiUnionF_mem hS_disj' bS _ i.2 hvIi]; simp only [patchF, hvIi, ↓reduceDIte]
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
          have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIi : v ∉ I i.val := fun h => hvNotM (hI_sub_M i.val h)
          rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW]
          simp [o0, patchA, patchF, hvNotL, hvNotR, hvNotIi, patchBiUnionF_notMem _ _ _ hvNotRI]
      have hW_e :
          M'.Q F_W (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0)) =
          M'.Q F_W (patchF I_W xw (patchI (mergeSub S bS bR) obs)) := by
        apply Q_dep_of_inter_subset M' hdep_FW; intro v hv
        rcases Finset.mem_union.mp hv with hvIW | hvOut
        · rcases Finset.mem_union.mp hvIW with hvIall | hvIW'
          · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
            have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
            have hvNotL : v ∉ I_AL := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_left _ h) hvi
            have hvNotR : v ∉ I_AR := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_right _ h) hvi
            rw [patchF_notMem _ _ hvNotIW]
            dsimp only [patchI]
            rw [patchBiUnionF_mem hII_disj' _ _ (Finset.mem_univ i) hvi]
            by_cases hiS : i ∈ S
            · rw [patchBiUnionF_mem hS_disj' bS _ hiS hvi]; simp [mergeSub, hiS]
            · have hvNotSI : v ∉ S.biUnion I := fun h => by
                rcases Finset.mem_biUnion.mp h with ⟨j, hjS, hvj⟩
                have hji : j ≠ i := fun h => hiS (h ▸ hjS)
                exact Finset.disjoint_left.mp (hI_I j i hji) hvj hvi
              have hiR : i ∈ (Finset.univ \ S : Finset K) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩
              rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW]
              dsimp only [o0, patchA]
              rw [patchF_notMem _ _ hvNotL, patchF_notMem _ _ hvNotR,
                patchBiUnionF_mem hR_disj' bR _ hiR hvi]
              simp [mergeSub, hiS]
          · have hvNotSI : v ∉ S.biUnion I := fun h => by
              rcases Finset.mem_biUnion.mp h with ⟨j, _, hvj⟩
              exact Finset.disjoint_left.mp (hI_IW j) hvj hvIW'
            rw [patchBiUnionF_notMem _ _ _ hvNotSI]; simp [patchF, hvIW']
        · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
          have hvNotSI : v ∉ S.biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
          have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
          have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
          have hvNotRI : v ∉ (Finset.univ \ S).biUnion I := fun h => by
            rcases Finset.mem_biUnion.mp h with ⟨j, _, hj⟩; exact hvNotM (hI_sub_M j hj)
          have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
          rw [patchBiUnionF_notMem _ _ _ hvNotSI, patchF_notMem _ _ hvNotIW,
            patchF_notMem _ _ hvNotIW]
          simp [o0, patchA, patchF, hvNotL, hvNotR, patchI, patchBiUnionF_notMem _ _ _ hvNotRI,
            patchBiUnionF_notMem _ _ _ hvNotI]
      change (∏ i : S, M'.Q (F i.val) (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0))) *
        M'.Q F_W (patchBiUnionF S I hS_disj' bS (patchF I_W xw o0)) = _
      rw [hW_e]; congr 1; apply Finset.prod_congr rfl; intro i _; exact hB_e i
    rw [← hX_eval M₁, ← hX_eval M₂]
    exact hX_sem o0
  -- Evaluate target `M'.QXY X_T (univ \ P_T) obs`!
  have hT_eval : ∀ (M' : CausalModel G D),
      M'.QXY X_T (Finset.univ \ P_T) obs =
      ∑ aL : T_AL, ∑ aR : T_AR, ∑ b : (∀ i : K, T_I i),
        p_fn M' aL aR * (∏ i : K, B_fn M' i aL aR (b i)) * W_fn M' b := by
    intro M'
    rw [QXY_sum_patchF]
    have hset1 : Finset.univ \ (X_T ∪ (Finset.univ \ P_T)) = (I_AL ∪ I_AR) ∪ Iall ∪ I_W := by
      rw [hI_part]; ext v; simp only [Msum, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      tauto
    have hset2 : Finset.univ \ (Finset.univ \ P_T) = P_T := by ext v; simp
    have hd_AI_IW : Disjoint (I_A ∪ Iall) I_W := Finset.disjoint_union_left.mpr ⟨hIA_IW, hIall_disj_IW⟩
    rw [hset2, ← Equiv.sum_comp (equivSubF D hset1).symm,
      ← Equiv.sum_comp (splitDisjF hd_AI_IW).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjF hIA_disj_Iall).symm, Fintype.sum_prod_type,
      ← Equiv.sum_comp (splitDisjF hIAL_IAR).symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro aL _
    apply Finset.sum_congr rfl; intro aR _
    rw [← Equiv.sum_comp (splitBiUnionF Finset.univ I hII_disj').symm]
    let hbiEquiv : (∀ i : (Finset.univ : Finset K), T_I i.val) ≃ (∀ i : K, T_I i) :=
      { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
        invFun := fun g i => g i.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp hbiEquiv.symm]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro xw _
    rw [patchF_equivSub hset1, patchF_union hd_AI_IW, patchF_union hIA_disj_Iall,
      patchF_union hIAL_IAR, hQ_PT]
    have hA_e : M'.Q F_A (patchF I_AL aL (patchF I_AR aR (patchI b (patchF I_W xw obs)))) =
        p_fn M' aL aR := by
      apply Q_dep_of_inter_subset M' hdep_FA; intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvOut
      · rcases Finset.mem_union.mp hvA with hvL | hvR
        · simp [patchA, patchF, hvL]
        · have hvNotL : v ∉ I_AL := Finset.disjoint_right.mp hIAL_IAR hvR
          simp [patchA, patchF, hvNotL, hvR]
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
        have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchA, patchF, hvNotL, hvNotR, hvNotIW, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
    have hB_e : ∀ i : K, M'.Q (F i) (patchF I_AL aL (patchF I_AR aR (patchI b (patchF I_W xw obs)))) =
        B_fn M' i aL aR (b i) := by
      intro i; apply Q_dep_of_inter_subset M' (hdep_Fi i); intro v hv
      rcases Finset.mem_union.mp hv with hvAI | hvOut
      · rcases Finset.mem_union.mp hvAI with hvA | hvIi
        · have hvNotIi : v ∉ I i := Finset.disjoint_left.mp (hIA_I i) hvA
          rcases Finset.mem_union.mp hvA with hvL | hvR
          · simp [patchA, patchF, hvL, hvNotIi]
          · have hvNotL : v ∉ I_AL := Finset.disjoint_right.mp hIAL_IAR hvR
            simp [patchA, patchF, hvNotL, hvR, hvNotIi]
        · have hvNotL : v ∉ I_AL := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_left _ h) hvIi
          have hvNotR : v ∉ I_AR := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_right _ h) hvIi
          rw [patchF_notMem _ _ hvNotL, patchF_notMem _ _ hvNotR]; simp only [patchF, hvIi, ↓reduceDIte]
          exact patchBiUnionF_mem hII_disj' (fun j => b j.val) _ (Finset.mem_univ i) hvIi
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
        have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
        have hvNotIi : v ∉ I i := fun h => hvNotM (hI_sub_M i h)
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchA, patchF, hvNotL, hvNotR, hvNotIi, hvNotIW, patchI,
          patchBiUnionF_notMem _ _ _ hvNotI]
    have hW_e : M'.Q F_W (patchF I_AL aL (patchF I_AR aR (patchI b (patchF I_W xw obs)))) =
        M'.Q F_W (patchF I_W xw (patchI b obs)) := by
      apply Q_dep_of_inter_subset M' hdep_FW; intro v hv
      rcases Finset.mem_union.mp hv with hvIIW | hvOut
      · rcases Finset.mem_union.mp hvIIW with hvIall | hvIW'
        · rcases Finset.mem_biUnion.mp hvIall with ⟨i, _, hvi⟩
          have hvNotL : v ∉ I_AL := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_left _ h) hvi
          have hvNotR : v ∉ I_AR := fun h => Finset.disjoint_left.mp (hIA_I i) (Finset.mem_union_right _ h) hvi
          have hvNotIW : v ∉ I_W := Finset.disjoint_left.mp (hI_IW i) hvi
          rw [patchF_notMem _ _ hvNotL, patchF_notMem _ _ hvNotR, patchF_notMem _ _ hvNotIW]
          dsimp only [patchI]
          rw [patchBiUnionF_mem hII_disj' _ _ (Finset.mem_univ i) hvi,
            patchBiUnionF_mem hII_disj' _ _ (Finset.mem_univ i) hvi]
        · have hvNotL : v ∉ I_AL := fun h => Finset.disjoint_left.mp hIA_IW (Finset.mem_union_left _ h) hvIW'
          have hvNotR : v ∉ I_AR := fun h => Finset.disjoint_left.mp hIA_IW (Finset.mem_union_right _ h) hvIW'
          have hvNotI : v ∉ Iall := Finset.disjoint_right.mp hIall_disj_IW hvIW'
          rw [patchF_notMem _ _ hvNotL, patchF_notMem _ _ hvNotR]
          dsimp only [patchI]
          rw [patchBiUnionF_notMem _ _ _ hvNotI]; simp [patchF, hvIW']
      · have hvNotM : v ∉ Msum := (Finset.mem_sdiff.mp hvOut).2
        have hvNotL : v ∉ I_AL := fun h => hvNotM (hIA_sub_M (Finset.mem_union_left _ h))
        have hvNotR : v ∉ I_AR := fun h => hvNotM (hIA_sub_M (Finset.mem_union_right _ h))
        have hvNotI : v ∉ Iall := fun h => hvNotM (hIall_sub_M h)
        have hvNotIW : v ∉ I_W := fun h => hvNotM (hIW_sub_M h)
        simp [patchF, hvNotL, hvNotR, hvNotIW, patchI, patchBiUnionF_notMem _ _ _ hvNotI]
    change M'.Q F_A (patchF I_AL aL (patchF I_AR aR (patchI b (patchF I_W xw obs)))) *
      (∏ i : K, M'.Q (F i) (patchF I_AL aL (patchF I_AR aR (patchI b (patchF I_W xw obs))))) *
      M'.Q F_W (patchF I_AL aL (patchF I_AR aR (patchI b (patchF I_W xw obs)))) = _
    rw [hA_e, hW_e]; congr 2; apply Finset.prod_congr rfl; intro i _; exact hB_e i
  rw [hT_eval M₁, hT_eval M₂]
  exact tensorSplitSwapProj_eq J ℱ (p_fn M₁) (p_fn M₂) (B_fn M₁) (B_fn M₂)
    (hBL M₁) (hBL M₂) (hBR M₁) (hBR M₂) (W_fn M₁) (W_fn M₂) hK_eq hX_eq hpath

/-- **Grand Unification — Dual Witness `G37` via `admgFactorSwapProj_PGIdentifiable`:**
Proves `PGIdentifiable G37 S5_37 {4} ∅` directly from the decoupled Factor-Variable SwapProj rule
with `F_A = {0}`, `F = ![{1}, {2}, {4}]`, `F_W = {3}`, `I_A = {0}`, `I = ![{1}, {2}, {3}]`, `I_W = ∅`! -/
theorem g37_target_of_factorSwapProj : PGIdentifiable G37 S5_37 {4} ∅ := by
  have hP : (Finset.univ \ (Finset.univ : Finset (Fin 5))) = ∅ := by decide
  rw [← hP]
  let F : Fin 3 → Finset (Fin 5) := ![{1}, {2}, {4}]
  let I : Fin 3 → Finset (Fin 5) := ![{1}, {2}, {3}]
  refine admgFactorSwapProj_PGIdentifiable (G := G37) (𝒟 := S5_37) (K := Fin 3)
    (X_T := {4}) (P_T := Finset.univ) (F_A := {0}) (F_W := {3}) (I_A := {0}) (I_W := ∅)
    (F := F) (I := I) ({1} : Finset (Fin 3))
    ({({0} : Finset (Fin 3)), {1}, {2}, {0, 2}})
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ t3mctSwapPath
  · have hmem : (({0} ∪ Finset.univ.biUnion F) \ {0}, Finset.univ \ ({0} ∪ Finset.univ.biUnion F)) ∈ S5_37 := by decide
    intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · have hmem : ((({0} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({0} : Finset (Fin 3)).biUnion I ∪ ∅),
        Finset.univ \ (({0} : Finset (Fin 3)).biUnion F ∪ {3})) ∈ S5_37 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({1} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({1} : Finset (Fin 3)).biUnion I ∪ ∅),
        Finset.univ \ (({1} : Finset (Fin 3)).biUnion F ∪ {3})) ∈ S5_37 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({2} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({2} : Finset (Fin 3)).biUnion I ∪ ∅),
        Finset.univ \ (({2} : Finset (Fin 3)).biUnion F ∪ {3})) ∈ S5_37 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({0, 2} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({0, 2} : Finset (Fin 3)).biUnion I ∪ ∅),
        Finset.univ \ (({0, 2} : Finset (Fin 3)).biUnion F ∪ {3})) ∈ S5_37 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs

/-- **Grand Unification — `G18_5` (`σ = 5, Known = ∅`) via `admgSplitFactorSwapProj_PGIdentifiable`:**
Proves `PGIdentifiable G18_5 S4_18 {4} ∅` directly from the `K = Fin 2` split-anchor SwapProj rule
with `F_A = {0, 3}`, `F = ![{1}, {4}]`, `F_W = {2}`, `I_AL = {0}`, `I_AR = {3}`, `I = ![{1}, {2}]`, `I_W = ∅`! -/
theorem g18_5_target_of_splitFactorSwapProj : PGIdentifiable G18_5 S4_18 {4} ∅ := by
  have hP : (Finset.univ \ (Finset.univ : Finset (Fin 5))) = ∅ := by decide
  rw [← hP]
  let F : Fin 2 → Finset (Fin 5) := ![{1}, {4}]
  let I : Fin 2 → Finset (Fin 5) := ![{1}, {2}]
  refine admgSplitFactorSwapProj_PGIdentifiable (G := G18_5) (𝒟 := S4_18) (K := Fin 2)
    (X_T := {4}) (P_T := Finset.univ) (F_A := {0, 3}) (F_W := {2})
    (I_AL := {0}) (I_AR := {3}) (I_W := ∅) (F := F) (I := I)
    ({0} : Finset (Fin 2)) ({({0} : Finset (Fin 2)), {1}, {0, 1}})
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide)
    (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
    (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
    (by decide)
    ?_ ?_ mctSwapPath
  · have hmem : (({0, 3} ∪ Finset.univ.biUnion F) \ ({0} ∪ {3}),
      Finset.univ \ ({0, 3} ∪ Finset.univ.biUnion F)) ∈ S4_18 := by decide
    intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · have hmem : ((({0} : Finset (Fin 2)).biUnion F ∪ {2}) \ (({0} : Finset (Fin 2)).biUnion I ∪ ∅),
        Finset.univ \ (({0} : Finset (Fin 2)).biUnion F ∪ {2})) ∈ S4_18 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({1} : Finset (Fin 2)).biUnion F ∪ {2}) \ (({1} : Finset (Fin 2)).biUnion I ∪ ∅),
        Finset.univ \ (({1} : Finset (Fin 2)).biUnion F ∪ {2})) ∈ S4_18 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({0, 1} : Finset (Fin 2)).biUnion F ∪ {2}) \ (({0, 1} : Finset (Fin 2)).biUnion I ∪ ∅),
        Finset.univ \ (({0, 1} : Finset (Fin 2)).biUnion F ∪ {2})) ∈ S4_18 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs

/-- **Grand Unification — Confounded ADMG Witness `G5_conf` (`A ↔ E`) via `admgSplitFactorSwapProj_PGIdentifiable`:**
Proves `PGIdentifiable G5_conf S4 {4} ∅` directly from the `K = Fin 2` split-anchor SwapProj rule
(with confounder `A ↔ E` inside `F_A = {0, 4}`, `F = ![{1}, {3}]`, `F_W = {2}`, `I_AL = {0}`, `I_AR = {3}`,
`I = ![{1}, {2}]`, `I_W = ∅`)! -/
theorem g5_conf_target_of_splitFactorSwapProj : PGIdentifiable G5_conf S4 {4} ∅ := by
  have hP : (Finset.univ \ (Finset.univ : Finset (Fin 5))) = ∅ := by decide
  rw [← hP]
  let F : Fin 2 → Finset (Fin 5) := ![{1}, {3}]
  let I : Fin 2 → Finset (Fin 5) := ![{1}, {2}]
  refine admgSplitFactorSwapProj_PGIdentifiable (G := G5_conf) (𝒟 := S4) (K := Fin 2)
    (X_T := {4}) (P_T := Finset.univ) (F_A := {0, 4}) (F_W := {2})
    (I_AL := {0}) (I_AR := {3}) (I_W := ∅) (F := F) (I := I)
    ({0} : Finset (Fin 2)) ({({0} : Finset (Fin 2)), {1}, {0, 1}})
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (fun i u ⟨_, ⟨v, hv, huv⟩⟩ => by
      fin_cases i <;> fin_cases u <;> simp [SemiMarkovianGraph.uHasChild, G5_conf, F] at hv huv <;>
        rcases huv with rfl | rfl <;> exact absurd hv (by decide))
    (fun u ⟨_, ⟨v, hv, huv⟩⟩ => by
      fin_cases u; simp [SemiMarkovianGraph.uHasChild, G5_conf] at hv huv
      rcases huv with rfl | rfl <;> exact absurd hv (by decide))
    (fun i j _ u ⟨⟨v, hv, huv⟩, _⟩ => by
      fin_cases i <;> fin_cases u <;> simp [SemiMarkovianGraph.uHasChild, G5_conf, F] at hv huv <;>
        rcases huv with rfl | rfl <;> exact absurd hv (by decide))
    (fun i u ⟨_, ⟨v, hv, huv⟩⟩ => by
      fin_cases u; simp [SemiMarkovianGraph.uHasChild, G5_conf] at hv huv
      rcases huv with rfl | rfl <;> exact absurd hv (by decide))
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide)
    (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
    (fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | decide)
    (by decide)
    ?_ ?_ mctSwapPath
  · have hmem : (({0, 4} ∪ Finset.univ.biUnion F) \ ({0} ∪ {3}),
      Finset.univ \ ({0, 4} ∪ Finset.univ.biUnion F)) ∈ S4 := by decide
    intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · have hmem : ((({0} : Finset (Fin 2)).biUnion F ∪ {2}) \ (({0} : Finset (Fin 2)).biUnion I ∪ ∅),
        Finset.univ \ (({0} : Finset (Fin 2)).biUnion F ∪ {2})) ∈ S4 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({1} : Finset (Fin 2)).biUnion F ∪ {2}) \ (({1} : Finset (Fin 2)).biUnion I ∪ ∅),
        Finset.univ \ (({1} : Finset (Fin 2)).biUnion F ∪ {2})) ∈ S4 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs
    · have hmem : ((({0, 1} : Finset (Fin 2)).biUnion F ∪ {2}) \ (({0, 1} : Finset (Fin 2)).biUnion I ∪ ∅),
        Finset.univ \ (({0, 1} : Finset (Fin 2)).biUnion F ∪ {2})) ∈ S4 := by decide
      intro D M₁ M₂ _ _ heq obs; exact heq _ hmem obs

/-- **Unified All-Models Calculus `TCUnified := TC + ADMG FactorSwapProj` (shared & split anchor):**
Every rule beyond `TC` (`Gen-MCT`, `T3MCT`, `G37` dual, `ADMG SwapProj`, infinite coprime family)
is unified into ONE single Factor-Variable Swap-and-Projection principle! -/
inductive TCUnifiedDerivable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V)) :
    Finset V → Finset V → Prop
  | input {p : Finset V × Finset V} : p ∈ 𝒟 → Disjoint p.1 p.2 →
      TCUnifiedDerivable G 𝒟 p.1 (Finset.univ \ p.2)
  | empty (P : Finset V) : TCUnifiedDerivable G 𝒟 ∅ P
  | canon_down {X P : Finset V} : X ⊆ P → TCUnifiedDerivable G 𝒟 X P →
      TCUnifiedDerivable G 𝒟 X (G.ancIn P X)
  | canon_up {X P : Finset V} : X ⊆ P → TCUnifiedDerivable G 𝒟 X (G.ancIn P X) →
      TCUnifiedDerivable G 𝒟 X P
  | r1 {X P X' : Finset V} : X ⊆ P → X' ⊆ X → TCUnifiedDerivable G 𝒟 X P →
      TCUnifiedDerivable G 𝒟 X' P
  | r2 {X P : Finset V} (C : Finset V) : X ⊆ P → G.ancIn P X = P → TCUnifiedDerivable G 𝒟 X P →
      TCUnifiedDerivable G 𝒟 (PGIDHorizon.latProjCCompOfSet G (P \ X) X C)
        (latProjBlock G (P \ X) (PGIDHorizon.latProjCCompOfSet G (P \ X) X C))
  | r4 {X S₁ S₂ : Finset V} : Disjoint S₁ S₂ → NoCrossLatent G S₁ S₂ →
      (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ X) → (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ X) →
      TCUnifiedDerivable G 𝒟 X (S₁ ∪ S₂) →
      TCUnifiedDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₁) S₁ →
      TCUnifiedDerivable G 𝒟 (openIdx G X (S₁ ∪ S₂) S₂) S₂
  | r3 {A Mid L X : Finset V} : Disjoint A Mid → Disjoint A L → Disjoint Mid L →
      NoCrossLatent G A Mid → NoCrossLatent G A L → NoCrossLatent G Mid L →
      TCUnifiedDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (A ∪ Mid)) (A ∪ Mid) →
      TCUnifiedDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) (Mid ∪ L)) (Mid ∪ L) →
      TCUnifiedDerivable G 𝒟 (openIdx G X (A ∪ Mid ∪ L) Mid) Mid →
      TCUnifiedDerivable G 𝒟 X (A ∪ Mid ∪ L)
  | hg {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Finset V} (X : Finset V)
      (𝒥 : Finset (Finset ι)) : BlockPartition G S →
      (∀ J ∈ 𝒥, TCUnifiedDerivable G 𝒟 (openIdx G X (Finset.univ.biUnion S) (J.biUnion S))
        (J.biUnion S)) →
      Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) (fun _ => false) (fun _ => true) →
      TCUnifiedDerivable G 𝒟 X (Finset.univ.biUnion S)
  | factorSwapProj {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_A I_W : Finset V} {F I : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T →
      F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      I_A ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint I_A (I i)) → Disjoint I_A I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_A ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_A →
      (∀ i, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_A ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TCUnifiedDerivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ I_A) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TCUnifiedDerivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (SwapStep J ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) →
      TCUnifiedDerivable G 𝒟 X_T P_T
  | splitFactorSwapProj {K : Type} [Fintype K] [DecidableEq K]
      {X_T P_T F_A F_W I_AL I_AR I_W : Finset V} {F I : K → Finset V}
      (J : Finset K) (ℱ : Finset (Finset K)) :
      X_T ⊆ P_T →
      F_A ∪ Finset.univ.biUnion F ∪ F_W = P_T →
      (∀ i, Disjoint F_A (F i)) → Disjoint F_A F_W →
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, Disjoint (F i) F_W) →
      (∀ i, NoCrossLatent G F_A (F i)) → NoCrossLatent G F_A F_W →
      (∀ i j, i ≠ j → NoCrossLatent G (F i) (F j)) → (∀ i, NoCrossLatent G (F i) F_W) →
      Disjoint I_AL I_AR →
      (I_AL ∪ I_AR) ∪ Finset.univ.biUnion I ∪ I_W = P_T \ X_T →
      (∀ i, Disjoint (I_AL ∪ I_AR) (I i)) → Disjoint (I_AL ∪ I_AR) I_W →
      (∀ i j, i ≠ j → Disjoint (I i) (I j)) → (∀ i, Disjoint (I i) I_W) →
      I_AL ∪ I_AR ⊆ F_A ∪ Finset.univ.biUnion F →
      (∀ i, I i ⊆ F i ∪ F_W) → I_W ⊆ F_W →
      (F_A ∪ paSet G F_A) ∩ (P_T \ X_T) ⊆ I_AL ∪ I_AR →
      (∀ i ∈ J, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_AL ∪ I i) →
      (∀ i ∉ J, (F i ∪ paSet G (F i)) ∩ (P_T \ X_T) ⊆ I_AR ∪ I i) →
      (F_W ∪ paSet G F_W) ∩ (P_T \ X_T) ⊆ Finset.univ.biUnion I ∪ I_W →
      TCUnifiedDerivable G 𝒟 ((F_A ∪ Finset.univ.biUnion F) \ (I_AL ∪ I_AR)) (F_A ∪ Finset.univ.biUnion F) →
      (∀ S ∈ ℱ, TCUnifiedDerivable G 𝒟 ((S.biUnion F ∪ F_W) \ (S.biUnion I ∪ I_W)) (S.biUnion F ∪ F_W)) →
      Relation.ReflTransGen (FullSwapStep ℱ)
        (fun i => decide (i ∈ J), false) (fun i => decide (i ∈ J), true) →
      TCUnifiedDerivable G 𝒟 X_T P_T

/-- `TCUnified` identifies target `(X, Y)`. -/
def TCUnifiedIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  TCUnifiedDerivable G 𝒟 X (Finset.univ \ Y)

/-- **Full Soundness of `TCUnified` on ALL Semi-Markovian ADMGs (`TCUnifiedDerivable.sound`):** -/
theorem TCUnifiedDerivable.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCUnifiedDerivable G 𝒟 X P) :
    PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  induction h with
  | @input p hp _ =>
    intro Dom M₁ M₂ _ _ heq obs; rw [compl_compl']; exact heq p hp obs
  | empty P =>
    intro Dom M₁ M₂ _ _ _ obs; rw [QXY_empty_eq_one, QXY_empty_eq_one]
  | @canon_down X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [← QXY_canon M₁ hXP, ← QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @canon_up X P hXP _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ hXP, QXY_canon M₂ hXP]; exact ih Dom M₁ M₂ h₁ h₂ heq obs
  | @r1 X P X' hXP hX'X _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_canon M₁ (hX'X.trans hXP), QXY_canon M₂ (hX'X.trans hXP),
      PGIDHorizon.QXY_subset_sdiff_anc M₁ hXP hX'X, PGIDHorizon.QXY_subset_sdiff_anc M₂ hXP hX'X]
    exact sumOver_congr (fun o _ => ih Dom M₁ M₂ h₁ h₂ heq o)
  | @r2 X P C hXP hanc _ ih =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    exact PGIDHorizon.QXY_latProj_ccompOfSet_eq_of_QXY_eq (C := C) h₁ h₂ hXP hanc
      (ih Dom M₁ M₂ h₁ h₂ heq) obs
  | @r4 X S₁ S₂ hdisj hlat h12 h21 _ _ ihT ih1 =>
    intro Dom M₁ M₂ h₁ h₂ heq obs
    have eT := ihT Dom M₁ M₂ h₁ h₂ heq obs
    have e1 := ih1 Dom M₁ M₂ h₁ h₂ heq obs
    rw [QXY_eq_block_mul_block M₁ hdisj hlat h12 h21,
      QXY_eq_block_mul_block M₂ hdisj hlat h12 h21] at eT
    have hpos : 0 < blockQ M₁ X (S₁ ∪ S₂) S₁ obs := M₁.QXY_pos_of_isPositive h₁ _ _ obs
    have e1' : blockQ M₁ X (S₁ ∪ S₂) S₁ obs = blockQ M₂ X (S₁ ∪ S₂) S₁ obs := e1
    show blockQ M₁ X (S₁ ∪ S₂) S₂ obs = blockQ M₂ X (S₁ ∪ S₂) S₂ obs
    rw [← e1'] at eT; exact mul_left_cancel₀ (ne_of_gt hpos) eT
  | @r3 A Mid L X hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact r3_PGIdentifiable 𝒟 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | @hg ι _ _ S X 𝒥 hP _ hr ih =>
    exact hg_PGIdentifiable hP 𝒟 X 𝒥 ih hr
  | factorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFi hdFW _ _ hpath ihK ihX =>
    exact admgFactorSwapProj_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFi hdFW ihK ihX hpath
  | splitFactorSwapProj J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hLR hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFiL hdFiR hdFW _ _ hpath ihK ihX =>
    exact admgSplitFactorSwapProj_PGIdentifiable J ℱ hX hFp hFAF hFAFW hFF hFFW lFAF lFAFW lFF lFFW
      hLR hIp hIAI hIAIW hII hIIW hIAPK hIPS hIWFW hdFA hdFiL hdFiR hdFW ihK ihX hpath

theorem TCUnifiedIdentifies.sound {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X Y : Finset V} (h : TCUnifiedIdentifies G 𝒟 X Y) : PGIdentifiable G 𝒟 X Y := by
  have := TCUnifiedDerivable.sound h; rwa [compl_compl'] at this

/-- Every `TC`-derivable atom is `TCUnified`-derivable. -/
theorem TCDerivable.toTCUnified {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X P : Finset V} (h : TCDerivable G 𝒟 X P) : TCUnifiedDerivable G 𝒟 X P := by
  induction h with
  | input hp hd => exact TCUnifiedDerivable.input hp hd
  | empty P => exact TCUnifiedDerivable.empty P
  | canon_down hXP _ ih => exact TCUnifiedDerivable.canon_down hXP ih
  | canon_up hXP _ ih => exact TCUnifiedDerivable.canon_up hXP ih
  | r1 hXP hX'X _ ih => exact TCUnifiedDerivable.r1 hXP hX'X ih
  | r2 C hXP hanc _ ih => exact TCUnifiedDerivable.r2 C hXP hanc ih
  | r4 hd hl h12 h21 _ _ ihT ih1 => exact TCUnifiedDerivable.r4 hd hl h12 h21 ihT ih1
  | r3 hAM hAL hML lAM lAL lML _ _ _ ih1 ih2 ih3 =>
    exact TCUnifiedDerivable.r3 hAM hAL hML lAM lAL lML ih1 ih2 ih3
  | hg X 𝒥 hP _ hr ih => exact TCUnifiedDerivable.hg X 𝒥 hP ih hr

/-- `G37` (the 5-node dual witness) is `TCUnified`-identifiable! -/
theorem g37_target_TCUnifiedIdentifies : TCUnifiedIdentifies G37 S5_37 {4} ∅ := by
  unfold TCUnifiedIdentifies
  have hP : (Finset.univ \ (∅ : Finset (Fin 5))) = Finset.univ := by decide
  rw [hP]
  let F : Fin 3 → Finset (Fin 5) := ![{1}, {2}, {4}]
  let I : Fin 3 → Finset (Fin 5) := ![{1}, {2}, {3}]
  refine TCUnifiedDerivable.factorSwapProj (F := F) (I := I)
    (F_A := {0}) (F_W := {3}) (I_A := {0}) (I_W := ∅)
    ({1} : Finset (Fin 3)) ({({0} : Finset (Fin 3)), {1}, {2}, {0, 2}})
    (by decide) (by decide)
    (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide)
    (fun i => by fin_cases i <;> decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    (by decide) (fun i => by fin_cases i <;> decide) (by decide)
    ?_ ?_ t3mctSwapPath
  · have h1 : ({0} ∪ Finset.univ.biUnion F) \ {0} = ({1, 2, 4} : Finset (Fin 5)) := by decide
    have h2 : {0} ∪ Finset.univ.biUnion F = Finset.univ \ ({3} : Finset (Fin 5)) := by decide
    rw [h1, h2]
    exact TCUnifiedDerivable.input (p := ({1, 2, 4}, {3})) (by decide) (by decide)
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · have h1 : (({0} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({0} : Finset (Fin 3)).biUnion I ∪ ∅) = {3} := by decide
      have h2 : ({0} : Finset (Fin 3)).biUnion F ∪ {3} = Finset.univ \ ({0, 2, 4} : Finset (Fin 5)) := by decide
      rw [h1, h2]; exact TCUnifiedDerivable.input (p := ({3}, {0, 2, 4})) (by decide) (by decide)
    · have h1 : (({1} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({1} : Finset (Fin 3)).biUnion I ∪ ∅) = {3} := by decide
      have h2 : ({1} : Finset (Fin 3)).biUnion F ∪ {3} = Finset.univ \ ({0, 1, 4} : Finset (Fin 5)) := by decide
      rw [h1, h2]; exact TCUnifiedDerivable.input (p := ({3}, {0, 1, 4})) (by decide) (by decide)
    · have h1 : (({2} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({2} : Finset (Fin 3)).biUnion I ∪ ∅) = {4} := by decide
      have h2 : ({2} : Finset (Fin 3)).biUnion F ∪ {3} = Finset.univ \ ({0, 1, 2} : Finset (Fin 5)) := by decide
      rw [h1, h2]; exact TCUnifiedDerivable.input (p := ({4}, {0, 1, 2})) (by decide) (by decide)
    · have h1 : (({0, 2} : Finset (Fin 3)).biUnion F ∪ {3}) \ (({0, 2} : Finset (Fin 3)).biUnion I ∪ ∅) = {4} := by decide
      have h2 : ({0, 2} : Finset (Fin 3)).biUnion F ∪ {3} = Finset.univ \ ({0, 2} : Finset (Fin 5)) := by decide
      rw [h1, h2]; exact TCUnifiedDerivable.input (p := ({4}, {0, 2})) (by decide) (by decide)

end FactorADMGLifting

/-! ### Part 3: General Disjoint-Coprime Euclidean Walk & Exact Diamond Dichotomy -/

section DisjointCoprimeDichotomy

/-- **General Disjoint-Coprime Euclidean Walk Theorem (`disjointCoprimeSwapPath`):**
For ANY finite index set `K`, ANY disjoint nonempty subsets `S₁, S₂ : Finset K` with
`3 ≤ S₁.card + S₂.card` and `Nat.Coprime (S₁.card - 1) (S₂.card - 1)`, and ANY premise family `ℱ`
containing all singletons `{i}` plus `S₁` and `S₂`:
there is an explicit constructive `SwapStep S₁ ℱ` path from `(· ∈ S₁, false)` to `(· ∈ S₁, true)`! -/
theorem disjointCoprimeSwapPath {K : Type} [Fintype K] [DecidableEq K]
    (S₁ S₂ : Finset K) (ℱ : Finset (Finset K))
    (hS₁_ne : 1 ≤ S₁.card) (hS₂_ne : 1 ≤ S₂.card)
    (hsum3 : 3 ≤ S₁.card + S₂.card)
    (hdisj : Disjoint S₁ S₂)
    (hcop : Nat.Coprime (S₁.card - 1) (S₂.card - 1))
    (hsingle : ∀ i : K, ({i} : Finset K) ∈ ℱ)
    (hS₁_mem : S₁ ∈ ℱ) (hS₂_mem : S₂ ∈ ℱ) :
    Relation.ReflTransGen (SwapStep S₁ ℱ)
      (fun i => decide (i ∈ S₁), false) (fun i => decide (i ∈ S₁), true) := by
  let k : ℕ := Fintype.card K
  have hle_k : S₁.card + S₂.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  let a : ℕ := S₁.card - 1
  let b : ℕ := S₂.card - 1
  have hS₁_eq : S₁.card = a + 1 := by omega
  have hS₂_eq : S₂.card = b + 1 := by omega
  have hab_pos : 1 ≤ a + b := by omega
  -- Helper: given ANY state `st` with `invNat st = c`, we can move to ANY state with `invNat = c'`
  -- via one `S₁`-step (`-a`) whenever `a + 1 ≤ c ≤ k`, or one `S₂`-step (`+b`) whenever `1 ≤ c ≤ k - b`!
  have hdown : ∀ (st : (K → Bool) × Bool), a + 1 ≤ invNat st → invNat st ≤ k →
      ∃ st', invNat st' = invNat st - a ∧ Relation.ReflTransGen (SwapStep S₁ ℱ) st st' := by
    intro st hlo hhi
    -- Pick a subset `T ⊇ S₁` of cardinality `invNat st` (possible since `S₁.card = a + 1 ≤ invNat st ≤ k`).
    have hcard_rem : invNat st - S₁.card ≤ (Finset.univ \ S₁).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁), Finset.card_univ]; omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hcard_rem
    have hdisjR : Disjoint S₁ R :=
      Finset.disjoint_left.mpr fun x hxS hxR => (Finset.mem_sdiff.mp (hRsub hxR)).2 hxS
    let T : Finset K := S₁ ∪ R
    have hTcard : T.card = invNat st := by
      rw [Finset.card_union_of_disjoint hdisjR, hRcard]; omega
    let stM : (K → Bool) × Bool := (fun i => decide (i ∈ T), true)
    have hinvM : invNat stM = invNat st := by
      have hfilt : Finset.univ.filter (fun i : K => decide (i ∈ T) = true) = T := by ext i; simp
      show (Finset.univ.filter (fun i : K => decide (i ∈ T) = true)).card + (if true = true then 0 else 1) = invNat st
      rw [hfilt, if_pos rfl, add_zero, hTcard]
    have hreach1 : Relation.ReflTransGen (SwapStep S₁ ℱ) st stM :=
      singleSwap_reach S₁ ℱ hsingle st stM hinvM.symm
    let st' : (K → Bool) × Bool := (fun i => if i ∈ S₁ then false else stM.1 i, false)
    have hstep : SwapStep S₁ ℱ stM st' :=
      ⟨S₁, hS₁_mem, Or.inl le_rfl,
        fun i hi => by simp [stM, T, hi], rfl, rfl⟩
    have hinv' : invNat st' = invNat st - a := by
      have hfilt : Finset.univ.filter (fun i : K => (if i ∈ S₁ then false else stM.1 i) = true) = R := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stM, T]
        by_cases hi : i ∈ S₁
        · simp [hi, Finset.disjoint_left.mp hdisjR hi]
        · simp [hi]
      show (Finset.univ.filter (fun i : K => (if i ∈ S₁ then false else stM.1 i) = true)).card +
        (if false = true then 0 else 1) = invNat st - a
      rw [hfilt, if_neg (by decide), hRcard]; omega
    exact ⟨st', hinv', hreach1.tail hstep⟩
  have hup : ∀ (st : (K → Bool) × Bool), 1 ≤ invNat st → invNat st + b ≤ k →
      ∃ st', invNat st' = invNat st + b ∧ Relation.ReflTransGen (SwapStep S₁ ℱ) st st' := by
    intro st hlo hhi
    have hcard_rem : invNat st - 1 ≤ (Finset.univ \ S₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₂), Finset.card_univ]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_rem
    have hdisjT : Disjoint T S₂ :=
      Finset.disjoint_left.mpr fun x hxT hxS => (Finset.mem_sdiff.mp (hTsub hxT)).2 hxS
    let stM : (K → Bool) × Bool := (fun i => decide (i ∈ T), false)
    have hinvM : invNat stM = invNat st := by
      have hfilt : Finset.univ.filter (fun i : K => decide (i ∈ T) = true) = T := by ext i; simp
      show (Finset.univ.filter (fun i : K => decide (i ∈ T) = true)).card +
        (if false = true then 0 else 1) = invNat st
      rw [hfilt, if_neg (by decide), hTcard]; omega
    have hreach1 : Relation.ReflTransGen (SwapStep S₁ ℱ) st stM :=
      singleSwap_reach S₁ ℱ hsingle st stM hinvM.symm
    let st' : (K → Bool) × Bool := (fun i => if i ∈ S₂ then true else stM.1 i, true)
    have hstep : SwapStep S₁ ℱ stM st' :=
      ⟨S₂, hS₂_mem, Or.inr hdisj.symm,
        fun i hi => by
          have hnotT : i ∉ T := Finset.disjoint_right.mp hdisjT hi
          simp [stM, hnotT],
        rfl, rfl⟩
    have hinv' : invNat st' = invNat st + b := by
      have hfilt : Finset.univ.filter (fun i : K => (if i ∈ S₂ then true else stM.1 i) = true) = T ∪ S₂ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stM, Finset.mem_union]
        by_cases hi : i ∈ S₂ <;> simp [hi]
      show (Finset.univ.filter (fun i : K => (if i ∈ S₂ then true else stM.1 i) = true)).card +
        (if true = true then 0 else 1) = invNat st + b
      rw [hfilt, if_pos rfl, add_zero, Finset.card_union_of_disjoint hdisjT, hTcard, hS₂_eq]; omega
    exact ⟨st', hinv', hreach1.tail hstep⟩
  -- Special cases: `a = 0` (`b = 1`) or `b = 0` (`a = 1`), vs general `a ≥ 1, b ≥ 1`!
  let stStart : (K → Bool) × Bool := (fun i => decide (i ∈ S₁), false)
  let stEnd : (K → Bool) × Bool := (fun i => decide (i ∈ S₁), true)
  have hinv_start : invNat stStart = a + 2 := by
    simp only [invNat, stStart, Bool.false_eq_true, ↓reduceIte]
    have hfilt : Finset.univ.filter (fun i : K => decide (i ∈ S₁) = true) = S₁ := by ext i; simp
    rw [hfilt, hS₁_eq]
  have hinv_end : invNat stEnd = a + 1 := by
    simp only [invNat, stEnd, ↓reduceIte, add_zero]
    have hfilt : Finset.univ.filter (fun i : K => decide (i ∈ S₁) = true) = S₁ := by ext i; simp
    rw [hfilt, hS₁_eq]
  have hcop_ab : Nat.Coprime a b := hcop
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by rw [ha0] at hcop_ab; simpa [Nat.Coprime] using hcop_ab
    let stM : (K → Bool) × Bool := (fun i => decide (i ∈ S₂), true)
    have hinvM : invNat stM = 2 := by
      simp only [invNat, stM, ↓reduceIte, add_zero]
      have hfilt : Finset.univ.filter (fun i : K => decide (i ∈ S₂) = true) = S₂ := by ext i; simp
      rw [hfilt, hS₂_eq, hb1]
    have h1 : Relation.ReflTransGen (SwapStep S₁ ℱ) stStart stM :=
      singleSwap_reach S₁ ℱ hsingle stStart stM (by omega)
    let stF : (K → Bool) × Bool := (fun i => if i ∈ S₂ then false else stM.1 i, false)
    have hstep : SwapStep S₁ ℱ stM stF :=
      ⟨S₂, hS₂_mem, Or.inr hdisj.symm, fun i hi => by simp [stM, hi], rfl, rfl⟩
    have hinvF : invNat stF = 1 := by
      simp only [invNat, stF, Bool.false_eq_true, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : K => (if i ∈ S₂ then false else stM.1 i) = true) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, stM]
        by_cases hi : i ∈ S₂ <;> simp [hi]
      rw [hfilt, Finset.card_empty]
    have h2 : Relation.ReflTransGen (SwapStep S₁ ℱ) stF stEnd :=
      singleSwap_reach S₁ ℱ hsingle stF stEnd (by omega)
    exact (h1.tail hstep).trans h2
  · by_cases hb0 : b = 0
    · have ha1 : a = 1 := by rw [hb0] at hcop_ab; simpa [Nat.Coprime] using hcop_ab
      obtain ⟨st1, hinv1, hr1⟩ := hdown stStart (by omega) (by omega)
      exact hr1.trans (singleSwap_reach S₁ ℱ hsingle st1 stEnd (by omega))
    · have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      obtain ⟨st0, hinv0, hr0⟩ := hdown stStart (by omega) (by omega)
      have hinv0_eq : invNat st0 = 2 := by omega
      let N : ℕ := a + b
      have hN_pos : 0 < N := by omega
      haveI : NeZero N := ⟨by omega⟩
      have hwalk : ∀ m : ℕ, ∃ st,
          invNat st ≤ N ∧ 1 ≤ invNat st ∧
          ((invNat st - 1 : ℕ) : ZMod N) = (1 : ZMod N) + (m : ZMod N) * (b : ZMod N) ∧
          Relation.ReflTransGen (SwapStep S₁ ℱ) st0 st := by
        intro m
        induction m with
        | zero =>
          exact ⟨st0, by omega, by omega, by simp [hinv0_eq], Relation.ReflTransGen.refl⟩
        | succ m ih =>
          rcases ih with ⟨st, hleN, hge1, hmod, hreach⟩
          by_cases hlt : invNat st - 1 < a
          · obtain ⟨st', hinv', hstep⟩ := hup st hge1 (by omega)
            refine ⟨st', by omega, by omega, ?_, hreach.trans hstep⟩
            have hcast : ((invNat st' - 1 : ℕ) : ZMod N) = ((invNat st - 1 : ℕ) : ZMod N) + (b : ZMod N) := by
              have : invNat st' - 1 = (invNat st - 1) + b := by omega
              rw [this, Nat.cast_add]
            rw [hcast, hmod, Nat.cast_add, Nat.cast_one]; ring
          · obtain ⟨st', hinv', hstep⟩ := hdown st (by omega) (by omega)
            refine ⟨st', by omega, by omega, ?_, hreach.trans hstep⟩
            have hcast : ((invNat st' - 1 : ℕ) : ZMod N) + (a : ZMod N) = ((invNat st - 1 : ℕ) : ZMod N) := by
              have : (invNat st' - 1) + a = invNat st - 1 := by omega
              rw [← Nat.cast_add, this]
            have hsumN : (a : ZMod N) + (b : ZMod N) = 0 := by
              rw [← Nat.cast_add]; exact ZMod.natCast_self N
            have hstep_mod : ((invNat st' - 1 : ℕ) : ZMod N) = ((invNat st - 1 : ℕ) : ZMod N) + (b : ZMod N) := by
              linear_combination hcast - hsumN
            rw [hstep_mod, hmod, Nat.cast_add, Nat.cast_one]; ring
      have hcop_bN : Nat.Coprime b N := by
        dsimp only [N]
        rw [Nat.coprime_add_self_right]
        exact hcop.symm
      let u : (ZMod N)ˣ := ZMod.unitOfCoprime b hcop_bN
      let target_m : ZMod N := ((a : ZMod N) - 1) * (u⁻¹ : (ZMod N)ˣ)
      let m : ℕ := target_m.val
      have hm_cast : (m : ZMod N) = target_m := ZMod.natCast_zmod_val target_m
      obtain ⟨stF, hFleN, hFge1, hFmod, hFreach⟩ := hwalk m
      have hu_val : (u : ZMod N) = (b : ZMod N) := ZMod.coe_unitOfCoprime b hcop_bN
      have hFmod_a : ((invNat stF - 1 : ℕ) : ZMod N) = (a : ZMod N) := by
        rw [hFmod, hm_cast, ← hu_val]
        dsimp only [target_m]
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, add_sub_cancel]
      have hFval : invNat stF - 1 = a := by
        have h1 : ((invNat stF - 1 : ℕ) : ZMod N).val = invNat stF - 1 :=
          ZMod.val_natCast_of_lt (by omega)
        have h2 : (a : ZMod N).val = a := ZMod.val_natCast_of_lt (by omega)
        rw [← h1, ← h2, hFmod_a]
      have hinvF_eq : invNat stF = a + 1 := by omega
      exact (hr0.trans hFreach).trans
        (singleSwap_reach S₁ ℱ hsingle stF stEnd (by omega))

/-- **General Disjoint-Coprime Diamond Identifiability (`diamond_PGIdentifiable_of_disjoint_coprime`):**
For EVERY `k ≥ 3` and EVERY branch-subset family `ℱ ⊆ 2^{Fin k}` containing all singletons plus
ANY disjoint nonempty subsets `S₁, S₂ ∈ ℱ` with `3 ≤ S₁.card + S₂.card` and
`Nat.Coprime (S₁.card - 1) (S₂.card - 1)`, `diamondPremises k ℱ` identifies `P(E)` over ALL finite models! -/
theorem diamond_PGIdentifiable_of_disjoint_coprime (k : ℕ) (ℱ : Finset (Finset (Fin k)))
    (S₁ S₂ : Finset (Fin k))
    (hS₁_ne : 1 ≤ S₁.card) (hS₂_ne : 1 ≤ S₂.card)
    (hsum3 : 3 ≤ S₁.card + S₂.card)
    (hdisj : Disjoint S₁ S₂)
    (hcop : Nat.Coprime (S₁.card - 1) (S₂.card - 1))
    (hsingle : ∀ i : Fin k, ({i} : Finset (Fin k)) ∈ ℱ)
    (hS₁_mem : S₁ ∈ ℱ) (hS₂_mem : S₂ ∈ ℱ) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ := by
  have hP : (Finset.univ \ (Finset.univ : Finset (Fin (k + 2)))) = ∅ := by simp
  rw [← hP]
  let B : Fin k → Finset (Fin (k + 2)) := fun i => {vB i}
  have hBall : Finset.univ.biUnion B = branchSet k := by
    ext v; simp [B, branchSet, eq_comm]
  have hAUBall : ({vA k} : Finset (Fin (k + 2))) ∪ branchSet k = Finset.univ \ {vE k} := by
    ext v; simp only [Finset.mem_union, Finset.mem_singleton, branchSet, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · intro h; have := congrArg Fin.val h; simp [vA, vE] at this
      · intro h; have := congrArg Fin.val h; simp [vB, vE] at this; omega
    · intro hne
      by_cases hv0 : v.val = 0
      · exact Or.inl (Fin.ext hv0)
      · have hvE : v.val ≠ k + 1 := fun h => hne (Fin.ext h)
        exact Or.inr ⟨⟨v.val - 1, by omega⟩, Fin.ext (by simp [vB]; omega)⟩
  have hW : (Finset.univ : Finset (Fin (k + 2))) \ ({vA k} ∪ Finset.univ.biUnion B) = {vE k} := by
    rw [hBall, hAUBall]; ext v; simp
  refine admgSwapProj_PGIdentifiable (G := diamondGraph k) (𝒟 := diamondPremises k ℱ)
    (K := Fin k) (X_T := {vE k}) (P_T := Finset.univ) (A := {vA k}) (B := B)
    S₁ ℱ ?_ (Finset.subset_univ _) (fun _ => Finset.subset_univ _)
    ?_ ?_ (fun _ u => u.elim) (fun u => u.elim) (fun _ _ _ u => u.elim) (fun _ u => u.elim)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (disjointCoprimeSwapPath S₁ S₂ ℱ hS₁_ne hS₂_ne hsum3 hdisj hcop hsingle hS₁_mem hS₂_mem)
  · rw [hW]
  · intro i; rw [Finset.disjoint_singleton]; intro h
    have := congrArg Fin.val h; simp [vA, vB] at this
  · intro i j hne; simp only [B, Finset.disjoint_singleton]
    intro h; apply hne; exact Fin.ext (by have := congrArg Fin.val h; simp [vB] at this; omega)
  · intro i u hu a ha; simp only [B, Finset.mem_singleton] at hu ha; subst hu ha
    simp [diamondGraph, diamondDir, vA, vB]
  · intro w hw a ha; rw [hW] at hw; simp only [Finset.mem_singleton] at hw ha; subst hw ha
    simp [diamondGraph, diamondDir, vA, vE]
  · intro a ha w hw; rw [hW] at hw; simp only [Finset.mem_singleton] at hw ha; subst hw ha
    simp [diamondGraph, diamondDir, vA, vE]
  · intro i j _ u hu v hv; simp only [B, Finset.mem_singleton] at hu hv; subst hu hv
    simp [diamondGraph, diamondDir, vB]; omega
  · intro i w hw u hu; rw [hW] at hw; simp only [B, Finset.mem_singleton] at hw hu; subst hw hu
    simp [diamondGraph, diamondDir, vB, vE]
  · rw [hBall, hAUBall]
    have hcomp : Finset.univ \ (Finset.univ \ ({vE k} : Finset (Fin (k + 2)))) = {vE k} := by ext v; simp
    rw [hcomp]
    intro D M₁ M₂ _ _ heq obs
    exact heq (branchSet k, {vE k}) (Finset.mem_insert_self _ _) obs
  · intro S hS
    rw [hW]
    have hSimg : S.biUnion B = S.image (vB (k := k)) := by ext v; simp [B, eq_comm]
    rw [hSimg]
    intro D M₁ M₂ _ _ heq obs
    exact heq ({vE k}, Finset.univ \ (S.image vB ∪ {vE k}))
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨S, hS, rfl⟩)) obs

/-- **Exact Sharp Arithmetic Dichotomy for ALL Disjoint Pairs on ALL `k`-Branch Diamonds (`diamond_dichotomy_disjoint_pair`):**
For EVERY `k ≥ 3` and EVERY disjoint nonempty subsets `S₁, S₂ : Finset (Fin k)` with
`3 ≤ S₁.card + S₂.card`, let `ℱ := singletons ∪ {S₁, S₂}`. Then:
`PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔ Nat.Coprime (S₁.card - 1) (S₂.card - 1)`!
- `(←)` is proved by the universal multilinear engine `TCSwapProj.tensorSwapProj_eq` + cyclic Euclidean walk!
- `(→)` is proved by the unconditional all-`k` `ℤ_d` Fourier obstruction `TCFourierObstruction.zd_fourier_diamond_not_PGIdentifiable`! -/
theorem diamond_dichotomy_disjoint_pair (k : ℕ) (S₁ S₂ : Finset (Fin k))
    (hS₁_ne : 1 ≤ S₁.card) (hS₂_ne : 1 ≤ S₂.card)
    (hsum3 : 3 ≤ S₁.card + S₂.card)
    (hdisj : Disjoint S₁ S₂) :
    let ℱ : Finset (Finset (Fin k)) :=
      insert S₁ (insert S₂ ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))))
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      Nat.Coprime (S₁.card - 1) (S₂.card - 1) := by
  intro ℱ
  have hk1 : 1 ≤ k := by
    have hle : S₁.card + S₂.card ≤ k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Fintype.card_fin] using Finset.card_le_univ (S₁ ∪ S₂)
    omega
  constructor
  · intro hid
    by_contra hncop
    let d : ℕ := Nat.gcd (S₁.card - 1) (S₂.card - 1)
    have hd_ne1 : d ≠ 1 := hncop
    have hd_ne0 : d ≠ 0 := by
      intro h0
      have h1 : S₁.card - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
      have h2 : S₂.card - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
      omega
    have hd2 : 2 ≤ d := by omega
    apply diamond_not_PGIdentifiable_of_mod_dvd k d hk1 hd2 ℱ ?_ hid
    intro S hS
    simp only [ℱ, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
    have hmod_of_dvd : ∀ n : ℕ, 1 ≤ n → d ∣ (n - 1) → n % d = 1 % d := by
      intro n hn hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hn_eq : n = d * q + 1 := by omega
      rw [hn_eq, Nat.mul_add_mod]
    rcases hS with h1 | h2 | ⟨i, hi⟩
    · rw [h1]; exact hmod_of_dvd S₁.card hS₁_ne (Nat.gcd_dvd_left _ _)
    · rw [h2]; exact hmod_of_dvd S₂.card hS₂_ne (Nat.gcd_dvd_right _ _)
    · rw [← hi]; simp
  · intro hcop
    refine diamond_PGIdentifiable_of_disjoint_coprime k ℱ S₁ S₂ hS₁_ne hS₂_ne hsum3 hdisj hcop ?_ ?_ ?_
    · intro i
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

end DisjointCoprimeDichotomy

end TCFactorSwapProj
end Causality
