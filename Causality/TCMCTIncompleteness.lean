import Causality.TCCompleteness
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Matrix-Chain Trace Rule (MCT) & Formal Disproof of General Completeness of `TC` at `n = 5`

This module proves TWO major theorems:

1. **General-$n$ Soundness of the Matrix-Chain Trace Rule (`mct_trace_eq`, `mct_PGIdentifiable`):**
   On **any** finite Markovian DAG `G`, for **any** target `(X_T, P_T)` (`X_T ⊆ P_T`) and any
   3-node chain `b → c → d` inside `P_T` such that `b, c ∈ P_T \ X_T`, `pa(c) = {b}`, `pa(d) = {c}`,
   `ch(b) ∩ P_T = {c}`, and `ch(c) ∩ P_T = {d}`, the 4 partial-scope atoms
   - `Y := ({c}, V \ {b, c})` (`M_B M_C`),
   - `X := ({d}, V \ {c, d})` (`M_C M_D`),
   - `Z := ({d}, V \ {b, c, d})` (`M_B M_C M_D`),
   - `K := (X_T ∪ {b}, (V \ P_T) ∪ {c})` (`M_Bᵀ V M_Dᵀ`),
   **uniquely identify `Q(X_T, V \ P_T)` over ALL finite domains** — with ZERO positivity and
   ZERO rank assumptions! Algebraically, `MCT` implements the overlapping inclusion-exclusion
   `{b, c} + {c, d} - {b, c, d} = {c}` that `R3` and `HG` cannot express.

2. **Strict Incompleteness of `TC = R1 + R2 + R4 + R3 + HG` at `n = 5` (`tc_incomplete_general`):**
   On the 5-node, 5-edge Markovian DAG `G5` (`0→1, 0→4, 1→2, 2→3, 3→4`, i.e., `A→B, A→E, B→C, C→D, D→E`)
   with the 4-atom premise set `S4 = {P_{ADE}(C), P_{ABE}(D), P_{AE}(D), P_C(B, E)}` and target
   `T = P(E) = Q({4}, ∅)`:
   - **`g5_target_PGIdentifiable`**: `PGIdentifiable G5 S4 {4} ∅` holds (by `mct_PGIdentifiable`).
   - **`g5_target_not_TCDerivable`**: `¬ TCDerivable G5 S4 {4} Finset.univ` (equivalently
     `¬ TCIdentifies G5 S4 {4} ∅`), proved via an exact 9-atom inductive invariant `Cl9` closed
     under all 9 constructors of `TCDerivable` (with `HG` closed via the general
     `flip_overlap_obstruction` lemma).
   - **`tc_incomplete_general`**: Formally refutes completeness of `TC = R1 + R2 + R4 + R3 + HG`
     for general targets over all finite domains, even on purely Markovian 5-node DAGs.
-/

open scoped BigOperators Matrix

namespace Causality
namespace TCMCTIncompleteness

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness

/-! ### Part 1: Pure Matrix-Algebra Theorem (`mct_trace_eq`) -/

section MatrixAlgebra

/-- **Core Matrix-Chain Trace Identity (`mct_trace_eq`):**
Over ANY finite index types `I_A, I_B, I_C, I_D` and ANY real matrices (zero rank or positivity
assumptions!), if `M_B1 M_C1 = M_B2 M_C2`, `M_C1 M_D1 = M_C2 M_D2`, `M_B1 M_C1 M_D1 = M_B2 M_C2 M_D2`,
and `M_B1ᵀ V1 M_D1ᵀ = M_B2ᵀ V2 M_D2ᵀ`, then `Tr(K M_C1ᵀ) = Tr(K M_C2ᵀ)`! -/
theorem mct_trace_eq
    {I_A I_B I_C I_D : Type}
    [Fintype I_A] [DecidableEq I_A] [Fintype I_B] [DecidableEq I_B]
    [Fintype I_C] [DecidableEq I_C] [Fintype I_D] [DecidableEq I_D]
    (MB1 MB2 : Matrix I_A I_B ℝ) (MC1 MC2 : Matrix I_B I_C ℝ)
    (MD1 MD2 : Matrix I_C I_D ℝ) (V1 V2 : Matrix I_A I_D ℝ)
    (hY : MB1 * MC1 = MB2 * MC2)
    (hX : MC1 * MD1 = MC2 * MD2)
    (hZ : MB1 * MC1 * MD1 = MB2 * MC2 * MD2)
    (hK : MB1ᵀ * V1 * MD1ᵀ = MB2ᵀ * V2 * MD2ᵀ) :
    (MB1ᵀ * V1 * MD1ᵀ * MC1ᵀ).trace = (MB2ᵀ * V2 * MD2ᵀ * MC2ᵀ).trace := by
  classical
  set K : Matrix I_B I_C ℝ := MB1ᵀ * V1 * MD1ᵀ
  have hK2 : K = MB2ᵀ * V2 * MD2ᵀ := hK
  -- Finite basis of `W := range fK` and linear projection `π : (I_B → ℝ) →ₗ[ℝ] W`!
  let fK : (I_C → ℝ) →ₗ[ℝ] (I_B → ℝ) :=
    { toFun := K.mulVec
      map_add' := fun x y => Matrix.mulVec_add K x y
      map_smul' := fun r x => by simp [Matrix.mulVec_smul] }
  let W : Submodule ℝ (I_B → ℝ) := LinearMap.range fK
  let b := Module.Basis.ofVectorSpace ℝ W
  haveI : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le (le_top : W ≤ ⊤)
  letI : Fintype (Module.Basis.ofVectorSpaceIndex ℝ W) := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let π : (I_B → ℝ) →ₗ[ℝ] W := Submodule.linearProjOfIsCompl W W' hcompl
  have hπ_self : ∀ w : W, π w.val = w := Submodule.linearProjOfIsCompl_apply_left hcompl
  -- Coordinate functionals `φ k : (I_B → ℝ) →ₗ[ℝ] ℝ`!
  let φ : Module.Basis.ofVectorSpaceIndex ℝ W → (I_B → ℝ) →ₗ[ℝ] ℝ := fun k => (b.coord k).comp π
  -- Rank-1 decomposition `K i c = ∑ k, xk k i * yk k c`!
  let xk : Module.Basis.ofVectorSpaceIndex ℝ W → I_B → ℝ := fun k => (b k).val
  let yk : Module.Basis.ofVectorSpaceIndex ℝ W → I_C → ℝ := fun k c => φ k (fun i => K i c)
  have hK_col_mem : ∀ c : I_C, (fun i => K i c) ∈ W := by
    intro c
    refine ⟨Pi.single c 1, ?_⟩
    funext i
    simp [fK, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hK_decomp : ∀ i c, K i c = ∑ k, xk k i * yk k c := by
    intro i c
    let w : W := ⟨fun j => K j c, hK_col_mem c⟩
    have hsum : ∑ k, (b.repr w k) • (b k) = w := b.sum_repr w
    have hval := congrFun (congrArg Subtype.val hsum) i
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hval
    change w.val i = ∑ k, xk k i * yk k c
    rw [← hval]
    apply Finset.sum_congr rfl; intro k _
    have hcoord : φ k (fun j => K j c) = b.repr w k := by
      change (b.coord k) (π w.val) = b.repr w k
      rw [hπ_self w]; rfl
    dsimp only [xk, yk]
    rw [hcoord]; ring
  -- Each `xk k ∈ range (K) ⊆ range (MB1ᵀ)`, so `xk k = MB1ᵀ.mulVec (uk k)`!
  have hxk_in : ∀ k, ∃ u : I_A → ℝ, ∀ i, xk k i = ∑ a, u a * MB1 a i := by
    intro k
    obtain ⟨r, hr⟩ := (b k).2
    refine ⟨(V1 * MD1ᵀ).mulVec r, fun i => ?_⟩
    have h1 : xk k i = (K.mulVec r) i := congrFun hr.symm i
    rw [h1]
    have hmul : K.mulVec r = MB1ᵀ.mulVec ((V1 * MD1ᵀ).mulVec r) := by
      rw [Matrix.mulVec_mulVec]; simp [K, Matrix.mul_assoc]
    rw [hmul]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  -- Each `yk k = Kᵀ.mulVec (wk k) ∈ range (MD2)`, so `yk k = MD2.mulVec (vk k)`!
  have hyk_in : ∀ k, ∃ v : I_D → ℝ, ∀ c, yk k c = ∑ d, MD2 c d * v d := by
    intro k
    let wk : I_B → ℝ := fun i => φ k (Pi.single i 1)
    have hyk_lin : ∀ c, yk k c = (Kᵀ.mulVec wk) c := by
      intro c
      have hvec : (fun i => K i c) = ∑ i : I_B, (K i c) • (Pi.single i (1 : ℝ)) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      change φ k (fun i => K i c) = _
      rw [hvec, map_sum]
      simp [Matrix.mulVec, dotProduct, wk, map_smul, smul_eq_mul]
    have hKt : Kᵀ = MD2 * (V2ᵀ * MB2) := by
      rw [hK2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
    refine ⟨(V2ᵀ * MB2).mulVec wk, fun c => ?_⟩
    rw [hyk_lin c, hKt, ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  -- Core bilinear identity: for every `k`, `∑ i, ∑ c, xk k i * MC1 i c * yk k c = ∑ i, ∑ c, xk k i * MC2 i c * yk k c`!
  have hbilin : ∀ k,
      ∑ i, ∑ c, xk k i * MC1 i c * yk k c = ∑ i, ∑ c, xk k i * MC2 i c * yk k c := by
    intro k
    obtain ⟨u, hu⟩ := hxk_in k
    obtain ⟨v, hv⟩ := hyk_in k
    have hquad : ∀ M : Matrix I_B I_C ℝ,
        ∑ i, ∑ c, xk k i * M i c * yk k c = ∑ a, ∑ d, u a * (MB1 * M * MD2) a d * v d := by
      intro M
      simp_rw [hu, hv, Matrix.mul_apply]
      calc ∑ i, ∑ c, (∑ a, u a * MB1 a i) * M i c * (∑ d, MD2 c d * v d)
          = ∑ i, ∑ c, ∑ a, ∑ d, u a * MB1 a i * M i c * MD2 c d * v d := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _; ring
        _ = ∑ a, ∑ d, ∑ i, ∑ c, u a * MB1 a i * M i c * MD2 c d * v d := by
            rw [Finset.sum_comm]
            trans (∑ c, ∑ a, ∑ i, ∑ d, u a * MB1 a i * M i c * MD2 c d * v d)
            · apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro a _
              trans (∑ c, ∑ d, ∑ i, u a * MB1 a i * M i c * MD2 c d * v d)
              · apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro d _; rw [Finset.sum_comm]
        _ = ∑ a, ∑ d, u a * (∑ c, (∑ i, MB1 a i * M i c) * MD2 c d) * v d := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; ring
    rw [hquad MC1, hquad MC2]
    have hmat : MB1 * MC1 * MD2 = MB1 * MC2 * MD2 := by
      calc MB1 * MC1 * MD2 = MB2 * MC2 * MD2 := by rw [hY]
        _ = MB1 * MC1 * MD1 := hZ.symm
        _ = MB1 * (MC1 * MD1) := Matrix.mul_assoc _ _ _
        _ = MB1 * (MC2 * MD2) := by rw [hX]
        _ = MB1 * MC2 * MD2 := (Matrix.mul_assoc _ _ _).symm
    rw [hmat]
  -- Assemble traces!
  have htr : ∀ M : Matrix I_B I_C ℝ,
      (K * Mᵀ).trace = ∑ k, ∑ i, ∑ c, xk k i * M i c * yk k c := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [hK_decomp]
    calc ∑ i, ∑ c, (∑ k, xk k i * yk k c) * M i c
        = ∑ i, ∑ c, ∑ k, xk k i * M i c * yk k c := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k, ∑ i, ∑ c, xk k i * M i c * yk k c := by
          rw [Finset.sum_comm]
          trans (∑ c, ∑ k, ∑ i, xk k i * M i c * yk k c)
          · apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _; rw [Finset.sum_comm]
  rw [show MB2ᵀ * V2 * MD2ᵀ = K from hK2.symm, htr MC1, htr MC2]
  exact Finset.sum_congr rfl (fun k _ => hbilin k)

end MatrixAlgebra

/-! ### Part 2: General-$n$ Soundness of the Matrix-Chain Trace Rule (`mct_PGIdentifiable`) -/

section GeneralMCT

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Helper: Markovian `Q P o` is simply `∏ w ∈ P, M.pV w o l₀`. -/
private lemma markov_Q_eq [IsEmpty U] {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) (P : Finset V) (o : ObsAssign D) :
    M.Q P o = ∏ w ∈ P, M.pV w o (fun u => isEmptyElim u) := by
  unfold CausalModel.Q
  letI : Unique (∀ u : U, M.DomU u) :=
    { default := fun u => isEmptyElim u
      uniq := fun l => funext fun u => isEmptyElim u }
  rw [Fintype.sum_unique]
  change (∏ w ∈ P, M.pV w o (fun u => isEmptyElim u)) * (∏ u : U, M.pU u (isEmptyElim u)) = _
  simp

/-- **General-$n$ Matrix-Chain Trace Rule (`mct_PGIdentifiable`):**
On ANY finite Markovian DAG `G`, ANY target `(X_T, P_T)` with `X_T ⊆ P_T`, and ANY 3-node chain
`b → c → d` in `P_T` with `b, c ∈ P_T \ X_T`, `pa(c) = {b}`, `pa(d) = {c}`, `ch(b) ∩ P_T = {c}`,
`ch(c) ∩ P_T = {d}`, the 4 atoms `({c}, V \ {b, c})`, `({d}, V \ {c, d})`, `({d}, V \ {b, c, d})`,
and `(X_T ∪ {b}, (V \ P_T) ∪ {c})` uniquely identify `Q(X_T, V \ P_T)` over ALL finite domains
(even WITHOUT positivity)! -/
theorem mct_PGIdentifiable [IsEmpty U] (G : SemiMarkovianGraph V U)
    {𝒟 : Finset (Finset V × Finset V)} {X_T P_T : Finset V} (hXT : X_T ⊆ P_T)
    {b c d : V} (hbP : b ∈ P_T) (hbX : b ∉ X_T) (hcP : c ∈ P_T) (hcX : c ∉ X_T) (hdP : d ∈ P_T)
    (hbc : G.dir b c) (hcd : G.dir c d)
    (hpa_c : ∀ p, G.dir p c ↔ p = b)
    (hpa_d : ∀ p, G.dir p d ↔ p = c)
    (hch_b : ∀ w ∈ P_T, G.dir b w → w = c)
    (hch_c : ∀ w ∈ P_T, G.dir c w → w = d)
    (hY_in : ({c}, Finset.univ \ ({b, c} : Finset V)) ∈ 𝒟)
    (hX_in : ({d}, Finset.univ \ ({c, d} : Finset V)) ∈ 𝒟)
    (hZ_in : ({d}, Finset.univ \ ({b, c, d} : Finset V)) ∈ 𝒟)
    (hK_in : (X_T ∪ {b}, (Finset.univ \ P_T) ∪ {c}) ∈ 𝒟) :
    PGIdentifiable G 𝒟 X_T (Finset.univ \ P_T) := by
  classical
  have hbc_ne : b ≠ c := fun e => G.acyclic b (Relation.TransGen.single (e ▸ hbc))
  have hcd_ne : c ≠ d := fun e => G.acyclic c (Relation.TransGen.single (e ▸ hcd))
  have hbd_ne : b ≠ d := fun e => G.acyclic b (Relation.TransGen.tail (Relation.TransGen.single hbc) (e ▸ hcd))
  intro D M₁ M₂ _ _ heq obs
  let l0₁ : ∀ u : U, M₁.DomU u := fun u => isEmptyElim u
  let l0₂ : ∀ u : U, M₂.DomU u := fun u => isEmptyElim u
  let PaB : Finset V := Finset.univ.filter (fun p => G.dir p b)
  have hb_not_PaB : b ∉ PaB := fun h => G.acyclic b (Relation.TransGen.single (Finset.mem_filter.mp h).2)
  have hc_not_PaB : c ∉ PaB := fun h =>
    G.acyclic b (Relation.TransGen.tail (Relation.TransGen.single hbc) (Finset.mem_filter.mp h).2)
  have hd_not_PaB : d ∉ PaB := fun h =>
    G.acyclic b (Relation.TransGen.tail
      (Relation.TransGen.tail (Relation.TransGen.single hbc) hcd) (Finset.mem_filter.mp h).2)
  -- Index types for the 4-matrix chain!
  let I_A := ∀ p : PaB, D.Dom p.val
  let I_B := D.Dom b
  let I_C := D.Dom c
  let I_D := D.Dom d
  let arb : ObsAssign D := fun w => obs w
  -- Helper: put `(a : I_A, xb : I_B, xc : I_C, xd : I_D)` into `arb`!
  let mkObs : I_A → I_B → I_C → I_D → ObsAssign D := fun a xb xc xd w =>
    if hw : w = b then hw ▸ xb
    else if hwc : w = c then hwc ▸ xc
    else if hwd : w = d then hwd ▸ xd
    else if hwa : w ∈ PaB then a ⟨w, hwa⟩
    else arb w
  have hmk_b : ∀ a xb xc xd, mkObs a xb xc xd b = xb := fun _ _ _ _ => by simp [mkObs]
  have hmk_c : ∀ a xb xc xd, mkObs a xb xc xd c = xc := fun _ _ _ _ => by simp [mkObs, hbc_ne.symm]
  have hmk_d : ∀ a xb xc xd, mkObs a xb xc xd d = xd := fun _ _ _ _ => by
    simp [mkObs, hbd_ne.symm, hcd_ne.symm]
  have hmk_pa : ∀ a xb xc xd (p : PaB), mkObs a xb xc xd p.val = a p := by
    intro a xb xc xd p
    have hpb : p.val ≠ b := fun e => hb_not_PaB (e ▸ p.2)
    have hpc : p.val ≠ c := fun e => hc_not_PaB (e ▸ p.2)
    have hpd : p.val ≠ d := fun e => hd_not_PaB (e ▸ p.2)
    simp [mkObs, hpb, hpc, hpd, p.2]
  let xb0 : I_B := obs b
  let xc0 : I_C := obs c
  let xd0 : I_D := obs d
  let a0 : I_A := fun p => obs p.val
  -- Define the 4 matrices for a model `M`:
  let MB : ∀ (M : CausalModel G D), Matrix I_A I_B ℝ := fun M a xb =>
    M.pV b (mkObs a xb xc0 xd0) (fun u => isEmptyElim u)
  let MC : ∀ (M : CausalModel G D), Matrix I_B I_C ℝ := fun M xb xc =>
    M.pV c (mkObs a0 xb xc xd0) (fun u => isEmptyElim u)
  let MD : ∀ (M : CausalModel G D), Matrix I_C I_D ℝ := fun M xc xd =>
    M.pV d (mkObs a0 xb0 xc xd) (fun u => isEmptyElim u)
  -- Local evaluation lemmas for `pV b`, `pV c`, `pV d` at ANY assignment `o`!
  have hpV_b : ∀ (M : CausalModel G D) (o : ObsAssign D),
      M.pV b o (fun u => isEmptyElim u) = MB M (fun p => o p.val) (o b) := by
    intro M o; dsimp only [MB]
    refine M.pV_local b o _ _ _ (hmk_b (fun p => o p.val) (o b) xc0 xd0).symm
      (fun p hpb => ?_) (fun u => isEmptyElim u)
    have hpMem : p ∈ PaB := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb⟩
    exact (hmk_pa (fun q => o q.val) (o b) xc0 xd0 ⟨p, hpMem⟩).symm
  have hpV_c : ∀ (M : CausalModel G D) (o : ObsAssign D),
      M.pV c o (fun u => isEmptyElim u) = MC M (o b) (o c) := by
    intro M o; dsimp only [MC]
    refine M.pV_local c o _ _ _ (by rw [hmk_c]) (fun p hpc => ?_) (fun u => isEmptyElim u)
    have hpb : p = b := (hpa_c p).mp hpc
    subst hpb; rw [hmk_b]
  have hpV_d : ∀ (M : CausalModel G D) (o : ObsAssign D),
      M.pV d o (fun u => isEmptyElim u) = MD M (o c) (o d) := by
    intro M o; dsimp only [MD]
    refine M.pV_local d o _ _ _ (by rw [hmk_d]) (fun p hpd => ?_) (fun u => isEmptyElim u)
    have hpc : p = c := (hpa_d p).mp hpd
    subst hpc; rw [hmk_c]
  -- Check matrix equalities `hY`, `hX`, `hZ` directly from `heq`!
  have hY : MB M₁ * MC M₁ = MB M₂ * MC M₂ := by
    ext a xc
    have hQ : ∀ (M : CausalModel G D),
        M.QXY {c} (Finset.univ \ ({b, c} : Finset V)) (mkObs a xb0 xc xd0) = (MB M * MC M) a xc := by
      intro M
      unfold CausalModel.QXY
      rw [compl_compl']
      let oOf : I_B → ObsAssign D := fun xb => mkObs a xb xc xd0
      have hset : Finset.univ.filter (fun o' => AgreeOn ({c} ∪ (Finset.univ \ ({b, c} : Finset V))) o'
            (mkObs a xb0 xc xd0)) = Finset.univ.image oOf := by
        ext o'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hag
          refine ⟨o' b, funext fun w => ?_⟩
          by_cases hwb : w = b
          · subst hwb; dsimp only [oOf]; rw [hmk_b]
          · have hwU : w ∈ ({c} : Finset V) ∪ (Finset.univ \ ({b, c} : Finset V)) := by
              by_cases hwc : w = c <;> simp [hwc, hwb]
            have := hag w hwU
            rw [this]
            dsimp only [oOf, mkObs]; simp [hwb]
        · rintro ⟨xb, rfl⟩ w hw
          have hwb : w ≠ b := by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (Finset.mem_singleton.mp h1) ▸ hbc_ne.symm
            · exact fun e => (Finset.mem_sdiff.mp h2).2 (by simp [e])
          dsimp only [oOf, mkObs]; simp [hwb]
      rw [hset, Finset.sum_image (fun x _ y _ h => by
        have := congrFun h b; simpa [oOf, hmk_b] using this)]
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro xb _
      rw [markov_Q_eq, Finset.prod_pair hbc_ne, hpV_b, hpV_c]
      have hpa_eq : (fun p : PaB => oOf xb p.val) = a := funext (fun p => hmk_pa a xb xc xd0 p)
      rw [hpa_eq]; dsimp only [oOf]; rw [hmk_b, hmk_c]
    rw [← hQ M₁, ← hQ M₂]
    exact heq _ hY_in (mkObs a xb0 xc xd0)
  have hX : MC M₁ * MD M₁ = MC M₂ * MD M₂ := by
    ext xb xd
    have hQ : ∀ (M : CausalModel G D),
        M.QXY {d} (Finset.univ \ ({c, d} : Finset V)) (mkObs a0 xb xc0 xd) = (MC M * MD M) xb xd := by
      intro M
      unfold CausalModel.QXY
      rw [compl_compl']
      let oOf : I_C → ObsAssign D := fun xc => mkObs a0 xb xc xd
      have hset : Finset.univ.filter (fun o' => AgreeOn ({d} ∪ (Finset.univ \ ({c, d} : Finset V))) o'
            (mkObs a0 xb xc0 xd)) = Finset.univ.image oOf := by
        ext o'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hag
          refine ⟨o' c, funext fun w => ?_⟩
          by_cases hwc : w = c
          · subst hwc; dsimp only [oOf]; rw [hmk_c]
          · have hwU : w ∈ ({d} : Finset V) ∪ (Finset.univ \ ({c, d} : Finset V)) := by
              by_cases hwd : w = d <;> simp [hwd, hwc]
            have := hag w hwU
            rw [this]
            dsimp only [oOf, mkObs]; by_cases hwb : w = b <;> simp [hwb, hwc]
        · rintro ⟨xc, rfl⟩ w hw
          have hwc : w ≠ c := by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (Finset.mem_singleton.mp h1) ▸ hcd_ne.symm
            · exact fun e => (Finset.mem_sdiff.mp h2).2 (by simp [e])
          dsimp only [oOf, mkObs]; by_cases hwb : w = b <;> simp [hwb, hwc]
      rw [hset, Finset.sum_image (fun x _ y _ h => by
        have := congrFun h c; simpa [oOf, hmk_c] using this)]
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro xc _
      rw [markov_Q_eq, Finset.prod_pair hcd_ne, hpV_c, hpV_d]; dsimp only [oOf]; rw [hmk_b, hmk_c, hmk_d]
    rw [← hQ M₁, ← hQ M₂]
    exact heq _ hX_in (mkObs a0 xb xc0 xd)
  have hZ : MB M₁ * MC M₁ * MD M₁ = MB M₂ * MC M₂ * MD M₂ := by
    ext a xd
    have hQ : ∀ (M : CausalModel G D),
        M.QXY {d} (Finset.univ \ ({b, c, d} : Finset V)) (mkObs a xb0 xc0 xd) =
        (MB M * MC M * MD M) a xd := by
      intro M
      unfold CausalModel.QXY
      rw [compl_compl']
      let oOf : I_B × I_C → ObsAssign D := fun p => mkObs a p.1 p.2 xd
      have hset : Finset.univ.filter (fun o' => AgreeOn ({d} ∪ (Finset.univ \ ({b, c, d} : Finset V))) o'
            (mkObs a xb0 xc0 xd)) = Finset.univ.image oOf := by
        ext o'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hag
          refine ⟨(o' b, o' c), funext fun w => ?_⟩
          by_cases hwb : w = b
          · subst hwb; dsimp only [oOf]; rw [hmk_b]
          · by_cases hwc : w = c
            · subst hwc; dsimp only [oOf]; rw [hmk_c]
            · have hwU : w ∈ ({d} : Finset V) ∪ (Finset.univ \ ({b, c, d} : Finset V)) := by
                by_cases hwd : w = d <;> simp [hwd, hwb, hwc]
              have := hag w hwU
              rw [this]
              dsimp only [oOf, mkObs]; simp [hwb, hwc]
        · rintro ⟨⟨xb, xc⟩, rfl⟩ w hw
          have hwb : w ≠ b := by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (Finset.mem_singleton.mp h1) ▸ hbd_ne.symm
            · exact fun e => (Finset.mem_sdiff.mp h2).2 (by simp [e])
          have hwc : w ≠ c := by
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (Finset.mem_singleton.mp h1) ▸ hcd_ne.symm
            · exact fun e => (Finset.mem_sdiff.mp h2).2 (by simp [e])
          dsimp only [oOf, mkObs]; simp [hwb, hwc]
      rw [hset, Finset.sum_image (fun p₁ _ p₂ _ h => Prod.ext
        (by have := congrFun h b; simpa [oOf, hmk_b] using this)
        (by have := congrFun h c; simpa [oOf, hmk_c] using this))]
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro xc _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro xb _
      rw [markov_Q_eq]
      have hprod3 : ∏ w ∈ ({b, c, d} : Finset V), M.pV w (oOf (xb, xc)) (fun u => isEmptyElim u) =
          M.pV b (oOf (xb, xc)) (fun u => isEmptyElim u) *
          M.pV c (oOf (xb, xc)) (fun u => isEmptyElim u) *
          M.pV d (oOf (xb, xc)) (fun u => isEmptyElim u) := by
        rw [Finset.prod_insert (by simp [hbc_ne, hbd_ne]), Finset.prod_pair hcd_ne]; ring
      rw [hprod3, hpV_b, hpV_c, hpV_d]
      have hpa_eq : (fun p : PaB => oOf (xb, xc) p.val) = a := funext (fun p => hmk_pa a xb xc xd p)
      rw [hpa_eq]; dsimp only [oOf]; rw [hmk_b, hmk_c, hmk_d]
    rw [← hQ M₁, ← hQ M₂]
    exact heq _ hZ_in (mkObs a xb0 xc0 xd)
  -- Build the coupling matrix `V M : Matrix I_A I_D ℝ` (summing over all `w ∉ {b, c}` matching `obs` on `U_T`!)
  let U_T := X_T ∪ (Finset.univ \ P_T)
  let RestV : Finset V := Finset.univ \ ({b, c} : Finset V)
  let RestP : Finset V := P_T \ ({b, c, d} : Finset V)
  let patchBC : (∀ w : RestV, D.Dom w.val) → I_B → I_C → ObsAssign D := fun r xb xc w =>
    if hwb : w = b then hwb ▸ xb
    else if hwc : w = c then hwc ▸ xc
    else r ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hwb, hwc]⟩⟩
  have hpatch_b : ∀ r xb xc, patchBC r xb xc b = xb := fun _ _ _ => by simp [patchBC]
  have hpatch_c : ∀ r xb xc, patchBC r xb xc c = xc := fun _ _ _ => by simp [patchBC, hbc_ne.symm]
  have hpatch_rest : ∀ r xb xc (w : RestV), patchBC r xb xc w.val = r w := by
    intro r xb xc w
    have hwb : w.val ≠ b := fun e => (Finset.mem_sdiff.mp w.2).2 (by simp [e])
    have hwc : w.val ≠ c := fun e => (Finset.mem_sdiff.mp w.2).2 (by simp [e])
    simp [patchBC, hwb, hwc]
  let splitBC : ObsAssign D ≃ (I_B × I_C) × (∀ w : RestV, D.Dom w.val) :=
    { toFun := fun o => ((o b, o c), fun w => o w.val)
      invFun := fun p => patchBC p.2 p.1.1 p.1.2
      left_inv := fun o => by
        funext w
        by_cases hwb : w = b
        · subst hwb; simp [patchBC]
        · by_cases hwc : w = c
          · subst hwc; simp [patchBC, hbc_ne.symm]
          · simp [patchBC, hwb, hwc]
      right_inv := fun ⟨⟨xb, xc⟩, r⟩ =>
        Prod.ext (Prod.ext (hpatch_b r xb xc) (hpatch_c r xb xc)) (funext (hpatch_rest r xb xc)) }
  have hbNotUT : b ∉ U_T := by simp [U_T, hbX, hbP]
  have hcNotUT : c ∉ U_T := by simp [U_T, hcX, hcP]
  have hUT_indep : ∀ r xb xc,
      AgreeOn U_T (patchBC r xb xc) obs ↔ AgreeOn U_T (patchBC r xb0 xc0) obs := by
    intro r xb xc; constructor <;> intro h w hw
    · have hwb : w ≠ b := fun e => hbNotUT (e ▸ hw)
      have hwc : w ≠ c := fun e => hcNotUT (e ▸ hw)
      simpa [patchBC, hwb, hwc] using h w hw
    · have hwb : w ≠ b := fun e => hbNotUT (e ▸ hw)
      have hwc : w ≠ c := fun e => hcNotUT (e ▸ hw)
      simpa [patchBC, hwb, hwc] using h w hw
  have hRestP_indep : ∀ (M : CausalModel G D) r xb xc,
      ∏ w ∈ RestP, M.pV w (patchBC r xb xc) (fun u => isEmptyElim u) =
      ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u) := by
    intro M r xb xc
    apply Finset.prod_congr rfl; intro w hw
    obtain ⟨hwP, hwNot3⟩ := Finset.mem_sdiff.mp hw
    have hwb : w ≠ b := fun e => hwNot3 (by simp [e])
    have hwc : w ≠ c := fun e => hwNot3 (by simp [e])
    have hwd : w ≠ d := fun e => hwNot3 (by simp [e])
    refine M.pV_local w _ _ _ _ (by simp [patchBC, hwb, hwc]) (fun p hpw => ?_) (fun u => isEmptyElim u)
    have hpb : p ≠ b := fun e => hwc (hch_b w hwP (e ▸ hpw))
    have hpc : p ≠ c := fun e => hwd (hch_c w hwP (e ▸ hpw))
    simp [patchBC, hpb, hpc]
  -- Define `V M a xd` by summing over `r : ∀ w : RestV, D.Dom w.val` matching `(a, xd)` and `U_T`!
  let aOf : (∀ w : RestV, D.Dom w.val) → I_A := fun r p =>
    r ⟨p.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hb_not_PaB (e ▸ p.2), fun e => hc_not_PaB (e ▸ p.2)⟩⟩⟩
  let dOf : (∀ w : RestV, D.Dom w.val) → I_D := fun r =>
    r ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hbd_ne.symm, hcd_ne.symm]⟩⟩
  let Vmat : ∀ (M : CausalModel G D), Matrix I_A I_D ℝ := fun M a xd =>
    ∑ r : ∀ w : RestV, D.Dom w.val,
      (if aOf r = a ∧ dOf r = xd ∧ AgreeOn U_T (patchBC r xb0 xc0) obs then (1 : ℝ) else 0) *
      ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u)
  -- Helper: evaluate `M.QXY (X_T ∪ {b}) ((univ \ P_T) ∪ {c}) obsBC` as an `r`-sum once!
  have hK_sum : ∀ (M : CausalModel G D) (xb : I_B) (xc : I_C),
      M.QXY (X_T ∪ {b}) ((Finset.univ \ P_T) ∪ {c})
        (Function.update (Function.update obs b xb) c xc) =
      ∑ r : ∀ w : RestV, D.Dom w.val,
        if AgreeOn U_T (patchBC r xb xc) obs then M.Q (P_T.erase c) (patchBC r xb xc) else 0 := by
    intro M xb xc
    have hP_K : Finset.univ \ ((Finset.univ \ P_T) ∪ {c}) = P_T.erase c := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_erase, not_or, not_not, and_comm]
    have hUK : (X_T ∪ {b}) ∪ ((Finset.univ \ P_T) ∪ {c}) = U_T ∪ {b, c} := by
      ext w; simp only [U_T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
      · rintro ((h | h) | (h | h))
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    unfold CausalModel.QXY
    rw [hP_K, hUK, Finset.sum_filter, ← Equiv.sum_comp splitBC.symm, Fintype.sum_prod_type]
    let obsBC := Function.update (Function.update obs b xb) c xc
    have hobsBC_b : obsBC b = xb := by simp [obsBC, hbc_ne]
    have hobsBC_c : obsBC c = xc := by simp [obsBC]
    have hobsBC_U : ∀ w ∈ U_T, obsBC w = obs w := by
      intro w hw
      have hwb : w ≠ b := fun e => hbNotUT (e ▸ hw)
      have hwc : w ≠ c := fun e => hcNotUT (e ▸ hw)
      simp [obsBC, hwb, hwc]
    rw [Finset.sum_eq_single (xb, xc)]
    · apply Finset.sum_congr rfl; intro r _
      have hag_iff : AgreeOn (U_T ∪ {b, c}) (patchBC r xb xc) obsBC ↔
          AgreeOn U_T (patchBC r xb xc) obs := by
        constructor
        · intro h w hw; rw [← hobsBC_U w hw]; exact h w (Finset.mem_union_left _ hw)
        · intro h w hw
          rcases Finset.mem_union.mp hw with hwU | hwBC
          · rw [hobsBC_U w hwU]; exact h w hwU
          · rcases Finset.mem_insert.mp hwBC with rfl | hwC
            · rw [hpatch_b, hobsBC_b]
            · rw [Finset.mem_singleton.mp hwC, hpatch_c, hobsBC_c]
      change (if AgreeOn (U_T ∪ {b, c}) (patchBC r xb xc) obsBC then M.Q (P_T.erase c) (patchBC r xb xc) else 0) = _
      simp only [hag_iff]
    · rintro ⟨xb', xc'⟩ _ hne
      apply Finset.sum_eq_zero; intro r _
      have hnot : ¬ AgreeOn (U_T ∪ {b, c}) (patchBC r xb' xc') obsBC := by
        intro h; apply hne
        have h1 := h b (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        have h2 := h c (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        rw [hpatch_b, hobsBC_b] at h1; rw [hpatch_c, hobsBC_c] at h2
        exact Prod.ext h1 h2
      exact ite_eq_right_iff.mpr (fun h => absurd h hnot)
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Key identity: `(MB Mᵀ * Vmat M * MD Mᵀ) xb xc = M.QXY (X_T ∪ {b}) ((univ \ P_T) ∪ {c}) (patchBC _ xb xc)`!
  have hK_formula : ∀ (M : CausalModel G D) (xb : I_B) (xc : I_C),
      ((MB M)ᵀ * Vmat M * (MD M)ᵀ) xb xc =
      M.QXY (X_T ∪ {b}) ((Finset.univ \ P_T) ∪ {c})
        (Function.update (Function.update obs b xb) c xc) := by
    intro M xb xc
    have hprod_K : ∀ r, ∏ w ∈ P_T.erase c, M.pV w (patchBC r xb xc) (fun u => isEmptyElim u) =
        MB M (aOf r) xb * MD M xc (dOf r) *
        ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u) := by
      intro r
      have hsplitP : P_T.erase c = insert b (insert d RestP) := by
        ext w; simp only [RestP, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hwc, hwP⟩
          by_cases hwb : w = b
          · left; exact hwb
          · by_cases hwd : w = d
            · right; left; exact hwd
            · right; right; exact ⟨hwP, by simp [hwb, hwc, hwd]⟩
        · rintro (rfl | rfl | ⟨hwP, hwNot⟩)
          · exact ⟨hbc_ne, hbP⟩
          · exact ⟨hcd_ne.symm, hdP⟩
          · exact ⟨fun e => hwNot (by simp [e]), hwP⟩
      rw [hsplitP, Finset.prod_insert (by simp [RestP, hbd_ne]),
        Finset.prod_insert (by simp [RestP]), hpV_b, hpV_d, hRestP_indep]
      have ha_eq : (fun p : PaB => patchBC r xb xc p.val) = aOf r := funext fun p =>
        hpatch_rest r xb xc ⟨p.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hb_not_PaB (e ▸ p.2), fun e => hc_not_PaB (e ▸ p.2)⟩⟩⟩
      have hd_eq : patchBC r xb xc d = dOf r :=
        hpatch_rest r xb xc ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hbd_ne.symm, hcd_ne.symm]⟩⟩
      rw [ha_eq, hd_eq, hpatch_b, hpatch_c]; ring
    rw [hK_sum M xb xc]
    have hRHS : ∑ r : ∀ w : RestV, D.Dom w.val,
          (if AgreeOn U_T (patchBC r xb xc) obs then M.Q (P_T.erase c) (patchBC r xb xc) else 0) =
        ∑ r : ∀ w : RestV, D.Dom w.val,
          (if AgreeOn U_T (patchBC r xb0 xc0) obs then (1 : ℝ) else 0) *
          (MB M (aOf r) xb * MD M xc (dOf r) *
            ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u)) := by
      apply Finset.sum_congr rfl; intro r _
      simp only [hUT_indep r xb xc, markov_Q_eq, hprod_K]
      split_ifs <;> simp
    rw [hRHS]
    -- Expand LHS `(MB Mᵀ * Vmat M * MD Mᵀ) xb xc`!
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Vmat]
    calc ∑ xd, (∑ a, MB M a xb *
            ∑ r, (if aOf r = a ∧ dOf r = xd ∧ AgreeOn U_T (patchBC r xb0 xc0) obs then (1 : ℝ) else 0) *
              ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u)) * MD M xc xd
        = ∑ xd, ∑ a, ∑ r,
            (if aOf r = a ∧ dOf r = xd ∧ AgreeOn U_T (patchBC r xb0 xc0) obs then (1 : ℝ) else 0) *
            (MB M a xb * MD M xc xd *
              ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u)) := by
          apply Finset.sum_congr rfl; intro xd _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro r _; ring
      _ = ∑ r, ∑ xd, ∑ a,
            (if aOf r = a ∧ dOf r = xd ∧ AgreeOn U_T (patchBC r xb0 xc0) obs then (1 : ℝ) else 0) *
            (MB M a xb * MD M xc xd *
              ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u)) := by
          rw [Finset.sum_comm]
          trans (∑ a, ∑ r, ∑ xd,
            (if aOf r = a ∧ dOf r = xd ∧ AgreeOn U_T (patchBC r xb0 xc0) obs then (1 : ℝ) else 0) *
            (MB M a xb * MD M xc xd *
              ∏ w ∈ RestP, M.pV w (patchBC r xb0 xc0) (fun u => isEmptyElim u)))
          · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_eq_single (dOf r)]
          · rw [Finset.sum_eq_single (aOf r)]
            · simp
            · intro a _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro xd _ hne; exact Finset.sum_eq_zero (fun a _ => by simp [hne.symm])
          · intro h; exact absurd (Finset.mem_univ _) h
  -- Hence `hK`: `(MB M₁)ᵀ * Vmat M₁ * (MD M₁)ᵀ = (MB M₂)ᵀ * Vmat M₂ * (MD M₂)ᵀ`!
  have hK : (MB M₁)ᵀ * Vmat M₁ * (MD M₁)ᵀ = (MB M₂)ᵀ * Vmat M₂ * (MD M₂)ᵀ := by
    ext xb xc
    rw [hK_formula M₁ xb xc, hK_formula M₂ xb xc]
    exact heq _ hK_in _
  -- Target formula: `M.QXY X_T (univ \ P_T) obs = ((MB M)ᵀ * Vmat M * (MD M)ᵀ * (MC M)ᵀ).trace`!
  have hT_formula : ∀ (M : CausalModel G D),
      M.QXY X_T (Finset.univ \ P_T) obs = ((MB M)ᵀ * Vmat M * (MD M)ᵀ * (MC M)ᵀ).trace := by
    intro M
    unfold CausalModel.QXY
    rw [compl_compl', Finset.sum_filter, ← Equiv.sum_comp splitBC.symm, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_congr rfl; intro xb _
    apply Finset.sum_congr rfl; intro xc _
    have hmul_eq : (∑ j, (∑ j_1, MB M j_1 xb * Vmat M j_1 j) * MD M xc j) =
        ((MB M)ᵀ * Vmat M * (MD M)ᵀ) xb xc := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hmul_eq, hK_formula M xb xc, hK_sum M xb xc, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r _
    have hterm : M.Q P_T (patchBC r xb xc) = M.Q (P_T.erase c) (patchBC r xb xc) * MC M xb xc := by
      rw [markov_Q_eq, markov_Q_eq, ← Finset.mul_prod_erase P_T _ hcP, hpV_c, hpatch_b, hpatch_c,
        mul_comm]
    change (if AgreeOn U_T (patchBC r xb xc) obs then M.Q P_T (patchBC r xb xc) else 0) =
      (if AgreeOn U_T (patchBC r xb xc) obs then M.Q (P_T.erase c) (patchBC r xb xc) else 0) * MC M xb xc
    by_cases h : AgreeOn U_T (patchBC r xb xc) obs
    · simp only [h, ↓reduceIte, hterm]
    · simp only [h, ↓reduceIte, zero_mul]
  rw [hT_formula M₁, hT_formula M₂]
  exact mct_trace_eq (MB M₁) (MB M₂) (MC M₁) (MC M₂) (MD M₁) (MD M₂) (Vmat M₁) (Vmat M₂) hY hX hZ hK

end GeneralMCT

/-! ### Part 3: General Overlap-Barrier Obstruction for `FlipStep` (`HG`) -/

section FlipObstruction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Vertex-level flip step: flip all vertices of a subset `T ⊆ P` that currently share label `b`. -/
def VFlipStep (ok : Finset V → Prop) (s t : Finset V) : Prop :=
  ∃ T : Finset V, ok T ∧
    ((Disjoint s T ∧ t = s ∪ T) ∨ (T ⊆ s ∧ t = s \ T))

/-- Project any block-level `FlipStep` path on `ι → Bool` to a vertex-level `VFlipStep` path
from `∅` to `P := Finset.univ.biUnion S`! -/
lemma flipPath_to_vFlipPath {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Finset V} (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {𝒥 : Finset (Finset ι)} {okV : Finset V → Prop}
    (hok : ∀ J ∈ 𝒥, okV (J.biUnion S))
    {σ τ : ι → Bool} (hr : Relation.ReflTransGen (FlipStep (· ∈ 𝒥)) σ τ) :
    Relation.ReflTransGen (VFlipStep okV)
      ((Finset.univ.filter (fun i => σ i = true)).biUnion S)
      ((Finset.univ.filter (fun i => τ i = true)).biUnion S) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail σ₁ σ₂ _ hstep ih =>
    obtain ⟨J, b, hJ, hσ₁, rfl⟩ := hstep
    refine Relation.ReflTransGen.tail ih ⟨J.biUnion S, hok J hJ, ?_⟩
    cases b with
    | false =>
      left
      constructor
      · rw [Finset.disjoint_biUnion_left]; intro i hi
        rw [Finset.disjoint_biUnion_right]; intro j hj
        have hij : i ≠ j := by
          intro h; subst h
          have h1 := (Finset.mem_filter.mp hi).2
          have h2 := hσ₁ i hj
          rw [h2] at h1; cases h1
        exact hdisj i j hij
      · ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, flipOn]
        constructor
        · rintro ⟨i, hi, hvi⟩
          by_cases hiJ : i ∈ J
          · right; exact ⟨i, hiJ, hvi⟩
          · left; exact ⟨i, by simpa [hiJ] using hi, hvi⟩
        · rintro (⟨i, hi, hvi⟩ | ⟨i, hiJ, hvi⟩)
          · have hiNotJ : i ∉ J := fun h => by have := hσ₁ i h; rw [this] at hi; cases hi
            exact ⟨i, by simp [hiNotJ, hi], hvi⟩
          · exact ⟨i, by simp [hiJ, hσ₁ i hiJ], hvi⟩
    | true =>
      right
      constructor
      · intro v hv
        obtain ⟨i, hiJ, hvi⟩ := Finset.mem_biUnion.mp hv
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₁ i hiJ⟩, hvi⟩
      · ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, flipOn]
        constructor
        · rintro ⟨i, hi, hvi⟩
          have hiNotJ : i ∉ J := fun h => by simp [h, hσ₁ i h] at hi
          refine ⟨⟨i, by simpa [hiNotJ] using hi, hvi⟩, ?_⟩
          rintro ⟨j, hjJ, hvj⟩
          have hij : i ≠ j := fun e => hiNotJ (e ▸ hjJ)
          exact Finset.disjoint_left.mp (hdisj i j hij) hvi hvj
        · rintro ⟨⟨i, hi, hvi⟩, hnotJ⟩
          have hiNotJ : i ∉ J := fun h => hnotJ ⟨i, h, hvi⟩
          exact ⟨i, by simp [hiNotJ, hi], hvi⟩

/-- Obstruction 1: if some `v ∈ P` belongs to NO valid move `T`, `P` is unreachable from `∅`! -/
lemma not_vFlipReach_of_missing {ok : Finset V → Prop} {P : Finset V} {v : V}
    (hvP : v ∈ P) (hno : ∀ T, ok T → v ∉ T) :
    ¬ Relation.ReflTransGen (VFlipStep ok) ∅ P := by
  intro hr
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep ok) ∅ s → v ∉ s := by
    intro s hp; induction hp with
    | refl => exact Finset.notMem_empty v
    | @tail s₁ s₂ _ hstep ih =>
      obtain ⟨T, hT, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hstep
      · simp [ih, hno T hT]
      · simp [ih]
  exact hinv P hr hvP

/-- **Obstruction 2 (`not_vFlipReach_of_overlap`):**
If `u, w ∈ P` and barrier `M ⊆ P` satisfy:
1. `∀ T, ok T → ¬ (u ∈ T ∧ w ∈ T)`,
2. `∀ T, ok T → u ∈ T → M ⊆ T`,
3. `∀ T, ok T → w ∈ T → ∃ m ∈ M, m ∈ T`,
4. `∀ T, ok T → ∀ m ∈ M, m ∈ T → u ∈ T ∨ w ∈ T`,
then `P` is unreachable from `∅` by `VFlipStep ok`! -/
lemma not_vFlipReach_of_overlap {ok : Finset V → Prop} {P M : Finset V} {u w : V}
    (huP : u ∈ P) (hwP : w ∈ P)
    (h1 : ∀ T, ok T → ¬ (u ∈ T ∧ w ∈ T))
    (h2 : ∀ T, ok T → u ∈ T → M ⊆ T)
    (h3 : ∀ T, ok T → w ∈ T → ∃ m ∈ M, m ∈ T)
    (h4 : ∀ T, ok T → ∀ m ∈ M, m ∈ T → u ∈ T ∨ w ∈ T) :
    ¬ Relation.ReflTransGen (VFlipStep ok) ∅ P := by
  intro hr
  have hinv : ∀ s, Relation.ReflTransGen (VFlipStep ok) ∅ s →
      ¬ (u ∈ s ∧ w ∈ s) ∧ (u ∈ s → M ⊆ s) ∧ (w ∈ s → ∃ m ∈ M, m ∈ s) := by
    intro s hp; induction hp with
    | refl => simp
    | @tail s₁ s₂ _ hstep ih =>
      obtain ⟨hnot, huM, hwM⟩ := ih
      obtain ⟨T, hT, ⟨hdisj, rfl⟩ | ⟨hTsub, rfl⟩⟩ := hstep
      · refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hu, hw⟩
          rcases Finset.mem_union.mp hu with hu1 | huT <;>
            rcases Finset.mem_union.mp hw with hw1 | hwT
          · exact hnot ⟨hu1, hw1⟩
          · obtain ⟨m, hmM, hmT⟩ := h3 T hT hwT
            exact Finset.disjoint_left.mp hdisj (huM hu1 hmM) hmT
          · obtain ⟨m, hmM, hm1⟩ := hwM hw1
            exact Finset.disjoint_left.mp hdisj hm1 (h2 T hT huT hmM)
          · exact h1 T hT ⟨huT, hwT⟩
        · intro hu
          rcases Finset.mem_union.mp hu with hu1 | huT
          · exact (huM hu1).trans Finset.subset_union_left
          · exact (h2 T hT huT).trans Finset.subset_union_right
        · intro hw
          rcases Finset.mem_union.mp hw with hw1 | hwT
          · obtain ⟨m, hmM, hm1⟩ := hwM hw1
            exact ⟨m, hmM, Finset.mem_union_left _ hm1⟩
          · obtain ⟨m, hmM, hmT⟩ := h3 T hT hwT
            exact ⟨m, hmM, Finset.mem_union_right _ hmT⟩
      · refine ⟨?_, ?_, ?_⟩
        · rintro ⟨hu, hw⟩
          exact hnot ⟨(Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hw).1⟩
        · intro hu m hmM
          obtain ⟨hu1, huNotT⟩ := Finset.mem_sdiff.mp hu
          have hwNot1 : w ∉ s₁ := fun hw1 => hnot ⟨hu1, hw1⟩
          have hwNotT : w ∉ T := fun hwT => hwNot1 (hTsub hwT)
          have hmNotT : m ∉ T := fun hmT => (h4 T hT m hmM hmT).elim huNotT hwNotT
          exact Finset.mem_sdiff.mpr ⟨huM hu1 hmM, hmNotT⟩
        · intro hw
          obtain ⟨hw1, hwNotT⟩ := Finset.mem_sdiff.mp hw
          have huNot1 : u ∉ s₁ := fun hu1 => hnot ⟨hu1, hw1⟩
          have huNotT : u ∉ T := fun huT => huNot1 (hTsub huT)
          obtain ⟨m, hmM, hm1⟩ := hwM hw1
          have hmNotT : m ∉ T := fun hmT => (h4 T hT m hmM hmT).elim huNotT hwNotT
          exact ⟨m, hmM, Finset.mem_sdiff.mpr ⟨hm1, hmNotT⟩⟩
  exact (hinv P hr).1 ⟨huP, hwP⟩

end FlipObstruction

/-! ### Part 4: The 5-Node Disproof of General Completeness of `TC` (`tc_incomplete_general`) -/

section Disproof5Node

/-- Directed edges of `G5`: `0→1, 0→4, 1→2, 2→3, 3→4` (`A→B, A→E, B→C, C→D, D→E`). -/
def g5Dir (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

instance : DecidableRel g5Dir := fun _ _ => by unfold g5Dir; infer_instance

private lemma g5Dir_lt {u v : Fin 5} (h : g5Dir u v) : u.val < v.val := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private lemma g5Dir_acyclic (v : Fin 5) : ¬ Relation.TransGen g5Dir v v := by
  intro hp
  have hlt : ∀ a b, Relation.TransGen g5Dir a b → a.val < b.val := by
    intro a b h; induction h with
    | single hab => exact g5Dir_lt hab
    | tail _ hbc ih => exact lt_trans ih (g5Dir_lt hbc)
  exact lt_irrefl v.val (hlt v v hp)

/-- The 5-node, 5-edge Markovian DAG `G5`: `A→B, A→E, B→C, C→D, D→E`. -/
def G5 : SemiMarkovianGraph (Fin 5) Empty where
  dir := g5Dir
  decDir := inferInstance
  uChild₁ u := isEmptyElim u
  uChild₂ u := isEmptyElim u
  uChild_ne u := isEmptyElim u
  acyclic := g5Dir_acyclic

/-- The 4-atom premise set `S4 = {P_{ADE}(C), P_{ABE}(D), P_{AE}(D), P_C(B, E)}`. -/
def S4 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { ({2}, {0, 3, 4}),
    ({3}, {0, 1, 4}),
    ({3}, {0, 4}),
    ({1, 4}, {2}) }

lemma S4_disjoint : ∀ p ∈ S4, Disjoint p.1 p.2 := by
  intro p hp
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

/-- **Theorem 1 (`g5_target_PGIdentifiable`):**
On `G5`, the 4-atom premise set `S4` uniquely identifies `P(E) = Q({4}, ∅)` over ALL finite domains! -/
theorem g5_target_PGIdentifiable : PGIdentifiable G5 S4 {4} ∅ := by
  have hcompl : (∅ : Finset (Fin 5)) = Finset.univ \ Finset.univ := by decide
  rw [hcompl]
  refine mct_PGIdentifiable G5 (X_T := {4}) (P_T := Finset.univ) (Finset.subset_univ _)
    (b := 1) (c := 2) (d := 3)
    (Finset.mem_univ _) (by decide) (Finset.mem_univ _) (by decide) (Finset.mem_univ _)
    (by decide) (by decide)
    (fun p => by fin_cases p <;> decide)
    (fun p => by fin_cases p <;> decide)
    (fun w _ h => by fin_cases w <;> simp_all [G5, g5Dir])
    (fun w _ h => by fin_cases w <;> simp_all [G5, g5Dir])
    (by decide) (by decide) (by decide) (by decide)

/-! #### Exact 9-Atom Closure Invariant `Cl9` for `¬ TCDerivable G5 S4 {4} univ` -/

/-- Exact 9 canonical pairs `(X, D)` derivable in `TC = R1 + R2 + R4 + R3 + HG` from `S4` on `G5`. -/
def Cl9 : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  { (∅, ∅),
    ({1}, {0, 1}),
    ({2}, {1, 2}),
    ({3}, {2, 3}),
    ({4}, {0, 3, 4}),
    ({3}, {1, 2, 3}),
    ({1, 3}, {0, 1, 2, 3}),
    ({3}, {0, 1, 2, 3}),
    ({1, 4}, {0, 1, 3, 4}) }

/-- Fast bitmask encoding of `Finset (Fin 5)` into `Fin 32` for instant kernel verification! -/
private def toMask (A : Finset (Fin 5)) : Fin 32 :=
  ⟨(if (0 : Fin 5) ∈ A then 1 else 0) +
   (if (1 : Fin 5) ∈ A then 2 else 0) +
   (if (2 : Fin 5) ∈ A then 4 else 0) +
   (if (3 : Fin 5) ∈ A then 8 else 0) +
   (if (4 : Fin 5) ∈ A then 16 else 0), by split_ifs <;> omega⟩

private def hasBit (m : Nat) (i : Nat) : Bool := (m / (2 ^ i)) % 2 == 1

private def ancMask (p x : Nat) : Nat :=
  let a4 := hasBit p 4 && hasBit x 4
  let a3 := hasBit p 3 && (hasBit x 3 || a4)
  let a2 := hasBit p 2 && (hasBit x 2 || a3)
  let a1 := hasBit p 1 && (hasBit x 1 || a2)
  let a0 := hasBit p 0 && (hasBit x 0 || a1 || a4)
  (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
    (if a3 then 8 else 0) + (if a4 then 16 else 0)

private def openMask (x p t : Nat) : Nat :=
  let out := p - (p &&& t)
  let paOut0 := hasBit out 1 || hasBit out 4
  let paOut1 := hasBit out 2
  let paOut2 := hasBit out 3
  let paOut3 := hasBit out 4
  let o0 := hasBit t 0 && (hasBit x 0 || paOut0)
  let o1 := hasBit t 1 && (hasBit x 1 || paOut1)
  let o2 := hasBit t 2 && (hasBit x 2 || paOut2)
  let o3 := hasBit t 3 && (hasBit x 3 || paOut3)
  let o4 := hasBit t 4 && hasBit x 4
  (if o0 then 1 else 0) + (if o1 then 2 else 0) + (if o2 then 4 else 0) +
    (if o3 then 8 else 0) + (if o4 then 16 else 0)

private def inCl9Mask (x d : Nat) : Bool :=
  (x == 0 && d == 0) ||
  (x == 2 && d == 3) ||
  (x == 4 && d == 6) ||
  (x == 8 && d == 12) ||
  (x == 16 && d == 25) ||
  (x == 8 && d == 14) ||
  (x == 10 && d == 15) ||
  (x == 8 && d == 15) ||
  (x == 18 && d == 27)

private lemma eq_of_hasBit_eq : ∀ a b : Fin 32,
    (∀ i : Fin 5, hasBit a.val i.val = hasBit b.val i.val) → a = b := by decide

private lemma and_lt32 : ∀ a b : Fin 32, (a.val &&& b.val) < 32 := by decide
private lemma or_lt32 : ∀ a b : Fin 32, (a.val ||| b.val) < 32 := by decide
private lemma ancMask_lt32 : ∀ p x : Fin 32, ancMask p.val x.val < 32 := by decide
private lemma openMask_lt32 : ∀ x p t : Fin 32, openMask x.val p.val t.val < 32 := by decide

private lemma hasBit_and : ∀ a b : Fin 32, ∀ i : Fin 5,
    hasBit (a.val &&& b.val) i.val = (hasBit a.val i.val && hasBit b.val i.val) := by decide

private lemma hasBit_or : ∀ a b : Fin 32, ∀ i : Fin 5,
    hasBit (a.val ||| b.val) i.val = (hasBit a.val i.val || hasBit b.val i.val) := by decide

private lemma hasBit_sdiff : ∀ a b : Fin 32, ∀ i : Fin 5,
    hasBit (a.val - (a.val &&& b.val)) i.val = (hasBit a.val i.val && !hasBit b.val i.val) := by decide

private lemma hasBit_mk5 (b0 b1 b2 b3 b4 : Bool) :
    let m := (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0)
    hasBit m 0 = b0 ∧ hasBit m 1 = b1 ∧ hasBit m 2 = b2 ∧ hasBit m 3 = b3 ∧ hasBit m 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma hasBit_toMask (A : Finset (Fin 5)) (v : Fin 5) :
    hasBit (toMask A).val v.val = decide (v ∈ A) := by
  have h := hasBit_mk5 (decide ((0 : Fin 5) ∈ A)) (decide ((1 : Fin 5) ∈ A))
    (decide ((2 : Fin 5) ∈ A)) (decide ((3 : Fin 5) ∈ A)) (decide ((4 : Fin 5) ∈ A))
  have hm : (toMask A).val =
      (if decide ((0 : Fin 5) ∈ A) then 1 else 0) +
      (if decide ((1 : Fin 5) ∈ A) then 2 else 0) +
      (if decide ((2 : Fin 5) ∈ A) then 4 else 0) +
      (if decide ((3 : Fin 5) ∈ A) then 8 else 0) +
      (if decide ((4 : Fin 5) ∈ A) then 16 else 0) := by
    simp [toMask]
  rw [hm]
  fin_cases v
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

private lemma toMask_inter (A B : Finset (Fin 5)) :
    (toMask (A ∩ B)).val = (toMask A).val &&& (toMask B).val := by
  have heq : toMask (A ∩ B) = ⟨(toMask A).val &&& (toMask B).val, and_lt32 (toMask A) (toMask B)⟩ := by
    apply eq_of_hasBit_eq; intro i
    rw [hasBit_toMask, hasBit_and, hasBit_toMask, hasBit_toMask]
    simp [decide_eq_true_iff]
  exact congrArg Fin.val heq

private lemma toMask_union (A B : Finset (Fin 5)) :
    (toMask (A ∪ B)).val = (toMask A).val ||| (toMask B).val := by
  have heq : toMask (A ∪ B) = ⟨(toMask A).val ||| (toMask B).val, or_lt32 (toMask A) (toMask B)⟩ := by
    apply eq_of_hasBit_eq; intro i
    rw [hasBit_toMask, hasBit_or, hasBit_toMask, hasBit_toMask]
    simp [decide_eq_true_iff]
  exact congrArg Fin.val heq

private lemma toMask_ancIn (P X : Finset (Fin 5)) :
    (toMask (G5.ancIn P X)).val = ancMask (toMask P).val (toMask X).val := by
  have hmem : ∀ v : Fin 5, v ∈ G5.ancIn P X ↔
      v ∈ P ∧ (v ∈ X ∨ ∃ w ∈ G5.ancIn P X, G5.dir v w) := by
    intro v; constructor
    · intro hv
      refine ⟨G5.ancIn_subset P X hv, ?_⟩
      rcases G5.mem_ancIn_iff.mp hv with ⟨x, hx, _, hpath⟩
      rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨w, hvw, hwx⟩
      · exact Or.inl (Finset.mem_inter.mp hx).1
      · exact Or.inr ⟨w, G5.mem_ancIn_iff.mpr ⟨x, hx, hvw.2.1, hwx⟩, hvw.2.2⟩
    · rintro ⟨hvP, hvX | ⟨w, hwA, hvw⟩⟩
      · exact G5.mem_ancIn_iff.mpr ⟨v, Finset.mem_inter.mpr ⟨hvX, hvP⟩, hvP, Relation.ReflTransGen.refl⟩
      · exact G5.ancIn_closed hvP hwA hvw
  have h4 : (4 : Fin 5) ∈ G5.ancIn P X ↔ 4 ∈ P ∧ 4 ∈ X := by
    rw [hmem 4]; simp only [G5, g5Dir]; constructor
    · rintro ⟨hP, hX | ⟨w, _, h⟩⟩
      · exact ⟨hP, hX⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
    · rintro ⟨hP, hX⟩; exact ⟨hP, Or.inl hX⟩
  have h3 : (3 : Fin 5) ∈ G5.ancIn P X ↔ 3 ∈ P ∧ (3 ∈ X ∨ (4 : Fin 5) ∈ G5.ancIn P X) := by
    rw [hmem 3]; simp only [G5, g5Dir]; constructor
    · rintro ⟨hP, hX | ⟨w, hw, h⟩⟩
      · exact ⟨hP, Or.inl hX⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩
        all_goals first | (simp at h0) | exact ⟨hP, Or.inr hw⟩
    · rintro ⟨hP, hX | h4'⟩
      · exact ⟨hP, Or.inl hX⟩
      · exact ⟨hP, Or.inr ⟨4, h4', by decide⟩⟩
  have h2 : (2 : Fin 5) ∈ G5.ancIn P X ↔ 2 ∈ P ∧ (2 ∈ X ∨ (3 : Fin 5) ∈ G5.ancIn P X) := by
    rw [hmem 2]; simp only [G5, g5Dir]; constructor
    · rintro ⟨hP, hX | ⟨w, hw, h⟩⟩
      · exact ⟨hP, Or.inl hX⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
        all_goals first | (simp at h0) | exact ⟨hP, Or.inr hw⟩
    · rintro ⟨hP, hX | h3'⟩
      · exact ⟨hP, Or.inl hX⟩
      · exact ⟨hP, Or.inr ⟨3, h3', by decide⟩⟩
  have h1 : (1 : Fin 5) ∈ G5.ancIn P X ↔ 1 ∈ P ∧ (1 ∈ X ∨ (2 : Fin 5) ∈ G5.ancIn P X) := by
    rw [hmem 1]; simp only [G5, g5Dir]; constructor
    · rintro ⟨hP, hX | ⟨w, hw, h⟩⟩
      · exact ⟨hP, Or.inl hX⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        all_goals first | (simp at h0) | exact ⟨hP, Or.inr hw⟩
    · rintro ⟨hP, hX | h2'⟩
      · exact ⟨hP, Or.inl hX⟩
      · exact ⟨hP, Or.inr ⟨2, h2', by decide⟩⟩
  have h0 : (0 : Fin 5) ∈ G5.ancIn P X ↔
      0 ∈ P ∧ (0 ∈ X ∨ (1 : Fin 5) ∈ G5.ancIn P X ∨ (4 : Fin 5) ∈ G5.ancIn P X) := by
    rw [hmem 0]; simp only [G5, g5Dir]; constructor
    · rintro ⟨hP, hX | ⟨w, hw, h⟩⟩
      · exact ⟨hP, Or.inl hX⟩
      · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        all_goals first | (simp at h0) | exact ⟨hP, Or.inr (Or.inl hw)⟩ | exact ⟨hP, Or.inr (Or.inr hw)⟩
    · rintro ⟨hP, hX | h1' | h4'⟩
      · exact ⟨hP, Or.inl hX⟩
      · exact ⟨hP, Or.inr ⟨1, h1', by decide⟩⟩
      · exact ⟨hP, Or.inr ⟨4, h4', by decide⟩⟩
  have heq : toMask (G5.ancIn P X) = ⟨ancMask (toMask P).val (toMask X).val, ancMask_lt32 (toMask P) (toMask X)⟩ := by
    apply eq_of_hasBit_eq; intro i
    have hbits := hasBit_mk5
      (hasBit (toMask P).val 0 && (hasBit (toMask X).val 0 ||
        (hasBit (toMask P).val 1 && (hasBit (toMask X).val 1 ||
          (hasBit (toMask P).val 2 && (hasBit (toMask X).val 2 ||
            (hasBit (toMask P).val 3 && (hasBit (toMask X).val 3 || (hasBit (toMask P).val 4 && hasBit (toMask X).val 4))))))) ||
        (hasBit (toMask P).val 4 && hasBit (toMask X).val 4)))
      (hasBit (toMask P).val 1 && (hasBit (toMask X).val 1 ||
        (hasBit (toMask P).val 2 && (hasBit (toMask X).val 2 ||
          (hasBit (toMask P).val 3 && (hasBit (toMask X).val 3 || (hasBit (toMask P).val 4 && hasBit (toMask X).val 4)))))))
      (hasBit (toMask P).val 2 && (hasBit (toMask X).val 2 ||
        (hasBit (toMask P).val 3 && (hasBit (toMask X).val 3 || (hasBit (toMask P).val 4 && hasBit (toMask X).val 4)))))
      (hasBit (toMask P).val 3 && (hasBit (toMask X).val 3 || (hasBit (toMask P).val 4 && hasBit (toMask X).val 4)))
      (hasBit (toMask P).val 4 && hasBit (toMask X).val 4)
    have hP0 : hasBit (toMask P).val 0 = decide ((0 : Fin 5) ∈ P) := hasBit_toMask P 0
    have hP1 : hasBit (toMask P).val 1 = decide ((1 : Fin 5) ∈ P) := hasBit_toMask P 1
    have hP2 : hasBit (toMask P).val 2 = decide ((2 : Fin 5) ∈ P) := hasBit_toMask P 2
    have hP3 : hasBit (toMask P).val 3 = decide ((3 : Fin 5) ∈ P) := hasBit_toMask P 3
    have hP4 : hasBit (toMask P).val 4 = decide ((4 : Fin 5) ∈ P) := hasBit_toMask P 4
    have hX0 : hasBit (toMask X).val 0 = decide ((0 : Fin 5) ∈ X) := hasBit_toMask X 0
    have hX1 : hasBit (toMask X).val 1 = decide ((1 : Fin 5) ∈ X) := hasBit_toMask X 1
    have hX2 : hasBit (toMask X).val 2 = decide ((2 : Fin 5) ∈ X) := hasBit_toMask X 2
    have hX3 : hasBit (toMask X).val 3 = decide ((3 : Fin 5) ∈ X) := hasBit_toMask X 3
    have hX4 : hasBit (toMask X).val 4 = decide ((4 : Fin 5) ∈ X) := hasBit_toMask X 4
    have hb4 : decide ((4 : Fin 5) ∈ G5.ancIn P X) = (decide ((4 : Fin 5) ∈ P) && decide ((4 : Fin 5) ∈ X)) := by
      apply Bool.eq_iff_iff.mpr; simp [h4]
    have hb3 : decide ((3 : Fin 5) ∈ G5.ancIn P X) =
        (decide ((3 : Fin 5) ∈ P) && (decide ((3 : Fin 5) ∈ X) || decide ((4 : Fin 5) ∈ G5.ancIn P X))) := by
      apply Bool.eq_iff_iff.mpr; simp [h3]
    have hb2 : decide ((2 : Fin 5) ∈ G5.ancIn P X) =
        (decide ((2 : Fin 5) ∈ P) && (decide ((2 : Fin 5) ∈ X) || decide ((3 : Fin 5) ∈ G5.ancIn P X))) := by
      apply Bool.eq_iff_iff.mpr; simp [h2]
    have hb1 : decide ((1 : Fin 5) ∈ G5.ancIn P X) =
        (decide ((1 : Fin 5) ∈ P) && (decide ((1 : Fin 5) ∈ X) || decide ((2 : Fin 5) ∈ G5.ancIn P X))) := by
      apply Bool.eq_iff_iff.mpr; simp [h1]
    have hb0 : decide ((0 : Fin 5) ∈ G5.ancIn P X) =
        (decide ((0 : Fin 5) ∈ P) && (decide ((0 : Fin 5) ∈ X) || decide ((1 : Fin 5) ∈ G5.ancIn P X) ||
          decide ((4 : Fin 5) ∈ G5.ancIn P X))) := by
      apply Bool.eq_iff_iff.mpr; simp [h0, or_assoc]
    fin_cases i
    · rw [hasBit_toMask]; dsimp only [ancMask]; rw [hbits.1, hP0, hP1, hP2, hP3, hP4, hX0, hX1, hX2, hX3, hX4]
      rw [← hb4, ← hb3, ← hb2, ← hb1]; exact hb0
    · rw [hasBit_toMask]; dsimp only [ancMask]; rw [hbits.2.1, hP1, hP2, hP3, hP4, hX1, hX2, hX3, hX4]
      rw [← hb4, ← hb3, ← hb2]; exact hb1
    · rw [hasBit_toMask]; dsimp only [ancMask]; rw [hbits.2.2.1, hP2, hP3, hP4, hX2, hX3, hX4]
      rw [← hb4, ← hb3]; exact hb2
    · rw [hasBit_toMask]; dsimp only [ancMask]; rw [hbits.2.2.2.1, hP3, hP4, hX3, hX4]
      rw [← hb4]; exact hb3
    · rw [hasBit_toMask]; dsimp only [ancMask]; rw [hbits.2.2.2.2, hP4, hX4]
      exact hb4
  exact congrArg Fin.val heq

private lemma toMask_openIdx (X P T : Finset (Fin 5)) :
    (toMask (openIdx G5 X P T)).val = openMask (toMask X).val (toMask P).val (toMask T).val := by
  have hO : ∀ v : Fin 5, v ∈ openIdx G5 X P T ↔
      v ∈ T ∧ (v ∈ X ∨ ∃ w ∈ P, w ∉ T ∧ G5.dir v w) := by
    intro v
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff]
    tauto
  have h0 : (0 : Fin 5) ∈ openIdx G5 X P T ↔ 0 ∈ T ∧ (0 ∈ X ∨ (1 ∈ P ∧ 1 ∉ T) ∨ (4 ∈ P ∧ 4 ∉ T)) := by
    rw [hO 0]; simp only [G5, g5Dir]; constructor
    · rintro ⟨ht, hx | ⟨w, hwP, hwT, h⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        all_goals first | (simp at h0) | exact ⟨ht, Or.inr (Or.inl ⟨hwP, hwT⟩)⟩ | exact ⟨ht, Or.inr (Or.inr ⟨hwP, hwT⟩)⟩
    · rintro ⟨ht, hx | ⟨h1P, h1T⟩ | ⟨h4P, h4T⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · exact ⟨ht, Or.inr ⟨1, h1P, h1T, by decide⟩⟩
      · exact ⟨ht, Or.inr ⟨4, h4P, h4T, by decide⟩⟩
  have h1 : (1 : Fin 5) ∈ openIdx G5 X P T ↔ 1 ∈ T ∧ (1 ∈ X ∨ (2 ∈ P ∧ 2 ∉ T)) := by
    rw [hO 1]; simp only [G5, g5Dir]; constructor
    · rintro ⟨ht, hx | ⟨w, hwP, hwT, h⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        all_goals first | (simp at h0) | exact ⟨ht, Or.inr ⟨hwP, hwT⟩⟩
    · rintro ⟨ht, hx | ⟨h2P, h2T⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · exact ⟨ht, Or.inr ⟨2, h2P, h2T, by decide⟩⟩
  have h2 : (2 : Fin 5) ∈ openIdx G5 X P T ↔ 2 ∈ T ∧ (2 ∈ X ∨ (3 ∈ P ∧ 3 ∉ T)) := by
    rw [hO 2]; simp only [G5, g5Dir]; constructor
    · rintro ⟨ht, hx | ⟨w, hwP, hwT, h⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩
        all_goals first | (simp at h0) | exact ⟨ht, Or.inr ⟨hwP, hwT⟩⟩
    · rintro ⟨ht, hx | ⟨h3P, h3T⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · exact ⟨ht, Or.inr ⟨3, h3P, h3T, by decide⟩⟩
  have h3 : (3 : Fin 5) ∈ openIdx G5 X P T ↔ 3 ∈ T ∧ (3 ∈ X ∨ (4 ∈ P ∧ 4 ∉ T)) := by
    rw [hO 3]; simp only [G5, g5Dir]; constructor
    · rintro ⟨ht, hx | ⟨w, hwP, hwT, h⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, rfl⟩
        all_goals first | (simp at h0) | exact ⟨ht, Or.inr ⟨hwP, hwT⟩⟩
    · rintro ⟨ht, hx | ⟨h4P, h4T⟩⟩
      · exact ⟨ht, Or.inl hx⟩
      · exact ⟨ht, Or.inr ⟨4, h4P, h4T, by decide⟩⟩
  have h4 : (4 : Fin 5) ∈ openIdx G5 X P T ↔ 4 ∈ T ∧ 4 ∈ X := by
    rw [hO 4]; simp only [G5, g5Dir]; constructor
    · rintro ⟨ht, hx | ⟨w, _, _, h⟩⟩
      · exact ⟨ht, hx⟩
      · rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> simp at h0
    · rintro ⟨ht, hx⟩; exact ⟨ht, Or.inl hx⟩
  have hOut : ∀ v : Fin 5, hasBit ((toMask P).val - ((toMask P).val &&& (toMask T).val)) v.val =
      decide (v ∈ P ∧ v ∉ T) := by
    intro v
    rw [hasBit_sdiff (toMask P) (toMask T) v, hasBit_toMask, hasBit_toMask]
    simp
  have heq : toMask (openIdx G5 X P T) =
      ⟨openMask (toMask X).val (toMask P).val (toMask T).val, openMask_lt32 (toMask X) (toMask P) (toMask T)⟩ := by
    apply eq_of_hasBit_eq; intro i
    set out := (toMask P).val - ((toMask P).val &&& (toMask T).val)
    have hbits := hasBit_mk5
      (hasBit (toMask T).val 0 && (hasBit (toMask X).val 0 || (hasBit out 1 || hasBit out 4)))
      (hasBit (toMask T).val 1 && (hasBit (toMask X).val 1 || hasBit out 2))
      (hasBit (toMask T).val 2 && (hasBit (toMask X).val 2 || hasBit out 3))
      (hasBit (toMask T).val 3 && (hasBit (toMask X).val 3 || hasBit out 4))
      (hasBit (toMask T).val 4 && hasBit (toMask X).val 4)
    have hT0 : hasBit (toMask T).val 0 = decide ((0 : Fin 5) ∈ T) := hasBit_toMask T 0
    have hT1 : hasBit (toMask T).val 1 = decide ((1 : Fin 5) ∈ T) := hasBit_toMask T 1
    have hT2 : hasBit (toMask T).val 2 = decide ((2 : Fin 5) ∈ T) := hasBit_toMask T 2
    have hT3 : hasBit (toMask T).val 3 = decide ((3 : Fin 5) ∈ T) := hasBit_toMask T 3
    have hT4 : hasBit (toMask T).val 4 = decide ((4 : Fin 5) ∈ T) := hasBit_toMask T 4
    have hX0 : hasBit (toMask X).val 0 = decide ((0 : Fin 5) ∈ X) := hasBit_toMask X 0
    have hX1 : hasBit (toMask X).val 1 = decide ((1 : Fin 5) ∈ X) := hasBit_toMask X 1
    have hX2 : hasBit (toMask X).val 2 = decide ((2 : Fin 5) ∈ X) := hasBit_toMask X 2
    have hX3 : hasBit (toMask X).val 3 = decide ((3 : Fin 5) ∈ X) := hasBit_toMask X 3
    have hX4 : hasBit (toMask X).val 4 = decide ((4 : Fin 5) ∈ X) := hasBit_toMask X 4
    have hO1 : hasBit out 1 = decide ((1 : Fin 5) ∈ P ∧ (1 : Fin 5) ∉ T) := hOut 1
    have hO2 : hasBit out 2 = decide ((2 : Fin 5) ∈ P ∧ (2 : Fin 5) ∉ T) := hOut 2
    have hO3 : hasBit out 3 = decide ((3 : Fin 5) ∈ P ∧ (3 : Fin 5) ∉ T) := hOut 3
    have hO4 : hasBit out 4 = decide ((4 : Fin 5) ∈ P ∧ (4 : Fin 5) ∉ T) := hOut 4
    fin_cases i
    · rw [hasBit_toMask]; dsimp only [openMask]; rw [hbits.1, hT0, hX0, hO1, hO4]
      simp [h0]
    · rw [hasBit_toMask]; dsimp only [openMask]; rw [hbits.2.1, hT1, hX1, hO2]
      simp [h1]
    · rw [hasBit_toMask]; dsimp only [openMask]; rw [hbits.2.2.1, hT2, hX2, hO3]
      simp [h2]
    · rw [hasBit_toMask]; dsimp only [openMask]; rw [hbits.2.2.2.1, hT3, hX3, hO4]
      simp [h3]
    · rw [hasBit_toMask]; dsimp only [openMask]; rw [hbits.2.2.2.2, hT4, hX4]
      simp [h4]
  exact congrArg Fin.val heq

private lemma inCl9Mask_iff (X D : Finset (Fin 5)) :
    inCl9Mask (toMask X).val (toMask D).val = true ↔ (X, D) ∈ Cl9 := by
  have h1 : ∀ A B : Finset (Fin 5), (toMask A).val = (toMask B).val ↔ A = B := by
    intro A B; constructor
    · intro h; ext v
      have := congrArg (fun n => hasBit n v.val) h
      simpa [hasBit_toMask] using this
    · intro h; rw [h]
  have hval : ∀ (a b : Finset (Fin 5)),
      ((toMask X).val == (toMask a).val && (toMask D).val == (toMask b).val) = true ↔ (X, D) = (a, b) := by
    intro a b; simp [h1, Prod.ext_iff]
  simp only [Cl9, Finset.mem_insert, Finset.mem_singleton, inCl9Mask, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  have e0 : (0 : Nat) = (toMask ∅).val := rfl
  have e1 : (2 : Nat) = (toMask {1}).val := rfl
  have e2 : (3 : Nat) = (toMask {0, 1}).val := rfl
  have e3 : (4 : Nat) = (toMask {2}).val := rfl
  have e4 : (6 : Nat) = (toMask {1, 2}).val := rfl
  have e5 : (8 : Nat) = (toMask {3}).val := rfl
  have e6 : (12 : Nat) = (toMask {2, 3}).val := rfl
  have e7 : (16 : Nat) = (toMask {4}).val := rfl
  have e8 : (25 : Nat) = (toMask {0, 3, 4}).val := rfl
  have e9 : (14 : Nat) = (toMask {1, 2, 3}).val := rfl
  have e10 : (10 : Nat) = (toMask {1, 3}).val := rfl
  have e11 : (15 : Nat) = (toMask {0, 1, 2, 3}).val := rfl
  have e12 : (18 : Nat) = (toMask {1, 4}).val := rfl
  have e13 : (27 : Nat) = (toMask {0, 1, 3, 4}).val := rfl
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, h1, Prod.ext_iff, or_assoc]

/-- Check via pure kernel `decide` on `Fin 32 × Fin 32` that EVERY `(x, p)` outside `Cl9` has
either a missing vertex `v ∈ p` OR one of the 4 overlap-barrier obstructions! -/
private def goodMoveMask (x p t : Nat) : Bool :=
  (t &&& p) == t && inCl9Mask (openMask x p t) (ancMask t (openMask x p t))

private def hasMissingVertex (x p : Nat) : Bool :=
  (List.range 5).any fun v =>
    hasBit p v && (List.range 32).all fun t => !goodMoveMask x p t || !hasBit t v

private def hasOverlapBarrier (x p : Nat) (u w mMask : Nat) : Bool :=
  hasBit p u && hasBit p w &&
  (List.range 32).all fun t =>
    !goodMoveMask x p t ||
      (!(hasBit t u && hasBit t w) &&
       (!hasBit t u || (t &&& mMask) == mMask) &&
       (!hasBit t w || (t &&& mMask) != 0) &&
       ((t &&& mMask) == 0 || hasBit t u || hasBit t w))

private def checkAllHG : Bool :=
  (List.range 32).all fun p =>
    (List.range 32).all fun x =>
      inCl9Mask (x &&& p) (ancMask p (x &&& p)) ||
      hasMissingVertex x p ||
      hasOverlapBarrier x p 0 2 2 ||
      hasOverlapBarrier x p 4 2 8 ||
      hasOverlapBarrier x p 4 2 10 ||
      hasOverlapBarrier x p 4 2 2

private lemma checkAllHG_true : checkAllHG = true := by decide

/-- Pure kernel `decide` check that `Cl9` is closed under `R1` (`X' ⊆ X`). -/
private def checkAllR1 : Bool :=
  (List.range 32).all fun p =>
    (List.range 32).all fun x =>
      (List.range 32).all fun x' =>
        !((x &&& p) == x && (x' &&& x) == x' && inCl9Mask x (ancMask p x)) ||
        inCl9Mask x' (ancMask p x')

private lemma checkAllR1_true : checkAllR1 = true := by decide

/-- Pure kernel `decide` check that `Cl9` is closed under `R4`. -/
private def checkAllR4 : Bool :=
  (List.range 32).all fun s1 =>
    (List.range 32).all fun s2 =>
      (List.range 32).all fun x =>
        let p := s1 ||| s2
        let pureSplit :=
          !(hasBit s1 0 && hasBit s2 1 && !hasBit x 0) &&
          !(hasBit s2 0 && hasBit s1 1 && !hasBit x 0) &&
          !(hasBit s1 0 && hasBit s2 4 && !hasBit x 0) &&
          !(hasBit s2 0 && hasBit s1 4 && !hasBit x 0) &&
          !(hasBit s1 1 && hasBit s2 2 && !hasBit x 1) &&
          !(hasBit s2 1 && hasBit s1 2 && !hasBit x 1) &&
          !(hasBit s1 2 && hasBit s2 3 && !hasBit x 2) &&
          !(hasBit s2 2 && hasBit s1 3 && !hasBit x 2) &&
          !(hasBit s1 3 && hasBit s2 4 && !hasBit x 3) &&
          !(hasBit s2 3 && hasBit s1 4 && !hasBit x 3)
        !((s1 &&& s2) == 0 && pureSplit && inCl9Mask (x &&& p) (ancMask p (x &&& p))) ||
        inCl9Mask (openMask x p s2) (ancMask s2 (openMask x p s2))

private lemma checkAllR4_true : checkAllR4 = true := by decide

/-- Helper: `r2` on `G5` preserves `Cl9` (since every canonical `(X, P) ∈ Cl9` is a single
latent-projected c-component, so `r2` produces either `(∅, ∅)` or `(X, P)` itself!). -/
private lemma r2_preserves_Cl9 {X P : Finset (Fin 5)} (C : Finset (Fin 5))
    (hXP : X ⊆ P) (hanc : G5.ancIn P X = P) (hmem : (X, P) ∈ Cl9) :
    let K := PGIDHorizon.latProjCCompOfSet G5 (P \ X) X C
    let B := latProjBlock G5 (P \ X) K
    (K ∩ B, G5.ancIn B (K ∩ B)) ∈ Cl9 := by
  intro K B
  have hKB : K ∩ B = K := Finset.inter_eq_left.mpr (PGIDHorizon.subset_latProjBlock G5 (P \ X) K)
  have hancB : G5.ancIn B K = B := PGIDHorizon.ancIn_latProjBlock_eq_self G5 (P \ X) K
  rw [hKB, hancB]
  -- Check each of the 9 concrete canonical pairs `(X, P) ∈ Cl9`!
  have hK_sub : K ⊆ X := by
    have hstep : ∀ A, A ⊆ X → PGIDHorizon.latProjCCompStep G5 (P \ X) X A ⊆ X := by
      intro A hA y hy
      simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter] at hy
      rcases hy with hyA | ⟨hyX, _⟩
      · exact hA hyA
      · exact hyX
    have hiter : ∀ k, (PGIDHorizon.latProjCCompStep G5 (P \ X) X)^[k] (C ∩ X) ⊆ X := by
      intro k; induction k with
      | zero => exact Finset.inter_subset_right
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    exact hiter (Fintype.card (Fin 5))
  have hB_empty : K = ∅ → B = ∅ := by
    intro hK0
    dsimp only [B]; rw [hK0, PGIDHorizon.latProjBlock_empty]
  -- If `K = ∅`, `(∅, ∅) ∈ Cl9`; if `K = X`, `(X, P) ∈ Cl9`!
  by_cases hK0 : K = ∅
  · rw [hK0, hB_empty hK0]; decide
  · by_cases hKX : K = X
    · rw [hKX]
      have hB_eq : latProjBlock G5 (P \ X) X = P := by
        rw [← PGIDHorizon.latProjBlockB_eq]
        simp only [Cl9, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      dsimp only [B]; rw [hKX, hB_eq]; exact hmem
    · -- Only possible if `|X| ≥ 2` and `∅ ≠ K ⊊ X`, i.e. `({1, 3}, {0, 1, 2, 3})` or `({1, 4}, {0, 1, 3, 4})`!
      simp only [Cl9, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (Finset.subset_empty.mp hK_sub) hK0
      · exfalso
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have hx1 : x = 1 := Finset.mem_singleton.mp (hK_sub hx)
        exact hKX (Finset.Subset.antisymm hK_sub (Finset.singleton_subset_iff.mpr (hx1 ▸ hx)))
      · exfalso
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have hx2 : x = 2 := Finset.mem_singleton.mp (hK_sub hx)
        exact hKX (Finset.Subset.antisymm hK_sub (Finset.singleton_subset_iff.mpr (hx2 ▸ hx)))
      · exfalso
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have hx3 : x = 3 := Finset.mem_singleton.mp (hK_sub hx)
        exact hKX (Finset.Subset.antisymm hK_sub (Finset.singleton_subset_iff.mpr (hx3 ▸ hx)))
      · exfalso
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have hx4 : x = 4 := Finset.mem_singleton.mp (hK_sub hx)
        exact hKX (Finset.Subset.antisymm hK_sub (Finset.singleton_subset_iff.mpr (hx4 ▸ hx)))
      · exfalso
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have hx3 : x = 3 := Finset.mem_singleton.mp (hK_sub hx)
        exact hKX (Finset.Subset.antisymm hK_sub (Finset.singleton_subset_iff.mpr (hx3 ▸ hx)))
      · -- `({1, 3}, {0, 1, 2, 3})`: `K` is `{1}` (giving `({1}, {0, 1}) ∈ Cl9`) or `{3}` (giving `({3}, {2, 3}) ∈ Cl9`)!
        have hK_cases : K = {1} ∨ K = {3} := by
          by_cases h1 : (1 : Fin 5) ∈ K <;> by_cases h3 : (3 : Fin 5) ∈ K
          · exfalso; apply hKX; apply Finset.Subset.antisymm hK_sub
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact h1
            · rw [Finset.mem_singleton.mp hz']; exact h3
          · left; apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h1)
            intro z hz; rcases Finset.mem_insert.mp (hK_sub hz) with rfl | hz'
            · exact Finset.mem_singleton_self 1
            · rw [Finset.mem_singleton.mp hz'] at hz; exact absurd hz h3
          · right; apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h3)
            intro z hz; rcases Finset.mem_insert.mp (hK_sub hz) with rfl | hz'
            · exact absurd hz h1
            · exact hz'
          · exfalso; apply hK0; rw [Finset.eq_empty_iff_forall_notMem]
            intro z hz; rcases Finset.mem_insert.mp (hK_sub hz) with rfl | hz'
            · exact h1 hz
            · rw [Finset.mem_singleton.mp hz'] at hz; exact h3 hz
        rcases hK_cases with hK1 | hK3
        · have hB1 : B = {0, 1} := by
            dsimp only [B]; rw [hK1, ← PGIDHorizon.latProjBlockB_eq]; decide
          rw [hK1, hB1]; decide
        · have hB3 : B = {2, 3} := by
            dsimp only [B]; rw [hK3, ← PGIDHorizon.latProjBlockB_eq]; decide
          rw [hK3, hB3]; decide
      · exfalso
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have hx3 : x = 3 := Finset.mem_singleton.mp (hK_sub hx)
        exact hKX (Finset.Subset.antisymm hK_sub (Finset.singleton_subset_iff.mpr (hx3 ▸ hx)))
      · -- `({1, 4}, {0, 1, 3, 4})`: `0 ∈ W` reaches BOTH `1` and `4`, so `K` CANNOT be `{1}` or `{4}`!
        exfalso
        have hstep_fix : PGIDHorizon.latProjCCompStep G5 ({0, 1, 3, 4} \ {1, 4}) {1, 4} K = K := by
          set step := PGIDHorizon.latProjCCompStep G5 ({0, 1, 3, 4} \ {1, 4}) {1, 4}
          have hinc : ∀ A, A ⊆ step A := fun _ => Finset.subset_union_left
          have hcard_bound : ∀ k, (step^[k] (C ∩ {1, 4})).card ≤ 5 := fun k => by
            calc (step^[k] (C ∩ {1, 4})).card ≤ (Finset.univ : Finset (Fin 5)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = 5 := by decide
          have hstay : ∀ k, step (step^[k] (C ∩ {1, 4})) = step^[k] (C ∩ {1, 4}) →
              ∀ m, step^[k + m] (C ∩ {1, 4}) = step^[k] (C ∩ {1, 4}) := by
            intro k hk m; induction m with
            | zero => simp
            | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hk]
          by_contra hne
          have hstrict : ∀ k ≤ 5, step^[k] (C ∩ {1, 4}) ≠ step^[k + 1] (C ∩ {1, 4}) := by
            intro k hk heq
            rw [Function.iterate_succ_apply'] at heq
            have h1 : step (step^[k] (C ∩ {1, 4})) = step^[k] (C ∩ {1, 4}) := heq.symm
            have h5 : step^[5] (C ∩ {1, 4}) = step^[k] (C ∩ {1, 4}) := by
              have := hstay k h1 (5 - k); rwa [Nat.add_sub_of_le hk] at this
            apply hne
            show step (step^[Fintype.card (Fin 5)] (C ∩ {1, 4})) = step^[Fintype.card (Fin 5)] (C ∩ {1, 4})
            rw [Fintype.card_fin, h5, h1]
          have hgrow : ∀ k ≤ 6, k ≤ (step^[k] (C ∩ {1, 4})).card := by
            intro k hk; induction k with
            | zero => exact Nat.zero_le _
            | succ k ih =>
              have hsub : step^[k] (C ∩ {1, 4}) ⊆ step^[k + 1] (C ∩ {1, 4}) := by
                rw [Function.iterate_succ_apply']; exact hinc _
              have hssub : step^[k] (C ∩ {1, 4}) ⊂ step^[k + 1] (C ∩ {1, 4}) :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hstrict k (by omega)⟩
              have hlt := Finset.card_lt_card hssub
              have := ih (by omega); omega
          have h6 := hgrow 6 (le_refl 6)
          have h5 := hcard_bound 6
          omega
        have hconn14 : PGIDHorizon.latProjBiB G5 ({0, 1, 3, 4} \ {1, 4}) 1 4 = true := by decide
        have hconn41 : PGIDHorizon.latProjBiB G5 ({0, 1, 3, 4} \ {1, 4}) 4 1 = true := by decide
        have h1_to_4 : (1 : Fin 5) ∈ K → (4 : Fin 5) ∈ K := fun h1 => by
          rw [← hstep_fix]
          simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self 4), 1, h1, hconn14⟩
        have h4_to_1 : (4 : Fin 5) ∈ K → (1 : Fin 5) ∈ K := fun h4 => by
          rw [← hstep_fix]
          simp only [PGIDHorizon.latProjCCompStep, Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨Finset.mem_insert_self 1 _, 4, h4, hconn41⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hK0
        have h14 : (1 : Fin 5) ∈ K ∧ (4 : Fin 5) ∈ K := by
          rcases Finset.mem_insert.mp (hK_sub hx) with rfl | hx'
          · exact ⟨hx, h1_to_4 hx⟩
          · rw [Finset.mem_singleton.mp hx'] at hx; exact ⟨h4_to_1 hx, hx⟩
        apply hKX; apply Finset.Subset.antisymm hK_sub
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact h14.1
        · rw [Finset.mem_singleton.mp hz']; exact h14.2

/-- Shared `VFlipStep` closure lemma for both `r3` and `hg` on `G5`! -/
private lemma vFlip_preserves_Cl9 {X P : Finset (Fin 5)}
    (hreach : Relation.ReflTransGen
      (VFlipStep (fun T => T ⊆ P ∧ (openIdx G5 X P T, G5.ancIn T (openIdx G5 X P T)) ∈ Cl9)) ∅ P) :
    (X ∩ P, G5.ancIn P (X ∩ P)) ∈ Cl9 := by
  let okV : Finset (Fin 5) → Prop := fun T =>
    T ⊆ P ∧ (openIdx G5 X P T, G5.ancIn T (openIdx G5 X P T)) ∈ Cl9
  by_contra hnotCl
  rw [← inCl9Mask_iff, toMask_ancIn, toMask_inter] at hnotCl
  have hchk := checkAllHG_true
  unfold checkAllHG at hchk
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true] at hchk
  have hspec := hchk (toMask P).val (toMask P).isLt (toMask X).val (toMask X).isLt
  have hok_mask : ∀ T, okV T → goodMoveMask (toMask X).val (toMask P).val (toMask T).val = true := by
    intro T ⟨hTP, hTCl⟩
    rw [← inCl9Mask_iff, toMask_ancIn, toMask_openIdx] at hTCl
    have hTPm : (toMask T).val &&& (toMask P).val = (toMask T).val := by
      rw [← toMask_inter, Finset.inter_eq_left.mpr hTP]
    simp [goodMoveMask, hTPm, hTCl]
  have hbar : ∀ (u w : Fin 5) (M : Finset (Fin 5)) (mMask : Nat),
      (toMask M).val = mMask →
      hasOverlapBarrier (toMask X).val (toMask P).val u.val w.val mMask = true → False := by
    intro u w M mMask hmEq hb
    rw [← hmEq] at hb
    unfold hasOverlapBarrier at hb
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at hb
    obtain ⟨⟨huP, hwP⟩, hall⟩ := hb
    rw [hasBit_toMask, decide_eq_true_eq] at huP hwP
    refine not_vFlipReach_of_overlap (M := M) huP hwP ?_ ?_ ?_ ?_ hreach
    · intro T hT ⟨huT, hwT⟩
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨⟨⟨h1, _⟩, _⟩, _⟩
      · rw [hok_mask T hT] at hf; cases hf
      · simp [hasBit_toMask, huT, hwT] at h1
    · intro T hT huT m hmM
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨⟨⟨_, h2⟩, _⟩, _⟩
      · rw [hok_mask T hT] at hf; cases hf
      · rcases h2 with hnotu | heq
        · simp [hasBit_toMask, huT] at hnotu
        · have h1 := congrArg (fun n => hasBit n m.val) heq
          rw [← toMask_inter, hasBit_toMask, hasBit_toMask] at h1
          have : decide (m ∈ T ∩ M) = true := by rw [h1, decide_eq_true hmM]
          exact (Finset.mem_inter.mp (of_decide_eq_true this)).1
    · intro T hT hwT
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨⟨_, h3⟩, _⟩
      · rw [hok_mask T hT] at hf; cases hf
      · rcases h3 with hnotw | hne
        · simp [hasBit_toMask, hwT] at hnotw
        · rw [← toMask_inter] at hne
          have hneSet : (T ∩ M).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [hemp] at hne; exact hne rfl
          obtain ⟨m, hm⟩ := hneSet
          exact ⟨m, (Finset.mem_inter.mp hm).2, (Finset.mem_inter.mp hm).1⟩
    · intro T hT m hmM hmT
      have ht := hall (toMask T).val (toMask T).isLt
      rcases ht with hf | ⟨_, h4⟩
      · rw [hok_mask T hT] at hf; cases hf
      · rcases h4 with (h0 | huT) | hwT
        · exfalso; rw [← toMask_inter] at h0
          have h1 := congrArg (fun n => hasBit n m.val) h0
          rw [hasBit_toMask] at h1
          have : decide (m ∈ T ∩ M) = true := decide_eq_true (Finset.mem_inter.mpr ⟨hmT, hmM⟩)
          rw [this] at h1; fin_cases m <;> simp [hasBit] at h1
        · left; simpa [hasBit_toMask] using huT
        · right; simpa [hasBit_toMask] using hwT
  rcases hspec with ((((hCl | hMiss) | hB1) | hB2) | hB3) | hB4
  · exact hnotCl hCl
  · unfold hasMissingVertex at hMiss
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at hMiss
    obtain ⟨v, hvLt, hvP, hno⟩ := hMiss
    let v' : Fin 5 := ⟨v, hvLt⟩
    have hvP' : v' ∈ P := by
      have h1 := hasBit_toMask P v'
      change hasBit (toMask P).val v = decide (v' ∈ P) at h1
      rw [hvP] at h1
      exact of_decide_eq_true h1.symm
    refine not_vFlipReach_of_missing hvP' (fun T hT hvT => ?_) hreach
    rcases hno (toMask T).val (toMask T).isLt with hf | hnotv
    · rw [hok_mask T hT] at hf; cases hf
    · have h1 := hasBit_toMask T v'
      change hasBit (toMask T).val v = decide (v' ∈ T) at h1
      rw [hnotv] at h1
      exact (of_decide_eq_false h1.symm) hvT
  · exact hbar 0 2 {1} 2 (by decide) hB1
  · exact hbar 4 2 {3} 8 (by decide) hB2
  · exact hbar 4 2 {1, 3} 10 (by decide) hB3
  · exact hbar 4 2 {1} 2 (by decide) hB4

/-- **Core Invariance Theorem (`tcDerivable_G5_S4_mem_Cl9`):**
EVERY atom `(X, P)` derivable in `TCDerivable G5 S4 X P` has `(X ∩ P, G5.ancIn P (X ∩ P)) ∈ Cl9`! -/
theorem tcDerivable_G5_S4_mem_Cl9 {X P : Finset (Fin 5)} (hd : TCDerivable G5 S4 X P) :
    (X ∩ P, G5.ancIn P (X ∩ P)) ∈ Cl9 := by
  induction hd with
  | @input p hp _ =>
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      (rw [← inCl9Mask_iff, toMask_ancIn, toMask_inter]; decide)
  | empty P =>
    rw [Finset.empty_inter, ← inCl9Mask_iff, toMask_ancIn]
    have h0 : (toMask (∅ : Finset (Fin 5))).val = 0 := rfl
    rw [h0]
    have hanc0 : ∀ p : Fin 32, inCl9Mask 0 (ancMask p.val 0) = true := by decide
    exact hanc0 (toMask P)
  | canon_down hXP _ ih =>
    rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (G5.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn]
    exact ih
  | canon_up hXP _ ih =>
    rw [Finset.inter_eq_left.mpr (G5.subset_ancIn hXP), PGIDHorizon.ancIn_ancIn] at ih
    rw [Finset.inter_eq_left.mpr hXP]
    exact ih
  | @r1 X P X' hXP hX'X _ ih =>
    rw [Finset.inter_eq_left.mpr hXP] at ih
    rw [Finset.inter_eq_left.mpr (hX'X.trans hXP), ← inCl9Mask_iff, toMask_ancIn]
    rw [← inCl9Mask_iff, toMask_ancIn] at ih
    have hchk := checkAllR1_true
    unfold checkAllR1 at hchk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    have hspec := hchk (toMask P).val (toMask P).isLt (toMask X).val (toMask X).isLt (toMask X').val (toMask X').isLt
    have hxp : (toMask X).val &&& (toMask P).val = (toMask X).val := by
      rw [← toMask_inter, Finset.inter_eq_left.mpr hXP]
    have hx'x : (toMask X').val &&& (toMask X).val = (toMask X').val := by
      rw [← toMask_inter, Finset.inter_eq_left.mpr hX'X]
    rcases hspec with hfalse | hok
    · exfalso
      rw [hxp, hx'x, ih] at hfalse
      simp at hfalse
    · exact hok
  | @r2 X P C hXP hanc _ ih =>
    rw [Finset.inter_eq_left.mpr hXP, hanc] at ih
    exact r2_preserves_Cl9 C hXP hanc ih
  | @r4 X S₁ S₂ hdisj _ h12 h21 _ _ ihP _ =>
    have hsub2 : openIdx G5 X (S₁ ∪ S₂) S₂ ⊆ S₂ := Finset.inter_subset_left
    rw [Finset.inter_eq_left.mpr hsub2, ← inCl9Mask_iff, toMask_ancIn, toMask_openIdx]
    rw [← inCl9Mask_iff, toMask_ancIn, toMask_inter] at ihP
    have hU : (toMask (S₁ ∪ S₂)).val = (toMask S₁).val ||| (toMask S₂).val := toMask_union S₁ S₂
    have hD0 : (toMask S₁).val &&& (toMask S₂).val = 0 := by
      rw [← toMask_inter, Finset.disjoint_iff_inter_eq_empty.mp hdisj]; rfl
    rw [hU] at ihP ⊢
    have hchk := checkAllR4_true
    unfold checkAllR4 at hchk
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    have hspec := hchk (toMask S₁).val (toMask S₁).isLt (toMask S₂).val (toMask S₂).isLt
      (toMask X).val (toMask X).isLt
    rcases hspec with hfalse | hok
    · exfalso
      have hpure : ∀ (u v : Fin 5), G5.dir u v →
          ((hasBit (toMask S₁).val u.val = false ∨ hasBit (toMask S₂).val v.val = false) ∨
            hasBit (toMask X).val u.val = true) ∧
          ((hasBit (toMask S₂).val u.val = false ∨ hasBit (toMask S₁).val v.val = false) ∨
            hasBit (toMask X).val u.val = true) := by
        intro u v huv
        rw [hasBit_toMask S₁ u, hasBit_toMask S₂ v, hasBit_toMask X u, hasBit_toMask S₂ u, hasBit_toMask S₁ v]
        constructor
        · by_cases hu : u ∈ S₁
          · by_cases hv : v ∈ S₂
            · exact Or.inr (decide_eq_true (h21 v hv u hu huv))
            · exact Or.inl (Or.inr (decide_eq_false hv))
          · exact Or.inl (Or.inl (decide_eq_false hu))
        · by_cases hu : u ∈ S₂
          · by_cases hv : v ∈ S₁
            · exact Or.inr (decide_eq_true (h12 v hv u hu huv))
            · exact Or.inl (Or.inr (decide_eq_false hv))
          · exact Or.inl (Or.inl (decide_eq_false hu))
      simp [hD0, ihP] at hfalse
      have hbad := hfalse
        (hpure 0 1 (by decide)).1 (hpure 0 1 (by decide)).2
        (hpure 0 4 (by decide)).1 (hpure 0 4 (by decide)).2
        (hpure 1 2 (by decide)).1 (hpure 1 2 (by decide)).2
        (hpure 2 3 (by decide)).1 (hpure 2 3 (by decide)).2
        (hpure 3 4 (by decide)).1
      have h34b := (hpure 3 4 (by decide)).2
      rcases hbad with ⟨⟨h1, h2⟩, h3⟩
      rcases h34b with (ha | hb) | hc <;> simp_all
    · exact hok
  | @r3 A Mid L X hAM hAL hML _ _ _ _ _ _ ih1 ih2 ih3 =>
    set P := A ∪ Mid ∪ L
    let okV : Finset (Fin 5) → Prop := fun T =>
      T ⊆ P ∧ (openIdx G5 X P T, G5.ancIn T (openIdx G5 X P T)) ∈ Cl9
    have hsub1 : openIdx G5 X P (A ∪ Mid) ⊆ A ∪ Mid := Finset.inter_subset_left
    have hsub2 : openIdx G5 X P (Mid ∪ L) ⊆ Mid ∪ L := Finset.inter_subset_left
    have hsub3 : openIdx G5 X P Mid ⊆ Mid := Finset.inter_subset_left
    rw [Finset.inter_eq_left.mpr hsub1] at ih1
    rw [Finset.inter_eq_left.mpr hsub2] at ih2
    rw [Finset.inter_eq_left.mpr hsub3] at ih3
    have hstep1 : VFlipStep okV ∅ (A ∪ Mid) :=
      ⟨A ∪ Mid, ⟨Finset.subset_union_left, ih1⟩,
        Or.inl ⟨Finset.disjoint_empty_left _, (Finset.empty_union _).symm⟩⟩
    have hstep2 : VFlipStep okV (A ∪ Mid) A := by
      refine ⟨Mid, ⟨fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv), ih3⟩,
        Or.inr ⟨Finset.subset_union_right, ?_⟩⟩
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro hvA; exact ⟨Or.inl hvA, Finset.disjoint_left.mp hAM hvA⟩
      · rintro ⟨hvA | hvM, hnotM⟩; exact hvA; exact absurd hvM hnotM
    have hstep3 : VFlipStep okV A P :=
      ⟨Mid ∪ L, ⟨fun v hv => by rcases Finset.mem_union.mp hv with h | h; exact Finset.mem_union_left _ (Finset.mem_union_right _ h); exact Finset.mem_union_right _ h, ih2⟩,
        Or.inl ⟨Finset.disjoint_union_right.mpr ⟨hAM, hAL⟩, by simp [P, Finset.union_assoc]⟩⟩
    exact vFlip_preserves_Cl9
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2) hstep3)
  | @hg ι _ _ S X 𝒥 hP _ hpath ih =>
    set P := Finset.univ.biUnion S
    have hreach : Relation.ReflTransGen
        (VFlipStep (fun T => T ⊆ P ∧ (openIdx G5 X P T, G5.ancIn T (openIdx G5 X P T)) ∈ Cl9)) ∅ P := by
      have h0 := flipPath_to_vFlipPath hP.disj
        (okV := fun T => T ⊆ P ∧ (openIdx G5 X P T, G5.ancIn T (openIdx G5 X P T)) ∈ Cl9)
        (fun J hJ => by
          have hsub : openIdx G5 X P (J.biUnion S) ⊆ J.biUnion S := Finset.inter_subset_left
          have hJ' := ih J hJ
          rw [Finset.inter_eq_left.mpr hsub] at hJ'
          exact ⟨Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_univ J), hJ'⟩)
        hpath
      simpa [P] using h0
    exact vFlip_preserves_Cl9 hreach

/-- **Theorem 2 (`g5_target_not_TCDerivable`):**
`P(E) = Q({4}, ∅)` is NOT derivable from `S4` in `TC = R1 + R2 + R4 + R3 + HG`! -/
theorem g5_target_not_TCDerivable : ¬ TCDerivable G5 S4 {4} Finset.univ := by
  intro hd
  have hmem := tcDerivable_G5_S4_mem_Cl9 hd
  rw [← inCl9Mask_iff, toMask_ancIn, toMask_inter] at hmem
  revert hmem; decide

theorem g5_target_not_TCIdentifies : ¬ TCIdentifies G5 S4 {4} ∅ := by
  unfold TCIdentifies
  have h : (Finset.univ \ (∅ : Finset (Fin 5))) = Finset.univ := by decide
  rw [h]; exact g5_target_not_TCDerivable

/-- **HEADLINE DISPROOF (`tc_incomplete_general`):**
The Transfer Calculus `TC = R1 + R2 + R4 + R3 + HG` is **STRICTLY INCOMPLETE** for general
partial-scope causal identifiability over all finite domains — already on a 5-node, 5-edge
purely Markovian DAG with 4 partial-scope premises! -/
theorem tc_incomplete_general :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SemiMarkovianGraph V Empty)
      (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V),
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) ∧ Disjoint X Y ∧
      PGIdentifiable G 𝒟 X Y ∧ ¬ TCIdentifies G 𝒟 X Y :=
  ⟨Fin 5, inferInstance, inferInstance, G5, S4, {4}, ∅,
    S4_disjoint, Finset.disjoint_empty_right _,
    g5_target_PGIdentifiable, g5_target_not_TCIdentifies⟩

end Disproof5Node

end TCMCTIncompleteness
end Causality
