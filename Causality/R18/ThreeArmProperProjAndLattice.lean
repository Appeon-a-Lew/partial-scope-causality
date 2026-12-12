import Causality.R17.ThreeArmCosetsAndA5
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Round 18c (Subfile 2, Module `#150`): Proper-Projection Width-2 Collapse for `SL(2,3)` & Nontetrahedral `A₅`, and Pairwise-Connected Three-Arm Invertible Integral-Lattice Decidability
(`Causality.R18.ThreeArmProperProjAndLattice`)

Formalizes `18c-groups-projections.md`, `18c-groups-subgroups.py`, and the integral-lattice
decision section of `18c-groups-check.py` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,
ZERO custom axioms, and ZERO `Mathlib.Analysis.*` imports:

1. **Uniform-Arm Matrix-Gauge Tensor Networks & Invertible Separate-Hub Normal Form:**
   - Exact algebraic contraction formulas (`evalSubTNK_uniform_interval`, `evalSubTNK_uniform_src`,
     `evalSubTNK_uniform_snk`, `evalFullTNK_uniform`) for arbitrary uniform-arm tensor networks on
     `multiArmThetaInc 3 armLen`.
   - `InvTwinLE`, `ThreeArmInvEntails`, `invMultiArmTwin_implies_cosets_disjoint`,
     `matRepTwin_of_equivariant`.
2. **Fourier-Block Width-2 Collapse & Two-Side Replacement Lemma:**
   - Self-contained finite abelian character orthogonality over any `[Field K] [CharZero K] [IsAlgClosed K]`.
   - Explicit induced `Fin 2` representation & Plancherel block extraction (`fourier_block_width_two`)
     for finite groups admitting an abelian subgroup of index `≤ 2` (`HasIndexLeTwoAbelian`).
   - `CompatiblePairEmbedding`, `dim1_of_zmodGauge_gen`, `twoSide_replacement_width_two`.
3. **Proper-Projection Width-2 Collapse for `SL(2,3)` (`sl23_properProj_width_two_complex`):**
   - Full structural classification of all proper subgroups of `SL(2,3)` (`Q₈`, `C₃`, `C₆`),
     abelian pushout & `Q₈ × C₃` amalgamations.
4. **Proper Nontetrahedral Width-2 Collapse for `A₅` (`a5_properNontetrahedral_width_two_complex`):**
   - Full structural classification of all proper nontetrahedral subgroups of `A₅`
     (abelian orders `1, 2, 3, 4, 5` and dihedral orders `6, 10`), distinct-dihedral intersection
     dichotomy (`⊥` or single common reflection), and generalized dihedral / product amalgamations.
5. **Pairwise-Connected Three-Arm Invertible Integral-Lattice Decidability:**
   - Computable interval-equivalence representatives (`armRep`) and `PairwiseProjConnected P`.
   - Free-group pairwise lifting, pure commutator inclusion, and abelianization-preimage theorem.
   - Headline theorems:
     - `threeArm_pairwiseConnected_inv_iff_intLattice`
     - `threeArm_pairwiseConnected_inv_cutoff_one_complex`
     - `threeArm_pairwiseConnected_inv_decidable`
-/

set_option autoImplicit false

namespace Causality
namespace R18
namespace ThreeArmProperProjAndLattice

open scoped BigOperators Matrix
open Causality.TCGeneralTNGenInv
open Causality.TCSyntacticCoreFieldSound
open Causality.TCPartialDepolAndDoubleTriangle
open Causality.TCTheta222AndFigure8ClosedLobes
open Causality.TCTwoLongArmDecidableAndNonabelian
open Causality.R17.ThreeArmCosetsAndA5

/-! ==========================================================================
## Part 1 — Uniform-Arm Matrix Contractions & Invertible Separate-Hub Normal Form
========================================================================== -/

section UniformArmContraction

/-- Single-site matrix on a uniform-arm tensor network `Dom ⟨a, _⟩ := D a`. -/
def uniformSiteMat {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type}
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (k : Fin (armLen a)) : Matrix (D a) (D a) K :=
  fun xOut xIn => T (.site a k) fun l =>
    if l.1 = ⟨a, k.succ⟩ then cast (by
      have h : l.1.1 = a := by
        have hm := l.2
        simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 <;> exact congrArg Sigma.fst (by assumption)
      dsimp only; rw [h]) xOut
    else cast (by
      have h : l.1.1 = a := by
        have hm := l.2
        simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 <;> exact congrArg Sigma.fst (by assumption)
      dsimp only; rw [h]) xIn

/-- Segment product from cut `i` to cut `i + d` along arm `a` for a uniform-arm network. -/
def uniformArmSegGo {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (i : ℕ) : ∀ (d : ℕ), i + d ≤ armLen a → Matrix (D a) (D a) K
  | 0, _ => 1
  | d + 1, h => uniformSiteMat T a ⟨i + d, by omega⟩ * uniformArmSegGo T a i d (by omega)

/-- Segment product from cut `i` to cut `j` (`i ≤ j`) along arm `a`. -/
def uniformArmSeg {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (i j : Fin (armLen a + 1)) (hij : i.val ≤ j.val) : Matrix (D a) (D a) K :=
  uniformArmSegGo T a i.val (j.val - i.val) (by have := j.isLt; omega)

lemma uniformArmSegGo_comp {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (i d₁ d₂ : ℕ) (h : i + (d₁ + d₂) ≤ armLen a) :
    uniformArmSegGo T a (i + d₁) d₂ (by omega) * uniformArmSegGo T a i d₁ (by omega) =
      uniformArmSegGo T a i (d₁ + d₂) h := by
  induction d₂ with
  | zero => simp [uniformArmSegGo]
  | succ d₂ ih =>
    have hStep : uniformArmSegGo T a i (d₁ + (d₂ + 1)) h =
        uniformSiteMat T a ⟨i + (d₁ + d₂), by omega⟩ * uniformArmSegGo T a i (d₁ + d₂) (by omega) := rfl
    rw [hStep, ← ih (by omega)]
    dsimp only [uniformArmSegGo]
    rw [Matrix.mul_assoc]
    congr 2; exact Fin.ext (by dsimp; omega)

private lemma uniformArmSegGo_congr {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) {i₁ i₂ d₁ d₂ : ℕ} (hi : i₁ = i₂) (hd : d₁ = d₂)
    (h₁ : i₁ + d₁ ≤ armLen a) (h₂ : i₂ + d₂ ≤ armLen a) :
    uniformArmSegGo T a i₁ d₁ h₁ = uniformArmSegGo T a i₂ d₂ h₂ := by
  subst hi; subst hd; rfl

lemma uniformArmSeg_comp {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) {i j l : Fin (armLen a + 1)} (hij : i.val ≤ j.val) (hjl : j.val ≤ l.val) :
    uniformArmSeg T a j l hjl * uniformArmSeg T a i j hij =
      uniformArmSeg T a i l (le_trans hij hjl) := by
  unfold uniformArmSeg
  have hGo := uniformArmSegGo_comp T a i.val (j.val - i.val) (l.val - j.val) (by have := l.isLt; omega)
  have hL : uniformArmSegGo T a j.val (l.val - j.val) (by have := l.isLt; omega) =
      uniformArmSegGo T a (i.val + (j.val - i.val)) (l.val - j.val) (by have := l.isLt; omega) :=
    uniformArmSegGo_congr T a (by omega) rfl _ _
  have hR : uniformArmSegGo T a i.val (l.val - i.val) (by have := l.isLt; omega) =
      uniformArmSegGo T a i.val ((j.val - i.val) + (l.val - j.val)) (by have := l.isLt; omega) :=
    uniformArmSegGo_congr T a rfl (by omega) _ _
  rw [hL, hR]; exact hGo

lemma uniformArmSeg_refl {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (i : Fin (armLen a + 1)) :
    uniformArmSeg T a i i le_rfl = 1 := by
  unfold uniformArmSeg
  exact (uniformArmSegGo_congr T a rfl (Nat.sub_self _) _ (by have := i.isLt; omega)).trans rfl

lemma uniformSiteMat_eq_apply {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type}
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (k : Fin (armLen a)) (x : LegAssign (fun l => D l.1) (multiArmThetaInc r armLen (.site a k))) :
    T (.site a k) x =
      uniformSiteMat T a k
        (x ⟨⟨a, k.succ⟩, by simp [multiArmThetaInc]⟩)
        (x ⟨⟨a, k.castSucc⟩, by simp [multiArmThetaInc]⟩) := by
  unfold uniformSiteMat
  congr 1; funext ⟨⟨a', t⟩, hl⟩
  simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with h1 | h2
  · cases h1
    have hNe : (⟨a, k.castSucc⟩ : MultiArmLeg r armLen) ≠ ⟨a, k.succ⟩ := fun h => by
      have := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h
      simp at this
    simp [hNe]
  · cases h2; simp

/-- Source hub vector for a uniform-arm network. -/
def uniformSrcVec {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type}
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e)) :
    (∀ a : Fin r, D a) → K :=
  fun x => T .src fun l => x l.1.1

/-- Sink hub covector for a uniform-arm network. -/
def uniformSnkVec {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type}
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e)) :
    (∀ a : Fin r, D a) → K :=
  fun x => T .snk fun l => x l.1.1

lemma uniformSrcVec_eq_apply {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type}
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (x : LegAssign (fun l => D l.1) (multiArmThetaInc r armLen .src)) :
    T .src x = uniformSrcVec T (fun a => x ⟨⟨a, 0⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := by
  unfold uniformSrcVec; congr 1; funext ⟨⟨a', t⟩, hl⟩
  simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hl
  rcases hl with ⟨a, ha⟩; cases ha; rfl

lemma uniformSnkVec_eq_apply {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type}
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (x : LegAssign (fun l => D l.1) (multiArmThetaInc r armLen .snk)) :
    T .snk x = uniformSnkVec T (fun a => x ⟨⟨a, Fin.last (armLen a)⟩,
      Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := by
  unfold uniformSnkVec; congr 1; funext ⟨⟨a', t⟩, hl⟩
  simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hl
  rcases hl with ⟨a, ha⟩; cases ha; rfl

private lemma uniformArmSegGo_eq_pathSum {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) (i : ℕ) :
    ∀ (d : ℕ) (h : i + d ≤ armLen a) (xOut xIn : D a),
      (∑ g : { g : Fin (d + 1) → D a // g 0 = xIn ∧ g (Fin.last d) = xOut },
        ∏ k : Fin d, uniformSiteMat T a ⟨i + k.val, by omega⟩ (g.1 k.succ) (g.1 k.castSucc)) =
      uniformArmSegGo T a i d h xOut xIn := by
  intro d; induction d with
  | zero =>
    intro h xOut xIn
    by_cases hEq : xOut = xIn
    · subst hEq
      let g₀ : { g : Fin 1 → D a // g 0 = xOut ∧ g (Fin.last 0) = xOut } := ⟨fun _ => xOut, rfl, rfl⟩
      rw [Finset.sum_eq_single g₀]
      · simp [uniformArmSegGo]
      · intro g _ hne; exfalso; apply hne; apply Subtype.ext; funext t
        rw [Fin.eq_zero t]; exact g.2.1
      · intro h'; exact absurd (Finset.mem_univ g₀) h'
    · rw [Finset.sum_eq_zero]
      · simp [uniformArmSegGo, hEq]
      · intro g _; exfalso; exact hEq (g.2.2.symm.trans g.2.1)
  | succ d ih =>
    intro h xOut xIn
    let eSig :
        { g : Fin (d + 2) → D a // g 0 = xIn ∧ g (Fin.last (d + 1)) = xOut } ≃
        Σ mid : D a, { g : Fin (d + 1) → D a // g 0 = xIn ∧ g (Fin.last d) = mid } :=
      { toFun := fun g => ⟨g.1 (Fin.last d).castSucc, ⟨fun t => g.1 t.castSucc, g.2.1, rfl⟩⟩
        invFun := fun ⟨_, g⟩ =>
          ⟨fun t => if ht : t.val < d + 1 then g.1 ⟨t.val, ht⟩ else xOut,
           by simp [g.2.1], by simp⟩
        left_inv := fun g => Subtype.ext <| funext fun t => by
          by_cases ht : t.val < d + 1
          · simp only [ht, ↓reduceDIte]; rfl
          · simp only [ht, ↓reduceDIte]
            have htL : t = Fin.last (d + 1) := Fin.ext (by have := t.isLt; simp; omega)
            rw [htL]; exact g.2.2.symm
        right_inv := fun ⟨mid, g⟩ => by
          have h1 : (if h : (Fin.last d).castSucc.val < d + 1 then g.1 ⟨(Fin.last d).castSucc.val, h⟩ else xOut) = mid := by
            simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, ↓reduceDIte]
            exact g.2.2
          refine Sigma.ext h1 ?_
          have hAux : ∀ (m : D a) (hm : m = mid)
              (f : { f : Fin (d + 1) → D a // f 0 = xIn ∧ f (Fin.last d) = m }),
              (∀ t, f.1 t = g.1 t) → HEq f g := by
            rintro _ rfl f hf; exact heq_of_eq (Subtype.ext (funext hf))
          exact hAux _ h1 _ fun t => by simp [t.isLt] }
    rw [← Equiv.sum_comp eSig.symm, Fintype.sum_sigma]
    simp only [uniformArmSegGo, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun mid _ => ?_
    rw [← ih (by omega) mid xIn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_castSucc, mul_comm]
    congr 1
    · dsimp only [eSig, Equiv.coe_fn_symm_mk]
      simp only [Fin.val_last, Fin.val_succ, lt_irrefl, ↓reduceDIte, Fin.val_castSucc, Nat.lt_succ_self]
      rw [show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d from Fin.ext rfl, g.2.2]
    · refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only [eSig, Equiv.coe_fn_symm_mk]
      have h1 : k.castSucc.succ.val < d + 1 := by simp
      have h2 : k.castSucc.castSucc.val < d + 1 := by simp
      simp only [h1, h2, ↓reduceDIte]
      rfl

private lemma legAssign_arm_congr {r : ℕ} {armLen : Fin r → ℕ} {D : Fin r → Type}
    {S : Finset (MultiArmLeg r armLen)} (w : LegAssign (fun l => D l.1) S)
    {a : Fin r} {t₁ t₂ : Fin (armLen a + 1)} (h₁ : ⟨a, t₁⟩ ∈ S) (h₂ : ⟨a, t₂⟩ ∈ S)
    (ht : t₁ = t₂) : w ⟨⟨a, t₁⟩, h₁⟩ = w ⟨⟨a, t₂⟩, h₂⟩ := by
  subst ht; rfl

private lemma evalSubTNK_uniform_interval_aux {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) {i j : Fin (armLen a + 1)} (hij : i.val < j.val)
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) {⟨a, i⟩, ⟨a, j⟩}) :
    evalSubTNK (multiArmThetaInc r armLen) T (multiIntervalScope a i j) {⟨a, i⟩, ⟨a, j⟩} x =
      uniformArmSeg T a i j (le_of_lt hij) (x ⟨⟨a, j⟩, by simp⟩) (x ⟨⟨a, i⟩, by simp⟩) := by
  classical
  let O : Finset (MultiArmLeg r armLen) := {⟨a, i⟩, ⟨a, j⟩}
  let IntW := (multiIntervalScope a i j).biUnion (multiArmThetaInc r armLen) \ O
  let d := j.val - i.val
  have hIntMem : ∀ l : MultiArmLeg r armLen, l ∈ IntW ↔
      ∃ t : Fin (d - 1), l = ⟨a, ⟨i.val + t.val + 1, by have := j.isLt; omega⟩⟩ := fun ⟨a', r'⟩ => by
    simp only [IntW, O, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨e, he, hle⟩, hNotO⟩
      rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
      have hkB := (Finset.mem_filter.mp hk).2
      simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
      have haEq : a' = a := by rcases hle with h | h <;> exact congrArg Sigma.fst h
      subst haEq
      have hrB : i.val ≤ r'.val ∧ r'.val ≤ j.val := by
        rcases hle with h | h <;> (have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h; simp at hv; omega)
      have hNeI : r'.val ≠ i.val := fun h => hNotO (Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
      have hNeJ : r'.val ≠ j.val := fun h => hNotO (Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext h))))
      exact ⟨⟨r'.val - i.val - 1, by omega⟩, Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))⟩
    · rintro ⟨t, hEq⟩; cases hEq
      refine ⟨⟨.site a ⟨i.val + t.val, by have := j.isLt; omega⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩,
        by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
           right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))⟩, ?_⟩
      rintro (h1 | h2) <;> (have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ‹_›; dsimp at hv; omega)
  let xIn : D a := x ⟨⟨a, i⟩, by simp⟩
  let xOut : D a := x ⟨⟨a, j⟩, by simp⟩
  let eW : LegAssign (fun l => D l.1) IntW ≃
      { g : Fin (d + 1) → D a // g 0 = xIn ∧ g (Fin.last d) = xOut } :=
    { toFun := fun w =>
        ⟨fun t =>
          if ht0 : t.val = 0 then xIn
          else if htd : t.val = d then xOut
          else w ⟨⟨a, ⟨i.val + t.val, by have := j.isLt; omega⟩⟩, (hIntMem _).mpr
            ⟨⟨t.val - 1, by have := t.isLt; omega⟩, Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))⟩⟩,
         by simp,
         by dsimp only; have hdn : d ≠ 0 := by omega
            simp only [Fin.val_last, hdn, ↓reduceDIte]⟩
      invFun := fun g l =>
        have ha : l.1.1 = a := by rcases (hIntMem l.1).mp l.2 with ⟨t, ht⟩; exact congrArg Sigma.fst ht
        cast (congrArg D ha.symm) (g.1 ⟨((hIntMem l.1).mp l.2).choose.val + 1,
          by have := ((hIntMem l.1).mp l.2).choose.isLt; omega⟩)
      left_inv := fun w => funext fun ⟨⟨a', t⟩, hl⟩ => by
        rcases (hIntMem ⟨a', t⟩).mp hl with ⟨s, hs⟩
        have ha : a' = a := congrArg Sigma.fst hs; subst a'
        have hCho := ((hIntMem ⟨a, t⟩).mp hl).choose_spec
        have htVal : t.val = i.val + ((hIntMem ⟨a, t⟩).mp hl).choose.val + 1 := by
          have := congrArg (fun p : MultiArmLeg r armLen => p.2.val) hCho; simpa using this
        have h1 : ((hIntMem ⟨a, t⟩).mp hl).choose.val + 1 ≠ 0 := by omega
        have h2 : ((hIntMem ⟨a, t⟩).mp hl).choose.val + 1 ≠ d := by
          have := ((hIntMem ⟨a, t⟩).mp hl).choose.isLt; omega
        dsimp only
        simp only [cast_eq, h1, h2, ↓reduceDIte]
        exact legAssign_arm_congr w _ _ (Fin.ext (by dsimp; omega))
      right_inv := fun g => Subtype.ext <| funext fun t => by
        by_cases ht0 : t.val = 0
        · dsimp only; simp only [ht0, ↓reduceDIte]; rw [show t = 0 from Fin.ext ht0, g.2.1]
        · by_cases htd : t.val = d
          · dsimp only; simp only [ht0, ↓reduceDIte]; simp only [htd, ↓reduceDIte]
            rw [show t = Fin.last d from Fin.ext htd, g.2.2]
          · dsimp only; simp only [ht0, ↓reduceDIte]; simp only [htd, ↓reduceDIte, cast_eq]
            apply congrArg g.1; apply Fin.ext
            let lT : MultiArmLeg r armLen := ⟨a, ⟨i.val + t.val, by have := j.isLt; omega⟩⟩
            have hlT : lT ∈ IntW := (hIntMem lT).mpr
              ⟨⟨t.val - 1, by have := t.isLt; omega⟩, Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp [lT]; omega)))⟩
            have hCho := ((hIntMem lT).mp hlT).choose_spec
            have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) hCho
            dsimp [lT] at hv ⊢; omega }
  let eSite : ↥(multiIntervalScope a i j) ≃ Fin d :=
    { toFun := fun ⟨e, he⟩ =>
        ⟨(Finset.mem_image.mp he).choose.val - i.val, by
          have h := (Finset.mem_filter.mp (Finset.mem_image.mp he).choose_spec.1).2; omega⟩
      invFun := fun k =>
        ⟨.site a ⟨i.val + k.val, by have := j.isLt; omega⟩,
         Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩⟩
      left_inv := fun ⟨e, he⟩ => Subtype.ext <| by
        rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
        have hEq := (Finset.mem_image.mp he).choose_spec.2
        have hChoose : (Finset.mem_image.mp he).choose = k := eq_of_heq (MultiArmSite.site.inj hEq).2
        have hkB := (Finset.mem_filter.mp (Finset.mem_image.mp he).choose_spec.1).2
        dsimp only
        exact congrArg (MultiArmSite.site a) (Fin.ext (by dsimp only; rw [hChoose] at hkB ⊢; omega))
      right_inv := fun k => Fin.ext <| by
        dsimp only
        have hEq := (Finset.mem_image.mp (Finset.mem_image.mpr ⟨⟨i.val + k.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩ :
          MultiArmSite.site a ⟨i.val + k.val, by have := j.isLt; omega⟩ ∈ multiIntervalScope a i j)).choose_spec.2
        have hChoose := eq_of_heq (MultiArmSite.site.inj hEq).2
        have hv := congrArg Fin.val hChoose; dsimp at hv; omega }
  unfold evalSubTNK uniformArmSeg
  rw [← Equiv.sum_comp eW.symm, ← uniformArmSegGo_eq_pathSum T a i.val d (by have := j.isLt; omega) xOut xIn]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Equiv.prod_comp eSite.symm]
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only [eSite, Equiv.coe_fn_symm_mk]
  refine (uniformSiteMat_eq_apply T a ⟨i.val + k.val, by have := j.isLt; omega⟩ _).trans ?_
  dsimp only
  have hArg1 : ∀ (hMem : (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∉ O →
      (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ IntW),
      (if hO : (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ O
        then x ⟨_, hO⟩ else eW.symm g ⟨_, hMem hO⟩) = g.1 k.succ := fun hMem => by
    by_cases hO : (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ O
    · simp only [hO, ↓reduceDIte]
      simp only [O, Finset.mem_insert, Finset.mem_singleton] at hO
      rcases hO with h1 | h2
      · exfalso; have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h1; simp at hv; omega
      · have hLast : k.succ = Fin.last d := Fin.ext (by
          have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h2
          simp only [Fin.val_succ, Fin.val_last] at hv ⊢; omega)
        rw [hLast, g.2.2]; dsimp only [xOut]
        exact legAssign_arm_congr x _ _ (eq_of_heq (Sigma.mk.inj h2).2)
    · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, cast_eq]
      apply congrArg g.1; apply Fin.ext
      have hCho := ((hIntMem _).mp (hMem hO)).choose_spec
      have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) hCho; simp at hv ⊢; omega
  have hArg2 : ∀ (hMem : (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∉ O →
      (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ IntW),
      (if hO : (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ O
        then x ⟨_, hO⟩ else eW.symm g ⟨_, hMem hO⟩) = g.1 k.castSucc := fun hMem => by
    by_cases hO : (⟨a, (⟨i.val + k.val, by have := j.isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ O
    · simp only [hO, ↓reduceDIte]
      simp only [O, Finset.mem_insert, Finset.mem_singleton] at hO
      rcases hO with h1 | h2
      · have hZero : k.castSucc = 0 := Fin.ext (by
          have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h1
          simp only [Fin.val_castSucc, Fin.val_zero] at hv ⊢; omega)
        rw [hZero, g.2.1]; dsimp only [xIn]
        exact legAssign_arm_congr x _ _ (eq_of_heq (Sigma.mk.inj h1).2)
      · exfalso; have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h2; simp at hv; omega
    · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk, cast_eq]
      apply congrArg g.1; apply Fin.ext
      have hCho := ((hIntMem _).mp (hMem hO)).choose_spec
      have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) hCho; simp at hv ⊢; omega
  exact congrArg₂ (fun u v => uniformSiteMat T a ⟨i.val + k.val, by have := j.isLt; omega⟩ u v)
    (hArg1 _) (hArg2 _)

/-- Exact interval contraction for a uniform-arm tensor network on `multiArmThetaInc`. -/
lemma evalSubTNK_uniform_interval {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (a : Fin r) {i j : Fin (armLen a + 1)} (hij : i.val < j.val)
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) {⟨a, i⟩, ⟨a, j⟩}) :
    evalSubTNK (multiArmThetaInc r armLen) T (multiIntervalScope a i j) {⟨a, i⟩, ⟨a, j⟩} x =
      uniformArmSeg T a i j (le_of_lt hij) (x ⟨⟨a, j⟩, by simp⟩) (x ⟨⟨a, i⟩, by simp⟩) :=
  evalSubTNK_uniform_interval_aux T a hij x

private lemma fin_zero_val_le {n : ℕ} (k : Fin (n + 1)) : (0 : Fin (n + 1)).val ≤ k.val := by simp

/-- Exact source-scope contraction for a uniform-arm tensor network on `multiArmThetaInc`. -/
lemma evalSubTNK_uniform_src {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (c : ∀ a : Fin r, Fin (armLen a + 1))
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) (Finset.univ.image (fun a : Fin r => ⟨a, c a⟩))) :
    evalSubTNK (multiArmThetaInc r armLen) T (multiSrcScope c)
      (Finset.univ.image (fun a : Fin r => ⟨a, c a⟩)) x =
      multiRectKron (fun a => uniformArmSeg T a 0 (c a) (fin_zero_val_le _)) (uniformSrcVec T)
        (fun a => x ⟨⟨a, c a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := by
  classical
  let O : Finset (MultiArmLeg r armLen) := Finset.univ.image (fun a : Fin r => ⟨a, c a⟩)
  let IntW := (multiSrcScope c).biUnion (multiArmThetaInc r armLen) \ O
  have hIntMem : ∀ l : MultiArmLeg r armLen, l ∈ IntW ↔ l.2.val < (c l.1).val := fun ⟨a, t⟩ => by
    simp only [IntW, O, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, he, hle⟩, hNotO⟩
      have hNe : t ≠ c a := fun h => hNotO ⟨a, Sigma.ext rfl (heq_of_eq h.symm)⟩
      have hLe : t.val ≤ (c a).val := by
        cases e with
        | src =>
          simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hle
          rcases hle with ⟨_, ha⟩; have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ha; simp at hv; omega
        | snk => simp [multiSrcScope] at he
        | site a₁ k₁ =>
          simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
          have ha₁ : a₁ = a := by rcases hle with h | h <;> exact (congrArg Sigma.fst h).symm
          subst a₁
          simp only [multiSrcScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
          rcases he with ⟨a', k', hk', rfl, hkEq⟩; cases eq_of_heq hkEq
          rcases hle with h | h <;> (have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h; simp at hv; omega)
      have := Fin.val_ne_of_ne hNe; omega
    · intro hLt
      refine ⟨⟨.site a ⟨t.val, by have := (c a).isLt; omega⟩,
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt⟩, rfl⟩⟩),
        by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
           left; exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩, ?_⟩
      rintro ⟨a', ha'⟩
      have ha'1 : a' = a := congrArg Sigma.fst ha'; subst a'
      have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj ha').2); omega
  let xOut (a : Fin r) : D a := x ⟨⟨a, c a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  let PathT (a : Fin r) (x0 : D a) :=
    { g : Fin ((c a).val + 1) → D a // g 0 = x0 ∧ g (Fin.last (c a).val) = xOut a }
  let eW : LegAssign (fun l => D l.1) IntW ≃ Σ x0 : (∀ a, D a), ∀ a, PathT a (x0 a) :=
    { toFun := fun w =>
        ⟨fun a => if h0 : 0 < (c a).val then w ⟨⟨a, 0⟩, (hIntMem _).mpr h0⟩ else xOut a,
         fun a => ⟨fun t => if ht : t.val < (c a).val then w ⟨⟨a, ⟨t.val, by have := (c a).isLt; omega⟩⟩,
             (hIntMem _).mpr ht⟩ else xOut a,
           by by_cases h0 : 0 < (c a).val <;> simp [h0], by simp⟩⟩
      invFun := fun ⟨_, g⟩ l => (g l.1.1).1 ⟨l.1.2.val, Nat.lt_succ_of_lt ((hIntMem l.1).mp l.2)⟩
      left_inv := fun w => funext fun ⟨⟨a, t⟩, hl⟩ => by
        have ht : t.val < (c a).val := (hIntMem ⟨a, t⟩).mp hl
        simp only [ht, ↓reduceDIte]
      right_inv := fun ⟨x0, g⟩ => by
        have hX : (fun a => if h0 : 0 < (c a).val then (g a).1 ⟨0, Nat.lt_succ_of_lt h0⟩ else xOut a) = x0 := by
          funext a; by_cases h0 : 0 < (c a).val
          · simp only [h0, ↓reduceDIte]; exact (g a).2.1
          · simp only [h0, ↓reduceDIte]
            have hc0 : (c a).val = 0 := by omega
            have h0L : (0 : Fin ((c a).val + 1)) = Fin.last (c a).val := Fin.ext (by simp [hc0])
            exact (g a).2.2.symm.trans ((congrArg (g a).1 h0L.symm).trans (g a).2.1)
        refine Sigma.ext hX ?_
        have hAux : ∀ (y0 : ∀ a, D a) (hy : y0 = x0) (f : ∀ a, PathT a (y0 a)),
            (∀ a t, (f a).1 t = (g a).1 t) → HEq f g := by
          rintro _ rfl f hf; exact heq_of_eq (funext fun a => Subtype.ext (funext (hf a)))
        exact hAux _ hX _ fun a t => by
          by_cases ht : t.val < (c a).val
          · simp only [ht, ↓reduceDIte]
          · simp only [ht, ↓reduceDIte]
            rw [show t = Fin.last (c a).val from Fin.ext (by have := t.isLt; simp; omega), (g a).2.2] }
  let eSite : ↥(multiSrcScope c) ≃ (Unit ⊕ Σ a : Fin r, Fin (c a).val) :=
    { toFun := fun ⟨e, he⟩ => match e with
        | .src => Sum.inl ()
        | .snk => absurd he (by simp [multiSrcScope])
        | .site a k => Sum.inr ⟨a, ⟨k.val, by
            simp only [multiSrcScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
            rcases he with ⟨_, _, hk, rfl, hkEq⟩; cases eq_of_heq hkEq; exact hk⟩⟩
      invFun := fun s => match s with
        | Sum.inl () => ⟨.src, Finset.mem_insert_self _ _⟩
        | Sum.inr ⟨a, k⟩ => ⟨.site a ⟨k.val, by have := (c a).isLt; omega⟩,
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩⟩)⟩
      left_inv := fun ⟨e, he⟩ => Subtype.ext <| by cases e with | src => rfl | snk => simp [multiSrcScope] at he | site a k => rfl
      right_inv := fun s => by rcases s with ⟨⟩ | ⟨a, k⟩ <;> rfl }
  unfold evalSubTNK multiRectKron uniformArmSeg
  rw [← Equiv.sum_comp eW.symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hFactor : ∀ g : (∀ a, PathT a (x0 a)),
      (∏ e : ↥(multiSrcScope c), T e.1 fun l =>
        if hO : l.1 ∈ O then x ⟨l.1, hO⟩
        else (eW.symm ⟨x0, g⟩) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩) =
      uniformSrcVec T x0 * ∏ a : Fin r, ∏ k : Fin (c a).val,
        uniformSiteMat T a ⟨k.val, by have := (c a).isLt; omega⟩ ((g a).1 k.succ) ((g a).1 k.castSucc) := fun g => by
    rw [← Equiv.prod_comp eSite.symm, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
    congr 1
    · dsimp only [eSite, Equiv.coe_fn_symm_mk]
      refine (uniformSrcVec_eq_apply T _).trans ?_
      congr 1; funext a
      by_cases hO : (⟨a, 0⟩ : MultiArmLeg r armLen) ∈ O
      · simp only [hO, ↓reduceDIte]
        rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
        have hc0 : c a = 0 := eq_of_heq (Sigma.mk.inj ha').2
        have h0L : (0 : Fin ((c a).val + 1)) = Fin.last (c a).val := Fin.ext (by simp [hc0])
        exact (legAssign_arm_congr x _ _ hc0.symm).trans
          ((g a).2.2.symm.trans ((congrArg (g a).1 h0L.symm).trans (g a).2.1))
      · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
        exact (g a).2.1
    · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun k _ => ?_
      dsimp only [eSite, Equiv.coe_fn_symm_mk]
      refine (uniformSiteMat_eq_apply T a ⟨k.val, by have := (c a).isLt; omega⟩ _).trans ?_
      have hArg1 : ∀ (hMem : (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∉ O →
          (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ IntW),
          (if hO : (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ O
            then x ⟨_, hO⟩ else eW.symm ⟨x0, g⟩ ⟨_, hMem hO⟩) = (g a).1 k.succ := fun hMem => by
        by_cases hO : (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ O
        · simp only [hO, ↓reduceDIte]
          rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
          have hcEq : c a = (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).succ := eq_of_heq (Sigma.mk.inj ha').2
          have hKL : k.succ = Fin.last (c a).val := Fin.ext (by
            have := congrArg Fin.val hcEq; simp only [Fin.val_succ, Fin.val_last] at this ⊢; omega)
          rw [hKL, (g a).2.2]; dsimp only [xOut]
          exact legAssign_arm_congr x _ _ hcEq.symm
        · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; rfl
      have hArg2 : ∀ (hMem : (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∉ O →
          (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ IntW),
          (if hO : (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ O
            then x ⟨_, hO⟩ else eW.symm ⟨x0, g⟩ ⟨_, hMem hO⟩) = (g a).1 k.castSucc := fun hMem => by
        by_cases hO : (⟨a, (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ O
        · exfalso; rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
          have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ha'; simp at hv; omega
        · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; rfl
      exact congrArg₂ (fun u v => uniformSiteMat T a ⟨k.val, by have := (c a).isLt; omega⟩ u v) (hArg1 _) (hArg2 _)
  rw [Finset.sum_congr rfl fun g _ => hFactor g, ← Finset.mul_sum, mul_comm (uniformSrcVec T x0)]
  congr 1
  rw [(Fintype.prod_sum (fun a (g : PathT a (x0 a)) =>
    ∏ k : Fin (c a).val, uniformSiteMat T a ⟨k.val, by have := (c a).isLt; omega⟩ (g.1 k.succ) (g.1 k.castSucc))).symm]
  refine Finset.prod_congr rfl fun a _ => ?_
  have hZ : (∑ g : PathT a (x0 a),
      ∏ k : Fin (c a).val, uniformSiteMat T a ⟨k.val, by have := (c a).isLt; omega⟩ (g.1 k.succ) (g.1 k.castSucc)) =
      ∑ g : PathT a (x0 a),
      ∏ k : Fin (c a).val, uniformSiteMat T a ⟨0 + k.val, by have := (c a).isLt; omega⟩ (g.1 k.succ) (g.1 k.castSucc) :=
    Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun k _ => by
      have hk : (⟨k.val, by have := (c a).isLt; omega⟩ : Fin (armLen a)) = ⟨0 + k.val, by have := (c a).isLt; omega⟩ :=
        Fin.ext (Nat.zero_add k.val).symm
      rw [← hk]
  have hCg : uniformArmSegGo T a 0 (c a).val (by have := (c a).isLt; omega) =
      uniformArmSegGo T a (0 : Fin (armLen a + 1)).val ((c a).val - (0 : Fin (armLen a + 1)).val)
        (by have := (c a).isLt; simp; omega) :=
    uniformArmSegGo_congr T a rfl (by simp) _ _
  exact hZ.trans ((uniformArmSegGo_eq_pathSum T a 0 (c a).val (by have := (c a).isLt; omega) (xOut a) (x0 a)).trans
    (congrFun (congrFun hCg (xOut a)) (x0 a)))

/-- Exact sink-scope contraction for a uniform-arm tensor network on `multiArmThetaInc`. -/
lemma evalSubTNK_uniform_snk {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (q : ∀ a : Fin r, Fin (armLen a + 1))
    (x : LegAssign (fun l : MultiArmLeg r armLen => D l.1) (Finset.univ.image (fun a : Fin r => ⟨a, q a⟩))) :
    evalSubTNK (multiArmThetaInc r armLen) T (multiSnkScope q)
      (Finset.univ.image (fun a : Fin r => ⟨a, q a⟩)) x =
      multiRectKronR (uniformSnkVec T)
        (fun a => uniformArmSeg T a (q a) (Fin.last (armLen a)) (by have := (q a).isLt; simp; omega))
        (fun a => x ⟨⟨a, q a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩) := by
  classical
  let O : Finset (MultiArmLeg r armLen) := Finset.univ.image (fun a : Fin r => ⟨a, q a⟩)
  let IntW := (multiSnkScope q).biUnion (multiArmThetaInc r armLen) \ O
  have hIntMem : ∀ l : MultiArmLeg r armLen, l ∈ IntW ↔ (q l.1).val < l.2.val := fun ⟨a, t⟩ => by
    simp only [IntW, O, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨e, he, hle⟩, hNotO⟩
      have hNe : t ≠ q a := fun h => hNotO ⟨a, Sigma.ext rfl (heq_of_eq h.symm)⟩
      have hGe : (q a).val ≤ t.val := by
        cases e with
        | src => simp [multiSnkScope] at he
        | snk =>
          simp only [multiArmThetaInc, Finset.mem_image, Finset.mem_univ, true_and] at hle
          rcases hle with ⟨a', ha'⟩; cases congrArg Sigma.fst ha'
          have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ha'; simp at hv; have := (q a).isLt; omega
        | site a₁ k₁ =>
          simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton] at hle
          have ha₁ : a₁ = a := by rcases hle with h | h <;> exact (congrArg Sigma.fst h).symm
          subst a₁
          simp only [multiSnkScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
          rcases he with ⟨a', k', hk', rfl, hkEq⟩; cases eq_of_heq hkEq
          rcases hle with h | h <;> (have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) h; simp at hv; omega)
      have := Fin.val_ne_of_ne hNe; omega
    · intro hGt
      refine ⟨⟨.site a ⟨t.val - 1, by have := t.isLt; omega⟩,
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩),
        by simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
           right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega)))⟩, ?_⟩
      rintro ⟨a', ha'⟩
      have ha'1 : a' = a := congrArg Sigma.fst ha'; subst a'
      have hv := congrArg Fin.val (eq_of_heq (Sigma.mk.inj ha').2); omega
  let xIn (a : Fin r) : D a := x ⟨⟨a, q a⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  let d (a : Fin r) : ℕ := armLen a - (q a).val
  let PathT (a : Fin r) (xEnd : D a) :=
    { g : Fin (d a + 1) → D a // g 0 = xIn a ∧ g (Fin.last (d a)) = xEnd }
  let eW : LegAssign (fun l => D l.1) IntW ≃ Σ xEnd : (∀ a, D a), ∀ a, PathT a (xEnd a) :=
    { toFun := fun w =>
        ⟨fun a => if hd : 0 < d a then w ⟨⟨a, Fin.last (armLen a)⟩, (hIntMem _).mpr (by dsimp [d] at hd; simp; omega)⟩ else xIn a,
         fun a => ⟨fun t => if ht : 0 < t.val then
             w ⟨⟨a, ⟨(q a).val + t.val, by have := t.isLt; dsimp [d] at this; omega⟩⟩, (hIntMem _).mpr (by dsimp; omega)⟩
           else xIn a,
           by simp,
           by by_cases hd : 0 < d a
              · simp only [Fin.val_last, hd, ↓reduceDIte]
                exact legAssign_arm_congr w _ _ (Fin.ext (by have := (q a).isLt; dsimp [d]; omega))
              · simp only [Fin.val_last, hd, ↓reduceDIte]⟩⟩
      invFun := fun ⟨_, g⟩ l => (g l.1.1).1 ⟨l.1.2.val - (q l.1.1).val, by
        have := l.1.2.isLt; dsimp [d]; omega⟩
      left_inv := fun w => funext fun ⟨⟨a, t⟩, hl⟩ => by
        have ht : (q a).val < t.val := (hIntMem ⟨a, t⟩).mp hl
        have hpos : 0 < t.val - (q a).val := by omega
        simp only [hpos, ↓reduceDIte]
        exact legAssign_arm_congr w _ _ (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨xEnd, g⟩ => by
        have hX : (fun a => if hd : 0 < d a then (g a).1 ⟨(Fin.last (armLen a)).val - (q a).val, by dsimp [d]; simp⟩
            else xIn a) = xEnd := by
          funext a; by_cases hd : 0 < d a
          · simp only [hd, ↓reduceDIte]
            rw [show (⟨(Fin.last (armLen a)).val - (q a).val, _⟩ : Fin (d a + 1)) = Fin.last (d a) from Fin.ext (by simp [d]), (g a).2.2]
          · simp only [hd, ↓reduceDIte]
            have hd0 : d a = 0 := by omega
            have h0L : (0 : Fin (d a + 1)) = Fin.last (d a) := Fin.ext (by simp [hd0])
            exact (g a).2.1.symm.trans ((congrArg (g a).1 h0L).trans (g a).2.2)
        refine Sigma.ext hX ?_
        have hAux : ∀ (yE : ∀ a, D a) (hy : yE = xEnd) (f : ∀ a, PathT a (yE a)),
            (∀ a t, (f a).1 t = (g a).1 t) → HEq f g := by
          rintro _ rfl f hf; exact heq_of_eq (funext fun a => Subtype.ext (funext (hf a)))
        exact hAux _ hX _ fun a t => by
          by_cases ht : 0 < t.val
          · simp only [ht, ↓reduceDIte]; exact congrArg (g a).1 (Fin.ext (by dsimp; omega))
          · simp only [ht, ↓reduceDIte]; rw [show t = 0 from Fin.ext (by simp only [Fin.val_zero]; omega), (g a).2.1] }
  let eSite : ↥(multiSnkScope q) ≃ (Unit ⊕ Σ a : Fin r, Fin (d a)) :=
    { toFun := fun ⟨e, he⟩ => match e with
        | .snk => Sum.inl ()
        | .src => absurd he (by simp [multiSnkScope])
        | .site a k => Sum.inr ⟨a, ⟨k.val - (q a).val, by
            simp only [multiSnkScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
              Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
            rcases he with ⟨_, _, hk, rfl, hkEq⟩; cases eq_of_heq hkEq; dsimp [d]; omega⟩⟩
      invFun := fun s => match s with
        | Sum.inl () => ⟨.snk, Finset.mem_insert_self _ _⟩
        | Sum.inr ⟨a, k⟩ => ⟨.site a ⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩,
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩⟩)⟩
      left_inv := fun ⟨e, he⟩ => Subtype.ext <| by
        cases e with
        | snk => rfl
        | src => simp [multiSnkScope] at he
        | site a k =>
          simp only [multiSnkScope, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, MultiArmSite.site.injEq] at he
          rcases he with ⟨a', k', hk, haEq, hkEq⟩; subst a'; cases eq_of_heq hkEq
          exact congrArg (MultiArmSite.site a) (Fin.ext (by dsimp; omega))
      right_inv := fun s => by
        rcases s with ⟨⟩ | ⟨a, k⟩
        · rfl
        · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))) }
  unfold evalSubTNK multiRectKronR uniformArmSeg
  rw [← Equiv.sum_comp eW.symm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun xEnd _ => ?_
  have hFactor : ∀ g : (∀ a, PathT a (xEnd a)),
      (∏ e : ↥(multiSnkScope q), T e.1 fun l =>
        if hO : l.1 ∈ O then x ⟨l.1, hO⟩
        else (eW.symm ⟨xEnd, g⟩) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩) =
      uniformSnkVec T xEnd * ∏ a : Fin r, ∏ k : Fin (d a),
        uniformSiteMat T a ⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ ((g a).1 k.succ) ((g a).1 k.castSucc) := fun g => by
    rw [← Equiv.prod_comp eSite.symm, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_sigma]
    congr 1
    · dsimp only [eSite, Equiv.coe_fn_symm_mk]
      refine (uniformSnkVec_eq_apply T _).trans ?_
      congr 1; funext a
      by_cases hO : (⟨a, Fin.last (armLen a)⟩ : MultiArmLeg r armLen) ∈ O
      · simp only [hO, ↓reduceDIte]
        rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
        have hqL : q a = Fin.last (armLen a) := eq_of_heq (Sigma.mk.inj ha').2
        have hd0 : d a = 0 := by simp [d, hqL]
        have h0L : (0 : Fin (d a + 1)) = Fin.last (d a) := Fin.ext (by simp [hd0])
        exact (legAssign_arm_congr x _ _ hqL.symm).trans
          ((g a).2.1.symm.trans ((congrArg (g a).1 h0L).trans (g a).2.2))
      · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
        rw [show (⟨(Fin.last (armLen a)).val - (q a).val, _⟩ : Fin (d a + 1)) = Fin.last (d a) from Fin.ext (by simp [d]), (g a).2.2]
    · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun k _ => ?_
      dsimp only [eSite, Equiv.coe_fn_symm_mk]
      refine (uniformSiteMat_eq_apply T a ⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ _).trans ?_
      have hArg1 : ∀ (hMem : (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∉ O →
          (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ IntW),
          (if hO : (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ O
            then x ⟨_, hO⟩ else eW.symm ⟨xEnd, g⟩ ⟨_, hMem hO⟩) = (g a).1 k.succ := fun hMem => by
        by_cases hO : (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).succ⟩ : MultiArmLeg r armLen) ∈ O
        · exfalso; rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
          have hv := congrArg (fun p : MultiArmLeg r armLen => p.2.val) ha'; simp at hv; omega
        · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; exact congrArg (g a).1 (Fin.ext (by simp; omega))
      have hArg2 : ∀ (hMem : (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∉ O →
          (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ IntW),
          (if hO : (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ O
            then x ⟨_, hO⟩ else eW.symm ⟨xEnd, g⟩ ⟨_, hMem hO⟩) = (g a).1 k.castSucc := fun hMem => by
        by_cases hO : (⟨a, (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).castSucc⟩ : MultiArmLeg r armLen) ∈ O
        · simp only [hO, ↓reduceDIte]
          rcases Finset.mem_image.mp hO with ⟨a', _, ha'⟩; cases congrArg Sigma.fst ha'
          have hqEq : q a = (⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ : Fin (armLen a)).castSucc :=
            eq_of_heq (Sigma.mk.inj ha').2
          have hk0 : k.castSucc = 0 := Fin.ext (by
            have := congrArg Fin.val hqEq; simp only [Fin.val_castSucc, Fin.val_zero] at this ⊢; omega)
          rw [hk0, (g a).2.1]; dsimp only [xIn]
          exact legAssign_arm_congr x _ _ hqEq.symm
        · simp only [hO, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; exact congrArg (g a).1 (Fin.ext (by simp))
      exact congrArg₂ (fun u v => uniformSiteMat T a ⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩ u v) (hArg1 _) (hArg2 _)
  rw [Finset.sum_congr rfl fun g _ => hFactor g, ← Finset.mul_sum]
  congr 1
  rw [(Fintype.prod_sum (fun a (g : PathT a (xEnd a)) =>
    ∏ k : Fin (d a), uniformSiteMat T a ⟨(q a).val + k.val, by have := k.isLt; dsimp [d] at this; omega⟩
      (g.1 k.succ) (g.1 k.castSucc))).symm]
  refine Finset.prod_congr rfl fun a _ => ?_
  exact (uniformArmSegGo_eq_pathSum T a (q a).val (d a) (by dsimp [d]; have := (q a).isLt; omega) (xEnd a) (xIn a)).trans
    (congrFun (congrFun (uniformArmSegGo_congr T a rfl (by simp [d]) _ _) (xEnd a)) (xIn a))

/-- Exact full contraction for a uniform-arm tensor network on `multiArmThetaInc`. -/
lemma evalFullTNK_uniform {K : Type} [Field K] {r : ℕ} {armLen : Fin r → ℕ}
    {D : Fin r → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T : ∀ e : MultiArmSite r armLen, HNTensorK K (fun l => D l.1) (multiArmThetaInc r armLen e))
    (x : LegAssign (fun l => D l.1) ∅) :
    evalFullTNK (multiArmThetaInc r armLen) T ∅ x =
      dotProduct (uniformSnkVec T)
        (multiRectKron (fun a => uniformArmSeg T a 0 (Fin.last (armLen a)) (fin_zero_val_le _)) (uniformSrcVec T)) := by
  classical
  let AllW := (Finset.univ : Finset (MultiArmSite r armLen)).biUnion (multiArmThetaInc r armLen) \ ∅
  have hMemAll : ∀ l : MultiArmLeg r armLen, l ∈ AllW := fun ⟨a, t⟩ => by
    dsimp only [AllW]; rw [Finset.sdiff_empty]
    by_cases ht0 : t.val = 0
    · exact Finset.mem_biUnion.mpr ⟨.src, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
        Sigma.ext rfl (heq_of_eq (Fin.ext ht0.symm))⟩⟩
    · refine Finset.mem_biUnion.mpr ⟨.site a ⟨t.val - 1, by have := t.isLt; omega⟩, Finset.mem_univ _, ?_⟩
      simp only [multiArmThetaInc, Finset.mem_insert, Finset.mem_singleton]
      right; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp; omega)))
  let PathT (a : Fin r) (x0 xEnd : D a) :=
    { g : Fin (armLen a + 1) → D a // g 0 = x0 ∧ g (Fin.last (armLen a)) = xEnd }
  let eW : LegAssign (fun l => D l.1) AllW ≃
      Σ p : (∀ a, D a) × (∀ a, D a), ∀ a, PathT a (p.1 a) (p.2 a) :=
    { toFun := fun w =>
        ⟨(fun a => w ⟨⟨a, 0⟩, hMemAll _⟩, fun a => w ⟨⟨a, Fin.last (armLen a)⟩, hMemAll _⟩),
         fun a => ⟨fun t => w ⟨⟨a, t⟩, hMemAll _⟩, rfl, rfl⟩⟩
      invFun := fun ⟨_, g⟩ l => (g l.1.1).1 l.1.2
      left_inv := fun _ => funext fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨x0, xEnd⟩, g⟩ => by
        have hP : (fun a => (g a).1 0, fun a => (g a).1 (Fin.last (armLen a))) = (x0, xEnd) :=
          Prod.ext (funext fun a => (g a).2.1) (funext fun a => (g a).2.2)
        refine Sigma.ext hP ?_
        have hAux : ∀ (q : (∀ a, D a) × (∀ a, D a)) (hq : q = (x0, xEnd))
            (f : ∀ a, PathT a (q.1 a) (q.2 a)),
            (∀ a t, (f a).1 t = (g a).1 t) → HEq f g := by
          rintro _ rfl f hf; exact heq_of_eq (funext fun a => Subtype.ext (funext (hf a)))
        exact hAux _ hP _ fun _ _ => rfl }
  let eSite : ↥(Finset.univ : Finset (MultiArmSite r armLen)) ≃
      (Bool ⊕ Σ a : Fin r, Fin (armLen a)) :=
    { toFun := fun ⟨e, _⟩ => match e with
        | .src => Sum.inl false
        | .snk => Sum.inl true
        | .site a k => Sum.inr ⟨a, k⟩
      invFun := fun s => match s with
        | Sum.inl false => ⟨.src, Finset.mem_univ _⟩
        | Sum.inl true => ⟨.snk, Finset.mem_univ _⟩
        | Sum.inr ⟨a, k⟩ => ⟨.site a k, Finset.mem_univ _⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext <| by cases e <;> rfl
      right_inv := fun s => match s with
        | Sum.inl false => rfl
        | Sum.inl true => rfl
        | Sum.inr ⟨_, _⟩ => rfl }
  unfold evalFullTNK evalSubTNK dotProduct multiRectKron uniformArmSeg
  rw [← Equiv.sum_comp eW.symm, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xEnd _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  have hFactor : ∀ g : (∀ a, PathT a (x0 a) (xEnd a)),
      (∏ e : ↥(Finset.univ : Finset (MultiArmSite r armLen)), T e.1 fun l =>
        if hO : l.1 ∈ (∅ : Finset _) then x ⟨l.1, hO⟩
        else (eW.symm ⟨(x0, xEnd), g⟩) ⟨l.1, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.1, e.2, l.2⟩, hO⟩⟩) =
      uniformSnkVec T xEnd * (uniformSrcVec T x0 *
        ∏ a : Fin r, ∏ k : Fin (armLen a), uniformSiteMat T a k ((g a).1 k.succ) ((g a).1 k.castSucc)) := fun g => by
    rw [← Equiv.prod_comp eSite.symm, Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_sigma, mul_assoc]
    congr 1
    · change T .snk _ = uniformSnkVec T xEnd
      refine (uniformSnkVec_eq_apply T _).trans ?_
      congr 1; funext a
      simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; exact (g a).2.2
    · congr 1
      · change T .src _ = uniformSrcVec T x0
        refine (uniformSrcVec_eq_apply T _).trans ?_
        congr 1; funext a
        simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]; exact (g a).2.1
      · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun k _ => ?_
        change T (.site a k) _ = _
        refine (uniformSiteMat_eq_apply T a k _).trans ?_
        simp only [Finset.notMem_empty, ↓reduceDIte, eW, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_congr rfl fun g _ => hFactor g, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSwap : (∑ g : (∀ a, PathT a (x0 a) (xEnd a)),
      ∏ a : Fin r, ∏ k : Fin (armLen a), uniformSiteMat T a k ((g a).1 k.succ) ((g a).1 k.castSucc)) =
      ∏ a : Fin r, ∑ g : PathT a (x0 a) (xEnd a),
        ∏ k : Fin (armLen a), uniformSiteMat T a k (g.1 k.succ) (g.1 k.castSucc) :=
    (Fintype.prod_sum (fun a (g : PathT a (x0 a) (xEnd a)) =>
      ∏ k : Fin (armLen a), uniformSiteMat T a k (g.1 k.succ) (g.1 k.castSucc))).symm
  have hProd : (∏ a : Fin r, ∑ g : PathT a (x0 a) (xEnd a),
      ∏ k : Fin (armLen a), uniformSiteMat T a k (g.1 k.succ) (g.1 k.castSucc)) =
      ∏ a : Fin r, uniformArmSegGo T a (0 : Fin (armLen a + 1)).val
        ((Fin.last (armLen a)).val - (0 : Fin (armLen a + 1)).val) (by simp) (xEnd a) (x0 a) :=
    Finset.prod_congr rfl fun a _ => by
      have hZ : (∑ g : PathT a (x0 a) (xEnd a),
          ∏ k : Fin (armLen a), uniformSiteMat T a k (g.1 k.succ) (g.1 k.castSucc)) =
          ∑ g : PathT a (x0 a) (xEnd a),
          ∏ k : Fin (armLen a), uniformSiteMat T a ⟨0 + k.val, by omega⟩ (g.1 k.succ) (g.1 k.castSucc) :=
        Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun k _ => by
          have hk : k = ⟨0 + k.val, by omega⟩ := Fin.ext (Nat.zero_add k.val).symm
          rw [← hk]
      have hCg : uniformArmSegGo T a 0 (armLen a) (by omega) =
          uniformArmSegGo T a (0 : Fin (armLen a + 1)).val
            ((Fin.last (armLen a)).val - (0 : Fin (armLen a + 1)).val) (by simp) :=
        uniformArmSegGo_congr T a rfl (by simp) _ _
      exact hZ.trans ((uniformArmSegGo_eq_pathSum T a 0 (armLen a) (by omega) (xEnd a) (x0 a)).trans
        (congrFun (congrFun hCg (xEnd a)) (x0 a)))
  rw [hSwap, hProd]; ring

/-- Matrix-gauge tensor network on `multiArmThetaInc 3 armLen` determined by invertible position
gauges `g a k : Matrix.GeneralLinearGroup (D a) K` and hub tensors `L, R`. -/
def mkMatGaugeTN {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {D : Fin 3 → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (g : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K)
    (L R : (∀ a : Fin 3, D a) → K) :
    ∀ e : MultiArmSite 3 armLen,
      HNTensorK K (fun l : MultiArmLeg 3 armLen => D l.1) (multiArmThetaInc 3 armLen e)
  | .src => fun x =>
      multiRectKron (fun a => (g a 0).1) L (fun a => x ⟨⟨a, 0⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  | .snk => fun x =>
      multiRectKronR R (fun a => (g a (Fin.last (armLen a)))⁻¹.1)
        (fun a => x ⟨⟨a, Fin.last (armLen a)⟩, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  | .site a k => fun x =>
      ((g a k.succ).1 * (g a k.castSucc)⁻¹.1)
        (x ⟨⟨a, k.succ⟩, by simp [multiArmThetaInc]⟩)
        (x ⟨⟨a, k.castSucc⟩, by simp [multiArmThetaInc]⟩)

lemma uniformSiteMat_mkMatGaugeTN {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {D : Fin 3 → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (g : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K)
    (L R : (∀ a : Fin 3, D a) → K) (a : Fin 3) (k : Fin (armLen a)) :
    uniformSiteMat (mkMatGaugeTN g L R) a k = (g a k.succ).1 * (g a k.castSucc)⁻¹.1 := by
  ext xOut xIn
  unfold uniformSiteMat mkMatGaugeTN
  have hNe : (⟨a, k.castSucc⟩ : MultiArmLeg 3 armLen) ≠ ⟨a, k.succ⟩ := fun h => by
    have := congrArg (fun p : MultiArmLeg 3 armLen => p.2.val) h; simp at this
  simp [hNe]

lemma uniformArmSeg_mkMatGaugeTN {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {D : Fin 3 → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (g : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K)
    (L R : (∀ a : Fin 3, D a) → K) (a : Fin 3) {i j : Fin (armLen a + 1)} (hij : i.val ≤ j.val) :
    uniformArmSeg (mkMatGaugeTN g L R) a i j hij = (g a j).1 * (g a i)⁻¹.1 := by
  suffices ∀ (d : ℕ) (hd : i.val + d ≤ armLen a),
      uniformArmSegGo (mkMatGaugeTN g L R) a i.val d hd =
        (g a ⟨i.val + d, by omega⟩).1 * (g a i)⁻¹.1 by
    have hEq : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin (armLen a + 1)) = j :=
      Fin.ext (by dsimp; omega)
    simpa [uniformArmSeg, hEq] using this (j.val - i.val) (by have := j.isLt; omega)
  intro d; induction d with
  | zero =>
    intro _; simp [uniformArmSegGo]
  | succ d ih =>
    intro hd
    dsimp only [uniformArmSegGo]
    rw [uniformSiteMat_mkMatGaugeTN, ih (by omega), Matrix.mul_assoc, ← Matrix.mul_assoc ((g a _ )⁻¹.1)]
    have h1 : (⟨i.val + d, by omega⟩ : Fin (armLen a)).castSucc = ⟨i.val + d, by omega⟩ := Fin.ext rfl
    have h2 : (⟨i.val + d, by omega⟩ : Fin (armLen a)).succ = ⟨i.val + (d + 1), by omega⟩ := Fin.ext (by simp; omega)
    rw [h1, h2, show (g a ⟨i.val + d, by omega⟩)⁻¹.1 * (g a ⟨i.val + d, by omega⟩).1 = 1 from Units.inv_mul _,
      Matrix.one_mul]

lemma uniformSrcVec_mkMatGaugeTN {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {D : Fin 3 → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (g : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K)
    (L R : (∀ a : Fin 3, D a) → K) :
    uniformSrcVec (mkMatGaugeTN g L R) = multiRectKron (fun a => (g a 0).1) L := by
  funext x; rfl

lemma uniformSnkVec_mkMatGaugeTN {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {D : Fin 3 → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (g : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K)
    (L R : (∀ a : Fin 3, D a) → K) :
    uniformSnkVec (mkMatGaugeTN g L R) = multiRectKronR R (fun a => (g a (Fin.last (armLen a)))⁻¹.1) := by
  funext x; rfl

private lemma multiRectKron_comp' {K : Type} [CommSemiring K] {r : ℕ} {α β γ : Fin r → Type}
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)]
    (N : ∀ a, Matrix (γ a) (β a) K) (M : ∀ a, Matrix (β a) (α a) K) (v : (∀ a, α a) → K) :
    multiRectKron (fun a => N a * M a) v = multiRectKron N (multiRectKron M v) := by
  funext i; unfold multiRectKron
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib]; ring

private lemma multiRectKron_one {K : Type} [CommSemiring K] {r : ℕ} {α : Fin r → Type}
    [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)] (v : (∀ a, α a) → K) :
    multiRectKron (fun a => (1 : Matrix (α a) (α a) K)) v = v := by
  funext i; unfold multiRectKron
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne
    have ⟨a, ha⟩ : ∃ a, i a ≠ j a := by by_contra h; push Not at h; exact hne (funext fun a => (h a).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), zero_mul]
  · intro h'; exact absurd (Finset.mem_univ i) h'

private lemma multiRectKronR_comp' {K : Type} [CommSemiring K] {r : ℕ} {α β γ : Fin r → Type}
    [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    (y : (∀ a, γ a) → K) (N : ∀ a, Matrix (γ a) (β a) K) (M : ∀ a, Matrix (β a) (α a) K) :
    multiRectKronR y (fun a => N a * M a) = multiRectKronR (multiRectKronR y N) M := by
  funext j; unfold multiRectKronR
  simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.prod_mul_distrib]; ring

private lemma multiRectKronR_one {K : Type} [CommSemiring K] {r : ℕ} {α : Fin r → Type}
    [∀ a, Fintype (α a)] [∀ a, DecidableEq (α a)] (y : (∀ a, α a) → K) :
    multiRectKronR y (fun a => (1 : Matrix (α a) (α a) K)) = y := by
  funext j; unfold multiRectKronR
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    have ⟨a, ha⟩ : ∃ a, i a ≠ j a := by by_contra h; push Not at h; exact hne (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), mul_zero]
  · intro h'; exact absurd (Finset.mem_univ j) h'

private lemma dotProduct_multiRectKronR' {K : Type} [CommSemiring K] {r : ℕ} {α β : Fin r → Type}
    [∀ a, Fintype (α a)] [∀ a, Fintype (β a)]
    (y : (∀ a, β a) → K) (M : ∀ a, Matrix (β a) (α a) K) (v : (∀ a, α a) → K) :
    dotProduct (multiRectKronR y M) v = dotProduct y (multiRectKron M v) := by
  simp only [dotProduct, multiRectKronR, multiRectKron, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Invertible-interior uniform-arm separating `K`-twin of width `≤ d` on `multiArmThetaInc 3 armLen`. -/
def InvTwinLE (K : Type) [Field K] {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (d : ℕ) : Prop :=
  ∃ (D : Fin 3 → Type) (_ : ∀ a, Fintype (D a)) (_ : ∀ a, DecidableEq (D a)),
    (∀ a, Fintype.card (D a) ≤ d) ∧
    ∃ (T₀ T₁ : ∀ e : MultiArmSite 3 armLen,
        HNTensorK K (fun l : MultiArmLeg 3 armLen => D l.1) (multiArmThetaInc 3 armLen e)),
      (∀ a k, IsUnit (uniformSiteMat T₀ a k) ∧ IsUnit (uniformSiteMat T₁ a k)) ∧
      (∀ A ∈ P.toPremSet,
        evalSubTNK (multiArmThetaInc 3 armLen) T₀ A (boundaryLegs (multiArmThetaInc 3 armLen) A) =
        evalSubTNK (multiArmThetaInc 3 armLen) T₁ A (boundaryLegs (multiArmThetaInc 3 armLen) A)) ∧
      evalFullTNK (multiArmThetaInc 3 armLen) T₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 armLen) T₁ ∅

lemma InvTwinLE.toTwinLE {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {P : MultiArmThetaProblem 3 armLen} {d : ℕ} (h : InvTwinLE K P d) :
    TwinLE K (multiArmThetaInc 3 armLen) P.toPremSet d := by
  rcases h with ⟨D, hF, hD, hCard, T₀, T₁, _, hAgree, hSep⟩
  exact ⟨fun l => D l.1, fun l => hF l.1, fun l => hD l.1, fun l => hCard l.1, T₀, T₁, hAgree, hSep⟩

lemma InvTwinLE.mono {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {P : MultiArmThetaProblem 3 armLen} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : InvTwinLE K P d₁) :
    InvTwinLE K P d₂ := by
  rcases h with ⟨D, hF, hD, hCard, T₀, T₁, hInv, hAgree, hSep⟩
  exact ⟨D, hF, hD, fun a => le_trans (hCard a) hle, T₀, T₁, hInv, hAgree, hSep⟩

/-- Invertible separate-hub entailment on `P : MultiArmThetaProblem 3 armLen` over field `K`. -/
def ThreeArmInvEntails (K : Type) [Field K] {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) : Prop :=
  ∀ (D : Fin 3 → Type) [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (T₀ T₁ : ∀ e : MultiArmSite 3 armLen,
      HNTensorK K (fun l : MultiArmLeg 3 armLen => D l.1) (multiArmThetaInc 3 armLen e)),
    (∀ a k, IsUnit (uniformSiteMat T₀ a k) ∧ IsUnit (uniformSiteMat T₁ a k)) →
    (∀ A ∈ P.toPremSet,
      evalSubTNK (multiArmThetaInc 3 armLen) T₀ A (boundaryLegs (multiArmThetaInc 3 armLen) A) =
      evalSubTNK (multiArmThetaInc 3 armLen) T₁ A (boundaryLegs (multiArmThetaInc 3 armLen) A)) →
    evalFullTNK (multiArmThetaInc 3 armLen) T₀ ∅ = evalFullTNK (multiArmThetaInc 3 armLen) T₁ ∅

lemma InvTwinLE.not_invEntails {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {P : MultiArmThetaProblem 3 armLen} {d : ℕ} (h : InvTwinLE K P d) :
    ¬ ThreeArmInvEntails K P := by
  rcases h with ⟨D, _, _, _, T₀, T₁, hInv, hAgree, hSep⟩
  intro hEnt; exact hSep (hEnt D T₀ T₁ hInv hAgree)

/-- Build an `InvTwinLE K P d` from equivariant matrix representations `ρ_a : G_a →* GL(D_a, K)`. -/
theorem matRepTwin_of_equivariant {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {G D : Fin 3 → Type} [∀ a, Group (G a)] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    {d : ℕ} (hCard : ∀ a, Fintype.card (D a) ≤ d)
    (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a) (hInt : RespectsIntervals P h)
    (ρ : ∀ a : Fin 3, G a →* Matrix.GeneralLinearGroup (D a) K)
    (L₀ L₁ R₀ R₁ : (∀ a : Fin 3, D a) → K)
    (hSrc : ∀ s ∈ P.srcPrems, multiRectKron (fun a => (ρ a (h a (s a))).1) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, multiRectKronR R₁ (fun a => (ρ a (h a (t a)))⁻¹.1) = R₀)
    (hSep : dotProduct R₀ L₀ ≠ dotProduct R₁ L₁) :
    InvTwinLE K P d := by
  let g₁ : ∀ a, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K := fun a k => ρ a (h a k)
  let T₀ := mkMatGaugeTN (K := K) (armLen := armLen) (D := D) (fun _ _ => 1) L₀ R₀
  let T₁ := mkMatGaugeTN (K := K) (armLen := armLen) (D := D) g₁ L₁ R₁
  refine ⟨D, inferInstance, inferInstance, hCard, T₀, T₁, ?_, ?_, ?_⟩
  · intro a k
    rw [uniformSiteMat_mkMatGaugeTN, uniformSiteMat_mkMatGaugeTN]
    exact ⟨by simp, ((g₁ a k.succ) * (g₁ a k.castSucc)⁻¹).isUnit⟩
  · intro A hA
    simp only [MultiArmThetaProblem.toPremSet, Finset.mem_union, Finset.mem_image] at hA
    rcases hA with (⟨iv, hiv, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨t, ht, rfl⟩
    · rw [boundaryLegs_multiIntervalScope' iv.1 (P.intervals_lt iv hiv)]; funext x
      rw [evalSubTNK_uniform_interval _ iv.1 (P.intervals_lt iv hiv),
        evalSubTNK_uniform_interval _ iv.1 (P.intervals_lt iv hiv),
        uniformArmSeg_mkMatGaugeTN, uniformArmSeg_mkMatGaugeTN]
      simp [g₁, hInt iv hiv]
    · rw [boundaryLegs_multiSrcScope' s]; funext x
      rw [evalSubTNK_uniform_src, evalSubTNK_uniform_src]
      dsimp only [T₀, T₁]
      rw [uniformSrcVec_mkMatGaugeTN, uniformSrcVec_mkMatGaugeTN]
      simp_rw [uniformArmSeg_mkMatGaugeTN, ← multiRectKron_comp']
      have h0 : (fun a => ((1 : Matrix.GeneralLinearGroup (D a) K).1 * (1 : Matrix.GeneralLinearGroup (D a) K)⁻¹.1) *
          (1 : Matrix.GeneralLinearGroup (D a) K).1) = fun a => (1 : Matrix (D a) (D a) K) := by
        funext a; simp
      have h1 : (fun a => ((g₁ a (s a)).1 * (g₁ a 0)⁻¹.1) * (g₁ a 0).1) = fun a => (g₁ a (s a)).1 := by
        funext a; rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
      rw [h0, h1, multiRectKron_one, hSrc s hs]
    · rw [boundaryLegs_multiSnkScope' t]; funext x
      rw [evalSubTNK_uniform_snk, evalSubTNK_uniform_snk]
      dsimp only [T₀, T₁]
      rw [uniformSnkVec_mkMatGaugeTN, uniformSnkVec_mkMatGaugeTN]
      simp_rw [uniformArmSeg_mkMatGaugeTN, ← multiRectKronR_comp']
      have h0 : (fun a => (1 : Matrix.GeneralLinearGroup (D a) K)⁻¹.1 *
          ((1 : Matrix.GeneralLinearGroup (D a) K).1 * (1 : Matrix.GeneralLinearGroup (D a) K)⁻¹.1)) =
          fun a => (1 : Matrix (D a) (D a) K) := by funext a; simp
      have h1 : (fun a => (g₁ a (Fin.last (armLen a)))⁻¹.1 *
          ((g₁ a (Fin.last (armLen a))).1 * (g₁ a (t a))⁻¹.1)) = fun a => (g₁ a (t a))⁻¹.1 := by
        funext a; rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
      rw [h0, h1, multiRectKronR_one, hSnk t ht]
  · intro hEq
    have h0 := congrFun hEq (fun l => False.elim (Finset.notMem_empty l.1 l.2))
    rw [evalFullTNK_uniform, evalFullTNK_uniform] at h0
    dsimp only [T₀, T₁] at h0
    rw [uniformSrcVec_mkMatGaugeTN, uniformSrcVec_mkMatGaugeTN,
      uniformSnkVec_mkMatGaugeTN, uniformSnkVec_mkMatGaugeTN] at h0
    simp_rw [uniformArmSeg_mkMatGaugeTN, ← multiRectKron_comp', dotProduct_multiRectKronR', ← multiRectKron_comp'] at h0
    have hL0 : (fun a => (1 : Matrix.GeneralLinearGroup (D a) K)⁻¹.1 *
        (((1 : Matrix.GeneralLinearGroup (D a) K).1 * (1 : Matrix.GeneralLinearGroup (D a) K)⁻¹.1) *
          (1 : Matrix.GeneralLinearGroup (D a) K).1)) = fun a => (1 : Matrix (D a) (D a) K) := by
      funext a; simp
    have hL1 : (fun a => (g₁ a (Fin.last (armLen a)))⁻¹.1 *
        (((g₁ a (Fin.last (armLen a))).1 * (g₁ a 0)⁻¹.1) * (g₁ a 0).1)) =
        fun a => (1 : Matrix (D a) (D a) K) := by
      funext a; rw [Matrix.mul_assoc ((g₁ a _).1), Units.inv_mul, Matrix.mul_one, Units.inv_mul]
    rw [hL0, hL1, multiRectKron_one, multiRectKron_one] at h0
    exact hSep h0

/-- **Invertible Normal Form:** Any invertible-interior uniform-arm separating twin on
`multiArmThetaInc 3 armLen` yields position gauges `h a k ∈ GL(D a, K)` respecting intervals
with disjoint left and right cut cosets. -/
theorem invMultiArmTwin_implies_cosets_disjoint {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    {D : Fin 3 → Type} [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (P : MultiArmThetaProblem 3 armLen)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (T₀ T₁ : ∀ e : MultiArmSite 3 armLen,
      HNTensorK K (fun l : MultiArmLeg 3 armLen => D l.1) (multiArmThetaInc 3 armLen e))
    (hInv : ∀ a k, IsUnit (uniformSiteMat T₀ a k) ∧ IsUnit (uniformSiteMat T₁ a k))
    (hAgree : ∀ A ∈ P.toPremSet,
      evalSubTNK (multiArmThetaInc 3 armLen) T₀ A (boundaryLegs (multiArmThetaInc 3 armLen) A) =
      evalSubTNK (multiArmThetaInc 3 armLen) T₁ A (boundaryLegs (multiArmThetaInc 3 armLen) A))
    (hSep : evalFullTNK (multiArmThetaInc 3 armLen) T₀ ∅ ≠ evalFullTNK (multiArmThetaInc 3 armLen) T₁ ∅) :
    ∃ h : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K,
      RespectsIntervals P h ∧
      Disjoint (leftCosetSet (cutElem h o) (srcSubgroup P h o))
        (leftCosetSet (cutElem h r) (snkSubgroup P h r)) := by
  have hSegUnit : ∀ (T : ∀ e : MultiArmSite 3 armLen,
      HNTensorK K (fun l => D l.1) (multiArmThetaInc 3 armLen e)),
      (∀ a k, IsUnit (uniformSiteMat T a k)) →
      ∀ (a : Fin 3) (d : ℕ) (hd : 0 + d ≤ armLen a), IsUnit (uniformArmSegGo T a 0 d hd) := by
    intro T hT a d
    induction d with
    | zero => intro _; exact isUnit_one
    | succ d ih => intro hd; exact (hT a ⟨0 + d, by omega⟩).mul (ih (by omega))
  let M₀ (a : Fin 3) (k : Fin (armLen a + 1)) : Matrix.GeneralLinearGroup (D a) K :=
    (hSegUnit T₀ (fun a k => (hInv a k).1) a k.val (by have := k.isLt; omega)).unit
  let M₁ (a : Fin 3) (k : Fin (armLen a + 1)) : Matrix.GeneralLinearGroup (D a) K :=
    (hSegUnit T₁ (fun a k => (hInv a k).2) a k.val (by have := k.isLt; omega)).unit
  have hM₀ : ∀ a k, (M₀ a k).1 = uniformArmSeg T₀ a 0 k (fin_zero_val_le _) := fun a k => by
    simp [M₀, uniformArmSeg]
  have hM₁ : ∀ a k, (M₁ a k).1 = uniformArmSeg T₁ a 0 k (fin_zero_val_le _) := fun a k => by
    simp [M₁, uniformArmSeg]
  let h : ∀ a : Fin 3, Fin (armLen a + 1) → Matrix.GeneralLinearGroup (D a) K :=
    fun a k => (M₀ a k)⁻¹ * M₁ a k
  have hInt : RespectsIntervals P h := by
    intro iv hiv
    have hEq := hAgree (multiIntervalScope iv.1 iv.2.1 iv.2.2)
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨iv, hiv, rfl⟩)))
    rw [boundaryLegs_multiIntervalScope' iv.1 (P.intervals_lt iv hiv)] at hEq
    have hMat : uniformArmSeg T₀ iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)) =
        uniformArmSeg T₁ iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)) := by
      ext y x
      have hne : (⟨iv.1, iv.2.2⟩ : MultiArmLeg 3 armLen) ≠ ⟨iv.1, iv.2.1⟩ := fun hE => by
        have := congrArg (fun p : MultiArmLeg 3 armLen => p.2.val) hE
        dsimp at this; have := P.intervals_lt iv hiv; omega
      let assign : LegAssign (fun l : MultiArmLeg 3 armLen => D l.1) {⟨iv.1, iv.2.1⟩, ⟨iv.1, iv.2.2⟩} := fun l =>
        if l.1 = ⟨iv.1, iv.2.2⟩ then cast (by
          have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with h1 | h2
          · exact congrArg (fun p : MultiArmLeg 3 armLen => D p.1) h1.symm
          · exact congrArg (fun p : MultiArmLeg 3 armLen => D p.1) h2.symm) y
        else cast (by
          have hl := l.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with h1 | h2
          · exact congrArg (fun p : MultiArmLeg 3 armLen => D p.1) h1.symm
          · exact congrArg (fun p : MultiArmLeg 3 armLen => D p.1) h2.symm) x
      have hc := congrFun hEq assign
      rw [evalSubTNK_uniform_interval _ iv.1 (P.intervals_lt iv hiv),
        evalSubTNK_uniform_interval _ iv.1 (P.intervals_lt iv hiv)] at hc
      simpa [assign, hne, hne.symm] using hc
    have hC0 : uniformArmSeg T₀ iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)) * (M₀ iv.1 iv.2.1).1 =
        (M₀ iv.1 iv.2.2).1 := by
      rw [hM₀, hM₀]; exact uniformArmSeg_comp T₀ iv.1 (fin_zero_val_le _) (le_of_lt (P.intervals_lt iv hiv))
    have hC1 : uniformArmSeg T₁ iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)) * (M₁ iv.1 iv.2.1).1 =
        (M₁ iv.1 iv.2.2).1 := by
      rw [hM₁, hM₁]; exact uniformArmSeg_comp T₁ iv.1 (fin_zero_val_le _) (le_of_lt (P.intervals_lt iv hiv))
    have hS0 : uniformArmSeg T₀ iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)) =
        (M₀ iv.1 iv.2.2).1 * (M₀ iv.1 iv.2.1)⁻¹.1 := by
      rw [← hC0, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have hS1 : uniformArmSeg T₁ iv.1 iv.2.1 iv.2.2 (le_of_lt (P.intervals_lt iv hiv)) =
        (M₁ iv.1 iv.2.2).1 * (M₁ iv.1 iv.2.1)⁻¹.1 := by
      rw [← hC1, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [hS0, hS1] at hMat
    have hU : M₀ iv.1 iv.2.2 * (M₀ iv.1 iv.2.1)⁻¹ = M₁ iv.1 iv.2.2 * (M₁ iv.1 iv.2.1)⁻¹ := Units.ext hMat
    dsimp only [h]
    calc (M₀ iv.1 iv.2.1)⁻¹ * M₁ iv.1 iv.2.1
        = (M₀ iv.1 iv.2.2)⁻¹ * (M₀ iv.1 iv.2.2 * (M₀ iv.1 iv.2.1)⁻¹) * M₁ iv.1 iv.2.1 := by group
      _ = (M₀ iv.1 iv.2.2)⁻¹ * (M₁ iv.1 iv.2.2 * (M₁ iv.1 iv.2.1)⁻¹) * M₁ iv.1 iv.2.1 := by rw [hU]
      _ = (M₀ iv.1 iv.2.2)⁻¹ * M₁ iv.1 iv.2.2 := by group
  -- Define the Kronecker group action `ρ : (∀ a, GL (D a) K) →* Perm ((∀ a, D a) → K)`
  let ρ : (∀ a : Fin 3, Matrix.GeneralLinearGroup (D a) K) →* Equiv.Perm ((∀ a : Fin 3, D a) → K) :=
    { toFun := fun g =>
        { toFun := multiRectKron (fun a => (g a).1)
          invFun := multiRectKron (fun a => (g a)⁻¹.1)
          left_inv := fun v => by rw [← multiRectKron_comp']; simp [multiRectKron_one]
          right_inv := fun v => by rw [← multiRectKron_comp']; simp [multiRectKron_one] }
      map_one' := Equiv.ext fun v => by simpa using multiRectKron_one v
      map_mul' := fun g₁ g₂ => Equiv.ext fun v => by
        change multiRectKron (fun a => (g₁ a).1 * (g₂ a).1) v = _
        exact multiRectKron_comp' _ _ v }
  let L₀ := uniformSrcVec T₀
  let L₁ := uniformSrcVec T₁
  let R₀Vec := multiRectKronR (uniformSnkVec T₀) (fun a => (M₀ a (Fin.last (armLen a))).1)
  let R₁Vec := multiRectKronR (uniformSnkVec T₁) (fun a => (M₁ a (Fin.last (armLen a))).1)
  have hSrcEq : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀ := fun s hs => by
    have hEq := hAgree (multiSrcScope s)
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)))
    rw [boundaryLegs_multiSrcScope' s] at hEq
    have hVec : multiRectKron (fun a => (M₀ a (s a)).1) L₀ = multiRectKron (fun a => (M₁ a (s a)).1) L₁ := by
      funext y
      let assign : LegAssign (fun l : MultiArmLeg 3 armLen => D l.1) (Finset.univ.image (fun a : Fin 3 => ⟨a, s a⟩)) := fun l => y l.1.1
      have hc := congrFun hEq assign
      rw [evalSubTNK_uniform_src, evalSubTNK_uniform_src] at hc
      simpa [hM₀, hM₁, L₀, L₁, assign] using hc
    change multiRectKron (fun a => (M₀ a (s a))⁻¹.1 * (M₁ a (s a)).1) L₁ = L₀
    rw [multiRectKron_comp', ← hVec, ← multiRectKron_comp']
    simp [multiRectKron_one]
  have hSnkEq : ∀ t ∈ P.snkPrems, ∀ w : (∀ a, D a) → K,
      dotProduct R₀Vec (ρ (cutElem h t) w) = dotProduct R₁Vec w := fun t ht w => by
    have hEq := hAgree (multiSnkScope t)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩))
    rw [boundaryLegs_multiSnkScope' t] at hEq
    have hVec : multiRectKronR (uniformSnkVec T₀)
          (fun a => uniformArmSeg T₀ a (t a) (Fin.last (armLen a)) (by have := (t a).isLt; simp; omega)) =
        multiRectKronR (uniformSnkVec T₁)
          (fun a => uniformArmSeg T₁ a (t a) (Fin.last (armLen a)) (by have := (t a).isLt; simp; omega)) := by
      funext y
      let assign : LegAssign (fun l : MultiArmLeg 3 armLen => D l.1) (Finset.univ.image (fun a : Fin 3 => ⟨a, t a⟩)) := fun l => y l.1.1
      have hc := congrFun hEq assign
      rw [evalSubTNK_uniform_snk, evalSubTNK_uniform_snk] at hc
      exact hc
    have hSeg0 : ∀ a, uniformArmSeg T₀ a (t a) (Fin.last (armLen a)) (by have := (t a).isLt; simp; omega) =
        (M₀ a (Fin.last (armLen a))).1 * (M₀ a (t a))⁻¹.1 := fun a => by
      have hc := uniformArmSeg_comp T₀ a (i := 0) (fin_zero_val_le (t a)) (by have := (t a).isLt; simp; omega : (t a).val ≤ (Fin.last (armLen a)).val)
      rw [← hM₀, ← hM₀] at hc
      rw [← hc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    have hSeg1 : ∀ a, uniformArmSeg T₁ a (t a) (Fin.last (armLen a)) (by have := (t a).isLt; simp; omega) =
        (M₁ a (Fin.last (armLen a))).1 * (M₁ a (t a))⁻¹.1 := fun a => by
      have hc := uniformArmSeg_comp T₁ a (i := 0) (fin_zero_val_le (t a)) (by have := (t a).isLt; simp; omega : (t a).val ≤ (Fin.last (armLen a)).val)
      rw [← hM₁, ← hM₁] at hc
      rw [← hc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    simp_rw [hSeg0, hSeg1, multiRectKronR_comp'] at hVec
    change multiRectKronR R₀Vec (fun a => (M₀ a (t a))⁻¹.1) = multiRectKronR R₁Vec (fun a => (M₁ a (t a))⁻¹.1) at hVec
    change dotProduct R₀Vec (multiRectKron (fun a => (cutElem h t a).1) w) = dotProduct R₁Vec w
    rw [← dotProduct_multiRectKronR']
    change dotProduct (multiRectKronR R₀Vec (fun a => (M₀ a (t a))⁻¹.1 * (M₁ a (t a)).1)) w = dotProduct R₁Vec w
    rw [multiRectKronR_comp', hVec, ← multiRectKronR_comp']
    simp [multiRectKronR_one]
  have hDotSep : dotProduct R₀Vec L₀ ≠ dotProduct R₁Vec L₁ := by
    intro hEq; apply hSep; funext x
    rw [evalFullTNK_uniform, evalFullTNK_uniform]
    simp_rw [← hM₀, ← hM₁, ← dotProduct_multiRectKronR']
    exact hEq
  exact ⟨h, hInt, threeArm_inv_sep_implies_cosets_disjoint P h o r ho hr ρ L₀ L₁
    (dotProduct R₀Vec) (dotProduct R₁Vec) hSrcEq hSnkEq hDotSep⟩

end UniformArmContraction

/-! ==========================================================================
## Part 2 — Fourier-Block Width-2 Collapse & Two-Side Replacement Lemma
========================================================================== -/

section FourierBlockCollapse

/-- In an algebraically closed field `K`, every unit has an `m`-th root for `m > 0`. -/
private lemma exists_pow_eq_units {K : Type*} [Field K] [IsAlgClosed K]
    (c : Kˣ) {m : ℕ} (hm : 0 < m) : ∃ ζ : Kˣ, ζ ^ m = c := by
  let p : Polynomial K := Polynomial.X ^ m - Polynomial.C (c : K)
  have hpNat : p.natDegree = m := by
    dsimp only [p]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C]; exact hm
  have hpDeg : p.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root p hpDeg with ⟨ζ, hζ⟩
  have hPow : ζ ^ m = (c : K) := by
    have hEv : Polynomial.eval ζ p = 0 := hζ
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hEv
    exact sub_eq_zero.mp hEv
  have hζNe : ζ ≠ 0 := fun h0 => c.ne_zero (by rw [← hPow, h0, zero_pow (by omega)])
  exact ⟨Units.mk0 ζ hζNe, Units.ext (by simpa using hPow)⟩

/-- In an algebraically closed characteristic-0 field `K`, every `m ≥ 2` admits a nontrivial
`m`-th root of unity `ζ ∈ Kˣ`. -/
private lemma exists_nontrivial_root_of_unity {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {m : ℕ} (hm : 2 ≤ m) : ∃ ζ : Kˣ, ζ ^ m = 1 ∧ ζ ≠ 1 := by
  let f : Polynomial K := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hfNat : f.natDegree = m - 1 := by
    have hSplit : f = (∑ j ∈ Finset.range (m - 1), Polynomial.X ^ j) + Polynomial.X ^ (m - 1) := by
      dsimp only [f]; conv_lhs => rw [show m = (m - 1) + 1 by omega]
      exact Finset.sum_range_succ _ _
    rw [hSplit, Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X_pow]
    apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
    rw [Finset.fold_max_lt]
    exact ⟨by omega, fun j hj => by
      dsimp only [Function.comp_apply]; rw [Polynomial.natDegree_X_pow]; exact Finset.mem_range.mp hj⟩
  have hfDeg : f.degree ≠ 0 := fun h0 => by
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0); omega
  rcases IsAlgClosed.exists_root f hfDeg with ⟨ζ, hζ⟩
  have hSum0 : (∑ j ∈ Finset.range m, ζ ^ j) = 0 := by
    have hEv : (Polynomial.evalRingHom ζ) f = 0 := hζ
    dsimp only [f] at hEv; rw [map_sum] at hEv
    simpa [Polynomial.coe_evalRingHom] using hEv
  have hPow1 : ζ ^ m = 1 := by
    have hGeom : (ζ - 1) * (∑ j ∈ Finset.range m, ζ ^ j) = ζ ^ m - 1 := by
      simpa [mul_comm] using geom_sum_mul ζ m
    rw [hSum0, mul_zero] at hGeom; exact sub_eq_zero.mp hGeom.symm
  have hζNe0 : ζ ≠ 0 := fun h0 => one_ne_zero (by rw [← hPow1, h0, zero_pow (by omega)])
  have hζNe1 : ζ ≠ 1 := fun h1 => by
    rw [h1] at hSum0
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hSum0
    exact Nat.cast_ne_zero.mpr (by omega) hSum0
  exact ⟨Units.mk0 ζ hζNe0, Units.ext (by simpa using hPow1), fun hEq => hζNe1 (congrArg Units.val hEq)⟩

private lemma exists_fin_zpowers_char_ne_one {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] {d : G} (hd : d ≠ 1) :
    ∃ χ : Subgroup.zpowers d →* Kˣ, χ ⟨d, Subgroup.mem_zpowers d⟩ ≠ 1 := by
  classical
  have hTor : ∃ n : ℕ, 0 < n ∧ d ^ n = 1 := ⟨Fintype.card G, Fintype.card_pos, pow_card_eq_one⟩
  let m := Nat.find hTor
  have hmPos : 0 < m := (Nat.find_spec hTor).1
  have hmPow : d ^ m = 1 := (Nat.find_spec hTor).2
  have hmGe2 : 2 ≤ m := by
    by_contra hlt; have hm1 : m = 1 := by omega
    rw [hm1, pow_one] at hmPow; exact hd hmPow
  rcases exists_nontrivial_root_of_unity (K := K) hmGe2 with ⟨ζ, hζPow, hζNe1⟩
  have hWD : ∀ {k₁ k₂ : ℤ}, d ^ k₁ = d ^ k₂ → ζ ^ k₁ = ζ ^ k₂ := fun {k₁ k₂} hEq => by
    have hDiff : d ^ (k₁ - k₂) = 1 := by rw [zpow_sub, hEq, mul_inv_cancel]
    let r : ℤ := (k₁ - k₂) % (m : ℤ); let q : ℤ := (k₁ - k₂) / (m : ℤ)
    have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrPow : d ^ r = 1 := by
      have : d ^ r = d ^ (k₁ - k₂) * ((d ^ m) ^ q)⁻¹ := by
        rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((d ^ m) ^ q), mul_inv_cancel_right]
      rw [this, hDiff, hmPow, one_zpow, inv_one, mul_one]
    have hrZero : r = 0 := by
      by_contra hrNe
      exact Nat.find_min hTor (show r.toNat < m by omega)
        ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrPow⟩
    have hζDiff : ζ ^ (k₁ - k₂) = 1 := by
      rw [hDiv, hrZero, add_zero, zpow_mul, zpow_natCast, hζPow, one_zpow]
    exact mul_inv_eq_one.mp (by rwa [← zpow_sub])
  have hRep : ∀ x : Subgroup.zpowers d, ∃ k : ℤ, d ^ k = x.val := fun x => Subgroup.mem_zpowers_iff.mp x.2
  refine ⟨{ toFun := fun x => ζ ^ (hRep x).choose
            map_one' := by
              have h0 : d ^ (hRep 1).choose = d ^ (0 : ℤ) := by rw [zpow_zero]; exact (hRep 1).choose_spec
              rw [hWD h0, zpow_zero]
            map_mul' := fun x y => by
              have hEq : d ^ (hRep (x * y)).choose = d ^ ((hRep x).choose + (hRep y).choose) := by
                rw [zpow_add, (hRep (x * y)).choose_spec, (hRep x).choose_spec, (hRep y).choose_spec]; rfl
              rw [hWD hEq, zpow_add] }, ?_⟩
  have h1 : d ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose = d ^ (1 : ℤ) := by
    rw [zpow_one]; exact (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose_spec
  change ζ ^ (hRep ⟨d, Subgroup.mem_zpowers d⟩).choose ≠ 1
  rw [hWD h1, zpow_one]; exact hζNe1

private lemma finCommChar_extend_one {K G : Type*} [Field K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] (H : Subgroup G) (χ : H →* Kˣ) (a : G) :
    ∃ χ' : (H ⊔ Subgroup.zpowers a : Subgroup G) →* Kˣ,
      ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
  classical
  have hRel : ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H :=
    ⟨Fintype.card G, Fintype.card_pos, by rw [pow_card_eq_one]; exact H.one_mem⟩
  let m := Nat.find hRel
  have hmPos : 0 < m := (Nat.find_spec hRel).1
  have hmMem : a ^ m ∈ H := (Nat.find_spec hRel).2
  rcases exists_pow_eq_units (χ ⟨a ^ m, hmMem⟩) hmPos with ⟨ζ, hζPow⟩
  have hWD : ∀ {h₁ h₂ : H} {k₁ k₂ : ℤ},
      h₁.val * a ^ k₁ = h₂.val * a ^ k₂ → χ h₁ * ζ ^ k₁ = χ h₂ * ζ ^ k₂ := fun {h₁ h₂ k₁ k₂} hEq => by
    have hDiff : a ^ (k₁ - k₂) = h₁.val⁻¹ * h₂.val := by
      rw [zpow_sub, eq_inv_mul_iff_mul_eq, ← mul_assoc, hEq, mul_inv_cancel_right]
    have hDiffH : a ^ (k₁ - k₂) ∈ H := hDiff ▸ H.mul_mem (H.inv_mem h₁.2) h₂.2
    let r : ℤ := (k₁ - k₂) % (m : ℤ); let q : ℤ := (k₁ - k₂) / (m : ℤ)
    have hDiv : k₁ - k₂ = (m : ℤ) * q + r := (Int.mul_ediv_add_emod _ _).symm
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrLt : r < (m : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrMem : a ^ r ∈ H := by
      have : a ^ r = a ^ (k₁ - k₂) * ((a ^ m) ^ q)⁻¹ := by
        rw [hDiv, zpow_add, zpow_mul, zpow_natCast, mul_comm ((a ^ m) ^ q), mul_inv_cancel_right]
      rw [this]; exact H.mul_mem hDiffH (H.inv_mem (H.zpow_mem hmMem q))
    have hrZero : r = 0 := by
      by_contra hrNe
      exact Nat.find_min hRel (show r.toNat < m by omega)
        ⟨by omega, by rw [← zpow_natCast, Int.toNat_of_nonneg hr0]; exact hrMem⟩
    have hDq : k₁ - k₂ = (m : ℤ) * q := by rw [hDiv, hrZero, add_zero]
    have hH21 : h₁⁻¹ * h₂ = ⟨a ^ m, hmMem⟩ ^ q := Subtype.ext (by
      change h₁.val⁻¹ * h₂.val = (a ^ m) ^ q; rw [← hDiff, hDq, zpow_mul, zpow_natCast])
    have hKey : (χ h₁)⁻¹ * χ h₂ = ζ ^ k₁ * (ζ ^ k₂)⁻¹ := by
      rw [← map_inv, ← map_mul, hH21, map_zpow, ← hζPow, ← zpow_natCast, ← zpow_mul, ← hDq, zpow_sub]
    calc χ h₁ * ζ ^ k₁
        = χ h₁ * (ζ ^ k₁ * (ζ ^ k₂)⁻¹) * ζ ^ k₂ := by
            rw [mul_assoc (χ h₁), mul_assoc (ζ ^ k₁), inv_mul_cancel, mul_one]
      _ = χ h₁ * ((χ h₁)⁻¹ * χ h₂) * ζ ^ k₂ := by rw [← hKey]
      _ = χ h₂ * ζ ^ k₂ := by rw [mul_inv_cancel_left]
  have hRep : ∀ x : (H ⊔ Subgroup.zpowers a : Subgroup G), ∃ (h : H) (k : ℤ), h.val * a ^ k = x.val := fun x => by
    rcases Subgroup.mem_sup.mp x.2 with ⟨h, hh, y, hy, hEq⟩
    rcases Subgroup.mem_zpowers_iff.mp hy with ⟨k, rfl⟩
    exact ⟨⟨h, hh⟩, k, hEq⟩
  refine ⟨{ toFun := fun x => χ (hRep x).choose * ζ ^ (hRep x).choose_spec.choose
            map_one' := by
              have h0 : (hRep 1).choose.val * a ^ (hRep 1).choose_spec.choose = (1 : H).val * a ^ (0 : ℤ) := by
                rw [zpow_zero, mul_one]; exact (hRep 1).choose_spec.choose_spec
              rw [hWD h0, map_one, zpow_zero, mul_one]
            map_mul' := fun x y => by
              let hx := (hRep x).choose; let kx := (hRep x).choose_spec.choose
              let hy := (hRep y).choose; let ky := (hRep y).choose_spec.choose
              let hxy := (hRep (x * y)).choose; let kxy := (hRep (x * y)).choose_spec.choose
              have hEq : hxy.val * a ^ kxy = (hx * hy).val * a ^ (kx + ky) := by
                rw [(hRep (x * y)).choose_spec.choose_spec]
                change x.val * y.val = (hx.val * hy.val) * a ^ (kx + ky)
                rw [← (hRep x).choose_spec.choose_spec, ← (hRep y).choose_spec.choose_spec, zpow_add]
                ac_rfl
              change χ hxy * ζ ^ kxy = (χ hx * ζ ^ kx) * (χ hy * ζ ^ ky)
              rw [hWD hEq, map_mul, zpow_add]; ac_rfl }, fun h => ?_⟩
  have hEq : (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose.val *
      a ^ (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose_spec.choose = h.val * a ^ (0 : ℤ) := by
    rw [zpow_zero, mul_one]
    exact (hRep ⟨h.val, Subgroup.mem_sup_left h.2⟩).choose_spec.choose_spec
  exact (hWD hEq).trans (by rw [zpow_zero, mul_one])

/-- Any non-identity element of a finite abelian group `G` is separated from `1` by a character
`χ : G →* Kˣ` over any `[Field K] [CharZero K] [IsAlgClosed K]`. -/
lemma exists_finCommChar_ne_one {K G : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup G] [Fintype G] {d : G} (hd : d ≠ 1) :
    ∃ χ : G →* Kˣ, χ d ≠ 1 := by
  classical
  have hExt : ∀ (S : Finset G) (H : Subgroup G) (χ : H →* Kˣ),
      ∃ χ' : (H ⊔ Subgroup.closure (S : Set G) : Subgroup G) →* Kˣ,
        ∀ h : H, χ' ⟨h.val, Subgroup.mem_sup_left h.2⟩ = χ h := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro H χ
      have hSub : (H ⊔ Subgroup.closure ((∅ : Finset G) : Set G)) = H := by simp [Subgroup.closure_empty]
      exact ⟨{ toFun := fun x => χ ⟨x.val, hSub.le x.2⟩
               map_one' := χ.map_one
               map_mul' := fun x y => χ.map_mul ⟨x.val, hSub.le x.2⟩ ⟨y.val, hSub.le y.2⟩ }, fun _ => rfl⟩
    | @insert a s _ ih =>
      intro H χ
      rcases finCommChar_extend_one H χ a with ⟨χ₁, hχ₁⟩
      rcases ih (H ⊔ Subgroup.zpowers a) χ₁ with ⟨χ₂, hχ₂⟩
      have hEqSub : (H ⊔ Subgroup.closure ((insert a s : Finset G) : Set G)) =
          ((H ⊔ Subgroup.zpowers a) ⊔ Subgroup.closure (s : Set G)) := by
        apply le_antisymm
        · refine sup_le (le_sup_of_le_left le_sup_left) ((Subgroup.closure_le _).mpr fun x hx => ?_)
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
          rcases hx with rfl | hxs
          · exact Subgroup.mem_sup_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
          · exact Subgroup.mem_sup_right (Subgroup.subset_closure hxs)
        · refine sup_le (sup_le le_sup_left (Subgroup.zpowers_le.mpr
            (Subgroup.mem_sup_right (Subgroup.subset_closure (by simp)))))
            ((Subgroup.closure_le _).mpr fun x hx => Subgroup.mem_sup_right (Subgroup.subset_closure (by simp [hx])))
      exact ⟨{ toFun := fun x => χ₂ ⟨x.val, hEqSub.le x.2⟩
               map_one' := χ₂.map_one
               map_mul' := fun x y => χ₂.map_mul ⟨x.val, hEqSub.le x.2⟩ ⟨y.val, hEqSub.le y.2⟩ },
        fun h => (hχ₂ ⟨h.val, Subgroup.mem_sup_left h.2⟩).trans (hχ₁ h)⟩
  rcases exists_fin_zpowers_char_ne_one (K := K) hd with ⟨χ₀, hχ₀⟩
  rcases hExt Finset.univ (Subgroup.zpowers d) χ₀ with ⟨χ₁, hχ₁⟩
  have hTop : Subgroup.zpowers d ⊔ Subgroup.closure ((Finset.univ : Finset G) : Set G) = ⊤ := by
    rw [eq_top_iff]; intro g _; exact Subgroup.mem_sup_right (Subgroup.subset_closure (by simp))
  refine ⟨{ toFun := fun g => χ₁ ⟨g, hTop ▸ Subgroup.mem_top g⟩
            map_one' := χ₁.map_one
            map_mul' := fun x y => χ₁.map_mul ⟨x, hTop ▸ Subgroup.mem_top x⟩ ⟨y, hTop ▸ Subgroup.mem_top y⟩ }, ?_⟩
  change χ₁ ⟨d, _⟩ ≠ 1
  rw [hχ₁ ⟨d, Subgroup.mem_zpowers d⟩]; exact hχ₀

/-- The character group `A →* Kˣ` of a finite group `A` is finite. -/
lemma finite_homUnits (A K : Type*) [Group A] [Fintype A] [Field K] :
    Finite (A →* Kˣ) := by
  classical
  let n := Fintype.card A
  have hnPos : 0 < n := Fintype.card_pos
  let p : Polynomial K := Polynomial.X ^ n - 1
  have hpNe : p ≠ 0 := by
    intro h0
    have h1 : p.natDegree = n := by
      dsimp only [p]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; exact hnPos
    rw [h0, Polynomial.natDegree_zero] at h1; omega
  let R : Finset K := p.roots.toFinset
  let f : (A →* Kˣ) → (A → R) := fun χ a =>
    ⟨(χ a : K), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpNe).mpr (by
      simp only [p, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      have h1 : (χ a) ^ n = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
      have h2 : ((χ a : K) ^ n) = 1 := by rw [← Units.val_pow_eq_pow_val, h1, Units.val_one]
      rw [h2, sub_self]))⟩
  have hfInj : Function.Injective f := fun χ₁ χ₂ hEq => by
    ext a
    exact congrArg Subtype.val (congrFun hEq a)
  exact Finite.of_injective f hfInj

/-- Character orthogonality on a finite abelian group `A` over `[Field K] [CharZero K] [IsAlgClosed K]`. -/
lemma sum_finCommChar_eq {K A : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [CommGroup A] [Fintype A] [DecidableEq A] [Fintype (A →* Kˣ)] :
    ∀ x : A, (∑ χ : A →* Kˣ, (χ x : K)) = if x = 1 then (Fintype.card (A →* Kˣ) : K) else 0 := by
  intro x
  by_cases hx : x = 1
  · subst hx; simp
  · simp only [hx, ↓reduceIte]
    rcases exists_finCommChar_ne_one (K := K) hx with ⟨ψ, hψ⟩
    have hψK : (ψ x : K) ≠ 1 := fun h => hψ (Units.ext h)
    let e : (A →* Kˣ) ≃ (A →* Kˣ) :=
      { toFun := fun χ => ψ * χ
        invFun := fun χ => ψ⁻¹ * χ
        left_inv := fun χ => by ext a; simp
        right_inv := fun χ => by ext a; simp }
    have hShift : (∑ χ : A →* Kˣ, (χ x : K)) = (ψ x : K) * ∑ χ : A →* Kˣ, (χ x : K) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      change ((ψ x * χ x : Kˣ) : K) = (ψ x : K) * (χ x : K); simp
    have hSub : ((ψ x : K) - 1) * (∑ χ : A →* Kˣ, (χ x : K)) = 0 := by
      rw [sub_mul, one_mul, ← hShift, sub_self]
    exact (mul_eq_zero.mp hSub).resolve_left (sub_ne_zero.mpr hψK)

/-- A finite group `G` has an abelian subgroup of index `≤ 2`. -/
def HasIndexLeTwoAbelian (G : Type*) [Group G] : Prop :=
  ∃ A : Subgroup G, (∀ a b : A, a * b = b * a) ∧
    (A = ⊤ ∨ ∃ τ : G, τ ∉ A ∧ ∀ g : G, g ∈ A ∨ τ⁻¹ * g ∈ A)

lemma hasIndexLeTwoAbelian_of_comm {G : Type*} [CommGroup G] : HasIndexLeTwoAbelian G :=
  ⟨⊤, fun a b => Subtype.ext (mul_comm a.1 b.1), Or.inl rfl⟩

lemma hasIndexLeTwoAbelian_prod_comm {G H : Type*} [Group G] [CommGroup H]
    (hG : HasIndexLeTwoAbelian G) : HasIndexLeTwoAbelian (G × H) := by
  rcases hG with ⟨A, hAb, hTop | ⟨τ, hτNot, hCov⟩⟩
  · refine ⟨⊤, fun a b => Subtype.ext (Prod.ext ?_ (mul_comm a.1.2 b.1.2)), Or.inl rfl⟩
    exact congrArg Subtype.val (hAb ⟨a.1.1, hTop ▸ Subgroup.mem_top _⟩ ⟨b.1.1, hTop ▸ Subgroup.mem_top _⟩)
  · refine ⟨A.prod ⊤, fun a b => Subtype.ext (Prod.ext ?_ (mul_comm a.1.2 b.1.2)),
      Or.inr ⟨(τ, 1), fun h => hτNot h.1, fun ⟨g, h⟩ => ?_⟩⟩
    · exact congrArg Subtype.val (hAb ⟨a.1.1, a.2.1⟩ ⟨b.1.1, b.2.1⟩)
    · rcases hCov g with hg | hg
      · exact Or.inl ⟨hg, trivial⟩
      · exact Or.inr ⟨hg, trivial⟩

/-- Induced `Fin 2` representation of `G` from a character `χ : A →* Kˣ` on an index-2 abelian
subgroup `A ≤ G` with coset representative `τ ∉ A`. -/
noncomputable def inducedRep2 {K G : Type} [Field K] [Group G]
    (A : Subgroup G) (τ : G) (hτNot : τ ∉ A) (hCov : ∀ g : G, g ∈ A ∨ τ⁻¹ * g ∈ A)
    (χ : A →* Kˣ) : G →* Matrix.GeneralLinearGroup (Fin 2) K := by
  classical
  have hτ2 : τ * τ ∈ A := (hCov (τ * τ)).resolve_right fun h => hτNot (by simpa [mul_assoc] using h)
  have hConj : ∀ a : A, τ⁻¹ * a.1 * τ ∈ A := fun a =>
    (hCov (τ⁻¹ * a.1 * τ)).resolve_right fun h => by
      have h1 : (τ * τ) * (τ⁻¹ * (τ⁻¹ * a.1 * τ)) = a.1 * τ := by group
      have h2 : a.1 * τ ∈ A := h1 ▸ A.mul_mem hτ2 h
      exact hτNot (by simpa [mul_assoc] using A.mul_mem (A.inv_mem a.2) h2)
  have hTauMulTau : ∀ a : A, τ * a.1 * τ ∈ A := fun a => by
    have hEq : τ * a.1 * τ = (τ * τ) * (τ⁻¹ * a.1 * τ) := by group
    exact hEq ▸ A.mul_mem hτ2 (hConj a)
  let matOf (g : G) : Matrix (Fin 2) (Fin 2) K :=
    if hg : g ∈ A then
      !![(χ ⟨g, hg⟩ : K), 0; 0, (χ ⟨τ⁻¹ * g * τ, hConj ⟨g, hg⟩⟩ : K)]
    else
      have ha : τ⁻¹ * g ∈ A := (hCov g).resolve_left hg
      !![0, (χ ⟨τ * (τ⁻¹ * g) * τ, hTauMulTau ⟨τ⁻¹ * g, ha⟩⟩ : K); (χ ⟨τ⁻¹ * g, ha⟩ : K), 0]
  have hMul : ∀ g₁ g₂ : G, matOf (g₁ * g₂) = matOf g₁ * matOf g₂ := fun g₁ g₂ => by
    by_cases h1 : g₁ ∈ A <;> by_cases h2 : g₂ ∈ A
    · have h12 : g₁ * g₂ ∈ A := A.mul_mem h1 h2
      dsimp only [matOf]; simp only [h1, h2, h12, ↓reduceDIte]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← Units.val_mul, ← map_mul]; rfl
      · rw [← Units.val_mul, ← map_mul]; congr 2; ext; change τ⁻¹ * (g₁ * g₂) * τ = (τ⁻¹ * g₁ * τ) * (τ⁻¹ * g₂ * τ); group
    · have ha2 : τ⁻¹ * g₂ ∈ A := (hCov g₂).resolve_left h2
      have h12Not : g₁ * g₂ ∉ A := fun h => h2 (by simpa [mul_assoc] using A.mul_mem (A.inv_mem h1) h)
      have ha12 : τ⁻¹ * (g₁ * g₂) ∈ A := (hCov (g₁ * g₂)).resolve_left h12Not
      dsimp only [matOf]; simp only [h1, h2, h12Not, ↓reduceDIte]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← Units.val_mul, ← map_mul]; congr 2; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
      · rw [← Units.val_mul, ← map_mul]; congr 2; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
    · have ha1 : τ⁻¹ * g₁ ∈ A := (hCov g₁).resolve_left h1
      have h12Not : g₁ * g₂ ∉ A := fun h => h1 (by simpa [mul_assoc] using A.mul_mem h (A.inv_mem h2))
      have ha12 : τ⁻¹ * (g₁ * g₂) ∈ A := (hCov (g₁ * g₂)).resolve_left h12Not
      dsimp only [matOf]; simp only [h1, h2, h12Not, ↓reduceDIte]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← Units.val_mul, ← map_mul]; congr 2; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
      · rw [← Units.val_mul, ← map_mul]; congr 2; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
    · have ha1 : τ⁻¹ * g₁ ∈ A := (hCov g₁).resolve_left h1
      have ha2 : τ⁻¹ * g₂ ∈ A := (hCov g₂).resolve_left h2
      have h12 : g₁ * g₂ ∈ A := by
        have hEq : g₁ * g₂ = (τ * (τ⁻¹ * g₁) * τ) * (τ⁻¹ * g₂) := by group
        exact hEq ▸ A.mul_mem (hTauMulTau ⟨τ⁻¹ * g₁, ha1⟩) ha2
      dsimp only [matOf]; simp only [h1, h2, h12, ↓reduceDIte]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [← Units.val_mul, ← map_mul]; congr 2; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
      · rw [← Units.val_mul, ← map_mul]; congr 2; apply Subtype.ext; simp only [Subgroup.coe_mul]; group
  have hOne : matOf 1 = 1 := by
    dsimp only [matOf]; simp only [A.one_mem, ↓reduceDIte]
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · change χ 1 = 1; exact map_one χ
    · change χ 1 = 1; exact map_one χ
  exact
    { toFun := fun g =>
        { val := matOf g
          inv := matOf g⁻¹
          val_inv := by rw [← hMul, mul_inv_cancel, hOne]
          inv_val := by rw [← hMul, inv_mul_cancel, hOne] }
      map_one' := Units.ext hOne
      map_mul' := fun g₁ g₂ => Units.ext (hMul g₁ g₂) }

/-- Explicit axis Fourier-block data for a finite group with an abelian subgroup of index `≤ 2`:
gives a finite family of `≤ 2`-dim matrix representations `(ρ_c)` with equivariant vector/covector
projections satisfying a nonzero-scalar Plancherel identity. -/
private structure AxisFourierBlocks (K G : Type) [Field K] [Group G] [Fintype G] [DecidableEq G] where
  Idx : Type
  finIdx : Fintype Idx
  nonemptyIdx : Nonempty Idx
  dim : ℕ
  dim_le : dim ≤ 2
  rep : Idx → G →* Matrix.GeneralLinearGroup (Fin dim) K
  projL : Idx → (G → K) → (Fin dim → K)
  projR : Idx → (G → K) → (Fin dim → K)
  projL_linear : ∀ c (f : G → K),
    projL c f = fun i => ∑ g : G, projL c (fun x => if x = g then 1 else 0) i * f g
  projR_linear : ∀ c (r : G → K),
    projR c r = fun i => ∑ g : G, r g * projR c (fun x => if x = g then 1 else 0) i
  equivL : ∀ c (g : G) (f : G → K),
    projL c (fun x => f (g⁻¹ * x)) = (rep c g).1.mulVec (projL c f)
  equivR : ∀ c (g : G) (r : G → K),
    projR c (fun x => r (g⁻¹ * x)) = Matrix.vecMul (projR c r) (rep c g)⁻¹.1
  plancherel : ∀ (r l : G → K),
    (∑ c : Idx, dotProduct (projR c r) (projL c l)) =
      (Fintype.card Idx : K) * ∑ g : G, r g * l g

attribute [instance] AxisFourierBlocks.finIdx

private lemma axisFourierBlocks_of_indexLeTwo {K G : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Group G] [Fintype G] [DecidableEq G] (hG : HasIndexLeTwoAbelian G) :
    Nonempty (AxisFourierBlocks K G) := by
  classical
  rcases hG with ⟨A, hAb, hTop | ⟨τ, hτNot, hCov⟩⟩
  · let : CommGroup A := { (inferInstance : Group A) with mul_comm := hAb }
    have : Finite (A →* Kˣ) := finite_homUnits A K
    let : Fintype (A →* Kˣ) := Fintype.ofFinite (A →* Kˣ)
    refine ⟨
      { Idx := A →* Kˣ
        finIdx := inferInstance
        nonemptyIdx := ⟨1⟩
        dim := 1
        dim_le := by omega
        rep := fun χ =>
          { toFun := fun g =>
              let a : A := ⟨g, hTop ▸ Subgroup.mem_top g⟩
              { val := !![(χ a : K)]
                inv := !![((χ a)⁻¹ : K)]
                val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
                inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
            map_one' := Units.ext <| by ext i j; fin_cases i; fin_cases j; simp; exact map_one χ
            map_mul' := fun g₁ g₂ => Units.ext <| by
              ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
              rw [← Units.val_mul, ← map_mul]; rfl }
        projL := fun χ f _ => ∑ g : G, (χ ⟨g, hTop ▸ Subgroup.mem_top g⟩ : K) * f g
        projR := fun χ r _ => ∑ g : G, r g * ((χ ⟨g, hTop ▸ Subgroup.mem_top g⟩)⁻¹ : K)
        projL_linear := fun χ f => by
          funext i; fin_cases i
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_eq_single g]
          · simp
          · intro x _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ g) h'
        projR_linear := fun χ r => by
          funext i; fin_cases i
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_eq_single g]
          · simp
          · intro x _ hne; simp [hne]
          · intro h'; exact absurd (Finset.mem_univ g) h'
        equivL := fun χ g f => by
          funext i; fin_cases i
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Finset.mul_sum]
          let e : G ≃ G := Equiv.mulLeft g
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun x _ => ?_
          change (χ ⟨g * x, _⟩ : K) * f (g⁻¹ * (g * x)) = (χ ⟨g, _⟩ : K) * ((χ ⟨x, _⟩ : K) * f x)
          rw [inv_mul_cancel_left, ← mul_assoc, ← Units.val_mul, ← map_mul]; rfl
        equivR := fun χ g r => by
          funext i; fin_cases i
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Finset.sum_mul]
          let e : G ≃ G := Equiv.mulLeft g
          rw [← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hEq : (⟨g * x, hTop ▸ Subgroup.mem_top (g * x)⟩ : A) =
              ⟨g, hTop ▸ Subgroup.mem_top g⟩ * ⟨x, hTop ▸ Subgroup.mem_top x⟩ := rfl
          change r (g⁻¹ * (g * x)) * (χ ⟨g * x, _⟩ : K)⁻¹ = r x * (χ ⟨x, _⟩ : K)⁻¹ * (χ ⟨g, _⟩ : K)⁻¹
          rw [inv_mul_cancel_left, hEq, map_mul, Units.val_mul, mul_inv_rev]; ring
        plancherel := fun r l => by
          simp only [dotProduct, Fin.sum_univ_one]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hStep : ∀ g₁ : G, (∑ c : A →* Kˣ, ∑ g₂ : G,
              r g₁ * ((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩)⁻¹ : K) *
                ((c ⟨g₂, hTop ▸ Subgroup.mem_top g₂⟩ : K) * l g₂)) =
              (Fintype.card (A →* Kˣ) : K) * (r g₁ * l g₁) := fun g₁ => by
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single g₁]
            · have h1 : ∀ c : A →* Kˣ, r g₁ * ((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩)⁻¹ : K) *
                  ((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩ : K) * l g₁) = r g₁ * l g₁ := fun c => by
                calc r g₁ * ((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩)⁻¹ : K) *
                      ((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩ : K) * l g₁)
                    = r g₁ * ((((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩)⁻¹ : K) *
                        (c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩ : K)) * l g₁) := by ring
                  _ = r g₁ * l g₁ := by rw [inv_mul_cancel₀ (Units.ne_zero _), one_mul]
              simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            · intro g₂ _ hne
              have hEq : (∑ c : A →* Kˣ, r g₁ * ((c ⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩)⁻¹ : K) *
                  ((c ⟨g₂, hTop ▸ Subgroup.mem_top g₂⟩ : K) * l g₂)) =
                  (r g₁ * l g₂) * ∑ c : A →* Kˣ, (c (⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩⁻¹ * ⟨g₂, hTop ▸ Subgroup.mem_top g₂⟩) : K) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]; ring
              rw [hEq, sum_finCommChar_eq]
              have hNe1 : (⟨g₁, hTop ▸ Subgroup.mem_top g₁⟩⁻¹ * ⟨g₂, hTop ▸ Subgroup.mem_top g₂⟩ : A) ≠ 1 := fun h1 =>
                hne (by have := congrArg Subtype.val h1; change g₁⁻¹ * g₂ = 1 at this; exact (inv_mul_eq_one.mp this).symm)
              simp [hNe1]
            · intro h'; exact absurd (Finset.mem_univ g₁) h'
          rw [Finset.sum_congr rfl fun g₁ _ => hStep g₁, ← Finset.mul_sum] }⟩
  · let : CommGroup A := { (inferInstance : Group A) with mul_comm := hAb }
    have : Finite (A →* Kˣ) := finite_homUnits A K
    let : Fintype (A →* Kˣ) := Fintype.ofFinite (A →* Kˣ)
    have hτ2 : τ * τ ∈ A := (hCov (τ * τ)).resolve_right fun h => hτNot (by simpa [mul_assoc] using h)
    have hConj : ∀ a : A, τ⁻¹ * a.1 * τ ∈ A := fun a =>
      (hCov (τ⁻¹ * a.1 * τ)).resolve_right fun h => by
        have h1 : (τ * τ) * (τ⁻¹ * (τ⁻¹ * a.1 * τ)) = a.1 * τ := by group
        have h2 : a.1 * τ ∈ A := h1 ▸ A.mul_mem hτ2 h
        exact hτNot (by simpa [mul_assoc] using A.mul_mem (A.inv_mem a.2) h2)
    have hTauMulTau : ∀ a : A, τ * a.1 * τ ∈ A := fun a => by
      have hEq : τ * a.1 * τ = (τ * τ) * (τ⁻¹ * a.1 * τ) := by group
      exact hEq ▸ A.mul_mem hτ2 (hConj a)
    let eG : A ⊕ A ≃ G :=
      { toFun := fun s => match s with | Sum.inl a => a.1 | Sum.inr a => τ * a.1
        invFun := fun g => if hg : g ∈ A then Sum.inl ⟨g, hg⟩ else Sum.inr ⟨τ⁻¹ * g, (hCov g).resolve_left hg⟩
        left_inv := fun s => by
          rcases s with a | a
          · simp [a.2]
          · have hNot : τ * a.1 ∉ A := fun h => hτNot (by simpa [mul_assoc] using A.mul_mem h (A.inv_mem a.2))
            simp [hNot]
        right_inv := fun g => by
          by_cases hg : g ∈ A <;> simp [hg] }
    refine ⟨
      { Idx := A →* Kˣ
        finIdx := inferInstance
        nonemptyIdx := ⟨1⟩
        dim := 2
        dim_le := le_rfl
        rep := fun χ => inducedRep2 A τ hτNot hCov χ
        projL := fun χ f i =>
          if i = 0 then ∑ a : A, (χ a : K) * f a.1
          else ∑ a : A, (χ a : K) * f (τ * a.1)
        projR := fun χ r i =>
          if i = 0 then ∑ a : A, r a.1 * ((χ a)⁻¹ : K)
          else ∑ a : A, r (τ * a.1) * ((χ a)⁻¹ : K)
        projL_linear := fun χ f => by
          funext i
          rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with rfl | rfl
          · simp only [↓reduceIte]
            rw [← Equiv.sum_comp eG, Fintype.sum_sum_type]
            dsimp only [eG, Equiv.coe_fn_mk]
            have hR : (∑ a : A, (∑ b : A, (χ b : K) * if b.1 = τ * a.1 then (1 : K) else 0) * f (τ * a.1)) = 0 :=
              Finset.sum_eq_zero fun a _ => by
                rw [Finset.sum_eq_zero fun b _ => by
                  have hNe : b.1 ≠ τ * a.1 := fun h => hτNot (by
                    have := A.mul_mem (h ▸ b.2) (A.inv_mem a.2); simpa [mul_assoc] using this)
                  simp [hNe], zero_mul]
            rw [hR, add_zero]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hne; simp [Subtype.coe_ne_coe.mpr hne]
            · intro h'; exact absurd (Finset.mem_univ a) h'
          · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
            rw [← Equiv.sum_comp eG, Fintype.sum_sum_type]
            dsimp only [eG, Equiv.coe_fn_mk]
            have hL : (∑ a : A, (∑ b : A, (χ b : K) * if τ * b.1 = a.1 then (1 : K) else 0) * f a.1) = 0 :=
              Finset.sum_eq_zero fun a _ => by
                rw [Finset.sum_eq_zero fun b _ => by
                  have hNe : τ * b.1 ≠ a.1 := fun h => hτNot (by
                    have := A.mul_mem (h ▸ a.2) (A.inv_mem b.2); simpa [mul_assoc] using this)
                  simp [hNe], zero_mul]
            rw [hL, zero_add]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hne; simp [Subtype.coe_ne_coe.mpr hne]
            · intro h'; exact absurd (Finset.mem_univ a) h'
        projR_linear := fun χ r => by
          funext i
          rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with rfl | rfl
          · simp only [↓reduceIte]
            rw [← Equiv.sum_comp eG, Fintype.sum_sum_type]
            dsimp only [eG, Equiv.coe_fn_mk]
            have hR : (∑ a : A, r (τ * a.1) * ∑ b : A, (if b.1 = τ * a.1 then (1 : K) else 0) * ((χ b)⁻¹ : K)) = 0 :=
              Finset.sum_eq_zero fun a _ => by
                rw [Finset.sum_eq_zero fun b _ => by
                  have hNe : b.1 ≠ τ * a.1 := fun h => hτNot (by
                    have := A.mul_mem (h ▸ b.2) (A.inv_mem a.2); simpa [mul_assoc] using this)
                  simp [hNe], mul_zero]
            rw [hR, add_zero]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hne; simp [Subtype.coe_ne_coe.mpr hne]
            · intro h'; exact absurd (Finset.mem_univ a) h'
          · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
            rw [← Equiv.sum_comp eG, Fintype.sum_sum_type]
            dsimp only [eG, Equiv.coe_fn_mk]
            have hL : (∑ a : A, r a.1 * ∑ b : A, (if τ * b.1 = a.1 then (1 : K) else 0) * ((χ b)⁻¹ : K)) = 0 :=
              Finset.sum_eq_zero fun a _ => by
                rw [Finset.sum_eq_zero fun b _ => by
                  have hNe : τ * b.1 ≠ a.1 := fun h => hτNot (by
                    have := A.mul_mem (h ▸ a.2) (A.inv_mem b.2); simpa [mul_assoc] using this)
                  simp [hNe], mul_zero]
            rw [hL, zero_add]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hne; simp [Subtype.coe_ne_coe.mpr hne]
            · intro h'; exact absurd (Finset.mem_univ a) h'
        equivL := fun χ g f => by
          funext i
          rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with rfl | rfl
          · by_cases hg : g ∈ A
            · let ga : A := ⟨g, hg⟩
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inducedRep2, hg, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
              change (∑ a : A, (χ a : K) * f (g⁻¹ * a.1)) =
                (χ ga : K) * (∑ a : A, (χ a : K) * f a.1) + 0 * (∑ a : A, (χ a : K) * f (τ * a.1))
              rw [zero_mul, add_zero, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft ga)]
              refine Finset.sum_congr rfl fun a _ => ?_
              change (χ (ga * a) : K) * f (g⁻¹ * (g * a.1)) = (χ ga : K) * ((χ a : K) * f a.1)
              rw [inv_mul_cancel_left, map_mul, Units.val_mul, mul_assoc]
            · have ha : τ⁻¹ * g ∈ A := (hCov g).resolve_left hg
              let b : A := ⟨τ⁻¹ * g, ha⟩
              let bT : A := ⟨τ * b.1 * τ, hTauMulTau b⟩
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inducedRep2, hg, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
              change (∑ a : A, (χ a : K) * f (g⁻¹ * a.1)) =
                0 * (∑ a : A, (χ a : K) * f a.1) + (χ bT : K) * (∑ a : A, (χ a : K) * f (τ * a.1))
              rw [zero_mul, zero_add, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft bT)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hEq : g⁻¹ * (bT * a).1 = τ * a.1 := by change g⁻¹ * (τ * (τ⁻¹ * g) * τ * a.1) = τ * a.1; group
              change (χ (bT * a) : K) * f (g⁻¹ * (bT * a).1) = (χ bT : K) * ((χ a : K) * f (τ * a.1))
              rw [hEq, map_mul, Units.val_mul, mul_assoc]
          · by_cases hg : g ∈ A
            · let ga : A := ⟨g, hg⟩
              let gaC : A := ⟨τ⁻¹ * g * τ, hConj ga⟩
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inducedRep2, hg, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
              change (∑ a : A, (χ a : K) * f (g⁻¹ * (τ * a.1))) =
                0 * (∑ a : A, (χ a : K) * f a.1) + (χ gaC : K) * (∑ a : A, (χ a : K) * f (τ * a.1))
              rw [zero_mul, zero_add, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft gaC)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hEq : g⁻¹ * (τ * (gaC * a).1) = τ * a.1 := by change g⁻¹ * (τ * (τ⁻¹ * g * τ * a.1)) = τ * a.1; group
              change (χ (gaC * a) : K) * f (g⁻¹ * (τ * (gaC * a).1)) = (χ gaC : K) * ((χ a : K) * f (τ * a.1))
              rw [hEq, map_mul, Units.val_mul, mul_assoc]
            · have ha : τ⁻¹ * g ∈ A := (hCov g).resolve_left hg
              let b : A := ⟨τ⁻¹ * g, ha⟩
              simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, inducedRep2, hg, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
              change (∑ a : A, (χ a : K) * f (g⁻¹ * (τ * a.1))) =
                (χ b : K) * (∑ a : A, (χ a : K) * f a.1) + 0 * (∑ a : A, (χ a : K) * f (τ * a.1))
              rw [zero_mul, add_zero, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft b)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hEq : g⁻¹ * (τ * (b * a).1) = a.1 := by change g⁻¹ * (τ * (τ⁻¹ * g * a.1)) = a.1; group
              change (χ (b * a) : K) * f (g⁻¹ * (τ * (b * a).1)) = (χ b : K) * ((χ a : K) * f a.1)
              rw [hEq, map_mul, Units.val_mul, mul_assoc]
        equivR := fun χ g r => by
          funext i
          have hInvA : g⁻¹ ∈ A ↔ g ∈ A := A.inv_mem_iff
          rcases (by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl] : i = 0 ∨ i = 1) with rfl | rfl
          · by_cases hg : g ∈ A
            · have hgInv : g⁻¹ ∈ A := hInvA.mpr hg
              let ga : A := ⟨g, hg⟩
              have hgaInv : (⟨g⁻¹, hgInv⟩ : A) = ga⁻¹ := rfl
              simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, inducedRep2, hgInv, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.inv_mk, Units.val_mk, hgaInv]
              change (∑ a : A, r (g⁻¹ * a.1) * (χ a : K)⁻¹) =
                (∑ a : A, r a.1 * (χ a : K)⁻¹) * (χ ga⁻¹ : K) + (∑ a : A, r (τ * a.1) * (χ a : K)⁻¹) * 0
              rw [mul_zero, add_zero, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft ga)]
              refine Finset.sum_congr rfl fun a _ => ?_
              change r (g⁻¹ * (g * a.1)) * (χ (ga * a) : K)⁻¹ = r a.1 * (χ a : K)⁻¹ * (χ ga⁻¹ : K)
              rw [inv_mul_cancel_left, map_mul, Units.val_mul, mul_inv_rev, map_inv, Units.val_inv_eq_inv_val]; ring
            · have hgInv : g⁻¹ ∉ A := fun h => hg (hInvA.mp h)
              have ha : τ⁻¹ * g ∈ A := (hCov g).resolve_left hg
              have haInv : τ⁻¹ * g⁻¹ ∈ A := (hCov g⁻¹).resolve_left hgInv
              let b : A := ⟨τ⁻¹ * g, ha⟩
              let bT : A := ⟨τ * b.1 * τ, hTauMulTau b⟩
              have h1 : (⟨τ⁻¹ * g⁻¹, haInv⟩ : A) = bT⁻¹ := Subtype.ext (by
                change τ⁻¹ * g⁻¹ = (τ * (τ⁻¹ * g) * τ)⁻¹; group)
              simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, inducedRep2, hgInv, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.inv_mk, Units.val_mk, h1]
              change (∑ a : A, r (g⁻¹ * a.1) * (χ a : K)⁻¹) =
                (∑ a : A, r a.1 * (χ a : K)⁻¹) * 0 + (∑ a : A, r (τ * a.1) * (χ a : K)⁻¹) * (χ bT⁻¹ : K)
              rw [mul_zero, zero_add, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft bT)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hEq : g⁻¹ * (bT * a).1 = τ * a.1 := by change g⁻¹ * (τ * (τ⁻¹ * g) * τ * a.1) = τ * a.1; group
              change r (g⁻¹ * (bT * a).1) * (χ (bT * a) : K)⁻¹ = r (τ * a.1) * (χ a : K)⁻¹ * (χ bT⁻¹ : K)
              rw [hEq, map_mul, Units.val_mul, mul_inv_rev, map_inv, Units.val_inv_eq_inv_val]; ring
          · by_cases hg : g ∈ A
            · have hgInv : g⁻¹ ∈ A := hInvA.mpr hg
              let ga : A := ⟨g, hg⟩
              let gaC : A := ⟨τ⁻¹ * g * τ, hConj ga⟩
              have hgaCInv : (⟨τ⁻¹ * g⁻¹ * τ, hConj ⟨g⁻¹, hgInv⟩⟩ : A) = gaC⁻¹ :=
                Subtype.ext (by change τ⁻¹ * g⁻¹ * τ = (τ⁻¹ * g * τ)⁻¹; group)
              simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, inducedRep2, hgInv, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.inv_mk, Units.val_mk, hgaCInv]
              change (∑ a : A, r (g⁻¹ * (τ * a.1)) * (χ a : K)⁻¹) =
                (∑ a : A, r a.1 * (χ a : K)⁻¹) * 0 + (∑ a : A, r (τ * a.1) * (χ a : K)⁻¹) * (χ gaC⁻¹ : K)
              rw [mul_zero, zero_add, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft gaC)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hEq : g⁻¹ * (τ * (gaC * a).1) = τ * a.1 := by change g⁻¹ * (τ * (τ⁻¹ * g * τ * a.1)) = τ * a.1; group
              change r (g⁻¹ * (τ * (gaC * a).1)) * (χ (gaC * a) : K)⁻¹ = r (τ * a.1) * (χ a : K)⁻¹ * (χ gaC⁻¹ : K)
              rw [hEq, map_mul, Units.val_mul, mul_inv_rev, map_inv, Units.val_inv_eq_inv_val]; ring
            · have hgInv : g⁻¹ ∉ A := fun h => hg (hInvA.mp h)
              have ha : τ⁻¹ * g ∈ A := (hCov g).resolve_left hg
              have haInv : τ⁻¹ * g⁻¹ ∈ A := (hCov g⁻¹).resolve_left hgInv
              let b : A := ⟨τ⁻¹ * g, ha⟩
              have h2 : (⟨τ * (τ⁻¹ * g⁻¹) * τ, hTauMulTau ⟨τ⁻¹ * g⁻¹, haInv⟩⟩ : A) = b⁻¹ := Subtype.ext (by
                change τ * (τ⁻¹ * g⁻¹) * τ = (τ⁻¹ * g)⁻¹; group)
              simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, inducedRep2, hgInv, ↓reduceDIte,
                MonoidHom.coe_mk, OneHom.coe_mk, Units.inv_mk, Units.val_mk, h2]
              change (∑ a : A, r (g⁻¹ * (τ * a.1)) * (χ a : K)⁻¹) =
                (∑ a : A, r a.1 * (χ a : K)⁻¹) * (χ b⁻¹ : K) + (∑ a : A, r (τ * a.1) * (χ a : K)⁻¹) * 0
              rw [mul_zero, add_zero, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulLeft b)]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hEq : g⁻¹ * (τ * (b * a).1) = a.1 := by change g⁻¹ * (τ * (τ⁻¹ * g * a.1)) = a.1; group
              change r (g⁻¹ * (τ * (b * a).1)) * (χ (b * a) : K)⁻¹ = r a.1 * (χ a : K)⁻¹ * (χ b⁻¹ : K)
              rw [hEq, map_mul, Units.val_mul, mul_inv_rev, map_inv, Units.val_inv_eq_inv_val]; ring
        plancherel := fun r l => by
          have hBlock : ∀ (f₁ f₂ : A → K),
              (∑ χ : A →* Kˣ, (∑ a : A, f₁ a * ((χ a)⁻¹ : K)) * (∑ b : A, (χ b : K) * f₂ b)) =
                (Fintype.card (A →* Kˣ) : K) * ∑ a : A, f₁ a * f₂ a := fun f₁ f₂ => by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            have hInner : ∀ a : A, (∑ χ : A →* Kˣ, ∑ b : A, f₁ a * ((χ a)⁻¹ : K) * ((χ b : K) * f₂ b)) =
                (Fintype.card (A →* Kˣ) : K) * (f₁ a * f₂ a) := fun a => by
              rw [Finset.sum_comm, Finset.sum_eq_single a]
              · have h1 : ∀ χ : A →* Kˣ, f₁ a * ((χ a)⁻¹ : K) * ((χ a : K) * f₂ a) = f₁ a * f₂ a := fun χ => by
                  calc f₁ a * ((χ a)⁻¹ : K) * ((χ a : K) * f₂ a)
                      = f₁ a * ((((χ a)⁻¹ : K) * (χ a : K)) * f₂ a) := by ring
                    _ = f₁ a * f₂ a := by rw [inv_mul_cancel₀ (Units.ne_zero _), one_mul]
                simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              · intro b _ hne
                have hEq : (∑ χ : A →* Kˣ, f₁ a * ((χ a)⁻¹ : K) * ((χ b : K) * f₂ b)) =
                    (f₁ a * f₂ b) * ∑ χ : A →* Kˣ, (χ (a⁻¹ * b) : K) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => ?_
                  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]; ring
                rw [hEq, sum_finCommChar_eq]
                have hNe1 : a⁻¹ * b ≠ 1 := fun h => hne (inv_mul_eq_one.mp h).symm
                simp [hNe1]
              · intro h'; exact absurd (Finset.mem_univ a) h'
            rw [Finset.sum_congr rfl fun a _ => hInner a, ← Finset.mul_sum]
          simp only [dotProduct, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
            OfNat.ofNat_ne_one, Finset.sum_add_distrib]
          rw [hBlock (fun a => r a.1) (fun a => l a.1),
            hBlock (fun a => r (τ * a.1)) (fun a => l (τ * a.1)), ← mul_add, ← Equiv.sum_comp eG,
            Fintype.sum_sum_type]; rfl }⟩

/-- **Fourier-Block Width-2 Collapse (`18c-groups-projections.md` §1):**
If finite axis groups `G₀, G₁, G₂` each have an abelian subgroup of index `≤ 2`, then disjoint
cut cosets `h_o U` and `h_r V` yield an invertible width-`≤ 2` twin over any `[Field K] [CharZero K]
[IsAlgClosed K]` (in particular `ℂ`). -/
theorem fourier_block_width_two {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {armLen : Fin 3 → ℕ} {G : Fin 3 → Type}
    [∀ a, Group (G a)] [∀ a, Fintype (G a)] [∀ a, DecidableEq (G a)]
    (hIdx : ∀ a : Fin 3, HasIndexLeTwoAbelian (G a))
    (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a) (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hDisj : Disjoint (leftCosetSet (cutElem h o) (srcSubgroup P h o))
      (leftCosetSet (cutElem h r) (snkSubgroup P h r))) :
    InvTwinLE K P 2 := by
  classical
  let B : ∀ a : Fin 3, AxisFourierBlocks K (G a) := fun a =>
    Classical.choice (axisFourierBlocks_of_indexLeTwo (K := K) (hIdx a))
  let U := srcSubgroup P h o
  let V := snkSubgroup P h r
  let L₁ : (∀ a : Fin 3, G a) → K := fun g => if g ∈ U then 1 else 0
  let R₁ : (∀ a : Fin 3, G a) → K := fun g => if g ∈ V then 1 else 0
  let L₀ : (∀ a : Fin 3, G a) → K := fun g => if (cutElem h o)⁻¹ * g ∈ U then 1 else 0
  let R₀ : (∀ a : Fin 3, G a) → K := fun g => if (cutElem h r)⁻¹ * g ∈ V then 1 else 0
  -- Kernel coefficients of the 3-fold Fourier projections
  let kerL (c : ∀ a : Fin 3, (B a).Idx) (i : ∀ a : Fin 3, Fin (B a).dim) (g : ∀ a : Fin 3, G a) : K :=
    ∏ a : Fin 3, (B a).projL (c a) (fun x => if x = g a then 1 else 0) (i a)
  let kerR (c : ∀ a : Fin 3, (B a).Idx) (i : ∀ a : Fin 3, Fin (B a).dim) (g : ∀ a : Fin 3, G a) : K :=
    ∏ a : Fin 3, (B a).projR (c a) (fun x => if x = g a then 1 else 0) (i a)
  let proj3L (c : ∀ a : Fin 3, (B a).Idx) (f : (∀ a : Fin 3, G a) → K) : (∀ a : Fin 3, Fin (B a).dim) → K :=
    fun i => ∑ g : (∀ a : Fin 3, G a), kerL c i g * f g
  let proj3R (c : ∀ a : Fin 3, (B a).Idx) (f : (∀ a : Fin 3, G a) → K) : (∀ a : Fin 3, Fin (B a).dim) → K :=
    fun i => ∑ g : (∀ a : Fin 3, G a), f g * kerR c i g
  -- Single-axis equivariance on indicator vectors
  have hKerLEq : ∀ (a : Fin 3) (c : (B a).Idx) (g x : G a) (i : Fin (B a).dim),
      (B a).projL c (fun y => if y = g * x then 1 else 0) i =
        ∑ j : Fin (B a).dim, ((B a).rep c g).1 i j * (B a).projL c (fun y => if y = x then 1 else 0) j := fun a c g x i => by
    have hShift : (fun y : G a => if y = g * x then (1 : K) else 0) =
        fun y => if g⁻¹ * y = x then (1 : K) else 0 := funext fun y => by simp [inv_mul_eq_iff_eq_mul]
    rw [hShift]
    exact congrFun ((B a).equivL c g (fun y => if y = x then 1 else 0)) i
  have hKerREq : ∀ (a : Fin 3) (c : (B a).Idx) (g x : G a) (j : Fin (B a).dim),
      (B a).projR c (fun y => if y = g * x then 1 else 0) j =
        ∑ i : Fin (B a).dim, (B a).projR c (fun y => if y = x then 1 else 0) i * ((B a).rep c g)⁻¹.1 i j := fun a c g x j => by
    have hShift : (fun y : G a => if y = g * x then (1 : K) else 0) =
        fun y => if g⁻¹ * y = x then (1 : K) else 0 := funext fun y => by simp [inv_mul_eq_iff_eq_mul]
    rw [hShift]
    exact congrFun ((B a).equivR c g (fun y => if y = x then 1 else 0)) j
  have hEquiv3L : ∀ (c : ∀ a, (B a).Idx) (g : ∀ a, G a) (f : (∀ a, G a) → K),
      proj3L c (fun x => f (g⁻¹ * x)) = multiRectKron (fun a => ((B a).rep (c a) (g a)).1) (proj3L c f) := by
    intro c g f; funext i
    dsimp only [proj3L, multiRectKron]
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    have hLhs : ∀ x : (∀ a, G a), kerL c i (g * x) * f (g⁻¹ * (g * x)) =
        ∑ j : (∀ a, Fin (B a).dim), (∏ a : Fin 3, ((B a).rep (c a) (g a)).1 (i a) (j a)) * (kerL c j x * f x) := fun x => by
      rw [inv_mul_cancel_left]
      have hK : kerL c i (g * x) =
          ∑ j : (∀ a, Fin (B a).dim), (∏ a : Fin 3, ((B a).rep (c a) (g a)).1 (i a) (j a)) * kerL c j x := by
        calc kerL c i (g * x)
            = ∏ a : Fin 3, ∑ j : Fin (B a).dim,
                ((B a).rep (c a) (g a)).1 (i a) j *
                  (B a).projL (c a) (fun y => if y = x a then 1 else 0) j :=
              Finset.prod_congr rfl fun a _ => hKerLEq a (c a) (g a) (x a) (i a)
          _ = ∑ j : (∀ a, Fin (B a).dim), ∏ a : Fin 3,
                (((B a).rep (c a) (g a)).1 (i a) (j a) *
                  (B a).projL (c a) (fun y => if y = x a then 1 else 0) (j a)) :=
              Fintype.prod_sum _
          _ = _ := Finset.sum_congr rfl fun j _ => Finset.prod_mul_distrib
      rw [hK, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc (∑ x : (∀ a, G a), kerL c i ((Equiv.mulLeft g) x) * f (g⁻¹ * (Equiv.mulLeft g) x))
        = ∑ x : (∀ a, G a), ∑ j : (∀ a, Fin (B a).dim),
            (∏ a : Fin 3, ((B a).rep (c a) (g a)).1 (i a) (j a)) * (kerL c j x * f x) :=
          Finset.sum_congr rfl fun x _ => hLhs x
      _ = ∑ j : (∀ a, Fin (B a).dim), ∑ x : (∀ a, G a),
            (∏ a : Fin 3, ((B a).rep (c a) (g a)).1 (i a) (j a)) * (kerL c j x * f x) :=
          Finset.sum_comm
      _ = ∑ j : (∀ a, Fin (B a).dim),
            (∏ a : Fin 3, ((B a).rep (c a) (g a)).1 (i a) (j a)) * ∑ x : (∀ a, G a), kerL c j x * f x :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hEquiv3R : ∀ (c : ∀ a, (B a).Idx) (g : ∀ a, G a) (f : (∀ a, G a) → K),
      proj3R c (fun x => f (g⁻¹ * x)) = multiRectKronR (proj3R c f) (fun a => ((B a).rep (c a) (g a))⁻¹.1) := by
    intro c g f; funext j
    dsimp only [proj3R, multiRectKronR]
    rw [← Equiv.sum_comp (Equiv.mulLeft g)]
    have hRhs : ∀ x : (∀ a, G a), f (g⁻¹ * (g * x)) * kerR c j (g * x) =
        ∑ i : (∀ a, Fin (B a).dim), (f x * kerR c i x) * (∏ a : Fin 3, ((B a).rep (c a) (g a))⁻¹.1 (i a) (j a)) := fun x => by
      rw [inv_mul_cancel_left]
      have hK : kerR c j (g * x) =
          ∑ i : (∀ a, Fin (B a).dim), kerR c i x * (∏ a : Fin 3, ((B a).rep (c a) (g a))⁻¹.1 (i a) (j a)) := by
        calc kerR c j (g * x)
            = ∏ a : Fin 3, ∑ i : Fin (B a).dim,
                (B a).projR (c a) (fun y => if y = x a then 1 else 0) i *
                  ((B a).rep (c a) (g a))⁻¹.1 i (j a) :=
              Finset.prod_congr rfl fun a _ => hKerREq a (c a) (g a) (x a) (j a)
          _ = ∑ i : (∀ a, Fin (B a).dim), ∏ a : Fin 3,
                ((B a).projR (c a) (fun y => if y = x a then 1 else 0) (i a) *
                  ((B a).rep (c a) (g a))⁻¹.1 (i a) (j a)) :=
              Fintype.prod_sum _
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.prod_mul_distrib
      rw [hK, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    calc (∑ x : (∀ a, G a), f (g⁻¹ * (Equiv.mulLeft g) x) * kerR c j ((Equiv.mulLeft g) x))
        = ∑ x : (∀ a, G a), ∑ i : (∀ a, Fin (B a).dim),
            (f x * kerR c i x) * (∏ a : Fin 3, ((B a).rep (c a) (g a))⁻¹.1 (i a) (j a)) :=
          Finset.sum_congr rfl fun x _ => hRhs x
      _ = ∑ i : (∀ a, Fin (B a).dim), ∑ x : (∀ a, G a),
            (f x * kerR c i x) * (∏ a : Fin 3, ((B a).rep (c a) (g a))⁻¹.1 (i a) (j a)) :=
          Finset.sum_comm
      _ = ∑ i : (∀ a, Fin (B a).dim),
            (∑ x : (∀ a, G a), f x * kerR c i x) * (∏ a : Fin 3, ((B a).rep (c a) (g a))⁻¹.1 (i a) (j a)) :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  -- 3-fold Plancherel identity
  have hPlanch3 : ∀ (fR fL : (∀ a : Fin 3, G a) → K),
      (∑ c : (∀ a : Fin 3, (B a).Idx), dotProduct (proj3R c fR) (proj3L c fL)) =
        (∏ a : Fin 3, (Fintype.card (B a).Idx : K)) * ∑ g : (∀ a : Fin 3, G a), fR g * fL g := fun fR fL => by
    have hAxis : ∀ (a : Fin 3) (x y : G a),
        (∑ c : (B a).Idx, ∑ i : Fin (B a).dim,
          (B a).projR c (fun z => if z = x then 1 else 0) i *
            (B a).projL c (fun z => if z = y then 1 else 0) i) =
          (Fintype.card (B a).Idx : K) * (if x = y then 1 else 0) := fun a x y => by
      have hP := (B a).plancherel (fun z => if z = x then 1 else 0) (fun z => if z = y then 1 else 0)
      change (∑ c : (B a).Idx, ∑ i : Fin (B a).dim, _) = _ at hP
      rw [hP]; congr 1
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hne; simp [hne]
      · intro h'; exact absurd (Finset.mem_univ x) h'
    dsimp only [dotProduct, proj3R, proj3L]
    have hExpand : ∀ c : (∀ a, (B a).Idx),
        (∑ i : (∀ a, Fin (B a).dim), (∑ x, fR x * kerR c i x) * (∑ y, kerL c i y * fL y)) =
        ∑ x : (∀ a, G a), ∑ y : (∀ a, G a), (fR x * fL y) *
          ∏ a : Fin 3, ∑ i : Fin (B a).dim,
            (B a).projR (c a) (fun z => if z = x a then 1 else 0) i *
              (B a).projL (c a) (fun z => if z = y a then 1 else 0) i := fun c => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [kerR, kerL]; rw [Finset.prod_mul_distrib]; ring
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    have hInner : ∀ x : (∀ a, G a),
        (∑ c : (∀ a, (B a).Idx), ∑ y : (∀ a, G a), (fR x * fL y) *
          ∏ a : Fin 3, ∑ i : Fin (B a).dim,
            (B a).projR (c a) (fun z => if z = x a then 1 else 0) i *
              (B a).projL (c a) (fun z => if z = y a then 1 else 0) i) =
        (∏ a : Fin 3, (Fintype.card (B a).Idx : K)) * (fR x * fL x) := fun x => by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single x]
      · rw [← Finset.mul_sum]
        have hF : (∑ c : (∀ a : Fin 3, (B a).Idx), ∏ a : Fin 3, ∑ i : Fin (B a).dim,
            (B a).projR (c a) (fun z => if z = x a then 1 else 0) i *
              (B a).projL (c a) (fun z => if z = x a then 1 else 0) i) =
            ∏ a : Fin 3, ∑ c : (B a).Idx, ∑ i : Fin (B a).dim,
              (B a).projR c (fun z => if z = x a then 1 else 0) i *
                (B a).projL c (fun z => if z = x a then 1 else 0) i :=
          (Fintype.prod_sum (fun a c => ∑ i : Fin (B a).dim,
            (B a).projR c (fun z => if z = x a then 1 else 0) i *
              (B a).projL c (fun z => if z = x a then 1 else 0) i)).symm
        rw [hF]; simp_rw [hAxis]; simp [mul_comm]
      · intro y _ hne
        rw [← Finset.mul_sum]
        have hF : (∑ c : (∀ a : Fin 3, (B a).Idx), ∏ a : Fin 3, ∑ i : Fin (B a).dim,
            (B a).projR (c a) (fun z => if z = x a then 1 else 0) i *
              (B a).projL (c a) (fun z => if z = y a then 1 else 0) i) =
            ∏ a : Fin 3, ∑ c : (B a).Idx, ∑ i : Fin (B a).dim,
              (B a).projR c (fun z => if z = x a then 1 else 0) i *
                (B a).projL c (fun z => if z = y a then 1 else 0) i :=
          (Fintype.prod_sum (fun a c => ∑ i : Fin (B a).dim,
            (B a).projR c (fun z => if z = x a then 1 else 0) i *
              (B a).projL c (fun z => if z = y a then 1 else 0) i)).symm
        rw [hF]; simp_rw [hAxis]
        have ⟨a, ha⟩ : ∃ a, x a ≠ y a := by by_contra h; push Not at h; exact hne (funext fun a => (h a).symm)
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ x) h'
    simp_rw [hInner, ← Finset.mul_sum]
  -- Regular-representation targets differ (`0` vs `|U ∩ V| ≥ 1`)
  have hRegDiff : (∑ g : (∀ a, G a), R₀ g * L₀ g) ≠ (∑ g : (∀ a, G a), R₁ g * L₁ g) := by
    have hZero : (∑ g : (∀ a, G a), R₀ g * L₀ g) = 0 := Finset.sum_eq_zero fun g _ => by
      dsimp only [R₀, L₀]
      by_cases h1 : (cutElem h r)⁻¹ * g ∈ V
      · have h2 : (cutElem h o)⁻¹ * g ∉ U := fun hU => Set.disjoint_left.mp hDisj hU h1
        simp [h1, h2]
      · simp [h1]
    have hPos : (∑ g : (∀ a, G a), R₁ g * L₁ g) ≠ 0 := by
      have hNat : (∑ g : (∀ a, G a), R₁ g * L₁ g) =
          (((Finset.univ.filter (fun g : (∀ a, G a) => g ∈ U ∧ g ∈ V)).card : ℕ) : K) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        dsimp only [R₁, L₁]; by_cases h1 : g ∈ U <;> by_cases h2 : g ∈ V <;> simp [h1, h2]
      rw [hNat]; apply Nat.cast_ne_zero.mpr
      have h1Mem : (1 : ∀ a, G a) ∈ Finset.univ.filter (fun g : (∀ a, G a) => g ∈ U ∧ g ∈ V) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.one_mem, V.one_mem⟩
      exact (Finset.card_pos.mpr ⟨1, h1Mem⟩).ne'
    rw [hZero]; exact hPos.symm
  -- Extract a separating Fourier block `c`
  have hSumDiff : (∑ c : (∀ a, (B a).Idx), (dotProduct (proj3R c R₀) (proj3L c L₀) -
      dotProduct (proj3R c R₁) (proj3L c L₁))) ≠ 0 := by
    rw [Finset.sum_sub_distrib, hPlanch3 R₀ L₀, hPlanch3 R₁ L₁, ← mul_sub]
    refine mul_ne_zero ?_ (sub_ne_zero.mpr hRegDiff)
    refine Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr ?_
    have := (B a).nonemptyIdx
    exact Fintype.card_ne_zero
  obtain ⟨c, _, hcNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSumDiff
  refine matRepTwin_of_equivariant (K := K) (D := fun a => Fin (B a).dim)
    (fun a => by rw [Fintype.card_fin]; exact (B a).dim_le) P h hInt
    (fun a => (B a).rep (c a)) (proj3L c L₀) (proj3L c L₁) (proj3R c R₀) (proj3R c R₁) ?_ ?_
    (sub_ne_zero.mp hcNe)
  · intro s hs
    rw [← hEquiv3L]
    congr 1; funext g
    dsimp only [L₀, L₁]
    have hMul : (cutElem h o)⁻¹ * g = ((cutElem h o)⁻¹ * cutElem h s) * ((cutElem h s)⁻¹ * g) := by group
    rw [hMul, Subgroup.mul_mem_cancel_left U (Subgroup.subset_closure ⟨s, hs, rfl⟩)]; rfl
  · intro t ht
    rw [← hEquiv3R]
    congr 1; funext g
    dsimp only [R₀, R₁]
    have hMul : (cutElem h r)⁻¹ * g = ((cutElem h r)⁻¹ * cutElem h t) * ((cutElem h t)⁻¹ * g) := by group
    rw [hMul, Subgroup.mul_mem_cancel_left V (Subgroup.subset_closure ⟨t, ht, rfl⟩)]; rfl

/-- General `ZMod m` (`2 ≤ m`) separating gauge yields a scalar (`d = 1`) invertible twin over any
`[Field K] [CharZero K] [IsAlgClosed K]` (in particular `ℂ`). -/
theorem dim1_of_zmodGauge_gen {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {armLen : Fin 3 → ℕ} {m : ℕ} (hm : 2 ≤ m)
    (P : MultiArmThetaProblem 3 armLen) (φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod m)
    (hInt : RespectsIntervals P φ) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hSrc : ∀ s ∈ P.srcPrems, ∑ a : Fin 3, φ a (s a) = ∑ a : Fin 3, φ a (o a))
    (hSnk : ∀ t ∈ P.snkPrems, ∑ a : Fin 3, φ a (t a) = ∑ a : Fin 3, φ a (r a))
    (hSep : ∑ a : Fin 3, φ a (o a) ≠ ∑ a : Fin 3, φ a (r a)) :
    InvTwinLE K P 1 := by
  have : NeZero m := ⟨by omega⟩
  let dDiff : Multiplicative (ZMod m) :=
    Multiplicative.ofAdd ((∑ a : Fin 3, φ a (o a)) - (∑ a : Fin 3, φ a (r a)))
  have hdNe : dDiff ≠ 1 := fun h => hSep (sub_eq_zero.mp (Multiplicative.ofAdd.injective h))
  rcases exists_finCommChar_ne_one (K := K) hdNe with ⟨χ, hχNe⟩
  let hG : ∀ a : Fin 3, Fin (armLen a + 1) → Multiplicative (ZMod m) :=
    fun a k => Multiplicative.ofAdd (φ a k)
  let ρ : ∀ a : Fin 3, Multiplicative (ZMod m) →* Matrix.GeneralLinearGroup (Fin 1) K :=
    fun _ =>
      { toFun := fun g =>
          { val := !![(χ g : K)]
            inv := !![((χ g)⁻¹ : K)]
            val_inv := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
            inv_val := by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
        map_one' := Units.ext <| by ext i j; fin_cases i; fin_cases j; simp
        map_mul' := fun x y => Units.ext <| by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply] }
  let L₁ : (Fin 3 → Fin 1) → K := fun _ => 1
  let R₁ : (Fin 3 → Fin 1) → K := fun _ => 1
  let L₀ : (Fin 3 → Fin 1) → K := fun _ => (χ (Multiplicative.ofAdd (∑ a : Fin 3, φ a (o a))) : K)
  let R₀ : (Fin 3 → Fin 1) → K := fun _ => ((χ (Multiplicative.ofAdd (∑ a : Fin 3, φ a (r a))))⁻¹ : K)
  refine matRepTwin_of_equivariant (K := K) (D := fun _ => Fin 1) (fun _ => by simp) P hG
    (fun iv hiv => congrArg Multiplicative.ofAdd (hInt iv hiv)) ρ L₀ L₁ R₀ R₁ ?_ ?_ ?_
  · intro s hs; funext i
    simp only [multiRectKron, L₀, L₁, ρ, hG, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
    have hUniq : (Finset.univ : Finset (Fin 3 → Fin 1)) = {fun _ => 0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext a; exact Fin.eq_zero (f a)
    rw [hUniq, Finset.sum_singleton, mul_one, ← hSrc s hs]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Fin.eq_zero (i 0), Fin.eq_zero (i 1), Fin.eq_zero (i 2),
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; rfl
  · intro t ht; funext j
    simp only [multiRectKronR, R₀, R₁, ρ, hG, MonoidHom.coe_mk, OneHom.coe_mk, Units.inv_mk]
    have hUniq : (Finset.univ : Finset (Fin 3 → Fin 1)) = {fun _ => 0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext a; exact Fin.eq_zero (f a)
    rw [hUniq, Finset.sum_singleton, one_mul, ← hSnk t ht]
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, Fin.eq_zero (j 0), Fin.eq_zero (j 1), Fin.eq_zero (j 2),
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    simp only [ofAdd_add, map_mul, Units.val_mul, mul_inv_rev]; ring
  · simp only [dotProduct, L₀, L₁, R₀, R₁]
    have hUniq : (Finset.univ : Finset (Fin 3 → Fin 1)) = {fun _ => 0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext a; exact Fin.eq_zero (f a)
    rw [hUniq, Finset.sum_singleton, Finset.sum_singleton, mul_one]
    intro hEq
    apply hχNe; apply Units.ext
    change (χ (Multiplicative.ofAdd ((∑ a, φ a (o a)) - (∑ a, φ a (r a)))) : K) = 1
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, Units.val_mul, mul_comm, Units.val_inv_eq_inv_val]
    exact hEq

/-- Compatible pair embedding of two subgroups `H, K ≤ G` into a finite group `R` with an abelian
subgroup of index `≤ 2`, agreeing on `H ⊓ K` and intersecting *exactly* in `H ⊓ K`. -/
structure CompatiblePairEmbedding {G : Type} [Group G] (H K : Subgroup G) where
  R : Type
  grpR : Group R
  finR : Fintype R
  decR : DecidableEq R
  idxLeTwo : HasIndexLeTwoAbelian R
  ιL : H →* R
  ιR : K →* R
  injL : Function.Injective ιL
  injR : Function.Injective ιR
  agree : ∀ (x : G) (hxH : x ∈ H) (hxK : x ∈ K), ιL ⟨x, hxH⟩ = ιR ⟨x, hxK⟩
  exact_inter : ∀ (x : H) (y : K), ιL x = ιR y → (x : G) = (y : G)

attribute [instance] CompatiblePairEmbedding.grpR CompatiblePairEmbedding.finR CompatiblePairEmbedding.decR

/-- Symmetry of `CompatiblePairEmbedding`. -/
def CompatiblePairEmbedding.symm {G : Type} [Group G] {H K : Subgroup G}
    (E : CompatiblePairEmbedding H K) : CompatiblePairEmbedding K H where
  R := E.R
  grpR := E.grpR
  finR := E.finR
  decR := E.decR
  idxLeTwo := E.idxLeTwo
  ιL := E.ιR
  ιR := E.ιL
  injL := E.injR
  injR := E.injL
  agree := fun x hxK hxH => (E.agree x hxH hxK).symm
  exact_inter := fun x y hEq => (E.exact_inter y x hEq.symm).symm

/-- **Two-Side Replacement Lemma (`18c-groups-projections.md` §1):**
If the left and right coordinate projections `(H_a, K_a)` on every arm admit a
`CompatiblePairEmbedding`, then any invertible separate-hub separating twin with gauge `h`
admits a complex width-`≤ 2` invertible replacement (`InvTwinLE ℂ P 2` and `TwinLE ℂ ... 2`). -/
theorem twoSide_replacement_width_two {armLen : Fin 3 → ℕ}
    {G : Fin 3 → Type} [∀ a, Group (G a)]
    {W Kfield : Type} (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a) (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (ρ : (∀ a : Fin 3, G a) →* Equiv.Perm W) (L₀ L₁ : W) (R₀ R₁ : W → Kfield)
    (hSrc : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, ∀ w : W, R₀ (ρ (cutElem h t) w) = R₁ w)
    (hSep : R₀ L₀ ≠ R₁ L₁)
    (hEmb : ∀ a : Fin 3, Nonempty (CompatiblePairEmbedding
      ((srcSubgroup P h o).map (Pi.evalMonoidHom G a))
      ((snkSubgroup P h r).map (Pi.evalMonoidHom G a)))) :
    InvTwinLE ℂ P 2 ∧ TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 2 := by
  classical
  let E (a : Fin 3) := Classical.choice (hEmb a)
  have hDisj := threeArm_inv_sep_implies_cosets_disjoint P h o r ho hr ρ L₀ L₁ R₀ R₁ hSrc hSnk hSep
  -- Case split: does every arm have a common gauge value between left and right?
  by_cases hCommon : ∀ a : Fin 3, ∃ s₀ ∈ P.srcPrems, ∃ t₀ ∈ P.snkPrems, h a (s₀ a) = h a (t₀ a)
  · -- Normalize each arm by left-multiplying by `(c a)⁻¹`
    let s₀ (a : Fin 3) := (hCommon a).choose
    have hs₀ : ∀ a, s₀ a ∈ P.srcPrems := fun a => (hCommon a).choose_spec.1
    let t₀ (a : Fin 3) := (hCommon a).choose_spec.2.choose
    have ht₀ : ∀ a, t₀ a ∈ P.snkPrems := fun a => (hCommon a).choose_spec.2.choose_spec.1
    have hST : ∀ a, h a (s₀ a a) = h a (t₀ a a) := fun a => (hCommon a).choose_spec.2.choose_spec.2
    let c (a : Fin 3) : G a := h a (s₀ a a)
    let h' : ∀ a : Fin 3, Fin (armLen a + 1) → G a := fun a k => (c a)⁻¹ * h a k
    have hInt' : RespectsIntervals P h' := fun iv hiv => by dsimp only [h']; rw [hInt iv hiv]
    have hSrcSubEq : srcSubgroup P h' o = srcSubgroup P h o := by
      unfold srcSubgroup; congr 1; ext g; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun s => and_congr_right fun _ => ?_
      have hEq : (cutElem h' o)⁻¹ * cutElem h' s = (cutElem h o)⁻¹ * cutElem h s := by
        funext a; simp only [Pi.mul_apply, Pi.inv_apply, cutElem, h']; group
      rw [hEq]
    have hSnkSubEq : snkSubgroup P h' r = snkSubgroup P h r := by
      unfold snkSubgroup; congr 1; ext g; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      have hEq : (cutElem h' r)⁻¹ * cutElem h' t = (cutElem h r)⁻¹ * cutElem h t := by
        funext a; simp only [Pi.mul_apply, Pi.inv_apply, cutElem, h']; group
      rw [hEq]
    have hDisj' : Disjoint (leftCosetSet (cutElem h' o) (srcSubgroup P h' o))
        (leftCosetSet (cutElem h' r) (snkSubgroup P h' r)) := by
      rw [Set.disjoint_left]; intro x hxU hxV
      have hU : c * x ∈ leftCosetSet (cutElem h o) (srcSubgroup P h o) := by
        have hEq : (cutElem h o)⁻¹ * (c * x) = (cutElem h' o)⁻¹ * x := by
          funext a; simp only [Pi.mul_apply, Pi.inv_apply, cutElem, h']; group
        change (cutElem h o)⁻¹ * (c * x) ∈ srcSubgroup P h o
        rw [hEq, ← hSrcSubEq]; exact hxU
      have hV : c * x ∈ leftCosetSet (cutElem h r) (snkSubgroup P h r) := by
        have hEq : (cutElem h r)⁻¹ * (c * x) = (cutElem h' r)⁻¹ * x := by
          funext a; simp only [Pi.mul_apply, Pi.inv_apply, cutElem, h']; group
        change (cutElem h r)⁻¹ * (c * x) ∈ snkSubgroup P h r
        rw [hEq, ← hSnkSubEq]; exact hxV
      exact Set.disjoint_left.mp hDisj hU hV
    let H (a : Fin 3) := (srcSubgroup P h o).map (Pi.evalMonoidHom G a)
    let K (a : Fin 3) := (snkSubgroup P h r).map (Pi.evalMonoidHom G a)
    have hLeftMem : ∀ a (s : ∀ b, Fin (armLen b + 1)), s ∈ P.srcPrems → h' a (s a) ∈ H a := fun a s hs => by
      have hu : ((cutElem h o)⁻¹ * cutElem h (s₀ a))⁻¹ * ((cutElem h o)⁻¹ * cutElem h s) ∈ srcSubgroup P h o :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨s₀ a, hs₀ a, rfl⟩))
          (Subgroup.subset_closure ⟨s, hs, rfl⟩)
      refine Subgroup.mem_map.mpr ⟨_, hu, ?_⟩
      simp only [Pi.evalMonoidHom_apply, Pi.mul_apply, Pi.inv_apply, cutElem, h', c]; group
    have hRightMem : ∀ a (t : ∀ b, Fin (armLen b + 1)), t ∈ P.snkPrems → h' a (t a) ∈ K a := fun a t ht => by
      have hv : ((cutElem h r)⁻¹ * cutElem h (t₀ a))⁻¹ * ((cutElem h r)⁻¹ * cutElem h t) ∈ snkSubgroup P h r :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨t₀ a, ht₀ a, rfl⟩))
          (Subgroup.subset_closure ⟨t, ht, rfl⟩)
      refine Subgroup.mem_map.mpr ⟨_, hv, ?_⟩
      simp only [Pi.evalMonoidHom_apply, Pi.mul_apply, Pi.inv_apply, cutElem, h', c, hST a]; group
    -- Map labels into the recovery groups `R a := (E a).R`
    let hNew : ∀ a : Fin 3, Fin (armLen a + 1) → (E a).R := fun a k =>
      if hxH : h' a k ∈ H a then (E a).ιL ⟨h' a k, hxH⟩
      else if hxK : h' a k ∈ K a then (E a).ιR ⟨h' a k, hxK⟩
      else 1
    have hIntNew : RespectsIntervals P hNew := fun iv hiv => by
      dsimp only [hNew]; rw [hInt' iv hiv]
    have hNewSrc : ∀ a s (hs : s ∈ P.srcPrems), hNew a (s a) = (E a).ιL ⟨h' a (s a), hLeftMem a s hs⟩ := fun a s hs => by
      dsimp only [hNew]; simp [hLeftMem a s hs]
    have hNewSnk : ∀ a t (ht : t ∈ P.snkPrems), hNew a (t a) = (E a).ιR ⟨h' a (t a), hRightMem a t ht⟩ := fun a t ht => by
      dsimp only [hNew]
      by_cases hxH : h' a (t a) ∈ H a
      · simp only [hxH, ↓reduceDIte]; exact (E a).agree _ hxH (hRightMem a t ht)
      · simp only [hxH, ↓reduceDIte, hRightMem a t ht]
    -- Lift new coset intersections back to original cosets
    have hLiftU : ∀ w ∈ srcSubgroup P hNew o,
        ∃ u ∈ srcSubgroup P h' o, ∃ hHu : (∀ a, u a ∈ H a), ∀ a, w a = (E a).ιL ⟨u a, hHu a⟩ := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨s, hs, rfl⟩
        refine ⟨(cutElem h' o)⁻¹ * cutElem h' s, Subgroup.subset_closure ⟨s, hs, rfl⟩,
          fun a => (H a).mul_mem ((H a).inv_mem (hLeftMem a o ho)) (hLeftMem a s hs), fun a => ?_⟩
        simp only [Pi.mul_apply, Pi.inv_apply, cutElem, hNewSrc a o ho, hNewSrc a s hs, ← map_inv, ← map_mul]
        rfl
      | one => exact ⟨1, Subgroup.one_mem _, fun a => (H a).one_mem, fun a => (map_one (E a).ιL).symm⟩
      | mul x y _ _ ihx ihy =>
        rcases ihx with ⟨u₁, hu₁, hH₁, hE₁⟩; rcases ihy with ⟨u₂, hu₂, hH₂, hE₂⟩
        refine ⟨u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, fun a => (H a).mul_mem (hH₁ a) (hH₂ a), fun a => ?_⟩
        simp only [Pi.mul_apply, hE₁ a, hE₂ a, ← map_mul]; rfl
      | inv x _ ihx =>
        rcases ihx with ⟨u, hu, hH, hE⟩
        refine ⟨u⁻¹, Subgroup.inv_mem _ hu, fun a => (H a).inv_mem (hH a), fun a => ?_⟩
        simp only [Pi.inv_apply, hE a, ← map_inv]; rfl
    have hLiftV : ∀ w ∈ snkSubgroup P hNew r,
        ∃ v ∈ snkSubgroup P h' r, ∃ hKv : (∀ a, v a ∈ K a), ∀ a, w a = (E a).ιR ⟨v a, hKv a⟩ := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨t, ht, rfl⟩
        refine ⟨(cutElem h' r)⁻¹ * cutElem h' t, Subgroup.subset_closure ⟨t, ht, rfl⟩,
          fun a => (K a).mul_mem ((K a).inv_mem (hRightMem a r hr)) (hRightMem a t ht), fun a => ?_⟩
        simp only [Pi.mul_apply, Pi.inv_apply, cutElem, hNewSnk a r hr, hNewSnk a t ht, ← map_inv, ← map_mul]
        rfl
      | one => exact ⟨1, Subgroup.one_mem _, fun a => (K a).one_mem, fun a => (map_one (E a).ιR).symm⟩
      | mul x y _ _ ihx ihy =>
        rcases ihx with ⟨v₁, hv₁, hK₁, hE₁⟩; rcases ihy with ⟨v₂, hv₂, hK₂, hE₂⟩
        refine ⟨v₁ * v₂, Subgroup.mul_mem _ hv₁ hv₂, fun a => (K a).mul_mem (hK₁ a) (hK₂ a), fun a => ?_⟩
        simp only [Pi.mul_apply, hE₁ a, hE₂ a, ← map_mul]; rfl
      | inv x _ ihx =>
        rcases ihx with ⟨v, hv, hK, hE⟩
        refine ⟨v⁻¹, Subgroup.inv_mem _ hv, fun a => (K a).inv_mem (hK a), fun a => ?_⟩
        simp only [Pi.inv_apply, hE a, ← map_inv]; rfl
    have hDisjNew : Disjoint (leftCosetSet (cutElem hNew o) (srcSubgroup P hNew o))
        (leftCosetSet (cutElem hNew r) (snkSubgroup P hNew r)) := by
      rw [Set.disjoint_left]; intro z hzU hzV
      rcases hLiftU ((cutElem hNew o)⁻¹ * z) hzU with ⟨u, hu, hHu, hEu⟩
      rcases hLiftV ((cutElem hNew r)⁻¹ * z) hzV with ⟨v, hv, hKv, hEv⟩
      let xOrig : ∀ a, G a := fun a => h' a (o a) * u a
      let yOrig : ∀ a, G a := fun a => h' a (r a) * v a
      have hxy : xOrig = yOrig := funext fun a => by
        have hz1 : z a = (E a).ιL ⟨xOrig a, (H a).mul_mem (hLeftMem a o ho) (hHu a)⟩ := by
          have h1 := hEu a
          simp only [Pi.mul_apply, Pi.inv_apply, cutElem] at h1
          calc z a = hNew a (o a) * ((hNew a (o a))⁻¹ * z a) := by group
            _ = (E a).ιL ⟨h' a (o a), hLeftMem a o ho⟩ * (E a).ιL ⟨u a, hHu a⟩ := by rw [h1, hNewSrc a o ho]
            _ = (E a).ιL ⟨xOrig a, (H a).mul_mem (hLeftMem a o ho) (hHu a)⟩ := by rw [← map_mul]; rfl
        have hz2 : z a = (E a).ιR ⟨yOrig a, (K a).mul_mem (hRightMem a r hr) (hKv a)⟩ := by
          have h2 := hEv a
          simp only [Pi.mul_apply, Pi.inv_apply, cutElem] at h2
          calc z a = hNew a (r a) * ((hNew a (r a))⁻¹ * z a) := by group
            _ = (E a).ιR ⟨h' a (r a), hRightMem a r hr⟩ * (E a).ιR ⟨v a, hKv a⟩ := by rw [h2, hNewSnk a r hr]
            _ = (E a).ιR ⟨yOrig a, (K a).mul_mem (hRightMem a r hr) (hKv a)⟩ := by rw [← map_mul]; rfl
        exact (E a).exact_inter _ _ (hz1.symm.trans hz2)
      have hxInU : xOrig ∈ leftCosetSet (cutElem h' o) (srcSubgroup P h' o) := by
        change (cutElem h' o)⁻¹ * xOrig ∈ srcSubgroup P h' o
        have hEq : (cutElem h' o)⁻¹ * xOrig = u := funext fun a => by simp [xOrig, cutElem]
        rwa [hEq]
      have hxInV : xOrig ∈ leftCosetSet (cutElem h' r) (snkSubgroup P h' r) := by
        rw [hxy]
        change (cutElem h' r)⁻¹ * yOrig ∈ snkSubgroup P h' r
        have hEq : (cutElem h' r)⁻¹ * yOrig = v := funext fun a => by simp [yOrig, cutElem]
        rwa [hEq]
      exact Set.disjoint_left.mp hDisj' hxInU hxInV
    have hInv2 := fourier_block_width_two (K := ℂ) (G := fun a => (E a).R)
      (fun a => (E a).idxLeTwo) P hNew hIntNew o r hDisjNew
    exact ⟨hInv2, hInv2.toTwinLE⟩
  · -- Some arm `a₀` has completely disjoint left and right gauge values: scalar `ZMod 2` separator!
    push Not at hCommon
    rcases hCommon with ⟨a₀, ha₀⟩
    let φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod 2 := fun a k =>
      if a = a₀ then (if ∃ s ∈ P.srcPrems, h a k = h a (s a) then 0 else 1) else 0
    have hIntφ : RespectsIntervals P φ := fun iv hiv => by
      dsimp only [φ]; rw [hInt iv hiv]
    have hSum : ∀ (c : ∀ a, Fin (armLen a + 1)), ∑ a : Fin 3, φ a (c a) = φ a₀ (c a₀) := fun c => by
      rw [Finset.sum_eq_single a₀]
      · intro a _ hne; simp [φ, hne]
      · intro h'; exact absurd (Finset.mem_univ a₀) h'
    have hSrcφ : ∀ s ∈ P.srcPrems, ∑ a : Fin 3, φ a (s a) = ∑ a : Fin 3, φ a (o a) := fun s hs => by
      rw [hSum s, hSum o]; dsimp only [φ]
      simp only [↓reduceIte, show ∃ s' ∈ P.srcPrems, h a₀ (s a₀) = h a₀ (s' a₀) from ⟨s, hs, rfl⟩,
        show ∃ s' ∈ P.srcPrems, h a₀ (o a₀) = h a₀ (s' a₀) from ⟨o, ho, rfl⟩]
    have hSnkφ : ∀ t ∈ P.snkPrems, ∑ a : Fin 3, φ a (t a) = ∑ a : Fin 3, φ a (r a) := fun t ht => by
      rw [hSum t, hSum r]; dsimp only [φ]
      have h1 : ¬ ∃ s' ∈ P.srcPrems, h a₀ (t a₀) = h a₀ (s' a₀) := fun ⟨s', hs', hEq⟩ => ha₀ s' hs' t ht hEq.symm
      have h2 : ¬ ∃ s' ∈ P.srcPrems, h a₀ (r a₀) = h a₀ (s' a₀) := fun ⟨s', hs', hEq⟩ => ha₀ s' hs' r hr hEq.symm
      simp [h1, h2]
    have hSepφ : ∑ a : Fin 3, φ a (o a) ≠ ∑ a : Fin 3, φ a (r a) := by
      rw [hSum o, hSum r]; dsimp only [φ]
      have h1 : ∃ s' ∈ P.srcPrems, h a₀ (o a₀) = h a₀ (s' a₀) := ⟨o, ho, rfl⟩
      have h2 : ¬ ∃ s' ∈ P.srcPrems, h a₀ (r a₀) = h a₀ (s' a₀) := fun ⟨s', hs', hEq⟩ => ha₀ s' hs' r hr hEq.symm
      simp [h1, h2]
    have hInv1 := dim1_of_zmodGauge_gen (K := ℂ) (m := 2) le_rfl P φ hIntφ o r hSrcφ hSnkφ hSepφ
    exact ⟨hInv1.mono (by omega), (hInv1.mono (by omega)).toTwinLE⟩

end FourierBlockCollapse

/-! ==========================================================================
## Part 3 — Abelian Pushout & Proper-Projection Width-2 Collapse for `SL(2,3)`
========================================================================== -/

section SL23ProperProj

/-- **Abelian Pushout (`18c-groups-projections.md` §2):**
Any two finite abelian subgroups `H, K ≤ G` embed into their finite abelian pushout
`(H × K) ⧸ {(h, k) | h * k = 1}`, agreeing on `H ⊓ K` and intersecting *exactly* there. -/
noncomputable def compatiblePairEmbedding_of_abelian {G : Type} [Group G] [Fintype G]
    (H K : Subgroup G)
    (hHAb : ∀ a b : H, a * b = b * a) (hKAb : ∀ a b : K, a * b = b * a) :
    CompatiblePairEmbedding H K := by
  classical
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := hHAb }
  letI : CommGroup K := { (inferInstance : Group K) with mul_comm := hKAb }
  let N : Subgroup (H × K) :=
    { carrier := { p : H × K | (p.1 : G) * (p.2 : G) = 1 }
      one_mem' := by simp
      mul_mem' := fun {p q} hp hq => by
        change (p.1 : G) * (q.1 : G) * ((p.2 : G) * (q.2 : G)) = 1
        have hComm : (p.2 : G) * (q.2 : G) = (q.2 : G) * (p.2 : G) :=
          congrArg Subtype.val (hKAb p.2 q.2)
        rw [hComm]
        calc (p.1 : G) * (q.1 : G) * ((q.2 : G) * (p.2 : G))
            = (p.1 : G) * ((q.1 : G) * (q.2 : G)) * (p.2 : G) := by group
          _ = (p.1 : G) * 1 * (p.2 : G) := by rw [hq]
          _ = 1 := by rw [mul_one]; exact hp
      inv_mem' := fun {p} hp => by
        change (p.1 : G)⁻¹ * (p.2 : G)⁻¹ = 1
        have h1 : (p.2 : G) = (p.1 : G)⁻¹ := eq_inv_of_mul_eq_one_right hp
        rw [h1, inv_inv, inv_mul_cancel] }
  let R := (H × K) ⧸ N
  haveI : Finite R := Finite.of_surjective (QuotientGroup.mk : H × K → R) Quotient.mk_surjective
  letI : Fintype R := Fintype.ofFinite R
  let ιL : H →* R := (QuotientGroup.mk' N).comp (MonoidHom.inl H K)
  let ιR : K →* R := (QuotientGroup.mk' N).comp (MonoidHom.inr H K)
  refine
    { R := R
      grpR := inferInstance
      finR := inferInstance
      decR := inferInstance
      idxLeTwo := hasIndexLeTwoAbelian_of_comm
      ιL := ιL
      ιR := ιR
      injL := fun x y hEq => by
        have hMem : (x, (1 : K))⁻¹ * (y, (1 : K)) ∈ N := QuotientGroup.eq.mp hEq
        change (x : G)⁻¹ * (y : G) * (1⁻¹ * 1) = 1 at hMem
        simp only [inv_one, mul_one] at hMem
        exact Subtype.ext (inv_mul_eq_one.mp hMem)
      injR := fun x y hEq => by
        have hMem : ((1 : H), x)⁻¹ * ((1 : H), y) ∈ N := QuotientGroup.eq.mp hEq
        change (1⁻¹ * 1 : G) * ((x : G)⁻¹ * (y : G)) = 1 at hMem
        simp only [inv_one, mul_one, one_mul] at hMem
        exact Subtype.ext (inv_mul_eq_one.mp hMem)
      agree := fun x hxH hxK => by
        apply QuotientGroup.eq.mpr
        change (x⁻¹ * 1 : G) * (1⁻¹ * x) = 1; group
      exact_inter := fun x y hEq => by
        have hMem : (x, (1 : K))⁻¹ * ((1 : H), y) ∈ N := QuotientGroup.eq.mp hEq
        change ((x : G)⁻¹ * 1) * (1⁻¹ * (y : G)) = 1 at hMem
        simp only [mul_one, inv_one, one_mul] at hMem
        exact inv_mul_eq_one.mp hMem }

/-- `SL(2, 3)` realized as `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`. -/
abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private abbrev SL23Tuple :=
  { t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 }

private def sl23EquivTuple : SL23 ≃ SL23Tuple where
  toFun g := ⟨(g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1), by
    have hd := g.2; rw [Matrix.det_fin_two] at hd; exact hd⟩
  invFun t := ⟨!![t.1.1, t.1.2.1; t.1.2.2.1, t.1.2.2.2], by
    rw [Matrix.det_fin_two]; exact t.2⟩
  left_inv g := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv t := by
    apply Subtype.ext; rcases t with ⟨⟨a, b, c, d⟩, h⟩; rfl

private def mulT (x y : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private lemma sl23EquivTuple_mul (x y : SL23) :
    (sl23EquivTuple (x * y)).1 = mulT (sl23EquivTuple x).1 (sl23EquivTuple y).1 := by
  change (((x * y).1 0 0, (x * y).1 0 1, (x * y).1 1 0, (x * y).1 1 1) :
      ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) =
    mulT (x.1 0 0, x.1 0 1, x.1 1 0, x.1 1 1) (y.1 0 0, y.1 0 1, y.1 1 0, y.1 1 1)
  simp only [mulT, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sl23EquivTuple_one : (sl23EquivTuple 1).1 = (1, 0, 0, 1) := rfl

private lemma sl23_eq_iff_tuple (x y : SL23) : x = y ↔ (sl23EquivTuple x).1 = (sl23EquivTuple y).1 :=
  ⟨fun h => by rw [h], fun h => sl23EquivTuple.injective (Subtype.ext h)⟩

private lemma sl23_pow2_tuple (x : SL23) :
    (sl23EquivTuple (x ^ 2)).1 = mulT (sl23EquivTuple x).1 (sl23EquivTuple x).1 := by
  rw [sq, sl23EquivTuple_mul]

private lemma sl23_pow3_tuple (x : SL23) :
    (sl23EquivTuple (x ^ 3)).1 = mulT (mulT (sl23EquivTuple x).1 (sl23EquivTuple x).1) (sl23EquivTuple x).1 := by
  rw [pow_succ, sl23EquivTuple_mul, sl23_pow2_tuple]

private lemma sl23_pow4_tuple (x : SL23) :
    (sl23EquivTuple (x ^ 4)).1 = mulT (mulT (sl23EquivTuple x).1 (sl23EquivTuple x).1)
      (mulT (sl23EquivTuple x).1 (sl23EquivTuple x).1) := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, sl23EquivTuple_mul, sl23_pow2_tuple]

private lemma sl23_pow6_tuple (x : SL23) :
    (sl23EquivTuple (x ^ 6)).1 = mulT (sl23EquivTuple (x ^ 3)).1 (sl23EquivTuple (x ^ 3)).1 := by
  rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, sl23EquivTuple_mul]

private lemma sl23_pow8_tuple (x : SL23) :
    (sl23EquivTuple (x ^ 8)).1 = mulT (sl23EquivTuple (x ^ 4)).1 (sl23EquivTuple (x ^ 4)).1 := by
  rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, sl23EquivTuple_mul]

/-- The unique central involution `-I ∈ SL(2,3)`. -/
def negOneSL23 : SL23 := ⟨!![(2 : ZMod 3), 0; 0, 2], by rw [Matrix.det_fin_two]; decide⟩

private lemma sl23EquivTuple_negOne : (sl23EquivTuple negOneSL23).1 = (2, 0, 0, 2) := rfl

lemma card_SL23 : Fintype.card SL23 = 24 := by
  rw [Fintype.card_congr sl23EquivTuple]; decide

lemma negOneSL23_ne_one : negOneSL23 ≠ 1 := by
  rw [ne_eq, sl23_eq_iff_tuple, sl23EquivTuple_negOne, sl23EquivTuple_one]; decide

lemma negOneSL23_sq : negOneSL23 ^ 2 = 1 := by
  rw [sl23_eq_iff_tuple, sl23_pow2_tuple, sl23EquivTuple_negOne, sl23EquivTuple_one]; decide

lemma negOneSL23_central (g : SL23) : negOneSL23 * g = g * negOneSL23 := by
  rw [sl23_eq_iff_tuple, sl23EquivTuple_mul, sl23EquivTuple_mul, sl23EquivTuple_negOne]
  generalize sl23EquivTuple g = t; revert t; decide

lemma sl23_unique_involution (g : SL23) (h : g ^ 2 = 1) : g = 1 ∨ g = negOneSL23 := by
  rw [sl23_eq_iff_tuple, sl23_pow2_tuple, sl23EquivTuple_one] at h
  rw [sl23_eq_iff_tuple, sl23_eq_iff_tuple, sl23EquivTuple_one, sl23EquivTuple_negOne]
  generalize sl23EquivTuple g = t at h ⊢; revert t h; decide

lemma sl23_pow8_imp_pow4 (g : SL23) (h : g ^ 8 = 1) : g ^ 4 = 1 := by
  rw [sl23_eq_iff_tuple, sl23_pow8_tuple, sl23_pow4_tuple, sl23EquivTuple_one] at h
  rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one]
  generalize sl23EquivTuple g = t at h ⊢; revert t h; decide

lemma sl23_pow3_of_pow6 (g : SL23) (h : g ^ 6 = 1) : (g ^ 3) ^ 4 = 1 := by
  rw [sl23_eq_iff_tuple, sl23_pow6_tuple, sl23_pow3_tuple, sl23EquivTuple_one] at h
  rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23_pow3_tuple, sl23EquivTuple_one]
  generalize sl23EquivTuple g = t at h ⊢; revert t h; decide

/-- The unique Sylow 2-subgroup `Q₈ = { g ∈ SL(2,3) | g⁴ = 1 }` of order 8. -/
def Q8_SL23 : Subgroup SL23 where
  carrier := { g : SL23 | g ^ 4 = 1 }
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change (a * b) ^ 4 = 1
    change a ^ 4 = 1 at ha; change b ^ 4 = 1 at hb
    rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_mul, sl23EquivTuple_one]
    rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one] at ha hb
    generalize sl23EquivTuple a = ta at ha ⊢
    generalize sl23EquivTuple b = tb at hb ⊢
    revert ta tb ha hb; decide
  inv_mem' := fun {a} ha => by change (a⁻¹) ^ 4 = 1; rw [inv_pow, ha, inv_one]

private lemma card_Q8_SL23Tuple :
    Fintype.card { t : SL23Tuple // mulT (mulT t.1 t.1) (mulT t.1 t.1) = (1, 0, 0, 1) } = 8 := by
  decide

open scoped Classical in
lemma card_Q8_SL23 : Fintype.card Q8_SL23 = 8 := by
  let e : Q8_SL23 ≃ { t : SL23Tuple // mulT (mulT t.1 t.1) (mulT t.1 t.1) = (1, 0, 0, 1) } :=
    { toFun := fun g => ⟨sl23EquivTuple g.1, by
        have h := g.2; change g.1 ^ 4 = 1 at h
        rwa [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one] at h⟩
      invFun := fun t => ⟨sl23EquivTuple.symm t.1, by
        change (sl23EquivTuple.symm t.1) ^ 4 = 1
        rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one, Equiv.apply_symm_apply]
        exact t.2⟩
      left_inv := fun g => Subtype.ext (sl23EquivTuple.symm_apply_apply g.1)
      right_inv := fun t => Subtype.ext (sl23EquivTuple.apply_symm_apply t.1) }
  rw [Fintype.card_congr e, card_Q8_SL23Tuple]

lemma negOneSL23_mem_Q8 : negOneSL23 ∈ Q8_SL23 := by
  change negOneSL23 ^ 4 = 1
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, negOneSL23_sq, one_pow]

private def iSL23 : SL23 := ⟨!![(0 : ZMod 3), 2; 1, 0], by rw [Matrix.det_fin_two]; decide⟩

private lemma iSL23_mem_Q8 : iSL23 ∈ Q8_SL23 := by
  change iSL23 ^ 4 = 1
  rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one]; decide

private def jSL23 : SL23 := ⟨!![(1 : ZMod 3), 1; 1, 2], by rw [Matrix.det_fin_two]; decide⟩

private lemma jSL23_mem_Q8 : jSL23 ∈ Q8_SL23 := by
  change jSL23 ^ 4 = 1
  rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one]; decide

/-- `Q₈ ≤ SL(2,3)` has an abelian (cyclic of order 4) subgroup of index 2. -/
lemma q8_SL23_hasIndexLeTwoAbelian : HasIndexLeTwoAbelian Q8_SL23 := by
  let iQ : Q8_SL23 := ⟨iSL23, iSL23_mem_Q8⟩
  let jQ : Q8_SL23 := ⟨jSL23, jSL23_mem_Q8⟩
  let C4 : Subgroup Q8_SL23 := Subgroup.zpowers iQ
  have hC4Ab : ∀ a b : C4, a * b = b * a := fun a b => by
    rcases Subgroup.mem_zpowers_iff.mp a.2 with ⟨m, hm⟩
    rcases Subgroup.mem_zpowers_iff.mp b.2 with ⟨n, hn⟩
    apply Subtype.ext; change a.1 * b.1 = b.1 * a.1
    rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
  have hiPow : ∀ x : Q8_SL23, x ∈ C4 ↔ x.1 = 1 ∨ x.1 = iSL23 ∨ x.1 = negOneSL23 ∨ x.1 = iSL23 ^ 3 := fun x => by
    have hi4 : iQ ^ (4 : ℕ) = 1 := Subtype.ext iSL23_mem_Q8
    have hi2 : iSL23 ^ 2 = negOneSL23 := by
      rw [sl23_eq_iff_tuple, sl23_pow2_tuple, sl23EquivTuple_negOne]; decide
    constructor
    · intro hx
      rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, hk⟩
      have hRem : iQ ^ k = iQ ^ (k % 4).toNat := by
        have hDiv := (Int.mul_ediv_add_emod k 4).symm
        have hi4z : iQ ^ (4 : ℤ) = 1 := by exact_mod_cast hi4
        conv_lhs => rw [hDiv, zpow_add, zpow_mul, hi4z, one_zpow, one_mul]
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
      rw [hRem] at hk
      have hLt : (k % 4).toNat < 4 := by have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4); omega
      interval_cases h : (k % 4).toNat
      · left; exact (congrArg Subtype.val hk).symm
      · right; left; exact (congrArg Subtype.val hk).symm.trans (by simp [iQ])
      · right; right; left; exact (congrArg Subtype.val hk).symm.trans (by simp [iQ, hi2])
      · right; right; right; exact (congrArg Subtype.val hk).symm
    · rintro (h | h | h | h)
      · rw [show x = 1 from Subtype.ext h]; exact C4.one_mem
      · rw [show x = iQ from Subtype.ext h]; exact Subgroup.mem_zpowers iQ
      · have hEq : x = iQ ^ (2 : ℕ) := Subtype.ext (h.trans hi2.symm)
        rw [hEq]; exact C4.pow_mem (Subgroup.mem_zpowers iQ) 2
      · have hEq : x = iQ ^ (3 : ℕ) := Subtype.ext h
        rw [hEq]; exact C4.pow_mem (Subgroup.mem_zpowers iQ) 3
  refine ⟨C4, hC4Ab, Or.inr ⟨jQ, ?_, ?_⟩⟩
  · rw [hiPow]; rintro (h | h | h | h) <;>
    · rw [sl23_eq_iff_tuple] at h; revert h; decide
  · intro g
    rw [hiPow, hiPow]
    have hgj : (jQ⁻¹ * g).1 = jSL23 ^ 3 * g.1 := by
      have hj4 : jSL23 ^ 4 = 1 := jSL23_mem_Q8
      have hjInv : jSL23⁻¹ = jSL23 ^ 3 := by
        apply mul_left_cancel (a := jSL23)
        rw [mul_inv_cancel, ← pow_succ', hj4]
      exact congrArg (· * g.1) hjInv
    rw [hgj]
    have hg4 : g.1 ^ 4 = 1 := g.2
    rw [sl23_eq_iff_tuple, sl23_pow4_tuple, sl23EquivTuple_one] at hg4
    simp only [sl23_eq_iff_tuple, sl23EquivTuple_mul, sl23_pow3_tuple, sl23EquivTuple_one, sl23EquivTuple_negOne]
    generalize sl23EquivTuple g.1 = t at hg4 ⊢
    revert t hg4; decide

private def sl23SqUnionFinset : Finset SL23Tuple :=
  Finset.univ.filter fun t =>
    (∃ u : SL23Tuple, mulT u.1 u.1 = t.1) ∨
    (∃ u : SL23Tuple, mulT (2, 0, 0, 2) (mulT u.1 u.1) = t.1)

private lemma card_sl23SqUnionFinset : sl23SqUnionFinset.card = 18 := by decide

private lemma iSL23_sq_eq_negOne : iSL23 ^ 2 = negOneSL23 := by
  rw [sl23_eq_iff_tuple, sl23_pow2_tuple, sl23EquivTuple_negOne]; decide

section SL23Subgroups
open scoped Classical

/-- `SL(2,3)` has NO subgroup of order 12. -/
lemma sl23_no_subgroup_card_12 {H : Subgroup SL23} : Fintype.card H ≠ 12 := by
  intro hCard
  have hIdx : H.index = 2 := by
    have hMul := H.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCard, card_SL23] at hMul; omega
  have hSq : ∀ x : SL23, x ^ 2 ∈ H := fun x => by
    by_cases hx : x ∈ H
    · rw [sq]; exact H.mul_mem hx hx
    · have hNotInv : x⁻¹ ∉ H := fun h => hx (inv_inv x ▸ H.inv_mem h)
      have hTwo : Fintype.card (SL23 ⧸ H) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact hIdx
      let q1 : SL23 ⧸ H := QuotientGroup.mk (1 : SL23)
      have hNe1 : QuotientGroup.mk (s := H) x ≠ q1 := fun h =>
        hNotInv (by simpa [q1] using QuotientGroup.eq.mp h)
      have hNe2 : QuotientGroup.mk (s := H) x⁻¹ ≠ q1 := fun h =>
        hx (by simpa [q1] using QuotientGroup.eq.mp h)
      have hSame : QuotientGroup.mk (s := H) x⁻¹ = QuotientGroup.mk (s := H) x := by
        have hSub : (Finset.univ : Finset (SL23 ⧸ H)) = {q1, QuotientGroup.mk x} :=
          (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hTwo, Finset.card_pair hNe1.symm])).symm
        have hMem : QuotientGroup.mk (s := H) x⁻¹ ∈ ({q1, QuotientGroup.mk x} : Finset (SL23 ⧸ H)) :=
          hSub ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
        exact hMem.resolve_left hNe2
      have hM : (x⁻¹)⁻¹ * x ∈ H := QuotientGroup.eq.mp hSame
      simpa [sq] using hM
  have hNeg1 : negOneSL23 ∈ H := by
    have h := hSq iSL23
    rwa [iSL23_sq_eq_negOne] at h
  -- Count elements of the form `x^2` or `negOneSL23 * x^2`: there are 18 of them, all in `H`!
  have hSCard : sl23SqUnionFinset.card = 18 := card_sl23SqUnionFinset
  have hSInH : ∀ t ∈ sl23SqUnionFinset, sl23EquivTuple.symm t ∈ H := fun t ht => by
    rcases (Finset.mem_filter.mp ht).2 with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hEq : (sl23EquivTuple.symm u) ^ 2 = sl23EquivTuple.symm t := by
        rw [sl23_eq_iff_tuple, sl23_pow2_tuple, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hu
      exact hEq ▸ hSq (sl23EquivTuple.symm u)
    · have hEq : negOneSL23 * (sl23EquivTuple.symm u) ^ 2 = sl23EquivTuple.symm t := by
        rw [sl23_eq_iff_tuple, sl23EquivTuple_mul, sl23_pow2_tuple, sl23EquivTuple_negOne,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hu
      exact hEq ▸ H.mul_mem hNeg1 (hSq (sl23EquivTuple.symm u))
  have hLe : sl23SqUnionFinset.card ≤ Fintype.card H := by
    have hInj : Function.Injective (fun t : sl23SqUnionFinset => (⟨sl23EquivTuple.symm t.1, hSInH t.1 t.2⟩ : H)) :=
      fun t₁ t₂ hEq => Subtype.ext (sl23EquivTuple.symm.injective (congrArg Subtype.val hEq))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hInj
  omega

/-- Every proper subgroup `H < SL(2,3)` is either contained in `Q₈`, or cyclic of order 3 or 6. -/
lemma sl23_proper_subgroup_classify {H : Subgroup SL23} (hNe : H ≠ ⊤) :
    H ≤ Q8_SL23 ∨ (Fintype.card H = 3 ∨ Fintype.card H = 6) ∧ (∀ a b : H, a * b = b * a) := by
  have hDvd : Fintype.card H ∣ 24 := by
    have h := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_SL23] at h; exact h
  have hLt : Fintype.card H < 24 := by
    by_contra hGe
    have hEq : Fintype.card H = 24 := le_antisymm (Nat.le_of_dvd (by decide) hDvd) (by omega)
    exact hNe (Subgroup.eq_top_of_card_eq H (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hEq, card_SL23]))
  have hNe12 : Fintype.card H ≠ 12 := sl23_no_subgroup_card_12
  have hCases : Fintype.card H ∣ 8 ∨ Fintype.card H = 3 ∨ Fintype.card H = 6 := by
    rcases hDvd with ⟨k, hk⟩
    have hkPos : 1 < k := by
      have : Fintype.card H > 0 := Fintype.card_pos; nlinarith
    have hkLe : k ≤ 24 := by
      have : Fintype.card H ≥ 1 := Fintype.card_pos; nlinarith
    interval_cases k <;> first
      | omega
      | (right; left; omega)
      | (right; right; omega)
      | (left; exact ⟨1, by omega⟩)
      | (left; exact ⟨2, by omega⟩)
      | (left; exact ⟨4, by omega⟩)
      | (left; exact ⟨8, by omega⟩)
  rcases hCases with hDvd8 | h3 | h6
  · left; intro g hg
    change g ^ 4 = 1
    apply sl23_pow8_imp_pow4
    have hPowH : (⟨g, hg⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
    rcases hDvd8 with ⟨m, hm⟩
    have hPow8 : (⟨g, hg⟩ : H) ^ 8 = 1 := by rw [hm, pow_mul, hPowH, one_pow]
    exact congrArg Subtype.val hPow8
  · right; refine ⟨Or.inl h3, fun a b => ?_⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨g, hgOrd⟩ := exists_prime_orderOf_dvd_card (G := H) 3 (by rw [h3])
    have hGen : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, h3, hgOrd])
    rcases Subgroup.mem_zpowers_iff.mp (hGen ▸ Subgroup.mem_top a) with ⟨m, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp (hGen ▸ Subgroup.mem_top b) with ⟨n, rfl⟩
    rw [← zpow_add, add_comm, zpow_add]
  · right; refine ⟨Or.inr h6, fun a b => ?_⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨z, hzOrd⟩ := exists_prime_orderOf_dvd_card (G := H) 2 (by rw [h6]; decide)
    obtain ⟨c, hcOrd⟩ := exists_prime_orderOf_dvd_card (G := H) 3 (by rw [h6]; decide)
    have hzNeg : z.1 = negOneSL23 := by
      have hz2 : z.1 ^ 2 = 1 :=
        congrArg Subtype.val ((congrArg (z ^ ·) hzOrd.symm).trans (pow_orderOf_eq_one z))
      have hzNe1 : z.1 ≠ 1 := fun h1 => by
        have : orderOf z = 1 := orderOf_eq_one_iff.mpr (Subtype.ext h1); omega
      exact (sl23_unique_involution z.1 hz2).resolve_left hzNe1
    have hzc : z * c = c * z := Subtype.ext (by change z.1 * c.1 = c.1 * z.1; rw [hzNeg]; exact negOneSL23_central c.1)
    have hOrdZC : orderOf (z * c) = 6 := by
      have hCop : Nat.Coprime (orderOf z) (orderOf c) := by rw [hzOrd, hcOrd]; decide
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime hzc hCop, hzOrd, hcOrd]
    have hGen : Subgroup.zpowers (z * c) = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, h6, hOrdZC])
    rcases Subgroup.mem_zpowers_iff.mp (hGen ▸ Subgroup.mem_top a) with ⟨m, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp (hGen ▸ Subgroup.mem_top b) with ⟨n, rfl⟩
    rw [← zpow_add, add_comm, zpow_add]

/-- Every pair `(H, K)` of proper subgroups of `SL(2,3)` admits a `CompatiblePairEmbedding` into a
finite group with an abelian subgroup of index `≤ 2`. -/
lemma sl23_proper_pair_embedding {H K : Subgroup SL23}
    (hH : H ≠ ⊤) (hK : K ≠ ⊤) : Nonempty (CompatiblePairEmbedding H K) := by
  have hHQK : ∀ (A B : Subgroup SL23), A ≤ Q8_SL23 →
      (Fintype.card B = 3 ∨ Fintype.card B = 6) → (∀ a b : B, a * b = b * a) →
      CompatiblePairEmbedding A B := fun A B hAQ hBCard hBAb => by
    letI : CommGroup B := { (inferInstance : Group B) with mul_comm := hBAb }
    have hB6 : ∀ y : B, y ^ 6 = 1 := fun y => by
      rcases hBCard with h3 | h6
      · have h3p : y ^ 3 = 1 := (congrArg (y ^ ·) h3.symm).trans pow_card_eq_one
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3p, one_pow]
      · exact (congrArg (y ^ ·) h6.symm).trans pow_card_eq_one
    have hY3Q8 : ∀ y : B, y.1 ^ 3 ∈ Q8_SL23 := fun y => by
      change (y.1 ^ 3) ^ 4 = 1
      exact sl23_pow3_of_pow6 y.1 (congrArg Subtype.val (hB6 y))
    let ιL : A →* Q8_SL23 × B :=
      { toFun := fun x => (⟨x.1, hAQ x.2⟩, 1)
        map_one' := rfl
        map_mul' := fun _ _ => by ext <;> simp }
    let ιR : B →* Q8_SL23 × B :=
      { toFun := fun y => (⟨y.1 ^ 3, hY3Q8 y⟩, y ^ 2)
        map_one' := by ext <;> simp
        map_mul' := fun y₁ y₂ => by
          apply Prod.ext
          · apply Subtype.ext; change (y₁.1 * y₂.1) ^ 3 = y₁.1 ^ 3 * y₂.1 ^ 3
            exact congrArg Subtype.val (mul_pow y₁ y₂ 3)
          · exact mul_pow y₁ y₂ 2 }
    refine
      { R := Q8_SL23 × B
        grpR := inferInstance
        finR := inferInstance
        decR := inferInstance
        idxLeTwo := hasIndexLeTwoAbelian_prod_comm q8_SL23_hasIndexLeTwoAbelian
        ιL := ιL
        ιR := ιR
        injL := fun x₁ x₂ hEq => Subtype.ext (congrArg (fun p : Q8_SL23 × B => p.1.1) hEq)
        injR := fun y₁ y₂ hEq => by
          have h3 : y₁ ^ 3 = y₂ ^ 3 := Subtype.ext (congrArg (fun p : Q8_SL23 × B => p.1.1) hEq)
          have h2 : y₁ ^ 2 = y₂ ^ 2 := congrArg Prod.snd hEq
          have hStep : ∀ y : B, y = y ^ 3 * (y ^ 2)⁻¹ := fun y => by group
          rw [hStep y₁, hStep y₂, h3, h2]
        agree := fun x hxA hxB => by
          have hQ : x ^ 4 = 1 := hAQ hxA
          have h6 : x ^ 6 = 1 := congrArg Subtype.val (hB6 ⟨x, hxB⟩)
          have h2 : x ^ 2 = 1 := by
            have hE : x ^ 2 = x ^ 6 * (x ^ 4)⁻¹ := by group
            rw [hE, h6, hQ, inv_one, mul_one]
          apply Prod.ext
          · apply Subtype.ext; change x = x ^ 3
            rw [show x ^ 3 = x * x ^ 2 by group, h2, mul_one]
          · apply Subtype.ext; change (1 : SL23) = x ^ 2; exact h2.symm
        exact_inter := fun x y hEq => by
          have h3 : x.1 = y.1 ^ 3 := congrArg (fun p : Q8_SL23 × B => p.1.1) hEq
          have h2 : (1 : SL23) = y.1 ^ 2 := congrArg (fun p : Q8_SL23 × B => p.2.1) hEq
          rw [h3, show y.1 ^ 3 = y.1 * y.1 ^ 2 by group, ← h2, mul_one] }
  rcases sl23_proper_subgroup_classify hH with hHQ | ⟨hHC, hHAb⟩
  · rcases sl23_proper_subgroup_classify hK with hKQ | ⟨hKC, hKAb⟩
    · exact ⟨{ R := Q8_SL23
               grpR := inferInstance
               finR := inferInstance
               decR := inferInstance
               idxLeTwo := q8_SL23_hasIndexLeTwoAbelian
               ιL := Subgroup.inclusion hHQ
               ιR := Subgroup.inclusion hKQ
               injL := Subgroup.inclusion_injective hHQ
               injR := Subgroup.inclusion_injective hKQ
               agree := fun _ _ _ => rfl
               exact_inter := fun _ _ hEq => congrArg Subtype.val hEq }⟩
    · exact ⟨hHQK H K hHQ hKC hKAb⟩
  · rcases sl23_proper_subgroup_classify hK with hKQ | ⟨_, hKAb⟩
    · exact ⟨(hHQK K H hKQ hHC hHAb).symm⟩
    · exact ⟨compatiblePairEmbedding_of_abelian H K hHAb hKAb⟩

end SL23Subgroups

/-- **Headline Theorem 1 (`18c-groups-projections.md` §2 — `SL(2,3)` Proper-Projection Width-2 Collapse):**
Every invertible separate-hub separating twin with axis group `SL(2,3)` whose left and right
coordinate projections on every arm are proper subgroups of `SL(2,3)` admits a complex width-`≤ 2`
invertible replacement (`InvTwinLE ℂ P 2` and `TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 2`). -/
theorem sl23_properProj_width_two_complex {armLen : Fin 3 → ℕ}
    {W Kfield : Type} (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → SL23) (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (hProperU : ∀ a : Fin 3, (srcSubgroup P h o).map (Pi.evalMonoidHom (fun _ : Fin 3 => SL23) a) ≠ ⊤)
    (hProperV : ∀ a : Fin 3, (snkSubgroup P h r).map (Pi.evalMonoidHom (fun _ : Fin 3 => SL23) a) ≠ ⊤)
    (ρ : (∀ _ : Fin 3, SL23) →* Equiv.Perm W) (L₀ L₁ : W) (R₀ R₁ : W → Kfield)
    (hSrc : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, ∀ w : W, R₀ (ρ (cutElem h t) w) = R₁ w)
    (hSep : R₀ L₀ ≠ R₁ L₁) :
    InvTwinLE ℂ P 2 ∧ TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 2 :=
  twoSide_replacement_width_two P h hInt o r ho hr ρ L₀ L₁ R₀ R₁ hSrc hSnk hSep
    (fun a => sl23_proper_pair_embedding (hProperU a) (hProperV a))

end SL23ProperProj

/-! ==========================================================================
## Part 4 — Generalized Dihedral Groups & Nontetrahedral `A₅` Width-2 Collapse
========================================================================== -/

section A5ProperNontetrahedral

/-- Generalized dihedral group `GenDih A = A ⋊ C₂` with reflection inverting every `a ∈ A`. -/
@[ext]
structure GenDih (A : Type) where
  rot : A
  ref : Bool
  deriving DecidableEq

private def GenDih.mul {A : Type} [CommGroup A] (x y : GenDih A) : GenDih A :=
  ⟨if x.ref then x.rot * y.rot⁻¹ else x.rot * y.rot, xor x.ref y.ref⟩

private def GenDih.one {A : Type} [CommGroup A] : GenDih A := ⟨1, false⟩

private def GenDih.inv {A : Type} [CommGroup A] (x : GenDih A) : GenDih A :=
  ⟨if x.ref then x.rot else x.rot⁻¹, x.ref⟩

instance instGroupGenDih (A : Type) [CommGroup A] : Group (GenDih A) where
  mul := GenDih.mul
  one := GenDih.one
  inv := GenDih.inv
  mul_assoc x y z := by
    cases x with | mk ax bx => cases y with | mk ay by_ => cases z with | mk az bz =>
    change GenDih.mul (GenDih.mul _ _) _ = GenDih.mul _ (GenDih.mul _ _)
    cases bx <;> cases by_ <;> cases bz <;> apply GenDih.ext <;> first
      | rfl
      | exact mul_assoc _ _ _
      | (change (ax * ay⁻¹) * az⁻¹ = ax * (ay * az)⁻¹; rw [mul_inv]; exact mul_assoc _ _ _)
      | (change (ax * ay⁻¹) * az = ax * (ay * az⁻¹)⁻¹; rw [mul_inv, inv_inv]; exact mul_assoc _ _ _)
  one_mul x := by
    cases x with | mk ax bx =>
    change GenDih.mul GenDih.one _ = _
    cases bx <;> simp [GenDih.mul, GenDih.one]
  mul_one x := by
    cases x with | mk ax bx =>
    change GenDih.mul _ GenDih.one = _
    cases bx <;> simp [GenDih.mul, GenDih.one]
  inv_mul_cancel x := by
    cases x with | mk ax bx =>
    change GenDih.mul (GenDih.inv _) _ = GenDih.one
    cases bx <;> simp [GenDih.mul, GenDih.inv, GenDih.one]

instance instFintypeGenDih (A : Type) [Fintype A] : Fintype (GenDih A) :=
  Fintype.ofEquiv (A × Bool)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.rot, x.ref)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma genDih_hasIndexLeTwoAbelian (A : Type) [CommGroup A] : HasIndexLeTwoAbelian (GenDih A) := by
  let Rot : Subgroup (GenDih A) :=
    { carrier := { x | x.ref = false }
      one_mem' := rfl
      mul_mem' := fun {x y} hx hy => by
        change xor x.ref y.ref = false; rw [hx, hy]; rfl
      inv_mem' := fun {x} hx => hx }
  refine ⟨Rot, fun a b => Subtype.ext ?_, Or.inr ⟨⟨1, true⟩, fun h => Bool.noConfusion h, fun g => ?_⟩⟩
  · rcases a with ⟨⟨a1, ha1⟩, hfa⟩; rcases b with ⟨⟨b1, hb1⟩, hfb⟩
    change ha1 = false at hfa; change hb1 = false at hfb
    subst hfa; subst hfb
    change GenDih.mk (a1 * b1) false = GenDih.mk (b1 * a1) false
    rw [mul_comm]
  · cases h : g.ref
    · exact Or.inl h
    · right; change xor true g.ref = false; rw [h]; rfl

private lemma multZMod2_one_ne :
    (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := fun h => by
  have h0 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd h
  revert h0; decide

private lemma multZMod2_sq :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]
  exact congrArg Multiplicative.ofAdd (by decide : (1 : ZMod 2) + 1 = 0)

open scoped Classical

/-- Elementary permutation-sign helpers on `A5` (zero brute-force enumeration!). -/
private lemma a5_no_order_4 (g : A5) (h4 : g ^ 4 = 1) : g ^ 2 = 1 := by
  by_contra h2
  have h2' : (g.1 ^ 2 : S5) ≠ 1 := fun h => h2 (Subtype.ext h)
  obtain ⟨x, hx⟩ : ∃ x : Fin 5, (g.1 ^ 2) x ≠ x := by
    by_contra hAll; push Not at hAll; exact h2' (Equiv.ext hAll)
  have hg4 : g.1 ^ 4 = 1 := congrArg Subtype.val h4
  let x1 := g.1 x; let x2 := g.1 x1; let x3 := g.1 x2
  have hx2 : x2 = (g.1 ^ 2) x := by simp [x2, x1, sq, Equiv.Perm.mul_apply]
  have hx3 : x3 = (g.1 ^ 3) x := by simp [x3, x2, x1, pow_succ, Equiv.Perm.mul_apply]
  have hx4 : g.1 x3 = x := by
    have : (g.1 ^ 4) x = x := by rw [hg4]; rfl
    simpa [x3, x2, x1, pow_succ, Equiv.Perm.mul_apply] using this
  have h02 : x ≠ x2 := fun h => hx (hx2 ▸ h.symm)
  have h01 : x ≠ x1 := fun h => h02 (by simp [x2, x1, ← h])
  have h12 : x1 ≠ x2 := fun h => h01 (g.1.injective h)
  have h23 : x2 ≠ x3 := fun h => h12 (g.1.injective h)
  have h13 : x1 ≠ x3 := fun h => h02 (g.1.injective h)
  have h03 : x ≠ x3 := fun h => h01 (by rw [← hx4, ← h])
  -- The remaining 5th point `y` is fixed by `g.1`, so `g.1` is a 4-cycle (odd sign!).
  have hExY : ∃ y : Fin 5, y ≠ x ∧ y ≠ x1 ∧ y ≠ x2 ∧ y ≠ x3 := by
    have hSub : ({x, x1, x2, x3} : Finset (Fin 5)).card < 5 := by
      have : ({x, x1, x2, x3} : Finset (Fin 5)).card ≤ 4 := by
        calc ({x, x1, x2, x3} : Finset (Fin 5)).card ≤ ({x1, x2, x3} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x2, x3} : Finset (Fin 5)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({x3} : Finset (Fin 5)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      omega
    obtain ⟨y, _, hyNot⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x, x1, x2, x3} : Finset (Fin 5))) (t := Finset.univ) (by simpa using hSub)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyNot
    exact ⟨y, hyNot.1, hyNot.2.1, hyNot.2.2.1, hyNot.2.2.2⟩
  rcases hExY with ⟨y, hy0, hy1, hy2, hy3⟩
  have hAll5 : ∀ z : Fin 5, z = x ∨ z = x1 ∨ z = x2 ∨ z = x3 ∨ z = y := fun z => by
    have hCard : ({x, x1, x2, x3, y} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, hy0.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13, hy1.symm]),
        Finset.card_insert_of_notMem (by simp [h23, hy2.symm]),
        Finset.card_insert_of_notMem (by simp [hy3.symm]), Finset.card_singleton]
    have hU : ({x, x1, x2, x3, y} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hCard)
    have hz : z ∈ ({x, x1, x2, x3, y} : Finset (Fin 5)) := hU ▸ Finset.mem_univ z
    simpa [Finset.mem_insert, Finset.mem_singleton] using hz
  have hgy : g.1 y = y := by
    rcases hAll5 (g.1 y) with h | h | h | h | h
    · exact absurd (g.1.injective (h.trans hx4.symm)) hy3
    · exact absurd (g.1.injective h) hy0
    · exact absurd (g.1.injective h) hy1
    · exact absurd (g.1.injective h) hy2
    · exact h
  have hgEq : g.1 = Equiv.swap x x1 * Equiv.swap x1 x2 * Equiv.swap x2 x3 := by
    apply Equiv.ext; intro z
    rcases hAll5 z with rfl | rfl | rfl | rfl | rfl
    · change x1 = _
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
    · change x2 = _
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne h12 h13, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
    · change x3 = _
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
    · rw [hx4, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · rw [hgy, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hy2 hy3, Equiv.swap_apply_of_ne_of_ne hy1 hy2, Equiv.swap_apply_of_ne_of_ne hy0 hy1]
  have hSign : Equiv.Perm.sign g.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp g.2
  rw [hgEq, map_mul, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12,
    Equiv.Perm.sign_swap h23] at hSign
  revert hSign; decide

private lemma a5_no_order_6 (g : A5) (h6 : g ^ 6 = 1) : g ^ 2 = 1 ∨ g ^ 3 = 1 := by
  by_contra hNot; push Not at hNot
  rcases hNot with ⟨h2, h3⟩
  let a : S5 := g.1 ^ 2; let b : S5 := g.1 ^ 3
  have ha1 : a ≠ 1 := fun h => h2 (Subtype.ext h)
  have hb1 : b ≠ 1 := fun h => h3 (Subtype.ext h)
  have ha3 : a ^ 3 = 1 := by
    have : (g ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact h6
    exact congrArg Subtype.val this
  have hb2 : b ^ 2 = 1 := by
    have : (g ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact h6
    exact congrArg Subtype.val this
  have hab : a * b = b * a := by dsimp only [a, b]; rw [← pow_add, add_comm, pow_add]
  have hbSign : Equiv.Perm.sign b = 1 := by
    dsimp only [b]; rw [map_pow, Equiv.Perm.mem_alternatingGroup.mp g.2, one_pow]
  obtain ⟨x, hx⟩ : ∃ x : Fin 5, a x ≠ x := by
    by_contra hAll; push Not at hAll; exact ha1 (Equiv.ext hAll)
  let x1 := a x; let x2 := a x1
  have hx3 : a x2 = x := by
    have : (a ^ 3) x = x := by rw [ha3]; rfl
    simpa [x2, x1, pow_succ, Equiv.Perm.mul_apply] using this
  have h01 : x ≠ x1 := hx.symm
  have h12 : x1 ≠ x2 := fun h => h01 (a.injective h)
  have h02 : x ≠ x2 := fun h => h01 (by rw [← hx3, ← h])
  have hExU : ∃ u : Fin 5, u ≠ x ∧ u ≠ x1 ∧ u ≠ x2 := by
    have hLt : ({x, x1, x2} : Finset (Fin 5)).card < 5 := by
      have : ({x, x1, x2} : Finset (Fin 5)).card ≤ 3 := by
        calc ({x, x1, x2} : Finset (Fin 5)).card ≤ ({x1, x2} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x2} : Finset (Fin 5)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
      omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x, x1, x2} : Finset (Fin 5))) (t := Finset.univ) (by simpa using hLt)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    exact ⟨u, hu.1, hu.2.1, hu.2.2⟩
  rcases hExU with ⟨u, hu0, hu1, hu2⟩
  have hExV : ∃ v : Fin 5, v ≠ x ∧ v ≠ x1 ∧ v ≠ x2 ∧ v ≠ u := by
    have hLt : ({x, x1, x2, u} : Finset (Fin 5)).card < 5 := by
      have : ({x, x1, x2, u} : Finset (Fin 5)).card ≤ 4 := by
        calc ({x, x1, x2, u} : Finset (Fin 5)).card ≤ ({x1, x2, u} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({x2, u} : Finset (Fin 5)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({u} : Finset (Fin 5)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
      omega
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({x, x1, x2, u} : Finset (Fin 5))) (t := Finset.univ) (by simpa using hLt)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  rcases hExV with ⟨v, hv0, hv1, hv2, hvu⟩
  have hAll5 : ∀ z : Fin 5, z = x ∨ z = x1 ∨ z = x2 ∨ z = u ∨ z = v := fun z => by
    have hCard : ({x, x1, x2, u, v} : Finset (Fin 5)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, hu0.symm, hv0.symm]),
        Finset.card_insert_of_notMem (by simp [h12, hu1.symm, hv1.symm]),
        Finset.card_insert_of_notMem (by simp [hu2.symm, hv2.symm]),
        Finset.card_insert_of_notMem (by simp [hvu.symm]), Finset.card_singleton]
    have hU : ({x, x1, x2, u, v} : Finset (Fin 5)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hCard)
    have hz : z ∈ ({x, x1, x2, u, v} : Finset (Fin 5)) := hU ▸ Finset.mem_univ z
    simpa [Finset.mem_insert, Finset.mem_singleton] using hz
  have hau : a u = u := by
    rcases hAll5 (a u) with h | h | h | h | h
    · exact absurd (a.injective (h.trans hx3.symm)) hu2
    · exact absurd (a.injective h) hu0
    · exact absurd (a.injective h) hu1
    · exact h
    · have hav : a v = u := by
        rcases hAll5 (a v) with h' | h' | h' | h' | h'
        · exact absurd (a.injective (h'.trans hx3.symm)) hv2
        · exact absurd (a.injective h') hv0
        · exact absurd (a.injective h') hv1
        · exact h'
        · exact absurd (a.injective (h.trans h'.symm)) hvu.symm
      have : (a ^ 3) u = v := by simp [pow_succ, Equiv.Perm.mul_apply, h, hav]
      rw [ha3] at this; exact absurd this.symm hvu
  have hav : a v = v := by
    rcases hAll5 (a v) with h | h | h | h | h
    · exact absurd (a.injective (h.trans hx3.symm)) hv2
    · exact absurd (a.injective h) hv0
    · exact absurd (a.injective h) hv1
    · exact absurd (a.injective (h.trans hau.symm)) hvu
    · exact h
  have hba : ∀ z, a (b z) = b (a z) := fun z => by
    have := Equiv.Perm.congr_fun hab z; simpa [Equiv.Perm.mul_apply] using this
  have hbb : ∀ z, b (b z) = z := fun z => by
    have := Equiv.Perm.congr_fun hb2 z; simpa [sq, Equiv.Perm.mul_apply] using this
  have hbx : b x = x := by
    rcases hAll5 (b x) with h | h | h | h | h
    · exact h
    · exfalso; have h1 : b (b x) = x2 := by rw [h]; dsimp only [x1]; rw [← hba, h]
      rw [hbb] at h1; exact h02 h1
    · exfalso; have h1 : b (b x) = x1 := by
        rw [h]; dsimp only [x2, x1]; rw [← hba, ← hba, h]; exact congrArg a hx3
      rw [hbb] at h1; exact h01 h1
    · exfalso; have := hba x; rw [h, hau] at this; exact h01 (b.injective (h.trans this))
    · exfalso; have := hba x; rw [h, hav] at this; exact h01 (b.injective (h.trans this))
  have hbx1 : b x1 = x1 := by dsimp only [x1]; rw [← hba, hbx]
  have hbx2 : b x2 = x2 := by dsimp only [x2]; rw [← hba, hbx1]
  have hbu : b u = v := by
    rcases hAll5 (b u) with h | h | h | h | h
    · exact absurd (b.injective (h.trans hbx.symm)) hu0
    · exact absurd (b.injective (h.trans hbx1.symm)) hu1
    · exact absurd (b.injective (h.trans hbx2.symm)) hu2
    · exfalso; apply hb1; apply Equiv.ext; intro z
      rcases hAll5 z with rfl | rfl | rfl | rfl | hzV
      · exact hbx
      · exact hbx1
      · exact hbx2
      · exact h
      · rw [hzV]
        rcases hAll5 (b v) with hv' | hv' | hv' | hv' | hv'
        · exact absurd (b.injective (hv'.trans hbx.symm)) hv0
        · exact absurd (b.injective (hv'.trans hbx1.symm)) hv1
        · exact absurd (b.injective (hv'.trans hbx2.symm)) hv2
        · exact absurd (b.injective (hv'.trans h.symm)) hvu
        · exact hv'
    · exact h
  have hbv : b v = u := by rw [← hbu, hbb]
  have hbEq : b = Equiv.swap u v := by
    apply Equiv.ext; intro z
    rcases hAll5 z with rfl | rfl | rfl | rfl | rfl
    · rw [hbx, Equiv.swap_apply_of_ne_of_ne hu0.symm hv0.symm]
    · rw [hbx1, Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm]
    · rw [hbx2, Equiv.swap_apply_of_ne_of_ne hu2.symm hv2.symm]
    · rw [hbu, Equiv.swap_apply_left]
    · rw [hbv, Equiv.swap_apply_right]
  rw [hbEq, Equiv.Perm.sign_swap hvu.symm] at hbSign
  revert hbSign; decide

private lemma a5_no_order_10 (g : A5) (h10 : g ^ 10 = 1) : g ^ 2 = 1 ∨ g ^ 5 = 1 := by
  by_contra hNot; push Not at hNot
  rcases hNot with ⟨h2, h5⟩
  let a : S5 := g.1 ^ 2; let b : S5 := g.1 ^ 5
  have ha1 : a ≠ 1 := fun h => h2 (Subtype.ext h)
  have hb1 : b ≠ 1 := fun h => h5 (Subtype.ext h)
  have ha5 : a ^ 5 = 1 := congrArg Subtype.val (show (g ^ 2) ^ 5 = 1 by rw [← pow_mul]; exact h10)
  have hb2 : b ^ 2 = 1 := congrArg Subtype.val (show (g ^ 5) ^ 2 = 1 by rw [← pow_mul]; exact h10)
  have hab : a * b = b * a := by dsimp only [a, b]; rw [← pow_add, add_comm, pow_add]
  have hba : ∀ z, a (b z) = b (a z) := fun z => by
    have := Equiv.Perm.congr_fun hab z; simpa [Equiv.Perm.mul_apply] using this
  have hbaPow : ∀ (k : ℕ) (z : Fin 5), (a ^ k) (b z) = b ((a ^ k) z) := fun k => by
    induction k with
    | zero => intro z; simp
    | succ k ih => intro z; simp [pow_succ', Equiv.Perm.mul_apply, ih, hba]
  obtain ⟨x, hx⟩ : ∃ x : Fin 5, a x ≠ x := by
    by_contra hAll; push Not at hAll; exact ha1 (Equiv.ext hAll)
  -- `k ↦ (a ^ k) x` is injective on `Fin 5`
  have hInj : Function.Injective (fun k : Fin 5 => (a ^ k.val) x) := by
    have hLeImp : ∀ k₁ k₂ : Fin 5, (a ^ k₁.val) x = (a ^ k₂.val) x → k₁.val ≤ k₂.val → k₁ = k₂ := by
      intro k₁ k₂ hEq hle
      have hFix : (a ^ (k₂.val - k₁.val)) x = x := by
        have h1 : (a ^ k₁.val) ((a ^ (k₂.val - k₁.val)) x) = (a ^ k₁.val) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hEq]
        exact (a ^ k₁.val).injective h1
      by_cases hd0 : k₂.val - k₁.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (k₂.val - k₁.val) * m % 5 = 1 := by
          have hLt5 : k₂.val - k₁.val < 5 := by have := k₂.isLt; omega
          interval_cases h : k₂.val - k₁.val
          · omega
          · exact ⟨1, by decide⟩
          · exact ⟨3, by decide⟩
          · exact ⟨2, by decide⟩
          · exact ⟨4, by decide⟩
        have hFixM : ∀ n : ℕ, (a ^ ((k₂.val - k₁.val) * n)) x = x := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hFix, ih]
        have h1 := hFixM m
        have hMod : a ^ ((k₂.val - k₁.val) * m) = a ^ ((k₂.val - k₁.val) * m % 5) := by
          conv_lhs => rw [← Nat.div_add_mod ((k₂.val - k₁.val) * m) 5, pow_add, pow_mul, ha5, one_pow, one_mul]
        rw [hMod, hm, pow_one] at h1
        exact hx h1
    intro k₁ k₂ hEq
    rcases le_total k₁.val k₂.val with hle | hle
    · exact hLeImp k₁ k₂ hEq hle
    · exact (hLeImp k₂ k₁ hEq.symm hle).symm
  have hSurj : Function.Surjective (fun k : Fin 5 => (a ^ k.val) x) :=
    Finite.injective_iff_surjective.mp hInj
  obtain ⟨k, hk⟩ := hSurj (b x)
  dsimp only at hk
  have h2k : (a ^ ((k.val + k.val) % 5)) x = x := by
    have h1 : (a ^ (k.val + k.val)) x = x := by
      rw [pow_add, Equiv.Perm.mul_apply, hk, hbaPow, hk]
      have := Equiv.Perm.congr_fun hb2 x; simpa [sq, Equiv.Perm.mul_apply] using this
    conv_lhs at h1 => rw [← Nat.div_add_mod (k.val + k.val) 5, pow_add, pow_mul, ha5, one_pow, one_mul]
    exact h1
  have hk0 : k = 0 := by
    have hEq : (⟨(k.val + k.val) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 0 :=
      hInj (by simpa using h2k)
    have hMod0 : (k.val + k.val) % 5 = 0 := congrArg Fin.val hEq
    exact Fin.ext (by have := k.isLt; omega)
  have hbx : b x = x := by rw [← hk, hk0]; simp
  apply hb1; apply Equiv.ext; intro z
  obtain ⟨m, rfl⟩ := hSurj z
  rw [← hbaPow, hbx]; rfl

private lemma pow3_of_sq {G : Type} [Group G] {x : G} (h : x * x = 1) : x ^ 3 = x := by
  rw [pow_succ, sq, h, one_mul]

private lemma pow5_of_sq {G : Type} [Group G] {x : G} (h : x * x = 1) : x ^ 5 = x := by
  rw [pow_succ, pow_succ, pow_succ, sq, h, one_mul, mul_assoc, h, mul_one]

/-- Dihedral subgroup structure for order-6 and order-10 subgroups of `A₅`. -/
structure IsDihedralSubgroup {G : Type} [Group G] [Fintype G] (H B : Subgroup G) : Prop where
  le : B ≤ H
  rot_ab : ∀ a b : B, a * b = b * a
  rot_odd_prime : Fintype.card B = 3 ∨ Fintype.card B = 5
  ex_ref : ∃ t : G, t ∈ H ∧ t ∉ B
  cov : ∀ g ∈ H, g ∈ B ∨ ∀ t ∈ H, t ∉ B → t⁻¹ * g ∈ B
  ref_sq : ∀ t ∈ H, t ∉ B → t * t = 1
  ref_conj : ∀ t ∈ H, t ∉ B → ∀ b ∈ B, t * b * t = b⁻¹

lemma IsDihedralSubgroup.hasIndexLeTwoAbelian {G : Type} [Group G] [Fintype G] {H B : Subgroup G}
    (hD : IsDihedralSubgroup H B) : HasIndexLeTwoAbelian H := by
  let B' : Subgroup H := B.subgroupOf H
  rcases hD.ex_ref with ⟨t, htH, htNot⟩
  refine ⟨B', fun a b => Subtype.ext (Subtype.ext (congrArg (Subtype.val : B → G) (hD.rot_ab ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩))),
    Or.inr ⟨⟨t, htH⟩, htNot, fun g => ?_⟩⟩
  rcases hD.cov g.1 g.2 with hB | hC
  · exact Or.inl hB
  · exact Or.inr (hC t htH htNot)

/-- Any subgroup of `A₅` with `H ≠ ⊤` and `|H| ≠ 12` is either abelian (`|H| ∈ {1,2,3,4,5}`)
or dihedral (`|H| ∈ {6, 10}`). -/
lemma a5_properNontetrahedral_classify {H : Subgroup A5} (hNe : H ≠ ⊤) (hNe12 : Fintype.card H ≠ 12) :
    (∀ a b : H, a * b = b * a) ∨ ∃ B : Subgroup A5, IsDihedralSubgroup H B := by
  have hLe12 : Fintype.card H ≤ 12 := a5_proper_subgroup_card_le_12 hNe
  have hDvd : Fintype.card H ∣ 60 := by
    have h := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_A5] at h; exact h
  have hCases : Fintype.card H = 1 ∨ Fintype.card H = 2 ∨ Fintype.card H = 3 ∨
      Fintype.card H = 4 ∨ Fintype.card H = 5 ∨ Fintype.card H = 6 ∨ Fintype.card H = 10 := by
    rcases hDvd with ⟨k, hk⟩
    have hPos : 0 < Fintype.card H := Fintype.card_pos
    have hLt12 : Fintype.card H < 12 := by omega
    interval_cases hC : Fintype.card H <;> omega
  have hCyclicOfPrime : ∀ (p : ℕ) [Fact p.Prime], Fintype.card H = p → ∀ a b : H, a * b = b * a := fun p _ hp a b => by
    obtain ⟨g, hgOrd⟩ := exists_prime_orderOf_dvd_card (G := H) p (by rw [hp])
    have hGen : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _ (by
      rw [Nat.card_zpowers, Nat.card_eq_fintype_card, hp, hgOrd])
    rcases Subgroup.mem_zpowers_iff.mp (hGen ▸ Subgroup.mem_top a) with ⟨m, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp (hGen ▸ Subgroup.mem_top b) with ⟨n, rfl⟩
    rw [← zpow_add, add_comm, zpow_add]
  have hDihOf2p : ∀ (p : ℕ) [hp : Fact p.Prime], (p = 3 ∨ p = 5) → Fintype.card H = 2 * p →
      (∀ g : A5, g ^ (2 * p) = 1 → g ^ 2 = 1 ∨ g ^ p = 1) →
      ∃ B : Subgroup A5, IsDihedralSubgroup H B := fun p hp hp35 h2p hNo2p => by
    obtain ⟨b, hbOrd⟩ := exists_prime_orderOf_dvd_card (G := H) p (by rw [h2p]; exact dvd_mul_left p 2)
    let B : Subgroup A5 := Subgroup.zpowers b.1
    have hBLe : B ≤ H := Subgroup.zpowers_le.mpr b.2
    have hbOrdA5 : orderOf b.1 = p := by
      have := orderOf_injective H.subtype Subtype.coe_injective b; simpa using this.trans hbOrd
    have hBCard : Fintype.card B = p := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hbOrdA5]
    have hBAb : ∀ x y : B, x * y = y * x := fun x y => by
      rcases Subgroup.mem_zpowers_iff.mp x.2 with ⟨m, hm⟩
      rcases Subgroup.mem_zpowers_iff.mp y.2 with ⟨n, hn⟩
      apply Subtype.ext; change x.1 * y.1 = y.1 * x.1; rw [← hm, ← hn, ← zpow_add, add_comm, zpow_add]
    have hBSub : Fintype.card (B.subgroupOf H) = p := by
      let e : B.subgroupOf H ≃ B :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hBLe y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, hBCard]
    have hIdx2 : (B.subgroupOf H).index = 2 := by
      have hM := (B.subgroupOf H).index_mul_card
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hBSub, h2p] at hM
      have hpPos : 0 < p := hp.out.pos; nlinarith
    have hExRef : ∃ t : A5, t ∈ H ∧ t ∉ B := by
      by_contra hAll; push Not at hAll
      have hEq : H = B := le_antisymm hAll hBLe
      have hC := congrArg (fun S : Subgroup A5 => Fintype.card S) hEq
      rw [h2p, hBCard] at hC; have := hp.out.pos; omega
    have hCov : ∀ g ∈ H, g ∈ B ∨ ∀ t ∈ H, t ∉ B → t⁻¹ * g ∈ B := fun g hg => by
      by_cases hgB : g ∈ B
      · exact Or.inl hgB
      · right; intro t htH htNot
        have hCardQ : Fintype.card (H ⧸ B.subgroupOf H) = 2 := by
          rw [← Nat.card_eq_fintype_card]; exact hIdx2
        let q1 : H ⧸ B.subgroupOf H := QuotientGroup.mk (1 : H)
        have hNe1 : QuotientGroup.mk (s := B.subgroupOf H) (⟨t, htH⟩ : H) ≠ q1 := fun h => by
          have hM : (⟨t, htH⟩ : H)⁻¹ * 1 ∈ B.subgroupOf H := QuotientGroup.eq.mp h
          rw [mul_one] at hM
          exact htNot (inv_inv t ▸ B.inv_mem hM)
        have hNe2 : QuotientGroup.mk (s := B.subgroupOf H) (⟨g, hg⟩ : H) ≠ q1 := fun h => by
          have hM : (⟨g, hg⟩ : H)⁻¹ * 1 ∈ B.subgroupOf H := QuotientGroup.eq.mp h
          rw [mul_one] at hM
          exact hgB (inv_inv g ▸ B.inv_mem hM)
        have hUniv : (Finset.univ : Finset (H ⧸ B.subgroupOf H)) =
            {q1, QuotientGroup.mk (⟨t, htH⟩ : H)} :=
          (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_univ, hCardQ, Finset.card_pair hNe1.symm])).symm
        have hMem : QuotientGroup.mk (s := B.subgroupOf H) (⟨g, hg⟩ : H) ∈
            ({q1, QuotientGroup.mk (⟨t, htH⟩ : H)} : Finset _) :=
          hUniv ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
        have hQ : (⟨t, htH⟩ : H)⁻¹ * ⟨g, hg⟩ ∈ B.subgroupOf H :=
          QuotientGroup.eq.mp (hMem.resolve_left hNe2).symm
        exact hQ
    have hRefSq : ∀ t ∈ H, t ∉ B → t * t = 1 := fun t htH htNot => by
      have ht2p : t ^ (2 * p) = 1 :=
        congrArg Subtype.val (show (⟨t, htH⟩ : H) ^ (2 * p) = 1 by rw [← h2p]; exact pow_card_eq_one)
      rcases hNo2p t ht2p with ht2 | htp
      · simpa [sq] using ht2
      · exfalso
        have ht2B : t * t ∈ B := by
          have h1 := (hCov t⁻¹ (H.inv_mem htH)).resolve_left (fun h => htNot (inv_inv t ▸ B.inv_mem h)) t htH htNot
          have h2 : (t⁻¹ * t⁻¹)⁻¹ ∈ B := B.inv_mem h1
          simpa [mul_assoc] using h2
        have htOdd : ∃ k : ℕ, 2 * k = p + 1 := by rcases hp35 with rfl | rfl; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩
        rcases htOdd with ⟨k, hk⟩
        have htMem : t ∈ B := by
          have hEq : t = (t * t) ^ k := by
            rw [← sq, ← pow_mul, hk, pow_succ, htp, one_mul]
          exact hEq ▸ B.pow_mem ht2B k
        exact htNot htMem
    have hRefConj : ∀ t ∈ H, t ∉ B → ∀ x ∈ B, t * x * t = x⁻¹ := fun t htH htNot => by
      have htInv : t⁻¹ = t := inv_eq_of_mul_eq_one_right (hRefSq t htH htNot)
      have htbB : t * b.1 * t ∈ B := by
        rcases hCov (t * b.1 * t) (H.mul_mem (H.mul_mem htH b.2) htH) with hIn | hOut
        · exact hIn
        · exfalso
          have h5 := hOut t htH htNot
          rw [htInv] at h5
          have h6 : t * (t * b.1 * t) = b.1 * t := by rw [← mul_assoc, ← mul_assoc, hRefSq t htH htNot, one_mul]
          rw [h6] at h5
          exact htNot (by simpa [mul_assoc] using B.mul_mem (B.inv_mem (Subgroup.mem_zpowers b.1)) h5)
      -- Express `t * b * t = b^k` with `k ∈ {0..p-1}`
      have htbNe1 : t * b.1 * t ≠ 1 := fun h => by
        have hb1 : b.1 = 1 := by
          have := congrArg (fun z => t * z * t) h
          simp only [mul_one, ← mul_assoc, hRefSq t htH htNot, one_mul] at this
          rw [mul_assoc, hRefSq t htH htNot, mul_one] at this; exact this
        have : orderOf b.1 = 1 := orderOf_eq_one_iff.mpr hb1
        rw [hbOrdA5] at this; rcases hp35 with rfl | rfl <;> omega
      have htbNeB : t * b.1 * t ≠ b.1 := fun h => by
        have hComm : t * b.1 = b.1 * t := by
          calc t * b.1 = (t * b.1 * t) * t := by rw [mul_assoc, hRefSq t htH htNot, mul_one]
            _ = b.1 * t := by rw [h]
        have htb2p : (t * b.1) ^ (2 * p) = 1 :=
          congrArg Subtype.val (show (⟨t * b.1, H.mul_mem htH b.2⟩ : H) ^ (2 * p) = 1 by
            rw [← h2p]; exact pow_card_eq_one)
        rcases hNo2p (t * b.1) htb2p with hSq | hP
        · rw [Commute.mul_pow hComm, sq, hRefSq t htH htNot, one_mul] at hSq
          have : p ∣ 2 := hbOrdA5 ▸ orderOf_dvd_of_pow_eq_one hSq
          rcases hp35 with rfl | rfl <;> revert this <;> decide
        · rw [Commute.mul_pow hComm, show b.1 ^ p = 1 from hbOrdA5 ▸ pow_orderOf_eq_one b.1, mul_one] at hP
          have htP : t ^ p = t := by
            rcases hp35 with rfl | rfl
            · exact pow3_of_sq (hRefSq t htH htNot)
            · exact pow5_of_sq (hRefSq t htH htNot)
          rw [htP] at hP; exact htNot (hP ▸ B.one_mem)
      have htbInv : t * b.1 * t = b.1⁻¹ := by
        rcases Subgroup.mem_zpowers_iff.mp htbB with ⟨m, hm⟩
        have hbP : b.1 ^ p = 1 := hbOrdA5 ▸ pow_orderOf_eq_one b.1
        have hRem : b.1 ^ m = b.1 ^ (m % (p : ℤ)).toNat := by
          have hDiv := (Int.mul_ediv_add_emod m (p : ℤ)).symm
          conv_lhs => rw [hDiv, zpow_add, zpow_mul, zpow_natCast, hbP, one_zpow, one_mul]
          rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m (by have := hp.out.pos; omega))]
        rw [hRem] at hm
        set k := (m % (p : ℤ)).toNat
        have hkLt : k < p := by have := Int.emod_lt_of_pos m (by have := hp.out.pos; omega : (0 : ℤ) < p); omega
        have hkSq : b.1 ^ (k * k) = b.1 := by
          have h1 : t * (t * b.1 * t) * t = b.1 := by
            rw [← mul_assoc, ← mul_assoc, hRefSq t htH htNot, one_mul, mul_assoc, hRefSq t htH htNot, mul_one]
          have hPow : ∀ n : ℕ, t * b.1 ^ n * t = (t * b.1 * t) ^ n := fun n => by
            induction n with
            | zero => simp [hRefSq t htH htNot]
            | succ n ih =>
              rw [pow_succ, pow_succ, ← ih]
              calc t * (b.1 ^ n * b.1) * t
                  = t * b.1 ^ n * (t * t) * b.1 * t := by rw [hRefSq t htH htNot, mul_one]; group
                _ = (t * b.1 ^ n * t) * (t * b.1 * t) := by group
          rw [← hm, hPow k, ← hm, ← pow_mul] at h1; exact h1
        have hkDvd : p ∣ k * k - 1 := by
          have hPos : 1 ≤ k * k := by
            by_contra h0; have hk0 : k = 0 := by nlinarith
            rw [hk0, pow_zero] at hm; exact htbNe1 hm.symm
          have hEq1 : b.1 ^ (k * k - 1) = 1 := by
            apply mul_right_cancel (b := b.1)
            rw [← pow_succ, Nat.sub_add_cancel hPos, one_mul]; exact hkSq
          exact hbOrdA5 ▸ orderOf_dvd_of_pow_eq_one hEq1
        have hkEnd : k = p - 1 := by
          rcases hp35 with rfl | rfl <;>
          · interval_cases k
            · exfalso; rw [pow_zero] at hm; exact htbNe1 hm.symm
            · exfalso; rw [pow_one] at hm; exact htbNeB hm.symm
            all_goals first | rfl | (exfalso; revert hkDvd; decide)
        rw [← hm, hkEnd]
        apply mul_right_cancel (b := b.1)
        rw [← pow_succ, Nat.sub_add_cancel (by have := hp.out.pos; omega), inv_mul_cancel, hbP]
      intro x hx
      have hBCl : B = Subgroup.closure {b.1} := Subgroup.zpowers_eq_closure b.1
      rw [hBCl] at hx
      induction hx using Subgroup.closure_induction with
      | mem z hz =>
        rcases Set.mem_singleton_iff.mp hz with rfl; exact htbInv
      | one => simp [hRefSq t htH htNot]
      | mul z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
        have hComm : z₁⁻¹ * z₂⁻¹ = (z₁ * z₂)⁻¹ := by
          rw [mul_inv_rev]
          exact congrArg Subtype.val (hBAb ⟨z₁⁻¹, B.inv_mem (hBCl.symm ▸ hz₁)⟩ ⟨z₂⁻¹, B.inv_mem (hBCl.symm ▸ hz₂)⟩)
        rw [← hComm, ← ih₁, ← ih₂]
        calc t * (z₁ * z₂) * t = t * z₁ * (t * t) * z₂ * t := by rw [hRefSq t htH htNot, mul_one]; group
          _ = (t * z₁ * t) * (t * z₂ * t) := by group
      | inv z _ ihz =>
        apply mul_right_cancel (b := t * z * t)
        rw [show t * z⁻¹ * t * (t * z * t) = t * z⁻¹ * (t * t) * z * t by group,
          hRefSq t htH htNot, mul_one, mul_assoc t z⁻¹ z, inv_mul_cancel, mul_one, hRefSq t htH htNot,
          ihz, inv_mul_cancel]
    exact ⟨B, ⟨hBLe, hBAb, by rw [hBCard]; exact hp35, hExRef, hCov, hRefSq, hRefConj⟩⟩
  rcases hCases with h1 | h2 | h3 | h4 | h5 | h6 | h10
  · left; intro a b
    have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact Subsingleton.elim _ _
  · left; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; exact hCyclicOfPrime 2 h2
  · left; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩; exact hCyclicOfPrime 3 h3
  · left; intro a b
    have hSq : ∀ x : H, x * x = 1 := fun x => by
      have hx4 : x.1 ^ 4 = 1 :=
        congrArg Subtype.val (show x ^ 4 = 1 by rw [← h4]; exact pow_card_eq_one)
      exact Subtype.ext (by simpa [sq] using a5_no_order_4 x.1 hx4)
    have hInv : ∀ x : H, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hSq x)
    calc a * b = (a * b)⁻¹ := (hInv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hInv, hInv]
  · left; have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩; exact hCyclicOfPrime 5 h5
  · right; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact hDihOf2p 3 (Or.inl rfl) h6 a5_no_order_6
  · right; have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact hDihOf2p 5 (Or.inr rfl) h10 a5_no_order_10

/-- Distinct dihedral subgroups of `A₅` have distinct rotation subgroups, hence intersect in `⊥`
or in `{1, t₀}` for a single common reflection `t₀`. -/
lemma a5_distinct_dihedral_inter {H₁ H₂ B₁ B₂ : Subgroup A5}
    (hD₁ : IsDihedralSubgroup H₁ B₁) (hD₂ : IsDihedralSubgroup H₂ B₂) (hNe : H₁ ≠ H₂) :
    H₁ ⊓ H₂ = ⊥ ∨ ∃ t₀ : A5, t₀ ∈ H₁ ∧ t₀ ∉ B₁ ∧ t₀ ∈ H₂ ∧ t₀ ∉ B₂ ∧
      ∀ g : A5, g ∈ H₁ ⊓ H₂ → g = 1 ∨ g = t₀ := by
  -- First show `B₁ ≠ B₂` via the normalizer bound `|N_{A5}(B)| ≤ 2 * |B|`
  have hBNe : B₁ ≠ B₂ := by
    intro hBEq; subst hBEq
    -- Every element of `H₁` and `H₂` conjugates every `b ∈ B₁` to `b` or `b⁻¹`
    have hNorm' : ∀ (H : Subgroup A5), IsDihedralSubgroup H B₁ → ∀ y ∈ H, ∀ b ∈ B₁,
        y * b * y⁻¹ = b ∨ y * b * y⁻¹ = b⁻¹ := fun H hD y hy b hb => by
      by_cases hyB : y ∈ B₁
      · left; have hC := congrArg Subtype.val (hD.rot_ab ⟨y, hyB⟩ ⟨b, hb⟩)
        change y * b = b * y at hC; rw [hC, mul_inv_cancel_right]
      · right; have hInv : y⁻¹ = y := inv_eq_of_mul_eq_one_right (hD.ref_sq y hy hyB)
        rw [hInv]; exact hD.ref_conj y hy hyB b hb
    -- Pick a generator `a ∈ B₁` of order `p ∈ {3, 5}`
    have hExA : ∃ a ∈ B₁, a ≠ 1 ∧ ((Fintype.card B₁ = 3 ∧ a ^ 3 = 1) ∨ (Fintype.card B₁ = 5 ∧ a ^ 5 = 1)) := by
      have hGt1 : 1 < Fintype.card B₁ := by rcases hD₁.rot_odd_prime with h | h <;> omega
      obtain ⟨⟨a, ha⟩, haNe⟩ := Fintype.exists_ne_of_one_lt_card hGt1 1
      refine ⟨a, ha, fun h1 => haNe (Subtype.ext h1), ?_⟩
      rcases hD₁.rot_odd_prime with h3 | h5
      · exact Or.inl ⟨h3, congrArg Subtype.val ((congrArg ((⟨a, ha⟩ : B₁) ^ ·) h3.symm).trans pow_card_eq_one)⟩
      · exact Or.inr ⟨h5, congrArg Subtype.val ((congrArg ((⟨a, ha⟩ : B₁) ^ ·) h5.symm).trans pow_card_eq_one)⟩
    rcases hExA with ⟨a, haB, haNe1, ⟨h3, ha3⟩ | ⟨h5, ha5⟩⟩
    · -- `|B₁| = 3`: `N := { y : A5 | y * a * y⁻¹ = a ∨ y * a * y⁻¹ = a⁻¹ }` has card `≤ 6`!
      let N : Subgroup A5 :=
        { carrier := { y : A5 | y * a * y⁻¹ = a ∨ y * a * y⁻¹ = a⁻¹ }
          one_mem' := Or.inl (by simp)
          mul_mem' := fun {y₁ y₂} h₁ h₂ => by
            change (y₁ * y₂) * a * (y₁ * y₂)⁻¹ = a ∨ (y₁ * y₂) * a * (y₁ * y₂)⁻¹ = a⁻¹
            have hEq : (y₁ * y₂) * a * (y₁ * y₂)⁻¹ = y₁ * (y₂ * a * y₂⁻¹) * y₁⁻¹ := by group
            rw [hEq]
            rcases h₂ with h2 | h2 <;> rw [h2]
            · exact h₁
            · rcases h₁ with h1 | h1
              · right; rw [show y₁ * a⁻¹ * y₁⁻¹ = (y₁ * a * y₁⁻¹)⁻¹ by group, h1]
              · left; rw [show y₁ * a⁻¹ * y₁⁻¹ = (y₁ * a * y₁⁻¹)⁻¹ by group, h1, inv_inv]
          inv_mem' := fun {y} hy => by
            change y⁻¹ * a * y⁻¹⁻¹ = a ∨ y⁻¹ * a * y⁻¹⁻¹ = a⁻¹
            rcases hy with h | h
            · left; calc y⁻¹ * a * y⁻¹⁻¹ = y⁻¹ * (y * a * y⁻¹) * y := by rw [h]; group
                _ = a := by group
            · right
              have h' : y * a⁻¹ * y⁻¹ = a := by
                rw [show y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ by group, h, inv_inv]
              calc y⁻¹ * a * y⁻¹⁻¹ = y⁻¹ * (y * a⁻¹ * y⁻¹) * y := by rw [h']; group
                _ = a⁻¹ := by group }
      have hH₁Le : H₁ ≤ N := fun y hy => hNorm' H₁ hD₁ y hy a haB
      have hH₂Le : H₂ ≤ N := fun y hy => hNorm' H₂ hD₂ y hy a haB
      have hNCard : Fintype.card N ≤ 6 := by
        obtain ⟨x, hx⟩ : ∃ x : Fin 5, a.1 x ≠ x := by
          by_contra hAll; push Not at hAll; exact haNe1 (Subtype.ext (Equiv.ext hAll))
        let x1 := a.1 x; let x2 := a.1 x1
        have ha3' : a.1 ^ 3 = 1 := congrArg Subtype.val ha3
        have hx3 : a.1 x2 = x := by
          have : (a.1 ^ 3) x = x := by rw [ha3']; rfl
          simpa [x2, x1, pow_succ, Equiv.Perm.mul_apply] using this
        have h01 : x ≠ x1 := hx.symm
        have h12 : x1 ≠ x2 := fun h => h01 (a.1.injective h)
        have h02 : x ≠ x2 := fun h => h01 (by rw [← hx3, ← h])
        have hFixA : ∀ z : Fin 5, a.1 z ≠ z → z = x ∨ z = x1 ∨ z = x2 := fun z hz => by
          by_contra hNot; push Not at hNot
          rcases hNot with ⟨hz0, hz1, hz2⟩
          have hza0 : a.1 z ≠ x := fun h => hz2 (a.1.injective (h.trans hx3.symm))
          have hza1 : a.1 z ≠ x1 := fun h => hz0 (a.1.injective h)
          have hza2 : a.1 z ≠ x2 := fun h => hz1 (a.1.injective h)
          have hCard5 : ({x, x1, x2, z, a.1 z} : Finset (Fin 5)).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h02, hz0.symm, hza0.symm]),
              Finset.card_insert_of_notMem (by simp [h12, hz1.symm, hza1.symm]),
              Finset.card_insert_of_notMem (by simp [hz2.symm, hza2.symm]),
              Finset.card_insert_of_notMem (by simp [hz.symm]), Finset.card_singleton]
          have hU : ({x, x1, x2, z, a.1 z} : Finset (Fin 5)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hCard5)
          have hMem := hU ▸ Finset.mem_univ (a.1 (a.1 z))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
          rcases hMem with h | h | h | h | h
          · exact hza2 (a.1.injective (h.trans hx3.symm))
          · exact hza0 (a.1.injective h)
          · exact hza1 (a.1.injective h)
          · have : (a.1 ^ 3) z = a.1 z := by simp [pow_succ, Equiv.Perm.mul_apply, h]
            rw [ha3'] at this; exact hz this.symm
          · exact hz (a.1.injective h)
        let f : N → ({x, x1, x2} : Finset (Fin 5)) × Bool := fun y =>
          (⟨y.1.1 x, by
            have hMove : a.1 (y.1.1 x) ≠ y.1.1 x := fun hFix => by
              have hEq : (y.1⁻¹ * a * y.1).1 x = x := by
                change y.1.1⁻¹ (a.1 (y.1.1 x)) = x; rw [hFix]; exact y.1.1.symm_apply_apply x
              rcases y.2 with hy | hy
              · have h1 : y.1⁻¹ * a * y.1 = a := by
                  calc y.1⁻¹ * a * y.1 = y.1⁻¹ * (y.1 * a * y.1⁻¹) * y.1 := by rw [hy]
                    _ = a := by group
                rw [h1] at hEq; exact hx hEq
              · have h1 : y.1⁻¹ * a * y.1 = a⁻¹ := by
                  have h' : y.1 * a⁻¹ * y.1⁻¹ = a := by
                    rw [show y.1 * a⁻¹ * y.1⁻¹ = (y.1 * a * y.1⁻¹)⁻¹ by group, hy, inv_inv]
                  calc y.1⁻¹ * a * y.1 = y.1⁻¹ * (y.1 * a⁻¹ * y.1⁻¹) * y.1 := by rw [h']
                    _ = a⁻¹ := by group
                rw [h1] at hEq
                have : a.1 x = x := ((Equiv.symm_apply_eq a.1).mp hEq).symm
                exact hx this
            simpa [Finset.mem_insert, Finset.mem_singleton] using hFixA _ hMove⟩,
           decide (y.1 * a * y.1⁻¹ = a))
        have hfInj : Function.Injective f := fun y₁ y₂ hEq => by
          have hxEq : y₁.1.1 x = y₂.1.1 x := congrArg (fun p => p.1.1) hEq
          have hbEq : (y₁.1 * a * y₁.1⁻¹ = a) ↔ (y₂.1 * a * y₂.1⁻¹ = a) := by
            have := congrArg Prod.snd hEq; simpa [f] using this
          have hConjEq : y₁.1 * a * y₁.1⁻¹ = y₂.1 * a * y₂.1⁻¹ := by
            rcases y₁.2 with h1 | h1 <;> rcases y₂.2 with h2 | h2
            · exact h1.trans h2.symm
            · exact absurd (hbEq.mp h1) (fun h2' => by
                have hInv : a = a⁻¹ := h2'.symm.trans h2
                have ha2 : a ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv.mpr hInv]
                have ha1 : a = 1 := by
                  calc a = a * a ^ 3 := by rw [ha3, mul_one]
                    _ = a ^ 2 * a ^ 2 := by group
                    _ = 1 := by rw [ha2, one_mul]
                exact haNe1 ha1)
            · exact absurd (hbEq.mpr h2) (fun h1' => by
                have hInv : a = a⁻¹ := h1'.symm.trans h1
                have ha2 : a ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv.mpr hInv]
                have ha1 : a = 1 := by
                  calc a = a * a ^ 3 := by rw [ha3, mul_one]
                    _ = a ^ 2 * a ^ 2 := by group
                    _ = 1 := by rw [ha2, one_mul]
                exact haNe1 ha1)
            · exact h1.trans h2.symm
          have hAgree : ∀ z ∈ ({x, x1, x2} : Finset (Fin 5)), y₁.1.1 z = y₂.1.1 z := fun z hz => by
            have hStep : ∀ w, y₁.1.1 (a.1 w) = (y₁.1 * a * y₁.1⁻¹).1 (y₁.1.1 w) := fun w => by
              change y₁.1.1 (a.1 w) = y₁.1.1 (a.1 (y₁.1.1⁻¹ (y₁.1.1 w))); simp
            have hStep2 : ∀ w, y₂.1.1 (a.1 w) = (y₂.1 * a * y₂.1⁻¹).1 (y₂.1.1 w) := fun w => by
              change y₂.1.1 (a.1 w) = y₂.1.1 (a.1 (y₂.1.1⁻¹ (y₂.1.1 w))); simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hxEq
            · dsimp only [x1]; rw [hStep, hStep2, hConjEq, hxEq]
            · dsimp only [x2, x1]; rw [hStep, hStep, hStep2, hStep2, hConjEq, hxEq]
          let d : A5 := y₁.1⁻¹ * y₂.1
          have hdFix : d.1 x = x ∧ d.1 x1 = x1 ∧ d.1 x2 = x2 :=
            ⟨by change y₁.1.1⁻¹ (y₂.1.1 x) = x; rw [← hAgree x (by simp)]; exact y₁.1.1.symm_apply_apply x,
             by change y₁.1.1⁻¹ (y₂.1.1 x1) = x1; rw [← hAgree x1 (by simp)]; exact y₁.1.1.symm_apply_apply x1,
             by change y₁.1.1⁻¹ (y₂.1.1 x2) = x2; rw [← hAgree x2 (by simp)]; exact y₁.1.1.symm_apply_apply x2⟩
          have hd1 : d = 1 := by
            by_contra hdNe
            obtain ⟨u, hu⟩ : ∃ u : Fin 5, d.1 u ≠ u := by
              by_contra hAll; push Not at hAll; exact hdNe (Subtype.ext (Equiv.ext hAll))
            have hu0 : u ≠ x := fun h => hu (h ▸ hdFix.1)
            have hu1 : u ≠ x1 := fun h => hu (h ▸ hdFix.2.1)
            have hu2 : u ≠ x2 := fun h => hu (h ▸ hdFix.2.2)
            let v := d.1 u
            have hv0 : v ≠ x := fun h => hu0 (d.1.injective (h.trans hdFix.1.symm))
            have hv1 : v ≠ x1 := fun h => hu1 (d.1.injective (h.trans hdFix.2.1.symm))
            have hv2 : v ≠ x2 := fun h => hu2 (d.1.injective (h.trans hdFix.2.2.symm))
            have huv : u ≠ v := hu.symm
            have hCard5 : ({x, x1, x2, u, v} : Finset (Fin 5)).card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [h01, h02, hu0.symm, hv0.symm]),
                Finset.card_insert_of_notMem (by simp [h12, hu1.symm, hv1.symm]),
                Finset.card_insert_of_notMem (by simp [hu2.symm, hv2.symm]),
                Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
            have hAll5 : ∀ z : Fin 5, z = x ∨ z = x1 ∨ z = x2 ∨ z = u ∨ z = v := fun z => by
              have hU : ({x, x1, x2, u, v} : Finset (Fin 5)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simpa using hCard5)
              have hz : z ∈ ({x, x1, x2, u, v} : Finset (Fin 5)) := hU ▸ Finset.mem_univ z
              simpa [Finset.mem_insert, Finset.mem_singleton] using hz
            have hdv : d.1 v = u := by
              rcases hAll5 (d.1 v) with h | h | h | h | h
              · exact absurd (d.1.injective (h.trans hdFix.1.symm)) hv0
              · exact absurd (d.1.injective (h.trans hdFix.2.1.symm)) hv1
              · exact absurd (d.1.injective (h.trans hdFix.2.2.symm)) hv2
              · exact h
              · exact absurd (d.1.injective h) hu
            have hdSwap : d.1 = Equiv.swap u v := by
              apply Equiv.ext; intro z
              rcases hAll5 z with rfl | rfl | rfl | rfl | rfl
              · rw [hdFix.1, Equiv.swap_apply_of_ne_of_ne hu0.symm hv0.symm]
              · rw [hdFix.2.1, Equiv.swap_apply_of_ne_of_ne hu1.symm hv1.symm]
              · rw [hdFix.2.2, Equiv.swap_apply_of_ne_of_ne hu2.symm hv2.symm]
              · change v = _; rw [Equiv.swap_apply_left]
              · rw [hdv, Equiv.swap_apply_right]
            have hSign : Equiv.Perm.sign d.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp d.2
            rw [hdSwap, Equiv.Perm.sign_swap hu.symm] at hSign; revert hSign; decide
          exact Subtype.ext (inv_mul_eq_one.mp hd1)
        have hLe := Fintype.card_le_of_injective f hfInj
        have hCard3 : ({x, x1, x2} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        rw [Fintype.card_prod, Fintype.card_coe, hCard3, Fintype.card_bool] at hLe
        exact hLe
      have hCardH₁ : Fintype.card H₁ = 6 := by
        -- `|H₁| = 2 * |B₁| = 6`
        rcases hD₁.ex_ref with ⟨t, htH, htNot⟩
        let e : B₁ ⊕ B₁ ≃ H₁ :=
          { toFun := fun s => match s with
              | Sum.inl b => ⟨b.1, hD₁.le b.2⟩
              | Sum.inr b => ⟨t * b.1, H₁.mul_mem htH (hD₁.le b.2)⟩
            invFun := fun g => if hg : g.1 ∈ B₁ then Sum.inl ⟨g.1, hg⟩
              else Sum.inr ⟨t⁻¹ * g.1, (hD₁.cov g.1 g.2).resolve_left hg t htH htNot⟩
            left_inv := fun s => by
              rcases s with b | b
              · simp [b.2]
              · have hNot : t * b.1 ∉ B₁ := fun h => htNot (by simpa [mul_assoc] using B₁.mul_mem h (B₁.inv_mem b.2))
                simp [hNot]
            right_inv := fun g => by by_cases hg : g.1 ∈ B₁ <;> simp [hg] }
        rw [← Fintype.card_congr e, Fintype.card_sum, h3]
      have hCardH₂ : Fintype.card H₂ = 6 := by
        rcases hD₂.ex_ref with ⟨t, htH, htNot⟩
        let e : B₁ ⊕ B₁ ≃ H₂ :=
          { toFun := fun s => match s with
              | Sum.inl b => ⟨b.1, hD₂.le b.2⟩
              | Sum.inr b => ⟨t * b.1, H₂.mul_mem htH (hD₂.le b.2)⟩
            invFun := fun g => if hg : g.1 ∈ B₁ then Sum.inl ⟨g.1, hg⟩
              else Sum.inr ⟨t⁻¹ * g.1, (hD₂.cov g.1 g.2).resolve_left hg t htH htNot⟩
            left_inv := fun s => by
              rcases s with b | b
              · simp [b.2]
              · have hNot : t * b.1 ∉ B₁ := fun h => htNot (by simpa [mul_assoc] using B₁.mul_mem h (B₁.inv_mem b.2))
                simp [hNot]
            right_inv := fun g => by by_cases hg : g.1 ∈ B₁ <;> simp [hg] }
        rw [← Fintype.card_congr e, Fintype.card_sum, h3]
      have hEq1 : H₁ = N := Subgroup.eq_of_le_of_card_ge hH₁Le (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardH₁]; exact hNCard)
      have hEq2 : H₂ = N := Subgroup.eq_of_le_of_card_ge hH₂Le (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardH₂]; exact hNCard)
      exact hNe (hEq1.trans hEq2.symm)
    · -- `|B₁| = 5`: `N := { y : A5 | y * a * y⁻¹ = a ∨ y * a * y⁻¹ = a⁻¹ }` has card `≤ 10`!
      let N : Subgroup A5 :=
        { carrier := { y : A5 | y * a * y⁻¹ = a ∨ y * a * y⁻¹ = a⁻¹ }
          one_mem' := Or.inl (by simp)
          mul_mem' := fun {y₁ y₂} h₁ h₂ => by
            change (y₁ * y₂) * a * (y₁ * y₂)⁻¹ = a ∨ (y₁ * y₂) * a * (y₁ * y₂)⁻¹ = a⁻¹
            have hEq : (y₁ * y₂) * a * (y₁ * y₂)⁻¹ = y₁ * (y₂ * a * y₂⁻¹) * y₁⁻¹ := by group
            rw [hEq]
            rcases h₂ with h2 | h2 <;> rw [h2]
            · exact h₁
            · rcases h₁ with h1 | h1
              · right; rw [show y₁ * a⁻¹ * y₁⁻¹ = (y₁ * a * y₁⁻¹)⁻¹ by group, h1]
              · left; rw [show y₁ * a⁻¹ * y₁⁻¹ = (y₁ * a * y₁⁻¹)⁻¹ by group, h1, inv_inv]
          inv_mem' := fun {y} hy => by
            change y⁻¹ * a * y⁻¹⁻¹ = a ∨ y⁻¹ * a * y⁻¹⁻¹ = a⁻¹
            rcases hy with h | h
            · left; calc y⁻¹ * a * y⁻¹⁻¹ = y⁻¹ * (y * a * y⁻¹) * y := by rw [h]; group
                _ = a := by group
            · right
              have h' : y * a⁻¹ * y⁻¹ = a := by
                rw [show y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ by group, h, inv_inv]
              calc y⁻¹ * a * y⁻¹⁻¹ = y⁻¹ * (y * a⁻¹ * y⁻¹) * y := by rw [h']; group
                _ = a⁻¹ := by group }
      have hH₁Le : H₁ ≤ N := fun y hy => hNorm' H₁ hD₁ y hy a haB
      have hH₂Le : H₂ ≤ N := fun y hy => hNorm' H₂ hD₂ y hy a haB
      have hNCard : Fintype.card N ≤ 10 := by
        obtain ⟨x, hx⟩ : ∃ x : Fin 5, a.1 x ≠ x := by
          by_contra hAll; push Not at hAll; exact haNe1 (Subtype.ext (Equiv.ext hAll))
        have ha5' : a.1 ^ 5 = 1 := congrArg Subtype.val ha5
        have hInj : Function.Injective (fun k : Fin 5 => (a.1 ^ k.val) x) := by
          have hLeImp : ∀ k₁ k₂ : Fin 5, (a.1 ^ k₁.val) x = (a.1 ^ k₂.val) x → k₁.val ≤ k₂.val → k₁ = k₂ := by
            intro k₁ k₂ hEq hle
            have hFix : (a.1 ^ (k₂.val - k₁.val)) x = x :=
              (a.1 ^ k₁.val).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hEq])
            by_cases hd0 : k₂.val - k₁.val = 0
            · exact Fin.ext (by omega)
            · exfalso
              obtain ⟨m, hm⟩ : ∃ m : ℕ, (k₂.val - k₁.val) * m % 5 = 1 := by
                have hLt5 : k₂.val - k₁.val < 5 := by have := k₂.isLt; omega
                interval_cases h : k₂.val - k₁.val
                · omega
                · exact ⟨1, by decide⟩
                · exact ⟨3, by decide⟩
                · exact ⟨2, by decide⟩
                · exact ⟨4, by decide⟩
              have hFixM : ∀ n : ℕ, (a.1 ^ ((k₂.val - k₁.val) * n)) x = x := fun n => by
                induction n with | zero => simp | succ n ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hFix, ih]
              have h1 := hFixM m
              have hMod : a.1 ^ ((k₂.val - k₁.val) * m) = a.1 ^ ((k₂.val - k₁.val) * m % 5) := by
                conv_lhs => rw [← Nat.div_add_mod ((k₂.val - k₁.val) * m) 5, pow_add, pow_mul, ha5', one_pow, one_mul]
              rw [hMod, hm, pow_one] at h1; exact hx h1
          intro k₁ k₂ hEq
          rcases le_total k₁.val k₂.val with hle | hle
          · exact hLeImp k₁ k₂ hEq hle
          · exact (hLeImp k₂ k₁ hEq.symm hle).symm
        have hSurj : Function.Surjective (fun k : Fin 5 => (a.1 ^ k.val) x) :=
          Finite.injective_iff_surjective.mp hInj
        let f : N → Fin 5 × Bool := fun y => (y.1.1 x, decide (y.1 * a * y.1⁻¹ = a))
        have hfInj : Function.Injective f := fun y₁ y₂ hEq => by
          have hxEq : y₁.1.1 x = y₂.1.1 x := congrArg Prod.fst hEq
          have hbEq : (y₁.1 * a * y₁.1⁻¹ = a) ↔ (y₂.1 * a * y₂.1⁻¹ = a) := by
            have := congrArg Prod.snd hEq; simpa [f] using this
          have hConjEq : y₁.1 * a * y₁.1⁻¹ = y₂.1 * a * y₂.1⁻¹ := by
            rcases y₁.2 with h1 | h1 <;> rcases y₂.2 with h2 | h2
            · exact h1.trans h2.symm
            · exact absurd (hbEq.mp h1) (fun h2' => by
                have hInv : a = a⁻¹ := h2'.symm.trans h2
                have ha2 : a ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv.mpr hInv]
                have ha1 : a = 1 := by
                  calc a = a * (a ^ 2) ^ 2 := by rw [ha2, one_pow, mul_one]
                    _ = a ^ 5 := by group
                    _ = 1 := ha5
                exact haNe1 ha1)
            · exact absurd (hbEq.mpr h2) (fun h1' => by
                have hInv : a = a⁻¹ := h1'.symm.trans h1
                have ha2 : a ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv.mpr hInv]
                have ha1 : a = 1 := by
                  calc a = a * (a ^ 2) ^ 2 := by rw [ha2, one_pow, mul_one]
                    _ = a ^ 5 := by group
                    _ = 1 := ha5
                exact haNe1 ha1)
            · exact h1.trans h2.symm
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro z
          obtain ⟨k, rfl⟩ := hSurj z
          have hInd : ∀ n : ℕ, y₁.1.1 ((a.1 ^ n) x) = y₂.1.1 ((a.1 ^ n) x) := fun n => by
            induction n with
            | zero => simpa using hxEq
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply]
              have hS1 : y₁.1.1 (a.1 ((a.1 ^ n) x)) = (y₁.1 * a * y₁.1⁻¹).1 (y₁.1.1 ((a.1 ^ n) x)) := by
                change y₁.1.1 (a.1 _) = y₁.1.1 (a.1 (y₁.1.1⁻¹ (y₁.1.1 _))); simp
              have hS2 : y₂.1.1 (a.1 ((a.1 ^ n) x)) = (y₂.1 * a * y₂.1⁻¹).1 (y₂.1.1 ((a.1 ^ n) x)) := by
                change y₂.1.1 (a.1 _) = y₂.1.1 (a.1 (y₂.1.1⁻¹ (y₂.1.1 _))); simp
              rw [hS1, hS2, hConjEq, ih]
          exact hInd k.val
        simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hfInj
      have hCardH₁ : Fintype.card H₁ = 10 := by
        rcases hD₁.ex_ref with ⟨t, htH, htNot⟩
        let e : B₁ ⊕ B₁ ≃ H₁ :=
          { toFun := fun s => match s with
              | Sum.inl b => ⟨b.1, hD₁.le b.2⟩
              | Sum.inr b => ⟨t * b.1, H₁.mul_mem htH (hD₁.le b.2)⟩
            invFun := fun g => if hg : g.1 ∈ B₁ then Sum.inl ⟨g.1, hg⟩
              else Sum.inr ⟨t⁻¹ * g.1, (hD₁.cov g.1 g.2).resolve_left hg t htH htNot⟩
            left_inv := fun s => by
              rcases s with b | b
              · simp [b.2]
              · have hNot : t * b.1 ∉ B₁ := fun h => htNot (by simpa [mul_assoc] using B₁.mul_mem h (B₁.inv_mem b.2))
                simp [hNot]
            right_inv := fun g => by by_cases hg : g.1 ∈ B₁ <;> simp [hg] }
        rw [← Fintype.card_congr e, Fintype.card_sum, h5]
      have hCardH₂ : Fintype.card H₂ = 10 := by
        rcases hD₂.ex_ref with ⟨t, htH, htNot⟩
        let e : B₁ ⊕ B₁ ≃ H₂ :=
          { toFun := fun s => match s with
              | Sum.inl b => ⟨b.1, hD₂.le b.2⟩
              | Sum.inr b => ⟨t * b.1, H₂.mul_mem htH (hD₂.le b.2)⟩
            invFun := fun g => if hg : g.1 ∈ B₁ then Sum.inl ⟨g.1, hg⟩
              else Sum.inr ⟨t⁻¹ * g.1, (hD₂.cov g.1 g.2).resolve_left hg t htH htNot⟩
            left_inv := fun s => by
              rcases s with b | b
              · simp [b.2]
              · have hNot : t * b.1 ∉ B₁ := fun h => htNot (by simpa [mul_assoc] using B₁.mul_mem h (B₁.inv_mem b.2))
                simp [hNot]
            right_inv := fun g => by by_cases hg : g.1 ∈ B₁ <;> simp [hg] }
        rw [← Fintype.card_congr e, Fintype.card_sum, h5]
      have hEq1 : H₁ = N := Subgroup.eq_of_le_of_card_ge hH₁Le (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardH₁]; exact hNCard)
      have hEq2 : H₂ = N := Subgroup.eq_of_le_of_card_ge hH₂Le (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hCardH₂]; exact hNCard)
      exact hNe (hEq1.trans hEq2.symm)
  -- Since `B₁ ≠ B₂` and both have odd prime order 3 or 5, `B₁ ⊓ B₂ = ⊥`
  have hBInter : B₁ ⊓ B₂ = ⊥ := by
    by_contra hNeBot
    have hGt1 : 1 < Fintype.card (B₁ ⊓ B₂ : Subgroup A5) := by
      by_contra hle
      have h1 : Fintype.card (B₁ ⊓ B₂ : Subgroup A5) = 1 := le_antisymm (by omega) Fintype.card_pos
      exact hNeBot (Subgroup.eq_bot_iff_forall _ |>.mpr fun x hx => by
        have : Subsingleton (B₁ ⊓ B₂ : Subgroup A5) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : (B₁ ⊓ B₂ : Subgroup A5)) 1))
    have hDvd1 : Fintype.card (B₁ ⊓ B₂ : Subgroup A5) ∣ Fintype.card B₁ := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : B₁ ⊓ B₂ ≤ B₁)
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have hDvd2 : Fintype.card (B₁ ⊓ B₂ : Subgroup A5) ∣ Fintype.card B₂ := by
      have h := Subgroup.card_dvd_of_le (inf_le_right : B₁ ⊓ B₂ ≤ B₂)
      rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have hp1 : Nat.Prime (Fintype.card B₁) := by rcases hD₁.rot_odd_prime with h | h <;> rw [h]; exact Nat.prime_three; exact Nat.prime_five
    have hp2 : Nat.Prime (Fintype.card B₂) := by rcases hD₂.rot_odd_prime with h | h <;> rw [h]; exact Nat.prime_three; exact Nat.prime_five
    have hEq1 : Fintype.card (B₁ ⊓ B₂ : Subgroup A5) = Fintype.card B₁ :=
      (Nat.dvd_prime hp1).mp hDvd1 |>.resolve_left (by omega)
    have hEq2 : Fintype.card (B₁ ⊓ B₂ : Subgroup A5) = Fintype.card B₂ :=
      (Nat.dvd_prime hp2).mp hDvd2 |>.resolve_left (by omega)
    have h1 : B₁ ⊓ B₂ = B₁ := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hEq1])
    have h2 : B₁ ⊓ B₂ = B₂ := Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hEq2])
    exact hBNe (h1.symm.trans h2)
  -- Every non-identity element of `H₁ ⊓ H₂` must lie outside BOTH `B₁` and `B₂` (order 2 vs odd order!)
  have hNotRot : ∀ g ∈ H₁ ⊓ H₂, g ≠ 1 → g ∉ B₁ ∧ g ∉ B₂ := fun g hg hg1 => by
    have hOdd : ∀ (B : Subgroup A5), (Fintype.card B = 3 ∨ Fintype.card B = 5) →
        ∀ x ∈ B, x * x = 1 → x = 1 := fun B hB x hx hx2 => by
      have hxOdd : x ^ Fintype.card B = 1 := congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hx⟩ : B)))
      rcases hB with h3 | h5
      · rw [h3, pow3_of_sq hx2] at hxOdd; exact hxOdd
      · rw [h5, pow5_of_sq hx2] at hxOdd; exact hxOdd
    constructor
    · intro hgB1
      by_cases hgB2 : g ∈ B₂
      · exact hg1 (Subgroup.mem_bot.mp (hBInter ▸ Subgroup.mem_inf.mpr ⟨hgB1, hgB2⟩))
      · exact hg1 (hOdd B₁ hD₁.rot_odd_prime g hgB1 (hD₂.ref_sq g hg.2 hgB2))
    · intro hgB2
      by_cases hgB1 : g ∈ B₁
      · exact hg1 (Subgroup.mem_bot.mp (hBInter ▸ Subgroup.mem_inf.mpr ⟨hgB1, hgB2⟩))
      · exact hg1 (hOdd B₂ hD₂.rot_odd_prime g hgB2 (hD₁.ref_sq g hg.1 hgB1))
  by_cases hBot : H₁ ⊓ H₂ = ⊥
  · exact Or.inl hBot
  · right
    obtain ⟨t₀, ht₀Mem, ht₀Ne1⟩ : ∃ t₀ ∈ H₁ ⊓ H₂, t₀ ≠ 1 := by
      by_contra hAll; push Not at hAll
      exact hBot (Subgroup.eq_bot_iff_forall _ |>.mpr hAll)
    have hNot := hNotRot t₀ ht₀Mem ht₀Ne1
    refine ⟨t₀, ht₀Mem.1, hNot.1, ht₀Mem.2, hNot.2, fun g hg => ?_⟩
    by_cases hg1 : g = 1
    · exact Or.inl hg1
    · right
      have hgNot := hNotRot g hg hg1
      have hProdB1 : t₀⁻¹ * g ∈ B₁ := (hD₁.cov g hg.1).resolve_left hgNot.1 t₀ ht₀Mem.1 hNot.1
      have hProdB2 : t₀⁻¹ * g ∈ B₂ := (hD₂.cov g hg.2).resolve_left hgNot.2 t₀ ht₀Mem.2 hNot.2
      have hProd1 : t₀⁻¹ * g = 1 := Subgroup.mem_bot.mp (hBInter ▸ Subgroup.mem_inf.mpr ⟨hProdB1, hProdB2⟩)
      exact (inv_mul_eq_one.mp hProd1).symm

/-- Embed a dihedral subgroup `H = (B, t)` into `GenDih A` given `φ : B →* A` and offset `c : A` (`c^2 = 1`). -/
private noncomputable def dihedralToGenDih {G A : Type} [Group G] [Fintype G] [CommGroup A]
    {H B : Subgroup G} (hD : IsDihedralSubgroup H B) (t : G) (htH : t ∈ H) (htNot : t ∉ B)
    (φ : B →* A) (c : A) (hc2 : c * c = 1) : H →* GenDih A := by
  classical
  have htInv : t⁻¹ = t := inv_eq_of_mul_eq_one_right (hD.ref_sq t htH htNot)
  have hRotOf : ∀ g : H, g.1 ∉ B → g.1 * t ∈ B := fun g hgNot => by
    have h1 : t⁻¹ * g.1 ∈ B := (hD.cov g.1 g.2).resolve_left hgNot t htH htNot
    have h2 : t * (t⁻¹ * g.1) * t = (t⁻¹ * g.1)⁻¹ := hD.ref_conj t htH htNot _ h1
    have h3 : g.1 * t = (t⁻¹ * g.1)⁻¹ := by simpa [mul_assoc] using h2
    exact h3 ▸ B.inv_mem h1
  let f : H → GenDih A := fun g =>
    if hg : g.1 ∈ B then ⟨φ ⟨g.1, hg⟩, false⟩
    else ⟨φ ⟨g.1 * t, hRotOf g hg⟩ * c, true⟩
  have hfMul : ∀ x y : H, f (x * y) = f x * f y := fun x y => by
    by_cases hx : x.1 ∈ B <;> by_cases hy : y.1 ∈ B
    · have hxy : (x * y).1 ∈ B := B.mul_mem hx hy
      simp only [f, hx, hy, hxy, ↓reduceDIte]
      change (⟨φ ⟨x.1 * y.1, hxy⟩, false⟩ : GenDih A) = ⟨φ ⟨x.1, hx⟩ * φ ⟨y.1, hy⟩, false⟩
      rw [← map_mul]; rfl
    · have hxyNot : (x * y).1 ∉ B := fun h => hy (by simpa [mul_assoc] using B.mul_mem (B.inv_mem hx) h)
      simp only [f, hx, hy, hxyNot, ↓reduceDIte]
      change (⟨φ ⟨x.1 * y.1 * t, _⟩ * c, true⟩ : GenDih A) = ⟨φ ⟨x.1, hx⟩ * (φ ⟨y.1 * t, _⟩ * c), true⟩
      rw [← mul_assoc, ← map_mul]
      congr 2; exact congrArg φ (Subtype.ext (by change x.1 * y.1 * t = x.1 * (y.1 * t); group))
    · have hxyNot : (x * y).1 ∉ B := fun h => hx (by simpa [mul_assoc] using B.mul_mem h (B.inv_mem hy))
      simp only [f, hx, hy, hxyNot, ↓reduceDIte]
      change (⟨φ ⟨x.1 * y.1 * t, _⟩ * c, true⟩ : GenDih A) = ⟨φ ⟨x.1 * t, _⟩ * c * (φ ⟨y.1, hy⟩)⁻¹, true⟩
      rw [mul_comm (φ ⟨x.1 * t, _⟩) c, mul_assoc c, ← map_inv, ← map_mul, mul_comm c]
      congr 2; apply congrArg φ; apply Subtype.ext
      change x.1 * y.1 * t = x.1 * t * y.1⁻¹
      rw [← hD.ref_conj t htH htNot y.1 hy]
      calc x.1 * y.1 * t = x.1 * (t * t) * y.1 * t := by rw [hD.ref_sq t htH htNot, mul_one]
        _ = x.1 * t * (t * y.1 * t) := by group
    · have hxy : (x * y).1 ∈ B := by
        have h1 : x.1 * t ∈ B := hRotOf x hx
        have h2 : t * y.1 ∈ B := htInv ▸ (hD.cov y.1 y.2).resolve_left hy t htH htNot
        have hEq : x.1 * y.1 = (x.1 * t) * (t * y.1) := by
          calc x.1 * y.1 = x.1 * (t * t) * y.1 := by rw [hD.ref_sq t htH htNot, mul_one]
            _ = (x.1 * t) * (t * y.1) := by group
        change x.1 * y.1 ∈ B; rw [hEq]; exact B.mul_mem h1 h2
      simp only [f, hx, hy, hxy, ↓reduceDIte]
      change (⟨φ ⟨x.1 * y.1, hxy⟩, false⟩ : GenDih A) = ⟨φ ⟨x.1 * t, _⟩ * c * (φ ⟨y.1 * t, _⟩ * c)⁻¹, false⟩
      have hcInv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
      rw [mul_inv, hcInv, mul_comm (φ ⟨y.1 * t, _⟩)⁻¹ c, ← mul_assoc (φ ⟨x.1 * t, _⟩ * c), mul_assoc (φ ⟨x.1 * t, _⟩) c c,
        hc2, mul_one, ← map_inv, ← map_mul]
      congr 1; apply congrArg φ; apply Subtype.ext
      change x.1 * y.1 = (x.1 * t) * (y.1 * t)⁻¹
      have hty : (y.1 * t)⁻¹ = t * y.1 := by
        rw [mul_inv_rev, htInv, inv_eq_of_mul_eq_one_right (hD.ref_sq y.1 y.2 hy)]
      rw [hty]
      calc x.1 * y.1 = x.1 * (t * t) * y.1 := by rw [hD.ref_sq t htH htNot, mul_one]
        _ = (x.1 * t) * (t * y.1) := by group
  exact
    { toFun := f
      map_one' := by
        simp only [f, OneMemClass.coe_one, B.one_mem, ↓reduceDIte]
        change GenDih.mk (φ 1) false = GenDih.one
        rw [map_one]; rfl
      map_mul' := hfMul }

private lemma dihedralToGenDih_injective {G A : Type} [Group G] [Fintype G] [CommGroup A]
    {H B : Subgroup G} (hD : IsDihedralSubgroup H B) (t : G) (htH : t ∈ H) (htNot : t ∉ B)
    (φ : B →* A) (hφInj : Function.Injective φ) (c : A) (hc2 : c * c = 1) :
    Function.Injective (dihedralToGenDih hD t htH htNot φ c hc2) := fun x y hEq => by
  change (if _ : x.1 ∈ B then _ else _) = (if _ : y.1 ∈ B then _ else _) at hEq
  by_cases hx : x.1 ∈ B <;> by_cases hy : y.1 ∈ B
  · simp only [hx, hy, ↓reduceDIte] at hEq
    exact Subtype.ext (congrArg (Subtype.val : B → G) (hφInj (congrArg GenDih.rot hEq)))
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq)
  · simp only [hx, hy, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq)
  · simp only [hx, hy, ↓reduceDIte] at hEq
    have hRot : φ ⟨x.1 * t, _⟩ = φ ⟨y.1 * t, _⟩ := mul_right_cancel (congrArg GenDih.rot hEq)
    have hxt : x.1 * t = y.1 * t := congrArg Subtype.val (hφInj hRot)
    exact Subtype.ext (mul_right_cancel hxt)

/-- Every pair `(H, K)` of proper nontetrahedral subgroups of `A₅` admits a
`CompatiblePairEmbedding` into a finite group with an abelian subgroup of index `≤ 2`. -/
lemma a5_properNontetrahedral_pair_embedding {H K : Subgroup A5}
    (hH : H ≠ ⊤) (hH12 : Fintype.card H ≠ 12) (hK : K ≠ ⊤) (hK12 : Fintype.card K ≠ 12) :
    Nonempty (CompatiblePairEmbedding H K) := by
  -- Helper for one Abelian `A` and one Dihedral `D = (B, ...)`
  have hAbDih : ∀ (A D B : Subgroup A5), (∀ x y : A, x * y = y * x) →
      (A ≠ ⊤ ∧ Fintype.card A ≠ 12) → IsDihedralSubgroup D B →
      Nonempty (CompatiblePairEmbedding A D) := fun A D B hAAb ⟨hANe, hA12⟩ hD => by
    let : CommGroup A := { (inferInstance : Group A) with mul_comm := hAAb }
    let : CommGroup B := { (inferInstance : Group B) with mul_comm := hD.rot_ab }
    by_cases hJLeB : A ⊓ D ≤ B
    · -- Subcase 4a: `A ⊓ D ≤ B` → embed in `GenDih (AbelianPushout A B)`
      let N : Subgroup (A × B) :=
        { carrier := { p : A × B | (p.1 : A5) * (p.2 : A5) = 1 }
          one_mem' := by simp
          mul_mem' := fun {p q} hp hq => by
            change (p.1 : A5) * (q.1 : A5) * ((p.2 : A5) * (q.2 : A5)) = 1
            have hComm : (p.2 : A5) * (q.2 : A5) = (q.2 : A5) * (p.2 : A5) := congrArg Subtype.val (hD.rot_ab p.2 q.2)
            rw [hComm]; calc (p.1 : A5) * (q.1 : A5) * ((q.2 : A5) * (p.2 : A5))
              = (p.1 : A5) * ((q.1 : A5) * (q.2 : A5)) * (p.2 : A5) := by group
              _ = (p.1 : A5) * 1 * (p.2 : A5) := by rw [hq]
              _ = 1 := by rw [mul_one]; exact hp
          inv_mem' := fun {p} hp => by
            change (p.1 : A5)⁻¹ * (p.2 : A5)⁻¹ = 1
            have h1 : (p.2 : A5) = (p.1 : A5)⁻¹ := eq_inv_of_mul_eq_one_right hp
            rw [h1, inv_inv, inv_mul_cancel] }
      let P := (A × B) ⧸ N
      have : Finite P := Finite.of_surjective (QuotientGroup.mk : A × B → P) Quotient.mk_surjective
      let : Fintype P := Fintype.ofFinite P
      let jA : A →* P := (QuotientGroup.mk' N).comp (MonoidHom.inl A B)
      let jB : B →* P := (QuotientGroup.mk' N).comp (MonoidHom.inr A B)
      have hjBInj : Function.Injective jB := fun x y hEq => by
        have hMem : ((1 : A), x)⁻¹ * ((1 : A), y) ∈ N := QuotientGroup.eq.mp hEq
        change (1⁻¹ * 1 : A5) * ((x : A5)⁻¹ * (y : A5)) = 1 at hMem
        simp only [inv_one, mul_one, one_mul] at hMem
        exact Subtype.ext (inv_mul_eq_one.mp hMem)
      rcases hD.ex_ref with ⟨t, htD, htNot⟩
      let ιL : A →* GenDih P :=
        { toFun := fun a => ⟨jA a, false⟩
          map_one' := by simp; rfl
          map_mul' := fun a₁ a₂ => by simp [map_mul]; rfl }
      let ιR : D →* GenDih P := dihedralToGenDih hD t htD htNot jB 1 (mul_one 1)
      exact ⟨{
        R := GenDih P
        grpR := inferInstance
        finR := inferInstance
        decR := inferInstance
        idxLeTwo := genDih_hasIndexLeTwoAbelian P
        ιL := ιL
        ιR := ιR
        injL := fun x y hEq => by
          have hP : jA x = jA y := congrArg GenDih.rot hEq
          have hMem : (x, (1 : B))⁻¹ * (y, (1 : B)) ∈ N := QuotientGroup.eq.mp hP
          change (x : A5)⁻¹ * (y : A5) * (1⁻¹ * 1) = 1 at hMem
          simp only [inv_one, mul_one] at hMem
          exact Subtype.ext (inv_mul_eq_one.mp hMem)
        injR := dihedralToGenDih_injective hD t htD htNot jB hjBInj 1 (mul_one 1)
        agree := fun x hxA hxD => by
          have hxB : x ∈ B := hJLeB ⟨hxA, hxD⟩
          change (⟨jA ⟨x, hxA⟩, false⟩ : GenDih P) = if h : x ∈ B then ⟨jB ⟨x, h⟩, false⟩ else _
          simp only [hxB, ↓reduceDIte]
          congr 1; apply QuotientGroup.eq.mpr
          change (x⁻¹ * 1 : A5) * (1⁻¹ * x) = 1; group
        exact_inter := fun x y hEq => by
          change (⟨jA x, false⟩ : GenDih P) = if h : y.1 ∈ B then ⟨jB ⟨y.1, h⟩, false⟩ else _ at hEq
          by_cases hyB : y.1 ∈ B
          · simp only [hyB, ↓reduceDIte] at hEq
            have hMem : (x, (1 : B))⁻¹ * ((1 : A), ⟨y.1, hyB⟩) ∈ N := QuotientGroup.eq.mp (congrArg GenDih.rot hEq)
            change ((x : A5)⁻¹ * 1) * (1⁻¹ * y.1) = 1 at hMem
            simp only [mul_one, inv_one, one_mul] at hMem
            exact inv_mul_eq_one.mp hMem
          · simp only [hyB, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq) }⟩
    · -- Subcase 4b: `∃ t₀ ∈ (A ⊓ D) \ B`: centralizer of `t₀` in `D` is `{1, t₀}`, so `A ⊓ D = {1, t₀}` and `|A| ∈ {2, 4}`!
      obtain ⟨t₀, ⟨ht₀A, ht₀D⟩, ht₀Not⟩ : ∃ t₀ : A5, t₀ ∈ A ⊓ D ∧ t₀ ∉ B := by
        by_contra hAll; push Not at hAll; exact hJLeB hAll
      have ht₀Sq : t₀ * t₀ = 1 := hD.ref_sq t₀ ht₀D ht₀Not
      have ht₀Ne1 : t₀ ≠ 1 := fun h => ht₀Not (h ▸ B.one_mem)
      -- Every `x ∈ A ⊓ D` commutes with `t₀`, hence `x ∈ {1, t₀}`!
      have hInterEq : ∀ x : A5, x ∈ A ⊓ D → x = 1 ∨ x = t₀ := fun x ⟨hxA, hxD⟩ => by
        have hComm : t₀ * x = x * t₀ := congrArg Subtype.val (hAAb ⟨t₀, ht₀A⟩ ⟨x, hxA⟩)
        have hConj : t₀ * x * t₀ = x := by rw [hComm, mul_assoc, ht₀Sq, mul_one]
        by_cases hxB : x ∈ B
        · left
          have hInv : x⁻¹ = x := (hD.ref_conj t₀ ht₀D ht₀Not x hxB).symm.trans hConj
          have hxSq : x * x = 1 := by calc x * x = x⁻¹ * x := by rw [hInv]
            _ = 1 := inv_mul_cancel x
          have hxOdd : x ^ Fintype.card B = 1 := congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hxB⟩ : B)))
          rcases hD.rot_odd_prime with h3 | h5
          · rw [h3, pow3_of_sq hxSq] at hxOdd; exact hxOdd
          · rw [h5, pow5_of_sq hxSq] at hxOdd; exact hxOdd
        · right
          have hxtB : t₀⁻¹ * x ∈ B := (hD.cov x hxD).resolve_left hxB t₀ ht₀D ht₀Not
          have ht₀Inv : t₀⁻¹ = t₀ := inv_eq_of_mul_eq_one_right ht₀Sq
          have hProd : t₀ * x ∈ B := ht₀Inv ▸ hxtB
          have hProdSq : (t₀ * x) * (t₀ * x) = 1 := by
            have hxSq : x * x = 1 := hD.ref_sq x hxD hxB
            calc t₀ * x * (t₀ * x) = t₀ * (x * t₀) * x := by group
              _ = t₀ * (t₀ * x) * x := by rw [← hComm]
              _ = (t₀ * t₀) * (x * x) := by group
              _ = 1 := by rw [ht₀Sq, hxSq, mul_one]
          have hProdOdd : (t₀ * x) ^ Fintype.card B = 1 := congrArg Subtype.val (pow_card_eq_one (x := (⟨t₀ * x, hProd⟩ : B)))
          have hProd1 : t₀ * x = 1 := by
            rcases hD.rot_odd_prime with h3 | h5
            · rw [h3, pow3_of_sq hProdSq] at hProdOdd; exact hProdOdd
            · rw [h5, pow5_of_sq hProdSq] at hProdOdd; exact hProdOdd
          calc x = (t₀ * t₀) * x := by rw [ht₀Sq, one_mul]
            _ = t₀ * (t₀ * x) := by group
            _ = t₀ := by rw [hProd1, mul_one]
      -- Since `t₀ ∈ A` has order 2 and `|A| ∣ 60`, `|A| < 12`, and `A` is abelian, `|A| ∈ {2, 4}`!
      have hACard : Fintype.card A = 2 ∨ Fintype.card A = 4 := by
        have hDvd2 : 2 ∣ Fintype.card A := by
          have hOrd : orderOf (⟨t₀, ht₀A⟩ : A) = 2 :=
            orderOf_eq_prime (Subtype.ext (by simpa [sq] using ht₀Sq)) (fun h => ht₀Ne1 (congrArg Subtype.val h))
          exact hOrd ▸ orderOf_dvd_card
        have hLe12 : Fintype.card A ≤ 12 := a5_proper_subgroup_card_le_12 hANe
        have hDvd60 : Fintype.card A ∣ 60 := by
          have h := Subgroup.card_subgroup_dvd_card A
          rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_A5] at h
        have hNe6 : Fintype.card A ≠ 6 := fun h6 => by
          have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
          obtain ⟨c, hcOrd⟩ := exists_prime_orderOf_dvd_card (G := A) 3 (by rw [h6]; decide)
          have htc6 : (t₀ * c.1) ^ 6 = 1 :=
            congrArg Subtype.val (show ((⟨t₀, ht₀A⟩ : A) * c) ^ 6 = 1 by rw [← h6]; exact pow_card_eq_one)
          have hComm : t₀ * c.1 = c.1 * t₀ := congrArg Subtype.val (hAAb ⟨t₀, ht₀A⟩ c)
          rcases a5_no_order_6 (t₀ * c.1) htc6 with h2 | h3
          · rw [Commute.mul_pow hComm, sq, ht₀Sq, one_mul] at h2
            have hc3 : c.1 ^ 3 = 1 := congrArg Subtype.val (hcOrd ▸ pow_orderOf_eq_one c)
            have hc1 : c = 1 := Subtype.ext (by
              have : c.1 = c.1 ^ 3 * (c.1 ^ 2)⁻¹ := by group
              rw [this, hc3, h2, inv_one, mul_one]; rfl)
            rw [hc1, orderOf_one] at hcOrd; omega
          · rw [Commute.mul_pow hComm, show c.1 ^ 3 = 1 from congrArg Subtype.val (hcOrd ▸ pow_orderOf_eq_one c),
              mul_one, pow3_of_sq ht₀Sq] at h3
            exact ht₀Ne1 h3
        have hNe10 : Fintype.card A ≠ 10 := fun h10 => by
          have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
          obtain ⟨c, hcOrd⟩ := exists_prime_orderOf_dvd_card (G := A) 5 (by rw [h10]; decide)
          have htc10 : (t₀ * c.1) ^ 10 = 1 :=
            congrArg Subtype.val (show ((⟨t₀, ht₀A⟩ : A) * c) ^ 10 = 1 by rw [← h10]; exact pow_card_eq_one)
          have hComm : t₀ * c.1 = c.1 * t₀ := congrArg Subtype.val (hAAb ⟨t₀, ht₀A⟩ c)
          rcases a5_no_order_10 (t₀ * c.1) htc10 with h2 | h5
          · rw [Commute.mul_pow hComm, sq, ht₀Sq, one_mul] at h2
            have hc5 : c.1 ^ 5 = 1 := congrArg Subtype.val (hcOrd ▸ pow_orderOf_eq_one c)
            have hc1 : c = 1 := Subtype.ext (by
              calc c.1 = c.1 * (c.1 ^ 2) ^ 2 := by rw [h2, one_pow, mul_one]
                _ = c.1 ^ 5 := by group
                _ = 1 := hc5)
            rw [hc1, orderOf_one] at hcOrd; omega
          · rw [Commute.mul_pow hComm, show c.1 ^ 5 = 1 from congrArg Subtype.val (hcOrd ▸ pow_orderOf_eq_one c),
              mul_one, pow5_of_sq ht₀Sq] at h5
            exact ht₀Ne1 h5
        interval_cases hC : Fintype.card A <;> omega
      rcases hACard with hA2 | hA4
      · -- `|A| = 2`: so `A = {1, t₀} ≤ D`, embed directly into `D`!
        have hALeD : A ≤ D := fun x hx => by
          have hUniv : (Finset.univ : Finset A) = {1, ⟨t₀, ht₀A⟩} :=
            (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_univ, hA2, Finset.card_pair (fun h => ht₀Ne1 (congrArg Subtype.val h).symm)])).symm
          have hMem : (⟨x, hx⟩ : A) ∈ ({1, ⟨t₀, ht₀A⟩} : Finset A) := hUniv ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hMem
          rcases hMem with h | h
          · rw [show x = 1 from congrArg Subtype.val h]; exact D.one_mem
          · rw [show x = t₀ from congrArg Subtype.val h]; exact ht₀D
        exact ⟨{
          R := D
          grpR := inferInstance
          finR := inferInstance
          decR := inferInstance
          idxLeTwo := hD.hasIndexLeTwoAbelian
          ιL := Subgroup.inclusion hALeD
          ιR := MonoidHom.id D
          injL := Subgroup.inclusion_injective hALeD
          injR := Function.injective_id
          agree := fun _ _ _ => rfl
          exact_inter := fun _ _ hEq => congrArg Subtype.val hEq }⟩
      · -- `|A| = 4`: `A ≅ J × C₂`, embed `A` into `D × Multiplicative (ZMod 2)`!
        let J : Subgroup A := Subgroup.zpowers (⟨t₀, ht₀A⟩ : A)
        have hJMem : ∀ x : A, x ∈ J ↔ x.1 = 1 ∨ x.1 = t₀ := fun x => by
          constructor
          · intro hx; rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, hk⟩
            have h2 : (⟨t₀, ht₀A⟩ : A) ^ (2 : ℕ) = 1 := Subtype.ext (by simpa [sq] using ht₀Sq)
            have hRem : (⟨t₀, ht₀A⟩ : A) ^ k = (⟨t₀, ht₀A⟩ : A) ^ (k % 2).toNat := by
              have h2z : (⟨t₀, ht₀A⟩ : A) ^ (2 : ℤ) = 1 := by exact_mod_cast h2
              conv_lhs => rw [← Int.mul_ediv_add_emod k 2, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
              rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
            rw [hRem] at hk
            have hLt : (k % 2).toNat < 2 := by have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2); omega
            interval_cases (k % 2).toNat
            · left; exact (congrArg Subtype.val hk).symm
            · right; exact (congrArg Subtype.val hk).symm.trans (by simp)
          · rintro (h | h)
            · rw [show x = 1 from Subtype.ext h]; exact J.one_mem
            · rw [show x = ⟨t₀, ht₀A⟩ from Subtype.ext h]; exact Subgroup.mem_zpowers _
        have hJCard : Fintype.card J = 2 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
          exact orderOf_eq_prime (Subtype.ext (by simpa [sq] using ht₀Sq)) (fun h => ht₀Ne1 (congrArg Subtype.val h))
        obtain ⟨e, heNot⟩ : ∃ e : A, e ∉ J := by
          by_contra hAll; push Not at hAll
          have hEq : J = ⊤ := eq_top_iff.mpr fun x _ => hAll x
          have hC := congrArg (fun S : Subgroup A => Fintype.card S) hEq
          rw [hJCard, Fintype.card_congr Subgroup.topEquiv.toEquiv, hA4] at hC; omega
        have hASq : ∀ x : A, x * x = 1 := fun x => by
          have hx4 : x.1 ^ 4 = 1 :=
            congrArg Subtype.val (show x ^ 4 = 1 by rw [← hA4]; exact pow_card_eq_one)
          exact Subtype.ext (by simpa [sq] using a5_no_order_4 x.1 hx4)
        have hIdxJ : J.index = 2 := by
          have hM := J.index_mul_card
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hJCard, hA4] at hM; omega
        have hCovJ : ∀ x : A, x ∉ J → x * e ∈ J := fun x hxNot => by
          have hCardQ : Fintype.card (A ⧸ J) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hIdxJ
          have hNe1 : (e : A ⧸ J) ≠ 1 := fun h => heNot (QuotientGroup.eq_one_iff _ |>.mp h)
          have hNe2 : (x : A ⧸ J) ≠ 1 := fun h => hxNot (QuotientGroup.eq_one_iff _ |>.mp h)
          have hUniv : (Finset.univ : Finset (A ⧸ J)) = {1, (e : A ⧸ J)} :=
            (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              (by rw [Finset.card_univ, hCardQ, Finset.card_pair hNe1.symm])).symm
          have hSame : (x : A ⧸ J) = (e : A ⧸ J) := by
            have hM : (x : A ⧸ J) ∈ ({1, (e : A ⧸ J)} : Finset _) := hUniv ▸ Finset.mem_univ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hM
            exact hM.resolve_left hNe2
          have h1 : x⁻¹ * e ∈ J := QuotientGroup.eq.mp hSame
          have hxInv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (hASq x)
          rwa [hxInv] at h1
        have hJInD : ∀ x : A, x ∈ J → x.1 ∈ D := fun x hx => by
          rcases (hJMem x).mp hx with h1 | h2
          · exact h1 ▸ D.one_mem
          · exact h2 ▸ ht₀D
        let ιL : A →* D × Multiplicative (ZMod 2) :=
          { toFun := fun x =>
              if hx : x ∈ J then (⟨x.1, hJInD x hx⟩, 1)
              else (⟨(x * e).1, hJInD (x * e) (hCovJ x hx)⟩, Multiplicative.ofAdd 1)
            map_one' := by simp [J.one_mem]
            map_mul' := fun x y => by
              by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
              · simp only [hx, hy, J.mul_mem hx hy, ↓reduceDIte]; ext <;> simp
              · have hxy : x * y ∉ J := fun h => hy (by simpa [mul_assoc] using J.mul_mem (J.inv_mem hx) h)
                simp only [hx, hy, hxy, ↓reduceDIte]
                apply Prod.ext
                · apply Subtype.ext; change x.1 * y.1 * e.1 = x.1 * (y.1 * e.1); group
                · simp
              · have hxy : x * y ∉ J := fun h => hx (by simpa [mul_assoc] using J.mul_mem h (J.inv_mem hy))
                simp only [hx, hy, hxy, ↓reduceDIte]
                apply Prod.ext
                · apply Subtype.ext; change x.1 * y.1 * e.1 = x.1 * e.1 * y.1
                  have hComm := congrArg Subtype.val (hAAb e y); change e.1 * y.1 = y.1 * e.1 at hComm
                  rw [mul_assoc x.1, ← hComm, ← mul_assoc]
                · simp
              · have hxy : x * y ∈ J := by
                  have h1 : (x * e) * (y * e) ∈ J := J.mul_mem (hCovJ x hx) (hCovJ y hy)
                  have hEq : (x * e) * (y * e) = x * y := by
                    rw [mul_assoc x e, mul_comm e (y * e), mul_assoc y e e, hASq e, mul_one]
                  exact hEq ▸ h1
                simp only [hx, hy, hxy, ↓reduceDIte]
                apply Prod.ext
                · apply Subtype.ext; change x.1 * y.1 = (x.1 * e.1) * (y.1 * e.1)
                  have hEq : (x * e) * (y * e) = x * y := by
                    rw [mul_assoc x e, mul_comm e (y * e), mul_assoc y e e, hASq e, mul_one]
                  exact (congrArg Subtype.val hEq).symm
                · exact multZMod2_sq.symm }
        let ιR : D →* D × Multiplicative (ZMod 2) := MonoidHom.inl D (Multiplicative (ZMod 2))
        exact ⟨{
          R := D × Multiplicative (ZMod 2)
          grpR := inferInstance
          finR := inferInstance
          decR := inferInstance
          idxLeTwo := hasIndexLeTwoAbelian_prod_comm hD.hasIndexLeTwoAbelian
          ιL := ιL
          ιR := ιR
          injL := fun x y hEq => by
            by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
            · simp only [ιL, MonoidHom.coe_mk, OneHom.coe_mk, hx, hy, ↓reduceDIte] at hEq
              exact Subtype.ext (congrArg (fun p : D × Multiplicative (ZMod 2) => p.1.1) hEq)
            · simp only [ιL, MonoidHom.coe_mk, OneHom.coe_mk, hx, hy, ↓reduceDIte] at hEq
              exact absurd (congrArg Prod.snd hEq) multZMod2_one_ne
            · simp only [ιL, MonoidHom.coe_mk, OneHom.coe_mk, hx, hy, ↓reduceDIte] at hEq
              exact absurd (congrArg Prod.snd hEq).symm multZMod2_one_ne
            · simp only [ιL, MonoidHom.coe_mk, OneHom.coe_mk, hx, hy, ↓reduceDIte] at hEq
              have hxe : x * e = y * e := Subtype.ext (congrArg (fun p : D × Multiplicative (ZMod 2) => p.1.1) hEq)
              exact mul_right_cancel hxe
          injR := fun _ _ hEq => congrArg Prod.fst hEq
          agree := fun x hxA hxD => by
            have hxJ : (⟨x, hxA⟩ : A) ∈ J := (hJMem ⟨x, hxA⟩).mpr (hInterEq x ⟨hxA, hxD⟩)
            simp only [ιL, ιR, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.inl_apply, hxJ, ↓reduceDIte]
          exact_inter := fun x y hEq => by
            by_cases hx : x ∈ J
            · simp only [ιL, ιR, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.inl_apply, hx, ↓reduceDIte] at hEq
              exact congrArg (fun p : D × Multiplicative (ZMod 2) => p.1.1) hEq
            · simp only [ιL, ιR, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.inl_apply, hx, ↓reduceDIte] at hEq
              exact absurd (congrArg Prod.snd hEq).symm multZMod2_one_ne }⟩
  -- Now dispatch all 4 combinations of `(H, K)`!
  rcases a5_properNontetrahedral_classify hH hH12 with hHAb | ⟨B₁, hD₁⟩
  · rcases a5_properNontetrahedral_classify hK hK12 with hKAb | ⟨B₂, hD₂⟩
    · exact ⟨compatiblePairEmbedding_of_abelian H K hHAb hKAb⟩
    · exact hAbDih H K B₂ hHAb ⟨hH, hH12⟩ hD₂
  · rcases a5_properNontetrahedral_classify hK hK12 with hKAb | ⟨B₂, hD₂⟩
    · obtain ⟨e⟩ := hAbDih K H B₁ hKAb ⟨hK, hK12⟩ hD₁
      exact ⟨e.symm⟩
    · -- Both `H` and `K` are dihedral!
      by_cases hEq : H = K
      · subst hEq
        exact ⟨{
          R := H
          grpR := inferInstance
          finR := inferInstance
          decR := inferInstance
          idxLeTwo := hD₁.hasIndexLeTwoAbelian
          ιL := MonoidHom.id H
          ιR := MonoidHom.id H
          injL := Function.injective_id
          injR := Function.injective_id
          agree := fun _ _ _ => rfl
          exact_inter := fun _ _ hEq => congrArg Subtype.val hEq }⟩
      · let : CommGroup B₁ := { (inferInstance : Group B₁) with mul_comm := hD₁.rot_ab }
        let : CommGroup B₂ := { (inferInstance : Group B₂) with mul_comm := hD₂.rot_ab }
        rcases a5_distinct_dihedral_inter hD₁ hD₂ hEq with hBot | ⟨t₀, ht₀H, ht₀Not1, ht₀K, ht₀Not2, hOnly⟩
        · -- Disjoint intersection (`H ⊓ K = ⊥`): use `GenDih (B₁ × B₂ × Multiplicative (ZMod 2))`!
          rcases hD₁.ex_ref with ⟨t₁, ht₁H, ht₁Not⟩
          rcases hD₂.ex_ref with ⟨t₂, ht₂K, ht₂Not⟩
          let A3 := B₁ × B₂ × Multiplicative (ZMod 2)
          let φ₁ : B₁ →* A3 :=
            { toFun := fun b => (b, 1, 1), map_one' := rfl,
              map_mul' := fun _ _ => Prod.ext rfl (Prod.ext (mul_one _).symm (mul_one _).symm) }
          let φ₂ : B₂ →* A3 :=
            { toFun := fun b => (1, b, 1), map_one' := rfl,
              map_mul' := fun _ _ => Prod.ext (mul_one _).symm (Prod.ext rfl (mul_one _).symm) }
          have hc2 : ((1 : B₁), (1 : B₂), Multiplicative.ofAdd (1 : ZMod 2)) *
              ((1 : B₁), (1 : B₂), Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
            Prod.ext (mul_one _) (Prod.ext (mul_one _) multZMod2_sq)
          let ιL := dihedralToGenDih hD₁ t₁ ht₁H ht₁Not φ₁ 1 (mul_one 1)
          let ιR := dihedralToGenDih hD₂ t₂ ht₂K ht₂Not φ₂ (1, 1, Multiplicative.ofAdd 1) hc2
          exact ⟨{
            R := GenDih A3
            grpR := inferInstance
            finR := inferInstance
            decR := inferInstance
            idxLeTwo := genDih_hasIndexLeTwoAbelian A3
            ιL := ιL
            ιR := ιR
            injL := dihedralToGenDih_injective hD₁ t₁ ht₁H ht₁Not φ₁ (fun _ _ h => congrArg Prod.fst h) 1 (mul_one 1)
            injR := dihedralToGenDih_injective hD₂ t₂ ht₂K ht₂Not φ₂ (fun _ _ h => congrArg (fun p : A3 => p.2.1) h) _ hc2
            agree := fun x hxH hxK => by
              have hx1 : x = 1 := Subgroup.mem_bot.mp (hBot ▸ Subgroup.mem_inf.mpr ⟨hxH, hxK⟩)
              subst hx1; exact (map_one ιL).trans (map_one ιR).symm
            exact_inter := fun x y hEq => by
              change (if _ : x.1 ∈ B₁ then _ else _) = (if _ : y.1 ∈ B₂ then _ else _) at hEq
              by_cases hx : x.1 ∈ B₁ <;> by_cases hy : y.1 ∈ B₂
              · simp only [hx, hy, ↓reduceDIte] at hEq
                have hx1 : x.1 = 1 := congrArg (fun g : GenDih A3 => g.rot.1.1) hEq
                have hy1 : (1 : A5) = y.1 := congrArg (fun g : GenDih A3 => g.rot.2.1.1) hEq
                exact hx1.trans hy1
              · simp only [hx, hy, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq)
              · simp only [hx, hy, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq)
              · simp only [hx, hy, ↓reduceDIte] at hEq
                have hC : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd (1 : ZMod 2) := by
                  have h3 := congrArg (fun g : GenDih A3 => g.rot.2.2) hEq
                  change (1 : Multiplicative (ZMod 2)) * 1 = 1 * Multiplicative.ofAdd (1 : ZMod 2) at h3
                  simpa using h3
                exact absurd hC multZMod2_one_ne }⟩
        · -- Single common involution `t₀`: use `GenDih (B₁ × B₂)` with common reflection `t₀`!
          let φ₁ : B₁ →* B₁ × B₂ := MonoidHom.inl B₁ B₂
          let φ₂ : B₂ →* B₁ × B₂ := MonoidHom.inr B₁ B₂
          let ιL := dihedralToGenDih hD₁ t₀ ht₀H ht₀Not1 φ₁ 1 (mul_one 1)
          let ιR := dihedralToGenDih hD₂ t₀ ht₀K ht₀Not2 φ₂ 1 (mul_one 1)
          exact ⟨{
            R := GenDih (B₁ × B₂)
            grpR := inferInstance
            finR := inferInstance
            decR := inferInstance
            idxLeTwo := genDih_hasIndexLeTwoAbelian (B₁ × B₂)
            ιL := ιL
            ιR := ιR
            injL := dihedralToGenDih_injective hD₁ t₀ ht₀H ht₀Not1 φ₁ (fun _ _ h => congrArg Prod.fst h) 1 (mul_one 1)
            injR := dihedralToGenDih_injective hD₂ t₀ ht₀K ht₀Not2 φ₂ (fun _ _ h => congrArg Prod.snd h) 1 (mul_one 1)
            agree := fun x hxH hxK => by
              rcases hOnly x ⟨hxH, hxK⟩ with hx1 | hxt₀
              · subst hx1; exact (map_one ιL).trans (map_one ιR).symm
              · subst x
                change (if h : t₀ ∈ B₁ then _ else _) = (if h : t₀ ∈ B₂ then _ else _)
                simp only [ht₀Not1, ht₀Not2, ↓reduceDIte, mul_one]
                have htSq : t₀ * t₀ = 1 := hD₁.ref_sq t₀ ht₀H ht₀Not1
                have h1 : ∀ hM : t₀ * t₀ ∈ B₁, (⟨t₀ * t₀, hM⟩ : B₁) = 1 := fun _ => Subtype.ext htSq
                have h2 : ∀ hM : t₀ * t₀ ∈ B₂, (⟨t₀ * t₀, hM⟩ : B₂) = 1 := fun _ => Subtype.ext htSq
                rw [h1, h2, map_one, map_one]
            exact_inter := fun x y hEq => by
              change (if _ : x.1 ∈ B₁ then _ else _) = (if _ : y.1 ∈ B₂ then _ else _) at hEq
              by_cases hx : x.1 ∈ B₁ <;> by_cases hy : y.1 ∈ B₂
              · simp only [hx, hy, ↓reduceDIte] at hEq
                have hx1 : x.1 = 1 := congrArg (fun g : GenDih (B₁ × B₂) => g.rot.1.1) hEq
                have hy1 : (1 : A5) = y.1 := congrArg (fun g : GenDih (B₁ × B₂) => g.rot.2.1) hEq
                exact hx1.trans hy1
              · simp only [hx, hy, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq)
              · simp only [hx, hy, ↓reduceDIte] at hEq; exact Bool.noConfusion (congrArg GenDih.ref hEq)
              · simp only [hx, hy, ↓reduceDIte, mul_one] at hEq
                have hxt : x.1 * t₀ = 1 := congrArg (fun g : GenDih (B₁ × B₂) => g.rot.1.1) hEq
                have hyt : (1 : A5) = y.1 * t₀ := congrArg (fun g : GenDih (B₁ × B₂) => g.rot.2.1) hEq
                exact mul_right_cancel (hxt.trans hyt) }⟩

/-- **Headline Theorem 2 (`18c-groups-projections.md` §3 — Nontetrahedral Proper `A₅` Width-2 Collapse):**
Every invertible separate-hub separating twin with axis group `A₅` whose six coordinate projections
are proper subgroups of `A₅` and none has order `12` (i.e., none is tetrahedral `A₄`) admits a
complex width-`≤ 2` invertible replacement (`InvTwinLE ℂ P 2` and `TwinLE ℂ ... 2`). -/
theorem a5_properNontetrahedral_width_two_complex {armLen : Fin 3 → ℕ}
    {W Kfield : Type} (P : MultiArmThetaProblem 3 armLen)
    (h : ∀ a : Fin 3, Fin (armLen a + 1) → A5) (hInt : RespectsIntervals P h)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems)
    (hProperU : ∀ a : Fin 3,
      let H := (srcSubgroup P h o).map (Pi.evalMonoidHom (fun _ : Fin 3 => A5) a)
      H ≠ ⊤ ∧ Nat.card H ≠ 12)
    (hProperV : ∀ a : Fin 3,
      let K := (snkSubgroup P h r).map (Pi.evalMonoidHom (fun _ : Fin 3 => A5) a)
      K ≠ ⊤ ∧ Nat.card K ≠ 12)
    (ρ : (∀ _ : Fin 3, A5) →* Equiv.Perm W) (L₀ L₁ : W) (R₀ R₁ : W → Kfield)
    (hSrc : ∀ s ∈ P.srcPrems, ρ (cutElem h s) L₁ = L₀)
    (hSnk : ∀ t ∈ P.snkPrems, ∀ w : W, R₀ (ρ (cutElem h t) w) = R₁ w)
    (hSep : R₀ L₀ ≠ R₁ L₁) :
    InvTwinLE ℂ P 2 ∧ TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 2 :=
  twoSide_replacement_width_two P h hInt o r ho hr ρ L₀ L₁ R₀ R₁ hSrc hSnk hSep
    (fun a => a5_properNontetrahedral_pair_embedding
      (hProperU a).1 (by rw [← Nat.card_eq_fintype_card]; exact (hProperU a).2)
      (hProperV a).1 (by rw [← Nat.card_eq_fintype_card]; exact (hProperV a).2))

end A5ProperNontetrahedral

/-! ==========================================================================
## Part 5 — Pairwise-Connected Three-Arm Invertible Integral-Lattice Decidability
========================================================================== -/

section PairwiseConnectedLattice

/-- One-step interval identification relation on arm `a`. -/
abbrev armStep {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x y : Fin (armLen a + 1)) : Prop :=
  (⟨a, (x, y)⟩ : Σ a : Fin 3, Fin (armLen a + 1) × Fin (armLen a + 1)) ∈ P.intervals

/-- Reflexive-symmetric one-step interval adjacency (computable `Bool`). -/
def armAdj {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x y : Fin (armLen a + 1)) : Bool :=
  decide (x = y ∨ armStep P a x y ∨ armStep P a y x)

/-- Computable `n`-step reachability in the interval graph on arm `a`. -/
def armReachN {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3) :
    ℕ → Fin (armLen a + 1) → Fin (armLen a + 1) → Bool
  | 0, x, y => decide (x = y)
  | n + 1, x, y => (List.finRange (armLen a + 1)).any fun z => armReachN P a n x z && armAdj P a z y

/-- Computable interval-equivalence predicate on arm `a`. -/
def armEquivBool {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x y : Fin (armLen a + 1)) : Bool :=
  armReachN P a (armLen a + 1) x y

private lemma armAdj_refl {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x : Fin (armLen a + 1)) : armAdj P a x x = true := by
  simp [armAdj]

private lemma armAdj_symm {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {x y : Fin (armLen a + 1)} (h : armAdj P a x y = true) : armAdj P a y x = true := by
  simp only [armAdj, decide_eq_true_eq] at h ⊢
  rcases h with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

private lemma armReachN_refl {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (n : ℕ) (x : Fin (armLen a + 1)) : armReachN P a n x x = true := by
  induction n with
  | zero => simp [armReachN]
  | succ n ih =>
    simp only [armReachN, List.any_eq_true, Bool.and_eq_true]
    exact ⟨x, List.mem_finRange x, ih, armAdj_refl P a x⟩

private lemma armReachN_succ {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {n : ℕ} {x y : Fin (armLen a + 1)} (h : armReachN P a n x y = true) :
    armReachN P a (n + 1) x y = true := by
  simp only [armReachN, List.any_eq_true, Bool.and_eq_true]
  exact ⟨y, List.mem_finRange y, h, armAdj_refl P a y⟩

private lemma armReachN_mono {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {m n : ℕ} (hmn : m ≤ n) {x y : Fin (armLen a + 1)} (h : armReachN P a m x y = true) :
    armReachN P a n x y = true := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact armReachN_succ P a ih

private lemma armReachN_trans {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {m n : ℕ} {x y z : Fin (armLen a + 1)}
    (h1 : armReachN P a m x y = true) (h2 : armReachN P a n y z = true) :
    armReachN P a (m + n) x z = true := by
  induction n generalizing z with
  | zero =>
    simp only [armReachN, decide_eq_true_eq] at h2; subst h2; exact h1
  | succ n ih =>
    simp only [armReachN, List.any_eq_true, Bool.and_eq_true] at h2 ⊢
    rcases h2 with ⟨w, _, hw1, hw2⟩
    exact ⟨w, List.mem_finRange w, ih hw1, hw2⟩

private lemma armReachN_symm {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {n : ℕ} {x y : Fin (armLen a + 1)} (h : armReachN P a n x y = true) :
    armReachN P a n y x = true := by
  induction n generalizing x y with
  | zero =>
    simp only [armReachN, decide_eq_true_eq] at h ⊢; exact h.symm
  | succ n ih =>
    simp only [armReachN, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨w, _, hxw, hwy⟩
    have h1 : armReachN P a 1 y w = true := by
      simp only [armReachN, List.any_eq_true, Bool.and_eq_true]
      exact ⟨y, List.mem_finRange y, by simp, armAdj_symm P a hwy⟩
    have h2 : armReachN P a n w x = true := ih hxw
    simpa [Nat.add_comm] using armReachN_trans P a h1 h2

private lemma armReachN_sound {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {n : ℕ} {x y : Fin (armLen a + 1)} (h : armReachN P a n x y = true) :
    Relation.EqvGen (armStep P a) x y := by
  induction n generalizing y with
  | zero =>
    simp only [armReachN, decide_eq_true_eq] at h; subst h; exact Relation.EqvGen.refl _
  | succ n ih =>
    simp only [armReachN, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨z, _, hxz, hzy⟩
    have h1 := ih hxz
    simp only [armAdj, decide_eq_true_eq] at hzy
    rcases hzy with rfl | hzy | hyz
    · exact h1
    · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ hzy)
    · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hyz))

private lemma armReachN_iff_path {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (n : ℕ) (x y : Fin (armLen a + 1)) :
    armReachN P a n x y = true ↔
      ∃ p : Fin (n + 1) → Fin (armLen a + 1),
        p 0 = x ∧ p (Fin.last n) = y ∧ ∀ k : Fin n, armAdj P a (p k.castSucc) (p k.succ) = true := by
  induction n generalizing y with
  | zero =>
    simp only [armReachN, decide_eq_true_eq]
    constructor
    · rintro rfl; exact ⟨fun _ => x, rfl, rfl, fun k => Fin.elim0 k⟩
    · rintro ⟨p, h0, hL, _⟩; exact h0.symm.trans hL
  | succ n ih =>
    simp only [armReachN, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨z, _, hxz, hzy⟩
      rcases (ih z).mp hxz with ⟨p, h0, hL, hAdj⟩
      let q : Fin (n + 2) → Fin (armLen a + 1) := fun t =>
        if ht : t.val < n + 1 then p ⟨t.val, ht⟩ else y
      refine ⟨q, by simp only [q, Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; exact h0,
        by simp only [q, Fin.val_last, lt_self_iff_false, ↓reduceDIte], fun k => ?_⟩
      by_cases hk : k.val < n
      · have h1 : q k.castSucc = p (⟨k.val, hk⟩ : Fin n).castSucc := by
          simp only [q, Fin.val_castSucc, show k.val < n + 1 by omega, ↓reduceDIte]; rfl
        have h2 : q k.succ = p (⟨k.val, hk⟩ : Fin n).succ := by
          simp only [q, Fin.val_succ, show k.val + 1 < n + 1 by omega, ↓reduceDIte]; rfl
        rw [h1, h2]; exact hAdj ⟨k.val, hk⟩
      · have hkEq : k.val = n := by have := k.isLt; omega
        have h1 : q k.castSucc = z := by
          simp only [q, Fin.val_castSucc, show k.val < n + 1 by omega, ↓reduceDIte]
          rw [← hL]; exact congrArg p (Fin.ext (by simp [hkEq]))
        have h2 : q k.succ = y := by
          simp only [q, Fin.val_succ, hkEq, lt_self_iff_false, ↓reduceDIte]
        rw [h1, h2]; exact hzy
    · rintro ⟨p, h0, hL, hAdj⟩
      refine ⟨p (Fin.last n).castSucc, List.mem_finRange _, (ih _).mpr ⟨fun t => p t.castSucc, h0, rfl, fun k => hAdj k.castSucc⟩, ?_⟩
      simpa [hL] using hAdj (Fin.last n)

private lemma armReachN_shorten {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {k : ℕ} (hk : armLen a + 1 < k) {x y : Fin (armLen a + 1)} (h : armReachN P a k x y = true) :
    ∃ k' < k, armReachN P a k' x y = true := by
  rcases (armReachN_iff_path P a k x y).mp h with ⟨p, h0, hL, hAdj⟩
  have hCard : Fintype.card (Fin (armLen a + 1)) < Fintype.card (Fin (k + 1)) := by simp; omega
  obtain ⟨i, j, hij, hpEq⟩ := Fintype.exists_ne_map_eq_of_card_lt p hCard
  have hCut : ∀ i j : Fin (k + 1), i.val < j.val → p i = p j →
      ∃ k' < k, armReachN P a k' x y = true := fun i j hlt hpEq => by
    have h1 : armReachN P a i.val x (p i) = true := (armReachN_iff_path P a i.val x (p i)).mpr
      ⟨fun t => p ⟨t.val, by have := t.isLt; have := i.isLt; omega⟩, h0,
        congrArg p (Fin.ext (by simp)), fun t => hAdj ⟨t.val, by have := t.isLt; have := j.isLt; omega⟩⟩
    have h2 : armReachN P a (k - j.val) (p j) y = true := (armReachN_iff_path P a (k - j.val) (p j) y).mpr
      ⟨fun t => p ⟨j.val + t.val, by have := t.isLt; omega⟩,
        congrArg p (Fin.ext (by simp)),
        by rw [← hL]; exact congrArg p (Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)),
        fun t => by
          have := hAdj ⟨j.val + t.val, by have := t.isLt; omega⟩
          simpa [Fin.castSucc, Fin.succ, Nat.add_assoc] using this⟩
    rw [← hpEq] at h2
    exact ⟨i.val + (k - j.val), by have := j.isLt; omega, armReachN_trans P a h1 h2⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hCut i j hlt hpEq
  · exact hCut j i hlt hpEq.symm

lemma armEquivBool_iff {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x y : Fin (armLen a + 1)) :
    armEquivBool P a x y = true ↔ Relation.EqvGen (armStep P a) x y := by
  constructor
  · exact armReachN_sound P a
  · intro hEqv
    have hEx : ∃ k, armReachN P a k x y = true := by
      induction hEqv with
      | rel u v huv =>
        refine ⟨1, ?_⟩
        simp only [armReachN, List.any_eq_true, Bool.and_eq_true]
        exact ⟨u, List.mem_finRange u, by simp, by simp [armAdj, huv]⟩
      | refl u => exact ⟨0, armReachN_refl P a 0 u⟩
      | symm u v _ ih => rcases ih with ⟨k, hk⟩; exact ⟨k, armReachN_symm P a hk⟩
      | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with ⟨k1, hk1⟩; rcases ih2 with ⟨k2, hk2⟩
        exact ⟨k1 + k2, armReachN_trans P a hk1 hk2⟩
    rcases hEx with ⟨k, hk⟩
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hle : k ≤ armLen a + 1
      · exact armReachN_mono P a hle hk
      · rcases armReachN_shorten P a (by omega) hk with ⟨k', hk'lt, hk'⟩
        exact ih k' hk'lt hk'

/-- Canonical minimum representative of the interval equivalence class of `x` on arm `a` (computable!). -/
def armRep {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x : Fin (armLen a + 1)) : Fin (armLen a + 1) :=
  (Finset.univ.filter fun y => armEquivBool P a x y = true).min'
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (armEquivBool_iff P a x x).mpr (Relation.EqvGen.refl x)⟩⟩

lemma armRep_eqv {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x : Fin (armLen a + 1)) : Relation.EqvGen (armStep P a) x (armRep P a x) := by
  have hMem := Finset.min'_mem (Finset.univ.filter fun y => armEquivBool P a x y = true)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, (armEquivBool_iff P a x x).mpr (Relation.EqvGen.refl x)⟩⟩
  exact (armEquivBool_iff P a x (armRep P a x)).mp (Finset.mem_filter.mp hMem).2

lemma armRep_le {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    {x y : Fin (armLen a + 1)} (h : Relation.EqvGen (armStep P a) x y) : armRep P a x ≤ y :=
  Finset.min'_le _ y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (armEquivBool_iff P a x y).mpr h⟩)

lemma armRep_eq_iff {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x y : Fin (armLen a + 1)) : armRep P a x = armRep P a y ↔ Relation.EqvGen (armStep P a) x y := by
  constructor
  · intro hEq
    exact Relation.EqvGen.trans _ _ _ (armRep_eqv P a x) (hEq ▸ Relation.EqvGen.symm _ _ (armRep_eqv P a y))
  · intro hEqv
    exact le_antisymm
      (armRep_le P a (Relation.EqvGen.trans _ _ _ hEqv (armRep_eqv P a y)))
      (armRep_le P a (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hEqv) (armRep_eqv P a x)))

lemma armRep_idemp {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) (a : Fin 3)
    (x : Fin (armLen a + 1)) : armRep P a (armRep P a x) = armRep P a x :=
  (armRep_eq_iff P a _ _).mpr (Relation.EqvGen.symm _ _ (armRep_eqv P a x))

lemma respectsIntervals_iff_armRep {armLen : Fin 3 → ℕ} {G : Fin 3 → Type}
    (P : MultiArmThetaProblem 3 armLen) (h : ∀ a : Fin 3, Fin (armLen a + 1) → G a) :
    RespectsIntervals P h ↔ ∀ a x, h a x = h a (armRep P a x) := by
  constructor
  · intro hInt a x
    suffices ∀ y, Relation.EqvGen (armStep P a) x y → h a x = h a y from this _ (armRep_eqv P a x)
    intro y hEqv
    induction hEqv with
    | rel u v huv => exact hInt ⟨a, (u, v)⟩ huv
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  · intro hFac iv hiv
    rw [hFac iv.1 iv.2.1, hFac iv.1 iv.2.2]
    congr 1; exact (armRep_eq_iff P iv.1 iv.2.1 iv.2.2).mpr (Relation.EqvGen.rel _ _ hiv)

/-- Two reduced positions on arm `i` share a reduced neighbor on arm `j` in `side`. -/
def SameNeighbor {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (side : Finset (∀ a : Fin 3, Fin (armLen a + 1))) (i j : Fin 3)
    (x x' : Fin (armLen i + 1)) : Prop :=
  ∃ s₁ ∈ side, ∃ s₂ ∈ side,
    armRep P i (s₁ i) = x ∧ armRep P i (s₂ i) = x' ∧ armRep P j (s₁ j) = armRep P j (s₂ j)

/-- Connectedness of the `(i, j)` projected bipartite graph on used reduced labels of `side`. -/
def PairConnectedOn {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (side : Finset (∀ a : Fin 3, Fin (armLen a + 1))) (i j : Fin 3) : Prop :=
  ∀ s₁ ∈ side, ∀ s₂ ∈ side,
    Relation.ReflTransGen (SameNeighbor P side i j) (armRep P i (s₁ i)) (armRep P i (s₂ i))

/-- **Pairwise-Projection Connectedness (`18c-groups-projections.md` §4):**
Both hubs have at least one observed cut triple, and for every hub side and every pair of distinct
arms `(i, j)`, the projected bipartite graph on used reduced position labels is connected. -/
def PairwiseProjConnected {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) : Prop :=
  P.srcPrems.Nonempty ∧ P.snkPrems.Nonempty ∧
  ∀ i j : Fin 3, i ≠ j → PairConnectedOn P P.srcPrems i j ∧ PairConnectedOn P P.snkPrems i j

/-- Ambient arm-labelled position index type `Σ a : Fin 3, Fin (armLen a + 1)`. -/
abbrev TotalPos (armLen : Fin 3 → ℕ) := Σ a : Fin 3, Fin (armLen a + 1)

/-- Zero-one incidence vector `v_s` of cut triple `s` on reduced position labels. -/
def cutVec {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (s : ∀ a : Fin 3, Fin (armLen a + 1)) : TotalPos armLen → ℤ :=
  fun ⟨a, k⟩ => if k = armRep P a (s a) then 1 else 0

/-- Canonical free-group gauge `hFree P a k = FreeGroup.of (armRep P a k)`. -/
def hFree {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) :
    ∀ a : Fin 3, Fin (armLen a + 1) → FreeGroup (Fin (armLen a + 1)) :=
  fun a k => FreeGroup.of (armRep P a k)

lemma hFree_respectsIntervals {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) :
    RespectsIntervals P (hFree P) :=
  (respectsIntervals_iff_armRep P (hFree P)).mpr fun a x => by simp [hFree, armRep_idemp]

/-- Exponent-count homomorphism on `FreeGroup (Fin (armLen a + 1))`. -/
def expHom {armLen : Fin 3 → ℕ} (a : Fin 3) :
    FreeGroup (Fin (armLen a + 1)) →* Multiplicative (Fin (armLen a + 1) → ℤ) :=
  FreeGroup.lift fun k => Multiplicative.ofAdd (Pi.single k (1 : ℤ))

/-- Total exponent vector of a 3-arm free-group tuple `w`. -/
def expVec {armLen : Fin 3 → ℕ} (w : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) :
    TotalPos armLen → ℤ :=
  fun ⟨a, k⟩ => Multiplicative.toAdd (expHom a (w a)) k

lemma expVec_one {armLen : Fin 3 → ℕ} :
    expVec (1 : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) = 0 := by
  funext ⟨a, k⟩; simp [expVec]

lemma expVec_mul {armLen : Fin 3 → ℕ}
    (u v : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) :
    expVec (u * v) = expVec u + expVec v := by
  funext ⟨a, k⟩; simp [expVec, map_mul, toAdd_mul]

lemma expVec_inv {armLen : Fin 3 → ℕ}
    (u : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) :
    expVec u⁻¹ = -expVec u := by
  funext ⟨a, k⟩; simp [expVec, map_inv, toAdd_inv]

lemma expVec_cutDiff {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o s : ∀ a : Fin 3, Fin (armLen a + 1)) :
    expVec ((cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s) = cutVec P s - cutVec P o := by
  funext ⟨a, k⟩
  simp only [expVec, Pi.mul_apply, Pi.inv_apply, cutElem, hFree, map_mul, map_inv, toAdd_mul, toAdd_inv,
    expHom, FreeGroup.lift_apply_of, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, cutVec, Pi.single_apply]
  ring

/-- Pure single-arm free-group element (equals `g` on arm `i` and `1` on the other two arms). -/
private def pureArm {armLen : Fin 3 → ℕ} (i : Fin 3) (g : FreeGroup (Fin (armLen i + 1))) :
    ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) := fun a =>
  if h : a = i then h ▸ g else 1

private lemma pureArm_mul_three {armLen : Fin 3 → ℕ}
    (z : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) :
    z = pureArm 0 (z 0) * pureArm 1 (z 1) * pureArm 2 (z 2) := by
  funext a; fin_cases a <;> simp [pureArm]

/-- **Free-Group Preimage Theorem (`18c-groups-projections.md` §4):**
Under pairwise-projection connectedness of a hub side `side` with reference `o ∈ side`,
the free-group difference subgroup `U = ⟨h_o⁻¹ h_s | s ∈ side⟩` is *exactly* the preimage
in `∏ A_a` of the integer exponent lattice `⟨v_s - v_o | s ∈ side⟩_ℤ`. -/
lemma side_preimage_of_pairConnected {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (side : Finset (∀ a : Fin 3, Fin (armLen a + 1))) (o : ∀ a : Fin 3, Fin (armLen a + 1))
    (ho : o ∈ side) (hConn : ∀ i j : Fin 3, i ≠ j → PairConnectedOn P side i j) :
    let U : Subgroup (∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) :=
      Subgroup.closure { g | ∃ s ∈ side, g = (cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s }
    let A (a : Fin 3) : Subgroup (FreeGroup (Fin (armLen a + 1))) :=
      Subgroup.closure { g | ∃ s ∈ side, g = (hFree P a (o a))⁻¹ * hFree P a (s a) }
    let L : AddSubgroup (TotalPos armLen → ℤ) :=
      AddSubgroup.closure { v | ∃ s ∈ side, v = cutVec P s - cutVec P o }
    ∀ w : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)),
      (∀ a, w a ∈ A a) → expVec w ∈ L → w ∈ U := by
  intro U A L w hwA hwL
  classical
  -- Step 1: Every `u ∈ U` has `u a ∈ A a`
  have hUInA : ∀ u ∈ U, ∀ a : Fin 3, u a ∈ A a := fun u hu a => by
    induction hu using Subgroup.closure_induction with
    | mem g hg => rcases hg with ⟨s, hs, rfl⟩; exact Subgroup.subset_closure ⟨s, hs, rfl⟩
    | one => exact (A a).one_mem
    | mul _ _ _ _ ih1 ih2 => exact (A a).mul_mem ih1 ih2
    | inv _ _ ih => exact (A a).inv_mem ih
  -- Step 2: Pairwise lifting: for `i ≠ j` and `g ∈ A i`, `∃ u ∈ U, u i = g ∧ u j = 1`
  have hLift : ∀ (i j : Fin 3), i ≠ j → ∀ g ∈ A i, ∃ u ∈ U, u i = g ∧ u j = 1 := fun i j hij g hg => by
    let S : Subgroup (FreeGroup (Fin (armLen i + 1))) :=
      { carrier := { x | ∃ u ∈ U, u i = x ∧ u j = 1 }
        one_mem' := ⟨1, U.one_mem, rfl, rfl⟩
        mul_mem' := fun {x y} hx hy => by
          rcases hx with ⟨u, hu, hui, huj⟩; rcases hy with ⟨v, hv, hvi, hvj⟩
          exact ⟨u * v, U.mul_mem hu hv, by simp [hui, hvi], by simp [huj, hvj]⟩
        inv_mem' := fun {x} hx => by
          rcases hx with ⟨u, hu, hui, huj⟩
          exact ⟨u⁻¹, U.inv_mem hu, by simp [hui], by simp [huj]⟩ }
    suffices hGen : ∀ x y : Fin (armLen i + 1),
        Relation.ReflTransGen (SameNeighbor P side i j) x y →
        (FreeGroup.of x)⁻¹ * FreeGroup.of y ∈ S by
      refine (Subgroup.closure_le (K := S)).mpr (fun z hz => ?_) hg
      rcases hz with ⟨s, hs, rfl⟩
      exact hGen _ _ (hConn i j hij o ho s hs)
    intro x y hPath
    induction hPath with
    | refl => rw [inv_mul_cancel]; exact S.one_mem
    | @tail y z _ hStep ih =>
      rcases hStep with ⟨s₁, hs₁, s₂, hs₂, hyEq, hzEq, hjEq⟩
      let uStep : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) :=
        ((cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s₁)⁻¹ *
          ((cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s₂)
      have huMem : uStep ∈ U :=
        U.mul_mem (U.inv_mem (Subgroup.subset_closure ⟨s₁, hs₁, rfl⟩))
          (Subgroup.subset_closure ⟨s₂, hs₂, rfl⟩)
      have hStepS : (FreeGroup.of y)⁻¹ * FreeGroup.of z ∈ S :=
        ⟨uStep, huMem,
          by simp only [uStep, Pi.mul_apply, Pi.inv_apply, cutElem, hFree, hyEq, hzEq]; group,
          by simp only [uStep, Pi.mul_apply, Pi.inv_apply, cutElem, hFree, hjEq]; group⟩
      have hMul : (FreeGroup.of x)⁻¹ * FreeGroup.of z =
          ((FreeGroup.of x)⁻¹ * FreeGroup.of y) * ((FreeGroup.of y)⁻¹ * FreeGroup.of z) := by group
      rw [hMul]; exact S.mul_mem ih hStepS
  -- Step 3: Pure commutators on arm `i` belong to `U`!
  have hPureComm : ∀ (i : Fin 3) (x y : FreeGroup (Fin (armLen i + 1))),
      x ∈ A i → y ∈ A i → pureArm i (x * y * x⁻¹ * y⁻¹) ∈ U := fun i x y hx hy => by
    let j : Fin 3 := i + 1
    let k : Fin 3 := i + 2
    have hij : i ≠ j := by fin_cases i <;> decide
    have hik : i ≠ k := by fin_cases i <;> decide
    have hjk : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := fun a => by fin_cases i <;> fin_cases a <;> decide
    rcases hLift i j hij x hx with ⟨u, hu, hui, huj⟩
    rcases hLift i k hik y hy with ⟨v, hv, hvi, hvk⟩
    have hEq : u * v * u⁻¹ * v⁻¹ = pureArm i (x * y * x⁻¹ * y⁻¹) := by
      funext a
      rcases hjk a with rfl | rfl | rfl
      · simp [pureArm, hui, hvi]
      · simp only [pureArm, hij.symm, ↓reduceDIte, Pi.mul_apply, Pi.inv_apply, huj]; group
      · simp only [pureArm, hik.symm, ↓reduceDIte, Pi.mul_apply, Pi.inv_apply, hvk]; group
    rw [← hEq]
    exact U.mul_mem (U.mul_mem (U.mul_mem hu hv) (U.inv_mem hu)) (U.inv_mem hv)
  -- Step 4: Kernel of `expHom i` in `A i` is contained in the commutator subgroup `[A i, A i]`,
  -- hence `z ∈ A i ∧ expHom i z = 1 → pureArm i z ∈ U`!
  have hPureKer : ∀ (i : Fin 3) (z : FreeGroup (Fin (armLen i + 1))),
      z ∈ A i → expHom i z = 1 → pureArm i z ∈ U := fun i z hz hExp0 => by
    let C : Subgroup (A i) :=
      Subgroup.closure { c : A i | ∃ x y : A i, c = x * y * x⁻¹ * y⁻¹ }
    have hCNorm : C.Normal :=
      { conj_mem := fun c hc g => by
          have hEq : g * c * g⁻¹ = (g * c * g⁻¹ * c⁻¹) * c := by group
          rw [hEq]; exact C.mul_mem (Subgroup.subset_closure ⟨g, c, rfl⟩) hc }
    have : C.Normal := hCNorm
    let Q := A i ⧸ C
    have hQComm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ => by
      induction q₁ using QuotientGroup.induction_on with
      | H x =>
        induction q₂ using QuotientGroup.induction_on with
        | H y =>
          apply QuotientGroup.eq.mpr
          have hEq : (x * y)⁻¹ * (y * x) = (y⁻¹ * x⁻¹ * y⁻¹⁻¹ * x⁻¹⁻¹) := by group
          rw [hEq]; exact Subgroup.subset_closure ⟨y⁻¹, x⁻¹, rfl⟩
    let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQComm }
    let x₀ : Fin (armLen i + 1) := armRep P i (o i)
    let genVal (k : Fin (armLen i + 1)) : Q :=
      if hk : (FreeGroup.of x₀)⁻¹ * FreeGroup.of k ∈ A i then
        QuotientGroup.mk ⟨(FreeGroup.of x₀)⁻¹ * FreeGroup.of k, hk⟩
      else 1
    have hGenX0 : genVal x₀ = 1 := by
      dsimp only [genVal]
      have h1 : (FreeGroup.of x₀)⁻¹ * FreeGroup.of x₀ ∈ A i := by rw [inv_mul_cancel]; exact (A i).one_mem
      simp only [h1, ↓reduceDIte]
      have hEq : (⟨(FreeGroup.of x₀)⁻¹ * FreeGroup.of x₀, h1⟩ : A i) = 1 := Subtype.ext (inv_mul_cancel _)
      rw [hEq]; rfl
    let φ : Multiplicative (Fin (armLen i + 1) → ℤ) →* Q :=
      { toFun := fun v => ∏ k : Fin (armLen i + 1), (genVal k) ^ (Multiplicative.toAdd v k)
        map_one' := by simp
        map_mul' := fun v₁ v₂ => by
          simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
    have hAgree : ∀ a : A i, QuotientGroup.mk a = φ (expHom i a.1) := fun a => by
      have hSub : ∀ g ∈ A i, ∀ (hg : g ∈ A i), QuotientGroup.mk (⟨g, hg⟩ : A i) = φ (expHom i g) := fun g hg => by
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          intro hu'
          rcases hu with ⟨s, hs, rfl⟩
          simp only [hFree, map_mul, map_inv, expHom, FreeGroup.lift_apply_of]
          have hSingle : ∀ k : Fin (armLen i + 1),
              φ (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) k (1 : ℤ))) = genVal k := fun k => by
            change (∏ l : Fin (armLen i + 1),
              (genVal l) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (Pi.single (M := fun _ => ℤ) k (1 : ℤ))) l)) = genVal k
            rw [Finset.prod_eq_single k]
            · simp
            · intro l _ hne; simp [Pi.single_eq_of_ne hne]
            · intro h'; exact absurd (Finset.mem_univ k) h'
          rw [hSingle (armRep P i (o i)), hSingle (armRep P i (s i)), hGenX0, inv_one, one_mul]
          dsimp only [hFree] at hu'
          dsimp only [genVal, x₀]
          simp only [hu', ↓reduceDIte]
        | one => intro _; rw [map_one, map_one]; rfl
        | mul u₁ u₂ h1 h2 ih1 ih2 =>
          intro h12
          have hEq : (⟨u₁ * u₂, h12⟩ : A i) = ⟨u₁, h1⟩ * ⟨u₂, h2⟩ := rfl
          rw [hEq, QuotientGroup.mk_mul, ih1 h1, ih2 h2, map_mul, map_mul]
        | inv u h1 ih =>
          intro hInv
          have hEq : (⟨u⁻¹, hInv⟩ : A i) = (⟨u, h1⟩ : A i)⁻¹ := rfl
          rw [hEq, QuotientGroup.mk_inv, ih h1, map_inv, map_inv]
      exact hSub a.1 a.2 a.2
    have hzInC : (⟨z, hz⟩ : A i) ∈ C := by
      have hMk : (QuotientGroup.mk (⟨z, hz⟩ : A i) : Q) = 1 := by
        rw [hAgree ⟨z, hz⟩, hExp0, map_one]
      exact (QuotientGroup.eq_one_iff _).mp hMk
    have hCLift : ∀ c ∈ C, pureArm i c.1 ∈ U := fun c hc => by
      induction hc using Subgroup.closure_induction with
      | mem u hu => rcases hu with ⟨x, y, rfl⟩; exact hPureComm i x.1 y.1 x.2 y.2
      | one =>
        have h1 : pureArm i (1 : FreeGroup (Fin (armLen i + 1))) = 1 := funext fun a => by
          by_cases h : a = i
          · subst h; simp [pureArm]
          · simp [pureArm, h]
        change pureArm i (1 : FreeGroup (Fin (armLen i + 1))) ∈ U
        rw [h1]; exact U.one_mem
      | mul u₁ u₂ _ _ ih1 ih2 =>
        have hM : pureArm i (u₁.1 * u₂.1) = pureArm i u₁.1 * pureArm i u₂.1 := by
          funext a; by_cases h : a = i
          · subst h; simp [pureArm]
          · simp [pureArm, h]
        change pureArm i (u₁.1 * u₂.1) ∈ U
        rw [hM]; exact U.mul_mem ih1 ih2
      | inv u _ ih =>
        have hI : pureArm i u.1⁻¹ = (pureArm i u.1)⁻¹ := by
          funext a; by_cases h : a = i
          · subst h; simp [pureArm]
          · simp [pureArm, h]
        change pureArm i u.1⁻¹ ∈ U
        rw [hI]; exact U.inv_mem ih
    exact hCLift ⟨z, hz⟩ hzInC
  -- Step 5: Match `expVec w` with some `u₀ ∈ U`, then `u₀⁻¹ * w` has zero exponent vector in `∏ A_a`!
  have hExU0 : ∃ u₀ ∈ U, expVec u₀ = expVec w := by
    suffices ∀ v ∈ L, ∃ u₀ ∈ U, expVec u₀ = v from this _ hwL
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      rcases hv with ⟨s, hs, rfl⟩
      exact ⟨(cutElem (hFree P) o)⁻¹ * cutElem (hFree P) s, Subgroup.subset_closure ⟨s, hs, rfl⟩, expVec_cutDiff P o s⟩
    | zero => exact ⟨1, U.one_mem, expVec_one⟩
    | add v₁ v₂ _ _ ih1 ih2 =>
      rcases ih1 with ⟨u₁, hu₁, he₁⟩; rcases ih2 with ⟨u₂, hu₂, he₂⟩
      exact ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, by rw [expVec_mul, he₁, he₂]⟩
    | neg v _ ih =>
      rcases ih with ⟨u, hu, he⟩
      exact ⟨u⁻¹, U.inv_mem hu, by rw [expVec_inv, he]⟩
  rcases hExU0 with ⟨u₀, hu₀, hExpEq⟩
  let z := u₀⁻¹ * w
  have hzA : ∀ a, z a ∈ A a := fun a => (A a).mul_mem ((A a).inv_mem (hUInA u₀ hu₀ a)) (hwA a)
  have hzExp : ∀ a, expHom a (z a) = 1 := fun a => by
    apply Multiplicative.toAdd.injective
    funext k
    have h0 : expVec z ⟨a, k⟩ = 0 := by
      change (expVec (u₀⁻¹ * w)) ⟨a, k⟩ = 0
      rw [expVec_mul, expVec_inv, hExpEq]; simp
    simpa [expVec] using h0
  have hzU : z ∈ U := by
    rw [pureArm_mul_three z]
    exact U.mul_mem (U.mul_mem (hPureKer 0 (z 0) (hzA 0) (hzExp 0)) (hPureKer 1 (z 1) (hzA 1) (hzExp 1)))
      (hPureKer 2 (z 2) (hzA 2) (hzExp 2))
  have hwEq : w = u₀ * z := by dsimp only [z]; group
  rw [hwEq]; exact U.mul_mem hu₀ hzU

/-- Summed integral difference lattice `⟨v_s - v_o : s left⟩_ℤ + ⟨v_t - v_r : t right⟩_ℤ`. -/
def diffLattice {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (o r : ∀ a : Fin 3, Fin (armLen a + 1)) : AddSubgroup (TotalPos armLen → ℤ) :=
  AddSubgroup.closure
    ({ v | ∃ s ∈ P.srcPrems, v = cutVec P s - cutVec P o } ∪
     { v | ∃ t ∈ P.snkPrems, v = cutVec P t - cutVec P r })

/-- Integral-lattice entailment condition (`v_o - v_r ∈ ⟨v_s - v_o⟩_ℤ + ⟨v_t - v_r⟩_ℤ`). -/
def IntLatticeEntails {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) : Prop :=
  ∃ o ∈ P.srcPrems, ∃ r ∈ P.snkPrems, cutVec P o - cutVec P r ∈ diffLattice P o r

lemma intLatticeEntails_iff_at {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    {o r : ∀ a : Fin 3, Fin (armLen a + 1)} (ho : o ∈ P.srcPrems) (hr : r ∈ P.snkPrems) :
    IntLatticeEntails P ↔ cutVec P o - cutVec P r ∈ diffLattice P o r := by
  constructor
  · rintro ⟨o', ho', r', hr', hMem⟩
    have hSub : diffLattice P o' r' ≤ diffLattice P o r := by
      refine (AddSubgroup.closure_le (diffLattice P o r)).mpr ?_
      rintro v (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · have hEq : cutVec P s - cutVec P o' = (cutVec P s - cutVec P o) - (cutVec P o' - cutVec P o) := by abel
        rw [hEq]
        exact AddSubgroup.sub_mem _
          (AddSubgroup.subset_closure (Or.inl ⟨s, hs, rfl⟩))
          (AddSubgroup.subset_closure (Or.inl ⟨o', ho', rfl⟩))
      · have hEq : cutVec P t - cutVec P r' = (cutVec P t - cutVec P r) - (cutVec P r' - cutVec P r) := by abel
        rw [hEq]
        exact AddSubgroup.sub_mem _
          (AddSubgroup.subset_closure (Or.inr ⟨t, ht, rfl⟩))
          (AddSubgroup.subset_closure (Or.inr ⟨r', hr', rfl⟩))
    have hShift : cutVec P o - cutVec P r =
        (cutVec P o' - cutVec P r') - (cutVec P o' - cutVec P o) + (cutVec P r' - cutVec P r) := by abel
    rw [hShift]
    exact AddSubgroup.add_mem _
      (AddSubgroup.sub_mem _ (hSub hMem) (AddSubgroup.subset_closure (Or.inl ⟨o', ho', rfl⟩)))
      (AddSubgroup.subset_closure (Or.inr ⟨r', hr', rfl⟩))
  · exact fun h => ⟨o, ho, r, hr, h⟩

/-- **Positive Direction (`18c-groups-projections.md` §4):**
Under `PairwiseProjConnected P`, integral lattice membership implies that the free-group cut
cosets meet, hence `ThreeArmInvEntails K P` holds over *every* field `K`. -/
theorem intLatticeEntails_implies_invEntails {K : Type} [Field K] {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (hConn : PairwiseProjConnected P)
    (hLat : IntLatticeEntails P) : ThreeArmInvEntails K P := by
  classical
  rcases hLat with ⟨o, ho, r, hr, hMem⟩
  let Lsrc : AddSubgroup (TotalPos armLen → ℤ) :=
    AddSubgroup.closure { v | ∃ s ∈ P.srcPrems, v = cutVec P s - cutVec P o }
  let Lsnk : AddSubgroup (TotalPos armLen → ℤ) :=
    AddSubgroup.closure { v | ∃ t ∈ P.snkPrems, v = cutVec P t - cutVec P r }
  have hDiffEq : diffLattice P o r = Lsrc ⊔ Lsnk := by
    unfold diffLattice; rw [AddSubgroup.closure_union]
  rw [hDiffEq, AddSubgroup.mem_sup] at hMem
  rcases hMem with ⟨d₁, hd₁, d₂, hd₂, hdEq⟩
  -- `n := cutVec P o - d₁ = cutVec P r + d₂` is a common affine integer point!
  let dL := -d₁
  let dR := d₂
  have hdL : dL ∈ Lsrc := Lsrc.neg_mem hd₁
  have hdR : dR ∈ Lsnk := hd₂
  let n : TotalPos armLen → ℤ := cutVec P o + dL
  have hnR : n = cutVec P r + dR := by
    dsimp only [n, dL, dR]
    have : cutVec P o - cutVec P r = d₁ + d₂ := hdEq.symm
    have h1 : cutVec P o - d₁ = cutVec P r + d₂ := by
      calc cutVec P o - d₁ = (cutVec P o - cutVec P r) + cutVec P r - d₁ := by abel
        _ = (d₁ + d₂) + cutVec P r - d₁ := by rw [this]
        _ = cutVec P r + d₂ := by abel
    simpa [sub_eq_add_neg] using h1
  -- Properties of `n`: arm sum = 1, support contained in BOTH left-used and right-used reps
  have hCutSum : ∀ s a, (∑ k : Fin (armLen a + 1), cutVec P s ⟨a, k⟩) = 1 := fun s a => by
    rw [Finset.sum_eq_single (armRep P a (s a))]
    · simp [cutVec]
    · intro k _ hne; simp [cutVec, hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hSumZeroL : ∀ v ∈ Lsrc, ∀ a : Fin 3, (∑ k : Fin (armLen a + 1), v ⟨a, k⟩) = 0 := fun v hv a => by
    induction hv using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨s, _, rfl⟩
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hCutSum, sub_self]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp only [Pi.add_apply, Finset.sum_add_distrib, ih1, ih2, add_zero]
    | neg _ _ ih => simp only [Pi.neg_apply, Finset.sum_neg_distrib, ih, neg_zero]
  have hSumOne : ∀ a : Fin 3, (∑ k : Fin (armLen a + 1), n ⟨a, k⟩) = 1 := fun a => by
    dsimp only [n]; simp only [Pi.add_apply, Finset.sum_add_distrib, hCutSum, hSumZeroL dL hdL a, add_zero]
  have hSuppL : ∀ a k, n ⟨a, k⟩ ≠ 0 → ∃ s ∈ P.srcPrems, armRep P a (s a) = k := fun a k hnz => by
    by_contra hNot; push Not at hNot
    have hZero : ∀ v ∈ Lsrc, v ⟨a, k⟩ = 0 := fun v hv => by
      induction hv using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨s, hs, rfl⟩
        simp [cutVec, Ne.symm (hNot s hs), Ne.symm (hNot o ho)]
      | zero => rfl
      | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      | neg _ _ ih => simp [ih]
    have : n ⟨a, k⟩ = 0 := by simp [n, cutVec, Ne.symm (hNot o ho), hZero dL hdL]
    exact hnz this
  have hSuppR : ∀ a k, n ⟨a, k⟩ ≠ 0 → ∃ t ∈ P.snkPrems, armRep P a (t a) = k := fun a k hnz => by
    by_contra hNot; push Not at hNot
    have hZero : ∀ v ∈ Lsnk, v ⟨a, k⟩ = 0 := fun v hv => by
      induction hv using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨t, ht, rfl⟩
        simp [cutVec, Ne.symm (hNot t ht), Ne.symm (hNot r hr)]
      | zero => rfl
      | add _ _ _ _ ih1 ih2 => simp [ih1, ih2]
      | neg _ _ ih => simp [ih]
    have : n ⟨a, k⟩ = 0 := by rw [hnR]; simp [cutVec, Ne.symm (hNot r hr), hZero dR hdR]
    exact hnz this
  -- Pick a common used representative `u a` on each arm `a`
  have hExU : ∀ a : Fin 3, ∃ k : Fin (armLen a + 1), n ⟨a, k⟩ ≠ 0 := fun a => by
    by_contra hAll; push Not at hAll
    have h0 := hSumOne a
    rw [Finset.sum_eq_zero (fun k _ => hAll k)] at h0; norm_num at h0
  let u (a : Fin 3) : Fin (armLen a + 1) := (hExU a).choose
  have huNz : ∀ a, n ⟨a, u a⟩ ≠ 0 := fun a => (hExU a).choose_spec
  -- Build the common free-group tuple `x` with exponent vector `n`!
  let x : ∀ a : Fin 3, FreeGroup (Fin (armLen a + 1)) := fun a =>
    FreeGroup.of (u a) *
      ((List.finRange (armLen a + 1)).map fun k => ((FreeGroup.of (u a))⁻¹ * FreeGroup.of k) ^ (n ⟨a, k⟩)).prod
  -- Verify `expVec x = n`
  have hxExp : expVec x = n := by
    funext ⟨a, j⟩
    have hProdExp : ∀ (l : List (Fin (armLen a + 1))),
        Multiplicative.toAdd (expHom a (l.map fun k => ((FreeGroup.of (u a))⁻¹ * FreeGroup.of k) ^ (n ⟨a, k⟩)).prod) =
          (l.map fun k => n ⟨a, k⟩ • (Pi.single (M := fun _ => ℤ) k (1 : ℤ) - Pi.single (M := fun _ => ℤ) (u a) (1 : ℤ))).sum := fun l => by
      induction l with
      | nil => simp
      | cons k ks ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, toAdd_mul, ih]
        congr 1
        simp only [map_zpow, map_mul, map_inv, expHom, FreeGroup.lift_apply_of, toAdd_zpow, toAdd_mul, toAdd_inv, toAdd_ofAdd]
        funext t; simp [sub_eq_add_neg, add_comm]
    have hVecA : Multiplicative.toAdd (expHom a (x a)) = fun k => n ⟨a, k⟩ := by
      dsimp only [x]
      rw [map_mul, toAdd_mul, hProdExp]
      have hSumEq : ((List.finRange (armLen a + 1)).map fun k =>
            n ⟨a, k⟩ • (Pi.single (M := fun _ => ℤ) k (1 : ℤ) - Pi.single (M := fun _ => ℤ) (u a) (1 : ℤ))).sum =
          ∑ k : Fin (armLen a + 1),
            n ⟨a, k⟩ • (Pi.single (M := fun _ => ℤ) k (1 : ℤ) - Pi.single (M := fun _ => ℤ) (u a) (1 : ℤ)) := by
        rw [Fin.sum_univ_def]
      rw [hSumEq]
      funext k
      simp only [expHom, FreeGroup.lift_apply_of, toAdd_ofAdd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hSumOne a]
      have hSumK : (∑ i : Fin (armLen a + 1), n ⟨a, i⟩ * (Pi.single (M := fun _ => ℤ) i (1 : ℤ) k)) = n ⟨a, k⟩ := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h'; exact absurd (Finset.mem_univ k) h'
      rw [hSumK]; ring
    exact congrFun hVecA j
  -- Verify `(hFree P a (o a))⁻¹ * x a ∈ A_L a` and `(hFree P a (r a))⁻¹ * x a ∈ A_R a`
  let AL (a : Fin 3) : Subgroup (FreeGroup (Fin (armLen a + 1))) :=
    Subgroup.closure { g | ∃ s ∈ P.srcPrems, g = (hFree P a (o a))⁻¹ * hFree P a (s a) }
  let AR (a : Fin 3) : Subgroup (FreeGroup (Fin (armLen a + 1))) :=
    Subgroup.closure { g | ∃ t ∈ P.snkPrems, g = (hFree P a (r a))⁻¹ * hFree P a (t a) }
  have hDiffInAL : ∀ a k, (∃ s ∈ P.srcPrems, armRep P a (s a) = k) →
      (hFree P a (o a))⁻¹ * FreeGroup.of k ∈ AL a := fun a k ⟨s, hs, hks⟩ => by
    rw [← hks]; exact Subgroup.subset_closure ⟨s, hs, rfl⟩
  have hDiffInAR : ∀ a k, (∃ t ∈ P.snkPrems, armRep P a (t a) = k) →
      (hFree P a (r a))⁻¹ * FreeGroup.of k ∈ AR a := fun a k ⟨t, ht, hkt⟩ => by
    rw [← hkt]; exact Subgroup.subset_closure ⟨t, ht, rfl⟩
  have hxAL : ∀ a, ((cutElem (hFree P) o)⁻¹ * x) a ∈ AL a := fun a => by
    change (hFree P a (o a))⁻¹ * (FreeGroup.of (u a) * _) ∈ AL a
    rw [← mul_assoc]
    refine (AL a).mul_mem (hDiffInAL a (u a) (hSuppL a (u a) (huNz a))) ?_
    have hProdMem : ∀ (l : List (Fin (armLen a + 1))),
        (l.map fun k => ((FreeGroup.of (u a))⁻¹ * FreeGroup.of k) ^ (n ⟨a, k⟩)).prod ∈ AL a := fun l => by
      induction l with
      | nil => exact (AL a).one_mem
      | cons k ks ih =>
        rw [List.map_cons, List.prod_cons]
        by_cases hnk : n ⟨a, k⟩ = 0
        · rw [hnk, zpow_zero, one_mul]; exact ih
        · refine (AL a).mul_mem ((AL a).zpow_mem ?_ _) ih
          have hEq : (FreeGroup.of (u a))⁻¹ * FreeGroup.of k =
              ((hFree P a (o a))⁻¹ * FreeGroup.of (u a))⁻¹ * ((hFree P a (o a))⁻¹ * FreeGroup.of k) := by group
          rw [hEq]
          exact (AL a).mul_mem ((AL a).inv_mem (hDiffInAL a (u a) (hSuppL a (u a) (huNz a))))
            (hDiffInAL a k (hSuppL a k hnk))
    exact hProdMem (List.finRange (armLen a + 1))
  have hxAR : ∀ a, ((cutElem (hFree P) r)⁻¹ * x) a ∈ AR a := fun a => by
    change (hFree P a (r a))⁻¹ * (FreeGroup.of (u a) * _) ∈ AR a
    rw [← mul_assoc]
    refine (AR a).mul_mem (hDiffInAR a (u a) (hSuppR a (u a) (huNz a))) ?_
    have hProdMem : ∀ (l : List (Fin (armLen a + 1))),
        (l.map fun k => ((FreeGroup.of (u a))⁻¹ * FreeGroup.of k) ^ (n ⟨a, k⟩)).prod ∈ AR a := fun l => by
      induction l with
      | nil => exact (AR a).one_mem
      | cons k ks ih =>
        rw [List.map_cons, List.prod_cons]
        by_cases hnk : n ⟨a, k⟩ = 0
        · rw [hnk, zpow_zero, one_mul]; exact ih
        · refine (AR a).mul_mem ((AR a).zpow_mem ?_ _) ih
          have hEq : (FreeGroup.of (u a))⁻¹ * FreeGroup.of k =
              ((hFree P a (r a))⁻¹ * FreeGroup.of (u a))⁻¹ * ((hFree P a (r a))⁻¹ * FreeGroup.of k) := by group
          rw [hEq]
          exact (AR a).mul_mem ((AR a).inv_mem (hDiffInAR a (u a) (hSuppR a (u a) (huNz a))))
            (hDiffInAR a k (hSuppR a k hnk))
    exact hProdMem (List.finRange (armLen a + 1))
  -- Apply `side_preimage_of_pairConnected` to BOTH sides!
  have hxU : x ∈ leftCosetSet (cutElem (hFree P) o) (srcSubgroup P (hFree P) o) := by
    apply side_preimage_of_pairConnected P P.srcPrems o ho (fun i j hij => (hConn.2.2 i j hij).1)
    · exact hxAL
    · have hExp : expVec ((cutElem (hFree P) o)⁻¹ * x) = dL := by
        rw [expVec_mul, expVec_inv, hxExp]
        have hO : expVec (cutElem (hFree P) o) = cutVec P o := by
          funext ⟨a, k⟩; simp [expVec, cutElem, hFree, expHom, cutVec, Pi.single_apply]
        rw [hO]; dsimp only [n]; abel
      rw [hExp]; exact hdL
  have hxV : x ∈ leftCosetSet (cutElem (hFree P) r) (snkSubgroup P (hFree P) r) := by
    apply side_preimage_of_pairConnected P P.snkPrems r hr (fun i j hij => (hConn.2.2 i j hij).2)
    · exact hxAR
    · have hExp : expVec ((cutElem (hFree P) r)⁻¹ * x) = dR := by
        rw [expVec_mul, expVec_inv, hxExp, hnR]
        have hR : expVec (cutElem (hFree P) r) = cutVec P r := by
          funext ⟨a, k⟩; simp [expVec, cutElem, hFree, expHom, cutVec, Pi.single_apply]
        rw [hR]; abel
      rw [hExp]; exact hdR
  -- Evaluate `x` in any invertible-interior tensor network `(T₀, T₁)` to prove `evalFullTNK T₀ = evalFullTNK T₁`!
  intro D _ _ T₀ T₁ hInv hAgree
  by_contra hSep
  rcases invMultiArmTwin_implies_cosets_disjoint P o r ho hr T₀ T₁ hInv hAgree hSep with ⟨h, hInt, hDisj⟩
  let eval : (∀ a : Fin 3, FreeGroup (Fin (armLen a + 1))) →*
      (∀ a : Fin 3, Matrix.GeneralLinearGroup (D a) K) :=
    { toFun := fun w a => FreeGroup.lift (h a) (w a)
      map_one' := funext fun a => by simp
      map_mul' := fun w₁ w₂ => funext fun a => by simp }
  have hEvalCut : ∀ s, eval (cutElem (hFree P) s) = cutElem h s := fun s => funext fun a => by
    simp only [eval, MonoidHom.coe_mk, OneHom.coe_mk, cutElem, hFree, FreeGroup.lift_apply_of]
    exact ((respectsIntervals_iff_armRep P h).mp hInt a (s a)).symm
  have hEvalU : eval x ∈ leftCosetSet (cutElem h o) (srcSubgroup P h o) := by
    change (cutElem h o)⁻¹ * eval x ∈ srcSubgroup P h o
    rw [← hEvalCut o, ← map_inv, ← map_mul]
    have hMap : ∀ w ∈ srcSubgroup P (hFree P) o, eval w ∈ srcSubgroup P h o := fun w hw => by
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨s, hs, rfl⟩
        rw [map_mul, map_inv, hEvalCut o, hEvalCut s]; exact Subgroup.subset_closure ⟨s, hs, rfl⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    exact hMap _ hxU
  have hEvalV : eval x ∈ leftCosetSet (cutElem h r) (snkSubgroup P h r) := by
    change (cutElem h r)⁻¹ * eval x ∈ snkSubgroup P h r
    rw [← hEvalCut r, ← map_inv, ← map_mul]
    have hMap : ∀ w ∈ snkSubgroup P (hFree P) r, eval w ∈ snkSubgroup P h r := fun w hw => by
      induction hw using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with ⟨t, ht, rfl⟩
        rw [map_mul, map_inv, hEvalCut r, hEvalCut t]; exact Subgroup.subset_closure ⟨t, ht, rfl⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    exact hMap _ hxV
  exact Set.disjoint_left.mp hDisj hEvalU hEvalV

/-- Invertible cyclic permutation twin over ANY `[Field K] [CharZero K]` from a separating
`ZMod m` gauge (`2 ≤ m`). -/
theorem cyclicPermInvTwin_of_zmodGauge {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} {m : ℕ} (hm : 2 ≤ m)
    (P : MultiArmThetaProblem 3 armLen) (φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod m)
    (hInt : RespectsIntervals P φ) (o r : ∀ a : Fin 3, Fin (armLen a + 1))
    (hSrc : ∀ s ∈ P.srcPrems, ∑ a : Fin 3, φ a (s a) = ∑ a : Fin 3, φ a (o a))
    (hSnk : ∀ t ∈ P.snkPrems, ∑ a : Fin 3, φ a (t a) = ∑ a : Fin 3, φ a (r a))
    (hSep : ∑ a : Fin 3, φ a (o a) ≠ ∑ a : Fin 3, φ a (r a)) :
    InvTwinLE K P m := by
  have : NeZero m := ⟨by omega⟩
  let hG : ∀ a : Fin 3, Fin (armLen a + 1) → Multiplicative (ZMod m) :=
    fun a k => Multiplicative.ofAdd (φ a k)
  let shiftMat (g : ZMod m) : Matrix (ZMod m) (ZMod m) K :=
    fun i j => if i = g + j then 1 else 0
  have hShiftMul : ∀ g₁ g₂ : ZMod m, shiftMat (g₁ + g₂) = shiftMat g₁ * shiftMat g₂ := fun g₁ g₂ => by
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [shiftMat]
    rw [Finset.sum_eq_single (g₂ + j)]
    · simp [add_assoc]
    · intro k _ hne; simp [hne]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hShiftZero : shiftMat 0 = 1 := by
    ext i j; simp [shiftMat, Matrix.one_apply]
  let ρ : ∀ a : Fin 3, Multiplicative (ZMod m) →* Matrix.GeneralLinearGroup (ZMod m) K := fun _ =>
    { toFun := fun g =>
        { val := shiftMat (Multiplicative.toAdd g)
          inv := shiftMat (-Multiplicative.toAdd g)
          val_inv := by rw [← hShiftMul, add_neg_cancel, hShiftZero]
          inv_val := by rw [← hShiftMul, neg_add_cancel, hShiftZero] }
      map_one' := Units.ext hShiftZero
      map_mul' := fun x y => Units.ext (by
        change shiftMat (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
        exact hShiftMul _ _) }
  let L₁ : (Fin 3 → ZMod m) → K := fun x => if ∑ a : Fin 3, x a = 0 then 1 else 0
  let R₁ : (Fin 3 → ZMod m) → K := fun x => if ∑ a : Fin 3, x a = 0 then 1 else 0
  let L₀ : (Fin 3 → ZMod m) → K := fun x => if ∑ a : Fin 3, x a = ∑ a : Fin 3, φ a (o a) then 1 else 0
  let R₀ : (Fin 3 → ZMod m) → K := fun x => if ∑ a : Fin 3, x a = ∑ a : Fin 3, φ a (r a) then 1 else 0
  refine matRepTwin_of_equivariant (K := K) (D := fun _ => ZMod m)
    (fun _ => by rw [ZMod.card m]) P hG (fun iv hiv => congrArg Multiplicative.ofAdd (hInt iv hiv))
    ρ L₀ L₁ R₀ R₁ ?_ ?_ ?_
  · intro s hs; funext x
    simp only [multiRectKron, ρ, hG, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, toAdd_ofAdd]
    rw [Finset.sum_eq_single (fun a => x a - φ a (s a))]
    · have h1 : (∏ a : Fin 3, shiftMat (φ a (s a)) (x a) (x a - φ a (s a))) = 1 :=
        Finset.prod_eq_one fun a _ => by simp [shiftMat, add_sub_cancel]
      rw [h1, one_mul]; dsimp only [L₁, L₀]
      have hSum : (∑ a : Fin 3, (x a - φ a (s a)) = 0) ↔ (∑ a : Fin 3, x a = ∑ a : Fin 3, φ a (o a)) := by
        rw [Finset.sum_sub_distrib, sub_eq_zero, hSrc s hs]
      exact if_congr hSum rfl rfl
    · intro y _ hne
      have ⟨a, ha⟩ : ∃ a : Fin 3, x a ≠ φ a (s a) + y a := by
        by_contra hAll; push Not at hAll
        exact hne (funext fun a => eq_sub_of_add_eq' (hAll a).symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [shiftMat, ha]), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · intro t ht; funext y
    simp only [multiRectKronR, ρ, hG, MonoidHom.coe_mk, OneHom.coe_mk, Units.inv_mk, Units.val_mk, toAdd_ofAdd]
    rw [Finset.sum_eq_single (fun a => y a - φ a (t a))]
    · have h1 : (∏ a : Fin 3, shiftMat (-φ a (t a)) (y a - φ a (t a)) (y a)) = 1 :=
        Finset.prod_eq_one fun a _ => by simp [shiftMat, sub_eq_neg_add]
      rw [h1, mul_one]; dsimp only [R₁, R₀]
      have hSum : (∑ a : Fin 3, (y a - φ a (t a)) = 0) ↔ (∑ a : Fin 3, y a = ∑ a : Fin 3, φ a (r a)) := by
        rw [Finset.sum_sub_distrib, sub_eq_zero, hSnk t ht]
      exact if_congr hSum rfl rfl
    · intro x _ hne
      have ⟨a, ha⟩ : ∃ a : Fin 3, x a ≠ -φ a (t a) + y a := by
        by_contra hAll; push Not at hAll
        exact hne (funext fun a => (hAll a).trans (by ring))
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by dsimp only [shiftMat]; simp [ha]), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · have hZero : dotProduct R₀ L₀ = 0 := Finset.sum_eq_zero fun x _ => by
      dsimp only [R₀, L₀]
      by_cases h1 : ∑ a : Fin 3, x a = ∑ a : Fin 3, φ a (r a)
      · simp only [h1, ↓reduceIte, hSep.symm, mul_zero]
      · simp [h1]
    have hPos : dotProduct R₁ L₁ ≠ 0 := by
      have hNat : dotProduct R₁ L₁ =
          (((Finset.univ.filter fun x : Fin 3 → ZMod m => ∑ a : Fin 3, x a = 0).card : ℕ) : K) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [R₁, L₁]; by_cases h : ∑ a : Fin 3, x a = 0 <;> simp [h]
      rw [hNat]; apply Nat.cast_ne_zero.mpr
      exact (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩).ne'
    rw [hZero]; exact hPos.symm

/-- Total number of arm-labelled positions `∑ a, (armLen a + 1)`. -/
def totalPosCard (armLen : Fin 3 → ℕ) : ℕ :=
  (armLen 0 + 1) + (armLen 1 + 1) + (armLen 2 + 1)

/-- Explicit computable equivalence `TotalPos armLen ≃ Fin (totalPosCard armLen)`. -/
def posEquiv (armLen : Fin 3 → ℕ) : TotalPos armLen ≃ Fin (totalPosCard armLen) where
  toFun p :=
    match p with
    | ⟨⟨0, _⟩, k⟩ => ⟨k.val, by dsimp [totalPosCard]; omega⟩
    | ⟨⟨1, _⟩, k⟩ => ⟨(armLen 0 + 1) + k.val, by dsimp [totalPosCard]; omega⟩
    | ⟨⟨2, _⟩, k⟩ => ⟨(armLen 0 + 1) + (armLen 1 + 1) + k.val, by dsimp [totalPosCard]; omega⟩
  invFun i :=
    if h0 : i.val < armLen 0 + 1 then ⟨0, ⟨i.val, h0⟩⟩
    else if h1 : i.val < (armLen 0 + 1) + (armLen 1 + 1) then
      ⟨1, ⟨i.val - (armLen 0 + 1), by omega⟩⟩
    else ⟨2, ⟨i.val - ((armLen 0 + 1) + (armLen 1 + 1)), by have := i.isLt; dsimp [totalPosCard] at this; omega⟩⟩
  left_inv p := match p with
    | ⟨⟨0, _⟩, k⟩ => by
      have hk : k.val < armLen 0 + 1 := k.isLt
      change ((if h0 : k.val < armLen 0 + 1 then ⟨0, ⟨k.val, h0⟩⟩ else _) : TotalPos armLen) =
        (⟨0, k⟩ : TotalPos armLen)
      simp only [hk, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    | ⟨⟨1, _⟩, k⟩ => by
      have hk : k.val < armLen 1 + 1 := k.isLt
      have h1 : ¬ ((armLen 0 + 1) + k.val < armLen 0 + 1) := by omega
      have h2 : (armLen 0 + 1) + k.val < (armLen 0 + 1) + (armLen 1 + 1) := by omega
      change ((if h0 : (armLen 0 + 1) + k.val < armLen 0 + 1 then _
        else if h1' : (armLen 0 + 1) + k.val < (armLen 0 + 1) + (armLen 1 + 1)
          then ⟨1, ⟨(armLen 0 + 1) + k.val - (armLen 0 + 1), _⟩⟩
        else _) : TotalPos armLen) = (⟨1, k⟩ : TotalPos armLen)
      simp only [h1, h2, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
    | ⟨⟨2, _⟩, k⟩ => by
      have h1 : ¬ ((armLen 0 + 1) + (armLen 1 + 1) + k.val < armLen 0 + 1) := by omega
      have h2 : ¬ ((armLen 0 + 1) + (armLen 1 + 1) + k.val < (armLen 0 + 1) + (armLen 1 + 1)) := by omega
      change ((if h0 : (armLen 0 + 1) + (armLen 1 + 1) + k.val < armLen 0 + 1 then _
        else if h1' : (armLen 0 + 1) + (armLen 1 + 1) + k.val < (armLen 0 + 1) + (armLen 1 + 1) then _
        else ⟨2, ⟨(armLen 0 + 1) + (armLen 1 + 1) + k.val - ((armLen 0 + 1) + (armLen 1 + 1)), _⟩⟩) :
        TotalPos armLen) = (⟨2, k⟩ : TotalPos armLen)
      simp only [h1, h2, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
  right_inv i := by
    by_cases h0 : i.val < armLen 0 + 1
    · simp only [h0, ↓reduceDIte]
    · by_cases h1 : i.val < (armLen 0 + 1) + (armLen 1 + 1)
      · simp only [h0, h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · simp only [h0, h1, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)

/-- Computable enumeration of all 3-arm cut triples. -/
def allCuts (armLen : Fin 3 → ℕ) : List (∀ a : Fin 3, Fin (armLen a + 1)) :=
  (List.finRange (armLen 0 + 1)).flatMap fun i0 =>
    (List.finRange (armLen 1 + 1)).flatMap fun i1 =>
      (List.finRange (armLen 2 + 1)).map fun i2 =>
        fun a : Fin 3 =>
          match a with
          | ⟨0, _⟩ => i0
          | ⟨1, _⟩ => i1
          | ⟨2, _⟩ => i2

private lemma mem_allCuts {armLen : Fin 3 → ℕ} (s : ∀ a : Fin 3, Fin (armLen a + 1)) :
    s ∈ allCuts armLen := by
  simp only [allCuts, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨s 0, s 1, s 2, funext fun a => ?_⟩
  fin_cases a <;> rfl

/-- Computable list of observed source cuts. -/
def srcList {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) :
    List (∀ a : Fin 3, Fin (armLen a + 1)) :=
  (allCuts armLen).filter fun s => decide (s ∈ P.srcPrems)

/-- Computable list of observed sink cuts. -/
def snkList {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) :
    List (∀ a : Fin 3, Fin (armLen a + 1)) :=
  (allCuts armLen).filter fun t => decide (t ∈ P.snkPrems)

private lemma mem_srcList {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (s : ∀ a : Fin 3, Fin (armLen a + 1)) : s ∈ srcList P ↔ s ∈ P.srcPrems := by
  simp [srcList, mem_allCuts]

private lemma mem_snkList {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (t : ∀ a : Fin 3, Fin (armLen a + 1)) : t ∈ snkList P ↔ t ∈ P.snkPrems := by
  simp [snkList, mem_allCuts]

/-- **Computable Integral-Lattice Decision Procedure (`18c-groups-projections.md` §4):**
Tests `v_o - v_r ∈ ⟨v_s - v_o : s left⟩_ℤ + ⟨v_t - v_r : t right⟩_ℤ` via `intSpanMem`. -/
def pairwiseConnectedInvDecide {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen) : Bool :=
  match srcList P, snkList P with
  | o :: _, r :: _ =>
    let gens :=
      (srcList P).map (fun s i => (cutVec P s - cutVec P o) ((posEquiv armLen).symm i)) ++
      (snkList P).map (fun t i => (cutVec P t - cutVec P r) ((posEquiv armLen).symm i))
    let target := fun i => (cutVec P o - cutVec P r) ((posEquiv armLen).symm i)
    intSpanMem (totalPosCard armLen) gens target
  | _, _ => false

/-- Exact certificate equivalence for `pairwiseConnectedInvDecide`:
- `true` implies `IntLatticeEntails P`;
- `false` (with both sides nonempty) produces an explicit separating `ZMod m` gauge (`2 ≤ m`)! -/
lemma pairwiseConnectedInvDecide_spec {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (hSrcNE : P.srcPrems.Nonempty) (hSnkNE : P.snkPrems.Nonempty) :
    (pairwiseConnectedInvDecide P = true → IntLatticeEntails P) ∧
    (pairwiseConnectedInvDecide P = false →
      ¬ IntLatticeEntails P ∧
      ∃ (m : ℕ) (_ : 2 ≤ m) (φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod m)
        (o r : ∀ a : Fin 3, Fin (armLen a + 1)),
        o ∈ P.srcPrems ∧ r ∈ P.snkPrems ∧ RespectsIntervals P φ ∧
        (∀ s ∈ P.srcPrems, ∑ a : Fin 3, φ a (s a) = ∑ a : Fin 3, φ a (o a)) ∧
        (∀ t ∈ P.snkPrems, ∑ a : Fin 3, φ a (t a) = ∑ a : Fin 3, φ a (r a)) ∧
        ∑ a : Fin 3, φ a (o a) ≠ ∑ a : Fin 3, φ a (r a)) := by
  have hSrcListNE : srcList P ≠ [] := fun hEmpty => by
    rcases hSrcNE with ⟨s, hs⟩
    have := (mem_srcList P s).mpr hs; rw [hEmpty] at this; simp at this
  have hSnkListNE : snkList P ≠ [] := fun hEmpty => by
    rcases hSnkNE with ⟨t, ht⟩
    have := (mem_snkList P t).mpr ht; rw [hEmpty] at this; simp at this
  cases hSL : srcList P with
  | nil => exact absurd hSL hSrcListNE
  | cons o os =>
    cases hTL : snkList P with
    | nil => exact absurd hTL hSnkListNE
    | cons r ts =>
      have ho : o ∈ P.srcPrems := (mem_srcList P o).mp (hSL ▸ List.mem_cons_self)
      have hr : r ∈ P.snkPrems := (mem_snkList P r).mp (hTL ▸ List.mem_cons_self)
      let toFin : (TotalPos armLen → ℤ) ≃+ (Fin (totalPosCard armLen) → ℤ) :=
        { toFun := fun v i => v ((posEquiv armLen).symm i)
          invFun := fun w p => w (posEquiv armLen p)
          left_inv := fun v => funext fun p => by simp
          right_inv := fun w => funext fun i => by simp
          map_add' := fun _ _ => rfl }
      let gens : List (Fin (totalPosCard armLen) → ℤ) :=
        (srcList P).map (fun s => toFin (cutVec P s - cutVec P o)) ++
        (snkList P).map (fun t => toFin (cutVec P t - cutVec P r))
      let target : Fin (totalPosCard armLen) → ℤ := toFin (cutVec P o - cutVec P r)
      have hGenSet : (gens.toFinset : Set (Fin (totalPosCard armLen) → ℤ)) =
          toFin '' ({ v | ∃ s ∈ P.srcPrems, v = cutVec P s - cutVec P o } ∪
            { v | ∃ t ∈ P.snkPrems, v = cutVec P t - cutVec P r }) := by
        ext w
        simp only [Finset.mem_coe, List.mem_toFinset, gens, List.mem_append, List.mem_map,
          mem_srcList, mem_snkList, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact ⟨cutVec P s - cutVec P o, Or.inl ⟨s, hs, rfl⟩, rfl⟩
          · exact ⟨cutVec P t - cutVec P r, Or.inr ⟨t, ht, rfl⟩, rfl⟩
        · rintro ⟨v, ⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
          · exact Or.inl ⟨s, hs, rfl⟩
          · exact Or.inr ⟨t, ht, rfl⟩
      have hClosureImg : AddSubgroup.closure (gens.toFinset : Set (Fin (totalPosCard armLen) → ℤ)) =
          (diffLattice P o r).map toFin.toAddMonoidHom := by
        rw [hGenSet, diffLattice, AddMonoidHom.map_closure]; rfl
      have hDecEq : pairwiseConnectedInvDecide P = intSpanMem (totalPosCard armLen) gens target := by
        dsimp only [pairwiseConnectedInvDecide, gens, target, toFin]
        rw [hSL, hTL]
        rfl
      have hSpec := intSpanDecideWithCert_spec (totalPosCard armLen) gens target
      constructor
      · intro hTrue
        rw [hDecEq, intSpanMem] at hTrue
        cases hCert : intSpanDecideWithCert (totalPosCard armLen) gens target with
        | some mc => simp [hCert] at hTrue
        | none =>
          rw [hCert, hClosureImg] at hSpec
          rcases AddSubgroup.mem_map.mp hSpec with ⟨v, hv, hvEq⟩
          have hEqV : v = cutVec P o - cutVec P r := toFin.injective hvEq
          exact ⟨o, ho, r, hr, hEqV ▸ hv⟩
      · intro hFalse
        rw [hDecEq, intSpanMem] at hFalse
        cases hCert : intSpanDecideWithCert (totalPosCard armLen) gens target with
        | none => simp [hCert] at hFalse
        | some mc =>
          rcases mc with ⟨m, c⟩
          rw [hCert] at hSpec
          rcases hSpec with ⟨hm2, hKill, hNotT⟩
          refine ⟨fun hEnt => ?_, ?_⟩
          · have hMem := (intLatticeEntails_iff_at P ho hr).mp hEnt
            have hTMem : target ∈ AddSubgroup.closure (gens.toFinset : Set (Fin (totalPosCard armLen) → ℤ)) := by
              rw [hClosureImg]; exact AddSubgroup.mem_map.mpr ⟨_, hMem, rfl⟩
            exact hNotT (hKill target hTMem)
          · let φ : ∀ a : Fin 3, Fin (armLen a + 1) → ZMod m := fun a k =>
              (c (posEquiv armLen ⟨a, armRep P a k⟩) : ZMod m)
            have hIntφ : RespectsIntervals P φ :=
              (respectsIntervals_iff_armRep P φ).mpr fun a x => by simp [φ, armRep_idemp]
            have hDotCut : ∀ s : (∀ a : Fin 3, Fin (armLen a + 1)),
                (∑ i : Fin (totalPosCard armLen), c i * toFin (cutVec P s) i) =
                  ∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (s a)⟩) := fun s => by
              rw [← Equiv.sum_comp (posEquiv armLen)]
              dsimp only [toFin, AddEquiv.coe_mk, Equiv.coe_fn_mk]
              simp_rw [Equiv.symm_apply_apply]
              rw [Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_eq_single (armRep P a (s a))]
              · simp [cutVec]
              · intro k _ hne; simp [cutVec, hne]
              · intro h'; exact absurd (Finset.mem_univ _) h'
            have hDotDiff : ∀ s₁ s₂ : (∀ a : Fin 3, Fin (armLen a + 1)),
                (∑ i : Fin (totalPosCard armLen), c i * toFin (cutVec P s₁ - cutVec P s₂) i) =
                  (∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (s₁ a)⟩)) -
                  (∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (s₂ a)⟩)) := fun s₁ s₂ => by
              have hEq : (∑ i : Fin (totalPosCard armLen), c i * toFin (cutVec P s₁ - cutVec P s₂) i) =
                  (∑ i, c i * toFin (cutVec P s₁) i) - (∑ i, c i * toFin (cutVec P s₂) i) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ => by
                  change c i * (cutVec P s₁ ((posEquiv armLen).symm i) - cutVec P s₂ ((posEquiv armLen).symm i)) =
                    c i * cutVec P s₁ ((posEquiv armLen).symm i) - c i * cutVec P s₂ ((posEquiv armLen).symm i)
                  ring
              rw [hEq, hDotCut s₁, hDotCut s₂]
            refine ⟨m, hm2, φ, o, r, ho, hr, hIntφ, ?_, ?_, ?_⟩
            · intro s hs
              have hDvd := hKill (toFin (cutVec P s - cutVec P o))
                (by rw [hClosureImg]; exact AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.subset_closure (Or.inl ⟨s, hs, rfl⟩), rfl⟩)
              rw [hDotDiff s o] at hDvd
              have hZ : (((∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (s a)⟩)) -
                  (∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (o a)⟩)) : ℤ) : ZMod m) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hDvd
              simp only [Int.cast_sub, Int.cast_sum] at hZ
              exact sub_eq_zero.mp hZ
            · intro t ht
              have hDvd := hKill (toFin (cutVec P t - cutVec P r))
                (by rw [hClosureImg]; exact AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.subset_closure (Or.inr ⟨t, ht, rfl⟩), rfl⟩)
              rw [hDotDiff t r] at hDvd
              have hZ : (((∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (t a)⟩)) -
                  (∑ a : Fin 3, c (posEquiv armLen ⟨a, armRep P a (r a)⟩)) : ℤ) : ZMod m) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hDvd
              simp only [Int.cast_sub, Int.cast_sum] at hZ
              exact sub_eq_zero.mp hZ
            · intro hEq
              apply hNotT
              dsimp only [target]; rw [hDotDiff o r]
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              simp only [Int.cast_sub, Int.cast_sum]
              exact sub_eq_zero.mpr hEq

/-- **Headline Theorem 3 (`18c-groups-projections.md` §4 — Integral-Lattice Equivalence):**
Under pairwise-projection connectedness on 3 arms, invertible separate-hub entailment over *any*
characteristic-0 field `K` (in particular `ℚ`, `ℝ`, and `ℂ`) is equivalent to integral lattice
membership `IntLatticeEntails P`. -/
theorem threeArm_pairwiseConnected_inv_iff_intLattice {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (hConn : PairwiseProjConnected P) :
    ThreeArmInvEntails K P ↔ IntLatticeEntails P := by
  constructor
  · intro hEnt
    have hSpec := pairwiseConnectedInvDecide_spec P hConn.1 hConn.2.1
    cases hB : pairwiseConnectedInvDecide P with
    | true => exact hSpec.1 hB
    | false =>
      rcases (hSpec.2 hB).2 with ⟨m, hm2, φ, o, r, _, _, hIntφ, hSrcφ, hSnkφ, hSepφ⟩
      exact absurd hEnt (cyclicPermInvTwin_of_zmodGauge (K := K) hm2 P φ hIntφ o r hSrcφ hSnkφ hSepφ).not_invEntails
  · exact intLatticeEntails_implies_invEntails P hConn

/-- **Headline Theorem 4 (`18c-groups-projections.md` §4 — Scalar Complex Cutoff `d = 1`):**
Under pairwise-projection connectedness on 3 arms, every failure of invertible separate-hub
entailment over `ℂ` already admits an invertible scalar (`d = 1`) complex separator (`InvTwinLE ℂ P 1`,
and in particular `TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1`). -/
theorem threeArm_pairwiseConnected_inv_cutoff_one_complex {armLen : Fin 3 → ℕ}
    (P : MultiArmThetaProblem 3 armLen) (hConn : PairwiseProjConnected P) :
    (¬ ThreeArmInvEntails ℂ P ↔ InvTwinLE ℂ P 1) ∧
    (¬ ThreeArmInvEntails ℂ P → TwinLE ℂ (multiArmThetaInc 3 armLen) P.toPremSet 1) := by
  have hMain : ¬ ThreeArmInvEntails ℂ P ↔ InvTwinLE ℂ P 1 := by
    constructor
    · intro hNot
      have hNotLat : ¬ IntLatticeEntails P := fun hLat =>
        hNot ((threeArm_pairwiseConnected_inv_iff_intLattice (K := ℂ) P hConn).mpr hLat)
      have hSpec := pairwiseConnectedInvDecide_spec P hConn.1 hConn.2.1
      cases hB : pairwiseConnectedInvDecide P with
      | true => exact absurd (hSpec.1 hB) hNotLat
      | false =>
        rcases (hSpec.2 hB).2 with ⟨m, hm2, φ, o, r, _, _, hIntφ, hSrcφ, hSnkφ, hSepφ⟩
        exact dim1_of_zmodGauge_gen (K := ℂ) hm2 P φ hIntφ o r hSrcφ hSnkφ hSepφ
    · exact InvTwinLE.not_invEntails
  exact ⟨hMain, fun hNot => (hMain.mp hNot).toTwinLE⟩

/-- Exact soundness/completeness of `pairwiseConnectedInvDecide` for invertible separate-hub entailment. -/
theorem pairwiseConnectedInvDecide_iff {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (hConn : PairwiseProjConnected P) :
    pairwiseConnectedInvDecide P = true ↔ ThreeArmInvEntails K P := by
  rw [threeArm_pairwiseConnected_inv_iff_intLattice (K := K) P hConn]
  have hSpec := pairwiseConnectedInvDecide_spec P hConn.1 hConn.2.1
  constructor
  · exact hSpec.1
  · intro hLat
    cases hB : pairwiseConnectedInvDecide P with
    | true => rfl
    | false => exact absurd hLat (hSpec.2 hB).1

/-- **Headline Theorem 5 (`18c-groups-projections.md` §4 — Decidability):**
Under pairwise-projection connectedness on 3 arms, invertible separate-hub entailment over *any*
characteristic-0 field `K` (in particular `ℚ`, `ℝ`, and `ℂ`) is decidable via the computable
integral-lattice decision procedure `pairwiseConnectedInvDecide`. -/
def threeArm_pairwiseConnected_inv_decidable {K : Type} [Field K] [CharZero K]
    {armLen : Fin 3 → ℕ} (P : MultiArmThetaProblem 3 armLen)
    (hConn : PairwiseProjConnected P) :
    Decidable (ThreeArmInvEntails K P) :=
  decidable_of_iff (pairwiseConnectedInvDecide P = true) (pairwiseConnectedInvDecide_iff P hConn)

end PairwiseConnectedLattice

end ThreeArmProperProjAndLattice
end R18
end Causality
