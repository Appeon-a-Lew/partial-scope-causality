import Causality.TCSyntacticCoreFieldSound

/-!
# Round 19a Part 2: Boolean Soundness of `GenInvTNEq`, Zero-Subtraction `{1}`-Inverse Trace Proof,
and Boolean Obstructions (`BooleanSoundnessAndZeroSubTrace`)

Formalizes all five main results of Round 19a Part 2 directly against
`Causality.TCGeneralTNGenInv.GenInvTNEq` and `Causality.TCSyntacticCoreFieldSound`:

1. **Boolean `{1}`-inverse dichotomy (`Part 1`):**
   - `BoolSR`: the Boolean semiring `𝔹 = ({false, true}, ∨, ∧)` as a `CommSemiring`.
   - `plemmons_criterion`: Plemmons's exact maximal Boolean `{1}`-inverse criterion
     `(∃ G, A * G * A = A) ↔ A * plemmonsMaxGInv A * A = A`.
   - `exists_boolSR_genInv_of_card_le_two`: every `m × n` Boolean matrix with `min |m| |n| ≤ 2`
     admits a Boolean `{1}`-inverse `A * G * A = A`.
   - `J3SubI3_not_regular`: the `3 × 3` matrix `J₃ - I₃` has NO Boolean `{1}`-inverse (sharpness).
2. **Commutative-semiring closed-subalgebra & Boolean soundness of `GenInvTNEq` (`Part 2`):**
   - `GenInvTNEq.soundSemiring_subalgebra`: `GenInvTNEq` uses zero subtraction, so it is sound over
     any commutative semiring `S` on any closed regular tensor subalgebra `𝒜`.
   - `GenInvTNEq.soundBoolean_prod_le_eight` & `GenInvTNEq.evalFullTNS_eq_boolean_prod_le_eight`:
     unconditional Boolean soundness of `GenInvTNEq` at every finite nonempty leg-domain shape with
     `∏ l, |Dom l| ≤ 8`.
3. **Fixed-dimension zero-subtraction `{1}`-inverse trace proof (`Part 3`):**
   - `semiring_squareZeroPair_trace_eq_of_genInv_chain`: over ANY `CommSemiring S` (zero subtraction!),
     `X² = Y X ∧ Y² = X Y → Tr(X) = Tr(Y)` from `{1}`-inverses of `X^1..X^m, Y^1..Y^m` with commuting
     `{1}`-inverses at depth `m`.
   - `groupInv_of_any_cube_genInv`: any `{1}`-inverse `K` of `A³` yields the commuting group inverse
     `G = A * K * A` whenever `A = A² * U = V * A²`.
   - `exists_group_inverse_pow_card`: over any `[Field K]` and `X : Matrix n n K`, `X ^ |n|` admits
     a group inverse.
   - `field_squareZeroPair_trace_eq_of_genInvChoice` & `field_squareZeroPair_trace_eq_zeroSub`:
     complete zero-subtraction `{1}`-inverse proof of `X² = Y X ∧ Y² = X Y → Matrix.trace X = Matrix.trace Y`
     over EVERY field `K` and every finite dimension `d = |n|`.
4. **Explicit `4 × 4` (depth-1) and `5 × 5` (depth-2) Boolean obstructions (`Part 4`):**
   - `boolCounterexample_4x4`: `X₄² = Y₄ X₄`, `Y₄² = X₄ Y₄`, `Tr(X₄) = 0 ≠ 1 = Tr(Y₄)`, with
     `X₄, Y₄, X₄ Y₄` all Boolean-regular and `X₄²` non-regular.
   - `boolCounterexample_5x5`: `X₅² = Y₅ X₅`, `Y₅² = X₅ Y₅`, `Tr(X₅) = 0 ≠ 1 = Tr(Y₅)`, with
     `X₅, Y₅, X₅², Y₅²` all Boolean-regular and `X₅³` non-regular.
5. **Minimal `C₄` 1-block `GenInvTNEq` compilation (`Part 5`):**
   - `c4Inc`, `c4Prem`: the 4-site 4-edge 4-premise square-zero cycle `{02, 12, 012, 013}`
     (`{LA, AR, LAR, RBL}` with `0=L, 1=R, 2=A, 3=B`).
   - `c4_in_zSpan` and `c4_not_oneCopy_reachable`: in the `ℤ`-span yet not 1-copy reachable.
   - `c4_premises_entail_squareZeroPair` & `c4_field_entails_via_zeroSubTrace`: realizes
     `X² = Y X, Y² = X Y` over every commutative semiring and entails `Tr(X) = Tr(Y)` over every field.
   - `c4_fourPremise_genInvTNEq`: literal 1-block pure fixed-leg `GenInvTNEq` derivation
     (expanding unobserved site `0 = L`), yielding `c4_genInvTNProof`, `c4_hyperTNEntails`,
     `c4_hyperTNEntailsK`, and `c4_boolean_sound_prod_le_eight`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix

namespace Causality
namespace R19
namespace BooleanSoundnessAndZeroSubTrace

open TCGeneralTNGenInv TCSyntacticCoreFieldSound

set_option linter.unusedSectionVars false

/-! ## Part 1: The Boolean Semiring `BoolSR`, Plemmons Criterion, and `{1}`-Inverse Dichotomy -/

section BooleanSemiring

/-- The Boolean semiring `𝔹 = ({false, true}, ∨, ∧)` packaged as a `CommSemiring`. -/
@[ext]
structure BoolSR where
  val : Bool
  deriving DecidableEq, Repr

instance : Zero BoolSR := ⟨⟨false⟩⟩
instance : One BoolSR := ⟨⟨true⟩⟩
instance : Add BoolSR := ⟨fun a b => ⟨a.val || b.val⟩⟩
instance : Mul BoolSR := ⟨fun a b => ⟨a.val && b.val⟩⟩

@[simp] lemma BoolSR.zero_val : (0 : BoolSR).val = false := rfl
@[simp] lemma BoolSR.one_val : (1 : BoolSR).val = true := rfl
@[simp] lemma BoolSR.add_val (a b : BoolSR) : (a + b).val = (a.val || b.val) := rfl
@[simp] lemma BoolSR.mul_val (a b : BoolSR) : (a * b).val = (a.val && b.val) := rfl

instance : CommSemiring BoolSR where
  add_assoc a b c := by cases a; cases b; cases c; apply BoolSR.ext; simp [Bool.or_assoc]
  zero_add a := by cases a; apply BoolSR.ext; simp
  add_zero a := by cases a; apply BoolSR.ext; simp
  nsmul := nsmulRec
  add_comm a b := by cases a; cases b; apply BoolSR.ext; simp [Bool.or_comm]
  left_distrib a b c := by cases a; cases b; cases c; apply BoolSR.ext; simp [Bool.and_or_distrib_left]
  right_distrib a b c := by cases a; cases b; cases c; apply BoolSR.ext; simp [Bool.and_or_distrib_right]
  zero_mul a := by cases a; apply BoolSR.ext; simp
  mul_zero a := by cases a; apply BoolSR.ext; simp
  mul_assoc a b c := by cases a; cases b; cases c; apply BoolSR.ext; simp [Bool.and_assoc]
  one_mul a := by cases a; apply BoolSR.ext; simp
  mul_one a := by cases a; apply BoolSR.ext; simp
  mul_comm a b := by cases a; cases b; apply BoolSR.ext; simp [Bool.and_comm]

instance : Fintype BoolSR :=
  Fintype.ofEquiv Bool
    { toFun := fun b => ⟨b⟩
      invFun := fun x => x.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_⟩ => rfl }

/-- Construct a `BoolSR` element from a `Bool`. -/
def BoolSR.ofBool (b : Bool) : BoolSR := ⟨b⟩

lemma BoolSR.sum_val_eq_true_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSR) :
    (∑ i ∈ s, f i).val = true ↔ ∃ i ∈ s, (f i).val = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, BoolSR.add_val, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, hfi⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
    · rintro ⟨i, hi, hfi⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl hfi
      · exact Or.inr ⟨i, hi', hfi⟩

lemma BoolSR.matMul_val_eq_true_iff {m k n : Type*} [Fintype k]
    (A : Matrix m k BoolSR) (B : Matrix k n BoolSR) (i : m) (j : n) :
    ((A * B) i j).val = true ↔ ∃ t : k, (A i t).val = true ∧ (B t j).val = true := by
  rw [Matrix.mul_apply, BoolSR.sum_val_eq_true_iff]
  simp only [Finset.mem_univ, true_and, BoolSR.mul_val, Bool.and_eq_true]

lemma BoolSR.trace_val_eq_true_iff {n : Type*} [Fintype n] (A : Matrix n n BoolSR) :
    (Matrix.trace A).val = true ↔ ∃ i : n, (A i i).val = true := by
  rw [Matrix.trace, BoolSR.sum_val_eq_true_iff]
  simp only [Finset.mem_univ, true_and, Matrix.diag_apply]

/-- **Plemmons (1971) maximal Boolean `{1}`-inverse candidate**:
`G_max k l = 1 ↔ ∀ i j, A i k = 1 → A l j = 1 → A i j = 1`. -/
def plemmonsMaxGInv {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n BoolSR) : Matrix n m BoolSR :=
  Matrix.of fun k l =>
    ⟨decide (∀ i : m, ∀ j : n, (A i k).val = true → (A l j).val = true → (A i j).val = true)⟩

/-- **Plemmons's exact criterion for Boolean matrix regularity:**
A Boolean matrix `A` admits a `{1}`-inverse `A * G * A = A` iff `A * plemmonsMaxGInv A * A = A`. -/
theorem plemmons_criterion {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n BoolSR) :
    (∃ G : Matrix n m BoolSR, A * G * A = A) ↔ A * plemmonsMaxGInv A * A = A := by
  constructor
  · rintro ⟨G, hG⟩
    ext i j
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      rw [BoolSR.matMul_val_eq_true_iff] at h
      rcases h with ⟨l, hl, hAlj⟩
      rw [BoolSR.matMul_val_eq_true_iff] at hl
      rcases hl with ⟨k, hAik, hGmax⟩
      simp only [plemmonsMaxGInv, Matrix.of_apply, decide_eq_true_eq] at hGmax
      exact hGmax i j hAik hAlj
    · intro hAij
      have hAGA : ((A * G * A) i j).val = true := by rw [hG]; exact hAij
      rw [BoolSR.matMul_val_eq_true_iff] at hAGA
      rcases hAGA with ⟨l, hl, hAlj⟩
      rw [BoolSR.matMul_val_eq_true_iff] at hl
      rcases hl with ⟨k, hAik, hGkl⟩
      rw [BoolSR.matMul_val_eq_true_iff]
      refine ⟨l, ?_, hAlj⟩
      rw [BoolSR.matMul_val_eq_true_iff]
      refine ⟨k, hAik, ?_⟩
      simp only [plemmonsMaxGInv, Matrix.of_apply, decide_eq_true_eq]
      intro i' j' hAi'k hAlj'
      have h1 : ((A * G * A) i' j').val = true := by
        rw [BoolSR.matMul_val_eq_true_iff]
        refine ⟨l, ?_, hAlj'⟩
        rw [BoolSR.matMul_val_eq_true_iff]
        exact ⟨k, hAi'k, hGkl⟩
      rwa [hG] at h1
  · intro h
    exact ⟨plemmonsMaxGInv A, h⟩

private lemma exists_boolSR_genInv_fin0 {n : Type*} [Fintype n]
    (A : Matrix (Fin 0) n BoolSR) : ∃ G : Matrix n (Fin 0) BoolSR, A * G * A = A := by
  refine ⟨0, ?_⟩
  ext i
  exact Fin.elim0 i

private lemma exists_boolSR_genInv_fin1 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin 1) n BoolSR) : ∃ G : Matrix n (Fin 1) BoolSR, A * G * A = A := by
  by_cases h : ∃ j₀ : n, (A 0 j₀).val = true
  · rcases h with ⟨j₀, hj₀⟩
    refine ⟨Matrix.of fun j _ => if j = j₀ then 1 else 0, ?_⟩
    ext i j
    fin_cases i
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h1
      rw [BoolSR.matMul_val_eq_true_iff] at h1
      rcases h1 with ⟨l, _, hAlj⟩
      fin_cases l
      exact hAlj
    · intro hA0j
      rw [BoolSR.matMul_val_eq_true_iff]
      refine ⟨0, ?_, hA0j⟩
      rw [BoolSR.matMul_val_eq_true_iff]
      exact ⟨j₀, hj₀, by simp⟩
  · refine ⟨0, ?_⟩
    ext i j
    fin_cases i
    have hfalse : (A 0 j).val = false := by
      cases hv : (A 0 j).val
      · rfl
      · exact False.elim (h ⟨j, hv⟩)
    simp [hfalse]

private lemma exists_boolSR_genInv_fin2 {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix (Fin 2) n BoolSR) : ∃ G : Matrix n (Fin 2) BoolSR, A * G * A = A := by
  by_cases h0 : ∃ j₀ : n, (A 0 j₀).val = true
  · by_cases h1 : ∃ j₁ : n, (A 1 j₁).val = true
    · by_cases h01 : ∀ j : n, (A 0 j).val = true → (A 1 j).val = true
      · by_cases h10 : ∀ j : n, (A 1 j).val = true → (A 0 j).val = true
        · rcases h0 with ⟨j₀, hj₀⟩
          refine ⟨Matrix.of fun j i => if j = j₀ ∧ i = 0 then 1 else 0, ?_⟩
          ext i j
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hL
            rw [BoolSR.matMul_val_eq_true_iff] at hL
            rcases hL with ⟨l, hl, hAlj⟩
            rw [BoolSR.matMul_val_eq_true_iff] at hl
            rcases hl with ⟨k, _, hGkl⟩
            have hl0 : l = 0 := by
              by_cases hcond : k = j₀ ∧ l = 0
              · exact hcond.2
              · simp [hcond] at hGkl
            subst hl0
            fin_cases i
            · exact hAlj
            · exact h01 j hAlj
          · intro hAij
            rw [BoolSR.matMul_val_eq_true_iff]
            refine ⟨0, ?_, ?_⟩
            · rw [BoolSR.matMul_val_eq_true_iff]
              refine ⟨j₀, ?_, by simp⟩
              fin_cases i
              · exact hj₀
              · exact h01 j₀ hj₀
            · fin_cases i
              · exact hAij
              · exact h10 j hAij
        · rcases h0 with ⟨j₀, hj₀⟩
          push Not at h10
          rcases h10 with ⟨j₁, hj₁1, hj₁0⟩
          refine ⟨Matrix.of fun j i => if (j = j₀ ∧ i = 0) ∨ (j = j₁ ∧ i = 1) then 1 else 0, ?_⟩
          ext i j
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hL
            rw [BoolSR.matMul_val_eq_true_iff] at hL
            rcases hL with ⟨l, hl, hAlj⟩
            rw [BoolSR.matMul_val_eq_true_iff] at hl
            rcases hl with ⟨k, hAik, hGkl⟩
            have hcond : (k = j₀ ∧ l = 0) ∨ (k = j₁ ∧ l = 1) := by
              by_cases hc : (k = j₀ ∧ l = 0) ∨ (k = j₁ ∧ l = 1)
              · exact hc
              · simp [hc] at hGkl
            fin_cases i
            · rcases hcond with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hAlj
              · exact absurd (by simpa using hAik) hj₁0
            · rcases hcond with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact h01 j hAlj
              · exact hAlj
          · intro hAij
            rw [BoolSR.matMul_val_eq_true_iff]
            fin_cases i
            · refine ⟨0, ?_, hAij⟩
              rw [BoolSR.matMul_val_eq_true_iff]
              exact ⟨j₀, hj₀, by simp⟩
            · refine ⟨1, ?_, hAij⟩
              rw [BoolSR.matMul_val_eq_true_iff]
              exact ⟨j₁, hj₁1, by simp⟩
      · push Not at h01
        rcases h01 with ⟨j₀, hj₀0, hj₀1⟩
        by_cases h10 : ∀ j : n, (A 1 j).val = true → (A 0 j).val = true
        · rcases h1 with ⟨j₁, hj₁1⟩
          refine ⟨Matrix.of fun j i => if (j = j₀ ∧ i = 0) ∨ (j = j₁ ∧ i = 1) then 1 else 0, ?_⟩
          ext i j
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hL
            rw [BoolSR.matMul_val_eq_true_iff] at hL
            rcases hL with ⟨l, hl, hAlj⟩
            rw [BoolSR.matMul_val_eq_true_iff] at hl
            rcases hl with ⟨k, hAik, hGkl⟩
            have hcond : (k = j₀ ∧ l = 0) ∨ (k = j₁ ∧ l = 1) := by
              by_cases hc : (k = j₀ ∧ l = 0) ∨ (k = j₁ ∧ l = 1)
              · exact hc
              · simp [hc] at hGkl
            fin_cases i
            · rcases hcond with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact hAlj
              · exact h10 j hAlj
            · rcases hcond with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd (by simpa using hAik) hj₀1
              · exact hAlj
          · intro hAij
            rw [BoolSR.matMul_val_eq_true_iff]
            fin_cases i
            · refine ⟨0, ?_, hAij⟩
              rw [BoolSR.matMul_val_eq_true_iff]
              exact ⟨j₀, hj₀0, by simp⟩
            · refine ⟨1, ?_, hAij⟩
              rw [BoolSR.matMul_val_eq_true_iff]
              exact ⟨j₁, hj₁1, by simp⟩
        · push Not at h10
          rcases h10 with ⟨j₁, hj₁1, hj₁0⟩
          refine ⟨Matrix.of fun j i => if (j = j₀ ∧ i = 0) ∨ (j = j₁ ∧ i = 1) then 1 else 0, ?_⟩
          ext i j
          apply Bool.eq_iff_iff.mpr
          constructor
          · intro hL
            rw [BoolSR.matMul_val_eq_true_iff] at hL
            rcases hL with ⟨l, hl, hAlj⟩
            rw [BoolSR.matMul_val_eq_true_iff] at hl
            rcases hl with ⟨k, hAik, hGkl⟩
            have hcond : (k = j₀ ∧ l = 0) ∨ (k = j₁ ∧ l = 1) := by
              by_cases hc : (k = j₀ ∧ l = 0) ∨ (k = j₁ ∧ l = 1)
              · exact hc
              · simp [hc] at hGkl
            fin_cases i
            · rcases hcond with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hAlj
              · exact absurd (by simpa using hAik) hj₁0
            · rcases hcond with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd (by simpa using hAik) hj₀1
              · exact hAlj
          · intro hAij
            rw [BoolSR.matMul_val_eq_true_iff]
            fin_cases i
            · refine ⟨0, ?_, hAij⟩
              rw [BoolSR.matMul_val_eq_true_iff]
              exact ⟨j₀, hj₀0, by simp⟩
            · refine ⟨1, ?_, hAij⟩
              rw [BoolSR.matMul_val_eq_true_iff]
              exact ⟨j₁, hj₁1, by simp⟩
    · rcases h0 with ⟨j₀, hj₀⟩
      refine ⟨Matrix.of fun j i => if j = j₀ ∧ i = 0 then 1 else 0, ?_⟩
      ext i j
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hL
        rw [BoolSR.matMul_val_eq_true_iff] at hL
        rcases hL with ⟨l, hl, hAlj⟩
        rw [BoolSR.matMul_val_eq_true_iff] at hl
        rcases hl with ⟨k, hAik, hGkl⟩
        have hcond : k = j₀ ∧ l = 0 := by
          by_cases hc : k = j₀ ∧ l = 0
          · exact hc
          · simp [hc] at hGkl
        fin_cases i
        · rcases hcond with ⟨_, rfl⟩; exact hAlj
        · exact False.elim (h1 ⟨k, hAik⟩)
      · intro hAij
        fin_cases i
        · rw [BoolSR.matMul_val_eq_true_iff]
          refine ⟨0, ?_, hAij⟩
          rw [BoolSR.matMul_val_eq_true_iff]
          exact ⟨j₀, hj₀, by simp⟩
        · exact False.elim (h1 ⟨j, hAij⟩)
  · by_cases h1 : ∃ j₁ : n, (A 1 j₁).val = true
    · rcases h1 with ⟨j₁, hj₁⟩
      refine ⟨Matrix.of fun j i => if j = j₁ ∧ i = 1 then 1 else 0, ?_⟩
      ext i j
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hL
        rw [BoolSR.matMul_val_eq_true_iff] at hL
        rcases hL with ⟨l, hl, hAlj⟩
        rw [BoolSR.matMul_val_eq_true_iff] at hl
        rcases hl with ⟨k, hAik, hGkl⟩
        have hcond : k = j₁ ∧ l = 1 := by
          by_cases hc : k = j₁ ∧ l = 1
          · exact hc
          · simp [hc] at hGkl
        fin_cases i
        · exact False.elim (h0 ⟨k, hAik⟩)
        · rcases hcond with ⟨_, rfl⟩; exact hAlj
      · intro hAij
        fin_cases i
        · exact False.elim (h0 ⟨j, hAij⟩)
        · rw [BoolSR.matMul_val_eq_true_iff]
          refine ⟨1, ?_, hAij⟩
          rw [BoolSR.matMul_val_eq_true_iff]
          exact ⟨j₁, hj₁, by simp⟩
    · refine ⟨0, ?_⟩
      ext i j
      fin_cases i
      · have hf : (A 0 j).val = false := by
          cases hv : (A 0 j).val
          · rfl
          · exact False.elim (h0 ⟨j, hv⟩)
        simp [hf]
      · have hf : (A 1 j).val = false := by
          cases hv : (A 1 j).val
          · rfl
          · exact False.elim (h1 ⟨j, hv⟩)
        simp [hf]

private lemma exists_boolSR_genInv_of_row_card_le_two {m n : Type*} [Fintype m] [Fintype n]
    (hcard : Fintype.card m ≤ 2) (A : Matrix m n BoolSR) :
    ∃ G : Matrix n m BoolSR, A * G * A = A := by
  classical
  have hAux : ∀ {k : ℕ} (hk : k ≤ 2) (e : m ≃ Fin k),
      ∃ G : Matrix n m BoolSR, A * G * A = A := by
    intro k hk e
    let A' : Matrix (Fin k) n BoolSR := Matrix.of fun i j => A (e.symm i) j
    have hex : ∃ G' : Matrix n (Fin k) BoolSR, A' * G' * A' = A' := by
      interval_cases k
      · exact exists_boolSR_genInv_fin0 A'
      · exact exists_boolSR_genInv_fin1 A'
      · exact exists_boolSR_genInv_fin2 A'
    rcases hex with ⟨G', hG'⟩
    refine ⟨Matrix.of fun j i => G' j (e i), ?_⟩
    apply Matrix.ext; intro i j
    have hent := congrFun (congrFun hG' (e i)) j
    simp only [A', Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply] at hent ⊢
    rw [← hent, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro l _
    simp only [Equiv.symm_apply_apply]
  exact hAux hcard (Fintype.equivFin m)

/-- **Lemma 2 (Positive side): Boolean `{1}`-inverse existence for `min(|m|, |n|) ≤ 2`.**
Every `m × n` Boolean matrix with `min (Fintype.card m) (Fintype.card n) ≤ 2` admits a Boolean
`{1}`-inverse `A * G * A = A`. -/
theorem exists_boolSR_genInv_of_card_le_two {m n : Type*} [Fintype m] [Fintype n]
    (h : min (Fintype.card m) (Fintype.card n) ≤ 2) (A : Matrix m n BoolSR) :
    ∃ G : Matrix n m BoolSR, A * G * A = A := by
  rcases min_le_iff.mp h with hm | hn
  · exact exists_boolSR_genInv_of_row_card_le_two hm A
  · rcases exists_boolSR_genInv_of_row_card_le_two hn Aᵀ with ⟨G', hG'⟩
    refine ⟨G'ᵀ, ?_⟩
    have hT : (A * G'ᵀ * A)ᵀ = Aᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ← Matrix.mul_assoc]
      exact hG'
    exact Matrix.transpose_injective hT

/-- The sharp `3 × 3` counterexample `J₃ - I₃`: all `1`s off-diagonal, `0` on diagonal. -/
def J3SubI3 : Matrix (Fin 3) (Fin 3) BoolSR :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- **Lemma 2 (Sharpness):** `J₃ - I₃` has NO Boolean `{1}`-inverse over `𝔹`. -/
theorem J3SubI3_not_regular :
    ¬ ∃ G : Matrix (Fin 3) (Fin 3) BoolSR, J3SubI3 * G * J3SubI3 = J3SubI3 := by
  rw [plemmons_criterion]
  decide

/-- **Headline Theorem 1 (Boolean `{1}`-Inverse Dichotomy):**
Every `m × n` Boolean matrix with `min(|m|, |n|) ≤ 2` is Boolean-regular, and the threshold `2`
is sharp at `3 × 3` via `J₃ - I₃`. -/
theorem boolSR_genInv_dichotomy :
    (∀ (m n : Type) [Fintype m] [Fintype n],
      min (Fintype.card m) (Fintype.card n) ≤ 2 →
      ∀ A : Matrix m n BoolSR, ∃ G : Matrix n m BoolSR, A * G * A = A) ∧
    (¬ ∃ G : Matrix (Fin 3) (Fin 3) BoolSR, J3SubI3 * G * J3SubI3 = J3SubI3) :=
  ⟨fun _ _ _ _ h A => exists_boolSR_genInv_of_card_le_two h A, J3SubI3_not_regular⟩

end BooleanSemiring

/-! ## Part 2: Commutative-Semiring Subalgebra Soundness & Boolean Soundness for `∏ d_l ≤ 8` -/

section SemiringAndBooleanSoundness

/-- `S`-valued tensor on open hypergraph legs `U : Finset L` over any commutative semiring `S`. -/
abbrev HNTensorS (S : Type) {L : Type} (Dom : L → Type) (U : Finset L) : Type :=
  LegAssign Dom U → S

/-- View an `S`-tensor on disjoint `R ∪ C` as an `S`-matrix. -/
noncomputable def tnToMatrixS {S L : Type} [DecidableEq L] {Dom : L → Type} {R C : Finset L}
    (_hRC : Disjoint R C) (M : HNTensorS S Dom (R ∪ C)) :
    Matrix (LegAssign Dom R) (LegAssign Dom C) S :=
  Matrix.of fun r c => M (mergeLeg r c)

/-- Sub-network contraction over any commutative semiring `S` (zero subtraction). -/
noncomputable def evalSubTNS {S E L : Type} [CommSemiring S] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorS S Dom (inc e))
    (A : Finset E) (O : Finset L) : HNTensorS S Dom O :=
  fun x =>
    ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
      ∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

/-- Full hypergraph tensor-network contraction over any commutative semiring `S`. -/
noncomputable def evalFullTNS {S E L : Type} [CommSemiring S] [Fintype E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensorS S Dom (inc e)) (O : Finset L) :
    HNTensorS S Dom O :=
  evalSubTNS inc T Finset.univ O

/-- An operator assigning a candidate matrix `inv M` to every cut matrix `M` over `Dom`. -/
structure SemiringGenInvOp (S : Type) [CommSemiring S] {L : Type} [DecidableEq L]
    (Dom : L → Type) [∀ l, Fintype (Dom l)] where
  inv : ∀ {R C : Finset L},
    Matrix (LegAssign Dom R) (LegAssign Dom C) S →
    Matrix (LegAssign Dom C) (LegAssign Dom R) S

/-- Commutative-semiring semantics of `TNExpr` using a candidate `{1}`-inverse operator `gi`. -/
noncomputable def evalExprS {S E L : Type} [CommSemiring S] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (gi : SemiringGenInvOp S Dom) {inc : E → Finset L}
    (T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)) :
    ∀ {U : Finset L}, TNExpr inc U → HNTensorS S Dom U
  | _, .factor e m => if m then T₂ e else T₁ e
  | _, .one => fun _ => 1
  | _, .cast h e => fun x => evalExprS gi T₁ T₂ e (castLeg h.symm x)
  | _, .mul e₁ e₂ => fun x =>
      evalExprS gi T₁ T₂ e₁ (restrictLeg Finset.subset_union_left x) *
      evalExprS gi T₁ T₂ e₂ (restrictLeg Finset.subset_union_right x)
  | _, .sumOut (S := U) W e => fun x =>
      ∑ w : LegAssign Dom (U ∩ W),
        evalExprS gi T₁ T₂ e (fun l =>
          if h : l.val ∈ W then w ⟨l.val, Finset.mem_inter.mpr ⟨l.2, h⟩⟩
          else x ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)
  | _, .genInvContr (R := R) (C := C) hRC _ _ _ e₁ body e₂ => fun x =>
      let G := gi.inv (tnToMatrixS hRC (evalExprS gi T₁ T₂ body))
      let x₁ := restrictLeg Finset.subset_union_left x
      let x₂ := restrictLeg Finset.subset_union_right x
      ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
        evalExprS gi T₁ T₂ e₁ (mergeLeg x₁ c) * G c r * evalExprS gi T₁ T₂ e₂ (mergeLeg r x₂)

private lemma evalExprS_listProdExpr {S E L : Type} [CommSemiring S] [DecidableEq E]
    [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (gi : SemiringGenInvOp S Dom) (inc : E → Finset L)
    (T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)) (m : Bool)
    (l : List E) (hnodup : l.Nodup) (x : LegAssign Dom (l.toFinset.biUnion inc)) :
    evalExprS gi T₁ T₂ (listProdExpr inc m l) x =
      ∏ e : l.toFinset, (if m then T₂ e.val else T₁ e.val)
        (restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x) := by
  induction l with
  | nil =>
    simp only [listProdExpr, evalExprS]
    exact (Finset.prod_eq_one fun e _ => False.elim (by simpa using e.2)).symm
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    have ha_not : a ∉ tl.toFinset := by simpa using hnodup.1
    dsimp only [listProdExpr, evalExprS]
    rw [ih hnodup.2]
    let eOpt : Option ↥tl.toFinset ≃ ↥(a :: tl).toFinset :=
      { toFun := fun o => match o with
          | none => ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
          | some x => ⟨x.val, List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp x.2))⟩
        invFun := fun y =>
          if h : y.val = a then none
          else some ⟨y.val, List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp y.2)).resolve_left h)⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some x =>
            have hne : x.val ≠ a := fun h => ha_not (h ▸ x.2)
            simp [hne]
        right_inv := fun y => by
          by_cases h : y.val = a
          · simp [h]; exact Subtype.ext h.symm
          · simp [h] }
    rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
    rfl

lemma evalExprS_finsetProdExpr {S E L : Type} [CommSemiring S] [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (gi : SemiringGenInvOp S Dom) (inc : E → Finset L)
    (T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)) (A : Finset E) (m : Bool)
    (x : LegAssign Dom (A.biUnion inc)) :
    evalExprS gi T₁ T₂ (finsetProdExpr inc A m) x =
      ∏ e : A, (if m then T₂ e.val else T₁ e.val)
        (restrictLeg (Finset.subset_biUnion_of_mem inc e.2) x) := by
  unfold finsetProdExpr
  dsimp only [evalExprS]
  rw [evalExprS_listProdExpr gi inc T₁ T₂ m A.toList (Finset.nodup_toList A)]
  have hmem : ∀ e, e ∈ A.toList.toFinset ↔ e ∈ A := fun e => by simp
  refine Finset.prod_bij (fun e _ => ⟨e.val, (hmem e.val).mp e.2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun e₁ _ e₂ _ h => Subtype.ext (Subtype.mk.inj h))
    (fun e _ => ⟨⟨e.val, (hmem e.val).mpr e.2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun e _ => rfl)

lemma evalExprS_subExpr {S E L : Type} [CommSemiring S] [DecidableEq E] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (gi : SemiringGenInvOp S Dom) (inc : E → Finset L)
    (T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e))
    (A : Finset E) (O : Finset L) (hO : O ⊆ A.biUnion inc) (m : Bool) :
    evalExprS gi T₁ T₂ (subExpr inc A O hO m) = evalSubTNS inc (if m then T₂ else T₁) A O := by
  funext x
  unfold subExpr evalSubTNS
  dsimp only [evalExprS]
  have hInter : A.biUnion inc ∩ (A.biUnion inc \ O) = A.biUnion inc \ O :=
    Finset.inter_eq_right.mpr Finset.sdiff_subset
  rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hInter).symm]
  apply Finset.sum_congr rfl; intro w _
  rw [evalExprS_finsetProdExpr]
  apply Finset.prod_congr rfl; intro e _
  have hT : (if m then T₂ e.val else T₁ e.val) = (if m then T₂ else T₁) e.val := by cases m <;> rfl
  rw [hT]; apply congrArg ((if m then T₂ else T₁) e.val); funext l
  dsimp only [restrictLeg, castLeg, equivLeg]
  have hlU : l.val ∈ A.biUnion inc := Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩
  by_cases hlO : l.val ∈ O
  · have hlNot : l.val ∉ A.biUnion inc \ O := fun h => (Finset.mem_sdiff.mp h).2 hlO
    simp [hlO, hlNot]
  · have hlIn : l.val ∈ A.biUnion inc \ O := Finset.mem_sdiff.mpr ⟨hlU, hlO⟩
    simp [hlO, hlIn, castLeg]

lemma evalExprS_fullExpr {S E L : Type} [CommSemiring S] [Fintype E] [DecidableEq E]
    [DecidableEq L] {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (gi : SemiringGenInvOp S Dom) (inc : E → Finset L)
    (T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)) (m : Bool) :
    evalExprS gi T₁ T₂ (fullExpr inc m) = evalFullTNS inc (if m then T₂ else T₁) ∅ :=
  evalExprS_subExpr gi inc T₁ T₂ Finset.univ ∅ (Finset.empty_subset _) m

/-- A family `mem U ⊆ HNTensorS S Dom U` containing `T₁, T₂, 1`, closed under `cast`, `mul`,
`sumOut`, and `genInvContr(gi)`, on which `gi.inv` is a genuine `{1}`-inverse `M * G * M = M`. -/
structure ClosedGenInvSubalgebra {S E L : Type} [CommSemiring S] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (gi : SemiringGenInvOp S Dom) (inc : E → Finset L)
    (T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)) where
  mem : ∀ U : Finset L, Set (HNTensorS S Dom U)
  mem_T₁ : ∀ e : E, T₁ e ∈ mem (inc e)
  mem_T₂ : ∀ e : E, T₂ e ∈ mem (inc e)
  mem_one : (fun _ : LegAssign Dom (∅ : Finset L) => (1 : S)) ∈ mem ∅
  mem_cast : ∀ {U₁ U₂ : Finset L} (h : U₁ = U₂) {f : HNTensorS S Dom U₁},
    f ∈ mem U₁ → (fun x => f (castLeg h.symm x)) ∈ mem U₂
  mem_mul : ∀ {U₁ U₂ : Finset L} {f₁ : HNTensorS S Dom U₁} {f₂ : HNTensorS S Dom U₂},
    f₁ ∈ mem U₁ → f₂ ∈ mem U₂ →
    (fun x => f₁ (restrictLeg Finset.subset_union_left x) *
      f₂ (restrictLeg Finset.subset_union_right x)) ∈ mem (U₁ ∪ U₂)
  mem_sumOut : ∀ {U : Finset L} (W : Finset L) {f : HNTensorS S Dom U},
    f ∈ mem U →
    (fun x => ∑ w : LegAssign Dom (U ∩ W),
      f (fun l => if h : l.val ∈ W then w ⟨l.val, Finset.mem_inter.mpr ⟨l.2, h⟩⟩
        else x ⟨l.val, Finset.mem_sdiff.mpr ⟨l.2, h⟩⟩)) ∈ mem (U \ W)
  mem_genInvContr : ∀ {S₁ S₂ R C : Finset L} (hRC : Disjoint R C)
    {f₁ : HNTensorS S Dom (S₁ ∪ C)} {body : HNTensorS S Dom (R ∪ C)}
    {f₂ : HNTensorS S Dom (R ∪ S₂)},
    f₁ ∈ mem (S₁ ∪ C) → body ∈ mem (R ∪ C) → f₂ ∈ mem (R ∪ S₂) →
    (fun x =>
      let G := gi.inv (tnToMatrixS hRC body)
      let x₁ := restrictLeg Finset.subset_union_left x
      let x₂ := restrictLeg Finset.subset_union_right x
      ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
        f₁ (mergeLeg x₁ c) * G c r * f₂ (mergeLeg r x₂)) ∈ mem (S₁ ∪ S₂)
  genInv_spec : ∀ {R C : Finset L} (hRC : Disjoint R C) {body : HNTensorS S Dom (R ∪ C)},
    body ∈ mem (R ∪ C) →
    tnToMatrixS hRC body * gi.inv (tnToMatrixS hRC body) * tnToMatrixS hRC body =
      tnToMatrixS hRC body

lemma evalExprS_mem_subalgebra {S E L : Type} [CommSemiring S] [DecidableEq L]
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {gi : SemiringGenInvOp S Dom} {inc : E → Finset L}
    {T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)}
    (𝒜 : ClosedGenInvSubalgebra gi inc T₁ T₂) :
    ∀ {U : Finset L} (e : TNExpr inc U), evalExprS gi T₁ T₂ e ∈ 𝒜.mem U
  | _, .factor e false => 𝒜.mem_T₁ e
  | _, .factor e true => 𝒜.mem_T₂ e
  | _, .one => 𝒜.mem_one
  | _, .cast h e => 𝒜.mem_cast h (evalExprS_mem_subalgebra 𝒜 e)
  | _, .mul e₁ e₂ => 𝒜.mem_mul (evalExprS_mem_subalgebra 𝒜 e₁) (evalExprS_mem_subalgebra 𝒜 e₂)
  | _, .sumOut W e => 𝒜.mem_sumOut W (evalExprS_mem_subalgebra 𝒜 e)
  | _, .genInvContr hRC _ _ _ e₁ body e₂ =>
      𝒜.mem_genInvContr hRC
        (evalExprS_mem_subalgebra 𝒜 e₁)
        (evalExprS_mem_subalgebra 𝒜 body)
        (evalExprS_mem_subalgebra 𝒜 e₂)

/-- **Theorem 3 (Part 2 — Commutative-Semiring Closed-Subalgebra Soundness of `GenInvTNEq`):**
Every `GenInvTNEq` derivation uses zero subtraction and is unconditionally sound over ANY
commutative semiring `S` on any closed regular subalgebra `𝒜`. -/
theorem GenInvTNEq.soundSemiring_subalgebra {S E L : Type} [CommSemiring S]
    [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    {gi : SemiringGenInvOp S Dom}
    {T₁ T₂ : ∀ e : E, HNTensorS S Dom (inc e)}
    (𝒜 : ClosedGenInvSubalgebra gi inc T₁ T₂)
    (hPrem : ∀ p ∈ Prem, evalSubTNS inc T₁ p.1 p.2 = evalSubTNS inc T₂ p.1 p.2)
    {U : Finset L} {e₁ e₂ : TNExpr inc U}
    (h : GenInvTNEq inc Prem e₁ e₂) :
    evalExprS gi T₁ T₂ e₁ = evalExprS gi T₁ T₂ e₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cast_congr _ _ ih => funext x; dsimp only [evalExprS]; rw [ih]
  | cast_rfl _ => funext x; rfl
  | cast_cast _ _ _ => funext x; dsimp only [evalExprS]; rw [castLeg_castLeg]
  | mul_congr _ _ ih₁ ih₂ => funext x; dsimp only [evalExprS]; rw [ih₁, ih₂]
  | sumOut_congr _ _ ih => funext x; dsimp only [evalExprS]; simp_rw [ih]
  | genInv_congr _ _ _ _ _ _ _ ih₁ ih₂ ih₃ =>
    funext x; dsimp only [evalExprS]; rw [ih₁, ih₂, ih₃]
  | mul_comm _ _ =>
    funext x; dsimp only [evalExprS]; rw [_root_.mul_comm]; congr 1
  | mul_assoc _ _ _ =>
    funext x; dsimp only [evalExprS]; rw [_root_.mul_assoc]; congr 1
  | mul_one _ =>
    funext x; dsimp only [evalExprS]; rw [_root_.mul_one]; congr 1
  | @sumOut_empty U e =>
    funext x; dsimp only [evalExprS]
    have hE : U ∩ (∅ : Finset L) = ∅ := Finset.inter_empty U
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hE).symm]
    have huniq : (Finset.univ : Finset (LegAssign Dom ∅)) = {emptyLegAssign} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext l; exact False.elim (Finset.notMem_empty l.val l.2)
    rw [huniq, Finset.sum_singleton]; apply congrArg (evalExprS gi T₁ T₂ e); funext l; simp [castLeg]
  | @sumOut_sumOut U W₁ W₂ e =>
    funext x; dsimp only [evalExprS]
    have hdisj : Disjoint ((U \ W₁) ∩ W₂) (U ∩ W₁) :=
      Finset.disjoint_left.mpr fun v hv1 hv2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv1).1).2 (Finset.mem_inter.mp hv2).2
    have hU : ((U \ W₁) ∩ W₂) ∪ (U ∩ W₁) = U ∩ (W₁ ∪ W₂) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (splitLeg hdisj),
      ← Equiv.sum_comp (equivLeg (Dom := Dom) hU).symm]
    apply Finset.sum_congr rfl; intro w _
    congr 1; funext l
    dsimp only [splitLeg, equivLeg, castLeg, restrictLeg]
    by_cases h1 : l.val ∈ W₁
    · have h12 : l.val ∈ W₁ ∪ W₂ := Finset.mem_union_left W₂ h1
      simp [h1, h12, restrictLeg, castLeg]
    · by_cases h2 : l.val ∈ W₂
      · have h12 : l.val ∈ W₁ ∪ W₂ := Finset.mem_union_right W₁ h2
        simp [h1, h2, h12, restrictLeg, castLeg]
      · have h12 : l.val ∉ W₁ ∪ W₂ := fun h => (Finset.mem_union.mp h).elim h1 h2
        simp [h1, h2, h12]
  | @sumOut_mul_pull_left S₁ S₂ W hdisj a b =>
    funext x; dsimp only [evalExprS]
    have hEq : (S₁ ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd hW (Finset.disjoint_left.mp hdisj h1)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    rw [Finset.mul_sum, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq).symm]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg₂ (· * ·)
    · apply congrArg (evalExprS gi T₁ T₂ a); funext l
      have hlNotW : l.val ∉ W := Finset.disjoint_left.mp hdisj l.2
      simp [restrictLeg, castLeg, hlNotW]
    · apply congrArg (evalExprS gi T₁ T₂ b); funext l
      dsimp only [restrictLeg, castLeg, equivLeg]
      by_cases hlW : l.val ∈ W <;> simp [hlW, castLeg]
  | sumOut_cast h _ _ => subst h; funext x; rfl
  | mul_cast_left h _ _ => subst h; funext x; rfl
  | mul_cast_right h _ _ => subst h; funext x; rfl
  | @premiseSwap A O hP hO =>
    rw [evalExprS_subExpr, evalExprS_subExpr]
    simpa using hPrem (A, O) hP
  | @genInv_self R C hRC body =>
    funext x; dsimp only [evalExprS]
    set M := tnToMatrixS hRC (evalExprS gi T₁ T₂ body)
    have hG : M * gi.inv M * M = M :=
      𝒜.genInv_spec hRC (evalExprS_mem_subalgebra 𝒜 body)
    have hentry := congrFun (congrFun hG (restrictLeg Finset.subset_union_left x))
      (restrictLeg Finset.subset_union_right x)
    have hrew : (M * gi.inv M * M)
        (restrictLeg Finset.subset_union_left x) (restrictLeg Finset.subset_union_right x) =
        ∑ c : LegAssign Dom C, ∑ r : LegAssign Dom R,
          evalExprS gi T₁ T₂ body (mergeLeg (restrictLeg Finset.subset_union_left x) c) *
            gi.inv M c r *
          evalExprS gi T₁ T₂ body (mergeLeg r (restrictLeg Finset.subset_union_right x)) := by
      simp only [Matrix.mul_apply, M, tnToMatrixS, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [← hrew, hentry]
    simp [M, tnToMatrixS, mergeLeg_restrictLeg]
  | @genInv_mul_left U S₁ S₂ R C hRC hS₁C hRS₂ h12 hUC hUS₂ u e₁ body e₂ =>
    funext x; dsimp only [evalExprS]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [← _root_.mul_assoc, ← _root_.mul_assoc]; congr 2
    have h1 : restrictLeg Finset.subset_union_left x =
        restrictLeg Finset.subset_union_left
          (castLeg (Finset.union_assoc U S₁ C)
            (mergeLeg (restrictLeg Finset.subset_union_left
              (castLeg (Finset.union_assoc U S₁ S₂).symm x)) c)) := by
      funext l; simp [restrictLeg, castLeg, mergeLeg, l.2]
    have h2 : mergeLeg (restrictLeg Finset.subset_union_left (restrictLeg Finset.subset_union_right x)) c =
        restrictLeg Finset.subset_union_right
          (castLeg (Finset.union_assoc U S₁ C)
            (mergeLeg (restrictLeg Finset.subset_union_left
              (castLeg (Finset.union_assoc U S₁ S₂).symm x)) c)) := by
      funext l; dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlS1 : l.val ∈ S₁
      · simp [hlS1]
      · have hlC : l.val ∈ C := (Finset.mem_union.mp l.2).resolve_left hlS1
        have hlNotU : l.val ∉ U := Finset.disjoint_right.mp hUC hlC
        simp [hlS1, hlNotU]
    rw [h1, h2]
  | @genInv_mul_right S₁ S₂ V R C hRC hS₁C hRS₂ h12 hRV hS₁V e₁ body e₂ v =>
    funext x; dsimp only [evalExprS]
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _
    rw [_root_.mul_assoc]; congr 1
    have h1 : mergeLeg r (restrictLeg Finset.subset_union_right (restrictLeg Finset.subset_union_left x)) =
        restrictLeg Finset.subset_union_left
          (castLeg (Finset.union_assoc R S₂ V).symm
            (mergeLeg r (restrictLeg Finset.subset_union_right
              (castLeg (Finset.union_assoc S₁ S₂ V) x)))) := by
      rfl
    have h2 : restrictLeg Finset.subset_union_right x =
        restrictLeg Finset.subset_union_right
          (castLeg (Finset.union_assoc R S₂ V).symm
            (mergeLeg r (restrictLeg Finset.subset_union_right
              (castLeg (Finset.union_assoc S₁ S₂ V) x)))) := by
      funext l; have hlNotR : l.val ∉ R := Finset.disjoint_right.mp hRV l.2
      simp [restrictLeg, castLeg, mergeLeg, hlNotR]
    rw [h1, h2]
  | @genInv_sumOut_left S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWC hWS₂ e₁ body e₂ =>
    funext x; dsimp only [evalExprS]
    have hEq1 : (S₁ ∪ S₂) ∩ W = S₁ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact ⟨h1, hW⟩
        · exact absurd h2 (Finset.disjoint_left.mp hWS₂ hW)
      · rintro ⟨h1, hW⟩; exact ⟨Or.inl h1, hW⟩
    have hEq2 : (S₁ ∪ C) ∩ W = S₁ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact ⟨h1, hW⟩
        · exact absurd h2 (Finset.disjoint_left.mp hWC hW)
      · rintro ⟨h1, hW⟩; exact ⟨Or.inl h1, hW⟩
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hEq1).symm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_mul, Finset.sum_mul, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq2).symm]
    apply Finset.sum_congr rfl; intro w _
    congr 2
    · apply congrArg (evalExprS gi T₁ T₂ e₁); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg, equivLeg]
      by_cases hlW : l.val ∈ W
      · have hlNotC : l.val ∉ C := Finset.disjoint_left.mp hWC hlW
        have hlS1 : l.val ∈ S₁ := (Finset.mem_union.mp l.2).resolve_right hlNotC
        simp [hlW, hlS1, castLeg]
      · by_cases hlS1 : l.val ∈ S₁
        · have hlS1W : l.val ∈ S₁ \ W := Finset.mem_sdiff.mpr ⟨hlS1, hlW⟩
          simp [hlW, hlS1, hlS1W]
        · have hlNotS1W : l.val ∉ S₁ \ W := fun h => hlS1 (Finset.mem_sdiff.mp h).1
          simp [hlW, hlS1, hlNotS1W]
    · funext l
      dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlR : l.val ∈ R
      · simp [hlR]
      · have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp l.2).resolve_left hlR
        have hlNotW : l.val ∉ W := Finset.disjoint_right.mp hWS₂ hlS2
        simp [hlR, hlNotW]
  | @genInv_sumOut_right S₁ S₂ R C hRC hS₁C hRS₂ h12 W hWR hWS₁ e₁ body e₂ =>
    funext x; dsimp only [evalExprS]
    have hEq1 : (S₁ ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd h1 (Finset.disjoint_left.mp hWS₁ hW)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    have hEq2 : (R ∪ S₂) ∩ W = S₂ ∩ W := by
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, hW⟩
        · exact absurd h1 (Finset.disjoint_left.mp hWR hW)
        · exact ⟨h2, hW⟩
      · rintro ⟨h2, hW⟩; exact ⟨Or.inr h2, hW⟩
    rw [← Equiv.sum_comp (equivLeg (Dom := Dom) hEq1).symm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum, ← Equiv.sum_comp (equivLeg (Dom := Dom) hEq2).symm]
    apply Finset.sum_congr rfl; intro w _
    apply congrArg₂ (· * ·)
    · apply congrArg (· * _); apply congrArg (evalExprS gi T₁ T₂ e₁); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg]
      by_cases hlS1 : l.val ∈ S₁
      · have hlNotW : l.val ∉ W := Finset.disjoint_right.mp hWS₁ hlS1
        simp [hlS1, hlNotW]
      · simp [hlS1]
    · apply congrArg (evalExprS gi T₁ T₂ e₂); funext l
      dsimp only [restrictLeg, castLeg, mergeLeg, equivLeg]
      by_cases hlW : l.val ∈ W
      · have hlNotR : l.val ∉ R := Finset.disjoint_left.mp hWR hlW
        simp [hlW, hlNotR, castLeg]
      · by_cases hlR : l.val ∈ R
        · simp [hlW, hlR]
        · have hlS2 : l.val ∈ S₂ := (Finset.mem_union.mp l.2).resolve_left hlR
          simp [hlW, hlR]

/-- Canonical Plemmons `{1}`-inverse operator over `BoolSR` for any finite leg domain `Dom`. -/
def plemmonsGenInvOp {L : Type} [DecidableEq L]
    (Dom : L → Type) [∀ l, Fintype (Dom l)] : SemiringGenInvOp BoolSR Dom where
  inv := fun M => plemmonsMaxGInv M

private lemma card_legAssign {L : Type} (Dom : L → Type) [∀ l, Fintype (Dom l)] (U : Finset L) :
    Fintype.card (LegAssign Dom U) = ∏ l ∈ U, Fintype.card (Dom l) := by
  unfold LegAssign
  rw [Fintype.card_pi]
  exact Finset.prod_coe_sort U (fun l => Fintype.card (Dom l))

lemma min_card_legAssign_le_two_of_prod_le_eight {L : Type} [Fintype L] [DecidableEq L]
    (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, Nonempty (Dom l)]
    (hProd : ∏ l : L, Fintype.card (Dom l) ≤ 8)
    {R C : Finset L} (hRC : Disjoint R C) :
    min (Fintype.card (LegAssign Dom R)) (Fintype.card (LegAssign Dom C)) ≤ 2 := by
  have hcardR : Fintype.card (LegAssign Dom R) = ∏ l ∈ R, Fintype.card (Dom l) := by
    convert card_legAssign Dom R
  have hcardC : Fintype.card (LegAssign Dom C) = ∏ l ∈ C, Fintype.card (Dom l) := by
    convert card_legAssign Dom C
  have hmul : Fintype.card (LegAssign Dom R) * Fintype.card (LegAssign Dom C) ≤ 8 := by
    rw [hcardR, hcardC, ← Finset.prod_union hRC]
    have hle : ∏ l ∈ R ∪ C, Fintype.card (Dom l) ≤
        ∏ l ∈ (Finset.univ : Finset L), Fintype.card (Dom l) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
        (fun l _ _ => Fintype.card_pos (α := Dom l))
    exact le_trans hle hProd
  by_contra hgt
  push Not at hgt
  have hR : 3 ≤ Fintype.card (LegAssign Dom R) := by omega
  have hC : 3 ≤ Fintype.card (LegAssign Dom C) := by omega
  have h9 : 9 ≤ Fintype.card (LegAssign Dom R) * Fintype.card (LegAssign Dom C) := by
    nlinarith
  omega

/-- **Headline Theorem 2A (Boolean Soundness of `GenInvTNEq` for `∏ d_l ≤ 8`):**
Whenever `∏ l : L, |Dom l| ≤ 8` (with nonempty finite leg domains), EVERY `GenInvTNEq` derivation
is unconditionally sound over the Boolean semiring `𝔹 = BoolSR`. -/
theorem GenInvTNEq.soundBoolean_prod_le_eight {E L : Type} [Fintype L]
    [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (hProd : ∏ l : L, Fintype.card (Dom l) ≤ 8)
    {T₁ T₂ : ∀ e : E, HNTensorS BoolSR Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTNS inc T₁ p.1 p.2 = evalSubTNS inc T₂ p.1 p.2)
    {U : Finset L} {e₁ e₂ : TNExpr inc U}
    (h : GenInvTNEq inc Prem e₁ e₂) :
    evalExprS (plemmonsGenInvOp Dom) T₁ T₂ e₁ = evalExprS (plemmonsGenInvOp Dom) T₁ T₂ e₂ := by
  let 𝒜 : ClosedGenInvSubalgebra (plemmonsGenInvOp Dom) inc T₁ T₂ :=
    { mem := fun _ => Set.univ
      mem_T₁ := fun _ => trivial
      mem_T₂ := fun _ => trivial
      mem_one := trivial
      mem_cast := fun {_ _} _ {_} _ => trivial
      mem_mul := fun {_ _ _ _} _ _ => trivial
      mem_sumOut := fun {_} _ {_} _ => trivial
      mem_genInvContr := fun {_ _ _ _} _ {_ _ _} _ _ _ => trivial
      genInv_spec := fun {_ _} hRC {_} _ => by
        have hmin := min_card_legAssign_le_two_of_prod_le_eight Dom hProd hRC
        exact (plemmons_criterion _).mp (exists_boolSR_genInv_of_card_le_two hmin _) }
  exact GenInvTNEq.soundSemiring_subalgebra 𝒜 hPrem h

/-- **Headline Theorem 2B (Boolean Full-Contraction Entailment from `GenInvTNEq` at `∏ d_l ≤ 8`):** -/
theorem GenInvTNEq.evalFullTNS_eq_boolean_prod_le_eight {E L : Type} [Fintype E] [Fintype L]
    [DecidableEq E] [DecidableEq L]
    {inc : E → Finset L} {Prem : Finset (Finset E × Finset L)}
    (h : GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true))
    {Dom : L → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (hProd : ∏ l : L, Fintype.card (Dom l) ≤ 8)
    {T₁ T₂ : ∀ e : E, HNTensorS BoolSR Dom (inc e)}
    (hPrem : ∀ p ∈ Prem, evalSubTNS inc T₁ p.1 p.2 = evalSubTNS inc T₂ p.1 p.2) :
    evalFullTNS inc T₁ ∅ = evalFullTNS inc T₂ ∅ := by
  have hs := GenInvTNEq.soundBoolean_prod_le_eight hProd hPrem h
  rw [evalExprS_fullExpr, evalExprS_fullExpr] at hs
  simpa using hs

end SemiringAndBooleanSoundness

/-! ## Part 3: Fixed-Dimension Zero-Subtraction `{1}`-Inverse Trace Proof -/

section ZeroSubTraceProof

section SemiringZeroSub

variable {S n : Type*} [CommSemiring S] [Fintype n] [DecidableEq n]

lemma squareZeroPair_pow_left {X Y : Matrix n n S}
    (hX2 : X * X = Y * X) (hY2 : Y * Y = X * Y) :
    ∀ k : ℕ, 1 ≤ k → X ^ (k + 1) = Y ^ k * X := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction j with
  | zero =>
    simpa [pow_two, pow_one] using hX2
  | succ j ih =>
    have hpow : X ^ (j + 1 + 1 + 1) = X * X ^ (j + 1 + 1) := pow_succ' X _
    rw [hpow, ih, ← Matrix.mul_assoc]
    have hXYpow : X * Y ^ (j + 1) = Y ^ (j + 2) := by
      rw [pow_succ', ← Matrix.mul_assoc, ← hY2, ← pow_two, ← pow_add]
      congr 1; omega
    rw [hXYpow]

lemma squareZeroPair_pow_right {X Y : Matrix n n S}
    (hX2 : X * X = Y * X) (hY2 : Y * Y = X * Y) :
    ∀ k : ℕ, 1 ≤ k → Y ^ (k + 1) = X ^ k * Y :=
  squareZeroPair_pow_left hY2 hX2

lemma squareZeroPair_two_mul_pow_left {X Y : Matrix n n S}
    (hX2 : X * X = Y * X) (hY2 : Y * Y = X * Y)
    {m : ℕ} (hm : 1 ≤ m) :
    X ^ (2 * m) = Y ^ m * X ^ m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hsplit : 2 * (j + 1) = (j + 2) + j := by omega
  rw [hsplit, pow_add, squareZeroPair_pow_left hX2 hY2 (j + 1) (by omega), Matrix.mul_assoc]
  have hXj : X * X ^ j = X ^ (j + 1) := (pow_succ' X j).symm
  rw [hXj]

lemma squareZeroPair_mul_pow {X Y : Matrix n n S}
    (hY2 : Y * Y = X * Y) {m : ℕ} (hm : 1 ≤ m) :
    X * Y ^ m = Y ^ (m + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [pow_succ', ← Matrix.mul_assoc, ← hY2, ← pow_two, ← pow_add]
  congr 1; omega

/-- One step of the zero-subtraction `{1}`-inverse trace chain over any `CommSemiring`:
`Tr(X^{k+1} * G_k) = Tr(X^{k+2} * G_{k+1})` from `X^k G_k X^k = X^k` and
`X^{k+1} G_{k+1} X^{k+1} = X^{k+1}` (using only cyclic trace, zero subtraction). -/
lemma trace_eq_pow_ginv_step (X G_k G_next : Matrix n n S) (k : ℕ)
    (hGk : X ^ k * G_k * X ^ k = X ^ k)
    (hGnext : X ^ (k + 1) * G_next * X ^ (k + 1) = X ^ (k + 1)) :
    Matrix.trace (X ^ (k + 1) * G_k) = Matrix.trace (X ^ (k + 2) * G_next) := by
  calc
    Matrix.trace (X ^ (k + 1) * G_k)
        = Matrix.trace ((X ^ (k + 1) * G_next * X ^ (k + 1)) * G_k) := by rw [hGnext]
    _ = Matrix.trace ((X ^ (k + 1) * G_next) * (X ^ (k + 1) * G_k)) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((X ^ (k + 1) * G_k) * (X ^ (k + 1) * G_next)) :=
        Matrix.trace_mul_comm _ _
    _ = Matrix.trace (X * (X ^ k * G_k * X ^ k) * X * G_next) := by
        congr 1
        have h1 : X ^ (k + 1) = X * X ^ k := pow_succ' X k
        have h2 : X ^ (k + 1) = X ^ k * X := pow_succ X k
        calc
          (X ^ (k + 1) * G_k) * (X ^ (k + 1) * G_next)
              = ((X * X ^ k) * G_k) * ((X ^ k * X) * G_next) := by
                rw [show X ^ (k + 1) * G_k = (X * X ^ k) * G_k by rw [h1]]
                rw [show X ^ (k + 1) * G_next = (X ^ k * X) * G_next by rw [h2]]
          _ = X * (X ^ k * G_k * X ^ k) * X * G_next := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (X * X ^ k * X * G_next) := by rw [hGk]
    _ = Matrix.trace (X ^ (k + 2) * G_next) := by
        congr 1
        have h1 : X ^ (k + 2) = X * X ^ k * X := by
          rw [pow_succ, pow_succ']
        rw [h1]

/-- Full zero-subtraction `{1}`-inverse trace chain over any `CommSemiring`:
`Tr(X) = Tr(X^{m+1} * G_m)` from `{1}`-inverses `X^k * G k * X^k = X^k` (`1 ≤ k ≤ m`). -/
theorem trace_eq_pow_ginv_chain (X : Matrix n n S) (G : ℕ → Matrix n n S)
    {m : ℕ} (hm : 1 ≤ m)
    (hG : ∀ k, 1 ≤ k → k ≤ m → X ^ k * G k * X ^ k = X ^ k) :
    Matrix.trace X = Matrix.trace (X ^ (m + 1) * G m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    have h1 : X * G 1 * X = X := by simpa [pow_one] using hG 1 le_rfl le_rfl
    calc
      Matrix.trace X = Matrix.trace ((X * G 1) * X) := by rw [h1]
      _ = Matrix.trace (X * (X * G 1)) := Matrix.trace_mul_comm (X * G 1) X
      _ = Matrix.trace (X ^ 2 * G 1) := by rw [← Matrix.mul_assoc, pow_two]
  | succ d ih =>
    have hprev := ih (by omega) (fun k hk1 hkm => hG k hk1 (by omega))
    rw [hprev]
    exact trace_eq_pow_ginv_step X (G (d + 1)) (G (d + 2)) (d + 1)
      (hG (d + 1) (by omega) (by omega))
      (hG (d + 2) (by omega) le_rfl)

/-- Zero-subtraction commutation of the spectral idempotent `E = Y^m * H = H * Y^m` with `Y`. -/
lemma commuting_ginv_idemp_comm_base (Y H : Matrix n n S) (m : ℕ)
    (hH : Y ^ m * H * Y ^ m = Y ^ m)
    (hHcomm : Y ^ m * H = H * Y ^ m) :
    (Y ^ m * H) * Y = Y * (Y ^ m * H) := by
  set E := Y ^ m * H
  have hE_eq : E = H * Y ^ m := hHcomm
  have hEYm : E * Y ^ m = Y ^ m := hH
  have hYmE : Y ^ m * E = Y ^ m := by rw [hE_eq, ← Matrix.mul_assoc, hH]
  have hpow : Y * Y ^ m = Y ^ m * Y := (Commute.pow_self Y m).symm.eq
  have h1 : E * Y * E = Y * E := by
    calc
      E * Y * E = E * Y * (Y ^ m * H) := rfl
      _ = E * (Y * Y ^ m) * H := by simp only [Matrix.mul_assoc]
      _ = E * (Y ^ m * Y) * H := by rw [hpow]
      _ = (E * Y ^ m) * Y * H := by simp only [Matrix.mul_assoc]
      _ = Y ^ m * Y * H := by rw [hEYm]
      _ = (Y * Y ^ m) * H := by rw [← hpow]
      _ = Y * (Y ^ m * H) := by simp only [Matrix.mul_assoc]
  have h2 : E * Y * E = E * Y := by
    calc
      E * Y * E = (H * Y ^ m) * Y * E := by rw [hE_eq]
      _ = H * (Y ^ m * Y) * E := by simp only [Matrix.mul_assoc]
      _ = H * (Y * Y ^ m) * E := by rw [← hpow]
      _ = H * Y * (Y ^ m * E) := by simp only [Matrix.mul_assoc]
      _ = H * Y * Y ^ m := by rw [hYmE]
      _ = H * (Y ^ m * Y) := by rw [Matrix.mul_assoc, hpow]
      _ = (H * Y ^ m) * Y := by simp only [Matrix.mul_assoc]
      _ = E * Y := by rw [← hE_eq]
  exact h2.symm.trans h1

/-- **Pure Semiring Zero-Subtraction `{1}`-Inverse Trace Theorem:**
Over ANY `CommSemiring S` (no additive inverses!), if `X² = Y X` and `Y² = X Y`, and there exist
`{1}`-inverses `G 1..m` of `X^1..X^m` and `H 1..m` of `Y^1..Y^m` with commuting `{1}`-inverses at
depth `m ≥ 1`, then `Matrix.trace X = Matrix.trace Y`. -/
theorem semiring_squareZeroPair_trace_eq_of_genInv_chain
    {X Y : Matrix n n S} (hX2 : X * X = Y * X) (hY2 : Y * Y = X * Y)
    {m : ℕ} (hm : 1 ≤ m)
    (G H : ℕ → Matrix n n S)
    (hG : ∀ k, 1 ≤ k → k ≤ m → X ^ k * G k * X ^ k = X ^ k)
    (hH : ∀ k, 1 ≤ k → k ≤ m → Y ^ k * H k * Y ^ k = Y ^ k)
    (hGX_comm : X ^ m * G m = G m * X ^ m)
    (hHY_comm : Y ^ m * H m = H m * Y ^ m) :
    Matrix.trace X = Matrix.trace Y := by
  have htrX : Matrix.trace X = Matrix.trace (X ^ (m + 1) * G m) :=
    trace_eq_pow_ginv_chain X G hm hG
  have htrY : Matrix.trace Y = Matrix.trace (Y ^ (m + 1) * H m) :=
    trace_eq_pow_ginv_chain Y H hm hH
  let EX := X ^ m * G m
  let EY := Y ^ m * H m
  have hGm : X ^ m * G m * X ^ m = X ^ m := hG m hm le_rfl
  have hHm : Y ^ m * H m * Y ^ m = Y ^ m := hH m hm le_rfl
  have hEY_Ym : EY * Y ^ m = Y ^ m := hHm
  have hEX_Xm : EX * X ^ m = X ^ m := hGm
  have hX2m_G2 : X ^ (2 * m) * (G m * G m) = EX := by
    have h2m : X ^ (2 * m) = X ^ m * X ^ m := by rw [two_mul, pow_add]
    calc
      X ^ (2 * m) * (G m * G m) = (X ^ m * X ^ m) * (G m * G m) := by rw [h2m]
      _ = X ^ m * (X ^ m * G m) * G m := by simp only [Matrix.mul_assoc]
      _ = X ^ m * (G m * X ^ m) * G m := by rw [hGX_comm]
      _ = (X ^ m * G m * X ^ m) * G m := by simp only [Matrix.mul_assoc]
      _ = EX := by rw [hGm]
  have hY2m_H2 : Y ^ (2 * m) * (H m * H m) = EY := by
    have h2m : Y ^ (2 * m) = Y ^ m * Y ^ m := by rw [two_mul, pow_add]
    calc
      Y ^ (2 * m) * (H m * H m) = (Y ^ m * Y ^ m) * (H m * H m) := by rw [h2m]
      _ = Y ^ m * (Y ^ m * H m) * H m := by simp only [Matrix.mul_assoc]
      _ = Y ^ m * (H m * Y ^ m) * H m := by rw [hHY_comm]
      _ = (Y ^ m * H m * Y ^ m) * H m := by simp only [Matrix.mul_assoc]
      _ = EY := by rw [hHm]
  have hEY_EX : EY * EX = EX := by
    have hEY_X2m : EY * X ^ (2 * m) = X ^ (2 * m) := by
      rw [squareZeroPair_two_mul_pow_left hX2 hY2 hm, ← Matrix.mul_assoc, hEY_Ym]
    calc
      EY * EX = EY * (X ^ (2 * m) * (G m * G m)) := by rw [hX2m_G2]
      _ = (EY * X ^ (2 * m)) * (G m * G m) := (Matrix.mul_assoc EY _ _).symm
      _ = X ^ (2 * m) * (G m * G m) := by rw [hEY_X2m]
      _ = EX := hX2m_G2
  have hEX_EY : EX * EY = EY := by
    have hEX_Y2m : EX * Y ^ (2 * m) = Y ^ (2 * m) := by
      rw [squareZeroPair_two_mul_pow_left hY2 hX2 hm, ← Matrix.mul_assoc, hEX_Xm]
    calc
      EX * EY = EX * (Y ^ (2 * m) * (H m * H m)) := by rw [hY2m_H2]
      _ = (EX * Y ^ (2 * m)) * (H m * H m) := (Matrix.mul_assoc EX _ _).symm
      _ = Y ^ (2 * m) * (H m * H m) := by rw [hEX_Y2m]
      _ = EY := hY2m_H2
  have hEX_comm_X : EX * X = X * EX := commuting_ginv_idemp_comm_base X (G m) m hGm hGX_comm
  have hEY_comm_Y : EY * Y = Y * EY := commuting_ginv_idemp_comm_base Y (H m) m hHm hHY_comm
  have hEX_X_EY : EX * X * EY = EY * Y := by
    calc
      EX * X * EY = EX * X * (Y ^ m * H m) := rfl
      _ = EX * (X * Y ^ m) * H m := by simp only [Matrix.mul_assoc]
      _ = EX * Y ^ (m + 1) * H m := by rw [squareZeroPair_mul_pow hY2 hm]
      _ = EX * (Y * Y ^ m) * H m := by rw [pow_succ']
      _ = EX * (Y * (Y ^ m * H m)) := by simp only [Matrix.mul_assoc]
      _ = EX * (EY * Y) := by rw [← hEY_comm_Y]
      _ = (EX * EY) * Y := (Matrix.mul_assoc EX EY Y).symm
      _ = EY * Y := by rw [hEX_EY]
  calc
    Matrix.trace X = Matrix.trace (X ^ (m + 1) * G m) := htrX
    _ = Matrix.trace (X * EX) := by
        congr 1; rw [pow_succ', Matrix.mul_assoc]
    _ = Matrix.trace (EX * X) := by rw [hEX_comm_X]
    _ = Matrix.trace ((EY * EX) * X) := by rw [hEY_EX]
    _ = Matrix.trace (EY * (EX * X)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((EX * X) * EY) := Matrix.trace_mul_comm EY (EX * X)
    _ = Matrix.trace (EY * Y) := by rw [hEX_X_EY]
    _ = Matrix.trace (Y * EY) := by rw [hEY_comm_Y]
    _ = Matrix.trace (Y ^ (m + 1) * H m) := by
        congr 1; rw [pow_succ', Matrix.mul_assoc]
    _ = Matrix.trace Y := htrY.symm

/-- **Pure semiring universal group-inverse construction from ANY `{1}`-inverse of `A³`:**
Whenever `A = A² * U` and `A = V * A²` over any `CommSemiring S`, for EVERY `{1}`-inverse `K` of
`A ^ 3`, the product `G := A * K * A` is a commuting `{1}`-inverse (`A * G * A = A` and
`A * G = G * A`). -/
theorem groupInv_of_any_cube_genInv {A U V K : Matrix n n S}
    (hAU : A = A ^ 2 * U) (hVA : A = V * A ^ 2)
    (hK : A ^ 3 * K * A ^ 3 = A ^ 3) :
    A * (A * K * A) * A = A ∧ A * (A * K * A) = (A * K * A) * A := by
  have hA3_l : A * A ^ 2 = A ^ 3 := (pow_succ' A 2).symm
  have hA3_r : A ^ 2 * A = A ^ 3 := (pow_succ A 2).symm
  have hA2U : A ^ 2 = A ^ 3 * U := by
    calc A ^ 2 = A * A := pow_two A
      _ = A * (A ^ 2 * U) := by conv_lhs => arg 2; rw [hAU]
      _ = (A * A ^ 2) * U := (Matrix.mul_assoc A (A ^ 2) U).symm
      _ = A ^ 3 * U := by rw [hA3_l]
  have hVA2 : A ^ 2 = V * A ^ 3 := by
    calc A ^ 2 = A * A := pow_two A
      _ = (V * A ^ 2) * A := by conv_lhs => arg 1; rw [hVA]
      _ = V * (A ^ 2 * A) := Matrix.mul_assoc V (A ^ 2) A
      _ = V * A ^ 3 := by rw [hA3_r]
  have hAU2 : A = A ^ 3 * (U * U) := by
    calc A = A ^ 2 * U := hAU
      _ = (A ^ 3 * U) * U := by rw [hA2U]
      _ = A ^ 3 * (U * U) := Matrix.mul_assoc _ _ _
  have hV2A : A = (V * V) * A ^ 3 := by
    calc A = V * A ^ 2 := hVA
      _ = V * (V * A ^ 3) := by rw [hVA2]
      _ = (V * V) * A ^ 3 := (Matrix.mul_assoc _ _ _).symm
  have hAUV : V * A = A * U := by
    calc V * A = V * (A ^ 2 * U) := by conv_lhs => arg 2; rw [hAU]
      _ = (V * A ^ 2) * U := (Matrix.mul_assoc _ _ _).symm
      _ = A * U := by rw [← hVA]
  have hAG : A * (A * K * A) = A * U := by
    calc A * (A * K * A) = A ^ 2 * K * A := by simp only [pow_two, Matrix.mul_assoc]
      _ = (V * A ^ 3) * K * (A ^ 3 * (U * U)) := by
          conv_lhs => rw [hVA2]; arg 2; rw [hAU2]
      _ = V * (A ^ 3 * K * A ^ 3) * (U * U) := by simp only [Matrix.mul_assoc]
      _ = V * A ^ 3 * (U * U) := by rw [hK]
      _ = A ^ 2 * (U * U) := by rw [← hVA2]
      _ = (A ^ 2 * U) * U := (Matrix.mul_assoc _ _ _).symm
      _ = A * U := by rw [← hAU]
  have hGA : (A * K * A) * A = V * A := by
    calc (A * K * A) * A = A * K * A ^ 2 := by simp only [pow_two, Matrix.mul_assoc]
      _ = ((V * V) * A ^ 3) * K * (A ^ 3 * U) := by
          conv_lhs => rw [hA2U]; arg 1; arg 1; rw [hV2A]
      _ = (V * V) * (A ^ 3 * K * A ^ 3) * U := by simp only [Matrix.mul_assoc]
      _ = (V * V) * A ^ 3 * U := by rw [hK]
      _ = (V * V) * A ^ 2 := by rw [Matrix.mul_assoc, ← hA2U]
      _ = V * (V * A ^ 2) := Matrix.mul_assoc _ _ _
      _ = V * A := by rw [← hVA]
  have hcomm : A * (A * K * A) = (A * K * A) * A := by rw [hAG, hGA, hAUV]
  have hginv : A * (A * K * A) * A = A := by
    calc A * (A * K * A) * A = (V * A) * A := by rw [hcomm, hGA]
      _ = V * A ^ 2 := by rw [Matrix.mul_assoc, pow_two]
      _ = A := hVA.symm
  exact ⟨hginv, hcomm⟩

end SemiringZeroSub

section FieldGroupInverse

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]

private lemma range_pow_antitone (f : (n → K) →ₗ[K] (n → K)) (k : ℕ) :
    LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
  rintro y ⟨v, rfl⟩
  refine ⟨f v, ?_⟩
  rw [pow_succ, mul_apply_eq_comp]

private lemma range_pow_stabilize_ge (f : (n → K) →ₗ[K] (n → K)) {k : ℕ}
    (h : LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k)) :
    ∀ t : ℕ, LinearMap.range (f ^ (k + t)) = LinearMap.range (f ^ k) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hmap : LinearMap.range (f ^ (k + (t + 1))) = (LinearMap.range (f ^ (k + t))).map f := by
      have heq : k + (t + 1) = (k + t) + 1 := by omega
      rw [heq, pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
    rw [hmap, ih, ← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← pow_succ', h]

private lemma range_pow_stabilize_at_card (f : (n → K) →ₗ[K] (n → K)) :
    LinearMap.range (f ^ (Fintype.card n + 1)) = LinearMap.range (f ^ (Fintype.card n)) := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card n, LinearMap.range (f ^ (k + 1)) < LinearMap.range (f ^ k) := by
    intro k hk
    refine lt_of_le_of_ne (range_pow_antitone f k) ?_
    intro heq
    have h1 := range_pow_stabilize_ge f heq (Fintype.card n - k)
    have h2 := range_pow_stabilize_ge f heq (Fintype.card n + 1 - k)
    have e1 : k + (Fintype.card n - k) = Fintype.card n := by omega
    have e2 : k + (Fintype.card n + 1 - k) = Fintype.card n + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    exact hne (h2.trans h1.symm)
  have hdrop : ∀ k ≤ Fintype.card n + 1,
      Module.finrank K (LinearMap.range (f ^ k)) + k ≤ Fintype.card n := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : Module.finrank K (LinearMap.range (f ^ 0)) ≤ Module.finrank K (n → K) :=
        Submodule.finrank_le _
      rw [Module.finrank_pi] at h0
      simpa using h0
    | succ k ih =>
      intro hk
      have hlt : Module.finrank K (LinearMap.range (f ^ (k + 1))) <
          Module.finrank K (LinearMap.range (f ^ k)) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      have hprev := ih (by omega)
      omega
  have hcontra := hdrop (Fintype.card n + 1) le_rfl
  omega

/-- **Finite-dimensional Fitting/group-inverse theorem over EVERY field `K`:**
For any `X : Matrix n n K`, the stabilized power `A := X ^ (Fintype.card n)` admits a group
inverse `G : Matrix n n K` satisfying `A * G * A = A`, `A * G = G * A`, and `G * A * G = G`. -/
theorem exists_group_inverse_pow_card (X : Matrix n n K) :
    ∃ G : Matrix n n K,
      X ^ (Fintype.card n) * G * X ^ (Fintype.card n) = X ^ (Fintype.card n) ∧
      X ^ (Fintype.card n) * G = G * X ^ (Fintype.card n) ∧
      G * X ^ (Fintype.card n) * G = G := by
  let f : (n → K) →ₗ[K] (n → K) := Matrix.toLin' X
  let d : ℕ := Fintype.card n
  have hstab := range_pow_stabilize_at_card f
  have hrange2 : LinearMap.range ((f ^ d) * (f ^ d)) = LinearMap.range (f ^ d) := by
    rw [← pow_add]
    exact range_pow_stabilize_ge f hstab d
  set g : (n → K) →ₗ[K] (n → K) := f ^ d
  have hker_le : LinearMap.ker g ≤ LinearMap.ker (g * g) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [mul_apply_eq_comp, hv, map_zero]
  have hker_eq : LinearMap.ker (g * g) = LinearMap.ker g := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker g
    have hrn2 := LinearMap.finrank_range_add_finrank_ker (g * g)
    rw [hrange2] at hrn2
    have hfr : Module.finrank K (LinearMap.ker (g * g)) = Module.finrank K (LinearMap.ker g) := by
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hker_le hfr.symm).symm
  have hCompl : IsCompl (LinearMap.ker g) (LinearMap.range g) := by
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      rintro v ⟨hvk, ⟨u, rfl⟩⟩
      have hu : u ∈ LinearMap.ker (g * g) := by
        rw [LinearMap.mem_ker, mul_apply_eq_comp]
        exact LinearMap.mem_ker.mp hvk
      rw [hker_eq] at hu
      exact LinearMap.mem_ker.mp hu
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hgv : g v ∈ LinearMap.range (g * g) := by
        rw [hrange2]; exact ⟨v, rfl⟩
      rcases hgv with ⟨u, hu⟩
      have hk : v - g u ∈ LinearMap.ker g := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hu.symm
      have hr : g u ∈ LinearMap.range g := ⟨u, rfl⟩
      have hsum : v = (v - g u) + g u := by abel
      rw [hsum]
      exact Submodule.add_mem_sup hk hr
  let gR : LinearMap.range g →ₗ[K] LinearMap.range g :=
    g.rangeRestrict.comp (LinearMap.range g).subtype
  have hinj : Function.Injective gR := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hgx : g x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hmem : x.val ∈ LinearMap.ker g ⊓ LinearMap.range g := ⟨LinearMap.mem_ker.mpr hgx, x.property⟩
    rw [hCompl.inf_eq_bot] at hmem
    exact Subtype.ext ((Submodule.mem_bot K).mp hmem)
  have hsurj : Function.Surjective gR := by
    rintro ⟨y, hy⟩
    have hy2 : y ∈ LinearMap.range (g * g) := by rw [hrange2]; exact hy
    rcases hy2 with ⟨u, rfl⟩
    refine ⟨⟨g u, ⟨u, rfl⟩⟩, Subtype.ext rfl⟩
  let e : LinearMap.range g ≃ₗ[K] LinearMap.range g := LinearEquiv.ofBijective gR ⟨hinj, hsurj⟩
  let proj : (n → K) →ₗ[K] LinearMap.range g :=
    Submodule.projectionOnto (LinearMap.range g) (LinearMap.ker g) hCompl.symm
  let h : (n → K) →ₗ[K] (n → K) := (LinearMap.range g).subtype.comp (e.symm.toLinearMap.comp proj)
  let G : Matrix n n K := Matrix.toLin'.symm h
  have hg_lin : Matrix.toLin' (X ^ Fintype.card n) = g := by
    have hpow_lin : ∀ k : ℕ, Matrix.toLin' (X ^ k) = (Matrix.toLin' X) ^ k := by
      intro k
      induction k with
      | zero => simp [Matrix.toLin'_one, Module.End.one_eq_id]
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih, Module.End.mul_eq_comp]
    exact hpow_lin (Fintype.card n)
  have hG_lin : Matrix.toLin' G = h := Matrix.toLin'.apply_symm_apply h
  have hgh : g * h = h * g := by
    apply LinearMap.ext; intro v
    have hv : v ∈ LinearMap.ker g ⊔ LinearMap.range g := by
      rw [hCompl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨k, hk, r, hr, rfl⟩
    have hpk : proj k = 0 := Submodule.projectionOnto_apply_right hCompl.symm ⟨k, hk⟩
    have hpr : proj r = ⟨r, hr⟩ := Submodule.projectionOnto_apply_left hCompl.symm ⟨r, hr⟩
    have hhk : h k = 0 := by simp [h, hpk]
    have hhr : g (h r) = r := by
      have : h r = (e.symm ⟨r, hr⟩).val := by simp [h, hpr]
      rw [this]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
    have hgk : g k = 0 := LinearMap.mem_ker.mp hk
    have hgr_eq : g r = (e ⟨r, hr⟩).val := rfl
    have hgr_mem : g r ∈ LinearMap.range g := ⟨r, rfl⟩
    have hpgr : proj (g r) = e ⟨r, hr⟩ := by
      have h1 := Submodule.projectionOnto_apply_left hCompl.symm ⟨g r, hgr_mem⟩
      exact h1.trans (Subtype.ext hgr_eq)
    have hhgr : h (g r) = r := by
      have : h (g r) = (e.symm (e ⟨r, hr⟩)).val := by simp [h, hpgr]
      rw [this, e.symm_apply_apply]
    simp only [mul_apply_eq_comp, map_add, hhk, hgk, map_zero, zero_add, hhr, hhgr]
  have hghg : g * h * g = g := by
    apply LinearMap.ext; intro v
    have hpgv : proj (g v) = ⟨g v, ⟨v, rfl⟩⟩ :=
      Submodule.projectionOnto_apply_left hCompl.symm ⟨g v, ⟨v, rfl⟩⟩
    have hh : h (g v) = (e.symm ⟨g v, ⟨v, rfl⟩⟩).val := by simp [h, hpgv]
    simp only [mul_apply_eq_comp, hh]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨g v, ⟨v, rfl⟩⟩)
  have hhgh : h * g * h = h := by
    apply LinearMap.ext; intro v
    have hv : v ∈ LinearMap.ker g ⊔ LinearMap.range g := by
      rw [hCompl.sup_eq_top]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hv with ⟨k, hk, r, hr, rfl⟩
    have hpk : proj k = 0 := Submodule.projectionOnto_apply_right hCompl.symm ⟨k, hk⟩
    have hpr : proj r = ⟨r, hr⟩ := Submodule.projectionOnto_apply_left hCompl.symm ⟨r, hr⟩
    have hhk : h k = 0 := by simp [h, hpk]
    have hhr : g (h r) = r := by
      have : h r = (e.symm ⟨r, hr⟩).val := by simp [h, hpr]
      rw [this]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
    simp only [mul_apply_eq_comp, map_add, hhk, map_zero, zero_add, hhr]
  refine ⟨G, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, ← Module.End.mul_eq_comp, hg_lin, hG_lin]
    exact hghg
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, ← Module.End.mul_eq_comp, hg_lin, hG_lin]
    exact hgh
  · apply Matrix.toLin'.injective
    simp only [Matrix.toLin'_mul, ← Module.End.mul_eq_comp, hg_lin, hG_lin]
    exact hhgh

/-- **Headline Theorem 3A (Fixed-Dimension Zero-Subtraction `{1}`-Inverse Trace Proof via ANY `GenInvChoice`):**
Over EVERY `[Field K]` and EVERY finite dimension `d = Fintype.card n`, given ANY arbitrary
`{1}`-inverse oracle `gi : GenInvChoice K`, `X² = Y X ∧ Y² = X Y → Matrix.trace X = Matrix.trace Y`
follows directly from `semiring_squareZeroPair_trace_eq_of_genInv_chain` using ONLY `gi.inv`
on `X^1..X^d, Y^1..Y^d, X^(3*d), Y^(3*d)` (ZERO subtraction in the trace derivation!). -/
theorem field_squareZeroPair_trace_eq_of_genInvChoice
    (gi : GenInvChoice K) {X Y : Matrix n n K}
    (hX2 : X * X = Y * X) (hY2 : Y * Y = X * Y) :
    Matrix.trace X = Matrix.trace Y := by
  by_cases hd : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp hd
    simp [Matrix.trace]
  · have hm : 1 ≤ Fintype.card n := Nat.pos_of_ne_zero hd
    set d := Fintype.card n
    -- At `m = d`, `X^d` and `Y^d` admit group inverses, so `A = A^2 * U = V * A^2`.
    rcases exists_group_inverse_pow_card X with ⟨G₀, hG₀_inv, hG₀_comm, _⟩
    rcases exists_group_inverse_pow_card Y with ⟨H₀, hH₀_inv, hH₀_comm, _⟩
    have hX_AU : X ^ d = (X ^ d) ^ 2 * G₀ := by
      rw [pow_two, Matrix.mul_assoc, hG₀_comm, ← Matrix.mul_assoc, hG₀_inv]
    have hX_VA : X ^ d = G₀ * (X ^ d) ^ 2 := by
      rw [pow_two, ← Matrix.mul_assoc, ← hG₀_comm, hG₀_inv]
    have hY_AU : Y ^ d = (Y ^ d) ^ 2 * H₀ := by
      rw [pow_two, Matrix.mul_assoc, hH₀_comm, ← Matrix.mul_assoc, hH₀_inv]
    have hY_VA : Y ^ d = H₀ * (Y ^ d) ^ 2 := by
      rw [pow_two, ← Matrix.mul_assoc, ← hH₀_comm, hH₀_inv]
    -- Build the commuting `{1}`-inverse at depth `d` purely from `gi.inv ((X^d)^3)` and `gi.inv ((Y^d)^3)`!
    let Gd : Matrix n n K := X ^ d * gi.inv ((X ^ d) ^ 3) * X ^ d
    let Hd : Matrix n n K := Y ^ d * gi.inv ((Y ^ d) ^ 3) * Y ^ d
    have hGd := groupInv_of_any_cube_genInv hX_AU hX_VA (gi.spec ((X ^ d) ^ 3))
    have hHd := groupInv_of_any_cube_genInv hY_AU hY_VA (gi.spec ((Y ^ d) ^ 3))
    let G : ℕ → Matrix n n K := fun k => if k = d then Gd else gi.inv (X ^ k)
    let H : ℕ → Matrix n n K := fun k => if k = d then Hd else gi.inv (Y ^ k)
    refine semiring_squareZeroPair_trace_eq_of_genInv_chain hX2 hY2 hm G H ?_ ?_ ?_ ?_
    · intro k _ _
      by_cases hk : k = d
      · subst hk; simpa [G] using hGd.1
      · simp [G, hk, gi.spec]
    · intro k _ _
      by_cases hk : k = d
      · subst hk; simpa [H] using hHd.1
      · simp [H, hk, gi.spec]
    · simpa [G] using hGd.2
    · simpa [H] using hHd.2

/-- **Headline Theorem 3B (Universal Zero-Subtraction `{1}`-Inverse Square-Zero Trace Theorem):**
Over EVERY `[Field K]` (any characteristic) and EVERY finite dimension `n`,
`X * X = Y * X → Y * Y = X * Y → Matrix.trace X = Matrix.trace Y`. -/
theorem field_squareZeroPair_trace_eq_zeroSub {X Y : Matrix n n K}
    (hX2 : X * X = Y * X) (hY2 : Y * Y = X * Y) :
    Matrix.trace X = Matrix.trace Y :=
  field_squareZeroPair_trace_eq_of_genInvChoice (GenInvChoice.canonical K) hX2 hY2

end FieldGroupInverse

end ZeroSubTraceProof

/-! ## Part 4: Explicit `4 × 4` (Depth-1) and `5 × 5` (Depth-2) Boolean Obstructions -/

section BooleanObstructions

/-- Explicit `4 × 4` Boolean depth-1 obstruction `X₄`. -/
def X4 : Matrix (Fin 4) (Fin 4) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1 | 1, 2 => 1
    | 2, 1 => 1 | 2, 3 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1
    | _, _ => 0

/-- Explicit `4 × 4` Boolean depth-1 obstruction `Y₄`. -/
def Y4 : Matrix (Fin 4) (Fin 4) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 1
    | _, _ => 0

/-- **Headline Theorem 4A (`4 × 4` Depth-1 Boolean Obstruction):**
`X₄² = Y₄ X₄`, `Y₄² = X₄ Y₄`, `Tr(X₄) = 0 ≠ 1 = Tr(Y₄)` over `𝔹`, while `X₄`, `Y₄`, and `X₄ Y₄`
are ALL Boolean-regular (and `X₄²` is non-regular). -/
theorem boolCounterexample_4x4 :
    X4 * X4 = Y4 * X4 ∧
    Y4 * Y4 = X4 * Y4 ∧
    Matrix.trace X4 = 0 ∧
    Matrix.trace Y4 = 1 ∧
    Matrix.trace X4 ≠ Matrix.trace Y4 ∧
    (∃ G : Matrix (Fin 4) (Fin 4) BoolSR, X4 * G * X4 = X4) ∧
    (∃ H : Matrix (Fin 4) (Fin 4) BoolSR, Y4 * H * Y4 = Y4) ∧
    (∃ K : Matrix (Fin 4) (Fin 4) BoolSR, (X4 * Y4) * K * (X4 * Y4) = X4 * Y4) ∧
    (¬ ∃ G : Matrix (Fin 4) (Fin 4) BoolSR, (X4 * X4) * G * (X4 * X4) = X4 * X4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [plemmons_criterion]; decide
  · rw [plemmons_criterion]; decide
  · rw [plemmons_criterion]; decide
  · rw [plemmons_criterion]; decide

/-- Corollary: `(X₄, Y₄)` admits no depth-1 commuting `{1}`-inverse pair (otherwise Theorem 3's
zero-subtraction semiring derivation at `m = 1` would force `Tr(X₄) = Tr(Y₄)`). -/
theorem boolCounterexample_4x4_no_depth1_commuting_ginv :
    ¬ ∃ G H : Matrix (Fin 4) (Fin 4) BoolSR,
      X4 * G * X4 = X4 ∧ X4 * G = G * X4 ∧
      Y4 * H * Y4 = Y4 ∧ Y4 * H = H * Y4 := by
  rintro ⟨G, H, hG, hGc, hH, hHc⟩
  have h4 := boolCounterexample_4x4
  have htr := semiring_squareZeroPair_trace_eq_of_genInv_chain h4.1 h4.2.1 (m := 1) le_rfl
    (fun _ => G) (fun _ => H)
    (fun k hk1 hk2 => by
      have hk : k = 1 := by omega
      subst hk; simpa [pow_one] using hG)
    (fun k hk1 hk2 => by
      have hk : k = 1 := by omega
      subst hk; simpa [pow_one] using hH)
    (by simpa [pow_one] using hGc)
    (by simpa [pow_one] using hHc)
  exact h4.2.2.2.2.1 htr

/-- Explicit `5 × 5` Boolean depth-2 obstruction `X₅`. -/
def X5 : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1 | 0, 2 => 1 | 0, 4 => 1
    | 1, 0 => 1 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 3 => 1
    | 3, 4 => 1
    | 4, 1 => 1
    | _, _ => 0

/-- Explicit `5 × 5` Boolean depth-2 obstruction `Y₅`. -/
def Y5 : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1 | 0, 2 => 1 | 0, 4 => 1
    | 1, 0 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 4 => 1
    | 3, 4 => 1
    | 4, 1 => 1
    | _, _ => 0

/-- Explicit literal matrices for `X₅²`, `Y₅²`, `X₅³` and their Plemmons witnesses,
making kernel checking instantaneous. -/
private def X5_sq : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 3 => 1
    | 1, 1 => 1 | 1, 2 => 1 | 1, 4 => 1
    | 2, _ => 1
    | 3, 1 => 1
    | 4, 0 => 1 | 4, 3 => 1
    | _, _ => 0

private def Y5_sq : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 4 => 1
    | 1, 1 => 1 | 1, 2 => 1 | 1, 4 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 4 => 1
    | 3, 1 => 1
    | 4, 0 => 1
    | _, _ => 0

private def X5_cube : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, _ => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 3 => 1
    | 2, _ => 1
    | 3, 0 => 1 | 3, 3 => 1
    | 4, 1 => 1 | 4, 2 => 1 | 4, 4 => 1
    | _, _ => 0

private def G_X5 : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1
    | 1, 4 => 1
    | 2, 0 => 1 | 2, 3 => 1 | 2, 4 => 1
    | 3, 1 => 1
    | 4, 3 => 1
    | _, _ => 0

private def G_Y5 : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => 1
    | 1, 4 => 1
    | 2, 0 => 1 | 2, 3 => 1 | 2, 4 => 1
    | 3, _ => 1
    | 4, 3 => 1
    | _, _ => 0

private def G_X5_sq : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 4 => 1
    | 1, 3 => 1
    | 2, 1 => 1 | 2, 3 => 1
    | 3, 4 => 1
    | 4, 1 => 1 | 4, 3 => 1
    | _, _ => 0

private def G_Y5_sq : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 4 => 1
    | 1, 3 => 1
    | 2, 1 => 1 | 2, 3 => 1
    | 3, _ => 1
    | 4, 1 => 1 | 4, 3 => 1
    | _, _ => 0

private def G_X5_cube_max : Matrix (Fin 5) (Fin 5) BoolSR :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 3 => 1
    | 2, 4 => 1
    | 3, 3 => 1
    | 4, 4 => 1
    | _, _ => 0

/-- **Headline Theorem 4B (`5 × 5` Depth-2 Boolean Obstruction):**
`X₅² = Y₅ X₅`, `Y₅² = X₅ Y₅`, `Tr(X₅) = 0 ≠ 1 = Tr(Y₅)` over `𝔹`, while `X₅`, `Y₅`, `X₅²`, and
`Y₅²` are ALL Boolean-regular (and `X₅³` is non-regular). -/
theorem boolCounterexample_5x5 :
    X5 * X5 = Y5 * X5 ∧
    Y5 * Y5 = X5 * Y5 ∧
    Matrix.trace X5 = 0 ∧
    Matrix.trace Y5 = 1 ∧
    Matrix.trace X5 ≠ Matrix.trace Y5 ∧
    (∃ G : Matrix (Fin 5) (Fin 5) BoolSR, X5 * G * X5 = X5) ∧
    (∃ H : Matrix (Fin 5) (Fin 5) BoolSR, Y5 * H * Y5 = Y5) ∧
    (∃ G2 : Matrix (Fin 5) (Fin 5) BoolSR, (X5 * X5) * G2 * (X5 * X5) = X5 * X5) ∧
    (∃ H2 : Matrix (Fin 5) (Fin 5) BoolSR, (Y5 * Y5) * H2 * (Y5 * Y5) = Y5 * Y5) ∧
    (¬ ∃ G3 : Matrix (Fin 5) (Fin 5) BoolSR, (X5 ^ 3) * G3 * (X5 ^ 3) = X5 ^ 3) := by
  have hX5sq : X5 * X5 = X5_sq := by decide
  have hY5sq : Y5 * Y5 = Y5_sq := by decide
  have hX5cube : X5 ^ 3 = X5_cube := by
    rw [pow_succ, pow_two, hX5sq]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ⟨G_X5, by decide⟩
  · exact ⟨G_Y5, by decide⟩
  · rw [hX5sq]; exact ⟨G_X5_sq, by decide⟩
  · rw [hY5sq]; exact ⟨G_Y5_sq, by decide⟩
  · rw [hX5cube, plemmons_criterion]
    have hmax : plemmonsMaxGInv X5_cube = G_X5_cube_max := by decide
    rw [hmax]
    decide

/-- Corollary: `(X₅, Y₅)` admits no depth-2 commuting `{1}`-inverse pair (even though `X₅, Y₅, X₅², Y₅²`
are all Boolean-regular). -/
theorem boolCounterexample_5x5_no_depth2_commuting_ginv :
    ¬ ∃ G2 H2 : Matrix (Fin 5) (Fin 5) BoolSR,
      X5 ^ 2 * G2 * X5 ^ 2 = X5 ^ 2 ∧ X5 ^ 2 * G2 = G2 * X5 ^ 2 ∧
      Y5 ^ 2 * H2 * Y5 ^ 2 = Y5 ^ 2 ∧ Y5 ^ 2 * H2 = H2 * Y5 ^ 2 := by
  rintro ⟨G2, H2, hG2, hG2c, hH2, hH2c⟩
  have h5 := boolCounterexample_5x5
  rcases h5.2.2.2.2.2.1 with ⟨G1, hG1⟩
  rcases h5.2.2.2.2.2.2.1 with ⟨H1, hH1⟩
  have htr := semiring_squareZeroPair_trace_eq_of_genInv_chain h5.1 h5.2.1 (m := 2) (by omega)
    (fun k => if k = 1 then G1 else G2) (fun k => if k = 1 then H1 else H2)
    (fun k hk1 hk2 => by
      interval_cases k
      · simpa [pow_one] using hG1
      · simpa using hG2)
    (fun k hk1 hk2 => by
      interval_cases k
      · simpa [pow_one] using hH1
      · simpa using hH2)
    (by simpa using hG2c)
    (by simpa using hH2c)
  exact h5.2.2.2.2.1 htr

/-- **Obstruction to Boolean-sound low-depth `{1}`-inverse proofs of `Tr(X) = Tr(Y)`:**
Even though `X² = Y X ∧ Y² = X Y → Tr(X) = Tr(Y)` holds over every field `K`, it fails over `𝔹`
at `d = 4` with `X, Y, X Y` all regular, and at `d = 5` with `X, Y, X², Y²` all regular. -/
theorem squareZeroPair_boolean_obstructions_summary :
    (∃ X Y : Matrix (Fin 4) (Fin 4) BoolSR,
      X * X = Y * X ∧ Y * Y = X * Y ∧
      (∃ G, X * G * X = X) ∧ (∃ H, Y * H * Y = Y) ∧ (∃ K, (X * Y) * K * (X * Y) = X * Y) ∧
      Matrix.trace X ≠ Matrix.trace Y) ∧
    (∃ X Y : Matrix (Fin 5) (Fin 5) BoolSR,
      X * X = Y * X ∧ Y * Y = X * Y ∧
      (∃ G, X * G * X = X) ∧ (∃ H, Y * H * Y = Y) ∧
      (∃ G2, X ^ 2 * G2 * X ^ 2 = X ^ 2) ∧ (∃ H2, Y ^ 2 * H2 * Y ^ 2 = Y ^ 2) ∧
      Matrix.trace X ≠ Matrix.trace Y) := by
  have h4 := boolCounterexample_4x4
  have h5 := boolCounterexample_5x5
  refine ⟨⟨X4, Y4, h4.1, h4.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1,
      h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.1⟩,
    ⟨X5, Y5, h5.1, h5.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1, ?_, ?_, h5.2.2.2.2.1⟩⟩
  · simpa [pow_two] using h5.2.2.2.2.2.2.2.1
  · simpa [pow_two] using h5.2.2.2.2.2.2.2.2.1

end BooleanObstructions

/-! ## Part 5: Minimal `C₄` 1-Block `GenInvTNEq` Compilation (`{02, 12, 012, 013}`) -/

section MinimalC4Compilation

/-- The 4-site 4-edge cycle `C₄` (`0=L, 1=R, 2=A, 3=B`, edges `0=LA, 1=AR, 2=RB, 3=BL`). -/
def c4Inc : Fin 4 → Finset (Fin 4)
  | 0 => {0, 3}
  | 1 => {1, 2}
  | 2 => {0, 1}
  | 3 => {2, 3}

/-- The unique non-1-copy `ℤ`-span orbit `{02, 12, 012, 013}` = `{LA, AR, LAR, RBL}` on `C₄`:
- `LA  = ({0, 2}, {1, 3})` (sums `{0}`)
- `AR  = ({1, 2}, {0, 2})` (sums `{1}`)
- `LAR = ({0, 1, 2}, {2, 3})` (sums `{0, 1}`)
- `RBL = ({0, 1, 3}, {0, 1})` (sums `{2, 3}`). -/
def c4Prem : Finset (Finset (Fin 4) × Finset (Fin 4)) :=
  {({0, 2}, {1, 3}), ({1, 2}, {0, 2}), ({0, 1, 2}, {2, 3}), ({0, 1, 3}, {0, 1})}

/-- Indicator vector of a site subset `A ⊆ Fin 4` in `Fin 4 → ℤ`. -/
def c4Ind (A : Finset (Fin 4)) : Fin 4 → ℤ := fun e => if e ∈ A then 1 else 0

/-- `{02, 12, 012, 013}` lies in the `ℤ`-span of `1_univ`:
`1_{02} + 1_{12} - 1_{012} + 1_{013} = 1_{0123}`. -/
theorem c4_in_zSpan :
    ∀ e : Fin 4,
      c4Ind {0, 2} e + c4Ind {1, 2} e - c4Ind {0, 1, 2} e + c4Ind {0, 1, 3} e = 1 := by
  decide

/-- One-copy monotone premise-flip relation on `{0, 1}^4` (represented as `Fin 4 → Bool`)
for the 4 scopes `{02, 12, 012, 013}`. -/
def c4OneCopyStep (s t : Fin 4 → Bool) : Prop :=
  ∃ A ∈ ({({0, 2} : Finset (Fin 4)), {1, 2}, {0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))),
    (∀ e ∈ A, s e = false) ∧ (∀ e, t e = if e ∈ A then true else s e) ∨
    (∀ e ∈ A, s e = true) ∧ (∀ e, t e = if e ∈ A then false else s e)

/-- The invariant separating `0000` from `1111` under all 1-copy monotone flips of `{02, 12, 012, 013}`:
the component of `0000` is `{0000, 1010, 0110, 1110, 0100, 1000, 1101}` (7 states), which is closed
under all 4 monotone flips and excludes `1111`. -/
private def c4Comp0 (s : Fin 4 → Bool) : Bool :=
  (s 0 == false && s 1 == false && s 2 == false && s 3 == false) ||
  (s 0 == true  && s 1 == false && s 2 == true  && s 3 == false) ||
  (s 0 == false && s 1 == true  && s 2 == true  && s 3 == false) ||
  (s 0 == true  && s 1 == true  && s 2 == true  && s 3 == false) ||
  (s 0 == false && s 1 == true  && s 2 == false && s 3 == false) ||
  (s 0 == true  && s 1 == false && s 2 == false && s 3 == false) ||
  (s 0 == true  && s 1 == true  && s 2 == false && s 3 == true)

private lemma c4Comp0_closed :
    ∀ s t : Fin 4 → Bool, c4OneCopyStep s t → c4Comp0 s = true → c4Comp0 t = true := by
  intro s t hstep hs
  rcases hstep with ⟨A, hA, hflip⟩
  have hdec : ∀ (s t : Fin 4 → Bool) (A : Finset (Fin 4)),
      A ∈ ({({0, 2} : Finset (Fin 4)), {1, 2}, {0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) →
      ((∀ e ∈ A, s e = false) ∧ (∀ e, t e = if e ∈ A then true else s e) ∨
       (∀ e ∈ A, s e = true) ∧ (∀ e, t e = if e ∈ A then false else s e)) →
      c4Comp0 s = true → c4Comp0 t = true := by decide
  exact hdec s t A hA hflip hs

/-- `{02, 12, 012, 013}` is NOT 1-copy reachable: `1111` is unreachable from `0000` by any sequence
of 1-copy monotone premise flips. -/
theorem c4_not_oneCopy_reachable :
    ¬ Relation.ReflTransGen c4OneCopyStep (fun _ => false) (fun _ => true) := by
  intro hreach
  have hpres : ∀ s, Relation.ReflTransGen c4OneCopyStep (fun _ => false) s → c4Comp0 s = true := by
    intro s h
    induction h with
    | refl => decide
    | tail _ hstep ih => exact c4Comp0_closed _ _ hstep ih
  have h1 := hpres (fun _ => true) hreach
  have h0 : c4Comp0 (fun _ => true) = false := by decide
  rw [h0] at h1
  cases h1

/-! #### Matrix Realization of `X² = Y X, Y² = X Y` on `C₄` over ANY Commutative Semiring -/

section C4MatrixRealization

variable {S : Type} [CommSemiring S]
variable {Dom : Fin 4 → Type} [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]

private def c4MatL (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) : Matrix (Dom 3) (Dom 0) S :=
  Matrix.of fun d3 d0 => T 0 (fun l => match l with
    | ⟨0, _⟩ => d0 | ⟨3, _⟩ => d3
    | ⟨1, h⟩ => False.elim (by simp [c4Inc] at h)
    | ⟨2, h⟩ => False.elim (by simp [c4Inc] at h))

private def c4MatA (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) : Matrix (Dom 0) (Dom 1) S :=
  Matrix.of fun d0 d1 => T 2 (fun l => match l with
    | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1
    | ⟨2, h⟩ => False.elim (by simp [c4Inc] at h)
    | ⟨3, h⟩ => False.elim (by simp [c4Inc] at h))

private def c4MatR (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) : Matrix (Dom 1) (Dom 2) S :=
  Matrix.of fun d1 d2 => T 1 (fun l => match l with
    | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2
    | ⟨0, h⟩ => False.elim (by simp [c4Inc] at h)
    | ⟨3, h⟩ => False.elim (by simp [c4Inc] at h))

private def c4MatB (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) : Matrix (Dom 2) (Dom 3) S :=
  Matrix.of fun d2 d3 => T 3 (fun l => match l with
    | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3
    | ⟨0, h⟩ => False.elim (by simp [c4Inc] at h)
    | ⟨1, h⟩ => False.elim (by simp [c4Inc] at h))

/-- The cycle transfer matrix `M(T) = L * A * R * B : Matrix (Dom 3) (Dom 3) S` on `C₄`. -/
def c4CycleMat (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) : Matrix (Dom 3) (Dom 3) S :=
  c4MatL T * c4MatA T * c4MatR T * c4MatB T

private lemma prod_finset_pair {a b : Fin 4} (hab : a ≠ b)
    (f : ({a, b} : Finset (Fin 4)) → S) :
    (∏ e : ({a, b} : Finset (Fin 4)), f e) =
      f ⟨a, Finset.mem_insert_self a {b}⟩ *
      f ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ := by
  let eqv : Bool ≃ ({a, b} : Finset (Fin 4)) :=
    { toFun := fun x => if x then ⟨a, Finset.mem_insert_self a {b}⟩
        else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      invFun := fun e => decide (e.val = a)
      left_inv := fun x => by cases x <;> simp [hab.symm]
      right_inv := fun e => by
        rcases Finset.mem_insert.mp e.2 with h | h
        · simp [h]; exact Subtype.ext h.symm
        · have hb : e.val = b := Finset.mem_singleton.mp h
          simp [hb, hab.symm]; exact Subtype.ext hb.symm }
  rw [← Equiv.prod_comp eqv, Fintype.prod_bool]
  rfl

private lemma prod_finset_triple {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ({a, b, c} : Finset (Fin 4)) → S) :
    (∏ e : ({a, b, c} : Finset (Fin 4)), f e) =
      f ⟨a, Finset.mem_insert_self a {b, c}⟩ *
      (f ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩ *
       f ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩) := by
  let eqv : Fin 3 ≃ ({a, b, c} : Finset (Fin 4)) :=
    { toFun := fun i => match i with
        | 0 => ⟨a, Finset.mem_insert_self a {b, c}⟩
        | 1 => ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
        | 2 => ⟨c, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))⟩
      invFun := fun e => if e.val = a then 0 else if e.val = b then 1 else 2
      left_inv := fun i => by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun e => by
        rcases Finset.mem_insert.mp e.2 with h1 | h1
        · simp [h1]; exact Subtype.ext h1.symm
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · simp [h2, hab.symm]; exact Subtype.ext h2.symm
          · have h3 : e.val = c := Finset.mem_singleton.mp h2
            simp [h3, hac.symm, hbc.symm]; exact Subtype.ext h3.symm }
  rw [← Equiv.prod_comp eqv, Fin.prod_univ_three, _root_.mul_assoc]
  rfl

private lemma prod_finset_univ4 (f : ↥(Finset.univ : Finset (Fin 4)) → S) :
    (∏ e : ↥(Finset.univ : Finset (Fin 4)), f e) =
      f ⟨0, Finset.mem_univ 0⟩ * f ⟨1, Finset.mem_univ 1⟩ *
      f ⟨2, Finset.mem_univ 2⟩ * f ⟨3, Finset.mem_univ 3⟩ := by
  let eqv : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := fun e => e.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.prod_comp eqv, Fin.prod_univ_four]
  rfl

private lemma c4_evalSub_LA (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) (d3 : Dom 3) (d1 : Dom 1) :
    (c4MatL T * c4MatA T) d3 d1 =
      evalSubTNS c4Inc T {0, 2} {1, 3} (fun l => match l with
        | ⟨1, _⟩ => d1 | ⟨3, _⟩ => d3
        | ⟨0, h⟩ => False.elim (by simp at h)
        | ⟨2, h⟩ => False.elim (by simp at h)) := by
  unfold evalSubTNS c4MatL c4MatA
  rw [Matrix.mul_apply]
  let eW : Dom 0 ≃ LegAssign Dom (({0, 2} : Finset (Fin 4)).biUnion c4Inc \ {1, 3}) :=
    { toFun := fun d0 l => match l with
        | ⟨0, _⟩ => d0
        | ⟨1, h⟩ => False.elim (by revert h; decide)
        | ⟨2, h⟩ => False.elim (by revert h; decide)
        | ⟨3, h⟩ => False.elim (by revert h; decide)
      invFun := fun w => w ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        funext l
        rcases l with ⟨v, hv⟩
        fin_cases v
        · rfl
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro d0 _
  rw [prod_finset_pair (by decide : (0 : Fin 4) ≠ 2)]
  congr 1
  · apply congrArg (T 0); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
  · apply congrArg (T 2); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)

private lemma c4_evalSub_AR (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) (d0 : Dom 0) (d2 : Dom 2) :
    (c4MatA T * c4MatR T) d0 d2 =
      evalSubTNS c4Inc T {1, 2} {0, 2} (fun l => match l with
        | ⟨0, _⟩ => d0 | ⟨2, _⟩ => d2
        | ⟨1, h⟩ => False.elim (by simp at h)
        | ⟨3, h⟩ => False.elim (by simp at h)) := by
  unfold evalSubTNS c4MatA c4MatR
  rw [Matrix.mul_apply]
  let eW : Dom 1 ≃ LegAssign Dom (({1, 2} : Finset (Fin 4)).biUnion c4Inc \ {0, 2}) :=
    { toFun := fun d1 l => match l with
        | ⟨1, _⟩ => d1
        | ⟨0, h⟩ => False.elim (by revert h; decide)
        | ⟨2, h⟩ => False.elim (by revert h; decide)
        | ⟨3, h⟩ => False.elim (by revert h; decide)
      invFun := fun w => w ⟨1, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun w => by
        funext l; rcases l with ⟨v, hv⟩; fin_cases v
        · exfalso; revert hv; decide
        · rfl
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide }
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro d1 _
  rw [prod_finset_pair (by decide : (1 : Fin 4) ≠ 2), _root_.mul_comm]
  congr 1
  · apply congrArg (T 1); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
  · apply congrArg (T 2); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)

private lemma c4_evalSub_LAR (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) (d3 : Dom 3) (d2 : Dom 2) :
    (c4MatL T * c4MatA T * c4MatR T) d3 d2 =
      evalSubTNS c4Inc T {0, 1, 2} {2, 3} (fun l => match l with
        | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3
        | ⟨0, h⟩ => False.elim (by simp at h)
        | ⟨1, h⟩ => False.elim (by simp at h)) := by
  unfold evalSubTNS c4MatL c4MatA c4MatR
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  let eW : Dom 1 × Dom 0 ≃ LegAssign Dom (({0, 1, 2} : Finset (Fin 4)).biUnion c4Inc \ {2, 3}) :=
    { toFun := fun p l => match l with
        | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1
        | ⟨2, h⟩ => False.elim (by revert h; decide)
        | ⟨3, h⟩ => False.elim (by revert h; decide)
      invFun := fun w => (w ⟨1, by decide⟩, w ⟨0, by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by
        funext l; rcases l with ⟨v, hv⟩; fin_cases v
        · rfl
        · rfl
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro d1 _
  apply Finset.sum_congr rfl; intro d0 _
  rw [prod_finset_triple (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide)]
  have hreorder : ∀ a b c : S, a * b * c = a * (c * b) := fun a b c => by
    rw [_root_.mul_assoc, _root_.mul_comm b c]
  rw [hreorder]
  congr 1
  · apply congrArg (T 0); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
  · congr 1
    · apply congrArg (T 1); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
    · apply congrArg (T 2); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)

private lemma c4_evalSub_RBL (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) (d1 : Dom 1) (d0 : Dom 0) :
    (c4MatR T * c4MatB T * c4MatL T) d1 d0 =
      evalSubTNS c4Inc T {0, 1, 3} {0, 1} (fun l => match l with
        | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1
        | ⟨2, h⟩ => False.elim (by simp at h)
        | ⟨3, h⟩ => False.elim (by simp at h)) := by
  unfold evalSubTNS c4MatR c4MatB c4MatL
  simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  let eW : Dom 3 × Dom 2 ≃ LegAssign Dom (({0, 1, 3} : Finset (Fin 4)).biUnion c4Inc \ {0, 1}) :=
    { toFun := fun p l => match l with
        | ⟨2, _⟩ => p.2 | ⟨3, _⟩ => p.1
        | ⟨0, h⟩ => False.elim (by revert h; decide)
        | ⟨1, h⟩ => False.elim (by revert h; decide)
      invFun := fun w => (w ⟨3, by decide⟩, w ⟨2, by decide⟩)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun w => by
        funext l; rcases l with ⟨v, hv⟩; fin_cases v
        · exfalso; revert hv; decide
        · exfalso; revert hv; decide
        · rfl
        · rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro d3 _
  apply Finset.sum_congr rfl; intro d2 _
  rw [prod_finset_triple (by decide : (0 : Fin 4) ≠ 1) (by decide) (by decide)]
  have hreorder : ∀ a b c : S, a * b * c = c * (a * b) := fun a b c => _root_.mul_comm (a * b) c
  rw [hreorder]
  congr 1
  · apply congrArg (T 0); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
  · congr 1
    · apply congrArg (T 1); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
    · apply congrArg (T 3); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)

private lemma c4_evalFull_eq_trace (T : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e)) :
    evalFullTNS c4Inc T ∅ emptyLegAssign = Matrix.trace (c4CycleMat T) := by
  unfold evalFullTNS evalSubTNS c4CycleMat c4MatL c4MatA c4MatR c4MatB
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  let eW : ((Dom 3 × Dom 2) × Dom 1) × Dom 0 ≃
      LegAssign Dom ((Finset.univ : Finset (Fin 4)).biUnion c4Inc \ ∅) :=
    { toFun := fun p l => match l with
        | ⟨0, _⟩ => p.2 | ⟨1, _⟩ => p.1.2 | ⟨2, _⟩ => p.1.1.2 | ⟨3, _⟩ => p.1.1.1
      invFun := fun w => (((w ⟨3, by decide⟩, w ⟨2, by decide⟩), w ⟨1, by decide⟩), w ⟨0, by decide⟩)
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun w => by
        funext l; rcases l with ⟨v, _⟩; fin_cases v <;> rfl }
  rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro d3 _
  apply Finset.sum_congr rfl; intro d2 _
  apply Finset.sum_congr rfl; intro d1 _
  apply Finset.sum_congr rfl; intro d0 _
  rw [prod_finset_univ4]
  have hreorder : ∀ l r a b : S, l * r * a * b = l * a * r * b := fun l r a b => by
    rw [_root_.mul_assoc l r a, _root_.mul_comm r a, ← _root_.mul_assoc l a r]
  rw [hreorder]
  congr 1
  · congr 1
    · congr 1
      · apply congrArg (T 0); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
      · apply congrArg (T 2); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
    · apply congrArg (T 1); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)
  · apply congrArg (T 3); funext l; rcases l with ⟨v, hv⟩; fin_cases v <;> first | rfl | (exfalso; revert hv; decide)

/-- **Square-Zero Realization on `C₄` over ANY Commutative Semiring:**
Whenever two `S`-tensor models `T₁, T₂` agree on `c4Prem = {LA, AR, LAR, RBL}`, their cycle
matrices `X = c4CycleMat T₁` and `Y = c4CycleMat T₂` satisfy `X² = Y X`, `Y² = X Y`, and
their full contractions equal `Matrix.trace X` and `Matrix.trace Y`. -/
theorem c4_premises_entail_squareZeroPair
    (T₁ T₂ : ∀ e : Fin 4, HNTensorS S Dom (c4Inc e))
    (hPrem : ∀ p ∈ c4Prem, evalSubTNS c4Inc T₁ p.1 p.2 = evalSubTNS c4Inc T₂ p.1 p.2) :
    c4CycleMat T₁ * c4CycleMat T₁ = c4CycleMat T₂ * c4CycleMat T₁ ∧
    c4CycleMat T₂ * c4CycleMat T₂ = c4CycleMat T₁ * c4CycleMat T₂ ∧
    evalFullTNS c4Inc T₁ ∅ emptyLegAssign = Matrix.trace (c4CycleMat T₁) ∧
    evalFullTNS c4Inc T₂ ∅ emptyLegAssign = Matrix.trace (c4CycleMat T₂) := by
  have hLA : c4MatL T₁ * c4MatA T₁ = c4MatL T₂ * c4MatA T₂ := by
    ext d3 d1
    rw [c4_evalSub_LA, c4_evalSub_LA, hPrem ({0, 2}, {1, 3}) (by decide)]
  have hAR : c4MatA T₁ * c4MatR T₁ = c4MatA T₂ * c4MatR T₂ := by
    ext d0 d2
    rw [c4_evalSub_AR, c4_evalSub_AR, hPrem ({1, 2}, {0, 2}) (by decide)]
  have hLAR : c4MatL T₁ * c4MatA T₁ * c4MatR T₁ = c4MatL T₂ * c4MatA T₂ * c4MatR T₂ := by
    ext d3 d2
    rw [c4_evalSub_LAR, c4_evalSub_LAR, hPrem ({0, 1, 2}, {2, 3}) (by decide)]
  have hRBL : c4MatR T₁ * c4MatB T₁ * c4MatL T₁ = c4MatR T₂ * c4MatB T₂ * c4MatL T₂ := by
    ext d1 d0
    rw [c4_evalSub_RBL, c4_evalSub_RBL, hPrem ({0, 1, 3}, {0, 1}) (by decide)]
  have hstep : ∀ (L₀ L₁ : Matrix (Dom 3) (Dom 0) S)
      (A₀ A₁ : Matrix (Dom 0) (Dom 1) S)
      (R₀ R₁ : Matrix (Dom 1) (Dom 2) S)
      (B₀ B₁ : Matrix (Dom 2) (Dom 3) S),
      L₀ * A₀ = L₁ * A₁ → A₀ * R₀ = A₁ * R₁ →
      L₀ * A₀ * R₀ = L₁ * A₁ * R₁ → R₀ * B₀ * L₀ = R₁ * B₁ * L₁ →
      (L₀ * A₀ * R₀ * B₀) * (L₀ * A₀ * R₀ * B₀) = (L₁ * A₁ * R₁ * B₁) * (L₀ * A₀ * R₀ * B₀) := by
    intro L₀ L₁ A₀ A₁ R₀ R₁ B₀ B₁ eLA eAR eLAR eRBL
    calc
      (L₀ * A₀ * R₀ * B₀) * (L₀ * A₀ * R₀ * B₀)
          = (L₀ * A₀) * (R₀ * B₀ * L₀) * (A₀ * R₀) * B₀ := by simp only [Matrix.mul_assoc]
      _ = (L₀ * A₀) * (R₀ * B₀ * L₀) * (A₁ * R₁) * B₀ := by rw [eAR]
      _ = (L₀ * A₀) * (R₁ * B₁ * L₁) * (A₁ * R₁) * B₀ := by rw [eRBL]
      _ = (L₁ * A₁) * (R₁ * B₁ * L₁) * (A₁ * R₁) * B₀ := by rw [eLA]
      _ = (L₁ * A₁ * R₁ * B₁) * (L₁ * A₁ * R₁) * B₀ := by simp only [Matrix.mul_assoc]
      _ = (L₁ * A₁ * R₁ * B₁) * (L₀ * A₀ * R₀) * B₀ := by rw [eLAR]
      _ = (L₁ * A₁ * R₁ * B₁) * (L₀ * A₀ * R₀ * B₀) := by simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, c4_evalFull_eq_trace T₁, c4_evalFull_eq_trace T₂⟩
  · exact hstep _ _ _ _ _ _ _ _ hLA hAR hLAR hRBL
  · exact hstep _ _ _ _ _ _ _ _ hLA.symm hAR.symm hLAR.symm hRBL.symm

/-- Direct field-entailment on `C₄` via the Part 3 zero-subtraction `{1}`-inverse trace proof. -/
theorem c4_field_entails_via_zeroSubTrace {K : Type} [Field K]
    (Dom : Fin 4 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : Fin 4, HNTensorS K Dom (c4Inc e))
    (hPrem : ∀ p ∈ c4Prem, evalSubTNS c4Inc T₁ p.1 p.2 = evalSubTNS c4Inc T₂ p.1 p.2) :
    evalFullTNS c4Inc T₁ ∅ = evalFullTNS c4Inc T₂ ∅ := by
  have hsq := c4_premises_entail_squareZeroPair T₁ T₂ hPrem
  funext x
  have hx : x = emptyLegAssign := by funext l; exact False.elim (Finset.notMem_empty l.val l.2)
  rw [hx, hsq.2.2.1, hsq.2.2.2]
  exact field_squareZeroPair_trace_eq_zeroSub hsq.1 hsq.2.1

end C4MatrixRealization

/-! #### Literal 1-Block Pure Fixed-Leg `GenInvTNEq` Compilation on `C₄` -/

section C4PureGenInv

private def c4FacL (b : Bool) : TNExpr c4Inc ({3} ∪ {0}) := .cast (by decide) (.factor 0 b)

/-- 1-block generalized-inverse expansion of unobserved site `0 = L` across cut `R = {3}, C = {0}`:
`L_{mL} * G_{L_0} * L'_{mL'}` with open legs `{0, 3} = c4Inc 0`. -/
def c4ExpL (mL mL' : Bool) : TNExpr c4Inc (c4Inc 0) :=
  .cast (by decide)
    (.genInvContr (R := {3}) (C := {0}) (S₁ := {3}) (S₂ := {0})
      (by decide) (by decide) (by decide) (by decide)
      (c4FacL mL) (c4FacL false) (c4FacL mL'))

/-- Canonical closed `C₄` state with arbitrary `L`-expression `eL` and world bits `mR, mA, mB`. -/
def c4State (eL : TNExpr c4Inc (c4Inc 0)) (mR mA mB : Bool) : TNExpr c4Inc ∅ :=
  .cast (by decide)
    (.sumOut Finset.univ
      (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ (c4Inc 2 ∪ c4Inc 3)) = Finset.univ)
        (.mul eL (.mul (.factor 1 mR) (.mul (.factor 2 mA) (.factor 3 mB))))))

private lemma c4State_congr {eL eL' : TNExpr c4Inc (c4Inc 0)} {mR mA mB : Bool}
    (hL : GenInvTNEq c4Inc c4Prem eL eL') :
    GenInvTNEq c4Inc c4Prem (c4State eL mR mA mB) (c4State eL' mR mA mB) :=
  GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_congr _
    (GenInvTNEq.mul_congr hL (GenInvTNEq.refl _))))

private lemma c4_expL_self :
    GenInvTNEq c4Inc c4Prem (c4ExpL false false) (.factor 0 false) := by
  unfold c4ExpL c4FacL
  have h := GenInvTNEq.genInv_self (inc := c4Inc) (Prem := c4Prem)
    (R := {3}) (C := {0}) (by decide) (.cast (by decide) (.factor 0 false))
  exact (GenInvTNEq.cast_congr _ h).trans (GenInvTNEq.cast_inv _ _)

private lemma c4_genInvContr_cast_S1 {S₁ S₁' S₂ R C T : Finset (Fin 4)} (hS : S₁ = S₁')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hS₁'C : Disjoint S₁' C) (h12' : Disjoint S₁' S₂)
    (hT : S₁ ∪ S₂ = T) (hT' : S₁' ∪ S₂ = T)
    (e₁ : TNExpr c4Inc (S₁ ∪ C)) (body : TNExpr c4Inc (R ∪ C)) (e₂ : TNExpr c4Inc (R ∪ S₂)) :
    GenInvTNEq c4Inc c4Prem
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁'C hRS₂ h12' (.cast (by rw [hS]) e₁) body e₂)) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12
      (GenInvTNEq.cast_rfl e₁).symm (GenInvTNEq.refl _) (GenInvTNEq.refl _))

private lemma c4_genInvContr_cast_S2 {S₁ S₂ S₂' R C T : Finset (Fin 4)} (hS : S₂ = S₂')
    (hRC : Disjoint R C) (hS₁C : Disjoint S₁ C) (hRS₂ : Disjoint R S₂) (h12 : Disjoint S₁ S₂)
    (hRS₂' : Disjoint R S₂') (h12' : Disjoint S₁ S₂')
    (hT : S₁ ∪ S₂ = T) (hT' : S₁ ∪ S₂' = T)
    (e₁ : TNExpr c4Inc (S₁ ∪ C)) (body : TNExpr c4Inc (R ∪ C)) (e₂ : TNExpr c4Inc (R ∪ S₂)) :
    GenInvTNEq c4Inc c4Prem
      (.cast hT (.genInvContr hRC hS₁C hRS₂ h12 e₁ body e₂))
      (.cast hT' (.genInvContr hRC hS₁C hRS₂' h12' e₁ body (.cast (by rw [hS]) e₂))) := by
  subst hS
  exact GenInvTNEq.cast_congr hT
    (GenInvTNEq.genInv_congr hRC hS₁C hRS₂ h12
      (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_rfl e₂).symm)

private lemma c4_sumOut_eq_of_set_eq {S W₁ W₂ : Finset (Fin 4)} (hW : W₁ = W₂)
    {a b : TNExpr c4Inc S}
    (h : GenInvTNEq c4Inc c4Prem (.sumOut W₁ a) (.sumOut W₁ b)) :
    GenInvTNEq c4Inc c4Prem (.sumOut W₂ a) (.sumOut W₂ b) := by
  subst hW; exact h

/-- Local sumOut inside `sumOut Finset.univ (mul a b)` on the left factor `a` when `b` avoids `W`. -/
private lemma c4_sumOut_univ_local_left {Sa Sb : Finset (Fin 4)} (hU : Sa ∪ Sb = Finset.univ)
    (W : Finset (Fin 4)) (hdisj : Disjoint Sb W)
    {a₁ a₂ : TNExpr c4Inc Sa} (b : TNExpr c4Inc Sb)
    (hlocal : GenInvTNEq c4Inc c4Prem (.sumOut W a₁) (.sumOut W a₂)) :
    GenInvTNEq c4Inc c4Prem (S := ∅)
      (.cast (by decide : (Finset.univ : Finset (Fin 4)) \ Finset.univ = ∅) (.sumOut Finset.univ (.cast hU (.mul a₁ b))))
      (.cast (by decide : (Finset.univ : Finset (Fin 4)) \ Finset.univ = ∅) (.sumOut Finset.univ (.cast hU (.mul a₂ b)))) := by
  have hsplit : (Finset.univ : Finset (Fin 4)) = W ∪ (Finset.univ \ W) := by
    ext v; simp
  have htarget : ((Sa \ W) ∪ Sb) \ (Finset.univ \ W) = ∅ := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, Finset.notMem_empty,
      iff_false, not_and, true_and, not_not]
    rintro (⟨_, hvW⟩ | hvSb)
    · exact hvW
    · exact Finset.disjoint_left.mp hdisj hvSb
  have hpull : ∀ (a : TNExpr c4Inc Sa),
      GenInvTNEq c4Inc c4Prem (S := ∅)
        (.cast (by decide : (Finset.univ : Finset (Fin 4)) \ Finset.univ = ∅) (.sumOut Finset.univ (.cast hU (.mul a b))))
        (.cast htarget (.sumOut (Finset.univ \ W) (.mul (.sumOut W a) b))) := by
    intro a
    have h0 : GenInvTNEq c4Inc c4Prem (S := ∅)
        (.cast (by decide : (Finset.univ : Finset (Fin 4)) \ Finset.univ = ∅) (.sumOut Finset.univ (.cast hU (.mul a b))))
        (.cast (by rw [hU]; exact Finset.sdiff_self (Finset.univ : Finset (Fin 4))) (.sumOut Finset.univ (.mul a b))) :=
      (GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast hU Finset.univ (.mul a b))).trans
        (GenInvTNEq.cast_cast _ _ _)
    have h1 : GenInvTNEq c4Inc c4Prem (S := ∅)
        (.cast (by rw [hU]; exact Finset.sdiff_self (Finset.univ : Finset (Fin 4))) (.sumOut Finset.univ (.mul a b)))
        (.cast (by rw [hU, ← hsplit]; exact Finset.sdiff_self (Finset.univ : Finset (Fin 4))) (.sumOut (W ∪ (Finset.univ \ W)) (.mul a b))) := by
      generalize_proofs p1 p2
      have htmp : ∀ (X Y : Finset (Fin 4)) (hXY : X = Y)
          (q1 : (Sa ∪ Sb) \ X = ∅) (q2 : (Sa ∪ Sb) \ Y = ∅),
          GenInvTNEq c4Inc c4Prem (.cast q1 (.sumOut X (.mul a b)))
            (.cast q2 (.sumOut Y (.mul a b))) := by
        intro X Y hXY q1 q2; subst hXY; exact GenInvTNEq.refl _
      exact htmp _ _ hsplit p1 p2
    have h2 : GenInvTNEq c4Inc c4Prem
        (.sumOut (W ∪ (Finset.univ \ W)) (.mul a b))
        (.cast _ (.sumOut (Finset.univ \ W) (.sumOut W (.mul a b)))) :=
      GenInvTNEq.sumOut_split W (Finset.univ \ W) (.mul a b)
    have h3 : GenInvTNEq c4Inc c4Prem
        (.sumOut (Finset.univ \ W) (.sumOut W (.mul a b)))
        (.cast _ (.sumOut (Finset.univ \ W) (.mul (.sumOut W a) b))) :=
      (GenInvTNEq.sumOut_congr (Finset.univ \ W)
        (GenInvTNEq.sumOut_mul_pull_right W hdisj a b)).trans
        (GenInvTNEq.sumOut_cast _ (Finset.univ \ W) _)
    exact h0.trans (h1.trans ((GenInvTNEq.cast_congr _
      (h2.trans ((GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _)))).trans
      (GenInvTNEq.cast_cast _ _ _)))
  exact (hpull a₁).trans
    ((GenInvTNEq.cast_congr htarget (GenInvTNEq.sumOut_congr (Finset.univ \ W)
      (GenInvTNEq.mul_congr hlocal (GenInvTNEq.refl b)))).trans (hpull a₂).symm)

private lemma c4_listProd2_eq (a b : Fin 4) (m : Bool) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [a, b])
      (.cast (by ext v; simp) (.mul (.factor a m) (.factor b m))) := by
  dsimp only [listProdExpr]
  have h0 : (∅ : Finset (Fin 4)) = ([] : List (Fin 4)).toFinset.biUnion c4Inc := by simp
  have h1 : GenInvTNEq c4Inc c4Prem (.mul (.factor b m) (.cast h0 .one))
      (.cast (by rw [← h0, Finset.union_empty]) (.factor b m)) :=
    (GenInvTNEq.mul_cast_right h0 (.factor b m) .one).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_one (.factor b m))).trans (GenInvTNEq.cast_cast _ _ _))
  have hb : c4Inc b ∪ ([] : List (Fin 4)).toFinset.biUnion c4Inc = ([b] : List (Fin 4)).toFinset.biUnion c4Inc := by
    ext v; simp
  have hb' : c4Inc b = ([b] : List (Fin 4)).toFinset.biUnion c4Inc := by ext v; simp
  have h2 : GenInvTNEq c4Inc c4Prem (.cast hb (.mul (.factor b m) (.cast h0 .one)))
      (.cast hb' (.factor b m)) :=
    (GenInvTNEq.cast_congr hb h1).trans (GenInvTNEq.cast_cast _ _ _)
  have h3 : GenInvTNEq c4Inc c4Prem
      (.mul (.factor a m) (.cast hb (.mul (.factor b m) (.cast h0 .one))))
      (.cast (by rw [hb']) (.mul (.factor a m) (.factor b m))) :=
    (GenInvTNEq.mul_congr (GenInvTNEq.refl _) h2).trans (GenInvTNEq.mul_cast_right hb' _ _)
  exact (GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _)

private lemma c4_listProd3_eq (a b c : Fin 4) (m : Bool) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [a, b, c])
      (.cast (by ext v; simp) (.mul (.factor a m) (.mul (.factor b m) (.factor c m)))) := by
  change GenInvTNEq c4Inc c4Prem
    (.cast _ (.mul (.factor a m) (listProdExpr c4Inc m [b, c]))) _
  have h2 := c4_listProd2_eq b c m
  have h3 := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor a m)) h2).trans
    (GenInvTNEq.mul_cast_right _ (.factor a m) _)
  exact (GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _)

private lemma c4_listProd4_eq (a b c d : Fin 4) (m : Bool) :
    GenInvTNEq c4Inc c4Prem (listProdExpr c4Inc m [a, b, c, d])
      (.cast (by ext v; simp) (.mul (.factor a m) (.mul (.factor b m) (.mul (.factor c m) (.factor d m))))) := by
  change GenInvTNEq c4Inc c4Prem
    (.cast _ (.mul (.factor a m) (listProdExpr c4Inc m [b, c, d]))) _
  have h3 := c4_listProd3_eq b c d m
  have h4 := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor a m)) h3).trans
    (GenInvTNEq.mul_cast_right _ (.factor a m) _)
  exact (GenInvTNEq.cast_congr _ h4).trans (GenInvTNEq.cast_cast _ _ _)

/-- Primitive premise swap for `LA = ({0, 2}, {1, 3})`. -/
private lemma c4_swap_LA :
    GenInvTNEq c4Inc c4Prem
      (.sumOut {0} (.mul (.factor 0 false) (.factor 2 false)))
      (.sumOut {0} (.mul (.factor 0 true) (.factor 2 true))) := by
  have hp := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem)
    [0, 2] {1, 3} (by decide) (by decide) (by decide)
  have hW : (([0, 2] : List (Fin 4)).toFinset.biUnion c4Inc) \ {1, 3} = {0} := by decide
  have hp' := c4_sumOut_eq_of_set_eq hW hp
  have hconv : ∀ m : Bool,
      GenInvTNEq c4Inc c4Prem
        (.sumOut {0} (listProdExpr c4Inc m [0, 2]))
        (.cast (by decide) (.sumOut {0} (.mul (.factor 0 m) (.factor 2 m)))) := fun m =>
    (GenInvTNEq.sumOut_congr {0} (c4_listProd2_eq 0 2 m)).trans (GenInvTNEq.sumOut_cast _ {0} _)
  have hcast := (hconv false).symm.trans (hp'.trans (hconv true))
  exact (GenInvTNEq.cast_move_right _ hcast).trans (GenInvTNEq.cast_inv _ _)

/-- Primitive premise swap for `AR = ({1, 2}, {0, 2})`. -/
private lemma c4_swap_AR :
    GenInvTNEq c4Inc c4Prem
      (.sumOut {1} (.mul (.factor 1 false) (.factor 2 false)))
      (.sumOut {1} (.mul (.factor 1 true) (.factor 2 true))) := by
  have hp := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem)
    [1, 2] {0, 2} (by decide) (by decide) (by decide)
  have hW : (([1, 2] : List (Fin 4)).toFinset.biUnion c4Inc) \ {0, 2} = {1} := by decide
  have hp' := c4_sumOut_eq_of_set_eq hW hp
  have hconv : ∀ m : Bool,
      GenInvTNEq c4Inc c4Prem
        (.sumOut {1} (listProdExpr c4Inc m [1, 2]))
        (.cast (by decide) (.sumOut {1} (.mul (.factor 1 m) (.factor 2 m)))) := fun m =>
    (GenInvTNEq.sumOut_congr {1} (c4_listProd2_eq 1 2 m)).trans (GenInvTNEq.sumOut_cast _ {1} _)
  have hcast := (hconv false).symm.trans (hp'.trans (hconv true))
  exact (GenInvTNEq.cast_move_right _ hcast).trans (GenInvTNEq.cast_inv _ _)

/-- Primitive premise swap for `LAR = ({0, 1, 2}, {2, 3})`. -/
private lemma c4_swap_LAR :
    GenInvTNEq c4Inc c4Prem
      (.sumOut {0, 1} (.mul (.factor 0 false) (.mul (.factor 1 false) (.factor 2 false))))
      (.sumOut {0, 1} (.mul (.factor 0 true) (.mul (.factor 1 true) (.factor 2 true)))) := by
  have hp := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem)
    [0, 1, 2] {2, 3} (by decide) (by decide) (by decide)
  have hW : (([0, 1, 2] : List (Fin 4)).toFinset.biUnion c4Inc) \ {2, 3} = {0, 1} := by decide
  have hp' := c4_sumOut_eq_of_set_eq hW hp
  have hconv : ∀ m : Bool,
      GenInvTNEq c4Inc c4Prem
        (.sumOut {0, 1} (listProdExpr c4Inc m [0, 1, 2]))
        (.cast (by decide) (.sumOut {0, 1} (.mul (.factor 0 m) (.mul (.factor 1 m) (.factor 2 m))))) := fun m =>
    (GenInvTNEq.sumOut_congr {0, 1} (c4_listProd3_eq 0 1 2 m)).trans (GenInvTNEq.sumOut_cast _ {0, 1} _)
  have hcast := (hconv false).symm.trans (hp'.trans (hconv true))
  exact (GenInvTNEq.cast_move_right _ hcast).trans (GenInvTNEq.cast_inv _ _)

/-- Primitive premise swap for `RBL = ({0, 1, 3}, {0, 1})`. -/
private lemma c4_swap_RBL :
    GenInvTNEq c4Inc c4Prem
      (.sumOut {2, 3} (.mul (.factor 0 false) (.mul (.factor 1 false) (.factor 3 false))))
      (.sumOut {2, 3} (.mul (.factor 0 true) (.mul (.factor 1 true) (.factor 3 true)))) := by
  have hp := GenInvTNEq.premiseSwap_list (inc := c4Inc) (Prem := c4Prem)
    [0, 1, 3] {0, 1} (by decide) (by decide) (by decide)
  have hW : (([0, 1, 3] : List (Fin 4)).toFinset.biUnion c4Inc) \ {0, 1} = {2, 3} := by decide
  have hp' := c4_sumOut_eq_of_set_eq hW hp
  have hconv : ∀ m : Bool,
      GenInvTNEq c4Inc c4Prem
        (.sumOut {2, 3} (listProdExpr c4Inc m [0, 1, 3]))
        (.cast (by decide) (.sumOut {2, 3} (.mul (.factor 0 m) (.mul (.factor 1 m) (.factor 3 m))))) := fun m =>
    (GenInvTNEq.sumOut_congr {2, 3} (c4_listProd3_eq 0 1 3 m)).trans (GenInvTNEq.sumOut_cast _ {2, 3} _)
  have hcast := (hconv false).symm.trans (hp'.trans (hconv true))
  exact (GenInvTNEq.cast_move_right _ hcast).trans (GenInvTNEq.cast_inv _ _)

/-- Bridge `fullExpr c4Inc m ≈ c4State (.factor 0 m) m m m`. -/
private lemma c4_fullExpr_eq_state (m : Bool) :
    GenInvTNEq c4Inc c4Prem (fullExpr c4Inc m) (c4State (.factor 0 m) m m m) := by
  unfold fullExpr subExpr c4State
  have hf := GenInvTNEq.finsetProdExpr_eq_listProd (inc := c4Inc) (Prem := c4Prem)
    (Finset.univ : Finset (Fin 4)) m [0, 1, 2, 3] (by decide) (by decide)
  have h4 := c4_listProd4_eq 0 1 2 3 m
  have hprod : GenInvTNEq c4Inc c4Prem
      (finsetProdExpr c4Inc Finset.univ m)
      (.cast (by decide) (.mul (.factor 0 m) (.mul (.factor 1 m) (.mul (.factor 2 m) (.factor 3 m))))) :=
    hf.trans ((GenInvTNEq.cast_congr _ h4).trans (GenInvTNEq.cast_cast _ _ _))
  have hU : (Finset.univ : Finset (Fin 4)).biUnion c4Inc = Finset.univ := by decide
  have hW : ((Finset.univ : Finset (Fin 4)).biUnion c4Inc) \ ∅ = Finset.univ := by decide
  have hs1 := GenInvTNEq.sumOut_congr (((Finset.univ : Finset (Fin 4)).biUnion c4Inc) \ ∅) hprod
  have htmp : ∀ (X Y : Finset (Fin 4)) (hXY : X = Y)
      (a b : TNExpr c4Inc X)
      (q1 : X \ (X \ ∅) = ∅) (q2 : Y \ Y = ∅),
      GenInvTNEq c4Inc c4Prem (.sumOut (X \ ∅) a) (.sumOut (X \ ∅) b) →
      GenInvTNEq c4Inc c4Prem (.cast q1 (.sumOut (X \ ∅) a))
        (.cast q2 (.sumOut Y (.cast hXY b))) := by
    intro X Y hXY a b q1 q2 hab
    subst hXY
    have hse : X \ (∅ : Finset (Fin 4)) = X := Finset.sdiff_empty
    have h1 := c4_sumOut_eq_of_set_eq hse hab
    have h2 : GenInvTNEq c4Inc c4Prem (.cast q1 (.sumOut (X \ ∅) a)) (.cast q2 (.sumOut X a)) := by
      generalize_proofs
      revert q1
      rw [hse]
      intro q1
      exact GenInvTNEq.refl _
    exact h2.trans (GenInvTNEq.cast_congr q2 (h1.trans
      (GenInvTNEq.sumOut_congr X (GenInvTNEq.cast_rfl b).symm)))
  have hstep := htmp _ _ hU _ _ (Finset.sdiff_sdiff_eq_self (Finset.empty_subset _)) (by decide) hs1
  exact hstep.trans (GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _ (GenInvTNEq.cast_cast _ _ _)))

/-- Reorder `c4State eL mR mA mB` to group `(eL, A)` on the left and `(R, B)` on the right. -/
private lemma c4_group_LA (eL : TNExpr c4Inc (c4Inc 0)) (mR mA mB : Bool) :
    GenInvTNEq c4Inc c4Prem (c4State eL mR mA mB)
      (.cast (by decide) (.sumOut Finset.univ
        (.cast (by decide : (c4Inc 0 ∪ c4Inc 2) ∪ (c4Inc 1 ∪ c4Inc 3) = Finset.univ)
          (.mul (.mul eL (.factor 2 mA)) (.mul (.factor 1 mR) (.factor 3 mB)))))) := by
  unfold c4State
  -- Swap `R` and `A` inside `R * (A * B)`, then reassociate `eL * (A * (R * B))` -> `(eL * A) * (R * B)`
  have h1 := GenInvTNEq.mul_swap_left (inc := c4Inc) (Prem := c4Prem)
    (.factor 1 mR) (.factor 2 mA) (.factor 3 mB)
  have h2 := (GenInvTNEq.mul_congr (GenInvTNEq.refl eL) h1).trans
    (GenInvTNEq.mul_cast_right _ eL _)
  have h3 := GenInvTNEq.mul_assoc_symm (inc := c4Inc) (Prem := c4Prem)
    eL (.factor 2 mA) (.mul (.factor 1 mR) (.factor 3 mB))
  have hall := h2.trans ((GenInvTNEq.cast_congr _ h3).trans (GenInvTNEq.cast_cast _ _ _))
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _)))

/-- Reorder `c4State eL mR mA mB` to group `(eL, R, B)` on the left and `A` on the right. -/
private lemma c4_group_RBL (eL : TNExpr c4Inc (c4Inc 0)) (mR mA mB : Bool) :
    GenInvTNEq c4Inc c4Prem (c4State eL mR mA mB)
      (.cast (by decide) (.sumOut Finset.univ
        (.cast (by decide : (c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 3)) ∪ c4Inc 2 = Finset.univ)
          (.mul (.mul eL (.mul (.factor 1 mR) (.factor 3 mB))) (.factor 2 mA))))) := by
  unfold c4State
  -- In `eL * (R * (A * B))`: swap `A` and `B` -> `R * (B * A)` -> `(R * B) * A`, then reassociate!
  have hAB := GenInvTNEq.mul_comm (inc := c4Inc) (Prem := c4Prem) (.factor 2 mA) (.factor 3 mB)
  have hR1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl (.factor 1 mR)) hAB).trans
    (GenInvTNEq.mul_cast_right _ (.factor 1 mR) _)
  have hR2 := GenInvTNEq.mul_assoc_symm (inc := c4Inc) (Prem := c4Prem)
    (.factor 1 mR) (.factor 3 mB) (.factor 2 mA)
  have hR := hR1.trans ((GenInvTNEq.cast_congr _ hR2).trans (GenInvTNEq.cast_cast _ _ _))
  have hL1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl eL) hR).trans
    (GenInvTNEq.mul_cast_right _ eL _)
  have hL2 := GenInvTNEq.mul_assoc_symm (inc := c4Inc) (Prem := c4Prem)
    eL (.mul (.factor 1 mR) (.factor 3 mB)) (.factor 2 mA)
  have hall := hL1.trans ((GenInvTNEq.cast_congr _ hL2).trans (GenInvTNEq.cast_cast _ _ _))
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _)))

/-- Reorder `c4State eL mR mA mB` to group `(eL, R, A)` on the left and `B` on the right. -/
private lemma c4_group_LAR (eL : TNExpr c4Inc (c4Inc 0)) (mR mA mB : Bool) :
    GenInvTNEq c4Inc c4Prem (c4State eL mR mA mB)
      (.cast (by decide) (.sumOut Finset.univ
        (.cast (by decide : (c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 2)) ∪ c4Inc 3 = Finset.univ)
          (.mul (.mul eL (.mul (.factor 1 mR) (.factor 2 mA))) (.factor 3 mB))))) := by
  unfold c4State
  have hR := GenInvTNEq.mul_assoc_symm (inc := c4Inc) (Prem := c4Prem)
    (.factor 1 mR) (.factor 2 mA) (.factor 3 mB)
  have hL1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl eL) hR).trans
    (GenInvTNEq.mul_cast_right _ eL _)
  have hL2 := GenInvTNEq.mul_assoc_symm (inc := c4Inc) (Prem := c4Prem)
    eL (.mul (.factor 1 mR) (.factor 2 mA)) (.factor 3 mB)
  have hall := hL1.trans ((GenInvTNEq.cast_congr _ hL2).trans (GenInvTNEq.cast_cast _ _ _))
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _)))

/-- Reorder `c4State eL mR mA mB` to group `(R, A)` on the left and `(eL, B)` on the right. -/
private lemma c4_group_AR (eL : TNExpr c4Inc (c4Inc 0)) (mR mA mB : Bool) :
    GenInvTNEq c4Inc c4Prem (c4State eL mR mA mB)
      (.cast (by decide) (.sumOut Finset.univ
        (.cast (by decide : (c4Inc 1 ∪ c4Inc 2) ∪ (c4Inc 0 ∪ c4Inc 3) = Finset.univ)
          (.mul (.mul (.factor 1 mR) (.factor 2 mA)) (.mul eL (.factor 3 mB)))))) := by
  unfold c4State
  have hR := GenInvTNEq.mul_assoc_symm (inc := c4Inc) (Prem := c4Prem)
    (.factor 1 mR) (.factor 2 mA) (.factor 3 mB)
  have hL1 := (GenInvTNEq.mul_congr (GenInvTNEq.refl eL) hR).trans
    (GenInvTNEq.mul_cast_right _ eL _)
  have hL2 := GenInvTNEq.mul_swap_left (inc := c4Inc) (Prem := c4Prem)
    eL (.mul (.factor 1 mR) (.factor 2 mA)) (.factor 3 mB)
  have hall := hL1.trans ((GenInvTNEq.cast_congr _ hL2).trans (GenInvTNEq.cast_cast _ _ _))
  exact GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_congr _
    ((GenInvTNEq.cast_congr _ hall).trans (GenInvTNEq.cast_cast _ _ _)))

/-- Step helper 1: flip `LA(L', A)` inside the right arm of `c4ExpL`! -/
private lemma c4_step_LA_right (mL mR mB : Bool) :
    GenInvTNEq c4Inc c4Prem
      (c4State (c4ExpL mL false) mR false mB)
      (c4State (c4ExpL mL true) mR true mB) := by
  have hlocal : GenInvTNEq c4Inc c4Prem
      (.sumOut {0} (.mul (c4ExpL mL false) (.factor 2 false)))
      (.sumOut {0} (.mul (c4ExpL mL true) (.factor 2 true))) := by
    have hpull : ∀ m : Bool,
        GenInvTNEq c4Inc c4Prem
          (.sumOut {0} (.mul (c4ExpL mL m) (.factor 2 m)))
          (.cast (by decide)
            (.genInvContr (R := {3}) (C := {0}) (S₁ := {3}) (S₂ := {1})
              (by decide) (by decide) (by decide) (by decide)
              (c4FacL mL) (c4FacL false)
              (.cast (by decide) (.sumOut {0} (.mul (.factor 0 m) (.factor 2 m)))))) := by
      intro m
      unfold c4ExpL
      have hm1 := GenInvTNEq.mul_cast_left (inc := c4Inc) (Prem := c4Prem)
        (by decide : ({3} : Finset (Fin 4)) ∪ {0} = c4Inc 0)
        (.genInvContr (R := {3}) (C := {0}) (S₁ := {3}) (S₂ := {0})
          (by decide) (by decide) (by decide) (by decide) (c4FacL mL) (c4FacL false) (c4FacL m))
        (.factor 2 m)
      have hm2 := GenInvTNEq.genInv_mul_right (inc := c4Inc) (Prem := c4Prem)
        (S₁ := {3}) (S₂ := {0}) (V := c4Inc 2) (R := {3}) (C := {0})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (c4FacL mL) (c4FacL false) (c4FacL m) (.factor 2 m)
      have hmstep := hm1.trans ((GenInvTNEq.cast_congr _ hm2).trans (GenInvTNEq.cast_cast _ _ _))
      have hcast1 := c4_genInvContr_cast_S2 (S₁ := {3})
        (S₂ := ({0} : Finset (Fin 4)) ∪ c4Inc 2) (S₂' := {0, 1}) (R := {3}) (C := {0})
        (T := c4Inc 0 ∪ c4Inc 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (c4FacL mL) (c4FacL false)
        (.cast (Finset.union_assoc {3} {0} (c4Inc 2)) (.mul (c4FacL m) (.factor 2 m)))
      have hin1 : GenInvTNEq c4Inc c4Prem (S := ({3} : Finset (Fin 4)) ∪ {0, 1})
          (.cast (by decide) (.cast (Finset.union_assoc {3} {0} (c4Inc 2)) (.mul (c4FacL m) (.factor 2 m))))
          (.cast (by decide) (.mul (.factor 0 m) (.factor 2 m))) := by
        unfold c4FacL
        exact (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_left _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
      have hm := (hmstep.trans hcast1).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
          (GenInvTNEq.refl _) (GenInvTNEq.refl _) hin1))
      have hs1 := (GenInvTNEq.sumOut_congr {0} hm).trans (GenInvTNEq.sumOut_cast _ {0} _)
      have hs2 := GenInvTNEq.genInv_sumOut_right (inc := c4Inc) (Prem := c4Prem)
        (S₁ := {3}) (S₂ := {0, 1}) (R := {3}) (C := {0})
        (by decide) (by decide) (by decide) (by decide) {0} (by decide) (by decide)
        (c4FacL mL) (c4FacL false)
        (.cast (by decide : c4Inc 0 ∪ c4Inc 2 = ({3} : Finset (Fin 4)) ∪ {0, 1}) (.mul (.factor 0 m) (.factor 2 m)))
      have hsstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
      have hcast2 := c4_genInvContr_cast_S2 (S₁ := {3})
        (S₂ := ({0, 1} : Finset (Fin 4)) \ {0}) (S₂' := {1}) (R := {3}) (C := {0})
        (T := (c4Inc 0 ∪ c4Inc 2) \ {0})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (c4FacL mL) (c4FacL false)
        (.cast (by decide : (({3} : Finset (Fin 4)) ∪ {0, 1}) \ {0} = ({3} : Finset (Fin 4)) ∪ ({0, 1} \ {0}))
          (.sumOut {0} (.cast (by decide : c4Inc 0 ∪ c4Inc 2 = ({3} : Finset (Fin 4)) ∪ {0, 1})
            (.mul (.factor 0 m) (.factor 2 m)))))
      have hin2 : GenInvTNEq c4Inc c4Prem (S := ({3} : Finset (Fin 4)) ∪ {1})
          (.cast (by decide)
            (.cast (by decide : (({3} : Finset (Fin 4)) ∪ {0, 1}) \ {0} = ({3} : Finset (Fin 4)) ∪ ({0, 1} \ {0}))
              (.sumOut {0} (.cast (by decide : c4Inc 0 ∪ c4Inc 2 = ({3} : Finset (Fin 4)) ∪ {0, 1})
                (.mul (.factor 0 m) (.factor 2 m))))))
          (.cast (by decide) (.sumOut {0} (.mul (.factor 0 m) (.factor 2 m)))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ {0} _)).trans (GenInvTNEq.cast_cast _ _ _))
      exact (hsstep.trans hcast2).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
          (GenInvTNEq.refl _) (GenInvTNEq.refl _) hin2))
    exact (hpull false).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_congr _ c4_swap_LA))).trans
        (hpull true).symm)
  exact (c4_group_LA _ mR false mB).trans
    ((c4_sumOut_univ_local_left (by decide) {0} (by decide) _ hlocal).trans
      (c4_group_LA _ mR true mB).symm)

/-- Step helper 2: flip `RBL(R, B, L)` inside the left arm of `c4ExpL`! -/
private lemma c4_step_RBL_left (mL' mA : Bool) :
    GenInvTNEq c4Inc c4Prem
      (c4State (c4ExpL false mL') false mA false)
      (c4State (c4ExpL true mL') true mA true) := by
  have hlocal : GenInvTNEq c4Inc c4Prem
      (.sumOut {2, 3} (.mul (c4ExpL false mL') (.mul (.factor 1 false) (.factor 3 false))))
      (.sumOut {2, 3} (.mul (c4ExpL true mL') (.mul (.factor 1 true) (.factor 3 true)))) := by
    have hpull : ∀ m : Bool,
        GenInvTNEq c4Inc c4Prem
          (.sumOut {2, 3} (.mul (c4ExpL m mL') (.mul (.factor 1 m) (.factor 3 m))))
          (.cast (by decide)
            (.genInvContr (R := {3}) (C := {0}) (S₁ := {1}) (S₂ := {0})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.sumOut {2, 3} (.mul (.factor 0 m) (.mul (.factor 1 m) (.factor 3 m)))))
              (c4FacL false) (c4FacL mL'))) := by
      intro m
      set rb : TNExpr c4Inc (c4Inc 1 ∪ c4Inc 3) := .mul (.factor 1 m) (.factor 3 m)
      have hcomm := GenInvTNEq.mul_comm (inc := c4Inc) (Prem := c4Prem) (c4ExpL m mL') rb
      have hm0 : GenInvTNEq c4Inc c4Prem (.mul rb (c4ExpL m mL'))
          (.cast (by decide)
            (.genInvContr (R := {3}) (C := {0}) (S₁ := {1, 2, 3}) (S₂ := {0})
              (by decide) (by decide) (by decide) (by decide)
              (.cast (by decide) (.mul (.factor 0 m) rb))
              (c4FacL false) (c4FacL mL'))) := by
        unfold c4ExpL
        have hm1 := GenInvTNEq.mul_cast_right (inc := c4Inc) (Prem := c4Prem)
          (by decide : ({3} : Finset (Fin 4)) ∪ {0} = c4Inc 0) rb
          (.genInvContr (R := {3}) (C := {0}) (S₁ := {3}) (S₂ := {0})
            (by decide) (by decide) (by decide) (by decide) (c4FacL m) (c4FacL false) (c4FacL mL'))
        have hm2 := GenInvTNEq.genInv_mul_left (inc := c4Inc) (Prem := c4Prem)
          (U := c4Inc 1 ∪ c4Inc 3) (S₁ := {3}) (S₂ := {0}) (R := {3}) (C := {0})
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rb (c4FacL m) (c4FacL false) (c4FacL mL')
        have hmstep := hm1.trans ((GenInvTNEq.cast_congr _ hm2).trans (GenInvTNEq.cast_cast _ _ _))
        have hcast1 := c4_genInvContr_cast_S1 (S₁ := (c4Inc 1 ∪ c4Inc 3) ∪ {3}) (S₁' := {1, 2, 3})
          (S₂ := {0}) (R := {3}) (C := {0}) (T := (c4Inc 1 ∪ c4Inc 3) ∪ c4Inc 0)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (.cast (Finset.union_assoc (c4Inc 1 ∪ c4Inc 3) {3} {0}).symm (.mul rb (c4FacL m)))
          (c4FacL false) (c4FacL mL')
        have hin1 : GenInvTNEq c4Inc c4Prem (S := ({1, 2, 3} : Finset (Fin 4)) ∪ {0})
            (.cast (by decide) (.cast (Finset.union_assoc (c4Inc 1 ∪ c4Inc 3) {3} {0}).symm (.mul rb (c4FacL m))))
            (.cast (by decide) (.mul (.factor 0 m) rb)) := by
          unfold c4FacL
          have ha := GenInvTNEq.mul_cast_right (inc := c4Inc) (Prem := c4Prem)
            (by decide : c4Inc 0 = ({3} : Finset (Fin 4)) ∪ {0}) rb (.factor 0 m)
          have hb := GenInvTNEq.mul_comm (inc := c4Inc) (Prem := c4Prem) rb (.factor 0 m)
          exact (GenInvTNEq.cast_cast _ _ _).trans
            ((GenInvTNEq.cast_congr _ (ha.trans ((GenInvTNEq.cast_congr _ hb).trans (GenInvTNEq.cast_cast _ _ _)))).trans
              (GenInvTNEq.cast_cast _ _ _))
        exact (hmstep.trans hcast1).trans
          (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
            hin1 (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
      have hm := hcomm.trans ((GenInvTNEq.cast_congr _ hm0).trans (GenInvTNEq.cast_cast _ _ _))
      have hs1 := (GenInvTNEq.sumOut_congr {2, 3} hm).trans (GenInvTNEq.sumOut_cast _ {2, 3} _)
      have hs2 := GenInvTNEq.genInv_sumOut_left (inc := c4Inc) (Prem := c4Prem)
        (S₁ := {1, 2, 3}) (S₂ := {0}) (R := {3}) (C := {0})
        (by decide) (by decide) (by decide) (by decide) {2, 3} (by decide) (by decide)
        (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 3) = ({1, 2, 3} : Finset (Fin 4)) ∪ {0}) (.mul (.factor 0 m) rb))
        (c4FacL false) (c4FacL mL')
      have hsstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
      have hcast2 := c4_genInvContr_cast_S1 (S₁ := ({1, 2, 3} : Finset (Fin 4)) \ {2, 3}) (S₁' := {1})
        (S₂ := {0}) (R := {3}) (C := {0}) (T := (c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 3)) \ {2, 3})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (.cast (by decide : (({1, 2, 3} : Finset (Fin 4)) ∪ {0}) \ {2, 3} = (({1, 2, 3} : Finset (Fin 4)) \ {2, 3}) ∪ {0})
          (.sumOut {2, 3} (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 3) = ({1, 2, 3} : Finset (Fin 4)) ∪ {0})
            (.mul (.factor 0 m) rb))))
        (c4FacL false) (c4FacL mL')
      have hin2 : GenInvTNEq c4Inc c4Prem (S := ({1} : Finset (Fin 4)) ∪ {0})
          (.cast (by decide)
            (.cast (by decide : (({1, 2, 3} : Finset (Fin 4)) ∪ {0}) \ {2, 3} = (({1, 2, 3} : Finset (Fin 4)) \ {2, 3}) ∪ {0})
              (.sumOut {2, 3} (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 3) = ({1, 2, 3} : Finset (Fin 4)) ∪ {0})
                (.mul (.factor 0 m) rb)))))
          (.cast (by decide) (.sumOut {2, 3} (.mul (.factor 0 m) rb))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ {2, 3} _)).trans (GenInvTNEq.cast_cast _ _ _))
      exact (hsstep.trans hcast2).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
          hin2 (GenInvTNEq.refl _) (GenInvTNEq.refl _)))
    exact (hpull false).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.cast_congr _ c4_swap_RBL) (GenInvTNEq.refl _) (GenInvTNEq.refl _))).trans
        (hpull true).symm)
  exact (c4_group_RBL _ false mA false).trans
    ((c4_sumOut_univ_local_left (by decide) {2, 3} (by decide) _ hlocal).trans
      (c4_group_RBL _ true mA true).symm)

/-- Step helper 3: flip `LAR(L', A, R)` inside the right arm of `c4ExpL`! -/
private lemma c4_step_LAR_right (mL mB : Bool) :
    GenInvTNEq c4Inc c4Prem
      (c4State (c4ExpL mL false) false false mB)
      (c4State (c4ExpL mL true) true true mB) := by
  have hlocal : GenInvTNEq c4Inc c4Prem
      (.sumOut {0, 1} (.mul (c4ExpL mL false) (.mul (.factor 1 false) (.factor 2 false))))
      (.sumOut {0, 1} (.mul (c4ExpL mL true) (.mul (.factor 1 true) (.factor 2 true)))) := by
    have hpull : ∀ m : Bool,
        GenInvTNEq c4Inc c4Prem
          (.sumOut {0, 1} (.mul (c4ExpL mL m) (.mul (.factor 1 m) (.factor 2 m))))
          (.cast (by decide)
            (.genInvContr (R := {3}) (C := {0}) (S₁ := {3}) (S₂ := {2})
              (by decide) (by decide) (by decide) (by decide)
              (c4FacL mL) (c4FacL false)
              (.cast (by decide) (.sumOut {0, 1} (.mul (.factor 0 m) (.mul (.factor 1 m) (.factor 2 m))))))) := by
      intro m
      set ra : TNExpr c4Inc (c4Inc 1 ∪ c4Inc 2) := .mul (.factor 1 m) (.factor 2 m)
      unfold c4ExpL
      have hm1 := GenInvTNEq.mul_cast_left (inc := c4Inc) (Prem := c4Prem)
        (by decide : ({3} : Finset (Fin 4)) ∪ {0} = c4Inc 0)
        (.genInvContr (R := {3}) (C := {0}) (S₁ := {3}) (S₂ := {0})
          (by decide) (by decide) (by decide) (by decide) (c4FacL mL) (c4FacL false) (c4FacL m))
        ra
      have hm2 := GenInvTNEq.genInv_mul_right (inc := c4Inc) (Prem := c4Prem)
        (S₁ := {3}) (S₂ := {0}) (V := c4Inc 1 ∪ c4Inc 2) (R := {3}) (C := {0})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (c4FacL mL) (c4FacL false) (c4FacL m) ra
      have hmstep := hm1.trans ((GenInvTNEq.cast_congr _ hm2).trans (GenInvTNEq.cast_cast _ _ _))
      have hcast1 := c4_genInvContr_cast_S2 (S₁ := {3})
        (S₂ := ({0} : Finset (Fin 4)) ∪ (c4Inc 1 ∪ c4Inc 2)) (S₂' := {0, 1, 2}) (R := {3}) (C := {0})
        (T := c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 2))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (c4FacL mL) (c4FacL false)
        (.cast (Finset.union_assoc {3} {0} (c4Inc 1 ∪ c4Inc 2)) (.mul (c4FacL m) ra))
      have hin1 : GenInvTNEq c4Inc c4Prem (S := ({3} : Finset (Fin 4)) ∪ {0, 1, 2})
          (.cast (by decide) (.cast (Finset.union_assoc {3} {0} (c4Inc 1 ∪ c4Inc 2)) (.mul (c4FacL m) ra)))
          (.cast (by decide) (.mul (.factor 0 m) ra)) := by
        unfold c4FacL
        exact (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.mul_cast_left _ _ _)).trans (GenInvTNEq.cast_cast _ _ _))
      have hm := (hmstep.trans hcast1).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
          (GenInvTNEq.refl _) (GenInvTNEq.refl _) hin1))
      have hs1 := (GenInvTNEq.sumOut_congr {0, 1} hm).trans (GenInvTNEq.sumOut_cast _ {0, 1} _)
      have hs2 := GenInvTNEq.genInv_sumOut_right (inc := c4Inc) (Prem := c4Prem)
        (S₁ := {3}) (S₂ := {0, 1, 2}) (R := {3}) (C := {0})
        (by decide) (by decide) (by decide) (by decide) {0, 1} (by decide) (by decide)
        (c4FacL mL) (c4FacL false)
        (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 2) = ({3} : Finset (Fin 4)) ∪ {0, 1, 2}) (.mul (.factor 0 m) ra))
      have hsstep := hs1.trans ((GenInvTNEq.cast_congr _ hs2).trans (GenInvTNEq.cast_cast _ _ _))
      have hcast2 := c4_genInvContr_cast_S2 (S₁ := {3})
        (S₂ := ({0, 1, 2} : Finset (Fin 4)) \ {0, 1}) (S₂' := {2}) (R := {3}) (C := {0})
        (T := (c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 2)) \ {0, 1})
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (c4FacL mL) (c4FacL false)
        (.cast (by decide : (({3} : Finset (Fin 4)) ∪ {0, 1, 2}) \ {0, 1} = ({3} : Finset (Fin 4)) ∪ ({0, 1, 2} \ {0, 1}))
          (.sumOut {0, 1} (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 2) = ({3} : Finset (Fin 4)) ∪ {0, 1, 2})
            (.mul (.factor 0 m) ra))))
      have hin2 : GenInvTNEq c4Inc c4Prem (S := ({3} : Finset (Fin 4)) ∪ {2})
          (.cast (by decide)
            (.cast (by decide : (({3} : Finset (Fin 4)) ∪ {0, 1, 2}) \ {0, 1} = ({3} : Finset (Fin 4)) ∪ ({0, 1, 2} \ {0, 1}))
              (.sumOut {0, 1} (.cast (by decide : c4Inc 0 ∪ (c4Inc 1 ∪ c4Inc 2) = ({3} : Finset (Fin 4)) ∪ {0, 1, 2})
                (.mul (.factor 0 m) ra)))))
          (.cast (by decide) (.sumOut {0, 1} (.mul (.factor 0 m) ra))) :=
        (GenInvTNEq.cast_cast _ _ _).trans
          ((GenInvTNEq.cast_congr _ (GenInvTNEq.sumOut_cast _ {0, 1} _)).trans (GenInvTNEq.cast_cast _ _ _))
      exact (hsstep.trans hcast2).trans
        (GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
          (GenInvTNEq.refl _) (GenInvTNEq.refl _) hin2))
    exact (hpull false).trans
      ((GenInvTNEq.cast_congr _ (GenInvTNEq.genInv_congr _ _ _ _
        (GenInvTNEq.refl _) (GenInvTNEq.refl _) (GenInvTNEq.cast_congr _ c4_swap_LAR))).trans
        (hpull true).symm)
  exact (c4_group_LAR _ false false mB).trans
    ((c4_sumOut_univ_local_left (by decide) {0, 1} (by decide) _ hlocal).trans
      (c4_group_LAR _ true true mB).symm)

/-- Step helper 4: plain 1-copy flip `AR(A, R)` outside `eL`! -/
private lemma c4_step_AR_plain (eL : TNExpr c4Inc (c4Inc 0)) (mB : Bool) :
    GenInvTNEq c4Inc c4Prem (c4State eL false false mB) (c4State eL true true mB) :=
  (c4_group_AR eL false false mB).trans
    ((c4_sumOut_univ_local_left (by decide) {1} (by decide) _ c4_swap_AR).trans
      (c4_group_AR eL true true mB).symm)

/-- Step helper 5: plain 1-copy flip `RBL(R, B, L)`! -/
private lemma c4_step_RBL_plain (mA : Bool) :
    GenInvTNEq c4Inc c4Prem
      (c4State (.factor 0 false) false mA false)
      (c4State (.factor 0 true) true mA true) :=
  (c4_group_RBL _ false mA false).trans
    ((c4_sumOut_univ_local_left (by decide) {2, 3} (by decide) _ c4_swap_RBL).trans
      (c4_group_RBL _ true mA true).symm)

/-- **Headline Theorem 5 (Minimal `C₄` 1-Block Pure Fixed-Leg `GenInvTNEq` Compilation):**
The minimal 4-site 4-edge 4-premise square-zero cycle `C₄` with scopes `{02, 12, 012, 013}`
(`{LA, AR, LAR, RBL}`) compiles into a literal 1-block pure fixed-leg `GenInvTNEq` derivation
expanding the unobserved site `0 = L` (zero `ofEq`, zero fresh legs, zero subtraction). -/
theorem c4_fourPremise_genInvTNEq :
    GenInvTNEq c4Inc c4Prem (fullExpr c4Inc false) (fullExpr c4Inc true) :=
  (c4_fullExpr_eq_state false)
  |>.trans (c4State_congr c4_expL_self.symm)
  |>.trans (c4_step_LA_right false false false)
  |>.trans (c4_step_RBL_left true true)
  |>.trans (c4_step_LAR_right true true).symm
  |>.trans (c4_step_AR_plain (c4ExpL true false) true)
  |>.trans (c4_step_RBL_left false true).symm
  |>.trans (c4State_congr c4_expL_self)
  |>.trans (c4_step_RBL_plain true)
  |>.trans (c4_fullExpr_eq_state true).symm

/-- `GenInvTNProof` packaging of `c4_fourPremise_genInvTNEq`. -/
theorem c4_genInvTNProof : GenInvTNProof c4Inc c4Prem :=
  .ofEq c4_fourPremise_genInvTNEq

/-- Unconditional all-finite-domain signed real hypergraph entailment on `C₄`. -/
theorem c4_hyperTNEntails : HyperTNEntails c4Inc c4Prem :=
  c4_genInvTNProof.sound

/-- Unconditional all-finite-domain entailment on `C₄` over EVERY field `K`. -/
theorem c4_hyperTNEntailsK (K : Type) [Field K] : HyperTNEntailsK K c4Inc c4Prem :=
  genInvTNEq_to_hyperTNEntailsK c4_fourPremise_genInvTNEq K

/-- Automatic Boolean entailment on `C₄` at every finite nonempty leg-domain shape with
`∏ l, |Dom l| ≤ 8` (combining `c4_fourPremise_genInvTNEq` with Theorem 2B). -/
theorem c4_boolean_sound_prod_le_eight
    (Dom : Fin 4 → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)] [∀ l, Nonempty (Dom l)]
    (hProd : ∏ l : Fin 4, Fintype.card (Dom l) ≤ 8)
    (T₁ T₂ : ∀ e : Fin 4, HNTensorS BoolSR Dom (c4Inc e))
    (hPrem : ∀ p ∈ c4Prem, evalSubTNS c4Inc T₁ p.1 p.2 = evalSubTNS c4Inc T₂ p.1 p.2) :
    evalFullTNS c4Inc T₁ ∅ = evalFullTNS c4Inc T₂ ∅ :=
  GenInvTNEq.evalFullTNS_eq_boolean_prod_le_eight c4_fourPremise_genInvTNEq hProd hPrem

end C4PureGenInv

end MinimalC4Compilation

end BooleanSoundnessAndZeroSubTrace
end R19
end Causality
