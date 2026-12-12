import Causality.TCDiamondCompleteClasses
import Causality.TCK10Frontier

/-!
# Complete Decidability & `DupBlockOpSwap` Completeness for ALL `k ≤ 4` Diamonds
(`TCDiamondK4Complete`)

This module resolves Goal 2C exhaustively for all arbitrary 2-layer diamond hypergraphs of arity
`1 ≤ k ≤ 4` (all `65,536` labeled `k = 4` families / `2,040` non-isomorphic nonempty-set classes
across `k = 1..4`, plus arbitrary families containing `∅`):

## Headline Results (zero `sorry`, zero `native_decide`, standard axioms only)
1. **Structural lemmas for `pathOK` (`dupPathCalculus`) at every arity `k`:**
   - `pathOK_mono`: monotonicity of `pathOK` under family inclusion `famOf k F₀ ⊆ famOf k F`;
   - `pathOK_perm`: wire-permutation equivariance under any `σ : Equiv.Perm (Fin k)`;
   - `pathOK_of_empty_mem`: universal 2-step `DupBlockOpSwap` certificate whenever `∅ ∈ famOf k F`.
2. **Exact classification of all `k = 1, 2, 3, 4` diamond families:**
   - `k = 1, 2`: every `∅ ∉ ℱ` family is refuted by `vBS` (`vbsTableOK_sound`);
   - `k = 3`: every `∅ ∉ ℱ` family either contains a wire-permutation of `{{0},{1},{0,1},{2}}`
     (10-step `pathOK` certificate) or is contained in a wire-permutation of `F3_no0` or `F3_odd`
     (both `vBS`-refuted);
   - `k = 4`: a 154-leaf binary decision tree `tree4` (verified in the kernel by `decide +kernel`)
     partitions all `2^15 = 32,768` nonempty-set families into:
     * 5 minimal ID orbits (`1e`, `16a`, `198`, `254`, `8196`), each certified by an explicit
       Level-9 `CertC` path (10–21 steps, zero `DUP` moves);
     * 9 maximal non-ID orbits: 6 `vBS` 162-bit tables (`6996`, `8116`, `9696`, `98e6`, `eeee`,
       `feea`) verified by `vbsTableOK_sound`, plus the 3 Lean-proved maximal obstructions
       `F4_M1`, `F4_M2`, `F4_M3` (`M1/M2/M3_not_PGIdentifiable`) transported by
       `TCK10Frontier.diamond_not_PGIdentifiable_of_equiv`.
3. **Genuine Mathlib-computable `CompleteOn` and unconditional `Δ₁⁰` decidability on `PGCode`:**
   - `diamond_le4_PGIdentifiable_iff_dupPath`: for all `1 ≤ k ≤ 4` and arbitrary `ℱ`,
     `PGIdentifiable ↔ DupBlockOpSwap` reachability;
   - `dupPathCalculus_completeOn_le4 : CompleteOn dupPathCalculus IsDiamondLe4Code`;
   - `diamondFullCalculus_completeOn_le4 : CompleteOn diamondFullCalculus IsDiamondLe4Code`;
   - `diamondLe4Decide : PGCode → Bool` (`Primrec`), exact on `IsDiamondLe4Code`;
   - `diamondLe4_isDelta01 : IsDelta01 (fun c => IsDiamondLe4Code c ∧ PGIdentifiableCode c)`
     (unconditional, no `TSOracle`).
-/

set_option autoImplicit false

namespace Causality
namespace TCDiamondK4Complete

open CausalModel TCInfiniteHierarchy TCFourierObstruction TCHorizonComputable
open TCDichotomyAndLinearGenInv TCDiamondDecideExt TCDiamondCodeCalculus
open TCDiamondCompleteClasses TCDiamondGeneral TCDiamondComplete TCK10Frontier
open TCDupBlockOpSwap TCComputabilityRestored

/-! ## 1. Monotonicity, Wire-Permutation Equivariance, and `∅ ∈ ℱ` for `pathOK` -/

section PathStructural

/-- Monotonicity of `memFL` under family inclusion `famOf k F₀ ⊆ famOf k F`. -/
theorem memFL_mono {k : ℕ} {F₀ F : List (List ℕ)}
    (hsub : ∀ S, S ∈ famOf k F₀ → S ∈ famOf k F) {S : List ℕ}
    (h : memFL k F₀ S = true) : memFL k F S = true :=
  memFL_iff.mpr (hsub _ (memFL_iff.mp h))

theorem stepOK_mono {k : ℕ} {F₀ F : List (List ℕ)}
    (hsub : ∀ S, S ∈ famOf k F₀ → S ∈ famOf k F)
    {s s' : StC} {lab : LabC} (h : stepOK k F₀ s lab s' = true) :
    stepOK k F s lab s' = true := by
  have hm : ∀ S, memFL k F₀ S = true → memFL k F S = true := fun S hS => memFL_mono hsub hS
  simp only [stepOK, chkSet, chkLayer, chkSetA, chkSetB, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, ⟨⟨⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1.1.1, h.2.1.1.1.1.1.1.1.2⟩,
      h.2.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.2⟩, h.2.1.1.1.1.2⟩, hm _ h.2.1.1.1.2⟩, h.2.1.1.2⟩,
      h.2.1.2⟩, h.2.2⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      ⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1, h.2.1.1.1.1.1.2⟩, h.2.1.1.1.1.2⟩, h.2.1.1.1.2⟩, h.2.1.1.2⟩,
        hm _ h.2.1.2⟩, h.2.2⟩⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      ⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1, h.2.1.1.1.1.1.2⟩, h.2.1.1.1.1.2⟩, h.2.1.1.1.2⟩, h.2.1.1.2⟩,
        hm _ h.2.1.2⟩, h.2.2⟩⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      ⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1, h.2.1.1.1.1.1.2⟩, h.2.1.1.1.1.2⟩, h.2.1.1.1.2⟩, h.2.1.1.2⟩,
        hm _ h.2.1.2⟩, h.2.2⟩⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      ⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1, h.2.1.1.1.1.1.2⟩, h.2.1.1.1.1.2⟩, h.2.1.1.1.2⟩, h.2.1.1.2⟩,
        hm _ h.2.1.2⟩, h.2.2⟩⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1.1.1.1.1.1.1, h.2.1.1.1.1.1.1.1.1.1.1.1.2⟩,
        h.2.1.1.1.1.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.1.1.1.2⟩,
        h.2.1.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.2⟩, hm _ h.2.1.1.1.1.2⟩,
        h.2.1.1.1.2⟩, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.2.1.1.1.1.1.1.1.1.1.1.1.1, h.2.1.1.1.1.1.1.1.1.1.1.1.2⟩,
        h.2.1.1.1.1.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.1.1.1.2⟩,
        h.2.1.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.1.2⟩, h.2.1.1.1.1.1.2⟩, hm _ h.2.1.1.1.1.2⟩,
        h.2.1.1.1.2⟩, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))

private theorem foldl_runStep_mono {k : ℕ} {F₀ F : List (List ℕ)}
    (hsub : ∀ S, S ∈ famOf k F₀ → S ∈ famOf k F) :
    ∀ (cert : CertC) (b : Bool) (s0 : StC),
      (cert.foldl (runStep k F₀) (b, s0)).1 = true →
      (cert.foldl (runStep k F) (b, s0)).1 = true ∧
      (cert.foldl (runStep k F) (b, s0)).2 = (cert.foldl (runStep k F₀) (b, s0)).2 := by
  intro cert
  induction cert with
  | nil => intro b s0 h; exact ⟨h, rfl⟩
  | cons x rest ih =>
    intro b s0 h
    simp only [List.foldl_cons, runStep] at h ⊢
    have hstep0 : (b && stepOK k F₀ s0 x.1 x.2) = true :=
      (foldl_runStep_sound k F₀ rest _ _ h).1
    rw [Bool.and_eq_true] at hstep0
    have hstep1 : (b && stepOK k F s0 x.1 x.2) = true := by
      rw [Bool.and_eq_true]; exact ⟨hstep0.1, stepOK_mono hsub hstep0.2⟩
    have h' : (rest.foldl (runStep k F₀) (true, x.2)).1 = true := by
      rwa [show (b && stepOK k F₀ s0 x.1 x.2) = true from Bool.and_eq_true _ _ |>.mpr hstep0] at h
    rw [hstep1, show (b && stepOK k F₀ s0 x.1 x.2) = true from Bool.and_eq_true _ _ |>.mpr hstep0]
    exact ih true x.2 h'

/-- **Monotonicity of `pathOK`**: any valid path for `F₀` remains valid for any superset `F`. -/
theorem pathOK_mono {k : ℕ} {F₀ F : List (List ℕ)}
    (hsub : ∀ S, S ∈ famOf k F₀ → S ∈ famOf k F) {cert : CertC}
    (h : pathOK k F₀ cert = true) : pathOK k F cert = true := by
  simp only [pathOK, runL, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := foldl_runStep_mono hsub cert true startC h.1
  exact ⟨h1, h2 ▸ h.2⟩

/-! ### Wire-permutation equivariance of `pathOK` -/

/-- Apply wire permutation `σ : Equiv.Perm (Fin k)` to a raw list of wire indices. -/
def permL (k : ℕ) (σ : Equiv.Perm (Fin k)) (l : List ℕ) : List ℕ :=
  l.map (fun j => if h : j < k then (σ ⟨j, h⟩).val else j)

theorem memL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : List ℕ) {i : ℕ} (hi : i < k) :
    memL (permL k σ l) i = memL l (σ.symm ⟨i, hi⟩).val := by
  apply Bool.eq_iff_iff.mpr
  simp only [memL_eq_true, permL, List.mem_map]
  constructor
  · rintro ⟨j, hj, hEq⟩
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte] at hEq
      have hfin : σ ⟨j, hjk⟩ = ⟨i, hi⟩ := Fin.ext hEq
      have hjs : (⟨j, hjk⟩ : Fin k) = σ.symm ⟨i, hi⟩ := (Equiv.eq_symm_apply σ).mpr hfin
      have : j = (σ.symm ⟨i, hi⟩).val := congrArg Fin.val hjs
      rwa [← this]
    · simp only [hjk, ↓reduceDIte] at hEq
      omega
  · intro hmem
    refine ⟨(σ.symm ⟨i, hi⟩).val, hmem, ?_⟩
    simp [(σ.symm ⟨i, hi⟩).isLt]

theorem codeFinset_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : List ℕ) :
    codeFinset k (permL k σ l) = (codeFinset k l).map σ.toEmbedding := by
  ext i
  simp only [mem_codeFinset, Finset.mem_map, Equiv.toEmbedding_apply, ← memL_eq_true,
    memL_permL σ l i.isLt]
  constructor
  · intro h
    exact ⟨σ.symm i, h, σ.apply_symm_apply i⟩
  · rintro ⟨j, hj, rfl⟩
    simpa using hj

theorem famOf_map_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : List (List ℕ)) :
    famOf k (F.map (permL k σ)) = (famOf k F).image (fun S => S.map σ.toEmbedding) := by
  ext S
  simp only [mem_famOf_iff, Finset.mem_image, List.mem_map]
  constructor
  · rintro ⟨l', ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨codeFinset k l, ⟨l, hl, rfl⟩, (codeFinset_permL σ l).symm⟩
  · rintro ⟨T, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨permL k σ l, ⟨l, hl, rfl⟩, codeFinset_permL σ l⟩

private theorem setEqL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b : List ℕ) :
    setEqL k (permL k σ a) (permL k σ b) = setEqL k a b := by
  apply Bool.eq_iff_iff.mpr
  rw [setEqL_iff, setEqL_iff, codeFinset_permL, codeFinset_permL]
  exact Finset.map_inj

private theorem disjL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b : List ℕ) :
    disjL k (permL k σ a) (permL k σ b) = disjL k a b := by
  apply Bool.eq_iff_iff.mpr
  rw [disjL_iff, disjL_iff, codeFinset_permL, codeFinset_permL]
  exact Finset.disjoint_map σ.toEmbedding

private theorem subL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (a b : List ℕ) :
    subL k (permL k σ a) (permL k σ b) = subL k a b := by
  apply Bool.eq_iff_iff.mpr
  rw [subL_iff, subL_iff, codeFinset_permL, codeFinset_permL]
  exact Finset.map_subset_map

private theorem uniL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (l : List ℕ) (a : Bool) :
    uniL k (permL k σ l) a = uniL k l a := by
  apply Bool.eq_iff_iff.mpr
  simp only [uniL, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i hi
    have := h (σ ⟨i, hi⟩).val (σ ⟨i, hi⟩).isLt
    rw [memL_permL σ l (σ ⟨i, hi⟩).isLt] at this
    simpa using this
  · intro h i hi
    rw [memL_permL σ l hi]
    exact h (σ.symm ⟨i, hi⟩).val (σ.symm ⟨i, hi⟩).isLt

private theorem onSL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (S l : List ℕ) (w : Bool) :
    onSL k (permL k σ S) (permL k σ l) w = onSL k S l w := by
  apply Bool.eq_iff_iff.mpr
  simp only [onSL, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · intro h i hi
    have := h (σ ⟨i, hi⟩).val (σ ⟨i, hi⟩).isLt
    rw [memL_permL σ S (σ ⟨i, hi⟩).isLt, memL_permL σ l (σ ⟨i, hi⟩).isLt] at this
    simpa using this
  · intro h i hi
    rw [memL_permL σ S hi, memL_permL σ l hi]
    exact h (σ.symm ⟨i, hi⟩).val (σ.symm ⟨i, hi⟩).isLt

private theorem flipL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : List ℕ) (w : Bool)
    (l l' : List ℕ) :
    flipL k (permL k σ S) w (permL k σ l) (permL k σ l') = flipL k S w l l' := by
  apply Bool.eq_iff_iff.mpr
  simp only [flipL, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro h i hi
    have := h (σ ⟨i, hi⟩).val (σ ⟨i, hi⟩).isLt
    rw [memL_permL σ S (σ ⟨i, hi⟩).isLt, memL_permL σ l (σ ⟨i, hi⟩).isLt,
      memL_permL σ l' (σ ⟨i, hi⟩).isLt] at this
    simpa using this
  · intro h i hi
    rw [memL_permL σ S hi, memL_permL σ l hi, memL_permL σ l' hi]
    exact h (σ.symm ⟨i, hi⟩).val (σ.symm ⟨i, hi⟩).isLt

def permActC (k : ℕ) (σ : Equiv.Perm (Fin k)) (act : ActC) : ActC :=
  act.map (fun p => (permL k σ p.1, p.2))

def permRootC (k : ℕ) (σ : Equiv.Perm (Fin k)) (r : RootC) : RootC :=
  (permL k σ r.1, r.2.1, permL k σ r.2.2.1, r.2.2.2.1, permL k σ r.2.2.2.2)

def permStC (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : StC) : StC :=
  (s.1, permRootC k σ s.2.1, s.2.2.1, permActC k σ s.2.2.2)

def permLabC (k : ℕ) (σ : Equiv.Perm (Fin k)) (lab : LabC) : LabC :=
  (lab.1, permL k σ lab.2.1, lab.2.2)

def permCertC (k : ℕ) (σ : Equiv.Perm (Fin k)) (cert : CertC) : CertC :=
  cert.map (fun p => (permLabC k σ p.1, permStC k σ p.2))

private theorem actDisjL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : List ℕ) (act : ActC) :
    actDisjL k (permL k σ S) (permActC k σ act) = actDisjL k S act := by
  simp only [actDisjL, permActC, List.all_map]
  congr 1; funext p; exact disjL_permL σ S p.1

private theorem memFL_permL {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : List (List ℕ)) (S : List ℕ) :
    memFL k (F.map (permL k σ)) (permL k σ S) = memFL k F S := by
  simp only [memFL, List.any_map]
  congr 1; funext l; exact setEqL_permL σ l S

private theorem permActC_getD {k : ℕ} (σ : Equiv.Perm (Fin k)) (act : ActC) (j : ℕ) :
    (permActC k σ act).getD j dfltA =
      (permL k σ (act.getD j dfltA).1, (act.getD j dfltA).2) := by
  simp only [permActC, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases act[j]? with
  | none => rfl
  | some p => rfl

private theorem permActC_tail {k : ℕ} (σ : Equiv.Perm (Fin k)) (act : ActC) :
    (permActC k σ act).tail = permActC k σ act.tail := by
  cases act <;> rfl

theorem stepOK_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : List (List ℕ))
    {s s' : StC} {lab : LabC} (h : stepOK k F s lab s' = true) :
    stepOK k (F.map (permL k σ)) (permStC k σ s) (permLabC k σ lab) (permStC k σ s') = true := by
  have hEqRoot : ∀ a b, a = b → permRootC k σ a = permRootC k σ b := fun _ _ h => h ▸ rfl
  have hEqAct : ∀ a b, a = b → permActC k σ a = permActC k σ b := fun _ _ h => h ▸ rfl
  have hEqL : ∀ a b, a = b → permL k σ a = permL k σ b := fun _ _ h => h ▸ rfl
  simp only [stepOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [permLabC] at ⊢
  rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ |
    ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ |
    ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩
  · left; refine ⟨h0, ?_⟩
    simp only [chkK12, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stW, stAct, uniL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
      h.1.1.2⟩, h.1.2⟩, hEqAct _ _ h.2⟩
  · right; left; refine ⟨h0, ?_⟩
    simp only [chkK21, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stW, stAct, uniL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩,
      h.1.1.2⟩, h.1.2⟩, hEqAct _ _ h.2⟩
  · right; right; left; refine ⟨h0, ?_⟩
    simp only [chkAdj, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, stDup, stRoot, stW, stAct, permActC_getD, disjL_permL] at h ⊢
    refine ⟨⟨⟨⟨⟨h.1.1.1.1.1, hEqRoot _ _ h.1.1.1.1.2⟩, h.1.1.1.2⟩, ?_⟩, h.1.2⟩, ?_⟩
    · simpa [permActC] using h.1.1.2
    · rw [h.2]
      simp [permActC, List.map_append, List.map_take, List.map_drop]
  · right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkSet, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stW, stAct, memFL_permL, actDisjL_permL,
      onSL_permL, flipL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩,
      hEqAct _ _ h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkIns, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stW, stAct, actDisjL_permL,
      onSL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩,
      hEqL _ _ h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, by rw [h.1.1.2]; rfl⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkRem, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stW, stAct, actDisjL_permL,
      onSL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩,
      hEqL _ _ h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, by rw [h.1.1.2]; rfl⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkLayer, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, stDup, stRoot, stW, stAct, permActC_tail, memFL_permL,
      actDisjL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, hEqRoot _ _ h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩,
      by (conv_lhs => rw [h.1.1.1.2]); rfl⟩, by rw [h.1.1.2]; rfl⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkLayer, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, stDup, stRoot, stW, stAct, permActC_tail, memFL_permL,
      actDisjL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, hEqRoot _ _ h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩,
      by (conv_lhs => rw [h.1.1.1.2]); rfl⟩, by rw [h.1.1.2]; rfl⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkLayer, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, stDup, stRoot, stW, stAct, permActC_tail, memFL_permL,
      actDisjL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, hEqRoot _ _ h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩,
      by (conv_lhs => rw [h.1.1.1.2]); rfl⟩, by rw [h.1.1.2]; rfl⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkLayer, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, stDup, stRoot, stW, stAct, permActC_tail, memFL_permL,
      actDisjL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, hEqRoot _ _ h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩,
      by (conv_lhs => rw [h.1.1.1.2]); rfl⟩, by rw [h.1.1.2]; rfl⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkSetA, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stU, stA, stMA, stB, stMB, stW, stAct, memFL_permL,
      subL_permL, actDisjL_permL, onSL_permL, flipL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.2⟩,
      hEqL _ _ h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩,
      hEqL _ _ h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, hEqAct _ _ h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩,
      h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; left
    refine ⟨h0, ?_⟩
    simp only [chkSetB, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stU, stA, stMA, stB, stMB, stW, stAct, memFL_permL,
      disjL_permL, actDisjL_permL, onSL_permL, flipL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.2⟩,
      hEqL _ _ h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.2⟩,
      hEqL _ _ h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, hEqAct _ _ h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩,
      h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; left
    refine ⟨h0, ?_⟩
    simp only [chkInsA, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stRoot, stU, stMA, stW, stAct, subL_permL,
      actDisjL_permL, onSL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, hEqRoot _ _ h.1.1.1.1.1.1.2.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, by rw [h.1.1.1.2]; rfl⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    left; refine ⟨h0, ?_⟩
    simp only [chkRemA, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stRoot, stU, stMA, stW, stAct, subL_permL,
      actDisjL_permL, onSL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, hEqRoot _ _ h.1.1.1.1.1.1.2.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, by rw [h.1.1.1.2]; rfl⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    right; left; refine ⟨h0, ?_⟩
    simp only [chkInsB, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stRoot, stU, stMB, stW, stAct, disjL_permL,
      actDisjL_permL, onSL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, hEqRoot _ _ h.1.1.1.1.1.1.2.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, by rw [h.1.1.1.2]; rfl⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; left; refine ⟨h0, ?_⟩
    simp only [chkRemB, rootSame, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stRoot, stU, stMB, stW, stAct, disjL_permL,
      actDisjL_permL, onSL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, hEqRoot _ _ h.1.1.1.1.1.1.2.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, by rw [h.1.1.1.2]; rfl⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkDup, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stB, stMB, stW, stAct, uniL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩,
      hEqAct _ _ h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkUndup, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stA, stMA, stB, stMB, stW, stAct, uniL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩,
      hEqAct _ _ h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; right; right; right; left; refine ⟨h0, ?_⟩
    simp only [chkRKa, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stU, stA, stMA, stB, stMB, stW, stAct,
      uniL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, hEqL _ _ h.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, hEqL _ _ h.1.1.2⟩, h.1.2⟩, hEqAct _ _ h.2⟩
  · right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; right; right; right; right; refine ⟨h0, ?_⟩
    simp only [chkRKb, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    simp only [permStC, permRootC, stDup, stU, stA, stMA, stB, stMB, stW, stAct,
      uniL_permL] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2⟩, hEqL _ _ h.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, hEqL _ _ h.1.1.2⟩, h.1.2⟩, hEqAct _ _ h.2⟩

private theorem endOK_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) {s : StC}
    (h : endOK k s = true) : endOK k (permStC k σ s) = true := by
  simp only [endOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [permStC, permRootC, stDup, stA, stMA, stW, stAct, uniL_permL] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, by rw [h.2]; rfl⟩

private theorem foldl_runStep_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : List (List ℕ)) :
    ∀ (cert : CertC) (b : Bool) (s0 : StC),
      (cert.foldl (runStep k F) (b, s0)).1 = true →
      ((permCertC k σ cert).foldl (runStep k (F.map (permL k σ))) (b, permStC k σ s0)).1 = true ∧
      ((permCertC k σ cert).foldl (runStep k (F.map (permL k σ))) (b, permStC k σ s0)).2 =
        permStC k σ (cert.foldl (runStep k F) (b, s0)).2 := by
  intro cert
  induction cert with
  | nil => intro b s0 h; exact ⟨h, rfl⟩
  | cons x rest ih =>
    intro b s0 h
    simp only [permCertC, List.map_cons, List.foldl_cons, runStep] at h ⊢
    have hstep0 : (b && stepOK k F s0 x.1 x.2) = true :=
      (foldl_runStep_sound k F rest _ _ h).1
    rw [Bool.and_eq_true] at hstep0
    have hstep1 : (b && stepOK k (F.map (permL k σ)) (permStC k σ s0)
        (permLabC k σ x.1) (permStC k σ x.2)) = true := by
      rw [Bool.and_eq_true]; exact ⟨hstep0.1, stepOK_perm σ F hstep0.2⟩
    have h' : (rest.foldl (runStep k F) (true, x.2)).1 = true := by
      rwa [show (b && stepOK k F s0 x.1 x.2) = true from Bool.and_eq_true _ _ |>.mpr hstep0] at h
    rw [hstep1, show (b && stepOK k F s0 x.1 x.2) = true from Bool.and_eq_true _ _ |>.mpr hstep0]
    exact ih true x.2 h'

/-- **Wire-permutation equivariance of `pathOK`**: permuting the wires of a valid certificate
yields a valid certificate for the permuted family. -/
theorem pathOK_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) {F : List (List ℕ)} {cert : CertC}
    (h : pathOK k F cert = true) :
    pathOK k (F.map (permL k σ)) (permCertC k σ cert) = true := by
  simp only [pathOK, runL, Bool.and_eq_true] at h ⊢
  have hst : permStC k σ startC = startC := rfl
  obtain ⟨h1, h2⟩ := foldl_runStep_perm σ F cert true startC h.1
  rw [hst] at h1 h2
  exact ⟨h1, h2 ▸ endOK_perm σ h.2⟩

/-- Combined monotonicity + wire-permutation transport for `pathOK`. -/
theorem pathOK_of_perm_sub {k : ℕ} (σ : Equiv.Perm (Fin k)) {F₀ F : List (List ℕ)} {cert : CertC}
    (hcert : pathOK k F₀ cert = true)
    (hsub : ∀ S ∈ famOf k F₀, S.map σ.toEmbedding ∈ famOf k F) :
    ∃ cert' : CertC, pathOK k F cert' = true := by
  refine ⟨permCertC k σ cert, pathOK_mono (F₀ := F₀.map (permL k σ)) ?_ (pathOK_perm σ hcert)⟩
  intro T hT
  rw [famOf_map_permL, Finset.mem_image] at hT
  obtain ⟨S, hS, rfl⟩ := hT
  exact hsub S hS

/-! ### Universal 2-step certificate when `∅ ∈ famOf k F` -/

/-- Universal 2-step `DupBlockOpSwap` certificate when `∅ ∈ ℱ`: `RX(∅)` then `swapK12`. -/
def emptyCert (k : ℕ) : CertC :=
  [((3, [], 0), (false, ([], false, [], false, []), true, [])),
   ((0, [], 0), (false, ([], true, List.range k, false, []), true, []))]

theorem pathOK_of_empty_mem {k : ℕ} {F : List (List ℕ)}
    (h : (∅ : Finset (Fin k)) ∈ famOf k F) :
    pathOK k F (emptyCert k) = true := by
  have hm : memFL k F [] = true := by
    rw [memFL_iff]
    have h0 : codeFinset k [] = (∅ : Finset (Fin k)) := by ext i; simp [mem_codeFinset]
    rwa [h0]
  have huniF : uniL k [] false = true := by
    simp [uniL, memL]
  have huniT : uniL k (List.range k) true = true := by
    simp only [uniL, List.all_eq_true, List.mem_range, decide_eq_true_eq, memL_eq_true]
    intro i hi; exact hi
  have hon : onSL k [] [] false = true := by simp [onSL, memL]
  have hfl : flipL k [] false [] [] = true := by simp [flipL, memL]
  simp only [pathOK, runL, emptyCert, List.foldl_cons, List.foldl_nil, runStep, startC,
    stepOK, chkSet, chkK12, endOK, stDup, stA, stMA, stW, stAct, actDisjL,
    hm, huniF, huniT, hon, hfl]
  rfl

end PathStructural

/-! ## 2. Exact `k = 1, 2, 3` Completeness -/

section SmallArity

/-- Helper to build a `List Bool` of length `len` whose `true` indices are in `idxs`. -/
def boolTableOf (len : ℕ) (idxs : List ℕ) : List Bool :=
  (List.range len).map (fun i => memL idxs i)

/-- Helper: `¬ PGIdentifiable` for any `ℱ` whose image under `σ` is contained in a `vBS`-refuted
family `Fmax`. -/
theorem not_PGID_of_vbs_perm_sub {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k))
    (Fmax : List (List ℕ)) (tbl : List Bool) (hvbs : vbsTableOK k Fmax tbl = true)
    (ℱ : Finset (Finset (Fin k)))
    (hsub : ℱ.image (fun S => S.map σ.toEmbedding) ⊆ famOf k Fmax) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  diamond_not_PGIdentifiable_of_equiv hk σ ℱ
    (diamond_not_PGIdentifiable_mono hk hsub (vbsTableOK_sound hk hvbs))

/-! ### `k = 1` -/

private def F1_all : List (List ℕ) := [[0]]
private def tbl1_all : List Bool := boolTableOf 6 [1, 5]
private theorem tbl1_all_ok : vbsTableOK 1 F1_all tbl1_all = true := by decide +kernel

theorem k1_not_PGID_of_not_empty {ℱ : Finset (Finset (Fin 1))} (h0 : ∅ ∉ ℱ) :
    ¬ PGIdentifiable (diamondGraph 1) (diamondPremises 1 ℱ) {vE 1} ∅ := by
  refine diamond_not_PGIdentifiable_mono (by omega) ?_ (vbsTableOK_sound (by omega) tbl1_all_ok)
  intro S hS
  have hne : S ≠ ∅ := fun h => h0 (h ▸ hS)
  have hmem : ∀ T : Finset (Fin 1), T ≠ ∅ → T ∈ famOf 1 F1_all := by decide +kernel
  exact hmem S hne

/-! ### `k = 2` -/

private def F2_all : List (List ℕ) := [[0], [1], [0, 1]]
private def tbl2_all : List Bool := boolTableOf 18 [2, 4, 5, 6, 7, 14, 16, 17]
private theorem tbl2_all_ok : vbsTableOK 2 F2_all tbl2_all = true := by decide +kernel

theorem k2_not_PGID_of_not_empty {ℱ : Finset (Finset (Fin 2))} (h0 : ∅ ∉ ℱ) :
    ¬ PGIdentifiable (diamondGraph 2) (diamondPremises 2 ℱ) {vE 2} ∅ := by
  refine diamond_not_PGIdentifiable_mono (by omega) ?_ (vbsTableOK_sound (by omega) tbl2_all_ok)
  intro S hS
  have hne : S ≠ ∅ := fun h => h0 (h ▸ hS)
  have hmem : ∀ T : Finset (Fin 2), T ≠ ∅ → T ∈ famOf 2 F2_all := by decide +kernel
  exact hmem S hne

/-! ### `k = 3` -/

private def F3_min : List (List ℕ) := [[0], [1], [0, 1], [2]]

private def cert3_min : CertC :=
  [((0, [], 0),      (false, ([], true,  [0, 1, 2], false, []), false, [])),
   ((4, [2], 2),     (false, ([], true,  [0, 1, 2], false, []), false, [([2], 2)])),
   ((1, [], 0),      (false, ([], false, [],        false, []), false, [([2], 2)])),
   ((3, [0], 0),     (false, ([], false, [0],       false, []), true,  [([2], 2)])),
   ((8, [2], 0),     (false, ([], false, [0],       false, []), false, [([2], 4)])),
   ((3, [1], 0),     (false, ([], false, [0, 1],    false, []), true,  [([2], 4)])),
   ((3, [0, 1], 0),  (false, ([], false, [],        false, []), false, [([2], 4)])),
   ((9, [2], 0),     (false, ([], false, [],        false, []), true,  [([2], 2)])),
   ((0, [], 0),      (false, ([], true,  [0, 1, 2], false, []), true,  [([2], 2)])),
   ((5, [2], 2),     (false, ([], true,  [0, 1, 2], false, []), true,  []))]

private theorem cert3_min_ok : pathOK 3 F3_min cert3_min = true := by decide +kernel

private def F3_no2 : List (List ℕ) := [[0], [1], [0, 1], [0, 2], [1, 2], [0, 1, 2]]
private def tbl3_no2 : List Bool :=
  boolTableOf 54 [2, 4, 5, 6, 7, 11, 13, 14, 15, 16, 20, 22, 23, 24, 25, 32, 34, 35,
    41, 43, 44, 50, 52, 53]
private theorem tbl3_no2_ok : vbsTableOK 3 F3_no2 tbl3_no2 = true := by decide +kernel

private def F3_odd : List (List ℕ) := [[0], [1], [2], [0, 1, 2]]
private def tbl3_odd : List Bool :=
  boolTableOf 54 [5, 7, 11, 13, 15, 17, 19, 21, 23, 25, 35, 41, 43, 47, 49, 51, 53]
private theorem tbl3_odd_ok : vbsTableOK 3 F3_odd tbl3_odd = true := by decide +kernel

/-- Exact `k = 3` boolean test on raw lists: `∅ ∈ F` or (all singletons and some 2-set in `F`). -/
def k3DecideL (F : List (List ℕ)) : Bool :=
  memFL 3 F [] ||
  (memFL 3 F [0] && memFL 3 F [1] && memFL 3 F [2] &&
    (memFL 3 F [0, 1] || memFL 3 F [0, 2] || memFL 3 F [1, 2]))

theorem k3DecideL_complete (F : List (List ℕ)) :
    (k3DecideL F = true → ∃ cert : CertC, pathOK 3 F cert = true) ∧
    (k3DecideL F = false →
      ¬ PGIdentifiable (diamondGraph 3) (diamondPremises 3 (famOf 3 F)) {vE 3} ∅) := by
  have hcode : ∀ (l : List ℕ) (S : Finset (Fin 3)),
      codeFinset 3 l = S → (memFL 3 F l = true ↔ S ∈ famOf 3 F) := fun l S h => by
    rw [memFL_iff, h]
  have h0 : memFL 3 F [] = true ↔ (∅ : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [] ∅ (by decide +kernel)
  have hs0 : memFL 3 F [0] = true ↔ ({0} : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [0] {0} (by decide +kernel)
  have hs1 : memFL 3 F [1] = true ↔ ({1} : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [1] {1} (by decide +kernel)
  have hs2 : memFL 3 F [2] = true ↔ ({2} : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [2] {2} (by decide +kernel)
  have hp01 : memFL 3 F [0, 1] = true ↔ ({0, 1} : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [0, 1] {0, 1} (by decide +kernel)
  have hp02 : memFL 3 F [0, 2] = true ↔ ({0, 2} : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [0, 2] {0, 2} (by decide +kernel)
  have hp12 : memFL 3 F [1, 2] = true ↔ ({1, 2} : Finset (Fin 3)) ∈ famOf 3 F :=
    hcode [1, 2] {1, 2} (by decide +kernel)
  constructor
  · intro hk3
    simp only [k3DecideL, Bool.or_eq_true, Bool.and_eq_true] at hk3
    rcases hk3 with hemp | ⟨⟨⟨hA, hB⟩, hC⟩, (h01 | h02) | h12⟩
    · exact ⟨emptyCert 3, pathOK_of_empty_mem (h0.mp hemp)⟩
    · refine pathOK_of_perm_sub (Equiv.refl (Fin 3)) cert3_min_ok fun S hS => ?_
      have : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} := by
        revert S hS; decide +kernel
      rcases this with rfl | rfl | rfl | rfl <;>
        simp [hs0.mp hA, hs1.mp hB, hs2.mp hC, hp01.mp h01]
    · refine pathOK_of_perm_sub (Equiv.swap (1 : Fin 3) 2) cert3_min_ok fun S hS => ?_
      have : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} := by
        revert S hS; decide +kernel
      rcases this with rfl | rfl | rfl | rfl
      · convert hs0.mp hA using 1; decide +kernel
      · convert hs2.mp hC using 1; decide +kernel
      · convert hs1.mp hB using 1; decide +kernel
      · convert hp02.mp h02 using 1; decide +kernel
    · refine pathOK_of_perm_sub (Equiv.swap (0 : Fin 3) 2) cert3_min_ok fun S hS => ?_
      have : S = {0} ∨ S = {1} ∨ S = {2} ∨ S = {0, 1} := by
        revert S hS; decide +kernel
      rcases this with rfl | rfl | rfl | rfl
      · convert hs2.mp hC using 1; decide +kernel
      · convert hs1.mp hB using 1; decide +kernel
      · convert hs0.mp hA using 1; decide +kernel
      · convert hp12.mp h12 using 1; decide +kernel
  · intro hk3
    simp only [k3DecideL, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hk3
    obtain ⟨hempF, hrest⟩ := hk3
    have hemp : (∅ : Finset (Fin 3)) ∉ famOf 3 F := fun h => by
      have := h0.mpr h; rw [hempF] at this; cases this
    by_cases hA : ({0} : Finset (Fin 3)) ∈ famOf 3 F
    · by_cases hB : ({1} : Finset (Fin 3)) ∈ famOf 3 F
      · by_cases hC : ({2} : Finset (Fin 3)) ∈ famOf 3 F
        · have hA' := hs0.mpr hA; have hB' := hs1.mpr hB; have hC' := hs2.mpr hC
          have hpF : memFL 3 F [0, 1] = false ∧ memFL 3 F [0, 2] = false ∧ memFL 3 F [1, 2] = false := by
            simp [hA', hB', hC'] at hrest; exact ⟨hrest.1.1, hrest.1.2, hrest.2⟩
          refine not_PGID_of_vbs_perm_sub (by omega) (Equiv.refl (Fin 3)) F3_odd tbl3_odd tbl3_odd_ok _ ?_
          intro T hT
          simp only [Finset.mem_image, Equiv.refl_toEmbedding, Finset.map_refl, exists_eq_right] at hT
          have hcheck : ∀ S : Finset (Fin 3),
              S ≠ ∅ → S ≠ {0, 1} → S ≠ {0, 2} → S ≠ {1, 2} → S ∈ famOf 3 F3_odd := by
            decide +kernel
          refine hcheck T (fun h => hemp (h ▸ hT)) ?_ ?_ ?_
          · intro h; rw [h] at hT; have := hp01.mpr hT; rw [hpF.1] at this; cases this
          · intro h; rw [h] at hT; have := hp02.mpr hT; rw [hpF.2.1] at this; cases this
          · intro h; rw [h] at hT; have := hp12.mpr hT; rw [hpF.2.2] at this; cases this
        · refine not_PGID_of_vbs_perm_sub (by omega) (Equiv.refl (Fin 3)) F3_no2 tbl3_no2 tbl3_no2_ok _ ?_
          intro T hT
          simp only [Finset.mem_image, Equiv.refl_toEmbedding, Finset.map_refl, exists_eq_right] at hT
          have hcheck : ∀ S : Finset (Fin 3), S ≠ ∅ → S ≠ {2} → S ∈ famOf 3 F3_no2 := by decide +kernel
          exact hcheck T (fun h => hemp (h ▸ hT)) (fun h => hC (h ▸ hT))
      · refine not_PGID_of_vbs_perm_sub (by omega) (Equiv.swap (1 : Fin 3) 2) F3_no2 tbl3_no2 tbl3_no2_ok _ ?_
        intro T hT
        rw [Finset.mem_image] at hT
        obtain ⟨S, hS, rfl⟩ := hT
        have hcheck : ∀ S : Finset (Fin 3), S ≠ ∅ → S ≠ {1} →
            S.map (Equiv.swap (1 : Fin 3) 2).toEmbedding ∈ famOf 3 F3_no2 := by decide +kernel
        exact hcheck S (fun h => hemp (h ▸ hS)) (fun h => hB (h ▸ hS))
    · refine not_PGID_of_vbs_perm_sub (by omega) (Equiv.swap (0 : Fin 3) 2) F3_no2 tbl3_no2 tbl3_no2_ok _ ?_
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨S, hS, rfl⟩ := hT
      have hcheck : ∀ S : Finset (Fin 3), S ≠ ∅ → S ≠ {0} →
          S.map (Equiv.swap (0 : Fin 3) 2).toEmbedding ∈ famOf 3 F3_no2 := by decide +kernel
      exact hcheck S (fun h => hemp (h ▸ hS)) (fun h => hA (h ▸ hS))

end SmallArity

/-! ## 3. Exact `k = 4` Completeness (5 minimal ID paths + 6 `vBS` + `F4_M1/M2/M3` + 154-leaf tree) -/

section K4Complete

/-! ### The 5 minimal ID `k = 4` families and their Level-9 `CertC` paths -/

private def F4_p0 : List (List ℕ) := [[0], [1], [0, 1], [2]]
private def F4_p1 : List (List ℕ) := [[0], [0, 1], [0, 2], [1, 2], [3]]
private def F4_p2 : List (List ℕ) := [[0, 1], [2], [0, 1, 2], [3]]
private def F4_p3 : List (List ℕ) := [[1], [2], [1, 2], [0, 3]]
private def F4_p4 : List (List ℕ) := [[0], [1], [2], [0, 1, 2], [3], [0, 1, 2, 3]]

private def cert4_p0 : CertC :=
  [((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), false, [])),
   ((4, [2], 2),       (false, ([], true,  [0, 1, 2, 3], false, []), false, [([2], 2)])),
   ((1, [], 0),        (false, ([], false, [],           false, []), false, [([2], 2)])),
   ((3, [0], 0),       (false, ([], false, [0],          false, []), true,  [([2], 2)])),
   ((8, [2], 0),       (false, ([], false, [0],          false, []), false, [([2], 4)])),
   ((3, [1], 0),       (false, ([], false, [0, 1],       false, []), true,  [([2], 4)])),
   ((3, [0, 1], 0),    (false, ([], false, [],           false, []), false, [([2], 4)])),
   ((9, [2], 0),       (false, ([], false, [],           false, []), true,  [([2], 2)])),
   ((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), true,  [([2], 2)])),
   ((5, [2], 2),       (false, ([], true,  [0, 1, 2, 3], false, []), true,  []))]

private def cert4_p1 : CertC :=
  [((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), false, [])),
   ((4, [3], 2),       (false, ([], true,  [0, 1, 2, 3], false, []), false, [([3], 2)])),
   ((1, [], 0),        (false, ([], false, [],           false, []), false, [([3], 2)])),
   ((3, [0], 0),       (false, ([], false, [0],          false, []), true,  [([3], 2)])),
   ((8, [3], 0),       (false, ([], false, [0],          false, []), false, [([3], 4)])),
   ((3, [1, 2], 0),    (false, ([], false, [0, 1, 2],    false, []), true,  [([3], 4)])),
   ((3, [0, 1], 0),    (false, ([], false, [2],          false, []), false, [([3], 4)])),
   ((3, [0], 0),       (false, ([], false, [0, 2],       false, []), true,  [([3], 4)])),
   ((3, [0, 2], 0),    (false, ([], false, [],           false, []), false, [([3], 4)])),
   ((9, [3], 0),       (false, ([], false, [],           false, []), true,  [([3], 2)])),
   ((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), true,  [([3], 2)])),
   ((5, [3], 2),       (false, ([], true,  [0, 1, 2, 3], false, []), true,  []))]

private def cert4_p2 : CertC :=
  [((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), false, [])),
   ((4, [3], 2),       (false, ([], true,  [0, 1, 2, 3], false, []), false, [([3], 2)])),
   ((1, [], 0),        (false, ([], false, [],           false, []), false, [([3], 2)])),
   ((3, [0, 1], 0),    (false, ([], false, [0, 1],       false, []), true,  [([3], 2)])),
   ((8, [3], 0),       (false, ([], false, [0, 1],       false, []), false, [([3], 4)])),
   ((3, [2], 0),       (false, ([], false, [0, 1, 2],    false, []), true,  [([3], 4)])),
   ((3, [0, 1, 2], 0), (false, ([], false, [],           false, []), false, [([3], 4)])),
   ((9, [3], 0),       (false, ([], false, [],           false, []), true,  [([3], 2)])),
   ((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), true,  [([3], 2)])),
   ((5, [3], 2),       (false, ([], true,  [0, 1, 2, 3], false, []), true,  []))]

private def cert4_p3 : CertC :=
  [((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), false, [])),
   ((4, [0, 3], 2),    (false, ([], true,  [0, 1, 2, 3], false, []), false, [([0, 3], 2)])),
   ((1, [], 0),        (false, ([], false, [],           false, []), false, [([0, 3], 2)])),
   ((3, [1], 0),       (false, ([], false, [1],          false, []), true,  [([0, 3], 2)])),
   ((8, [0, 3], 0),    (false, ([], false, [1],          false, []), false, [([0, 3], 4)])),
   ((3, [2], 0),       (false, ([], false, [1, 2],       false, []), true,  [([0, 3], 4)])),
   ((3, [1, 2], 0),    (false, ([], false, [],           false, []), false, [([0, 3], 4)])),
   ((9, [0, 3], 0),    (false, ([], false, [],           false, []), true,  [([0, 3], 2)])),
   ((0, [], 0),        (false, ([], true,  [0, 1, 2, 3], false, []), true,  [([0, 3], 2)])),
   ((5, [0, 3], 2),    (false, ([], true,  [0, 1, 2, 3], false, []), true,  []))]

private def cert4_p4 : CertC :=
  [((3, [0, 1, 2, 3], 0), (false, ([], false, [0, 1, 2, 3], false, []), true,  [])),
   ((3, [0, 1, 2], 0),    (false, ([], false, [3],          false, []), false, [])),
   ((4, [2], 1),          (false, ([], false, [3],          false, []), false, [([2], 1)])),
   ((6, [2], 0),          (false, ([], false, [3],          false, []), true,  [([2], 3)])),
   ((3, [3], 0),          (false, ([], false, [],           false, []), false, [([2], 3)])),
   ((0, [], 0),           (false, ([], true,  [0, 1, 2, 3], false, []), false, [([2], 3)])),
   ((4, [3], 2),          (false, ([], true,  [0, 1, 2, 3], false, []), false, [([3], 2), ([2], 3)])),
   ((1, [], 0),           (false, ([], false, [],           false, []), false, [([3], 2), ([2], 3)])),
   ((3, [0], 0),          (false, ([], false, [0],          false, []), true,  [([3], 2), ([2], 3)])),
   ((2, [], 0),           (false, ([], false, [0],          false, []), true,  [([2], 3), ([3], 2)])),
   ((7, [2], 0),          (false, ([], false, [0],          false, []), false, [([2], 1), ([3], 2)])),
   ((3, [1], 0),          (false, ([], false, [0, 1],       false, []), true,  [([2], 1), ([3], 2)])),
   ((2, [], 0),           (false, ([], false, [0, 1],       false, []), true,  [([3], 2), ([2], 1)])),
   ((8, [3], 0),          (false, ([], false, [0, 1],       false, []), false, [([3], 4), ([2], 1)])),
   ((2, [], 0),           (false, ([], false, [0, 1],       false, []), false, [([2], 1), ([3], 4)])),
   ((5, [2], 1),          (false, ([], false, [0, 1],       false, []), false, [([3], 4)])),
   ((3, [2], 0),          (false, ([], false, [0, 1, 2],    false, []), true,  [([3], 4)])),
   ((3, [0, 1, 2], 0),    (false, ([], false, [],           false, []), false, [([3], 4)])),
   ((9, [3], 0),          (false, ([], false, [],           false, []), true,  [([3], 2)])),
   ((0, [], 0),           (false, ([], true,  [0, 1, 2, 3], false, []), true,  [([3], 2)])),
   ((5, [3], 2),          (false, ([], true,  [0, 1, 2, 3], false, []), true,  []))]

private theorem cert4_p0_ok : pathOK 4 F4_p0 cert4_p0 = true := by decide +kernel
private theorem cert4_p1_ok : pathOK 4 F4_p1 cert4_p1 = true := by decide +kernel
private theorem cert4_p2_ok : pathOK 4 F4_p2 cert4_p2 = true := by decide +kernel
private theorem cert4_p3_ok : pathOK 4 F4_p3 cert4_p3 = true := by decide +kernel
private theorem cert4_p4_ok : pathOK 4 F4_p4 cert4_p4 = true := by decide +kernel

/-! ### The 6 maximal `vBS` non-ID `k = 4` families and their 162-bit tables -/

/-- Decode a 15-bit family mask (bit `b ∈ 0..14` ↔ subset mask `b + 1 ∈ 1..15`) into lists. -/
def fam4OfMask (fm : ℕ) : List (List ℕ) :=
  ((List.range 15).filter (fun b => decide ((fm / 2 ^ b) % 2 = 1))).map (fun b => maskToList 4 (b + 1))

private def F4_v0 : List (List ℕ) := fam4OfMask (0x6996 / 2)
private def F4_v1 : List (List ℕ) := fam4OfMask (0x8116 / 2)
private def F4_v2 : List (List ℕ) := fam4OfMask (0x9696 / 2)
private def F4_v3 : List (List ℕ) := fam4OfMask (0x98e6 / 2)
private def F4_v4 : List (List ℕ) := fam4OfMask (0xeeee / 2)
private def F4_v5 : List (List ℕ) := fam4OfMask (0xfeea / 2)

private def tbl4_v0 : List Bool := boolTableOf 162
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46,
   48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 82, 84, 86, 88, 90, 92, 94,
   96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132,
   134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160]

private def tbl4_v1 : List Bool := boolTableOf 162
  [8, 14, 16, 20, 22, 24, 32, 34, 38, 40, 42, 46, 48, 53, 56, 58, 60, 64, 66, 71, 72, 77, 79,
   98, 104, 106, 116, 122, 124, 128, 130, 132, 140, 142, 146, 148, 150, 154, 156, 161]

private def tbl4_v2 : List Bool := boolTableOf 162
  [5, 7, 11, 13, 15, 17, 19, 21, 23, 25, 32, 34, 38, 40, 42, 44, 46, 48, 50, 52, 59, 61, 65,
   67, 69, 71, 73, 75, 77, 79, 89, 95, 97, 101, 103, 105, 107, 116, 122, 124, 128, 130, 132,
   134, 143, 149, 151, 155, 157, 159, 161]

private def tbl4_v3 : List Bool := boolTableOf 162
  [5, 7, 8, 29, 31, 33, 38, 40, 41, 42, 43, 44, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60,
   61, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 89, 113, 115, 122, 124, 125,
   131, 133, 134, 136, 137, 138, 139, 140, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151,
   152, 155, 157, 158, 159, 160, 161]

private def tbl4_v4 : List Bool := boolTableOf 162
  [2, 4, 5, 6, 7, 11, 13, 14, 15, 16, 20, 22, 23, 24, 25, 29, 31, 32, 33, 34, 38, 40, 41, 42,
   43, 47, 49, 50, 51, 52, 56, 58, 59, 60, 61, 65, 67, 68, 69, 70, 74, 76, 77, 78, 79, 86, 88,
   89, 95, 97, 98, 104, 106, 107, 113, 115, 116, 122, 124, 125, 131, 133, 134, 140, 142, 143,
   149, 151, 152, 158, 160, 161]

private def tbl4_v5 : List Bool := boolTableOf 162
  [2, 5, 8, 11, 13, 14, 16, 20, 22, 24, 25, 29, 31, 32, 34, 37, 38, 40, 41, 43, 44, 46, 49, 50,
   51, 52, 56, 58, 60, 61, 64, 67, 68, 69, 70, 72, 73, 75, 76, 78, 79, 95, 98, 104, 106, 107,
   113, 116, 119, 122, 125, 128, 131, 133, 134, 140, 142, 143, 146, 149, 151, 152, 154, 155,
   157, 158, 160, 161]

private theorem tbl4_v0_ok : vbsTableOK 4 F4_v0 tbl4_v0 = true := by decide +kernel
private theorem tbl4_v1_ok : vbsTableOK 4 F4_v1 tbl4_v1 = true := by decide +kernel
private theorem tbl4_v2_ok : vbsTableOK 4 F4_v2 tbl4_v2 = true := by decide +kernel
private theorem tbl4_v3_ok : vbsTableOK 4 F4_v3 tbl4_v3 = true := by decide +kernel
private theorem tbl4_v4_ok : vbsTableOK 4 F4_v4 tbl4_v4 = true := by decide +kernel
private theorem tbl4_v5_ok : vbsTableOK 4 F4_v5 tbl4_v5 = true := by decide +kernel

/-! ### Explicit `S_4` permutations (matching lexicographic order `0..23`) -/

/-- Lookup table of the 24 lexicographic permutations of `Fin 4`. -/
def perm4Fn (p : ℕ) (i : Fin 4) : Fin 4 :=
  match p with
  | 0  => ![0, 1, 2, 3] i | 1  => ![0, 1, 3, 2] i | 2  => ![0, 2, 1, 3] i | 3  => ![0, 2, 3, 1] i
  | 4  => ![0, 3, 1, 2] i | 5  => ![0, 3, 2, 1] i | 6  => ![1, 0, 2, 3] i | 7  => ![1, 0, 3, 2] i
  | 8  => ![1, 2, 0, 3] i | 9  => ![1, 2, 3, 0] i | 10 => ![1, 3, 0, 2] i | 11 => ![1, 3, 2, 0] i
  | 12 => ![2, 0, 1, 3] i | 13 => ![2, 0, 3, 1] i | 14 => ![2, 1, 0, 3] i | 15 => ![2, 1, 3, 0] i
  | 16 => ![2, 3, 0, 1] i | 17 => ![2, 3, 1, 0] i | 18 => ![3, 0, 1, 2] i | 19 => ![3, 0, 2, 1] i
  | 20 => ![3, 1, 0, 2] i | 21 => ![3, 1, 2, 0] i | 22 => ![3, 2, 0, 1] i | 23 => ![3, 2, 1, 0] i
  | _  => i

/-- Inverse index of each permutation `p < 24` in the lexicographic table. -/
def perm4InvIdx (p : ℕ) : ℕ :=
  match p with
  | 0  => 0  | 1  => 1  | 2  => 2  | 3  => 4  | 4  => 3  | 5  => 5
  | 6  => 6  | 7  => 7  | 8  => 12 | 9  => 18 | 10 => 13 | 11 => 19
  | 12 => 8  | 13 => 10 | 14 => 14 | 15 => 20 | 16 => 16 | 17 => 22
  | 18 => 9  | 19 => 11 | 20 => 15 | 21 => 21 | 22 => 17 | 23 => 23
  | _  => 24

private theorem perm4_left_inv_all :
    ∀ p : Fin 24, ∀ i : Fin 4, perm4Fn (perm4InvIdx p.val) (perm4Fn p.val i) = i := by
  decide +kernel

private theorem perm4_right_inv_all :
    ∀ p : Fin 24, ∀ i : Fin 4, perm4Fn p.val (perm4Fn (perm4InvIdx p.val) i) = i := by
  decide +kernel

/-- Permutation `p < 24` as an `Equiv.Perm (Fin 4)` (defaults to `refl` for `p ≥ 24`). -/
def perm4Equiv (p : ℕ) : Equiv.Perm (Fin 4) :=
  if h : p < 24 then
    { toFun := perm4Fn p
      invFun := perm4Fn (perm4InvIdx p)
      left_inv := perm4_left_inv_all ⟨p, h⟩
      right_inv := perm4_right_inv_all ⟨p, h⟩ }
  else Equiv.refl (Fin 4)

/-! ### Bitmask operations for the 154-leaf `k = 4` decision tree -/

/-- Apply permutation `p` to subset mask `s ∈ 1..15`. -/
def permSub4 (p s : ℕ) : ℕ :=
  ((List.range 4).map (fun i =>
    if (s / 2 ^ i) % 2 = 1 then
      if h : i < 4 then 2 ^ (perm4Fn p ⟨i, h⟩).val else 0
    else 0)).sum

/-- Apply permutation `p` to a 15-bit family mask (bit `b ∈ 0..14` ↔ subset `b + 1 ∈ 1..15`). -/
def permFam4 (p fm : ℕ) : ℕ :=
  ((List.range 15).map (fun b =>
    if (fm / 2 ^ b) % 2 = 1 then 2 ^ (permSub4 p (b + 1) - 1) else 0)).sum

/-- Shifted 15-bit mask of minimal ID family `idx ∈ 0..4`. -/
def minIDMask4 (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 0x001e / 2
  | 1 => 0x016a / 2
  | 2 => 0x0198 / 2
  | 3 => 0x0254 / 2
  | 4 => 0x8196 / 2
  | _ => 0

/-- Shifted 15-bit mask of maximal non-ID family `idx ∈ 0..8` (0..5 `vBS`, 6..8 `M1/M2/M3`). -/
def maxNonMask4 (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 0x6996 / 2
  | 1 => 0x8116 / 2
  | 2 => 0x9696 / 2
  | 3 => 0x98e6 / 2
  | 4 => 0xeeee / 2
  | 5 => 0xfeea / 2
  | 6 => 0xc296 / 2
  | 7 => 0x9ca6 / 2
  | 8 => 0xe896 / 2
  | _ => 0

/-- Bitwise subset check on 15-bit masks: every bit `b < 15` set in `a` is set in `b_mask`. -/
def maskSub15 (a b_mask : ℕ) : Bool :=
  (List.range 15).all (fun i => !decide ((a / 2 ^ i) % 2 = 1) || decide ((b_mask / 2 ^ i) % 2 = 1))

/-- Bitwise cover check: every bit `b < 15` NOT set in `negM` IS set in `allowM`. -/
def maskCover15 (negM allowM : ℕ) : Bool :=
  (List.range 15).all (fun i => decide ((negM / 2 ^ i) % 2 = 1) || decide ((allowM / 2 ^ i) % 2 = 1))

/-- Binary decision tree certifying all `32,768` nonempty-set `k = 4` families. -/
inductive DTree4 where
  | pos (idx permIdx : ℕ)
  | neg (idx permIdx : ℕ)
  | node (bit : ℕ) (yes no : DTree4)

/-- Static validity checker for `DTree4` (runs in milliseconds in the kernel). -/
def checkTree4 (posM negM : ℕ) : DTree4 → Bool
  | .pos idx p => decide (idx < 5) && decide (p < 24) && maskSub15 (permFam4 p (minIDMask4 idx)) posM
  | .neg idx p => decide (idx < 9) && decide (p < 24) && maskCover15 negM (permFam4 p (maxNonMask4 idx))
  | .node b yes no =>
      decide (b < 15) &&
      !decide ((posM / 2 ^ b) % 2 = 1) && !decide ((negM / 2 ^ b) % 2 = 1) &&
      checkTree4 (posM + 2 ^ b) negM yes &&
      checkTree4 posM (negM + 2 ^ b) no

/-- The 154-leaf binary decision tree partitioning all `32,768` nonempty-set `k = 4` families. -/
def tree4 : DTree4 :=
  .node 0 (.node 1 (.node 3 (.node 7 (.node 2 (.pos 0 0) (.node 4 (.pos 0 2) (.node 5 (.pos 0 8) (.node 8 (.pos 0 4) (.node 9 (.pos 0 10) (.node 11 (.pos 0 16) (.node 14 (.node 6 (.pos 4 0) (.node 10 (.pos 4 1) (.node 12 (.pos 4 3) (.node 13 (.pos 4 9) (.neg 1 0))))) (.neg 0 0)))))))) (.node 2 (.pos 0 0) (.node 4 (.pos 0 2) (.node 5 (.pos 0 8) (.node 8 (.node 10 (.pos 2 4) (.node 12 (.pos 2 5) (.node 13 (.node 9 (.pos 2 11) (.node 11 (.pos 2 17) (.neg 6 0))) (.neg 2 0)))) (.node 9 (.node 13 (.pos 2 11) (.node 10 (.pos 2 10) (.node 11 (.node 12 (.pos 2 16) (.neg 2 0)) (.neg 6 6)))) (.node 11 (.node 12 (.pos 2 16) (.node 13 (.pos 2 17) (.neg 6 12))) (.neg 8 0)))))))) (.node 7 (.node 2 (.pos 0 1) (.node 8 (.pos 0 4) (.node 9 (.pos 0 10) (.node 4 (.node 6 (.pos 2 2) (.node 12 (.pos 2 3) (.node 13 (.node 5 (.pos 2 9) (.node 11 (.pos 2 17) (.neg 6 1))) (.neg 2 1)))) (.node 5 (.node 13 (.pos 2 9) (.node 6 (.pos 2 8) (.node 11 (.node 12 (.pos 2 16) (.neg 2 1)) (.neg 6 7)))) (.node 11 (.node 12 (.pos 2 16) (.node 13 (.pos 2 17) (.neg 6 18))) (.neg 8 1))))))) (.node 11 (.node 2 (.pos 3 12) (.node 12 (.pos 2 16) (.node 13 (.pos 2 17) (.node 4 (.node 8 (.pos 1 3) (.node 9 (.node 5 (.pos 1 9) (.neg 7 0)) (.neg 3 0))) (.node 5 (.node 9 (.pos 1 9) (.neg 7 1)) (.neg 3 1)))))) (.neg 4 0)))) (.node 3 (.node 7 (.node 4 (.pos 0 3) (.node 8 (.pos 0 5) (.node 11 (.pos 0 16) (.node 2 (.node 6 (.pos 2 0) (.node 10 (.pos 2 1) (.node 13 (.node 5 (.pos 2 9) (.node 9 (.pos 2 11) (.neg 6 3))) (.neg 2 3)))) (.node 5 (.node 13 (.pos 2 9) (.node 6 (.pos 2 8) (.node 9 (.node 10 (.pos 2 10) (.neg 2 3)) (.neg 6 13)))) (.node 9 (.node 10 (.pos 2 10) (.node 13 (.pos 2 11) (.neg 6 19))) (.neg 8 3))))))) (.node 9 (.node 4 (.pos 3 6) (.node 10 (.pos 2 10) (.node 13 (.pos 2 11) (.node 2 (.node 8 (.pos 1 1) (.node 11 (.node 5 (.pos 1 15) (.neg 7 2)) (.neg 3 2))) (.node 5 (.node 11 (.pos 1 15) (.neg 7 3)) (.neg 3 3)))))) (.neg 4 2))) (.node 7 (.node 5 (.node 6 (.pos 2 8) (.node 8 (.pos 3 7) (.node 13 (.pos 2 9) (.node 2 (.node 4 (.pos 1 0) (.node 11 (.node 9 (.pos 1 21) (.neg 7 4)) (.neg 3 4))) (.node 9 (.node 11 (.pos 1 21) (.neg 7 5)) (.neg 3 5)))))) (.neg 4 4)) (.neg 5 0)))) (.node 1 (.node 3 (.node 7 (.node 5 (.pos 0 9) (.node 9 (.pos 0 11) (.node 11 (.pos 0 17) (.node 2 (.node 6 (.pos 2 0) (.node 10 (.pos 2 1) (.node 12 (.node 4 (.pos 2 3) (.node 8 (.pos 2 5) (.neg 6 9))) (.neg 2 9)))) (.node 4 (.node 12 (.pos 2 3) (.node 6 (.pos 2 2) (.node 8 (.node 10 (.pos 2 4) (.neg 2 9)) (.neg 6 15)))) (.node 8 (.node 10 (.pos 2 4) (.node 12 (.pos 2 5) (.neg 6 21))) (.neg 8 9))))))) (.node 8 (.node 5 (.pos 3 0) (.node 10 (.pos 2 4) (.node 12 (.pos 2 5) (.node 2 (.node 9 (.pos 1 7) (.node 11 (.node 4 (.pos 1 13) (.neg 7 8)) (.neg 3 8))) (.node 4 (.node 11 (.pos 1 13) (.neg 7 9)) (.neg 3 9)))))) (.neg 4 8))) (.node 7 (.node 4 (.node 6 (.pos 2 2) (.node 9 (.pos 3 1) (.node 12 (.pos 2 3) (.node 2 (.node 5 (.pos 1 6) (.node 11 (.node 8 (.pos 1 19) (.neg 7 10)) (.neg 3 10))) (.node 8 (.node 11 (.pos 1 19) (.neg 7 11)) (.neg 3 11)))))) (.neg 4 10)) (.neg 5 6))) (.node 3 (.node 7 (.node 2 (.node 6 (.pos 2 0) (.node 10 (.pos 2 1) (.node 11 (.pos 3 3) (.node 4 (.node 5 (.pos 1 12) (.node 9 (.node 8 (.pos 1 18) (.neg 7 16)) (.neg 3 16))) (.node 8 (.node 9 (.pos 1 18) (.neg 7 17)) (.neg 3 17)))))) (.neg 4 16)) (.neg 5 12)) (.neg 5 18)))

private theorem tree4_valid : checkTree4 0 0 tree4 = true := by decide +kernel

/-- Evaluate a `DTree4` on raw list family `F` to produce a `Bool` verdict. -/
def evalTree4 (F : List (List ℕ)) : DTree4 → Bool
  | .pos _ _ => true
  | .neg _ _ => false
  | .node b yes no => cond (memFL 4 F (maskToList 4 (b + 1))) (evalTree4 F yes) (evalTree4 F no)

/-! ### Bridge between 15-bit masks and `Finset (Finset (Fin 4))` -/

/-- The `Finset (Fin 4)` corresponding to bit index `b ∈ 0..14` (subset mask `b + 1`). -/
def bitSet4 (b : ℕ) : Finset (Fin 4) := codeFinset 4 (maskToList 4 (b + 1))

private def minIDFam4 (idx : ℕ) : List (List ℕ) :=
  match idx with
  | 0 => F4_p0 | 1 => F4_p1 | 2 => F4_p2 | 3 => F4_p3 | _ => F4_p4

private def maxNonFam4 (idx : ℕ) : Finset (Finset (Fin 4)) :=
  match idx with
  | 0 => famOf 4 F4_v0 | 1 => famOf 4 F4_v1 | 2 => famOf 4 F4_v2
  | 3 => famOf 4 F4_v3 | 4 => famOf 4 F4_v4 | 5 => famOf 4 F4_v5
  | 6 => F4_M1         | 7 => F4_M2         | _ => F4_M3

private theorem minID_leaf_sound (idx p : ℕ) (hidx : idx < 5) (hp : p < 24)
    (F : List (List ℕ))
    (hmem : ∀ b : Fin 15, ((permFam4 p (minIDMask4 idx)) / 2 ^ b.val) % 2 = 1 →
      bitSet4 b.val ∈ famOf 4 F) :
    ∃ cert : CertC, pathOK 4 F cert = true := by
  have hbridge : ∀ (i : Fin 5) (q : Fin 24) (S : Finset (Fin 4)),
      S ∈ famOf 4 (minIDFam4 i.val) →
      ∃ b : Fin 15, ((permFam4 q.val (minIDMask4 i.val)) / 2 ^ b.val) % 2 = 1 ∧
        bitSet4 b.val = S.map (perm4Equiv q.val).toEmbedding := by
    decide +kernel
  have hsub : ∀ S ∈ famOf 4 (minIDFam4 idx),
      S.map (perm4Equiv p).toEmbedding ∈ famOf 4 F := fun S hS => by
    obtain ⟨b, hb, hEq⟩ := hbridge ⟨idx, hidx⟩ ⟨p, hp⟩ S hS
    rw [← hEq]; exact hmem b hb
  match idx, hidx with
  | 0, _ => exact pathOK_of_perm_sub (perm4Equiv p) cert4_p0_ok hsub
  | 1, _ => exact pathOK_of_perm_sub (perm4Equiv p) cert4_p1_ok hsub
  | 2, _ => exact pathOK_of_perm_sub (perm4Equiv p) cert4_p2_ok hsub
  | 3, _ => exact pathOK_of_perm_sub (perm4Equiv p) cert4_p3_ok hsub
  | 4, _ => exact pathOK_of_perm_sub (perm4Equiv p) cert4_p4_ok hsub

private theorem maxNonFam4_not_PGID (idx : ℕ) (hidx : idx < 9) :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 (maxNonFam4 idx)) {vE 4} ∅ := by
  match idx, hidx with
  | 0, _ => exact vbsTableOK_sound (by omega) tbl4_v0_ok
  | 1, _ => exact vbsTableOK_sound (by omega) tbl4_v1_ok
  | 2, _ => exact vbsTableOK_sound (by omega) tbl4_v2_ok
  | 3, _ => exact vbsTableOK_sound (by omega) tbl4_v3_ok
  | 4, _ => exact vbsTableOK_sound (by omega) tbl4_v4_ok
  | 5, _ => exact vbsTableOK_sound (by omega) tbl4_v5_ok
  | 6, _ => exact M1_not_PGIdentifiable
  | 7, _ => exact M2_not_PGIdentifiable
  | 8, _ => exact M3_not_PGIdentifiable

private theorem maxNon_leaf_sound (idx p : ℕ) (hidx : idx < 9) (hp : p < 24)
    (F : List (List ℕ)) (h0 : (∅ : Finset (Fin 4)) ∉ famOf 4 F)
    (havoid : ∀ b : Fin 15, ((permFam4 p (maxNonMask4 idx)) / 2 ^ b.val) % 2 = 0 →
      bitSet4 b.val ∉ famOf 4 F) :
    ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 (famOf 4 F)) {vE 4} ∅ := by
  have hbridge : ∀ (i : Fin 9) (q : Fin 24) (S : Finset (Fin 4)),
      S ≠ ∅ →
      (∃ b : Fin 15, bitSet4 b.val = S ∧ ((permFam4 q.val (maxNonMask4 i.val)) / 2 ^ b.val) % 2 = 0) ∨
      S.map (perm4Equiv q.val).symm.toEmbedding ∈ maxNonFam4 i.val := by
    decide +kernel
  refine diamond_not_PGIdentifiable_of_equiv (by omega) (perm4Equiv p).symm (famOf 4 F)
    (diamond_not_PGIdentifiable_mono (by omega) ?_ (maxNonFam4_not_PGID idx hidx))
  intro T hT
  rw [Finset.mem_image] at hT
  obtain ⟨S, hS, rfl⟩ := hT
  have hne : S ≠ ∅ := fun h => h0 (h ▸ hS)
  rcases hbridge ⟨idx, hidx⟩ ⟨p, hp⟩ S hne with ⟨b, hEq, hzero⟩ | hmem
  · exact absurd (hEq ▸ hS) (havoid b hzero)
  · exact hmem

private theorem bit_add_pow2_eq (m b j : ℕ) (hb : (m / 2 ^ b) % 2 = 0) :
    ((m + 2 ^ b) / 2 ^ j) % 2 = if j = b then 1 else (m / 2 ^ j) % 2 := by
  by_cases hj : j = b
  · subst hj
    have hpos : 0 < 2 ^ j := Nat.pos_of_ne_zero (by positivity)
    rw [Nat.add_div_right _ hpos]
    simp only [↓reduceIte]
    omega
  · simp only [hj, ↓reduceIte]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · obtain ⟨d, rfl⟩ : ∃ d, b = j + (d + 1) := ⟨b - j - 1, by omega⟩
      have hpow : 2 ^ (j + (d + 1)) = 2 ^ j * (2 * 2 ^ d) := by
        rw [Nat.pow_add, Nat.pow_succ]; ring
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (by positivity))]
      omega
    · obtain ⟨d, rfl⟩ : ∃ d, j = b + (d + 1) := ⟨j - b - 1, by omega⟩
      have hdiv : (m + 2 ^ b) / 2 ^ (b + (d + 1)) = (m / 2 ^ b + 1) / 2 ^ (d + 1) := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_div_right _ (Nat.pos_of_ne_zero (by positivity))]
      have hdiv0 : m / 2 ^ (b + (d + 1)) = (m / 2 ^ b) / 2 ^ (d + 1) := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      rw [hdiv, hdiv0]
      have heven : 2 ∣ (m / 2 ^ b) := Nat.dvd_of_mod_eq_zero hb
      obtain ⟨q, hq⟩ := heven
      rw [hq, Nat.pow_succ']
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h1 : (2 * q + 1) / 2 = q := by omega
      have h2 : (2 * q) / 2 = q := by omega
      rw [h1, h2]

private theorem dtree4_sound (F : List (List ℕ)) (h0 : (∅ : Finset (Fin 4)) ∉ famOf 4 F) :
    ∀ (t : DTree4) (posM negM : ℕ),
      checkTree4 posM negM t = true →
      (∀ b : Fin 15, (posM / 2 ^ b.val) % 2 = 1 → bitSet4 b.val ∈ famOf 4 F) →
      (∀ b : Fin 15, (negM / 2 ^ b.val) % 2 = 1 → bitSet4 b.val ∉ famOf 4 F) →
      (evalTree4 F t = true → ∃ cert : CertC, pathOK 4 F cert = true) ∧
      (evalTree4 F t = false →
        ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 (famOf 4 F)) {vE 4} ∅) := by
  intro t
  induction t with
  | pos idx p =>
    intro posM negM hchk hpos _
    simp only [checkTree4, Bool.and_eq_true, decide_eq_true_eq, maskSub15, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    refine ⟨fun _ => minID_leaf_sound idx p hchk.1.1 hchk.1.2 F fun b hb => ?_, by simp [evalTree4]⟩
    have := hchk.2 b.val b.isLt
    rcases this with hnot | hset
    · exact absurd hb hnot
    · exact hpos b hset
  | neg idx p =>
    intro posM negM hchk _ hneg
    simp only [checkTree4, Bool.and_eq_true, decide_eq_true_eq, maskCover15, List.all_eq_true,
      List.mem_range, Bool.or_eq_true] at hchk
    refine ⟨by simp [evalTree4], fun _ => maxNon_leaf_sound idx p hchk.1.1 hchk.1.2 F h0 fun b hb => ?_⟩
    have := hchk.2 b.val b.isLt
    rcases this with hset | halw
    · exact hneg b hset
    · omega
  | node b yes no ihy ihn =>
    intro posM negM hchk hpos hneg
    simp only [checkTree4, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hchk
    obtain ⟨⟨⟨⟨hblt, hbp⟩, hbn⟩, hy⟩, hn⟩ := hchk
    have hbp0 : (posM / 2 ^ b) % 2 = 0 := by omega
    have hbn0 : (negM / 2 ^ b) % 2 = 0 := by omega
    simp only [evalTree4]
    cases hm : memFL 4 F (maskToList 4 (b + 1))
    · simp only [Bool.cond_false]
      refine ihn posM (negM + 2 ^ b) hn hpos fun j hj => ?_
      rw [bit_add_pow2_eq negM b j.val hbn0] at hj
      by_cases hjb : j.val = b
      · subst hjb
        intro hmem
        have := memFL_iff.mpr hmem
        rw [hm] at this; cases this
      · simp only [hjb, ↓reduceIte] at hj
        exact hneg j hj
    · simp only [Bool.cond_true]
      refine ihy (posM + 2 ^ b) negM hy (fun j hj => ?_) hneg
      rw [bit_add_pow2_eq posM b j.val hbp0] at hj
      by_cases hjb : j.val = b
      · subst hjb
        exact memFL_iff.mp hm
      · simp only [hjb, ↓reduceIte] at hj
        exact hpos j hj

/-- Exact `k = 4` boolean decider on raw lists: `∅ ∈ F` or `evalTree4 F tree4`. -/
def k4DecideL (F : List (List ℕ)) : Bool :=
  memFL 4 F [] || evalTree4 F tree4

theorem k4DecideL_complete (F : List (List ℕ)) :
    (k4DecideL F = true → ∃ cert : CertC, pathOK 4 F cert = true) ∧
    (k4DecideL F = false →
      ¬ PGIdentifiable (diamondGraph 4) (diamondPremises 4 (famOf 4 F)) {vE 4} ∅) := by
  have h0 : memFL 4 F [] = true ↔ (∅ : Finset (Fin 4)) ∈ famOf 4 F := by
    rw [memFL_iff]
    have : codeFinset 4 [] = (∅ : Finset (Fin 4)) := by decide +kernel
    rw [this]
  unfold k4DecideL
  cases hemp : memFL 4 F []
  · simp only [Bool.false_or]
    have hnot0 : (∅ : Finset (Fin 4)) ∉ famOf 4 F := fun h => by
      have := h0.mpr h; rw [hemp] at this; cases this
    exact dtree4_sound F hnot0 tree4 0 0 tree4_valid
      (fun b hb => by simp at hb) (fun b hb => by simp at hb)
  · simp only [Bool.true_or]
    exact ⟨fun _ => ⟨emptyCert 4, pathOK_of_empty_mem (h0.mp hemp)⟩, by simp⟩

end K4Complete

/-! ## 4. Packaging: `IsDiamondLe4Code`, `CompleteOn`, `Primrec` Decider, and `IsDelta01` -/

section Packaging

/-- Recognizer for all diamond codes of arity `1 ≤ k ≤ 4` (i.e., `3 ≤ c.1 ≤ 6`). -/
def isDiamondLe4CodeB (c : PGCode) : Bool :=
  isDiamondCodeB c && decide (c.1 ≤ 6)

/-- Predicate for all `k ≤ 4` diamond codes. -/
def IsDiamondLe4Code (c : PGCode) : Prop := isDiamondLe4CodeB c = true

theorem isDiamondLe4CodeB_primrec : Primrec isDiamondLe4CodeB :=
  Primrec.and.comp isDiamondCodeB_primrec
    (Primrec.nat_le.decide.comp Primrec.fst (Primrec.const 6))

instance (c : PGCode) : Decidable (IsDiamondLe4Code c) := by
  unfold IsDiamondLe4Code; infer_instance

theorem isDiamondLe4Code_computablePred : ComputablePred IsDiamondLe4Code :=
  ⟨fun c => inferInstance, isDiamondLe4CodeB_primrec.to_comp.of_eq fun c => by
    simp [IsDiamondLe4Code]⟩

/-- Combined raw-list decider for `1 ≤ k ≤ 4`. -/
def le4DecideL (k : ℕ) (F : List (List ℕ)) : Bool :=
  if k = 3 then k3DecideL F
  else if k = 4 then k4DecideL F
  else memFL k F []

/-- **Unified `k ≤ 4` completeness on raw lists:** for every `1 ≤ k ≤ 4` and any `F`,
`le4DecideL k F = true` yields an explicit `pathOK` certificate, while `false` refutes
`PGIdentifiable`. -/
theorem le4DecideL_complete {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (F : List (List ℕ)) :
    (le4DecideL k F = true → ∃ cert : CertC, pathOK k F cert = true) ∧
    (le4DecideL k F = false →
      ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (famOf k F)) {vE k} ∅) := by
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · simp only [le4DecideL, show (1 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 4 by decide, ↓reduceIte]
    have h0 : memFL 1 F [] = true ↔ (∅ : Finset (Fin 1)) ∈ famOf 1 F := by
      rw [memFL_iff]; have : codeFinset 1 [] = (∅ : Finset (Fin 1)) := by decide +kernel
      rw [this]
    refine ⟨fun h => ⟨emptyCert 1, pathOK_of_empty_mem (h0.mp h)⟩, fun h => ?_⟩
    exact k1_not_PGID_of_not_empty fun hmem => by have := h0.mpr hmem; rw [h] at this; cases this
  · simp only [le4DecideL, show (2 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 4 by decide, ↓reduceIte]
    have h0 : memFL 2 F [] = true ↔ (∅ : Finset (Fin 2)) ∈ famOf 2 F := by
      rw [memFL_iff]; have : codeFinset 2 [] = (∅ : Finset (Fin 2)) := by decide +kernel
      rw [this]
    refine ⟨fun h => ⟨emptyCert 2, pathOK_of_empty_mem (h0.mp h)⟩, fun h => ?_⟩
    exact k2_not_PGID_of_not_empty fun hmem => by have := h0.mpr hmem; rw [h] at this; cases this
  · simp only [le4DecideL, ↓reduceIte]
    exact k3DecideL_complete F
  · simp only [le4DecideL, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]
    exact k4DecideL_complete F

/-- **HEADLINE THEOREM 1 — Pure mathematical `DupBlockOpSwap` completeness for ALL `1 ≤ k ≤ 4`:**
for every `1 ≤ k ≤ 4` and EVERY hypergraph `ℱ : Finset (Finset (Fin k))` (arbitrary, including
families without singletons or containing `∅`), partial-scope causal identifiability on the
`k`-branch diamond is equivalent to reachability in `DupBlockOpSwapStep ℱ`. -/
theorem diamond_le4_PGIdentifiable_iff_dupPath {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (ℱ : Finset (Finset (Fin k))) :
    PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ ↔
      Relation.ReflTransGen (DupBlockOpSwapStep ℱ)
        (ofDyn ⟨false, false, fun _ => false, []⟩)
        (ofDyn ⟨true, true, fun _ => true, []⟩) := by
  constructor
  · intro hID
    -- Represent `ℱ` as `famOf k F` using `allSubsetsL` / `maskToList`
    let F : List (List ℕ) := (allSubsetsL k).filter (fun l => decide (codeFinset k l ∈ ℱ))
    have hfam : famOf k F = ℱ := by
      ext S
      rw [mem_famOf_iff]
      constructor
      · rintro ⟨l, hl, rfl⟩
        simp only [F, List.mem_filter, decide_eq_true_eq] at hl
        exact hl.2
      · intro hS
        obtain ⟨l, hl, rfl⟩ := exists_mem_allSubsetsL S
        exact ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true hS⟩, rfl⟩
    obtain ⟨hT, hF⟩ := le4DecideL_complete hk1 hk4 F
    cases hd : le4DecideL k F
    · rw [← hfam] at hID
      exact absurd hID (hF hd)
    · obtain ⟨cert, hcert⟩ := hT hd
      have hpath := pathOK_sound hcert
      rwa [hfam] at hpath
  · exact diamond_PGIdentifiable_of_dupPath hk1 ℱ

/-- **HEADLINE THEOREM 2 — Genuine Mathlib-computable `CompleteOn` for `dupPathCalculus` on ALL
`k ≤ 4` diamond codes:** -/
theorem dupPathCalculus_completeOn_le4 :
    CompleteOn dupPathCalculus IsDiamondLe4Code := by
  intro c hc hID
  simp only [IsDiamondLe4Code, isDiamondLe4CodeB, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h3 := three_le_of_isDiamondCode hc.1
  have hb := diamondCode_bridge c hc.1 (c.1 - 2) (by omega)
  rw [readFam_eq_famOf] at hb
  obtain ⟨hT, hF⟩ := le4DecideL_complete (k := c.1 - 2) (by omega) (by omega) (readF c)
  cases hd : le4DecideL (c.1 - 2) (readF c)
  · exact absurd (hb.mp hID) (hF hd)
  · obtain ⟨cert, hcert⟩ := hT hd
    refine ⟨Encodable.encode cert, ?_⟩
    change dupPathCheck c (Encodable.encode cert) = true
    simp [dupPathCheck, hc.1, certOf_encode, hcert]

/-- **HEADLINE THEOREM 3 — `diamondFullCalculus` is also complete on `IsDiamondLe4Code`:** -/
theorem diamondFullCalculus_completeOn_le4 :
    CompleteOn diamondFullCalculus IsDiamondLe4Code := by
  intro c hc hID
  obtain ⟨code, hcode⟩ := dupPathCalculus_completeOn_le4 c hc hID
  exact ⟨code, diamondFullCalculus_extends_dupPathCalculus c code hcode⟩

/-! ### `Primrec` proof for `diamondLe4Decide` and unconditional `IsDelta01` -/

private theorem primrec_evalTree4 {α : Type} [Primcodable α] {F : α → List (List ℕ)}
    (hF : Primrec F) (t : DTree4) : Primrec fun a => evalTree4 (F a) t := by
  induction t with
  | pos _ _ => exact Primrec.const true
  | neg _ _ => exact Primrec.const false
  | node b yes no ihy ihn =>
    exact Primrec.cond
      (primrec_memFL (Primrec.const 4) hF (Primrec.const (maskToList 4 (b + 1))))
      ihy ihn

private theorem primrec_k3DecideL {α : Type} [Primcodable α] {F : α → List (List ℕ)}
    (hF : Primrec F) : Primrec fun a => k3DecideL (F a) :=
  Primrec.or.comp
    (primrec_memFL (Primrec.const 3) hF (Primrec.const []))
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_memFL (Primrec.const 3) hF (Primrec.const [0]))
          (primrec_memFL (Primrec.const 3) hF (Primrec.const [1])))
        (primrec_memFL (Primrec.const 3) hF (Primrec.const [2])))
      (Primrec.or.comp
        (Primrec.or.comp
          (primrec_memFL (Primrec.const 3) hF (Primrec.const [0, 1]))
          (primrec_memFL (Primrec.const 3) hF (Primrec.const [0, 2])))
        (primrec_memFL (Primrec.const 3) hF (Primrec.const [1, 2]))))

private theorem primrec_k4DecideL {α : Type} [Primcodable α] {F : α → List (List ℕ)}
    (hF : Primrec F) : Primrec fun a => k4DecideL (F a) :=
  Primrec.or.comp (primrec_memFL (Primrec.const 4) hF (Primrec.const []))
    (primrec_evalTree4 hF tree4)

private theorem primrec_le4DecideL {α : Type} [Primcodable α] {k : α → ℕ}
    {F : α → List (List ℕ)} (hk : Primrec k) (hF : Primrec F) :
    Primrec fun a => le4DecideL (k a) (F a) :=
  (Primrec.cond (Primrec.eq.decide.comp hk (Primrec.const 3))
    (primrec_k3DecideL hF)
    (Primrec.cond (Primrec.eq.decide.comp hk (Primrec.const 4))
      (primrec_k4DecideL hF)
      (primrec_memFL hk hF (Primrec.const [])))).of_eq fun a => by
    unfold le4DecideL
    by_cases h3 : k a = 3
    · simp [h3]
    · by_cases h4 : k a = 4
      · simp [h4]
      · simp [h3, h4]

/-- **Explicit `Primrec` decision procedure on `PGCode` for ALL `k ≤ 4` diamonds.** -/
def diamondLe4Decide (c : PGCode) : Bool :=
  isDiamondLe4CodeB c && le4DecideL (c.1 - 2) (readF c)

theorem diamondLe4Decide_primrec : Primrec diamondLe4Decide :=
  Primrec.and.comp isDiamondLe4CodeB_primrec
    (primrec_le4DecideL (Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)) readF_primrec)

theorem diamondLe4Decide_iff (c : PGCode) :
    (IsDiamondLe4Code c ∧ PGIdentifiableCode c) ↔ diamondLe4Decide c = true := by
  simp only [diamondLe4Decide, IsDiamondLe4Code, Bool.and_eq_true]
  constructor
  · rintro ⟨hc, hID⟩
    have hc' := hc
    simp only [isDiamondLe4CodeB, Bool.and_eq_true, decide_eq_true_eq] at hc'
    have h3 := three_le_of_isDiamondCode hc'.1
    have hb := diamondCode_bridge c hc'.1 (c.1 - 2) (by omega)
    rw [readFam_eq_famOf] at hb
    obtain ⟨_, hF⟩ := le4DecideL_complete (k := c.1 - 2) (by omega) (by omega) (readF c)
    refine ⟨hc, ?_⟩
    cases hd : le4DecideL (c.1 - 2) (readF c)
    · exact absurd (hb.mp hID) (hF hd)
    · rfl
  · rintro ⟨hc, hd⟩
    have hc' := hc
    simp only [isDiamondLe4CodeB, Bool.and_eq_true, decide_eq_true_eq] at hc'
    have h3 := three_le_of_isDiamondCode hc'.1
    obtain ⟨hT, _⟩ := le4DecideL_complete (k := c.1 - 2) (by omega) (by omega) (readF c)
    obtain ⟨cert, hcert⟩ := hT hd
    exact ⟨hc, PGIdentifiableCode_of_pathOK hc'.1 hcert⟩

/-- **HEADLINE THEOREM 4 — Unconditional `Δ₁⁰` Decidability of ALL `k ≤ 4` Diamonds on `PGCode`
(no `TSOracle`):** -/
theorem diamondLe4_isDelta01 :
    IsDelta01 (fun c : PGCode => IsDiamondLe4Code c ∧ PGIdentifiableCode c) :=
  ⟨diamondLe4Decide, diamondLe4Decide_primrec.to_comp, diamondLe4Decide_iff⟩

end Packaging

end TCDiamondK4Complete
end Causality
