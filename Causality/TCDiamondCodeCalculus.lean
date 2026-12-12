import Causality.TCDupBlockOpSwap
import Causality.TCHorizonComputable
import Causality.TCComputabilityRestored
import Causality.TCDiamondDecideExt

/-!
# Diamond codes, a primitive recursive recognizer, and a path-certificate calculus
(`TCDiamondCodeCalculus`)

Infrastructure for "Goal 2C on all diamonds" in the closure shape
`SoundRECalculus C` + computable class `IsDiamondCode` (+ a future `CompleteOn C IsDiamondCode`,
**not** claimed here) ⟹ `restricted_complete_implies_delta01`.

## 1. Recognizer (`isDiamondCodeB`, `IsDiamondCode`)
* `isDiamondCodeB : PGCode → Bool` is `Primrec` (`isDiamondCodeB_primrec`), so
  `ComputablePred IsDiamondCode` (`isDiamondCode_computablePred`).
* It decides the **semantic** property of `c.toInstance` (all tests go through `codeFinset`,
  `dirL`, `codeLatents`; duplicates, out-of-range entries and edges with `u ≥ v` are harmless):
  `isDiamondCode_iff : IsDiamondCode c ↔ ∃ k, 1 ≤ k ∧ ∃ ℱ, c.toInstance = diamondInst k ℱ`.
* `readF c : List (List ℕ)` reads the branch sets (one per `X_S` premise), `readFam k c` is the
  family it denotes; `toInstance_eq_diamondInst`, `diamondCode_bridge`, `diamondCode_iff`
  identify `PGIdentifiableCode c` with diamond identifiability for that family.
* Coverage: `diamondCode_covers` (every `(k ≥ 1, ℱ)` has a diamond code).

## 2. Path-certificate calculus (`dupPathCalculus`)
* Encoded states `StC`, labels `LabC`, certificates `CertC` (plain `ℕ`/`Bool`/`List`/`×`,
  `Primcodable` by `inferInstance`); decoding `decS : StC → DupState (Fin k)`.
* `stepOK` covers **all** `DupBlockOpSwapStep` constructors: the Level-9 moves (through
  `lift`: `swapK12`, `swapK21`, `swapSet`, `insProj1/2`, `remProj1/2`; and the root-agnostic
  `swapAdj`, `swapP1L`, `swapLP1`, `swapQ2R`, `swapRQ2`) and the `K`-duplication moves
  (`swapSetA/B`, `insProjA/B`, `remProjA/B`, `dupIntro`, `dupElim`, `rkA`, `rkB`).
  Soundness: `stepOK_sound`, `pathOK_sound`. The checker compares unchanged components by
  literal code equality, so it is sound but complete only for certificates that copy them.
* `dupPathCalculus : SoundRECalculus`, `check c code := isDiamondCodeB c && pathOK …`;
  `Computable₂` from `Primrec` combinators (`dupPathCheck_primrec`); soundness via
  `TCDupBlockOpSwap.diamond_PGIdentifiable_of_dupPath` and `diamondCode_bridge`.

## 3. Extra certificate kinds and a three-valued checker
* `posCert1L`: `PosCert` clause 1 (`{1, m, k}` criterion with `critB`) on lists;
  `diamondCodeCalculus` = path certificates or `posCert1L`.
  Not covered: `PosCert` clauses 2 (coprime pair: no `Primrec` gcd in Mathlib) and 3–4
  (quantify over all subsets).
* `diamondCheck3 : PGCode → Option Bool`, `Primrec`, sound both ways (`diamondCheck3_sound`):
  `some true` from `posCert1L`, `some false` from the negative obstructions `mod_dvd`,
  `minSize`, `large_m` (numeric witnesses searched in bounded ranges). `mod_s1_univ` is not used.

## 4. Sanity examples
`exCode123` (`k = 3`, `ℱ = {{0},{1},{2},{0,1},{0,1,2}}`) with a 12-step certificate
`exCert123` using `DUP`, `rkA`, `UNDUP`, `insProj2`, `swapK21`, `swapSet`, `swapQ2R`, `swapK12`,
`swapRQ2`, `remProj2`: `exCert123_pathOK`, `dupPathCalculus_provable_ex`; and
`diamondCheck3_ex`, `diamondCheck3_exNeg`.

No completeness (`CompleteOn`) or `Δ₁⁰` claim is made. No `sorry`, `native_decide`, axioms, or
"decidable ⇒ computable" principle; `decide` is used only on closed concrete examples.
-/

set_option autoImplicit false

namespace Causality
namespace TCDiamondCodeCalculus

open TCInfiniteHierarchy TCFourierObstruction TCHorizonComputable TCDichotomyAndLinearGenInv
open TCDiamondDecideExt

/-! ## 1. The diamond recognizer -/

section Recognizer

/-- Edge test of `diamondDir k` on raw naturals. -/
def diamondDirN (k u v : ℕ) : Bool :=
  (u == 0 && 1 ≤ v && v ≤ k) || (1 ≤ u && u ≤ k && v == k + 1)

theorem diamondDir_eq_N (k : ℕ) (u v : Fin (k + 2)) :
    diamondDir k u v = diamondDirN k u.val v.val := rfl

/-- The branch vertices `[1, …, n - 2]` of a code with `n` vertices. -/
def branchL (n : ℕ) : List ℕ := (List.range (n - 2)).map (· + 1)

/-- `(A, B)` is (semantically) the premise `K = (branchSet, {E})`. -/
def isKPrem (n : ℕ) (p : List ℕ × List ℕ) : Bool :=
  setEqL n p.1 (branchL n) && setEqL n p.2 [n - 1]

/-- `(A, B)` is (semantically) a premise `X_S = ({E}, univ \ (S ∪ {E}))` for some branch set `S`:
`A = {E}`, the anchor `0` is in `B` and `E` is not. -/
def isXPrem (n : ℕ) (p : List ℕ × List ℕ) : Bool :=
  setEqL n p.1 [n - 1] && memL p.2 0 && !memL p.2 (n - 1)

/-- The edge relation of `codeGraph n E _` is exactly `diamondDir (n - 2)`. -/
def edgesOK (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    decide (dirL E u v = diamondDirN (n - 2) u v)

/-- **The diamond-code recognizer.** All tests are semantic (through `codeFinset`, `dirL`,
`codeLatents`), so duplicates, out-of-range entries and edges with `u ≥ v` are harmless. -/
def isDiamondCodeB (c : PGCode) : Bool :=
  decide (3 ≤ c.1) && edgesOK c.1 c.2.1 && decide ((codeLatents c.1 c.2.2.1).length = 0) &&
    c.2.2.2.1.all (fun p => isKPrem c.1 p || isXPrem c.1 p) &&
    c.2.2.2.1.any (isKPrem c.1) &&
    setEqL c.1 c.2.2.2.2.1 [c.1 - 1] && setEqL c.1 c.2.2.2.2.2 []

/-- A code is a diamond code iff the recognizer accepts it. -/
def IsDiamondCode (c : PGCode) : Prop := isDiamondCodeB c = true

/-- The branch set `{i < n - 2 : i + 1 ∉ B}` encoded by the `Y`-list `B` of an `X_S` premise. -/
def branchOfY (n : ℕ) (B : List ℕ) : List ℕ :=
  (List.range (n - 2)).filter (fun i => !memL B (i + 1))

/-- The branch-subset family read off a code: one list per `X_S`-premise. -/
def readF (c : PGCode) : List (List ℕ) :=
  (c.2.2.2.1.filter (isXPrem c.1)).map (fun p => branchOfY c.1 p.2)

/-- The family `ℱ ⊆ 2^{Fin k}` denoted by `readF c`. -/
def readFam (k : ℕ) (c : PGCode) : Finset (Finset (Fin k)) :=
  ((readF c).map (codeFinset k)).toFinset

/-! ### Primitive recursiveness -/

section RecPrimrec

variable {α : Type} [Primcodable α]

theorem primrec_diamondDirN {k u v : α → ℕ} (hk : Primrec k) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a => diamondDirN (k a) (u a) (v a) := by
  have h : Primrec fun a => (decide (u a = 0) && decide (1 ≤ v a) && decide (v a ≤ k a)) ||
      (decide (1 ≤ u a) && decide (u a ≤ k a) && decide (v a = k a + 1)) :=
    Primrec.or.comp
      (Primrec.and.comp (Primrec.and.comp (Primrec.eq.decide.comp hu (Primrec.const 0))
        (Primrec.nat_le.decide.comp (Primrec.const 1) hv)) (Primrec.nat_le.decide.comp hv hk))
      (Primrec.and.comp (Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 1) hu)
        (Primrec.nat_le.decide.comp hu hk))
        (Primrec.eq.decide.comp hv (Primrec.succ.comp hk)))
  exact h.of_eq fun a => by rw [Bool.eq_iff_iff]; simp [diamondDirN]

theorem primrec_branchL {n : α → ℕ} (hn : Primrec n) : Primrec fun a => branchL (n a) :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hn (Primrec.const 2)))
    (Primrec.succ.comp Primrec.snd)

theorem primrec_isKPrem {n : α → ℕ} {p : α → List ℕ × List ℕ} (hn : Primrec n) (hp : Primrec p) :
    Primrec fun a => isKPrem (n a) (p a) :=
  Primrec.and.comp (primrec_setEqL hn (Primrec.fst.comp hp) (primrec_branchL hn))
    (primrec_setEqL hn (Primrec.snd.comp hp)
      (Primrec.list_cons.comp (Primrec.nat_sub.comp hn (Primrec.const 1)) (Primrec.const [])))

theorem primrec_isXPrem {n : α → ℕ} {p : α → List ℕ × List ℕ} (hn : Primrec n) (hp : Primrec p) :
    Primrec fun a => isXPrem (n a) (p a) :=
  Primrec.and.comp
    (Primrec.and.comp (primrec_setEqL hn (Primrec.fst.comp hp)
      (Primrec.list_cons.comp (Primrec.nat_sub.comp hn (Primrec.const 1)) (Primrec.const [])))
      (primrec_memL (Primrec.snd.comp hp) (Primrec.const 0)))
    (Primrec.not.comp (primrec_memL (Primrec.snd.comp hp)
      (Primrec.nat_sub.comp hn (Primrec.const 1))))

theorem primrec_edgesOK {n : α → ℕ} {E : α → List (ℕ × ℕ)} (hn : Primrec n) (hE : Primrec E) :
    Primrec fun a => edgesOK (n a) (E a) :=
  Primrec.list_all (Primrec.list_range.comp hn) <|
    Primrec.list_all (Primrec.list_range.comp (hn.comp Primrec.fst)) <|
      Primrec.eq.decide.comp
        (primrec_dirL (hE.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
          Primrec.snd)
        (primrec_diamondDirN (Primrec.nat_sub.comp (hn.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.const 2)) (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem primrec_branchOfY {n : α → ℕ} {B : α → List ℕ} (hn : Primrec n) (hB : Primrec B) :
    Primrec fun a => branchOfY (n a) (B a) :=
  primrec_list_filter (Primrec.list_range.comp (Primrec.nat_sub.comp hn (Primrec.const 2)))
    (Primrec.not.comp (primrec_memL (hB.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))

end RecPrimrec

theorem primrec_codeN : Primrec (fun c : PGCode => c.1) := Primrec.fst
theorem primrec_codeE : Primrec (fun c : PGCode => c.2.1) := Primrec.fst.comp Primrec.snd
theorem primrec_codeL : Primrec (fun c : PGCode => c.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
theorem primrec_codeD : Primrec (fun c : PGCode => c.2.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
theorem primrec_codeX : Primrec (fun c : PGCode => c.2.2.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
theorem primrec_codeY : Primrec (fun c : PGCode => c.2.2.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

/-- **The recognizer is primitive recursive.** -/
theorem isDiamondCodeB_primrec : Primrec isDiamondCodeB := by
  have hn := primrec_codeN
  have hn1 : Primrec fun c : PGCode => [c.1 - 1] :=
    Primrec.list_cons.comp (Primrec.nat_sub.comp hn (Primrec.const 1)) (Primrec.const [])
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 3) hn)
      (primrec_edgesOK hn primrec_codeE))
      (Primrec.eq.decide.comp (Primrec.list_length.comp (primrec_codeLatents hn primrec_codeL))
        (Primrec.const 0)))
      (Primrec.list_all primrec_codeD (Primrec.or.comp
        (primrec_isKPrem (hn.comp Primrec.fst) Primrec.snd)
        (primrec_isXPrem (hn.comp Primrec.fst) Primrec.snd))))
      (Primrec.list_any primrec_codeD (primrec_isKPrem (hn.comp Primrec.fst) Primrec.snd)))
      (primrec_setEqL hn primrec_codeX hn1))
    (primrec_setEqL hn primrec_codeY (Primrec.const []))

/-- **`IsDiamondCode` is a computable predicate** (Mathlib `ComputablePred`). -/
theorem isDiamondCode_computablePred : ComputablePred IsDiamondCode :=
  ComputablePred.computable_iff.mpr ⟨isDiamondCodeB, isDiamondCodeB_primrec.to_comp, rfl⟩

theorem readF_primrec : Primrec readF :=
  Primrec.list_map (primrec_list_filter primrec_codeD (primrec_isXPrem (primrec_codeN.comp
      Primrec.fst) Primrec.snd))
    (primrec_branchOfY (primrec_codeN.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

end Recognizer

/-! ### Semantics of the recognizer -/

section RecSemantics

/-- The canonical latent-free `PGInstance` of the diamond `(k, ℱ)` (same shape as
`Diamond1mkSpec.toPGInstance` / `DiamondAPSpec.toPGInstance`). -/
def diamondInst (k : ℕ) (ℱ : Finset (Finset (Fin k))) : PGInstance where
  n := k + 2
  m := 0
  G := diamondG0 k
  𝒟 := diamondPremises k ℱ
  X := {vE k}
  Y := ∅

theorem diamondInst_iff (k : ℕ) (ℱ : Finset (Finset (Fin k))) :
    PGIdentifiableInst (diamondInst k ℱ) ↔
      PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅ :=
  diamondG0_iff k _ _ _

/-- A latent-free instance (`I.m = 0`) equals the `Fin 0`-graph instance with the same edges. -/
theorem PGInstance_eq_of_m_eq_zero (I : PGInstance) (hm : I.m = 0)
    (G' : SemiMarkovianGraph (Fin I.n) (Fin 0)) (hG : ∀ u v, I.G.dir u v ↔ G'.dir u v) :
    I = ⟨I.n, 0, G', I.𝒟, I.X, I.Y⟩ := by
  obtain ⟨n, m, G, D, X, Y⟩ := I
  change m = 0 at hm
  subst hm
  exact PGInstance.mk_eq_fin0 hG rfl rfl rfl

theorem mem_branchSet_iff {k : ℕ} (j : Fin (k + 2)) :
    j ∈ branchSet k ↔ 1 ≤ j.val ∧ j.val ≤ k := by
  simp only [branchSet, Finset.mem_image, Finset.mem_univ, true_and, vB, Fin.ext_iff]
  constructor
  · rintro ⟨i, hi⟩
    have := i.isLt
    omega
  · intro h
    exact ⟨⟨j.val - 1, by omega⟩, by simp only; omega⟩

theorem mem_vE_iff {k : ℕ} (j : Fin (k + 2)) :
    j ∈ ({vE k} : Finset (Fin (k + 2))) ↔ j.val = k + 1 := by
  simp [vE, Fin.ext_iff]

theorem mem_XS_iff {k : ℕ} (S : Finset (Fin k)) (j : Fin (k + 2)) :
    j ∈ Finset.univ \ (S.image vB ∪ {vE k}) ↔
      j.val ≠ k + 1 ∧ ∀ i : Fin k, i ∈ S → i.val + 1 ≠ j.val := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
    mem_vE_iff, not_or, not_exists, not_and, vB, Fin.ext_iff]
  tauto

theorem mem_codeFinset_n1 (n : ℕ) (j : Fin n) : j ∈ codeFinset n [n - 1] ↔ j.val = n - 1 := by
  simp [mem_codeFinset]

theorem mem_codeFinset_branchL (n : ℕ) (j : Fin n) :
    j ∈ codeFinset n (branchL n) ↔ 1 ≤ j.val ∧ j.val ≤ n - 2 := by
  simp only [mem_codeFinset, branchL, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, he⟩
    omega
  · intro h
    exact ⟨j.val - 1, by omega, by omega⟩

/-- Finset-level form of the `K` premise on `n` vertices. -/
def KFormF (n : ℕ) (q : Finset (Fin n) × Finset (Fin n)) : Prop :=
  (∀ j : Fin n, j ∈ q.1 ↔ 1 ≤ j.val ∧ j.val ≤ n - 2) ∧ (∀ j : Fin n, j ∈ q.2 ↔ j.val = n - 1)

/-- Finset-level form of an `X_S` premise on `n` vertices. -/
def XFormF (n : ℕ) (q : Finset (Fin n) × Finset (Fin n)) : Prop :=
  (∀ j : Fin n, j ∈ q.1 ↔ j.val = n - 1) ∧ (∀ j : Fin n, j.val = 0 → j ∈ q.2) ∧
    (∀ j : Fin n, j.val = n - 1 → j ∉ q.2)

theorem isKPrem_iff (n : ℕ) (p : List ℕ × List ℕ) :
    isKPrem n p = true ↔ KFormF n (codeFinset n p.1, codeFinset n p.2) := by
  simp only [isKPrem, Bool.and_eq_true, setEqL_iff, Finset.ext_iff, KFormF,
    mem_codeFinset_branchL, mem_codeFinset_n1]

theorem isXPrem_iff (n : ℕ) (hn : 1 ≤ n) (p : List ℕ × List ℕ) :
    isXPrem n p = true ↔ XFormF n (codeFinset n p.1, codeFinset n p.2) := by
  simp only [isXPrem, Bool.and_eq_true, setEqL_iff, Finset.ext_iff, XFormF, mem_codeFinset_n1,
    Bool.not_eq_true', memL_eq_true]
  have hm : memL p.2 (n - 1) = false ↔ n - 1 ∉ p.2 := by
    rw [← memL_eq_true]; simp
  rw [hm]
  constructor
  · rintro ⟨⟨h1, h0⟩, hE⟩
    refine ⟨h1, fun j hj => ?_, fun j hj => ?_⟩
    · rw [mem_codeFinset, hj]; exact h0
    · rw [mem_codeFinset, hj]; exact hE
  · rintro ⟨h1, h0, hE⟩
    refine ⟨⟨h1, ?_⟩, ?_⟩
    · have := h0 ⟨0, by omega⟩ rfl
      rwa [mem_codeFinset] at this
    · have := hE ⟨n - 1, by omega⟩ rfl
      rwa [mem_codeFinset] at this

theorem kForm_K (k : ℕ) : KFormF (k + 2) (branchSet k, {vE k}) :=
  ⟨fun j => by rw [mem_branchSet_iff]; omega, fun j => by rw [mem_vE_iff]; omega⟩

theorem xForm_XS (k : ℕ) (S : Finset (Fin k)) :
    XFormF (k + 2) ({vE k}, Finset.univ \ (S.image vB ∪ {vE k})) := by
  refine ⟨fun j => by rw [mem_vE_iff]; omega, fun j hj => ?_, fun j hj => ?_⟩
  · rw [mem_XS_iff]; exact ⟨by omega, fun i _ => by omega⟩
  · rw [mem_XS_iff]; simp only [ne_eq, not_and, not_forall, not_not]; intro h; omega

theorem diamondPremises_forms (k : ℕ) (ℱ : Finset (Finset (Fin k))) :
    ∀ q ∈ diamondPremises k ℱ, KFormF (k + 2) q ∨ XFormF (k + 2) q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inl (kForm_K k)
  · obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hq
    exact Or.inr (xForm_XS k S)

/-- The `X_S` premise read back from a `Y`-list. -/
theorem codeFinset_xPrem (k : ℕ) (B : List ℕ) (h0 : 0 ∈ B) (hE : k + 1 ∉ B) :
    codeFinset (k + 2) B =
      Finset.univ \ ((codeFinset k (branchOfY (k + 2) B)).image vB ∪ {vE k}) := by
  ext j
  rw [mem_XS_iff, mem_codeFinset]
  simp only [mem_codeFinset, branchOfY, List.mem_filter, List.mem_range, Bool.not_eq_true',
    Nat.add_sub_cancel]
  have hj := j.isLt
  have hmemF : ∀ x, memL B x = false ↔ x ∉ B := fun x => by rw [← memL_eq_true]; simp
  constructor
  · intro hjB
    refine ⟨fun h => hE (h ▸ hjB), fun i ⟨_, hi⟩ he => ?_⟩
    rw [hmemF] at hi
    exact hi (he ▸ hjB)
  · rintro ⟨hne, hall⟩
    by_cases hj0 : j.val = 0
    · rw [hj0]; exact h0
    · by_contra hjB
      exact hall ⟨j.val - 1, by omega⟩ ⟨by simp only; omega, by
        rw [hmemF]; simp only; rwa [show j.val - 1 + 1 = j.val by omega]⟩ (by simp only; omega)

theorem kPrem_eq (k : ℕ) (p : List ℕ × List ℕ) (h : isKPrem (k + 2) p = true) :
    (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2) = (branchSet k, {vE k}) := by
  obtain ⟨h1, h2⟩ := (isKPrem_iff _ p).mp h
  refine Prod.ext (Finset.ext fun j => ?_) (Finset.ext fun j => ?_)
  · rw [h1 j, mem_branchSet_iff]; omega
  · rw [h2 j, mem_vE_iff]; omega

theorem xPrem_eq (k : ℕ) (p : List ℕ × List ℕ) (h : isXPrem (k + 2) p = true) :
    (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2) =
      ({vE k}, Finset.univ \ ((codeFinset k (branchOfY (k + 2) p.2)).image vB ∪ {vE k})) := by
  have h' := h
  simp only [isXPrem, Bool.and_eq_true, Bool.not_eq_true', memL_eq_true] at h'
  obtain ⟨⟨h1, h0⟩, hE⟩ := h'
  have hE' : k + 1 ∉ p.2 := by
    rw [← memL_eq_true]; simpa using hE
  refine Prod.ext ?_ (codeFinset_xPrem k p.2 h0 hE')
  rw [(setEqL_iff _ _ _).mp h1]
  ext j; rw [mem_codeFinset_n1, mem_vE_iff]; omega

/-- **Forward semantics:** a diamond code denotes `diamondInst k (readFam k c)`. -/
theorem toInstance_eq_diamondInst (c : PGCode) (h : IsDiamondCode c) (k : ℕ)
    (hk : c.1 = k + 2) : c.toInstance = diamondInst k (readFam k c) := by
  obtain ⟨n, E, L, Ds, X, Y⟩ := c
  simp only at hk
  subst hk
  have h' := h
  simp only [IsDiamondCode, isDiamondCodeB, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨h3, hEd⟩, hL⟩, hall⟩, hany⟩, hX⟩, hY⟩ := h'
  have hdir : ∀ u v : Fin (k + 2), (codeGraph (k + 2) E L).dir u v ↔ (diamondG0 k).dir u v := by
    intro u v
    rw [codeGraph_dir]
    show dirL E u.val v.val = true ↔ diamondDir k u v = true
    rw [diamondDir_eq_N]
    simp only [edgesOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hEd
    rw [hEd u.val u.isLt v.val v.isLt, Nat.add_sub_cancel]
  refine (PGInstance_eq_of_m_eq_zero _ hL (diamondG0 k) hdir).trans ?_
  have hXe : codeFinset (k + 2) X = {vE k} := by
    rw [(setEqL_iff _ _ _).mp hX]
    ext j; rw [mem_codeFinset_n1, mem_vE_iff]; omega
  have hYe : codeFinset (k + 2) Y = ∅ := by
    rw [(setEqL_iff _ _ _).mp hY, codeFinset_nil]
  have hDe : (Ds.map (fun p => (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2))).toFinset =
      diamondPremises k (readFam k (k + 2, E, L, Ds, X, Y)) := by
    ext q
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall p hp) with hK | hXp
      · rw [kPrem_eq k p hK]; exact Finset.mem_insert_self _ _
      · rw [xPrem_eq k p hXp]
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, ?_, rfl⟩)
        simp only [readFam, readF, List.mem_toFinset, List.mem_map, List.mem_filter]
        exact ⟨_, ⟨p, ⟨hp, hXp⟩, rfl⟩, rfl⟩
    · intro hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · obtain ⟨p, hp, hK⟩ := List.any_eq_true.mp hany
        exact ⟨p, hp, kPrem_eq k p hK⟩
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hq
        simp only [readFam, readF, List.mem_toFinset, List.mem_map, List.mem_filter] at hS
        obtain ⟨_, ⟨p, ⟨hp, hXp⟩, rfl⟩, rfl⟩ := hS
        exact ⟨p, hp, xPrem_eq k p hXp⟩
  show PGInstance.mk (k + 2) 0 (diamondG0 k)
    (Ds.map (fun p => (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2))).toFinset
    (codeFinset (k + 2) X) (codeFinset (k + 2) Y) = _
  rw [hXe, hYe, hDe]
  rfl

/-- `KFormF` / `XFormF` statements transported along an instance equality. -/
def PremFormsP (I : PGInstance) : Prop :=
  (∀ q ∈ I.𝒟, KFormF I.n q ∨ XFormF I.n q) ∧ ∃ q ∈ I.𝒟, KFormF I.n q

def EdgeP (I : PGInstance) : Prop :=
  ∀ u v : Fin I.n, I.G.dir u v ↔ diamondDirN (I.n - 2) u.val v.val = true

def XYP (I : PGInstance) : Prop :=
  (∀ j : Fin I.n, j ∈ I.X ↔ j.val = I.n - 1) ∧ I.Y = ∅

theorem diamondInst_props (k : ℕ) (ℱ : Finset (Finset (Fin k))) :
    PremFormsP (diamondInst k ℱ) ∧ EdgeP (diamondInst k ℱ) ∧ XYP (diamondInst k ℱ) := by
  refine ⟨⟨diamondPremises_forms k ℱ, _, Finset.mem_insert_self _ _, kForm_K k⟩, ?_, ?_⟩
  · show ∀ u v : Fin (k + 2), diamondDir k u v = true ↔ diamondDirN (k + 2 - 2) u.val v.val = true
    intro u v
    rw [diamondDir_eq_N, show k + 2 - 2 = k by omega]
  · refine ⟨?_, rfl⟩
    show ∀ j : Fin (k + 2), j ∈ ({vE k} : Finset (Fin (k + 2))) ↔ j.val = k + 2 - 1
    intro j
    rw [mem_vE_iff]
    omega

/-- **Backward semantics:** every code denoting a diamond instance is recognized. -/
theorem isDiamondCode_of_toInstance_eq (c : PGCode) (k : ℕ) (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin k))) (h : c.toInstance = diamondInst k ℱ) : IsDiamondCode c := by
  have hn : c.1 = k + 2 := congrArg PGInstance.n h
  have hm : (codeLatents c.1 c.2.2.1).length = 0 := congrArg PGInstance.m h
  obtain ⟨hP, hE, hXY⟩ := diamondInst_props k ℱ
  rw [← h] at hP hE hXY
  obtain ⟨n, E, L, Ds, X, Y⟩ := c
  simp only at hn hm
  subst hn
  have hD : ∀ q, q ∈ (Ds.map (fun p => (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2))).toFinset ↔
      ∃ p ∈ Ds, (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2) = q := by
    intro q
    rw [List.mem_toFinset, List.mem_map]
  have hPall : ∀ q ∈ (Ds.map (fun p => (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2))).toFinset,
      KFormF (k + 2) q ∨ XFormF (k + 2) q := hP.1
  have hPK : ∃ q ∈ (Ds.map (fun p => (codeFinset (k + 2) p.1, codeFinset (k + 2) p.2))).toFinset,
      KFormF (k + 2) q := hP.2
  have hE' : ∀ u v : Fin (k + 2),
      (codeGraph (k + 2) E L).dir u v ↔ diamondDirN (k + 2 - 2) u.val v.val = true := hE
  have hXc : ∀ j : Fin (k + 2), j ∈ codeFinset (k + 2) X ↔ j.val = k + 2 - 1 := hXY.1
  have hYc : codeFinset (k + 2) Y = ∅ := hXY.2
  obtain ⟨q, hq, hqK⟩ := hPK
  simp only [IsDiamondCode, isDiamondCodeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨by omega, ?_⟩, hm⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [edgesOK, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro u hu v hv
    have := hE' ⟨u, hu⟩ ⟨v, hv⟩
    rw [codeGraph_dir] at this
    exact Bool.eq_iff_iff.mpr this
  · refine List.all_eq_true.mpr fun p hp => ?_
    rcases hPall _ ((hD _).mpr ⟨p, hp, rfl⟩) with hK | hX
    · rw [(isKPrem_iff _ p).mpr hK]; rfl
    · rw [(isXPrem_iff _ (by omega) p).mpr hX, Bool.or_true]
  · obtain ⟨p, hp, rfl⟩ := (hD q).mp hq
    exact List.any_eq_true.mpr ⟨p, hp, (isKPrem_iff _ p).mpr hqK⟩
  · rw [setEqL_iff]
    ext j
    rw [mem_codeFinset_n1]
    exact hXc j
  · rw [setEqL_iff, codeFinset_nil]
    exact hYc

/-- **The recognizer decides exactly the semantic property** "`c` denotes a diamond instance
`diamondInst k ℱ` with `k ≥ 1`". -/
theorem isDiamondCode_iff (c : PGCode) :
    IsDiamondCode c ↔
      ∃ k, 1 ≤ k ∧ ∃ ℱ : Finset (Finset (Fin k)), c.toInstance = diamondInst k ℱ := by
  constructor
  · intro h
    have h3 : 3 ≤ c.1 := by
      have h' := h
      simp only [IsDiamondCode, isDiamondCodeB, Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.1.1.1.1.1.1
    exact ⟨c.1 - 2, by omega, _, toInstance_eq_diamondInst c h (c.1 - 2) (by omega)⟩
  · rintro ⟨k, hk, ℱ, h⟩
    exact isDiamondCode_of_toInstance_eq c k hk ℱ h

/-- **Bridge to diamond identifiability (`diamondCode_iff`).** For a diamond code `c` there are
`k ≥ 1` with `c.1 = k + 2` and the family `ℱ = readFam k c` read off the premise lists, such that
`PGIdentifiableCode c` is exactly identifiability of the diamond `(diamondGraph k, ℱ)`. -/
theorem diamondCode_iff (c : PGCode) (h : IsDiamondCode c) :
    ∃ k, ∃ _hk : 1 ≤ k, ∃ ℱ : Finset (Finset (Fin k)),
      c.1 = k + 2 ∧ ℱ = ((readF c).map (codeFinset k)).toFinset ∧
      (PGIdentifiableCode c ↔
        PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅) := by
  have h3 : 3 ≤ c.1 := by
    have h' := h
    simp only [IsDiamondCode, isDiamondCodeB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.1.1.1.1.1
  refine ⟨c.1 - 2, by omega, readFam (c.1 - 2) c, by omega, rfl, ?_⟩
  unfold PGIdentifiableCode
  rw [toInstance_eq_diamondInst c h (c.1 - 2) (by omega)]
  exact diamondInst_iff _ _

/-- The bridge with an explicit `k`. -/
theorem diamondCode_bridge (c : PGCode) (h : IsDiamondCode c) (k : ℕ) (hk : c.1 = k + 2) :
    PGIdentifiableCode c ↔
      PGIdentifiable (diamondGraph k) (diamondPremises k (readFam k c)) {vE k} ∅ := by
  unfold PGIdentifiableCode
  rw [toInstance_eq_diamondInst c h k hk]
  exact diamondInst_iff _ _

/-- **Coverage (`diamondCode_covers`):** every diamond `(k ≥ 1, ℱ)` has a diamond code. -/
theorem diamondCode_covers (k : ℕ) (hk : 1 ≤ k) (ℱ : Finset (Finset (Fin k))) :
    ∃ c : PGCode, IsDiamondCode c ∧ c.toInstance = diamondInst k ℱ ∧
      (PGIdentifiableCode c ↔
        PGIdentifiable (diamondGraph k) (diamondPremises k ℱ) {vE k} ∅) := by
  obtain ⟨c, hc⟩ := exists_code_of_markovian_topological (diamondInst k ℱ) rfl (fun u v h => by
    change diamondDir k u v = true at h
    simp only [diamondDir, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨h0, h1⟩, _⟩ | ⟨⟨_, h2⟩, hk⟩ <;> omega)
  refine ⟨c, isDiamondCode_of_toInstance_eq c k hk ℱ hc, hc, ?_⟩
  unfold PGIdentifiableCode
  rw [hc]
  exact diamondInst_iff _ _

end RecSemantics


/-! ## 2. A path-certificate calculus for `DupBlockOpSwapStep` -/

section PathCalculus

open TCTNGenInvL8 TCTNGenInvL9 TCDupBlockOpSwap

/-! ### Encodings -/

/-- Encoded root data `(U, a, mA, b, mB)`: for a single root only `a` (model) and `mA` (mask)
are read. Finsets of `Fin k` are lists read through `codeFinset k`; masks are lists of the
indices where the mask is `true`. -/
abbrev RootC : Type := List ℕ × Bool × List ℕ × Bool × List ℕ

/-- Encoded active list: `(S, kind code)`. -/
abbrev ActC : Type := List (List ℕ × ℕ)

/-- Encoded state `(isDup, root, sW, active)`. -/
abbrev StC : Type := Bool × RootC × Bool × ActC

/-- Step label `(rule, S, j)`. -/
abbrev LabC : Type := ℕ × List ℕ × ℕ

/-- A path certificate: a list of `(label, next state)`. -/
abbrev CertC : Type := List (LabC × StC)

example : Primcodable CertC := inferInstance

abbrev stDup (s : StC) : Bool := s.1
abbrev stRoot (s : StC) : RootC := s.2.1
abbrev stU (s : StC) : List ℕ := s.2.1.1
abbrev stA (s : StC) : Bool := s.2.1.2.1
abbrev stMA (s : StC) : List ℕ := s.2.1.2.2.1
abbrev stB (s : StC) : Bool := s.2.1.2.2.2.1
abbrev stMB (s : StC) : List ℕ := s.2.1.2.2.2.2
abbrev stW (s : StC) : Bool := s.2.2.1
abbrev stAct (s : StC) : ActC := s.2.2.2

/-- Kind codes: `1 ↦ proj1`, `2 ↦ proj2`, `3 ↦ leftFact`, `4 ↦ rightFact`, otherwise `free`. -/
def kindOf : ℕ → BlockOpKind
  | 1 => .proj1
  | 2 => .proj2
  | 3 => .leftFact
  | 4 => .rightFact
  | _ => .free

def maskOf (k : ℕ) (l : List ℕ) : Fin k → Bool := fun i => memL l i.val

def decAct (k : ℕ) (a : ActC) : List (Finset (Fin k) × BlockOpKind) :=
  a.map (fun p => (codeFinset k p.1, kindOf p.2))

def decRoot (k : ℕ) (s : StC) : DupRoot (Fin k) :=
  cond (stDup s)
    (.dup (codeFinset k (stU s)) (stA s) (maskOf k (stMA s)) (stB s) (maskOf k (stMB s)))
    (.single (stA s) (maskOf k (stMA s)))

/-- Decoding of an encoded state. -/
def decS (k : ℕ) (s : StC) : DupState (Fin k) := ⟨decRoot k s, stW s, decAct k (stAct s)⟩

/-- The family denoted by a list of branch lists. -/
def famOf (k : ℕ) (F : List (List ℕ)) : Finset (Finset (Fin k)) :=
  (F.map (codeFinset k)).toFinset

theorem readFam_eq_famOf (k : ℕ) (c : PGCode) : readFam k c = famOf k (readF c) := rfl

/-! ### Boolean helpers and their meaning -/

def uniL (k : ℕ) (l : List ℕ) (a : Bool) : Bool :=
  (List.range k).all (fun i => decide (memL l i = a))

def onSL (k : ℕ) (S l : List ℕ) (w : Bool) : Bool :=
  (List.range k).all (fun i => !memL S i || decide (memL l i = w))

def flipL (k : ℕ) (S : List ℕ) (w : Bool) (l l' : List ℕ) : Bool :=
  (List.range k).all (fun i => decide (memL l' i = cond (memL S i) (!w) (memL l i)))

def actDisjL (k : ℕ) (S : List ℕ) (act : ActC) : Bool :=
  act.all (fun p => disjL k S p.1)

def memFL (k : ℕ) (F : List (List ℕ)) (S : List ℕ) : Bool :=
  F.any (fun l => setEqL k l S)

def isProjC (j : ℕ) : Bool := decide (j = 1) || decide (j = 2)

theorem uniL_spec {k : ℕ} {l : List ℕ} {a : Bool} (h : uniL k l a = true) :
    ∀ i, maskOf k l i = a := fun i => by
  simp only [uniL, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i.val i.isLt

theorem uniL_fun {k : ℕ} {l : List ℕ} {a : Bool} (h : uniL k l a = true) :
    maskOf k l = fun _ => a := funext (uniL_spec h)

theorem onSL_spec {k : ℕ} {S l : List ℕ} {w : Bool} (h : onSL k S l w = true) :
    ∀ i ∈ codeFinset k S, maskOf k l i = w := fun i hi => by
  simp only [onSL, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rcases h i.val i.isLt with h1 | h1
  · rw [mem_codeFinset, ← memL_eq_true] at hi
    rw [hi] at h1; cases h1
  · exact h1

theorem flipL_spec {k : ℕ} {S : List ℕ} {w : Bool} {l l' : List ℕ}
    (h : flipL k S w l l' = true) :
    maskOf k l' = fun i => if i ∈ codeFinset k S then !w else maskOf k l i := by
  funext i
  simp only [flipL, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have h1 := h i.val i.isLt
  simp only [maskOf, mem_codeFinset, ← memL_eq_true]
  rw [h1]
  cases memL S i.val <;> rfl

theorem actDisjL_spec {k : ℕ} {S : List ℕ} {act : ActC} (h : actDisjL k S act = true) :
    ActiveDisjointFrom (codeFinset k S) (decAct k act) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (disjL_iff k S q.1).mp (List.all_eq_true.mp h q hq)

theorem memFL_spec {k : ℕ} {F : List (List ℕ)} {S : List ℕ} (h : memFL k F S = true) :
    codeFinset k S ∈ famOf k F := by
  obtain ⟨l, hl, he⟩ := List.any_eq_true.mp h
  rw [famOf, List.mem_toFinset, List.mem_map]
  exact ⟨l, hl, (setEqL_iff k l S).mp he⟩

theorem kindOf_proj {j : ℕ} (h : isProjC j = true) : kindOf j = projKind (decide (j = 2)) := by
  simp only [isProjC, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl <;> rfl

theorem list_split2 {β : Type} (l : List β) (j : ℕ) (d : β) (h : j + 2 ≤ l.length) :
    l = l.take j ++ l.getD j d :: l.getD (j + 1) d :: l.drop (j + 2) := by
  conv_lhs => rw [← List.take_append_drop j l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by omega),
    List.getElem?_eq_getElem (show j + 1 < l.length by omega)]

/-! ### Rule checks -/

/-- Default active entry. -/
def dfltA : List ℕ × ℕ := ([], 0)

/-- Same root data (literal equality of codes). -/
def rootSame (s s' : StC) : Bool := decide (stDup s' = stDup s) && decide (stRoot s' = stRoot s)

/-- Rule 0: Level-9 `swapK12` (lifted). -/
def chkK12 (k : ℕ) (s s' : StC) : Bool :=
  !stDup s && !stDup s' && !stA s && uniL k (stMA s) false && stA s' && uniL k (stMA s') true &&
    decide (stW s' = stW s) && decide (stAct s' = stAct s)

/-- Rule 1: Level-9 `swapK21` (lifted). -/
def chkK21 (k : ℕ) (s s' : StC) : Bool :=
  !stDup s && !stDup s' && stA s && uniL k (stMA s) true && !stA s' && uniL k (stMA s') false &&
    decide (stW s' = stW s) && decide (stAct s' = stAct s)

/-- Rule 2: `swapAdj` at position `j` (any root). -/
def chkAdj (k : ℕ) (s : StC) (j : ℕ) (s' : StC) : Bool :=
  rootSame s s' && decide (stW s' = stW s) && decide (j + 2 ≤ (stAct s).length) &&
    disjL k ((stAct s).getD j dfltA).1 ((stAct s).getD (j + 1) dfltA).1 &&
    decide (stAct s' = (stAct s).take j ++
      (stAct s).getD (j + 1) dfltA :: (stAct s).getD j dfltA :: (stAct s).drop (j + 2))

/-- Rule 3: Level-9 `swapSet` (`RX` on a single root, lifted). -/
def chkSet (k : ℕ) (F : List (List ℕ)) (s : StC) (S : List ℕ) (s' : StC) : Bool :=
  !stDup s && !stDup s' && decide (stA s' = stA s) && decide (stW s' = !stW s) &&
    decide (stAct s' = stAct s) && memFL k F S && actDisjL k S (stAct s) &&
    onSL k S (stMA s) (stW s) && flipL k S (stW s) (stMA s) (stMA s')

/-- Rule 4: Level-9 `insProj1/2` (lifted); `j ∈ {1, 2}` is the kind code. -/
def chkIns (k : ℕ) (s : StC) (S : List ℕ) (j : ℕ) (s' : StC) : Bool :=
  !stDup s && !stDup s' && decide (stA s' = stA s) && decide (stMA s' = stMA s) &&
    decide (stW s' = stW s) && isProjC j && decide (stAct s' = (S, j) :: stAct s) &&
    actDisjL k S (stAct s) && onSL k S (stMA s) (decide (j = 2))

/-- Rule 5: Level-9 `remProj1/2` (lifted). -/
def chkRem (k : ℕ) (s : StC) (S : List ℕ) (j : ℕ) (s' : StC) : Bool :=
  !stDup s && !stDup s' && decide (stA s' = stA s) && decide (stMA s' = stMA s) &&
    decide (stW s' = stW s) && isProjC j && decide (stAct s = (S, j) :: stAct s') &&
    actDisjL k S (stAct s') && onSL k S (stMA s) (decide (j = 2))

/-- Rules 6–9: the layer moves `swapP1L`, `swapLP1`, `swapQ2R`, `swapRQ2` (any root). -/
def chkLayer (w0 w1 : Bool) (k0 k1 : ℕ) (k : ℕ) (F : List (List ℕ)) (s : StC) (S : List ℕ)
    (s' : StC) : Bool :=
  rootSame s s' && decide (stW s = w0) && decide (stW s' = w1) &&
    decide (stAct s = (S, k0) :: (stAct s).tail) && decide (stAct s' = (S, k1) :: (stAct s).tail) &&
    memFL k F S && actDisjL k S (stAct s).tail

/-- Rule 10: `swapSetA`. -/
def chkSetA (k : ℕ) (F : List (List ℕ)) (s : StC) (S : List ℕ) (s' : StC) : Bool :=
  stDup s && stDup s' && decide (stU s' = stU s) && decide (stA s' = stA s) &&
    decide (stB s' = stB s) && decide (stMB s' = stMB s) && decide (stW s' = !stW s) &&
    decide (stAct s' = stAct s) && memFL k F S && subL k S (stU s) && actDisjL k S (stAct s) &&
    onSL k S (stMA s) (stW s) && flipL k S (stW s) (stMA s) (stMA s')

/-- Rule 11: `swapSetB`. -/
def chkSetB (k : ℕ) (F : List (List ℕ)) (s : StC) (S : List ℕ) (s' : StC) : Bool :=
  stDup s && stDup s' && decide (stU s' = stU s) && decide (stA s' = stA s) &&
    decide (stB s' = stB s) && decide (stMA s' = stMA s) && decide (stW s' = !stW s) &&
    decide (stAct s' = stAct s) && memFL k F S && disjL k S (stU s) && actDisjL k S (stAct s) &&
    onSL k S (stMB s) (stW s) && flipL k S (stW s) (stMB s) (stMB s')

/-- Rule 12: `insProjA`. -/
def chkInsA (k : ℕ) (s : StC) (S : List ℕ) (j : ℕ) (s' : StC) : Bool :=
  stDup s && rootSame s s' && decide (stW s' = stW s) && isProjC j &&
    decide (stAct s' = (S, j) :: stAct s) && subL k S (stU s) && actDisjL k S (stAct s) &&
    onSL k S (stMA s) (decide (j = 2))

/-- Rule 13: `remProjA`. -/
def chkRemA (k : ℕ) (s : StC) (S : List ℕ) (j : ℕ) (s' : StC) : Bool :=
  stDup s && rootSame s s' && decide (stW s' = stW s) && isProjC j &&
    decide (stAct s = (S, j) :: stAct s') && subL k S (stU s) && actDisjL k S (stAct s') &&
    onSL k S (stMA s) (decide (j = 2))

/-- Rule 14: `insProjB`. -/
def chkInsB (k : ℕ) (s : StC) (S : List ℕ) (j : ℕ) (s' : StC) : Bool :=
  stDup s && rootSame s s' && decide (stW s' = stW s) && isProjC j &&
    decide (stAct s' = (S, j) :: stAct s) && disjL k S (stU s) && actDisjL k S (stAct s) &&
    onSL k S (stMB s) (decide (j = 2))

/-- Rule 15: `remProjB`. -/
def chkRemB (k : ℕ) (s : StC) (S : List ℕ) (j : ℕ) (s' : StC) : Bool :=
  stDup s && rootSame s s' && decide (stW s' = stW s) && isProjC j &&
    decide (stAct s = (S, j) :: stAct s') && disjL k S (stU s) && actDisjL k S (stAct s') &&
    onSL k S (stMB s) (decide (j = 2))

/-- Rule 16: `dupIntro` (`DUP`). -/
def chkDup (k : ℕ) (s s' : StC) : Bool :=
  !stDup s && stDup s' && uniL k (stMA s) (stA s) && uniL k (stMA s') (stA s') &&
    uniL k (stMB s') (stB s') && decide (stW s' = stW s) && decide (stAct s' = stAct s)

/-- Rule 17: `dupElim` (`UNDUP`). -/
def chkUndup (k : ℕ) (s s' : StC) : Bool :=
  stDup s && !stDup s' && uniL k (stMA s) (stA s) && uniL k (stMB s) (stB s) &&
    uniL k (stMA s') (stA s') && decide (stW s' = stW s) && decide (stAct s' = stAct s)

/-- Rule 18: `rkA`. -/
def chkRKa (k : ℕ) (s s' : StC) : Bool :=
  stDup s && stDup s' && decide (stU s' = stU s) && uniL k (stMA s) (stA s) &&
    uniL k (stMA s') (stA s') && decide (stB s' = stB s) && decide (stMB s' = stMB s) &&
    decide (stW s' = stW s) && decide (stAct s' = stAct s)

/-- Rule 19: `rkB`. -/
def chkRKb (k : ℕ) (s s' : StC) : Bool :=
  stDup s && stDup s' && decide (stU s' = stU s) && uniL k (stMB s) (stB s) &&
    uniL k (stMB s') (stB s') && decide (stA s' = stA s) && decide (stMA s' = stMA s) &&
    decide (stW s' = stW s) && decide (stAct s' = stAct s)

/-- **The step checker.** Label `(r, S, j)`: rule number `r`, a set `S`, and an index / kind
code `j`. -/
def stepOK (k : ℕ) (F : List (List ℕ)) (s : StC) (lab : LabC) (s' : StC) : Bool :=
  (decide (lab.1 = 0) && chkK12 k s s') ||
  ((decide (lab.1 = 1) && chkK21 k s s') ||
  ((decide (lab.1 = 2) && chkAdj k s lab.2.2 s') ||
  ((decide (lab.1 = 3) && chkSet k F s lab.2.1 s') ||
  ((decide (lab.1 = 4) && chkIns k s lab.2.1 lab.2.2 s') ||
  ((decide (lab.1 = 5) && chkRem k s lab.2.1 lab.2.2 s') ||
  ((decide (lab.1 = 6) && chkLayer false true 1 3 k F s lab.2.1 s') ||
  ((decide (lab.1 = 7) && chkLayer true false 3 1 k F s lab.2.1 s') ||
  ((decide (lab.1 = 8) && chkLayer true false 2 4 k F s lab.2.1 s') ||
  ((decide (lab.1 = 9) && chkLayer false true 4 2 k F s lab.2.1 s') ||
  ((decide (lab.1 = 10) && chkSetA k F s lab.2.1 s') ||
  ((decide (lab.1 = 11) && chkSetB k F s lab.2.1 s') ||
  ((decide (lab.1 = 12) && chkInsA k s lab.2.1 lab.2.2 s') ||
  ((decide (lab.1 = 13) && chkRemA k s lab.2.1 lab.2.2 s') ||
  ((decide (lab.1 = 14) && chkInsB k s lab.2.1 lab.2.2 s') ||
  ((decide (lab.1 = 15) && chkRemB k s lab.2.1 lab.2.2 s') ||
  ((decide (lab.1 = 16) && chkDup k s s') ||
  ((decide (lab.1 = 17) && chkUndup k s s') ||
  ((decide (lab.1 = 18) && chkRKa k s s') ||
  (decide (lab.1 = 19) && chkRKb k s s')))))))))))))))))))

/-! ### Soundness of the step checker -/

theorem decS_false (k : ℕ) (U : List ℕ) (a : Bool) (mA : List ℕ) (b : Bool) (mB : List ℕ)
    (w : Bool) (act : ActC) :
    decS k (false, (U, a, mA, b, mB), w, act) = ⟨.single a (maskOf k mA), w, decAct k act⟩ := rfl

theorem decS_true (k : ℕ) (U : List ℕ) (a : Bool) (mA : List ℕ) (b : Bool) (mB : List ℕ)
    (w : Bool) (act : ActC) :
    decS k (true, (U, a, mA, b, mB), w, act) =
      ⟨.dup (codeFinset k U) a (maskOf k mA) b (maskOf k mB), w, decAct k act⟩ := rfl

theorem decS_gen (k : ℕ) (d : Bool) (r : RootC) (w : Bool) (act : ActC) :
    decS k (d, r, w, act) = ⟨decRoot k (d, r, false, []), w, decAct k act⟩ := rfl

theorem decAct_cons (k : ℕ) (S : List ℕ) (j : ℕ) (act : ActC) :
    decAct k ((S, j) :: act) = (codeFinset k S, kindOf j) :: decAct k act := rfl

theorem actDisj_all {k : ℕ} {S : List ℕ} {act : ActC} (h : actDisjL k S act = true) :
    (decAct k act).all (fun p => decide (Disjoint (codeFinset k S) p.1)) = true :=
  List.all_eq_true.mpr fun p hp => decide_eq_true (actDisjL_spec h p hp)

variable {k : ℕ} {F : List (List ℕ)}

theorem chkK12_sound {s s' : StC} (h : chkK12 k s s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkK12, stDup, stA, stMA, stW, stAct, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, ha⟩, hm⟩, ha'⟩, hm'⟩, hw⟩, hact⟩ := h
  subst hd hd' ha ha' hw hact
  rw [decS_false, decS_false, uniL_fun hm, uniL_fun hm']
  exact DupBlockOpSwapStep.lift (DynBlockOpSwapStep.swapK12 _ _)

theorem chkK21_sound {s s' : StC} (h : chkK21 k s s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkK21, stDup, stA, stMA, stW, stAct, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, ha⟩, hm⟩, ha'⟩, hm'⟩, hw⟩, hact⟩ := h
  subst hd hd' ha ha' hw hact
  rw [decS_false, decS_false, uniL_fun hm, uniL_fun hm']
  exact DupBlockOpSwapStep.lift (DynBlockOpSwapStep.swapK21 _ _)

theorem chkAdj_sound {s s' : StC} {j : ℕ} (h : chkAdj k s j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, r, w, act⟩ := s
  obtain ⟨d', r', w', act'⟩ := s'
  simp only [chkAdj, rootSame, stDup, stRoot, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hr⟩, hw⟩, hlen⟩, hdisj⟩, hact⟩ := h
  subst hd hr hw hact
  rw [decS_gen, decS_gen]
  have e : decAct k act = decAct k (act.take j) ++
      (codeFinset k (act.getD j dfltA).1, kindOf (act.getD j dfltA).2) ::
      (codeFinset k (act.getD (j + 1) dfltA).1, kindOf (act.getD (j + 1) dfltA).2) ::
      decAct k (act.drop (j + 2)) := by
    conv_lhs => rw [list_split2 act j dfltA hlen]
    simp [decAct]
  have e' : decAct k (act.take j ++ act.getD (j + 1) dfltA :: act.getD j dfltA ::
      act.drop (j + 2)) = decAct k (act.take j) ++
      (codeFinset k (act.getD (j + 1) dfltA).1, kindOf (act.getD (j + 1) dfltA).2) ::
      (codeFinset k (act.getD j dfltA).1, kindOf (act.getD j dfltA).2) ::
      decAct k (act.drop (j + 2)) := by
    simp [decAct]
  rw [e, e']
  exact DupBlockOpSwapStep.swapAdj _ _ _ _ _ _ _ _ ((disjL_iff _ _ _).mp hdisj)

theorem chkSet_sound {s s' : StC} {S : List ℕ} (h : chkSet k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkSet, stDup, stA, stMA, stW, stAct, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, ha⟩, hw⟩, hact⟩, hS⟩, hdisj⟩, hon⟩, hflip⟩ := h
  subst hd hd' ha hw hact
  rw [decS_false, decS_false, flipL_spec hflip]
  exact DupBlockOpSwapStep.lift (DynBlockOpSwapStep.swapSet _ _ _ _ _ (memFL_spec hS)
    (actDisjL_spec hdisj) (onSL_spec hon))

theorem chkIns_sound {s s' : StC} {S : List ℕ} {j : ℕ} (h : chkIns k s S j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkIns, stDup, stA, stMA, stW, stAct, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, ha⟩, hm⟩, hw⟩, hj⟩, hact⟩, hdisj⟩, hon⟩ := h
  subst hd hd' ha hm hw hact
  rw [decS_false, decS_false, decAct_cons, kindOf_proj hj]
  exact stepInsR _ (actDisj_all hdisj) (onSL_spec hon)

theorem chkRem_sound {s s' : StC} {S : List ℕ} {j : ℕ} (h : chkRem k s S j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkRem, stDup, stA, stMA, stW, stAct, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, ha⟩, hm⟩, hw⟩, hj⟩, hact⟩, hdisj⟩, hon⟩ := h
  subst hd hd' ha hm hw hact
  rw [decS_false, decS_false, decAct_cons, kindOf_proj hj]
  exact stepRemR _ (actDisj_all hdisj) (onSL_spec hon)

theorem chkLayer_unpack {w0 w1 : Bool} {k0 k1 : ℕ} {s s' : StC} {S : List ℕ}
    (h : chkLayer w0 w1 k0 k1 k F s S s' = true) :
    ∃ r tl, decS k s = ⟨r, w0, (codeFinset k S, kindOf k0) :: decAct k tl⟩ ∧
      decS k s' = ⟨r, w1, (codeFinset k S, kindOf k1) :: decAct k tl⟩ ∧
      codeFinset k S ∈ famOf k F ∧ ActiveDisjointFrom (codeFinset k S) (decAct k tl) := by
  obtain ⟨d, r, w, act⟩ := s
  obtain ⟨d', r', w', act'⟩ := s'
  simp only [chkLayer, rootSame, stDup, stRoot, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hr⟩, hw⟩, hw'⟩, hact⟩, hact'⟩, hS⟩, hdisj⟩ := h
  subst hd hr hw hw' hact'
  refine ⟨_, act.tail, ?_, rfl, memFL_spec hS, actDisjL_spec hdisj⟩
  conv_lhs => rw [hact]
  rfl

theorem chkP1L_sound {s s' : StC} {S : List ℕ} (h : chkLayer false true 1 3 k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨r, tl, e, e', hS, hd⟩ := chkLayer_unpack h
  rw [e, e']
  exact DupBlockOpSwapStep.swapP1L r _ _ hS hd

theorem chkLP1_sound {s s' : StC} {S : List ℕ} (h : chkLayer true false 3 1 k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨r, tl, e, e', hS, hd⟩ := chkLayer_unpack h
  rw [e, e']
  exact DupBlockOpSwapStep.swapLP1 r _ _ hS hd

theorem chkQ2R_sound {s s' : StC} {S : List ℕ} (h : chkLayer true false 2 4 k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨r, tl, e, e', hS, hd⟩ := chkLayer_unpack h
  rw [e, e']
  exact DupBlockOpSwapStep.swapQ2R r _ _ hS hd

theorem chkRQ2_sound {s s' : StC} {S : List ℕ} (h : chkLayer false true 4 2 k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨r, tl, e, e', hS, hd⟩ := chkLayer_unpack h
  rw [e, e']
  exact DupBlockOpSwapStep.swapRQ2 r _ _ hS hd

theorem chkSetA_sound {s s' : StC} {S : List ℕ} (h : chkSetA k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkSetA, stDup, stU, stA, stMA, stB, stMB, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, hU⟩, ha⟩, hb⟩, hmB⟩, hw⟩, hact⟩, hS⟩, hSU⟩, hdisj⟩, hon⟩,
    hflip⟩ := h
  subst hd hd' hU ha hb hmB hw hact
  rw [decS_true, decS_true, flipL_spec hflip]
  exact DupBlockOpSwapStep.swapSetA _ _ _ _ _ _ _ _ (memFL_spec hS) ((subL_iff _ _ _).mp hSU)
    (actDisjL_spec hdisj) (onSL_spec hon)

theorem chkSetB_sound {s s' : StC} {S : List ℕ} (h : chkSetB k F s S s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkSetB, stDup, stU, stA, stMA, stB, stMB, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, hU⟩, ha⟩, hb⟩, hmA⟩, hw⟩, hact⟩, hS⟩, hSU⟩, hdisj⟩, hon⟩,
    hflip⟩ := h
  subst hd hd' hU ha hb hmA hw hact
  rw [decS_true, decS_true, flipL_spec hflip]
  exact DupBlockOpSwapStep.swapSetB _ _ _ _ _ _ _ _ (memFL_spec hS) ((disjL_iff _ _ _).mp hSU)
    (actDisjL_spec hdisj) (onSL_spec hon)

theorem chkInsA_sound {s s' : StC} {S : List ℕ} {j : ℕ} (h : chkInsA k s S j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', r', w', act'⟩ := s'
  simp only [chkInsA, rootSame, stDup, stRoot, stU, stMA, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hd', hr⟩, hw⟩, hj⟩, hact⟩, hSU⟩, hdisj⟩, hon⟩ := h
  subst hd hd' hr hw hact
  rw [decS_true, decS_true, decAct_cons, kindOf_proj hj]
  exact DupBlockOpSwapStep.insProjA _ _ _ _ _ _ _ _ _ ((subL_iff _ _ _).mp hSU)
    (actDisjL_spec hdisj) (onSL_spec hon)

theorem chkRemA_sound {s s' : StC} {S : List ℕ} {j : ℕ} (h : chkRemA k s S j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', r', w', act'⟩ := s'
  simp only [chkRemA, rootSame, stDup, stRoot, stU, stMA, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hd', hr⟩, hw⟩, hj⟩, hact⟩, hSU⟩, hdisj⟩, hon⟩ := h
  subst hd hd' hr hw hact
  rw [decS_true, decS_true, decAct_cons, kindOf_proj hj]
  exact DupBlockOpSwapStep.remProjA _ _ _ _ _ _ _ _ _ ((subL_iff _ _ _).mp hSU)
    (actDisjL_spec hdisj) (onSL_spec hon)

theorem chkInsB_sound {s s' : StC} {S : List ℕ} {j : ℕ} (h : chkInsB k s S j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', r', w', act'⟩ := s'
  simp only [chkInsB, rootSame, stDup, stRoot, stU, stMB, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hd', hr⟩, hw⟩, hj⟩, hact⟩, hSU⟩, hdisj⟩, hon⟩ := h
  subst hd hd' hr hw hact
  rw [decS_true, decS_true, decAct_cons, kindOf_proj hj]
  exact DupBlockOpSwapStep.insProjB _ _ _ _ _ _ _ _ _ ((disjL_iff _ _ _).mp hSU)
    (actDisjL_spec hdisj) (onSL_spec hon)

theorem chkRemB_sound {s s' : StC} {S : List ℕ} {j : ℕ} (h : chkRemB k s S j s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', r', w', act'⟩ := s'
  simp only [chkRemB, rootSame, stDup, stRoot, stU, stMB, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hd, hd', hr⟩, hw⟩, hj⟩, hact⟩, hSU⟩, hdisj⟩, hon⟩ := h
  subst hd hd' hr hw hact
  rw [decS_true, decS_true, decAct_cons, kindOf_proj hj]
  exact DupBlockOpSwapStep.remProjB _ _ _ _ _ _ _ _ _ ((disjL_iff _ _ _).mp hSU)
    (actDisjL_spec hdisj) (onSL_spec hon)

theorem chkDup_sound {s s' : StC} (h : chkDup k s s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkDup, stDup, stA, stMA, stB, stMB, stW, stAct, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, hd'⟩, hm⟩, hmA'⟩, hmB'⟩, hw⟩, hact⟩ := h
  subst hd hd' hw hact
  rw [decS_false, decS_true]
  exact DupBlockOpSwapStep.dupIntro _ _ _ _ _ _ _ _ _ (uniL_spec hm) (uniL_spec hmA')
    (uniL_spec hmB')

theorem chkUndup_sound {s s' : StC} (h : chkUndup k s s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkUndup, stDup, stA, stMA, stB, stMB, stW, stAct, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd, hd'⟩, hmA⟩, hmB⟩, hm'⟩, hw⟩, hact⟩ := h
  subst hd hd' hw hact
  rw [decS_true, decS_false]
  exact DupBlockOpSwapStep.dupElim _ _ _ _ _ _ _ _ _ (uniL_spec hmA) (uniL_spec hmB)
    (uniL_spec hm')

theorem chkRKa_sound {s s' : StC} (h : chkRKa k s s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkRKa, stDup, stU, stA, stMA, stB, stMB, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, hU⟩, hmA⟩, hmA'⟩, hb⟩, hmB⟩, hw⟩, hact⟩ := h
  subst hd hd' hU hb hmB hw hact
  rw [decS_true, decS_true]
  exact DupBlockOpSwapStep.rkA _ _ _ _ _ _ _ _ _ (uniL_spec hmA) (uniL_spec hmA')

theorem chkRKb_sound {s s' : StC} (h : chkRKb k s s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  obtain ⟨d', ⟨U', a', mA', b', mB'⟩, w', act'⟩ := s'
  simp only [chkRKb, stDup, stU, stA, stMA, stB, stMB, stW, stAct, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hd, hd'⟩, hU⟩, hmB⟩, hmB'⟩, ha⟩, hmA⟩, hw⟩, hact⟩ := h
  subst hd hd' hU ha hmA hw hact
  rw [decS_true, decS_true]
  exact DupBlockOpSwapStep.rkB _ _ _ _ _ _ _ _ _ (uniL_spec hmB) (uniL_spec hmB')

/-- **Soundness of the step checker** (all 20 rule kinds). -/
theorem stepOK_sound {s s' : StC} {lab : LabC} (h : stepOK k F s lab s' = true) :
    DupBlockOpSwapStep (famOf k F) (decS k s) (decS k s') := by
  simp only [stepOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
  · exact chkK12_sound h
  · exact chkK21_sound h
  · exact chkAdj_sound h
  · exact chkSet_sound h
  · exact chkIns_sound h
  · exact chkRem_sound h
  · exact chkP1L_sound h
  · exact chkLP1_sound h
  · exact chkQ2R_sound h
  · exact chkRQ2_sound h
  · exact chkSetA_sound h
  · exact chkSetB_sound h
  · exact chkInsA_sound h
  · exact chkRemA_sound h
  · exact chkInsB_sound h
  · exact chkRemB_sound h
  · exact chkDup_sound h
  · exact chkUndup_sound h
  · exact chkRKa_sound h
  · exact chkRKb_sound h

/-! ### Paths -/

/-- Encoded initial state `T₁ = ofDyn ⟨false, false, 0, []⟩`. -/
def startC : StC := (false, ([], false, [], false, []), false, [])

/-- Final-state test `T₂ = ofDyn ⟨true, true, 1, []⟩`. -/
def endOK (k : ℕ) (s : StC) : Bool :=
  !stDup s && stA s && uniL k (stMA s) true && stW s && decide (stAct s = [])

/-- One step of the path fold: accumulate the step test and move to the next state. -/
def runStep (k : ℕ) (F : List (List ℕ)) (acc : Bool × StC) (x : LabC × StC) : Bool × StC :=
  (acc.1 && stepOK k F acc.2 x.1 x.2, x.2)

/-- Run a certificate from `s0`. -/
def runL (k : ℕ) (F : List (List ℕ)) (s0 : StC) (cert : CertC) : Bool × StC :=
  cert.foldl (runStep k F) (true, s0)

/-- **The path checker**: every step passes `stepOK` and the last state is `T₂`. -/
def pathOK (k : ℕ) (F : List (List ℕ)) (cert : CertC) : Bool :=
  (runL k F startC cert).1 && endOK k (runL k F startC cert).2

theorem decS_startC (k : ℕ) :
    decS k startC = ofDyn ⟨false, false, fun _ => false, []⟩ := rfl

theorem decS_of_endOK {k : ℕ} {s : StC} (h : endOK k s = true) :
    decS k s = ofDyn ⟨true, true, fun _ => true, []⟩ := by
  obtain ⟨d, ⟨U, a, mA, b, mB⟩, w, act⟩ := s
  simp only [endOK, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd, ha⟩, hm⟩, hw⟩, hact⟩ := h
  subst hd ha hw hact
  rw [decS_false, uniL_fun hm]
  rfl

theorem foldl_runStep_sound (k : ℕ) (F : List (List ℕ)) :
    ∀ (cert : CertC) (b : Bool) (s0 : StC), (cert.foldl (runStep k F) (b, s0)).1 = true →
      b = true ∧ Relation.ReflTransGen (DupBlockOpSwapStep (famOf k F)) (decS k s0)
        (decS k (cert.foldl (runStep k F) (b, s0)).2) := by
  intro cert
  induction cert with
  | nil => intro b s0 h; exact ⟨h, Relation.ReflTransGen.refl⟩
  | cons x rest ih =>
    intro b s0 h
    simp only [List.foldl_cons, runStep] at h ⊢
    obtain ⟨hb, hpath⟩ := ih _ _ h
    rw [Bool.and_eq_true] at hb
    exact ⟨hb.1, Relation.ReflTransGen.head (stepOK_sound hb.2) hpath⟩

/-- **Soundness of the path checker.** -/
theorem pathOK_sound {k : ℕ} {F : List (List ℕ)} {cert : CertC} (h : pathOK k F cert = true) :
    Relation.ReflTransGen (DupBlockOpSwapStep (famOf k F))
      (ofDyn ⟨false, false, fun _ => false, []⟩) (ofDyn ⟨true, true, fun _ => true, []⟩) := by
  rw [pathOK, Bool.and_eq_true] at h
  have h2 := (foldl_runStep_sound k F cert true startC h.1).2
  rw [decS_startC] at h2
  rw [← decS_of_endOK h.2]
  exact h2

/-! ### Primitive recursiveness of the checkers

Every `Primrec` proof below is assembled from Mathlib's `Primrec` combinators (by the small
search tactic `dcc_prim`, which only applies such combinators and the relative lemmas proved
here); no decidability-implies-computability principle is used. -/

section CheckPrimrec

variable {α : Type} [Primcodable α]

theorem primrec_uniL {k : α → ℕ} {l : α → List ℕ} {a : α → Bool} (hk : Primrec k)
    (hl : Primrec l) (ha : Primrec a) : Primrec fun x => uniL (k x) (l x) (a x) :=
  Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.eq.decide.comp (primrec_memL (hl.comp Primrec.fst) Primrec.snd)
      (ha.comp Primrec.fst))

theorem primrec_onSL {k : α → ℕ} {S l : α → List ℕ} {w : α → Bool} (hk : Primrec k)
    (hS : Primrec S) (hl : Primrec l) (hw : Primrec w) :
    Primrec fun x => onSL (k x) (S x) (l x) (w x) :=
  Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.or.comp (Primrec.not.comp (primrec_memL (hS.comp Primrec.fst) Primrec.snd))
      (Primrec.eq.decide.comp (primrec_memL (hl.comp Primrec.fst) Primrec.snd)
        (hw.comp Primrec.fst)))

theorem primrec_flipL {k : α → ℕ} {S : α → List ℕ} {w : α → Bool} {l l' : α → List ℕ}
    (hk : Primrec k) (hS : Primrec S) (hw : Primrec w) (hl : Primrec l) (hl' : Primrec l') :
    Primrec fun x => flipL (k x) (S x) (w x) (l x) (l' x) :=
  Primrec.list_all (Primrec.list_range.comp hk)
    (Primrec.eq.decide.comp (primrec_memL (hl'.comp Primrec.fst) Primrec.snd)
      (Primrec.cond (primrec_memL (hS.comp Primrec.fst) Primrec.snd)
        (Primrec.not.comp (hw.comp Primrec.fst))
        (primrec_memL (hl.comp Primrec.fst) Primrec.snd)))

theorem primrec_actDisjL {k : α → ℕ} {S : α → List ℕ} {act : α → ActC} (hk : Primrec k)
    (hS : Primrec S) (hact : Primrec act) : Primrec fun x => actDisjL (k x) (S x) (act x) :=
  Primrec.list_all hact (primrec_disjL (hk.comp Primrec.fst) (hS.comp Primrec.fst)
    (Primrec.fst.comp Primrec.snd))

theorem primrec_memFL {k : α → ℕ} {F : α → List (List ℕ)} {S : α → List ℕ} (hk : Primrec k)
    (hF : Primrec F) (hS : Primrec S) : Primrec fun x => memFL (k x) (F x) (S x) :=
  Primrec.list_any hF (primrec_setEqL (hk.comp Primrec.fst) Primrec.snd (hS.comp Primrec.fst))

theorem primrec_isProjC {j : α → ℕ} (hj : Primrec j) : Primrec fun x => isProjC (j x) :=
  Primrec.or.comp (Primrec.eq.decide.comp hj (Primrec.const 1))
    (Primrec.eq.decide.comp hj (Primrec.const 2))

theorem primrec_rootSame {s s' : α → StC} (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => rootSame (s x) (s' x) :=
  Primrec.and.comp (Primrec.eq.decide.comp (Primrec.fst.comp hs') (Primrec.fst.comp hs))
    (Primrec.eq.decide.comp (Primrec.fst.comp (Primrec.snd.comp hs'))
      (Primrec.fst.comp (Primrec.snd.comp hs)))

end CheckPrimrec

/-- Search tactic: closes `Primrec` goals by Mathlib `Primrec` combinators and the relative
lemmas of this file. -/
macro "dcc_prim" : tactic => `(tactic| repeat' (first
  | assumption
  | exact Primrec.const _
  | apply primrec_uniL | apply primrec_onSL | apply primrec_flipL | apply primrec_actDisjL
  | apply primrec_memFL | apply primrec_isProjC | apply primrec_rootSame
  | apply primrec_setEqL | apply primrec_subL | apply primrec_disjL | apply primrec_memL
  | apply Primrec.and.comp | apply Primrec.or.comp | apply Primrec.not.comp
  | apply Primrec.nat_le.decide.comp | apply Primrec.eq.decide.comp
  | apply Primrec.list_cons.comp | apply Primrec.list_append.comp
  | apply Primrec.list_tail.comp | apply Primrec.list_length.comp
  | apply Primrec.list_take.comp | apply Primrec.list_drop.comp
  | apply (Primrec.list_getD _).comp
  | apply Primrec.nat_add.comp
  | apply Primrec.fst.comp | apply Primrec.snd.comp))

section CheckPrimrec2

variable {α : Type} [Primcodable α] {k : α → ℕ} {F : α → List (List ℕ)} {s s' : α → StC}
  {S : α → List ℕ} {j : α → ℕ}

theorem primrec_chkK12 (hk : Primrec k) (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => chkK12 (k x) (s x) (s' x) := by
  unfold chkK12; dcc_prim

theorem primrec_chkK21 (hk : Primrec k) (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => chkK21 (k x) (s x) (s' x) := by
  unfold chkK21; dcc_prim

theorem primrec_chkAdj (hk : Primrec k) (hs : Primrec s) (hj : Primrec j) (hs' : Primrec s') :
    Primrec fun x => chkAdj (k x) (s x) (j x) (s' x) := by
  unfold chkAdj; dcc_prim

theorem primrec_chkSet (hk : Primrec k) (hF : Primrec F) (hs : Primrec s) (hS : Primrec S)
    (hs' : Primrec s') : Primrec fun x => chkSet (k x) (F x) (s x) (S x) (s' x) := by
  unfold chkSet; dcc_prim

theorem primrec_chkIns (hk : Primrec k) (hs : Primrec s) (hS : Primrec S) (hj : Primrec j)
    (hs' : Primrec s') : Primrec fun x => chkIns (k x) (s x) (S x) (j x) (s' x) := by
  unfold chkIns; dcc_prim; exact Primrec.pair hS hj

theorem primrec_chkRem (hk : Primrec k) (hs : Primrec s) (hS : Primrec S) (hj : Primrec j)
    (hs' : Primrec s') : Primrec fun x => chkRem (k x) (s x) (S x) (j x) (s' x) := by
  unfold chkRem; dcc_prim; exact Primrec.pair hS hj

theorem primrec_chkLayer (w0 w1 : Bool) (k0 k1 : ℕ) (hk : Primrec k) (hF : Primrec F)
    (hs : Primrec s) (hS : Primrec S) (hs' : Primrec s') :
    Primrec fun x => chkLayer w0 w1 k0 k1 (k x) (F x) (s x) (S x) (s' x) := by
  unfold chkLayer; dcc_prim; all_goals exact Primrec.pair hS (Primrec.const _)

theorem primrec_chkSetA (hk : Primrec k) (hF : Primrec F) (hs : Primrec s) (hS : Primrec S)
    (hs' : Primrec s') : Primrec fun x => chkSetA (k x) (F x) (s x) (S x) (s' x) := by
  unfold chkSetA; dcc_prim

theorem primrec_chkSetB (hk : Primrec k) (hF : Primrec F) (hs : Primrec s) (hS : Primrec S)
    (hs' : Primrec s') : Primrec fun x => chkSetB (k x) (F x) (s x) (S x) (s' x) := by
  unfold chkSetB; dcc_prim

theorem primrec_chkInsA (hk : Primrec k) (hs : Primrec s) (hS : Primrec S) (hj : Primrec j)
    (hs' : Primrec s') : Primrec fun x => chkInsA (k x) (s x) (S x) (j x) (s' x) := by
  unfold chkInsA; dcc_prim; exact Primrec.pair hS hj

theorem primrec_chkRemA (hk : Primrec k) (hs : Primrec s) (hS : Primrec S) (hj : Primrec j)
    (hs' : Primrec s') : Primrec fun x => chkRemA (k x) (s x) (S x) (j x) (s' x) := by
  unfold chkRemA; dcc_prim; exact Primrec.pair hS hj

theorem primrec_chkInsB (hk : Primrec k) (hs : Primrec s) (hS : Primrec S) (hj : Primrec j)
    (hs' : Primrec s') : Primrec fun x => chkInsB (k x) (s x) (S x) (j x) (s' x) := by
  unfold chkInsB; dcc_prim; exact Primrec.pair hS hj

theorem primrec_chkRemB (hk : Primrec k) (hs : Primrec s) (hS : Primrec S) (hj : Primrec j)
    (hs' : Primrec s') : Primrec fun x => chkRemB (k x) (s x) (S x) (j x) (s' x) := by
  unfold chkRemB; dcc_prim; exact Primrec.pair hS hj

theorem primrec_chkDup (hk : Primrec k) (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => chkDup (k x) (s x) (s' x) := by
  unfold chkDup; dcc_prim

theorem primrec_chkUndup (hk : Primrec k) (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => chkUndup (k x) (s x) (s' x) := by
  unfold chkUndup; dcc_prim

theorem primrec_chkRKa (hk : Primrec k) (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => chkRKa (k x) (s x) (s' x) := by
  unfold chkRKa; dcc_prim

theorem primrec_chkRKb (hk : Primrec k) (hs : Primrec s) (hs' : Primrec s') :
    Primrec fun x => chkRKb (k x) (s x) (s' x) := by
  unfold chkRKb; dcc_prim

theorem primrec_stepOK {lab : α → LabC} (hk : Primrec k) (hF : Primrec F) (hs : Primrec s)
    (hlab : Primrec lab) (hs' : Primrec s') :
    Primrec fun x => stepOK (k x) (F x) (s x) (lab x) (s' x) := by
  have hr : Primrec fun x => (lab x).1 := Primrec.fst.comp hlab
  have hS : Primrec fun x => (lab x).2.1 := Primrec.fst.comp (Primrec.snd.comp hlab)
  have hj : Primrec fun x => (lab x).2.2 := Primrec.snd.comp (Primrec.snd.comp hlab)
  unfold stepOK
  have alt : ∀ (n : ℕ) {g rest : α → Bool}, Primrec g → Primrec rest →
      Primrec fun x => (decide ((lab x).1 = n) && g x) || rest x := fun n _ _ hg hrest =>
    Primrec.or.comp (Primrec.and.comp (Primrec.eq.decide.comp hr (Primrec.const n)) hg) hrest
  exact alt 0 (primrec_chkK12 hk hs hs') <| alt 1 (primrec_chkK21 hk hs hs') <|
    alt 2 (primrec_chkAdj hk hs hj hs') <| alt 3 (primrec_chkSet hk hF hs hS hs') <|
    alt 4 (primrec_chkIns hk hs hS hj hs') <| alt 5 (primrec_chkRem hk hs hS hj hs') <|
    alt 6 (primrec_chkLayer _ _ _ _ hk hF hs hS hs') <|
    alt 7 (primrec_chkLayer _ _ _ _ hk hF hs hS hs') <|
    alt 8 (primrec_chkLayer _ _ _ _ hk hF hs hS hs') <|
    alt 9 (primrec_chkLayer _ _ _ _ hk hF hs hS hs') <|
    alt 10 (primrec_chkSetA hk hF hs hS hs') <| alt 11 (primrec_chkSetB hk hF hs hS hs') <|
    alt 12 (primrec_chkInsA hk hs hS hj hs') <| alt 13 (primrec_chkRemA hk hs hS hj hs') <|
    alt 14 (primrec_chkInsB hk hs hS hj hs') <| alt 15 (primrec_chkRemB hk hs hS hj hs') <|
    alt 16 (primrec_chkDup hk hs hs') <| alt 17 (primrec_chkUndup hk hs hs') <|
    alt 18 (primrec_chkRKa hk hs hs') <|
    Primrec.and.comp (Primrec.eq.decide.comp hr (Primrec.const 19)) (primrec_chkRKb hk hs hs')

theorem primrec_endOK (hk : Primrec k) (hs : Primrec s) :
    Primrec fun x => endOK (k x) (s x) := by
  unfold endOK; dcc_prim

theorem primrec_runL {s0 : α → StC} {cert : α → CertC} (hk : Primrec k) (hF : Primrec F)
    (hs0 : Primrec s0) (hcert : Primrec cert) :
    Primrec fun x => runL (k x) (F x) (s0 x) (cert x) := by
  have hh : Primrec₂ fun (x : α) (p : (Bool × StC) × (LabC × StC)) =>
      runStep (k x) (F x) p.1 p.2 :=
    Primrec.pair
      (Primrec.and.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (primrec_stepOK (hk.comp Primrec.fst) (hF.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl hcert (Primrec.pair (Primrec.const true) hs0) hh).of_eq
    fun x => rfl

theorem primrec_pathOK {cert : α → CertC} (hk : Primrec k) (hF : Primrec F)
    (hcert : Primrec cert) : Primrec fun x => pathOK (k x) (F x) (cert x) :=
  Primrec.and.comp (Primrec.fst.comp (primrec_runL hk hF (Primrec.const startC) hcert))
    (primrec_endOK hk (Primrec.snd.comp (primrec_runL hk hF (Primrec.const startC) hcert)))

end CheckPrimrec2

/-! ### The calculus -/

/-- Decoding of a proof code into a path certificate (`[]` on junk). -/
def certOf (code : ℕ) : CertC := (Encodable.decode (α := CertC) code).getD []

theorem certOf_primrec : Primrec certOf :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem certOf_encode (cert : CertC) : certOf (Encodable.encode cert) = cert := by
  simp [certOf]

/-- The checker of `dupPathCalculus`. -/
def dupPathCheck (c : PGCode) (code : ℕ) : Bool :=
  isDiamondCodeB c && pathOK (c.1 - 2) (readF c) (certOf code)

theorem dupPathCheck_primrec : Primrec₂ dupPathCheck :=
  Primrec.and.comp (isDiamondCodeB_primrec.comp Primrec.fst)
    (primrec_pathOK (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2))
      (readF_primrec.comp Primrec.fst) (certOf_primrec.comp Primrec.snd))

theorem three_le_of_isDiamondCode {c : PGCode} (h : IsDiamondCode c) : 3 ≤ c.1 := by
  simp only [IsDiamondCode, isDiamondCodeB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

/-- Soundness of an accepted path certificate on a diamond code. -/
theorem PGIdentifiableCode_of_pathOK {c : PGCode} (hc : IsDiamondCode c) {cert : CertC}
    (h : pathOK (c.1 - 2) (readF c) cert = true) : PGIdentifiableCode c := by
  have h3 := three_le_of_isDiamondCode hc
  rw [diamondCode_bridge c hc (c.1 - 2) (by omega), readFam_eq_famOf]
  exact diamond_PGIdentifiable_of_dupPath (by omega) _ (pathOK_sound h)

/-- **The path-certificate calculus (`dupPathCalculus`).** `check c code` holds iff `c` is a
diamond code and `code` encodes a `DupBlockOpSwapStep` path (all 20 rule kinds: the Level-9
moves `swapK12`, `swapK21`, `swapAdj`, `swapSet`, `insProj1/2`, `remProj1/2`, `swapP1L`,
`swapLP1`, `swapQ2R`, `swapRQ2`, and the `K`-duplication moves `swapSetA/B`, `insProjA/B`,
`remProjA/B`, `dupIntro`, `dupElim`, `rkA`, `rkB`) from `T₁` to `T₂` over the family read off
the code. The checker is primitive recursive; soundness is
`TCDupBlockOpSwap.diamond_PGIdentifiable_of_dupPath` through `diamondCode_bridge`. -/
def dupPathCalculus : SoundRECalculus where
  check := dupPathCheck
  computable := dupPathCheck_primrec.to_comp
  sound c code h := by
    rw [dupPathCheck, Bool.and_eq_true] at h
    exact PGIdentifiableCode_of_pathOK h.1 h.2

end PathCalculus

/-! ## 3. Extra certificate kinds from Lean-proved criteria, and a three-valued checker -/

section ExtraCriteria

open TCDiamondGeneral TCDiamondFrontier TCComputabilityRestored

theorem mem_famOf_iff {k : ℕ} {F : List (List ℕ)} {S : Finset (Fin k)} :
    S ∈ famOf k F ↔ ∃ l ∈ F, codeFinset k l = S := by
  rw [famOf, List.mem_toFinset, List.mem_map]

/-- A size condition on all members of the family, read off the lists. -/
theorem famOf_all_card {k : ℕ} {F : List (List ℕ)} {P : ℕ → Prop}
    (h : ∀ l ∈ F, P (codeCard k l)) : ∀ S ∈ famOf k F, P S.card := by
  intro S hS
  obtain ⟨l, hl, rfl⟩ := mem_famOf_iff.mp hS
  rw [card_codeFinset]
  exact h l hl

/-- `PosCert` clause 1 (the `{1, m, k}` LFS/OpSwap criterion) on lists: all singletons and
`univ` are present, and some member `S` has `2 ≤ |S| < k` and `critB k |S|`. -/
def posCert1L (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range k).all (fun i => memFL k F [i]) && memFL k F (List.range k) &&
    F.any (fun l => decide (2 ≤ codeCard k l) && decide (codeCard k l < k) &&
      critB k (codeCard k l))

theorem posCert1L_sound {k : ℕ} {F : List (List ℕ)} (h : posCert1L k F = true) :
    TCDiamondDecideExt.PosCert k (famOf k F) := by
  simp only [posCert1L, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsing, huniv⟩, l, hl, ⟨h2, hlt⟩, hc⟩ := h
  refine Or.inl ⟨fun i => ?_, ?_, codeFinset k l, mem_famOf_iff.mpr ⟨l, hl, rfl⟩, ?_⟩
  · have := memFL_spec (hsing i.val i.isLt)
    rwa [codeFinset_singleton] at this
  · have := memFL_spec huniv
    have hu : codeFinset k (List.range k) = Finset.univ := by
      ext i; simp [mem_codeFinset, i.isLt]
    rwa [hu] at this
  · rw [card_codeFinset]
    exact ⟨h2, hlt, hc⟩

/-- Negative obstruction `mod_dvd` (`diamond_not_PGIdentifiable_of_mod_dvd`), searched over
`2 ≤ d ≤ k + 1`. -/
def negModL (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range (k + 2)).any fun d =>
    decide (2 ≤ d) && F.all (fun l => decide (codeCard k l % d = 1 % d))

/-- Negative obstruction `minSize` (`diamond_minSize_not_PGIdentifiable`), searched over
`s ≤ k`. -/
def negMinL (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range (k + 1)).any fun s =>
    decide (1 ≤ s) && decide (k < 3 * s) && F.all (fun l => decide (s ≤ codeCard k l))

/-- Negative obstruction `large_m` (`diamond_large_m_univ_not_PGIdentifiable`), searched over
`m < k`. -/
def negLargeL (k : ℕ) (F : List (List ℕ)) : Bool :=
  (List.range k).any fun m =>
    decide (2 * k + 2 ≤ 3 * m) && F.all (fun l =>
      decide (codeCard k l = 1) || decide (codeCard k l = m) || decide (codeCard k l = k))

theorem negModL_sound {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} (h : negModL k F = true) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (famOf k F)) {vE k} ∅ := by
  simp only [negModL, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨d, _, hd, hall⟩ := h
  exact diamond_not_PGIdentifiable_of_mod_dvd k d hk hd _
    (famOf_all_card (P := fun c => c % d = 1 % d) hall)

theorem negMinL_sound {k : ℕ} (hk : 1 ≤ k) {F : List (List ℕ)} (h : negMinL k F = true) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (famOf k F)) {vE k} ∅ := by
  simp only [negMinL, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨s, _, ⟨hs, hlt⟩, hall⟩ := h
  exact diamond_minSize_not_PGIdentifiable hk hs hlt _
    (famOf_all_card (P := fun c => s ≤ c) hall)

theorem negLargeL_sound {k : ℕ} {F : List (List ℕ)} (h : negLargeL k F = true) :
    ¬ PGIdentifiable (diamondGraph k) (diamondPremises k (famOf k F)) {vE k} ∅ := by
  simp only [negLargeL, List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, hm, h3, hall⟩ := h
  exact diamond_large_m_univ_not_PGIdentifiable k m hm h3 _
    (famOf_all_card (P := fun c => c = 1 ∨ c = m ∨ c = k) fun l hl => by
      rcases hall l hl with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))

section ExtraPrimrec

variable {α : Type} [Primcodable α] {k : α → ℕ} {F : α → List (List ℕ)}

theorem primrec_codeCard {k : α → ℕ} {l : α → List ℕ} (hk : Primrec k) (hl : Primrec l) :
    Primrec fun x => codeCard (k x) (l x) :=
  codeCard_primrec.comp hk hl

theorem primrec_critB {k m : α → ℕ} (hk : Primrec k) (hm : Primrec m) :
    Primrec fun x => critB (k x) (m x) :=
  TCDiamondDecideExt.critB_primrec.comp (Primrec.pair hk hm)

theorem primrec_posCert1L (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => posCert1L (k x) (F x) := by
  have hc : Primrec fun p : α × List ℕ => codeCard (k p.1) p.2 :=
    primrec_codeCard (hk.comp Primrec.fst) Primrec.snd
  exact Primrec.and.comp (Primrec.and.comp
    (Primrec.list_all (Primrec.list_range.comp hk)
      (primrec_memFL (hk.comp Primrec.fst) (hF.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
    (primrec_memFL hk hF (Primrec.list_range.comp hk)))
    (Primrec.list_any hF (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 2) hc)
      (Primrec.nat_lt.decide.comp hc (hk.comp Primrec.fst)))
      (primrec_critB (hk.comp Primrec.fst) hc)))

theorem primrec_negModL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => negModL (k x) (F x) := by
  have hc : Primrec fun p : (α × ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard (hk.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.nat_add.comp hk (Primrec.const 2)))
    (Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.snd)
      (Primrec.list_all (hF.comp Primrec.fst)
        (Primrec.eq.decide.comp (Primrec.nat_mod.comp hc (Primrec.snd.comp Primrec.fst))
          (Primrec.nat_mod.comp (Primrec.const 1) (Primrec.snd.comp Primrec.fst)))))

theorem primrec_negMinL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => negMinL (k x) (F x) := by
  have hc : Primrec fun p : (α × ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard (hk.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp hk))
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_le.decide.comp (Primrec.const 1) Primrec.snd)
      (Primrec.nat_lt.decide.comp (hk.comp Primrec.fst)
        (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)))
      (Primrec.list_all (hF.comp Primrec.fst)
        (Primrec.nat_le.decide.comp (Primrec.snd.comp Primrec.fst) hc)))

theorem primrec_negLargeL (hk : Primrec k) (hF : Primrec F) :
    Primrec fun x => negLargeL (k x) (F x) := by
  have hc : Primrec fun p : (α × ℕ) × List ℕ => codeCard (k p.1.1) p.2 :=
    primrec_codeCard (hk.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  exact Primrec.list_any (Primrec.list_range.comp hk)
    (Primrec.and.comp
      (Primrec.nat_le.decide.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hk.comp Primrec.fst))
          (Primrec.const 2))
        (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd))
      (Primrec.list_all (hF.comp Primrec.fst)
        (Primrec.or.comp (Primrec.or.comp
          (Primrec.eq.decide.comp hc (Primrec.const 1))
          (Primrec.eq.decide.comp hc (Primrec.snd.comp Primrec.fst)))
          (Primrec.eq.decide.comp hc (hk.comp (Primrec.fst.comp Primrec.fst))))))

end ExtraPrimrec

/-- **Combined calculus (`diamondCodeCalculus`)**: on a diamond code, accept if the
`PosCert` clause-1 test passes (proof code ignored) or `code` encodes a `DupBlockOpSwap` path. -/
def diamondCodeCheck (c : PGCode) (code : ℕ) : Bool :=
  isDiamondCodeB c &&
    (posCert1L (c.1 - 2) (readF c) || pathOK (c.1 - 2) (readF c) (certOf code))

theorem diamondCodeCheck_primrec : Primrec₂ diamondCodeCheck := by
  have hk : Primrec fun p : PGCode × ℕ => p.1.1 - 2 :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 2)
  exact Primrec.and.comp (isDiamondCodeB_primrec.comp Primrec.fst)
    (Primrec.or.comp (primrec_posCert1L hk (readF_primrec.comp Primrec.fst))
      (primrec_pathOK hk (readF_primrec.comp Primrec.fst) (certOf_primrec.comp Primrec.snd)))

def diamondCodeCalculus : SoundRECalculus where
  check := diamondCodeCheck
  computable := diamondCodeCheck_primrec.to_comp
  sound c code h := by
    simp only [diamondCodeCheck, Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨hc, hpos | hpath⟩ := h
    · have h3 := three_le_of_isDiamondCode hc
      rw [diamondCode_bridge c hc (c.1 - 2) (by omega), readFam_eq_famOf]
      exact TCDiamondDecideExt.posCert_sound (posCert1L_sound hpos)
    · exact PGIdentifiableCode_of_pathOK hc hpath

/-- `dupPathCalculus` embeds into `diamondCodeCalculus`. -/
theorem diamondCodeCalculus_extends (c : PGCode) (code : ℕ)
    (h : dupPathCalculus.check c code = true) : diamondCodeCalculus.check c code = true := by
  change dupPathCheck c code = true at h
  change diamondCodeCheck c code = true
  simp only [dupPathCheck, Bool.and_eq_true] at h
  simp [diamondCodeCheck, h.1, h.2]

/-- **Three-valued diamond checker.** `some true`: a positive certificate (`PosCert` clause 1);
`some false`: one of the negative obstructions `mod_dvd`, `minSize`, `large_m`; `none`:
undecided or not a diamond code. -/
def diamondCheck3 (c : PGCode) : Option Bool :=
  cond (isDiamondCodeB c)
    (cond (posCert1L (c.1 - 2) (readF c)) (some true)
      (cond (negModL (c.1 - 2) (readF c) || negMinL (c.1 - 2) (readF c) ||
          negLargeL (c.1 - 2) (readF c)) (some false) none))
    none

theorem diamondCheck3_primrec : Primrec diamondCheck3 := by
  have hk : Primrec fun c : PGCode => c.1 - 2 := Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)
  exact Primrec.cond isDiamondCodeB_primrec
    (Primrec.cond (primrec_posCert1L hk readF_primrec) (Primrec.const _)
      (Primrec.cond (Primrec.or.comp (Primrec.or.comp (primrec_negModL hk readF_primrec)
        (primrec_negMinL hk readF_primrec)) (primrec_negLargeL hk readF_primrec))
        (Primrec.const _) (Primrec.const _)))
    (Primrec.const _)

/-- **Soundness of the three-valued checker, both ways.** -/
theorem diamondCheck3_sound (c : PGCode) :
    (diamondCheck3 c = some true → PGIdentifiableCode c) ∧
      (diamondCheck3 c = some false → ¬ PGIdentifiableCode c) := by
  unfold diamondCheck3
  cases hc : isDiamondCodeB c
  · simp
  have h3 := three_le_of_isDiamondCode hc
  have hb := diamondCode_bridge c hc (c.1 - 2) (by omega)
  rw [readFam_eq_famOf] at hb
  cases hp : posCert1L (c.1 - 2) (readF c)
  · cases hn : (negModL (c.1 - 2) (readF c) || negMinL (c.1 - 2) (readF c) ||
        negLargeL (c.1 - 2) (readF c))
    · simp
    · refine ⟨by simp, fun _ hID => ?_⟩
      simp only [Bool.or_eq_true] at hn
      have hID' := hb.mp hID
      rcases hn with (h | h) | h
      · exact negModL_sound (by omega) h hID'
      · exact negMinL_sound (by omega) h hID'
      · exact negLargeL_sound h hID'
  · exact ⟨fun _ => hb.mpr (TCDiamondDecideExt.posCert_sound (posCert1L_sound hp)), by simp⟩

/-- `diamondCheck3` answers only on diamond codes. -/
theorem diamondCheck3_isSome {c : PGCode} (h : (diamondCheck3 c).isSome = true) :
    IsDiamondCode c := by
  unfold diamondCheck3 at h
  cases hc : isDiamondCodeB c
  · rw [hc] at h; simp at h
  · exact hc

end ExtraCriteria

/-! ## 4. Sanity example: the calculus proves a concrete diamond code -/

section Example

/-- The code of the `k = 3` diamond with `ℱ = {{0}, {1}, {2}, {0,1}, {0,1,2}}` (a `{1, 2, 3}`
diamond): vertices `0 = A`, `1..3 = B`, `4 = E`. -/
def exCode123 : PGCode :=
  (5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)], [],
    [([1, 2, 3], [4]), ([4], [0, 2, 3]), ([4], [0, 1, 3]), ([4], [0, 1, 2]), ([4], [0, 3]),
      ([4], [0])], [4], [])

/-- A 12-step path certificate for `exCode123` (found by a small breadth-first search over the
Level-9 rules, then prefixed by a `DUP`, `RK`, `UNDUP` detour that replaces the first `swapK12`).
Steps: `DUP`, `rkA`, `UNDUP`, `insProj2 {2}`, `swapK21`, `swapSet {0}`, `swapQ2R {2}`,
`swapSet {1}`, `swapSet {0,1}`, `swapK12`, `swapRQ2 {2}`, `remProj2 {2}`. -/
def exCert123 : CertC :=
  [((16, [], 0), (true, ([0], false, [], false, []), false, [])),
   ((18, [], 0), (true, ([0], true, [0, 1, 2], false, []), false, [])),
   ((17, [], 0), (false, ([], true, [0, 1, 2], false, []), false, [])),
   ((4, [2], 2), (false, ([], true, [0, 1, 2], false, []), false, [([2], 2)])),
   ((1, [], 0), (false, ([], false, [], false, []), false, [([2], 2)])),
   ((3, [0], 0), (false, ([], false, [0], false, []), true, [([2], 2)])),
   ((8, [2], 0), (false, ([], false, [0], false, []), false, [([2], 4)])),
   ((3, [1], 0), (false, ([], false, [0, 1], false, []), true, [([2], 4)])),
   ((3, [0, 1], 0), (false, ([], false, [], false, []), false, [([2], 4)])),
   ((0, [], 0), (false, ([], true, [0, 1, 2], false, []), false, [([2], 4)])),
   ((9, [2], 0), (false, ([], true, [0, 1, 2], false, []), true, [([2], 2)])),
   ((5, [2], 2), (false, ([], true, [0, 1, 2], false, []), true, []))]

theorem exCode123_isDiamondCode : IsDiamondCode exCode123 := by
  unfold IsDiamondCode; decide +kernel

/-- The path checker itself accepts `exCert123` (from `T₁` to `T₂`). -/
theorem exCert123_pathOK : pathOK 3 (readF exCode123) exCert123 = true := by decide +kernel

/-- **Sanity example:** `dupPathCalculus` proves `exCode123`. -/
theorem dupPathCalculus_provable_ex : dupPathCalculus.Provable exCode123 :=
  ⟨Encodable.encode exCert123, by
    show dupPathCheck exCode123 (Encodable.encode exCert123) = true
    rw [dupPathCheck, certOf_encode]
    decide +kernel⟩

theorem exCode123_PGIdentifiable : PGIdentifiableCode exCode123 := by
  obtain ⟨code, h⟩ := dupPathCalculus_provable_ex
  exact dupPathCalculus.sound _ code h

/-- The three-valued checker also answers `exCode123` positively (`PosCert` clause 1). -/
theorem diamondCheck3_ex : diamondCheck3 exCode123 = some true := by decide +kernel

/-- A non-identifiable diamond code: `k = 3`, `ℱ = {univ}` (refuted by `minSize`, `s = 3`). -/
def exCodeNeg : PGCode :=
  (5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)], [], [([1, 2, 3], [4]), ([4], [0])],
    [4], [])

theorem diamondCheck3_exNeg : diamondCheck3 exCodeNeg = some false := by decide +kernel

theorem exCodeNeg_not_PGIdentifiable : ¬ PGIdentifiableCode exCodeNeg :=
  (diamondCheck3_sound exCodeNeg).2 diamondCheck3_exNeg

end Example

end TCDiamondCodeCalculus
end Causality
