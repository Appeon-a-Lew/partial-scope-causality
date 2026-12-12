import Causality.TCInfiniteHierarchy
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce

/-!
# Goal 2B infrastructure: genuine computability targets, reduction transfer, Gödel
# incompleteness (`TCUndecidabilityReduction`)

Everything in Parts A–C is stated with Mathlib's genuine notions (`Primcodable`, `Computable`,
`Computable₂`, `ComputablePred`, `REPred`, `ManyOneReducible`) over an ARBITRARY `Primcodable`
type `α` and predicate `P : α → Prop`, so it applies verbatim to any code type for
partial-scope identifiability instances (e.g. the refactored `PGCode` / `PGIdentifiableCode`).

## Part A — Generic reduction transfer
* `not_computablePred_of_manyOneReducible` : `Q ≤₀ P → ¬ ComputablePred Q → ¬ ComputablePred P`.
* `not_computablePred_of_reduction`, `not_computablePred_of_coReduction` (reduction into the
  complement — natural for r.e. sources such as "some finite quotient separates `w` from `1`").
* `not_computablePred_of_halting_reduction` : from Mathlib's `ComputablePred.halting_problem`,
  any computable `f : Code → α` with `(eval c n).Dom ↔ ¬ P (f c)` proves `¬ ComputablePred P`.

## Part B — Generic Gödel incompleteness
* `rePred_of_exists_computable` : `∃ n, V a n = true` with `Computable₂ V` is `REPred`.
* `computablePred_of_complete_checker` : a complete, sound, computable proof checker for `P`
  plus `REPred (¬ P)` gives `ComputablePred P` (Post's theorem, Mathlib).
* `godel_incompleteness_of_not_computablePred` : `¬ ComputablePred P` plus `REPred (¬ P)` ⇒
  every sound computable checker misses some true instance.
* `coRE_of_computable_pi01Checker` : a computable Π₁⁰ checker gives `REPred (¬ P)`.

## Part C — The corrected Goal 2B target on `PGCode` (thin corollaries)
* `Goal2B := ¬ ComputablePred PGIdentifiableCode` (open), `goal2B_iff_not_isDelta01`,
  `goal2B_of_reduction`, `goal2B_of_coReduction`, `goal2B_of_halting_reduction`,
  `coRE_PGIdentifiableCode` (relative to a computable `TSOracle`), and
  `godel_incompleteness_of_goal2B`.

(The pre-refactor record of the vacuity of the old `IsDelta01` notions was removed on integration,
2026-12-05, after `TCInfiniteHierarchy` was corrected; see its "CORRECTION 2026-12-05" note.)

All declarations use only the standard axioms (no placeholders or native evaluation).
-/

open scoped BigOperators

namespace Causality
namespace TCUndecidabilityReduction

/-! ### Part A: Generic reduction transfer -/

section Transfer

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Generic many-one transfer of non-computability (Mathlib notions only). -/
theorem not_computablePred_of_manyOneReducible {Q : β → Prop} {P : α → Prop}
    (hred : Q ≤₀ P) (hQ : ¬ ComputablePred Q) : ¬ ComputablePred P := by
  intro hP
  obtain ⟨f, hf, hfQ⟩ := hred
  obtain ⟨dec, hdec, rfl⟩ := ComputablePred.computable_iff.1 hP
  apply hQ
  exact ComputablePred.computable_iff.2 ⟨dec ∘ f, hdec.comp hf, funext fun b => propext (hfQ b)⟩

/-- `¬ ComputablePred P ↔ ¬ ComputablePred (¬ P)`. -/
theorem not_computablePred_iff_not_computablePred_compl {P : α → Prop} :
    ¬ ComputablePred P ↔ ¬ ComputablePred (fun a => ¬ P a) := by
  constructor
  · intro h hc
    exact h (hc.not.of_eq (fun _ => not_not))
  · intro h hc
    exact h hc.not

/-- **Transfer lemma.** A computable reduction of ANY non-computable `Q` into `P` shows that `P`
is not computable. Undecidability of `Q` is an explicit hypothesis. -/
theorem not_computablePred_of_reduction {Q : β → Prop} {P : α → Prop}
    (f : β → α) (hf : Computable f) (hred : ∀ x, Q x ↔ P (f x))
    (hQ : ¬ ComputablePred Q) : ¬ ComputablePred P :=
  not_computablePred_of_manyOneReducible ⟨f, hf, hred⟩ hQ

/-- **Co-reduction form.** A computable map sending `Q`-instances exactly to `¬ P`-instances
shows that `P` is not computable. -/
theorem not_computablePred_of_coReduction {Q : β → Prop} {P : α → Prop}
    (f : β → α) (hf : Computable f) (hred : ∀ x, Q x ↔ ¬ P (f x))
    (hQ : ¬ ComputablePred Q) : ¬ ComputablePred P :=
  not_computablePred_iff_not_computablePred_compl.2
    (not_computablePred_of_manyOneReducible ⟨f, hf, hred⟩ hQ)

open Nat.Partrec in
/-- **Halting-problem form.** A computable `f : Code → α` with
`(eval c n).Dom ↔ ¬ P (f c)` shows that `P` is not computable, with no further hypothesis. -/
theorem not_computablePred_of_halting_reduction {P : α → Prop} (n : ℕ) (f : Code → α)
    (hf : Computable f) (hred : ∀ c, (Code.eval c n).Dom ↔ ¬ P (f c)) : ¬ ComputablePred P :=
  not_computablePred_of_coReduction f hf hred (ComputablePred.halting_problem n)

end Transfer

/-! ### Part B: Generic Gödel incompleteness -/

section Godel

variable {α : Type*} [Primcodable α]

/-- `∃ n, V a n = true` with computable `V` is r.e. -/
theorem rePred_of_exists_computable {p : α → Prop}
    (V : α → ℕ → Bool) (hV : Computable₂ V) (h : ∀ a, p a ↔ ∃ n, V a n = true) :
    REPred p := by
  have hg : Partrec fun a => Nat.rfind (V a : ℕ →. Bool) :=
    Partrec.rfind hV.partrec₂
  refine (Partrec.dom_re hg).of_eq fun a => ?_
  rw [Nat.rfind_dom, h a]
  constructor
  · rintro ⟨n, hn, _⟩
    refine ⟨n, ?_⟩
    simp only [PFun.coe_val, Part.mem_some_iff] at hn
    exact hn.symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_, fun _ => ?_⟩
    · simp only [PFun.coe_val, Part.mem_some_iff]; exact hn.symm
    · simp only [PFun.coe_val, Part.some_dom]

/-- A complete, sound, computable proof checker for `P`, together with co-r.e.-ness of `P`, makes
`P` computable (Post's theorem, Mathlib's `ComputablePred.computable_iff_re_compl_re'`). -/
theorem computablePred_of_complete_checker {P : α → Prop}
    (check : α → ℕ → Bool) (hcheck : Computable₂ check)
    (hsound : ∀ a code, check a code = true → P a)
    (hcomplete : ∀ a, P a → ∃ code, check a code = true)
    (hco : REPred fun a => ¬ P a) : ComputablePred P := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, hco⟩
  exact rePred_of_exists_computable check hcheck
    (fun a => ⟨hcomplete a, fun ⟨c, hc⟩ => hsound a c hc⟩)

/-- **Gödel incompleteness, generic non-vacuous form.** If `P` is not computable but co-r.e., then
every sound computable proof checker misses some true instance. -/
theorem godel_incompleteness_of_not_computablePred {P : α → Prop}
    (hundec : ¬ ComputablePred P) (hco : REPred fun a => ¬ P a)
    (check : α → ℕ → Bool) (hcheck : Computable₂ check)
    (hsound : ∀ a code, check a code = true → P a) :
    ∃ a, P a ∧ ∀ code, check a code = false := by
  by_contra hno
  apply hundec
  refine computablePred_of_complete_checker check hcheck hsound ?_ hco
  intro a ha
  by_contra hnp
  apply hno
  refine ⟨a, ha, fun code => ?_⟩
  cases hc : check a code
  · rfl
  · exact absurd ⟨code, hc⟩ hnp

/-- A computable Π₁⁰ checker (e.g. from a computable Tarski–Seidenberg procedure applied to the
`k`-th domain-size tuple) yields co-r.e.-ness. -/
theorem coRE_of_computable_pi01Checker {P : α → Prop} (V : α → ℕ → Bool) (hV : Computable₂ V)
    (hchk : ∀ a, P a ↔ ∀ k, V a k = true) :
    REPred fun a => ¬ P a := by
  refine rePred_of_exists_computable (fun a k => !(V a k))
    ((Primrec.not.to_comp).comp₂ hV) (fun a => ?_)
  rw [hchk a]
  simp

end Godel

/-! ### Part C: The corrected Goal 2B target on the library's code type `PGCode` -/

section Encoding

open TCInfiniteHierarchy

/-- **Corrected Goal 2B target** (non-vacuous): identifiability of coded instances
(`TCInfiniteHierarchy.PGCode`) is not a computable predicate. Open. -/
def Goal2B : Prop := ¬ ComputablePred PGIdentifiableCode

/-- `Goal2B` is exactly the (refactored, genuine) hypothesis of
`undecidable_implies_godel_incompleteness`. -/
theorem goal2B_iff_not_isDelta01 : Goal2B ↔ ¬ IsDelta01 PGIdentifiableCode := by
  unfold Goal2B
  rw [isDelta01_iff_computablePred]

theorem goal2B_of_reduction {β : Type*} [Primcodable β] {Q : β → Prop}
    (f : β → PGCode) (hf : Computable f) (hred : ∀ x, Q x ↔ PGIdentifiableCode (f x))
    (hQ : ¬ ComputablePred Q) : Goal2B :=
  not_computablePred_of_reduction f hf hred hQ

theorem goal2B_of_coReduction {β : Type*} [Primcodable β] {Q : β → Prop}
    (f : β → PGCode) (hf : Computable f) (hred : ∀ x, Q x ↔ ¬ PGIdentifiableCode (f x))
    (hQ : ¬ ComputablePred Q) : Goal2B :=
  not_computablePred_of_coReduction f hf hred hQ

theorem goal2B_of_halting_reduction (n : ℕ) (f : Nat.Partrec.Code → PGCode) (hf : Computable f)
    (hred : ∀ c, (Nat.Partrec.Code.eval c n).Dom ↔ ¬ PGIdentifiableCode (f c)) : Goal2B :=
  not_computablePred_of_halting_reduction n f hf hred

/-- Relative to a computable Tarski–Seidenberg procedure `T`, non-identifiability of coded
instances is r.e. -/
theorem coRE_PGIdentifiableCode (T : TSOracle) : REPred fun c => ¬ PGIdentifiableCode c :=
  coRE_of_computable_pi01Checker (pgPi01Checker T) (pgPi01Checker_computable T)
    (PGIdentifiableInst_iff_forall_checker T)

/-- **Gödel incompleteness from Goal 2B** (relative to a computable Tarski–Seidenberg procedure):
every sound computable proof calculus misses some identifiable coded instance. -/
theorem godel_incompleteness_of_goal2B (T : TSOracle) (hundec : Goal2B) (C : SoundRECalculus) :
    ∃ c, PGIdentifiableCode c ∧ ∀ code, C.check c code = false :=
  godel_incompleteness_of_not_computablePred hundec (coRE_PGIdentifiableCode T)
    C.check C.computable C.sound

end Encoding

end TCUndecidabilityReduction
end Causality
