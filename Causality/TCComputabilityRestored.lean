import Causality.TCDichotomyAndLinearGenInv
import Causality.TCUniformDomainAndRealAlg
import Mathlib.Computability.Halting

/-!
# Genuine replacements for theorems weakened by the 2026-12-05 computability correction
(`TCComputabilityRestored`)

Before 2026-12-05 the library's `IsSigma01 / IsPi01 / IsDelta01` were classically vacuous
(e.g. `IsDelta01 P := ∃ dec : α → Bool, ∀ x, P x ↔ dec x = true` holds for every `P`). After the
correction they are Mathlib-computability notions on `Primcodable` types, instances are coded by
`PGCode`, and `SoundRECalculus` / `TSOracle` carry `Computable₂` fields. Several theorems had to
gain hypotheses or change shape. This module proves, for each of them, the strongest genuine
statement with the same intended content, and proves in Lean where a new hypothesis is necessary.

Everything that takes `T : TSOracle` is **conditional** on the existence of a computable
Tarski–Seidenberg procedure on codes, which is not proved in Lean (see `TSOracle`).

| old statement | genuine replacement (this file) | status |
|---|---|---|
| `restricted_complete_implies_delta01` (old: on a subtype, no decidability of `𝒮`) | `restricted_complete_partrec`: a single `Partrec` partial decider `dovetailSearch T C` that halts on every code in `𝒮`, answers correctly there, and is sound wherever it halts — **no** `ComputablePred 𝒮` | proved (relative to `T`) |
| `restricted_complete_implies_delta01` (total form `IsDelta01 (𝒮 ∧ PGIdentifiableCode)`) | `computablePred_necessary_for_total_restricted`: an `𝒮` and a `SoundRECalculus` complete on `𝒮` with `¬ IsDelta01 (𝒮 ∧ PGIdentifiableCode)` | necessity of `ComputablePred 𝒮` proved, **for the `IsDelta01 (𝒮 ∧ ·)` form only**. The undecidability sits entirely in `𝒮` (on this `𝒮` every code is identifiable). This does NOT show the hypothesis is needed for `restricted_complete_decider` (a total decider correct on `𝒮`): the constant-`true` decider is correct on this `𝒮`. That question is not addressed. (`haltingEmptyXClass` is r.e.; this is not formalized.) |
| `PGIdentifiable_decidable_of_uniform_cutoff` (old: arbitrary `bound`) | `uniform_cutoff_hypothesis_vacuous_without_computability`: some (non-computable) `bound` satisfies the cutoff hypothesis for every code. So without `Computable bound` the theorem would assert the open `IsDelta01 PGIdentifiableCode` outright | vacuity proved (not a refutation: the conclusion is open) |
| same | `PGIdentifiable_decidable_of_uniform_cutoff_le`: it suffices that `bound` is bounded above by a `Computable` function (by uniform-domain antitonicity) | proved (relative to `T`) |
| horizon-checker calculus (pre-correction: a `SoundRECalculus` over `PGInstance` with no computability requirement; now `horizonCheck` is only documented as executable, not packaged) | `horizonCalculusOf h`, `horizonCalculusOf_provable_chain3` | conditional on `h : Computable fun c : PGCode => horizonCheck c.toInstance`; `h` is now proved downstream (`TCHorizonComputable.horizonCheck_code_computable`, Module #108), giving the unconditional `horizonCalculus` |
| same (unconditional non-vacuity: a genuine calculus proving the chain) | `certListCalculus L hL`, `certListCalculus_provable_chain3` | proved; `certListCalculus` is a finite **lookup table**, not an algorithm |
| `{1, m, k}` diamond decidability (pre-correction: stated on diamond instances; now `diamond1mk_isDelta01` on parameters `(k, m)` plus `Diamond1mkSpec.exists_code`) | `diamondCodeDecide : PGCode → Bool`, `diamondCodeDecide_primrec`, `diamondCodeDecide_iff` | proved (unconditional, `Primrec`) |

No axioms beyond `propext`, `Classical.choice`, `Quot.sound`; no decider is defined by a
classical case split on the answer.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Causality
namespace TCComputabilityRestored

open CausalModel GeneralizedQ PartialScope FixedDomain FixedDomainGeneral TCBoxShiftGeneral
open TCInfiniteHierarchy TCDichotomyAndLinearGenInv TCUniformDomainAndRealAlg TCFourierObstruction

/-! ## 1. Promise-problem form of restricted completeness (no decidability of `𝒮`) -/

section PromiseDecider

/-- Stopping test of the unguarded dovetail: stage `n` stops if `C` accepts proof code `n` or
the Tarski–Seidenberg domain checker refutes at stage `n`. -/
def dovetailStop (T : TSOracle) (C : SoundRECalculus) (c : PGCode) (n : ℕ) : Bool :=
  C.check c n || !pgPi01Checker T c n

theorem dovetailStop_computable (T : TSOracle) (C : SoundRECalculus) :
    Computable₂ (dovetailStop T C) :=
  Primrec.or.to_comp.comp C.computable (Primrec.not.to_comp.comp (pgPi01Checker_computable T))

/-- **Unguarded dovetail search (`dovetailSearch`):** `Nat.rfind` for the first stage where `C`
proves `c` or `T` refutes `c`, returning `C.check c n` at that stage. It depends only on `T` and
`C` (not on any class `𝒮`), and it is a genuine partial recursive function
(`dovetailSearch_partrec`). -/
def dovetailSearch (T : TSOracle) (C : SoundRECalculus) (c : PGCode) : Part Bool :=
  (Nat.rfind fun n => Part.some (dovetailStop T C c n)).map (C.check c)

theorem dovetailSearch_partrec (T : TSOracle) (C : SoundRECalculus) :
    Partrec (dovetailSearch T C) :=
  (Partrec.rfind (dovetailStop_computable T C).partrec₂).map C.computable

/-- **Soundness wherever it halts:** an output `true` certifies identifiability (via `C.sound`),
an output `false` certifies non-identifiability (via the `T`-refutation at the stopping stage). -/
theorem dovetailSearch_sound (T : TSOracle) (C : SoundRECalculus) (c : PGCode) (b : Bool)
    (hb : b ∈ dovetailSearch T C c) :
    (b = true → PGIdentifiableCode c) ∧ (b = false → ¬ PGIdentifiableCode c) := by
  obtain ⟨n, hn, rfl⟩ := Part.mem_map_iff _ |>.mp hb
  have hstop : dovetailStop T C c n = true := Part.mem_some_iff.mp (Nat.rfind_spec hn) |>.symm
  refine ⟨fun h => C.sound c n h, fun h hID => ?_⟩
  have hpi : pgPi01Checker T c n = true := (PGIdentifiableInst_iff_forall_checker T c).mp hID n
  simp [dovetailStop, h, hpi] at hstop

/-- `dovetailSearch T C` halts on every code of a class `𝒮` on which `C` is complete. -/
theorem dovetailSearch_dom (T : TSOracle) (C : SoundRECalculus) (𝒮 : PGCode → Prop)
    (hcomp : CompleteOn C 𝒮) (c : PGCode) (hc : 𝒮 c) : (dovetailSearch T C c).Dom := by
  have hex : ∃ n, dovetailStop T C c n = true := by
    by_cases hID : PGIdentifiableCode c
    · obtain ⟨n, hn⟩ := hcomp c hc hID
      exact ⟨n, by simp [dovetailStop, hn]⟩
    · rw [PGIdentifiableInst_iff_forall_checker T c] at hID
      simp only [not_forall] at hID
      obtain ⟨n, hn⟩ := hID
      exact ⟨n, by simp [dovetailStop, hn]⟩
  obtain ⟨n, hn⟩ := hex
  obtain ⟨m, hm, -⟩ := Nat.rfind_min' (p := dovetailStop T C c) hn
  exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hm⟩

/-- **HEADLINE 1 — Promise-problem restricted completeness (`restricted_complete_partrec`):**
relative to a computable Tarski–Seidenberg procedure `T`, a sound r.e. calculus `C` complete on
an **arbitrary** class `𝒮 : PGCode → Prop` (no decidability or enumerability of `𝒮` assumed)
yields a single partial recursive `f : PGCode →. Bool` that halts on every code of `𝒮` with the
correct answer, and is sound on every code on which it halts. (`f = dovetailSearch T C`.) -/
theorem restricted_complete_partrec (T : TSOracle) (𝒮 : PGCode → Prop) (C : SoundRECalculus)
    (hcomp : CompleteOn C 𝒮) :
    ∃ f : PGCode →. Bool, Partrec f ∧
      (∀ c, 𝒮 c → ∃ b ∈ f c, (PGIdentifiableCode c ↔ b = true)) ∧
      (∀ c b, b ∈ f c → (b = true → PGIdentifiableCode c) ∧ (b = false → ¬ PGIdentifiableCode c)) := by
  refine ⟨dovetailSearch T C, dovetailSearch_partrec T C, fun c hc => ?_,
    dovetailSearch_sound T C⟩
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp (dovetailSearch_dom T C 𝒮 hcomp c hc)
  refine ⟨b, hb, ?_⟩
  obtain ⟨htrue, hfalse⟩ := dovetailSearch_sound T C c b hb
  cases b
  · exact ⟨fun h => absurd h (hfalse rfl), fun h => absurd h (by simp)⟩
  · exact ⟨fun _ => rfl, fun _ => htrue rfl⟩

end PromiseDecider

/-! ## 2. Necessity of `ComputablePred 𝒮` for the total form `IsDelta01 (𝒮 ∧ PGIdentifiableCode)` -/

section NecessityComputablePred

/-- The halting set (at input `0`) transported to naturals along `Encodable.encode`. -/
def haltNat (k : ℕ) : Prop :=
  ∃ code : Nat.Partrec.Code, Encodable.encode code = k ∧ (code.eval 0).Dom

theorem haltNat_encode (code : Nat.Partrec.Code) :
    haltNat (Encodable.encode code) ↔ (code.eval 0).Dom :=
  ⟨fun ⟨_, he, hd⟩ => Encodable.encode_injective he ▸ hd, fun h => ⟨code, rfl, h⟩⟩

/-- The class of codes with literally empty `X`-list whose vertex count lies in the halting set. -/
def haltingEmptyXClass (c : PGCode) : Prop :=
  c.2.2.2.2.1 = [] ∧ haltNat c.1

/-- The many-one reduction `code ↦ (encode code, [], [], [], [], [])`. -/
def haltReduction (code : Nat.Partrec.Code) : PGCode :=
  (Encodable.encode code, [], [], [], [], [])

theorem haltReduction_computable : Computable haltReduction :=
  Computable.pair Computable.encode (Computable.const _)

theorem emptyXCalculus_completeOn_haltingEmptyXClass :
    CompleteOn emptyXCalculus haltingEmptyXClass :=
  fun c hs _ => ⟨0, by simp [emptyXCalculus, hs.1]⟩

/-- **HEADLINE 2 — `ComputablePred 𝒮` cannot be dropped from the total form
(`computablePred_necessary_for_total_restricted`):** there is a class `𝒮` of codes and a
(genuinely computable, sound) calculus complete on `𝒮` such that `𝒮 c ∧ PGIdentifiableCode c`
is **not** `Δ₁⁰`. Here `𝒮 = haltingEmptyXClass`, `C = emptyXCalculus`; the halting problem
many-one reduces to `𝒮 ∧ PGIdentifiableCode` via `haltReduction`.

Scope: the undecidability comes from `𝒮` alone (every code in `𝒮` is identifiable), so this
shows only that `restricted_complete_implies_delta01` needs its hypothesis. It says nothing
about the weaker form `restricted_complete_decider` (a total decider correct on `𝒮`), which on
this `𝒮` is satisfied by the constant-`true` decider. -/
theorem computablePred_necessary_for_total_restricted :
    ∃ (𝒮 : PGCode → Prop) (C : SoundRECalculus), CompleteOn C 𝒮 ∧
      ¬ IsDelta01 (fun c => 𝒮 c ∧ PGIdentifiableCode c) := by
  refine ⟨haltingEmptyXClass, emptyXCalculus, emptyXCalculus_completeOn_haltingEmptyXClass, ?_⟩
  rintro ⟨dec, hdec, h⟩
  apply not_isDelta01_halting 0
  refine ⟨fun code => dec (haltReduction code), hdec.comp haltReduction_computable,
    fun code => ?_⟩
  rw [← h (haltReduction code)]
  have hID : PGIdentifiableCode (haltReduction code) := emptyXCalculus.sound _ 0 rfl
  simp only [haltingEmptyXClass, haltReduction, true_and, haltNat_encode]
  exact ⟨fun hd => ⟨hd, hID⟩, fun hd => hd.1⟩

/-- The class `haltingEmptyXClass` is not computable (so it does not satisfy the hypothesis of
`restricted_complete_implies_delta01`). -/
theorem haltingEmptyXClass_not_computable : ¬ ComputablePred haltingEmptyXClass := by
  rw [← isDelta01_iff_computablePred]
  rintro ⟨dec, hdec, h⟩
  apply not_isDelta01_halting 0
  refine ⟨fun code => dec (haltReduction code), hdec.comp haltReduction_computable,
    fun code => ?_⟩
  rw [← h]
  simp [haltingEmptyXClass, haltReduction, haltNat_encode]

end NecessityComputablePred

/-! ## 3. The uniform-cutoff theorem: `Computable bound` is what gives it content -/

section UniformCutoff

/-- **HEADLINE 3a — Without computability the cutoff hypothesis is vacuous
(`uniform_cutoff_hypothesis_vacuous_without_computability`):** there is a function
`bound : PGCode → ℕ` satisfying the cutoff hypothesis of
`PGIdentifiable_decidable_of_uniform_cutoff` for **every** code. (Classically: `0` for an
identifiable code; for a non-identifiable code, one less than a uniform domain size at which
identifiability fails, which exists by `PGIdentifiable_iff_forall_uniform_card`.) Hence, if the
hypothesis `Computable bound` were dropped, the theorem would assert `IsDelta01
PGIdentifiableCode` outright (relative to `T`) — an open question. This is a vacuity result, not
a refutation. The `bound` constructed here is not claimed to be computable. -/
theorem uniform_cutoff_hypothesis_vacuous_without_computability :
    ∃ bound : PGCode → ℕ, ∀ c : PGCode,
      PGIdentifiableFixed c.toInstance.G (fun _ => bound c + 1) (fun _ => Nat.succ_pos (bound c))
        c.toInstance.𝒟 c.toInstance.X c.toInstance.Y →
      PGIdentifiableCode c := by
  have h : ∀ c : PGCode, ∃ b : ℕ,
      PGIdentifiableFixed c.toInstance.G (fun _ => b + 1) (fun _ => Nat.succ_pos b)
        c.toInstance.𝒟 c.toInstance.X c.toInstance.Y →
      PGIdentifiableCode c := by
    intro c
    by_cases hID : PGIdentifiableCode c
    · exact ⟨0, fun _ => hID⟩
    · have hID' := hID
      unfold PGIdentifiableCode PGIdentifiableInst at hID'
      rw [PGIdentifiable_iff_forall_uniform_card] at hID'
      simp only [not_forall] at hID'
      obtain ⟨k, hk, hfail⟩ := hID'
      obtain ⟨b, rfl⟩ : ∃ b, k = b + 1 := ⟨k - 1, by omega⟩
      exact ⟨b, fun hfix => absurd hfix hfail⟩
  choose bound hbound using h
  exact ⟨bound, hbound⟩

/-- **HEADLINE 3b — Computable upper bound suffices
(`PGIdentifiable_decidable_of_uniform_cutoff_le`):** relative to `T`, if the cutoff hypothesis
holds for some (arbitrary) `bound` that is pointwise bounded by a `Computable` function `B`, then
`PGIdentifiableCode` is `Δ₁⁰`. (By uniform-domain antitonicity `PGIdentifiable_uniform_anti`,
the cutoff hypothesis transfers from `bound` to `B`.) -/
theorem PGIdentifiable_decidable_of_uniform_cutoff_le (T : TSOracle) (bound B : PGCode → ℕ)
    (hB : Computable B) (hle : ∀ c, bound c ≤ B c)
    (hcut : ∀ c : PGCode,
      PGIdentifiableFixed c.toInstance.G (fun _ => bound c + 1) (fun _ => Nat.succ_pos (bound c))
        c.toInstance.𝒟 c.toInstance.X c.toInstance.Y →
      PGIdentifiableCode c) :
    IsDelta01 PGIdentifiableCode :=
  PGIdentifiable_decidable_of_uniform_cutoff T B hB fun c hfix =>
    hcut c (PGIdentifiable_uniform_anti (Nat.succ_pos _) (Nat.succ_pos _)
      (Nat.succ_le_succ (hle c)) hfix)

end UniformCutoff

/-! ## 4. Horizon calculus: conditional packaging, and an unconditional lookup-table calculus -/

section HorizonCalculus

/-- **CONDITIONAL horizon calculus (`horizonCalculusOf`).** Packages the executable horizon
checker `horizonCheck` (on decoded instances) as a `SoundRECalculus`, **given** a proof `h` that
`c ↦ horizonCheck c.toInstance` is Mathlib-`Computable`. No axiom or instance asserting it is
introduced here. The hypothesis is discharged unconditionally downstream by
`TCHorizonComputable.horizonCheck_code_computable` (Module #108), whose `horizonCalculus` is the
unconditional version. -/
def horizonCalculusOf (h : Computable fun c : PGCode => horizonCheck c.toInstance) :
    SoundRECalculus where
  check c _ := horizonCheck c.toInstance
  computable := h.comp Computable.fst
  sound _ _ hc := horizonCheck_sound hc

/-- CONDITIONAL on `h`: the horizon calculus proves the coded 3-node chain. -/
theorem horizonCalculusOf_provable_chain3
    (h : Computable fun c : PGCode => horizonCheck c.toInstance) :
    (horizonCalculusOf h).Provable chain3Code := by
  refine ⟨0, ?_⟩
  show horizonCheck chain3Code.toInstance = true
  rw [chain3Code_toInstance]
  exact horizonCheck_chain3

set_option synthInstance.maxSize 2048 in
/-- Decidable equality of codes (`PGCode` is a product of `ℕ` and lists; the instance is
assembled from the standard ones). -/
instance instDecidableEqPGCode : DecidableEq PGCode := inferInstance

/-- `c ↦ decide (c ∈ L)` is primitive recursive for a fixed list `L` of codes
(via `List.idxOf`). -/
theorem decide_mem_list_primrec (L : List PGCode) : Primrec fun c : PGCode => decide (c ∈ L) :=
  (Primrec.nat_lt.decide.comp (Primrec.list_idxOf₁ L) (Primrec.const L.length)).of_eq
    fun c => by simp [List.idxOf_lt_length_iff]

/-- **Certificate-list calculus (`certListCalculus`).** For a fixed finite list `L` of codes,
each proved identifiable (`hL`), the checker accepts exactly the codes in `L` (any proof code).
Its checker is primitive recursive, so this is an unconditional genuine `SoundRECalculus`.

Honesty note: this is a finite **lookup table** of already-proved instances, not an
identification algorithm; its only role is to exhibit, without any computability assumption on
`horizonCheck`, a genuine calculus that proves the chain (`certListCalculus_provable_chain3`). -/
def certListCalculus (L : List PGCode) (hL : ∀ c ∈ L, PGIdentifiableCode c) :
    SoundRECalculus where
  check c _ := decide (c ∈ L)
  computable := ((decide_mem_list_primrec L).comp Primrec.fst).to_comp
  sound c _ hc := hL c (of_decide_eq_true hc)

/-- The one-entry certificate list `[chain3Code]` proves the coded 3-node chain. -/
theorem certListCalculus_provable_chain3 :
    (certListCalculus [chain3Code]
      (fun c hc => by
        rw [List.mem_singleton.mp hc]
        exact chain3Code_PGIdentifiable)).Provable chain3Code :=
  ⟨0, by simp [certListCalculus]⟩

end HorizonCalculus

/-! ## 5. A single primitive recursive decider for `{1, m, k}` diamonds, read off the code -/

section DiamondCodeDecider

/-- Number of entries `< n` of `B` (as a sum over `List.range n`): the cardinality of
`codeFinset n B` (`card_codeFinset`). -/
def codeCard (n : ℕ) (B : List ℕ) : ℕ :=
  ((List.range n).map (fun i => if i ∈ B then 1 else 0)).sum

private lemma sum_range_eq_list (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem card_codeFinset (n : ℕ) (B : List ℕ) : (codeFinset n B).card = codeCard n B := by
  unfold codeFinset codeCard
  rw [Finset.card_filter, ← sum_range_eq_list]
  exact Fin.sum_univ_eq_sum_range (fun i => if i ∈ B then 1 else 0) n

/-- Branch-set size encoded by a premise `(A, B)` of a code with `n` vertices:
`n - 1 - |codeFinset n B|` (for a diamond `S`-premise this is `|S|`, `diamondPremSize`). -/
def premSize (n : ℕ) (p : List ℕ × List ℕ) : ℕ :=
  n - 1 - codeCard n p.2

/-- Test of one premise: its branch-set size `z` satisfies `1 < z < n - 2` and the `{1, m, k}`
criterion holds at `(k, m) = (n - 2, z)`. -/
def premOK (n z : ℕ) : Bool :=
  decide (1 < z) && decide (z < n - 2) && diamond1mkDecideNat (n - 2, z)

/-- **The diamond decider on codes (`diamondCodeDecide`):** some premise of the code passes
`premOK`. On a code of a `{1, m, k}` diamond, the only premises with branch-set size strictly
between `1` and `k` are the `m`-set premises, so this evaluates `diamond1mkDecideNat (k, m)`
(`diamondCodeDecide_iff`). Defined by list recursion and arithmetic only. -/
def diamondCodeDecide (c : PGCode) : Bool :=
  c.2.2.2.1.any (fun p => premOK c.1 (premSize c.1 p))

theorem codeCard_primrec : Primrec₂ codeCard := by
  have h0 : Primrec₂ (fun (B : List ℕ) (i : ℕ) => decide (List.idxOf i B < B.length)) :=
    Primrec.nat_lt.decide.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst)
  have hmem : Primrec₂ (fun (B : List ℕ) (i : ℕ) => decide (i ∈ B)) :=
    h0.of_eq fun B i => by simp [List.idxOf_lt_length_iff]
  have hg : Primrec₂ (fun (q : ℕ × List ℕ) (i : ℕ) => if i ∈ q.2 then 1 else 0) :=
    Primrec.ite (hmem.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).primrecPred
      (Primrec.const 1) (Primrec.const 0)
  exact Primrec.list_sum (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hg)

theorem premSize_primrec : Primrec₂ premSize :=
  Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))
    (codeCard_primrec.comp Primrec.fst (Primrec.snd.comp Primrec.snd))

theorem premOK_primrec : Primrec₂ premOK := by
  have hn2 : Primrec (fun q : ℕ × ℕ => q.1 - 2) :=
    Primrec.nat_sub.comp Primrec.fst (Primrec.const 2)
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.nat_lt.decide.comp (Primrec.const 1) Primrec.snd)
      (Primrec.nat_lt.decide.comp Primrec.snd hn2))
    (diamond1mkDecideNat_primrec.comp (Primrec.pair hn2 Primrec.snd))

/-- `diamondCodeDecide` is primitive recursive, hence Mathlib-`Computable`. -/
theorem diamondCodeDecide_primrec : Primrec diamondCodeDecide := by
  have hP : Primrec (fun c : PGCode => c.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_any hP
    (premOK_primrec.comp (Primrec.fst.comp Primrec.fst)
      (premSize_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

theorem diamondCodeDecide_computable : Computable diamondCodeDecide :=
  diamondCodeDecide_primrec.to_comp

/-- Instance-level reading of `diamondCodeDecide` (a type-uniform `Prop`, so it can be
transported along `c.toInstance = s.toPGInstance` by `congrArg`). -/
def DiamondPremTest (I : PGInstance) : Prop :=
  ∃ p ∈ I.𝒟, 1 < I.n - 1 - p.2.card ∧ I.n - 1 - p.2.card < I.n - 2 ∧
    diamond1mkDecideNat (I.n - 2, I.n - 1 - p.2.card) = true

theorem diamondCodeDecide_eq_true_iff (c : PGCode) :
    diamondCodeDecide c = true ↔ DiamondPremTest c.toInstance := by
  have hD : ∀ p : Finset (Fin c.1) × Finset (Fin c.1),
      p ∈ (c.2.2.2.1.map (fun q => (codeFinset c.1 q.1, codeFinset c.1 q.2))).toFinset ↔
      ∃ q ∈ c.2.2.2.1, (codeFinset c.1 q.1, codeFinset c.1 q.2) = p := by
    intro p
    rw [List.mem_toFinset, List.mem_map]
  unfold DiamondPremTest
  simp only [diamondCodeDecide, List.any_eq_true, premOK, premSize, Bool.and_eq_true]
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨_, (hD _).mpr ⟨p, hp, rfl⟩, ?_⟩
    have hc : (codeFinset c.1 p.2).card = codeCard c.1 p.2 := card_codeFinset _ _
    show 1 < c.1 - 1 - (codeFinset c.1 p.2).card ∧ c.1 - 1 - (codeFinset c.1 p.2).card < c.1 - 2 ∧
      diamond1mkDecideNat (c.1 - 2, c.1 - 1 - (codeFinset c.1 p.2).card) = true
    rw [hc]
    exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2, h.2⟩
  · rintro ⟨_, hq, h⟩
    obtain ⟨p, hp, rfl⟩ := (hD _).mp hq
    have hc : (codeFinset c.1 p.2).card = codeCard c.1 p.2 := card_codeFinset _ _
    change 1 < c.1 - 1 - (codeFinset c.1 p.2).card ∧ c.1 - 1 - (codeFinset c.1 p.2).card < c.1 - 2 ∧
      diamond1mkDecideNat (c.1 - 2, c.1 - 1 - (codeFinset c.1 p.2).card) = true at h
    rw [hc] at h
    exact ⟨p, hp, ⟨decide_eq_true h.1, decide_eq_true h.2.1⟩, h.2.2⟩

private lemma vB_injective (k : ℕ) : Function.Injective (vB (k := k)) := by
  intro i j h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [vB] at this
  omega

private lemma vE_not_mem_image (k : ℕ) (S : Finset (Fin k)) : vE k ∉ S.image vB := by
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  have := congrArg Fin.val hi
  simp only [vB, vE] at this
  omega

/-- Cardinality of the `Y`-set of the diamond premise for a branch set `S`. -/
theorem diamondPremY_card (k : ℕ) (S : Finset (Fin k)) :
    (Finset.univ \ (S.image vB ∪ {vE k})).card = k + 1 - S.card := by
  rw [Finset.card_univ_sdiff, Finset.card_union_of_disjoint
      (Finset.disjoint_singleton_right.mpr (vE_not_mem_image k S)),
    Finset.card_image_of_injective _ (vB_injective k), Finset.card_singleton, Fintype.card_fin]
  omega

theorem diamondPremTest_spec (s : Diamond1mkSpec) :
    DiamondPremTest s.toPGInstance ↔ diamond1mkDecideNat (s.k, s.m) = true := by
  show (∃ p ∈ diamondPremises s.k s.ℱ, 1 < s.k + 2 - 1 - p.2.card ∧
      s.k + 2 - 1 - p.2.card < s.k + 2 - 2 ∧
      diamond1mkDecideNat (s.k + 2 - 2, s.k + 2 - 1 - p.2.card) = true) ↔ _
  have hk2 : s.k + 2 - 2 = s.k := by omega
  rw [hk2]
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · simp only [Finset.card_singleton] at h2
      omega
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hp'
      simp only [diamondPremY_card] at h1 h2 h3
      have hSle : S.card ≤ s.k := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      have hsz : s.k + 2 - 1 - (s.k + 1 - S.card) = S.card := by omega
      rw [hsz] at h1 h2 h3
      rcases s.hOnly S hS with h | h | h
      · omega
      · rwa [h] at h3
      · omega
  · intro hd
    obtain ⟨A, hA, hAc⟩ := s.hHasM
    have hsz : s.k + 2 - 1 - (s.k + 1 - A.card) = s.m := by
      have := s.hmk
      omega
    refine ⟨({vE s.k}, Finset.univ \ (A.image vB ∪ {vE s.k})),
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨A, hA, rfl⟩), ?_⟩
    simp only [diamondPremY_card, hsz]
    exact ⟨by have := s.hm2; omega, s.hmk, hd⟩

/-- **HEADLINE 5 — One computable decider for all coded `{1, m, k}` diamonds
(`diamondCodeDecide_iff`):** for every diamond spec `s` and every code `c` denoting it
(`c.toInstance = s.toPGInstance`), `PGIdentifiableCode c ↔ diamondCodeDecide c = true`, where
`diamondCodeDecide : PGCode → Bool` is a single primitive recursive function
(`diamondCodeDecide_primrec`). Unconditional (no `TSOracle`). -/
theorem diamondCodeDecide_iff (s : Diamond1mkSpec) (c : PGCode)
    (h : c.toInstance = s.toPGInstance) :
    PGIdentifiableCode c ↔ diamondCodeDecide c = true := by
  rw [diamondCodeDecide_eq_true_iff, h, diamondPremTest_spec]
  unfold PGIdentifiableCode
  rw [h]
  exact diamond1mk_computable_decider.2 s

/-- Non-vacuity: every diamond spec has a code on which `diamondCodeDecide` is correct. -/
theorem diamondCodeDecide_covers (s : Diamond1mkSpec) :
    ∃ c : PGCode, c.toInstance = s.toPGInstance ∧
      (PGIdentifiableCode c ↔ diamondCodeDecide c = true) := by
  obtain ⟨c, hc⟩ := s.exists_code
  exact ⟨c, hc, diamondCodeDecide_iff s c hc⟩

end DiamondCodeDecider

end TCComputabilityRestored
end Causality
