import Causality.TCHorizonCompleteClasses
import Causality.TCMixedQuiverComplete
import Causality.TCCodeCoverage

/-!
# Unbounded-Arity Markovian & Confounded `L`-Cycle Completeness on `PGCode` & Grand Unified `grandPGCalculus`
(`TCCycleCodeComplete`)

This module packages the library's complete polynomial-time `L`-cycle dichotomies
(`TCQuiverComplete.cycleDAG_PGIdentifiable_iff_bool` for all Markovian `cycleDAG L`, and
`TCMixedQuiverComplete.cycleDAG_conf_PGIdentifiable_iff_bool` for all confounded `cycleDAG_conf L`
with `0 ↔ L`, for every `L ≥ 2` and every arbitrary arc set `𝒜 ⊆ Fin L × Fin L`) into genuine
Mathlib-computable (`Primrec`, `ComputablePred`, `SoundRECalculus`, `CompleteOn`, unconditional
`IsDelta01`) theorems on `PGCode`, and merges them with `TCHorizonCompleteClasses.masterPGCalculus`
into `grandPGCalculus`.

## Headline Results (zero `sorry`, zero `native_decide`, standard axioms only)
1. **Primitive recursive `ℕ`-shifted winding-number decider (`hasUnitWindingL`):**
   - `primrec_hasUnitWindingL : Primrec₂ hasUnitWindingL` (shifts `treePot` by `+ L * L` into `ℕ`,
     replacing `Nat.gcd` with bounded divisor search `gcdEqOneL`);
   - `hasUnitWindingL_eq_bool`: exact agreement with `TCQuiverComplete.hasUnitWindingBool`.
2. **`Primrec` `PGCode` recognizers for Markovian & Confounded `L`-cycles (`L ≥ 2`, arbitrary `𝒜`):**
   - `IsCycleDAGCode` (`isCycleDAGCode_computablePred`), `IsCycleConfDAGCode`
     (`isCycleConfDAGCode_computablePred`), `IsAnyCycleCode` (`isAnyCycleCode_computablePred`);
   - `cycleCode_PGIdentifiable_iff` / `cycleConfCode_PGIdentifiable_iff` (transported via
     `TCCodeCoverage.PGIdentifiable_iff_of_iso`).
3. **Genuine `SoundRECalculus` completeness and unconditional `Δ₁⁰` decidability:**
   - `cycleCalculus : SoundRECalculus`, `cycleCalculus_completeOn_cycle`,
     `cycleCalculus_completeOn_cycleConf`, `cycleCalculus_completeOn_anyCycle`;
   - `cycleDAG_isDelta01`, `cycleConfDAG_isDelta01`, `anyCycleDAG_isDelta01` (unconditional, no `TSOracle`).
4. **Grand Unified `grandPGCalculus : SoundRECalculus`** (`masterPGCalculus` + `cycleCalculus`):
   - Simultaneously complete (`grandPGCalculus_completeOn_grand`) and unconditionally `Δ₁⁰`-decidable
     (`grandCompleteDecide_primrec`, `grandCompleteDecide_iff`, `grandComplete_isDelta01`) on the
     union `IsGrandCompleteCode` of ALL SIX unbounded/exhaustive classes:
     * all ancestral-input / classical `GID` ADMGs (`IsAncestralInputsCode`),
     * all ancestral-target ADMGs with arbitrary non-ancestral inputs (`IsAncestralTargetCode`),
     * all unbounded-arity Markovian `L`-cycles (`IsCycleDAGCode`),
     * all unbounded-arity confounded `L`-cycles `0 ↔ L` (`IsCycleConfDAGCode`),
     * all unbounded-arity AP & certificate-covered diamonds (`IsDiamondCovCode`), and
     * all arbitrary `k ≤ 4` diamonds (`IsDiamondLe4Code`).
-/

set_option autoImplicit false

namespace Causality
namespace TCCycleCodeComplete

open TCInfiniteHierarchy TCUniversalWalshLift TCQuiverComplete TCMixedQuiverComplete
open TCCodeCoverage TCHorizonComputable TCDichotomyAndLinearGenInv
open TCDiamondCodeCalculus TCDiamondCompleteClasses TCDiamondK4Complete TCHorizonCompleteClasses

/-! ## 1. Primitive Recursive `ℕ`-Shifted Winding-Number Decider (`hasUnitWindingL`) -/

section WindingPrimrec

/-- Pick the first `some` element of a list of `Option ℕ`. -/
def firstSomeN (xs : List (Option ℕ)) : Option ℕ :=
  xs.foldl (fun acc x => Option.casesOn acc x some) none

lemma firstSomeN_foldl_some (xs : List (Option ℕ)) (p : ℕ) :
    xs.foldl (fun acc x => Option.casesOn acc x some) (some p) = some p := by
  induction xs with
  | nil => rfl
  | cons hd tl ih => exact ih

lemma firstSomeN_map_eq_findSome? {α : Type*} (xs : List α) (f : α → Option ℕ) :
    firstSomeN (xs.map f) = xs.findSome? f := by
  unfold firstSomeN
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons, List.findSome?_cons]
    cases h : f hd with
    | none => exact ih
    | some p => exact firstSomeN_foldl_some (tl.map f) p

/-- One relaxation step of the `L^2`-shifted tree potential on `List (Option ℕ)`. -/
def relaxPotN (L : ℕ) (arcs : List (ℕ × ℕ)) (prev : List (Option ℕ)) (v : ℕ) : Option ℕ :=
  Option.casesOn (prev.getD v none)
    (firstSomeN (arcs.map (fun a =>
      if decide (1 ≤ a.2) then
        if (a.1 + a.2) % L == v then
          Option.map (fun pu => pu + a.2) (prev.getD a.1 none)
        else if a.1 == v then
          Option.map (fun pw => pw - a.2) (prev.getD ((a.1 + a.2) % L) none)
        else none
      else none)))
    some

/-- Full vector relaxation step on `[0, ..., L - 1]`. -/
def potStepN (L : ℕ) (arcs : List (ℕ × ℕ)) (prev : List (Option ℕ)) : List (Option ℕ) :=
  (List.range L).map (relaxPotN L arcs prev)

/-- Initial `L^2`-shifted potential vector for root `r`. -/
def initPotN (L r : ℕ) : List (Option ℕ) :=
  (List.range L).map (fun v => if v == r then some (L * L) else none)

/-- `L`-step iterated `L^2`-shifted tree potential vector. -/
def treePotN (L : ℕ) (arcs : List (ℕ × ℕ)) (r : ℕ) : List (Option ℕ) :=
  (potStepN L arcs)^[L] (initPotN L r)

/-- Fundamental cycle winding number computed from the `L^2`-shifted `ℕ`-potential vector. -/
def fundWindingN (L : ℕ) (pot : List (Option ℕ)) (a : ℕ × ℕ) : ℕ :=
  if decide (1 ≤ a.2) then
    Option.casesOn (pot.getD a.1 none) 0 (fun pu =>
      Option.casesOn (pot.getD ((a.1 + a.2) % L) none) 0 (fun pv =>
        if decide (pv ≤ pu + a.2) then (pu + a.2 - pv) / L
        else (pv - (pu + a.2)) / L))
  else 0

/-- Bounded-divisor test for `xs.foldr Nat.gcd 0 = 1`. -/
def gcdEqOneL (xs : List ℕ) : Bool :=
  xs.any (fun x => decide (0 < x)) &&
  !(List.range (xs.foldl max 0 + 2)).any (fun d =>
    decide (2 ≤ d) && xs.all (fun x => decide (x % d = 0)))

/-- `Primrec₂` list-level decider for `HasUnitWindingCycle`. -/
def hasUnitWindingL (L : ℕ) (arcs : List (ℕ × ℕ)) : Bool :=
  (List.range L).any (fun r =>
    gcdEqOneL (arcs.map (fundWindingN L (treePotN L arcs r))))

/-! ### `Primrec` proofs for `hasUnitWindingL` -/

section WindingPrimrecProofs

variable {α : Type} [Primcodable α]

private theorem primrec_option_map' {β γ : Type} [Primcodable β] [Primcodable γ]
    {o : α → Option β} {f : α → β → γ}
    (ho : Primrec o) (hf : Primrec₂ f) : Primrec fun a => (o a).map (f a) := by
  have h : (fun a => (o a).map (f a)) =
      (fun a => Option.casesOn (o a) none (fun b => some (f a b))) := by
    funext a; cases o a <;> rfl
  rw [h]
  have hs : Primrec₂ (fun (a : α) (b : β) => some (f a b)) := Primrec.option_some.comp hf
  exact Primrec.option_casesOn ho (Primrec.const none) hs

private theorem primrec_firstSomeN {xs : α → List (Option ℕ)} (hxs : Primrec xs) :
    Primrec fun a => firstSomeN (xs a) := by
  unfold firstSomeN
  have hs : Primrec₂ (fun (_ : α × (Option ℕ × Option ℕ)) (n : ℕ) => some n) :=
    Primrec.option_some.comp Primrec.snd
  have hstep : Primrec₂ (fun (_ : α) (p : Option ℕ × Option ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) p.1 p.2 some) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd) hs
  exact Primrec.list_foldl hxs (Primrec.const none) hstep

private theorem primrec_relaxPotN {L : α → ℕ} {arcs : α → List (ℕ × ℕ)}
    {prev : α → List (Option ℕ)} {v : α → ℕ}
    (hL : Primrec L) (ha : Primrec arcs) (hp : Primrec prev) (hv : Primrec v) :
    Primrec fun x => relaxPotN (L x) (arcs x) (prev x) (v x) := by
  unfold relaxPotN
  have hget0 : Primrec fun x => (prev x).getD (v x) none :=
    (Primrec.list_getD (α := Option ℕ) none).comp hp hv
  have hsome0 : Primrec₂ (fun (_ : α) (n : ℕ) => some n) := Primrec.option_some.comp Primrec.snd
  refine Primrec.option_casesOn hget0 ?_ hsome0
  refine primrec_firstSomeN (Primrec.list_map ha ?_)
  have hL' : Primrec (fun p : α × (ℕ × ℕ) => L p.1) := hL.comp Primrec.fst
  have hp' : Primrec (fun p : α × (ℕ × ℕ) => prev p.1) := hp.comp Primrec.fst
  have hv' : Primrec (fun p : α × (ℕ × ℕ) => v p.1) := hv.comp Primrec.fst
  have ha1 : Primrec (fun p : α × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have ha2 : Primrec (fun p : α × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hadv : Primrec (fun p : α × (ℕ × ℕ) => (p.2.1 + p.2.2) % L p.1) :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp ha1 ha2) hL'
  have h1 : Primrec (fun p : α × (ℕ × ℕ) => decide (1 ≤ p.2.2)) :=
    Primrec.nat_le.decide.comp (Primrec.const 1) ha2
  have h2 : Primrec (fun p : α × (ℕ × ℕ) => ((p.2.1 + p.2.2) % L p.1 == v p.1)) :=
    Primrec.beq.comp hadv hv'
  have h3 : Primrec (fun p : α × (ℕ × ℕ) => (p.2.1 == v p.1)) :=
    Primrec.beq.comp ha1 hv'
  have hget1 : Primrec (fun p : α × (ℕ × ℕ) => (prev p.1).getD p.2.1 none) :=
    (Primrec.list_getD (α := Option ℕ) none).comp hp' ha1
  have hget2 : Primrec (fun p : α × (ℕ × ℕ) => (prev p.1).getD ((p.2.1 + p.2.2) % L p.1) none) :=
    (Primrec.list_getD (α := Option ℕ) none).comp hp' hadv
  have hb1 : Primrec (fun p : α × (ℕ × ℕ) => Option.map (fun pu => pu + p.2.2) ((prev p.1).getD p.2.1 none)) :=
    primrec_option_map' hget1 (Primrec.nat_add.comp Primrec.snd (ha2.comp Primrec.fst))
  have hb2 : Primrec (fun p : α × (ℕ × ℕ) => Option.map (fun pw => pw - p.2.2)
      ((prev p.1).getD ((p.2.1 + p.2.2) % L p.1) none)) :=
    primrec_option_map' hget2 (Primrec.nat_sub.comp Primrec.snd (ha2.comp Primrec.fst))
  exact Primrec.ite (Primrec.eq.comp h1 (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp h2 (Primrec.const true)) hb1
      (Primrec.ite (Primrec.eq.comp h3 (Primrec.const true)) hb2 (Primrec.const none)))
    (Primrec.const none)

private theorem primrec_potStepN {L : α → ℕ} {arcs : α → List (ℕ × ℕ)}
    {prev : α → List (Option ℕ)}
    (hL : Primrec L) (ha : Primrec arcs) (hp : Primrec prev) :
    Primrec fun x => potStepN (L x) (arcs x) (prev x) := by
  unfold potStepN
  exact Primrec.list_map (Primrec.list_range.comp hL)
    (primrec_relaxPotN (hL.comp Primrec.fst) (ha.comp Primrec.fst) (hp.comp Primrec.fst) Primrec.snd)

private theorem primrec_initPotN {L r : α → ℕ} (hL : Primrec L) (hr : Primrec r) :
    Primrec fun x => initPotN (L x) (r x) := by
  unfold initPotN
  refine Primrec.list_map (Primrec.list_range.comp hL) ?_
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.beq.comp Primrec.snd (hr.comp Primrec.fst)) (Primrec.const true))
    (Primrec.option_some.comp (Primrec.nat_mul.comp (hL.comp Primrec.fst) (hL.comp Primrec.fst)))
    (Primrec.const none)

private theorem primrec_treePotN {L : α → ℕ} {arcs : α → List (ℕ × ℕ)} {r : α → ℕ}
    (hL : Primrec L) (ha : Primrec arcs) (hr : Primrec r) :
    Primrec fun x => treePotN (L x) (arcs x) (r x) := by
  unfold treePotN
  exact Primrec.nat_iterate hL (primrec_initPotN hL hr)
    (primrec_potStepN (hL.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)

private theorem primrec_fundWindingN {L : α → ℕ} {pot : α → List (Option ℕ)}
    {a : α → ℕ × ℕ} (hL : Primrec L) (hp : Primrec pot) (ha : Primrec a) :
    Primrec fun x => fundWindingN (L x) (pot x) (a x) := by
  unfold fundWindingN
  have ha1 : Primrec (fun x => (a x).1) := Primrec.fst.comp ha
  have ha2 : Primrec (fun x => (a x).2) := Primrec.snd.comp ha
  have hadv : Primrec (fun x => ((a x).1 + (a x).2) % L x) :=
    Primrec.nat_mod.comp (Primrec.nat_add.comp ha1 ha2) hL
  have hget1 : Primrec (fun x => (pot x).getD (a x).1 none) :=
    (Primrec.list_getD (α := Option ℕ) none).comp hp ha1
  have hget2 : Primrec (fun x => (pot x).getD (((a x).1 + (a x).2) % L x) none) :=
    (Primrec.list_getD (α := Option ℕ) none).comp hp hadv
  refine Primrec.ite
    (Primrec.eq.comp (Primrec.nat_le.decide.comp (Primrec.const 1) ha2) (Primrec.const true)) ?_
    (Primrec.const 0)
  refine Primrec.option_casesOn hget1 (Primrec.const 0) ?_
  refine Primrec.option_casesOn (hget2.comp Primrec.fst) (Primrec.const 0) ?_
  have hpu : Primrec (fun q : (α × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hpv : Primrec (fun q : (α × ℕ) × ℕ => q.2) := Primrec.snd
  have ha2' : Primrec (fun q : (α × ℕ) × ℕ => (a q.1.1).2) :=
    ha2.comp (Primrec.fst.comp Primrec.fst)
  have hL' : Primrec (fun q : (α × ℕ) × ℕ => L q.1.1) :=
    hL.comp (Primrec.fst.comp Primrec.fst)
  have hsum : Primrec (fun q : (α × ℕ) × ℕ => q.1.2 + (a q.1.1).2) :=
    Primrec.nat_add.comp hpu ha2'
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_le.decide.comp hpv hsum) (Primrec.const true))
    (Primrec.nat_div.comp (Primrec.nat_sub.comp hsum hpv) hL')
    (Primrec.nat_div.comp (Primrec.nat_sub.comp hpv hsum) hL')

private theorem primrec_max2 : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_le.decide.comp Primrec.fst Primrec.snd) (Primrec.const true))
    Primrec.snd Primrec.fst).of_eq fun p => by
    simp [max_def]

private theorem primrec_gcdEqOneL {xs : α → List ℕ} (hxs : Primrec xs) :
    Primrec fun a => gcdEqOneL (xs a) := by
  unfold gcdEqOneL
  have hpos : Primrec fun a => (xs a).any (fun x => decide (0 < x)) :=
    Primrec.list_any hxs (Primrec.nat_lt.decide.comp (Primrec.const 0) Primrec.snd)
  have hmaxStep : Primrec₂ (fun (_ : α) (q : ℕ × ℕ) => max q.1 q.2) :=
    primrec_max2.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hmax : Primrec fun a => (xs a).foldl max 0 + 2 :=
    Primrec.nat_add.comp (Primrec.list_foldl hxs (Primrec.const 0) hmaxStep) (Primrec.const 2)
  have hdiv : Primrec fun a => (List.range ((xs a).foldl max 0 + 2)).any (fun d =>
      decide (2 ≤ d) && (xs a).all (fun x => decide (x % d = 0))) := by
    refine Primrec.list_any (Primrec.list_range.comp hmax) ?_
    refine Primrec.and.comp (Primrec.nat_le.decide.comp (Primrec.const 2) Primrec.snd) ?_
    have hallStep : Primrec₂ (fun (p : α × ℕ) (x : ℕ) => decide (x % p.2 = 0)) :=
      Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
        (Primrec.const 0)
    exact Primrec.list_all (hxs.comp Primrec.fst) hallStep
  exact Primrec.and.comp hpos (Primrec.not.comp hdiv)

theorem primrec_hasUnitWindingL : Primrec₂ hasUnitWindingL := by
  unfold hasUnitWindingL
  refine Primrec.list_any (Primrec.list_range.comp Primrec.fst) ?_
  have hL : Primrec (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.2) := Primrec.snd
  refine primrec_gcdEqOneL (Primrec.list_map ha ?_)
  exact primrec_fundWindingN (hL.comp Primrec.fst)
    ((primrec_treePotN hL ha hr).comp Primrec.fst) Primrec.snd

end WindingPrimrecProofs

/-! ### Agreement of `hasUnitWindingL` with `hasUnitWindingBool` -/

section WindingAgreement

private lemma foldl_max_ge (xs : List ℕ) (acc : ℕ) :
    acc ≤ xs.foldl max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max acc hd)
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

private lemma foldr_gcd_dvd_iff (xs : List ℕ) (d : ℕ) :
    d ∣ xs.foldr Nat.gcd 0 ↔ ∀ x ∈ xs, d ∣ x := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Nat.dvd_gcd_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma foldr_gcd_eq_zero_iff (xs : List ℕ) :
    xs.foldr Nat.gcd 0 = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Nat.gcd_eq_zero_iff, List.mem_cons, forall_eq_or_imp, ih]

theorem gcdEqOneL_iff (xs : List ℕ) :
    gcdEqOneL xs = true ↔ xs.foldr Nat.gcd 0 = 1 := by
  simp only [gcdEqOneL, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, not_exists, not_and]
  constructor
  · rintro ⟨⟨x0, hx0, hx0pos⟩, hnodiv⟩
    set g := xs.foldr Nat.gcd 0 with hg
    have hg0 : g ≠ 0 := by
      intro h0
      have := (foldr_gcd_eq_zero_iff xs).mp h0 x0 hx0
      omega
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    have hgdvd : ∀ x ∈ xs, g ∣ x := (foldr_gcd_dvd_iff xs g).mp (dvd_refl g)
    have hgle : g ≤ x0 := Nat.le_of_dvd hx0pos (hgdvd x0 hx0)
    have hx0le : x0 ≤ xs.foldl max 0 := (foldl_max_ge xs 0).2 x0 hx0
    exact hnodiv g (by omega) hg2 (fun x hx => Nat.mod_eq_zero_of_dvd (hgdvd x hx))
  · intro hg1
    refine ⟨?_, ?_⟩
    · by_contra hno
      push Not at hno
      have h0 : xs.foldr Nat.gcd 0 = 0 :=
        (foldr_gcd_eq_zero_iff xs).mpr (fun x hx => by have := hno x hx; omega)
      omega
    · intro d _ hd2 hdall
      have hdvd : d ∣ xs.foldr Nat.gcd 0 :=
        (foldr_gcd_dvd_iff xs d).mpr (fun x hx => Nat.dvd_of_mod_eq_zero (hdall x hx))
      rw [hg1] at hdvd
      have := Nat.le_of_dvd Nat.one_pos hdvd
      omega

private lemma treePotStep_bound {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ))
    (harcs : ∀ a ∈ arcs, a.2 ≤ L) (r : Fin L) :
    ∀ k (v : Fin L) (p : ℤ), treePotStep hL arcs r k v = some p →
      -(k * L : ℤ) ≤ p ∧ p ≤ (k * L : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro v p hp
    simp only [treePotStep] at hp
    split_ifs at hp with h
    · injection hp with hp'; subst hp'; simp
  | succ k ih =>
    intro v p hp
    simp only [treePotStep, relaxPot] at hp
    cases hcur : treePotStep hL arcs r k v with
    | some q =>
      rw [hcur] at hp; injection hp with hp'; subst hp'
      obtain ⟨h1, h2⟩ := ih v q hcur
      have hL0 : (0 : ℤ) ≤ L := by omega
      push_cast; constructor <;> linarith
    | none =>
      rw [hcur] at hp
      obtain ⟨a, ha_mem, ha_eq⟩ := List.exists_of_findSome?_eq_some hp
      have haL : (a.2 : ℤ) ≤ L := by exact_mod_cast harcs a ha_mem
      split_ifs at ha_eq with hpos h1 h2
      · cases hcu : treePotStep hL arcs r k a.1 with
        | none => rw [hcu] at ha_eq; cases ha_eq
        | some pu =>
          rw [hcu] at ha_eq; simp only [Option.map_some, Option.some.injEq] at ha_eq
          obtain ⟨hlo, hhi⟩ := ih a.1 pu hcu
          push_cast; constructor <;> linarith
      · cases hcw : treePotStep hL arcs r k (advFin hL a.1 a.2) with
        | none => rw [hcw] at ha_eq; cases ha_eq
        | some pw =>
          rw [hcw] at ha_eq; simp only [Option.map_some, Option.some.injEq] at ha_eq
          obtain ⟨hlo, hhi⟩ := ih (advFin hL a.1 a.2) pw hcw
          push_cast; constructor <;> linarith

private lemma potStepN_getD {L : ℕ} (arcs : List (ℕ × ℕ)) (prev : List (Option ℕ))
    {v : ℕ} (hv : v < L) :
    (potStepN L arcs prev).getD v none = relaxPotN L arcs prev v := by
  simp [potStepN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv]

private lemma treePotN_iter_eq {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ))
    (harcs : ∀ a ∈ arcs, a.2 ≤ L) (r : Fin L) :
    ∀ k, k ≤ L → ∀ v : Fin L,
      ((potStepN L (arcs.map (fun a => (a.1.val, a.2))))^[k] (initPotN L r.val)).getD v.val none =
      (treePotStep hL arcs r k v).map (fun z => (z + (L * L : ℤ)).toNat) := by
  set arcsN := arcs.map (fun a => (a.1.val, a.2))
  intro k
  induction k with
  | zero =>
    intro _ v
    simp only [Function.iterate_zero_apply, initPotN, treePotStep,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2, Option.map_some,
      Option.getD_some]
    by_cases hvr : v = r
    · subst hvr
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, zero_add]
      exact (Int.toNat_natCast (L * L)).symm
    · have hne : (v.val == r.val) = false := beq_false_of_ne (fun h => hvr (Fin.ext h))
      simp [hvr, hne]
  | succ k ih =>
    intro hkL v
    rw [Function.iterate_succ_apply', potStepN_getD _ _ v.2]
    have hprev : ∀ w : Fin L,
        ((potStepN L arcsN)^[k] (initPotN L r.val)).getD w.val none =
        (treePotStep hL arcs r k w).map (fun z => (z + (L * L : ℤ)).toNat) :=
      ih (by omega)
    simp only [relaxPotN, treePotStep, relaxPot, hprev v]
    cases hcur : treePotStep hL arcs r k v with
    | some q => simp
    | none =>
      simp only [Option.map_none]
      rw [List.map_map, firstSomeN_map_eq_findSome?]
      have hfs : ∀ (l : List (Fin L × ℕ)),
          (∀ a ∈ l, a.2 ≤ L) →
          l.findSome? (fun a =>
            if decide (1 ≤ a.2) then
              if (a.1.val + a.2) % L == v.val then
                Option.map (fun pu => pu + a.2)
                  (((potStepN L arcsN)^[k] (initPotN L r.val)).getD a.1.val none)
              else if a.1.val == v.val then
                Option.map (fun pw => pw - a.2)
                  (((potStepN L arcsN)^[k] (initPotN L r.val)).getD ((a.1.val + a.2) % L) none)
              else none
            else none) =
          (l.findSome? (fun a =>
            if 1 ≤ a.2 then
              if advFin hL a.1 a.2 = v then
                (treePotStep hL arcs r k a.1).map (fun pu => pu + (a.2 : ℤ))
              else if a.1 = v then
                (treePotStep hL arcs r k (advFin hL a.1 a.2)).map (fun pw => pw - (a.2 : ℤ))
              else none
            else none)).map (fun z => (z + (L * L : ℤ)).toNat) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a tl ihtl =>
          simp only [List.findSome?_cons]
          have haL : a.2 ≤ L := hl a (List.mem_cons_self ..)
          have hstep :
              (if decide (1 ≤ a.2) then
                if (a.1.val + a.2) % L == v.val then
                  Option.map (fun pu => pu + a.2)
                    (((potStepN L arcsN)^[k] (initPotN L r.val)).getD a.1.val none)
                else if a.1.val == v.val then
                  Option.map (fun pw => pw - a.2)
                    (((potStepN L arcsN)^[k] (initPotN L r.val)).getD ((a.1.val + a.2) % L) none)
                else none
              else none) =
              (if 1 ≤ a.2 then
                if advFin hL a.1 a.2 = v then
                  (treePotStep hL arcs r k a.1).map (fun pu => pu + (a.2 : ℤ))
                else if a.1 = v then
                  (treePotStep hL arcs r k (advFin hL a.1 a.2)).map (fun pw => pw - (a.2 : ℤ))
                else none
              else none).map (fun z => (z + (L * L : ℤ)).toNat) := by
            by_cases hpos : 1 ≤ a.2
            · simp only [hpos, decide_true, ↓reduceIte]
              have hadv_eq : ((a.1.val + a.2) % L == v.val) = true ↔ advFin hL a.1 a.2 = v := by
                simp [advFin, Fin.ext_iff]
              by_cases h1 : advFin hL a.1 a.2 = v
              · have h1b : ((a.1.val + a.2) % L == v.val) = true := hadv_eq.mpr h1
                simp only [h1, h1b, ↓reduceIte, hprev a.1]
                cases hpu : treePotStep hL arcs r k a.1 with
                | none => rfl
                | some pu =>
                  obtain ⟨hlo, _⟩ := treePotStep_bound hL arcs harcs r k a.1 pu hpu
                  have hkLL : (k * L : ℤ) ≤ (L * L : ℤ) := by
                    have : k * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
                    exact_mod_cast this
                  simp only [Option.map_some, Option.some.injEq]
                  omega
              · have h1b : ((a.1.val + a.2) % L == v.val) = false :=
                  Bool.eq_false_iff.mpr (fun h => h1 (hadv_eq.mp h))
                simp only [h1, h1b, ↓reduceIte]
                by_cases h2 : a.1 = v
                · simp only [h2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                  have hprev_adv := hprev (advFin hL v a.2)
                  change ((potStepN L arcsN)^[k] (initPotN L r.val)).getD ((v.val + a.2) % L) none = _ at hprev_adv
                  rw [hprev_adv]
                  cases hpw : treePotStep hL arcs r k (advFin hL v a.2) with
                  | none => rfl
                  | some pw =>
                    obtain ⟨hlo, _⟩ := treePotStep_bound hL arcs harcs r k (advFin hL v a.2) pw hpw
                    have hk1LL : ((k + 1) * L : ℤ) ≤ (L * L : ℤ) := by
                      have : (k + 1) * L ≤ L * L := Nat.mul_le_mul_right L hkL
                      exact_mod_cast this
                    have haLz : (a.2 : ℤ) ≤ L := by exact_mod_cast haL
                    simp only [Option.map_some, Option.some.injEq]
                    have hnonneg : (0 : ℤ) ≤ pw - (a.2 : ℤ) + (L * L : ℤ) := by
                      have : (k * L : ℤ) + (L : ℤ) = ((k + 1) * L : ℤ) := by ring
                      linarith
                    omega
                · have h2b : (a.1.val == v.val) = false :=
                    beq_false_of_ne (fun h => h2 (Fin.ext h))
                  simp [h2, h2b]
            · simp [hpos]
          rw [hstep]
          cases hfz : (if 1 ≤ a.2 then
              if advFin hL a.1 a.2 = v then
                (treePotStep hL arcs r k a.1).map (fun pu => pu + (a.2 : ℤ))
              else if a.1 = v then
                (treePotStep hL arcs r k (advFin hL a.1 a.2)).map (fun pw => pw - (a.2 : ℤ))
              else none
            else none) with
          | none => exact ihtl (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          | some z => rfl
      exact hfs arcs harcs

private lemma int_ediv_natAbs_of_dvd {L : ℕ} (hL : 1 ≤ L) {d : ℤ} (hdvd : (L : ℤ) ∣ d) :
    (d / (L : ℤ)).natAbs = d.natAbs / L := by
  obtain ⟨q, rfl⟩ := hdvd
  have hL0 : (L : ℤ) ≠ 0 := by omega
  rw [Int.mul_ediv_cancel_left q hL0, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.mul_div_cancel_left _ (by omega)]

theorem hasUnitWindingL_eq_bool {L : ℕ} (hL : 1 ≤ L) (arcs : List (Fin L × ℕ))
    (harcs : ∀ a ∈ arcs, a.2 ≤ L) :
    hasUnitWindingL L (arcs.map (fun a => (a.1.val, a.2))) = hasUnitWindingBool hL arcs := by
  set arcsN := arcs.map (fun a => (a.1.val, a.2))
  unfold hasUnitWindingL hasUnitWindingBool
  have hfin : (List.range L).any (fun r => gcdEqOneL (arcsN.map (fundWindingN L (treePotN L arcsN r)))) =
      (List.finRange L).any (fun r => gcdEqOneL (arcsN.map (fundWindingN L (treePotN L arcsN r.val)))) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩, fun ⟨r, h⟩ => ⟨r.val, r.2, h⟩⟩
  rw [hfin, Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [gcdEqOneL_iff, beq_iff_eq]
  suffices hmap : arcsN.map (fundWindingN L (treePotN L arcsN r.val)) =
      arcs.map (fundWinding hL arcs r) by
    rw [hmap]
    unfold compWindingGcd
    have hfold : ∀ (l : List (Fin L × ℕ)),
        (l.map (fundWinding hL arcs r)).foldr Nat.gcd 0 =
        l.foldr (fun a acc => Nat.gcd (fundWinding hL arcs r a) acc) 0 := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih => simp [ih]
    rw [hfold]
  rw [List.map_map]
  refine List.map_congr_left fun a ha => ?_
  dsimp only [Function.comp_apply, fundWindingN, fundWinding]
  by_cases hpos : 1 ≤ a.2
  · simp only [hpos, decide_true, ↓reduceIte]
    have h1 := treePotN_iter_eq hL arcs harcs r L le_rfl a.1
    have h2 := treePotN_iter_eq hL arcs harcs r L le_rfl (advFin hL a.1 a.2)
    change (treePotN L arcsN r.val).getD a.1.val none = _ at h1
    change (treePotN L arcsN r.val).getD ((a.1.val + a.2) % L) none = _ at h2
    change Option.casesOn ((treePotN L arcsN r.val).getD a.1.val none) 0 _ =
      match treePotStep hL arcs r L a.1, treePotStep hL arcs r L (advFin hL a.1 a.2) with
      | some pu, some pv => ((pu + (a.2 : ℤ) - pv) / (L : ℤ)).natAbs
      | _, _ => 0
    rw [h1, h2]
    cases hpu : treePotStep hL arcs r L a.1 with
    | none => rfl
    | some pu =>
      cases hpv : treePotStep hL arcs r L (advFin hL a.1 a.2) with
      | none => rfl
      | some pv =>
        simp only [Option.map_some]
        obtain ⟨hlo_u, _⟩ := treePotStep_bound hL arcs harcs r L a.1 pu hpu
        obtain ⟨hlo_v, _⟩ := treePotStep_bound hL arcs harcs r L (advFin hL a.1 a.2) pv hpv
        have hpu_nn : (0 : ℤ) ≤ pu + (L * L : ℤ) := by omega
        have hpv_nn : (0 : ℤ) ≤ pv + (L * L : ℤ) := by omega
        have hspec_u := treePotStep_sound hL (𝒜 := arcs.toFinset)
          (fun x hx => List.mem_toFinset.mpr hx) r L a.1 pu hpu
        have hspec_v := treePotStep_sound hL (𝒜 := arcs.toFinset)
          (fun x hx => List.mem_toFinset.mpr hx) r L (advFin hL a.1 a.2) pv hpv
        obtain ⟨_, hcu⟩ := hspec_u
        obtain ⟨_, hcv⟩ := hspec_v
        have hmu := hcu.mod_eq
        have hmv := hcv.mod_eq
        have hdvd : (L : ℤ) ∣ (pu + (a.2 : ℤ) - pv) := by
          rw [Int.dvd_iff_emod_eq_zero]
          have h1m : ((r.val : ℤ) + pu + (a.2 : ℤ)) % (L : ℤ) =
              ((r.val : ℤ) + pv) % (L : ℤ) := by
            rw [Int.add_emod, hmu, ← Int.add_emod]
            simpa [advFin] using hmv.symm
          have hdiff : ((r.val : ℤ) + pu + (a.2 : ℤ) - ((r.val : ℤ) + pv)) % (L : ℤ) = 0 := by
            rw [Int.sub_emod, h1m, sub_self, Int.zero_emod]
          have heq : (r.val : ℤ) + pu + (a.2 : ℤ) - ((r.val : ℤ) + pv) = pu + (a.2 : ℤ) - pv := by ring
          rwa [heq] at hdiff
        rw [int_ediv_natAbs_of_dvd hL hdvd]
        split_ifs with hle <;> (simp only [decide_eq_true_eq] at hle; congr 1; omega)
  · simp [hpos]

end WindingAgreement

end WindingPrimrec

/-! ## 2. `PGCode` Recognizers for Markovian `cycleDAG L` & Confounded `cycleDAG_conf L` -/

section CycleRecognizer

/-- Directed edge predicate of `cycleDAG L` on raw naturals (`0 → 1 → ⋯ → L` and `0 → L`). -/
def cycleDirN (L u v : ℕ) : Bool :=
  (v == u + 1) || (u == 0 && v == L)

theorem cycleDir_iff_N (L : ℕ) (u v : Fin (L + 1)) :
    cycleDir L u v ↔ cycleDirN L u.val v.val = true := by
  simp [cycleDir, cycleDirN]

/-- The edge relation of `codeGraph n E _` matches `cycleDir (n - 1)`. -/
def cycleEdgesOK (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v =>
    decide (dirL E u v = cycleDirN (n - 1) u v)

/-- List-level `cycleBlockArcP L i j`. -/
def cycleBlockArcPL (L i j : ℕ) : List ℕ :=
  (List.range (L + 1)).filter fun v =>
    if decide (i < j) then decide (i < v) && decide (v ≤ j)
    else decide (i < v) || decide (v ≤ j)

/-- List-level `cycleBlockArcX L i j`. -/
def cycleBlockArcXL (L i j : ℕ) : List ℕ :=
  if decide (i < j) then [j] else [j, L]

/-- List-level `Y`-set `univ \ cycleBlockArcP L i j`. -/
def cycleBlockArcYL (L i j : ℕ) : List ℕ :=
  complL (L + 1) (cycleBlockArcPL L i j)

/-- Whether premise `p` is semantically equal to `cycleBlockArcQuery L i j` for some `i ≠ j < L`. -/
def isCycleArcPrem (L : ℕ) (p : List ℕ × List ℕ) : Bool :=
  (List.range L).any fun i => (List.range L).any fun j =>
    decide (i ≠ j) &&
    setEqL (L + 1) p.1 (cycleBlockArcXL L i j) &&
    setEqL (L + 1) p.2 (cycleBlockArcYL L i j)

/-- Arc length `cycleArcLen i j` on raw naturals. -/
def cycleArcLenN (L i j : ℕ) : ℕ :=
  if decide (i < j) then j - i else L - i + j

/-- Common cycle structure check (everything except latents): `n ≥ 3` (`L = n - 1 ≥ 2`),
directed edges match `cycleDir L`, every premise is a valid `cycleBlockArcQuery L i j` (`i ≠ j`),
and target is `({L}, ∅)`. -/
def isCycleBaseB (c : PGCode) : Bool :=
  decide (3 ≤ c.1) &&
  cycleEdgesOK c.1 c.2.1 &&
  c.2.2.2.1.all (isCycleArcPrem (c.1 - 1)) &&
  setEqL c.1 c.2.2.2.2.1 [c.1 - 1] &&
  setEqL c.1 c.2.2.2.2.2 []

/-- Whether `codeLatents n Lv` encodes the single bidirected edge `0 ↔ n - 1` (in either order). -/
def isConf0LLatent (n : ℕ) (Lv : List (ℕ × ℕ)) : Bool :=
  let cl := codeLatents n Lv
  decide (cl.length = 1) &&
  (cl.all fun p => (p.1 == 0 && p.2 == n - 1) || (p.1 == n - 1 && p.2 == 0))

/-- Recognizer for Markovian `cycleDAG L` codes (`L ≥ 2`, arbitrary arc set `𝒜`). -/
def isCycleDAGCodeB (c : PGCode) : Bool :=
  isCycleBaseB c && decide ((codeLatents c.1 c.2.2.1).length = 0)

/-- Recognizer for Confounded `cycleDAG_conf L` (`0 ↔ L`) codes (`L ≥ 2`, arbitrary arc set `𝒜`). -/
def isCycleConfDAGCodeB (c : PGCode) : Bool :=
  isCycleBaseB c && isConf0LLatent c.1 c.2.2.1

/-- Recognizer for either Markovian `cycleDAG L` or Confounded `cycleDAG_conf L`. -/
def isAnyCycleCodeB (c : PGCode) : Bool :=
  isCycleDAGCodeB c || isCycleConfDAGCodeB c

def IsCycleDAGCode (c : PGCode) : Prop := isCycleDAGCodeB c = true
def IsCycleConfDAGCode (c : PGCode) : Prop := isCycleConfDAGCodeB c = true
def IsAnyCycleCode (c : PGCode) : Prop := isAnyCycleCodeB c = true

/-- Read the list of `(i, cycleArcLenN L i j)` arcs encoded by a cycle code `c`. -/
def readCycleArcs (c : PGCode) : List (ℕ × ℕ) :=
  let L := c.1 - 1
  (((List.range L).flatMap fun i =>
    (List.range L).map fun j => (i, j)).filter fun ij =>
      decide (ij.1 ≠ ij.2) &&
      c.2.2.2.1.any fun p =>
        setEqL (L + 1) p.1 (cycleBlockArcXL L ij.1 ij.2) &&
        setEqL (L + 1) p.2 (cycleBlockArcYL L ij.1 ij.2)).map
    fun ij => (ij.1, cycleArcLenN L ij.1 ij.2)

/-! ### `Primrec` proofs for the cycle recognizers and arc reader -/

section RecPrimrec

variable {α : Type} [Primcodable α]

private theorem primrec_cycleDirN {L u v : α → ℕ}
    (hL : Primrec L) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => cycleDirN (L x) (u x) (v x) :=
  Primrec.or.comp
    (Primrec.beq.comp hv (Primrec.nat_add.comp hu (Primrec.const 1)))
    (Primrec.and.comp (Primrec.beq.comp hu (Primrec.const 0)) (Primrec.beq.comp hv hL))

private theorem primrec_cycleEdgesOK {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    (hn : Primrec n) (hE : Primrec E) :
    Primrec fun x => cycleEdgesOK (n x) (E x) := by
  unfold cycleEdgesOK
  refine Primrec.list_all (Primrec.list_range.comp hn) ?_
  refine Primrec.list_all (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
  have hdir := primrec_dirL (hE.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hcd := primrec_cycleDirN
    (Primrec.nat_sub.comp (hn.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 1))
    (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact Primrec.eq.decide.comp hdir hcd

private theorem primrec_cycleBlockArcPL {L i j : α → ℕ}
    (hL : Primrec L) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => cycleBlockArcPL (L x) (i x) (j x) := by
  unfold cycleBlockArcPL
  refine primrec_list_filter (Primrec.list_range.comp (Primrec.nat_add.comp hL (Primrec.const 1))) ?_
  have hi' : Primrec (fun p : α × ℕ => i p.1) := hi.comp Primrec.fst
  have hj' : Primrec (fun p : α × ℕ => j p.1) := hj.comp Primrec.fst
  have hv : Primrec (fun p : α × ℕ => p.2) := Primrec.snd
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_lt.decide.comp hi' hj') (Primrec.const true))
    (Primrec.and.comp (Primrec.nat_lt.decide.comp hi' hv) (Primrec.nat_le.decide.comp hv hj'))
    (Primrec.or.comp (Primrec.nat_lt.decide.comp hi' hv) (Primrec.nat_le.decide.comp hv hj'))

private theorem primrec_cycleBlockArcXL {L i j : α → ℕ}
    (hL : Primrec L) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => cycleBlockArcXL (L x) (i x) (j x) := by
  unfold cycleBlockArcXL
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.nat_lt.decide.comp hi hj) (Primrec.const true))
    (Primrec.list_cons.comp hj (Primrec.const []))
    (Primrec.list_cons.comp hj (Primrec.list_cons.comp hL (Primrec.const [])))

private theorem primrec_cycleBlockArcYL {L i j : α → ℕ}
    (hL : Primrec L) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => cycleBlockArcYL (L x) (i x) (j x) :=
  primrec_complL (Primrec.nat_add.comp hL (Primrec.const 1)) (primrec_cycleBlockArcPL hL hi hj)

private theorem primrec_isCycleArcPrem {L : α → ℕ} {p : α → List ℕ × List ℕ}
    (hL : Primrec L) (hp : Primrec p) :
    Primrec fun x => isCycleArcPrem (L x) (p x) := by
  unfold isCycleArcPrem
  refine Primrec.list_any (Primrec.list_range.comp hL) ?_
  refine Primrec.list_any (Primrec.list_range.comp (hL.comp Primrec.fst)) ?_
  have hL' : Primrec (fun q : (α × ℕ) × ℕ => L q.1.1) := hL.comp (Primrec.fst.comp Primrec.fst)
  have hL1 : Primrec (fun q : (α × ℕ) × ℕ => L q.1.1 + 1) := Primrec.nat_add.comp hL' (Primrec.const 1)
  have hi : Primrec (fun q : (α × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun q : (α × ℕ) × ℕ => q.2) := Primrec.snd
  have hp1 : Primrec (fun q : (α × ℕ) × ℕ => (p q.1.1).1) :=
    Primrec.fst.comp (hp.comp (Primrec.fst.comp Primrec.fst))
  have hp2 : Primrec (fun q : (α × ℕ) × ℕ => (p q.1.1).2) :=
    Primrec.snd.comp (hp.comp (Primrec.fst.comp Primrec.fst))
  have hne : Primrec (fun q : (α × ℕ) × ℕ => decide (q.1.2 ≠ q.2)) :=
    (Primrec.not.comp (Primrec.eq.decide.comp hi hj)).of_eq fun q => by simp
  exact Primrec.and.comp
    (Primrec.and.comp hne (primrec_setEqL hL1 hp1 (primrec_cycleBlockArcXL hL' hi hj)))
    (primrec_setEqL hL1 hp2 (primrec_cycleBlockArcYL hL' hi hj))

private theorem primrec_isCycleBaseB : Primrec isCycleBaseB := by
  unfold isCycleBaseB
  have h3 : Primrec (fun c : PGCode => decide (3 ≤ c.1)) :=
    Primrec.nat_le.decide.comp (Primrec.const 3) primrec_codeN
  have hLm : Primrec (fun c : PGCode => c.1 - 1) :=
    Primrec.nat_sub.comp primrec_codeN (Primrec.const 1)
  have hE := primrec_cycleEdgesOK primrec_codeN primrec_codeE
  have hPstep : Primrec₂ (fun (c : PGCode) (p : List ℕ × List ℕ) => isCycleArcPrem (c.1 - 1) p) :=
    primrec_isCycleArcPrem (hLm.comp Primrec.fst) Primrec.snd
  have hP := Primrec.list_all primrec_codeD hPstep
  have hX := primrec_setEqL primrec_codeN primrec_codeX
    (Primrec.list_cons.comp hLm (Primrec.const []))
  have hY := primrec_setEqL primrec_codeN primrec_codeY (Primrec.const [])
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h3 hE) hP) hX) hY

private theorem primrec_isConf0LLatent : Primrec (fun c : PGCode => isConf0LLatent c.1 c.2.2.1) := by
  unfold isConf0LLatent
  have hcl := primrec_codeLatents primrec_codeN primrec_codeL
  have hlen : Primrec (fun c : PGCode => decide ((codeLatents c.1 c.2.2.1).length = 1)) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp hcl) (Primrec.const 1)
  have hLm : Primrec (fun p : PGCode × (ℕ × ℕ) => p.1.1 - 1) :=
    Primrec.nat_sub.comp (primrec_codeN.comp Primrec.fst) (Primrec.const 1)
  have hp1 : Primrec (fun p : PGCode × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hp2 : Primrec (fun p : PGCode × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hallStep : Primrec₂ (fun (c : PGCode) (p : ℕ × ℕ) =>
      (p.1 == 0 && p.2 == c.1 - 1) || (p.1 == c.1 - 1 && p.2 == 0)) :=
    Primrec.or.comp
      (Primrec.and.comp (Primrec.beq.comp hp1 (Primrec.const 0)) (Primrec.beq.comp hp2 hLm))
      (Primrec.and.comp (Primrec.beq.comp hp1 hLm) (Primrec.beq.comp hp2 (Primrec.const 0)))
  have hall := Primrec.list_all hcl hallStep
  exact Primrec.and.comp hlen hall

theorem isCycleDAGCodeB_primrec : Primrec isCycleDAGCodeB := by
  unfold isCycleDAGCodeB
  have hlat : Primrec (fun c : PGCode => decide ((codeLatents c.1 c.2.2.1).length = 0)) :=
    Primrec.eq.decide.comp (Primrec.list_length.comp (primrec_codeLatents primrec_codeN primrec_codeL))
      (Primrec.const 0)
  exact Primrec.and.comp primrec_isCycleBaseB hlat

theorem isCycleConfDAGCodeB_primrec : Primrec isCycleConfDAGCodeB :=
  Primrec.and.comp primrec_isCycleBaseB primrec_isConf0LLatent

theorem isAnyCycleCodeB_primrec : Primrec isAnyCycleCodeB :=
  Primrec.or.comp isCycleDAGCodeB_primrec isCycleConfDAGCodeB_primrec

instance (c : PGCode) : Decidable (IsCycleDAGCode c) := by unfold IsCycleDAGCode; infer_instance
instance (c : PGCode) : Decidable (IsCycleConfDAGCode c) := by unfold IsCycleConfDAGCode; infer_instance
instance (c : PGCode) : Decidable (IsAnyCycleCode c) := by unfold IsAnyCycleCode; infer_instance

theorem isCycleDAGCode_computablePred : ComputablePred IsCycleDAGCode :=
  ⟨fun _ => inferInstance, isCycleDAGCodeB_primrec.to_comp.of_eq fun c => by simp [IsCycleDAGCode]⟩

theorem isCycleConfDAGCode_computablePred : ComputablePred IsCycleConfDAGCode :=
  ⟨fun _ => inferInstance, isCycleConfDAGCodeB_primrec.to_comp.of_eq fun c => by simp [IsCycleConfDAGCode]⟩

theorem isAnyCycleCode_computablePred : ComputablePred IsAnyCycleCode :=
  ⟨fun _ => inferInstance, isAnyCycleCodeB_primrec.to_comp.of_eq fun c => by simp [IsAnyCycleCode]⟩

private theorem primrec_list_flatMap {β γ : Type} [Primcodable β] [Primcodable γ]
    {xs : α → List β} {f : α → β → List γ} (hxs : Primrec xs) (hf : Primrec₂ f) :
    Primrec fun a => (xs a).flatMap (f a) := by
  have h : (fun a => (xs a).flatMap (f a)) =
      (fun a => ((xs a).map (f a)).foldl (· ++ ·) []) := by
    funext a
    have hfold : ∀ (l : List (List γ)) (acc : List γ),
        l.foldl (· ++ ·) acc = acc ++ l.flatten := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons hd tl ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
    simp [List.flatMap, hfold]
  rw [h]
  have happ : Primrec₂ (fun (_ : α) (q : List γ × List γ) => q.1 ++ q.2) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldl (Primrec.list_map hxs hf) (Primrec.const []) happ

theorem readCycleArcs_primrec : Primrec readCycleArcs := by
  unfold readCycleArcs
  have hL : Primrec (fun c : PGCode => c.1 - 1) :=
    Primrec.nat_sub.comp primrec_codeN (Primrec.const 1)
  have hpairs : Primrec (fun c : PGCode =>
      (List.range (c.1 - 1)).flatMap fun i => (List.range (c.1 - 1)).map fun j => (i, j)) :=
    primrec_list_flatMap (Primrec.list_range.comp hL)
      (Primrec.list_map (Primrec.list_range.comp (hL.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
  have hfilt : Primrec (fun c : PGCode =>
      ((List.range (c.1 - 1)).flatMap fun i => (List.range (c.1 - 1)).map fun j => (i, j)).filter
        fun ij => decide (ij.1 ≠ ij.2) &&
          c.2.2.2.1.any fun p =>
            setEqL (c.1 - 1 + 1) p.1 (cycleBlockArcXL (c.1 - 1) ij.1 ij.2) &&
            setEqL (c.1 - 1 + 1) p.2 (cycleBlockArcYL (c.1 - 1) ij.1 ij.2)) := by
    refine primrec_list_filter hpairs ?_
    have hi : Primrec (fun q : PGCode × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
    have hj : Primrec (fun q : PGCode × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
    have hne : Primrec (fun q : PGCode × (ℕ × ℕ) => decide (q.2.1 ≠ q.2.2)) :=
      (Primrec.not.comp (Primrec.eq.decide.comp hi hj)).of_eq fun q => by simp
    refine Primrec.and.comp hne ?_
    refine Primrec.list_any (primrec_codeD.comp Primrec.fst) ?_
    have hL' : Primrec (fun r : (PGCode × (ℕ × ℕ)) × (List ℕ × List ℕ) => r.1.1.1 - 1) :=
      hL.comp (Primrec.fst.comp Primrec.fst)
    have hL1 : Primrec (fun r : (PGCode × (ℕ × ℕ)) × (List ℕ × List ℕ) => r.1.1.1 - 1 + 1) :=
      Primrec.nat_add.comp hL' (Primrec.const 1)
    have hi' : Primrec (fun r : (PGCode × (ℕ × ℕ)) × (List ℕ × List ℕ) => r.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hj' : Primrec (fun r : (PGCode × (ℕ × ℕ)) × (List ℕ × List ℕ) => r.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hp1 : Primrec (fun r : (PGCode × (ℕ × ℕ)) × (List ℕ × List ℕ) => r.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hp2 : Primrec (fun r : (PGCode × (ℕ × ℕ)) × (List ℕ × List ℕ) => r.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec.and.comp
      (primrec_setEqL hL1 hp1 (primrec_cycleBlockArcXL hL' hi' hj'))
      (primrec_setEqL hL1 hp2 (primrec_cycleBlockArcYL hL' hi' hj'))
  refine Primrec.list_map hfilt ?_
  have hL' : Primrec (fun q : PGCode × (ℕ × ℕ) => q.1.1 - 1) := hL.comp Primrec.fst
  have hi : Primrec (fun q : PGCode × (ℕ × ℕ) => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : PGCode × (ℕ × ℕ) => q.2.2) := Primrec.snd.comp Primrec.snd
  have hlen : Primrec (fun q : PGCode × (ℕ × ℕ) => cycleArcLenN (q.1.1 - 1) q.2.1 q.2.2) := by
    unfold cycleArcLenN
    exact Primrec.ite
      (Primrec.eq.comp (Primrec.nat_lt.decide.comp hi hj) (Primrec.const true))
      (Primrec.nat_sub.comp hj hi)
      (Primrec.nat_add.comp (Primrec.nat_sub.comp hL' hi) hj)
  exact Primrec.pair hi hlen

end RecPrimrec

end CycleRecognizer

/-! ## 3. Semantic Bridge, `cycleCalculus`, and Unconditional `Δ₁⁰` Decidability -/

section SemanticBridge

private lemma codeFinset_cycleBlockArcPL (L : ℕ) (i j : Fin L) :
    codeFinset (L + 1) (cycleBlockArcPL L i.val j.val) = cycleBlockArcP L i j := by
  ext v
  simp only [codeFinset, cycleBlockArcPL, cycleBlockArcP, Finset.mem_filter, Finset.mem_univ,
    true_and, List.mem_filter, List.mem_range, v.2, decide_eq_true_eq]
  split_ifs <;> simp

private lemma codeFinset_cycleBlockArcXL (L : ℕ) (i j : Fin L) :
    codeFinset (L + 1) (cycleBlockArcXL L i.val j.val) = cycleBlockArcX L i j := by
  ext v
  by_cases hlt : i.val < j.val
  · simp [codeFinset, cycleBlockArcXL, cycleBlockArcX, hlt, Fin.ext_iff]
  · simp [codeFinset, cycleBlockArcXL, cycleBlockArcX, cycleSink, hlt, Fin.ext_iff]

private lemma codeFinset_cycleBlockArcYL (L : ℕ) (i j : Fin L) :
    codeFinset (L + 1) (cycleBlockArcYL L i.val j.val) = Finset.univ \ cycleBlockArcP L i j := by
  rw [cycleBlockArcYL, codeFinset_complL, codeFinset_cycleBlockArcPL]

/-- Extract the arc set `𝒜 ⊆ Fin L × Fin L` from a cycle code `c` with `c.1 = L + 1`. -/
private def codeArcSet (L : ℕ) (c : PGCode) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun ij =>
    ij.1 ≠ ij.2 ∧
    c.2.2.2.1.any (fun p =>
      setEqL (L + 1) p.1 (cycleBlockArcXL L ij.1.val ij.2.val) &&
      setEqL (L + 1) p.2 (cycleBlockArcYL L ij.1.val ij.2.val)) = true

private lemma cycleBase_parts {c : PGCode} (hb : isCycleBaseB c = true) :
    let L := c.1 - 1
    2 ≤ L ∧ L + 1 = c.1 ∧
    (∀ u v : Fin c.1, (codeGraph c.1 c.2.1 c.2.2.1).dir u v ↔ cycleDirN L u.val v.val = true) ∧
    (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset =
      (codeArcSet L c).image (fun p =>
        (codeFinset c.1 (cycleBlockArcXL L p.1.val p.2.val),
         codeFinset c.1 (cycleBlockArcYL L p.1.val p.2.val))) ∧
    (∀ v : Fin c.1, v ∈ codeFinset c.1 c.2.2.2.2.1 ↔ v.val = L) ∧
    codeFinset c.1 c.2.2.2.2.2 = ∅ := by
  simp only [isCycleBaseB, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨h3, hE⟩, hP⟩, hX⟩, hY⟩ := hb
  set L := c.1 - 1 with hLdef
  have hL2 : 2 ≤ L := by omega
  have hL1 : L + 1 = c.1 := by omega
  refine ⟨hL2, hL1, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [cycleEdgesOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hE
    have heq := hE u.val u.2 v.val v.2
    change u.val < v.val ∧ (u.val, v.val) ∈ c.2.1 ↔ cycleDirN L u.val v.val = true
    rw [← dirL_eq_true, heq]
  · ext q
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, codeArcSet, Finset.mem_filter,
      Finset.mem_univ, true_and, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [List.all_eq_true, isCycleArcPrem, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨i, hi, j, hj, ⟨hne, hpx⟩, hpy⟩ := hP p hp
      refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ⟨fun h => hne (congrArg Fin.val h), ⟨p, hp, hpx, hpy⟩⟩, ?_⟩
      have h1 : codeFinset c.1 p.1 = codeFinset c.1 (cycleBlockArcXL L i j) := by
        rw [← hL1]; exact (setEqL_iff (L + 1) p.1 (cycleBlockArcXL L i j)).mp hpx
      have h2 : codeFinset c.1 p.2 = codeFinset c.1 (cycleBlockArcYL L i j) := by
        rw [← hL1]; exact (setEqL_iff (L + 1) p.2 (cycleBlockArcYL L i j)).mp hpy
      exact Prod.ext h1.symm h2.symm
    · rintro ⟨⟨i, j⟩, ⟨_, ⟨p, hp, hpx, hpy⟩⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      have h1 : codeFinset c.1 p.1 = codeFinset c.1 (cycleBlockArcXL L i.val j.val) := by
        rw [← hL1]; exact (setEqL_iff (L + 1) p.1 (cycleBlockArcXL L i.val j.val)).mp hpx
      have h2 : codeFinset c.1 p.2 = codeFinset c.1 (cycleBlockArcYL L i.val j.val) := by
        rw [← hL1]; exact (setEqL_iff (L + 1) p.2 (cycleBlockArcYL L i.val j.val)).mp hpy
      exact Prod.ext h1 h2
  · intro v
    have hEq := (setEqL_iff c.1 c.2.2.2.2.1 [L]).mp hX
    rw [hEq]; simp [codeFinset]
  · have hEq := (setEqL_iff c.1 c.2.2.2.2.2 []).mp hY
    rw [hEq]; ext v; simp [codeFinset]

private lemma readCycleArcs_eq_map {c : PGCode} (_h3 : 3 ≤ c.1) :
    let L := c.1 - 1
    let arcsFin : List (Fin L × ℕ) :=
      (((List.finRange L).flatMap fun i =>
        (List.finRange L).map fun j => (i, j)).filter fun ij =>
          decide (ij.1.val ≠ ij.2.val) &&
          c.2.2.2.1.any fun p =>
            setEqL (L + 1) p.1 (cycleBlockArcXL L ij.1.val ij.2.val) &&
            setEqL (L + 1) p.2 (cycleBlockArcYL L ij.1.val ij.2.val)).map
        fun ij => (ij.1, cycleArcLen ij.1 ij.2)
    readCycleArcs c = arcsFin.map (fun a => (a.1.val, a.2)) ∧
    (∀ a ∈ arcsFin, a.2 ≤ L) ∧
    (∀ a, a ∈ arcsFin ↔ a ∈ arcPairsToArcs L (codeArcSet L c)) := by
  set L := c.1 - 1
  set pred : ℕ × ℕ → Bool := fun ij =>
    decide (ij.1 ≠ ij.2) &&
    c.2.2.2.1.any fun p =>
      setEqL (L + 1) p.1 (cycleBlockArcXL L ij.1 ij.2) &&
      setEqL (L + 1) p.2 (cycleBlockArcYL L ij.1 ij.2)
  set pairsFin : List (Fin L × Fin L) :=
    (List.finRange L).flatMap fun i => (List.finRange L).map fun j => (i, j)
  set pairsN : List (ℕ × ℕ) :=
    (List.range L).flatMap fun i => (List.range L).map fun j => (i, j)
  have hfr : (List.finRange L).map Fin.val = List.range L := by
    apply List.ext_getElem <;> simp
  have hpairs_map : pairsFin.map (fun ij => (ij.1.val, ij.2.val)) = pairsN := by
    dsimp only [pairsFin, pairsN]
    rw [List.map_flatMap, ← hfr, List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.map_map, List.map_map]
    rfl
  set filtFin := pairsFin.filter (fun ij => pred (ij.1.val, ij.2.val))
  set arcsFin := filtFin.map (fun ij => (ij.1, cycleArcLen ij.1 ij.2))
  have hfilt_eq : pairsN.filter pred = filtFin.map (fun ij => (ij.1.val, ij.2.val)) := by
    rw [← hpairs_map, List.filter_map]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (pairsN.filter pred).map (fun ij => (ij.1, cycleArcLenN L ij.1 ij.2)) =
      arcsFin.map (fun a => (a.1.val, a.2))
    rw [hfilt_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun ij _ => ?_
    simp [cycleArcLenN, cycleArcLen]
  · intro a ha
    rw [List.mem_map] at ha
    obtain ⟨ij, hij, rfl⟩ := ha
    rw [List.mem_filter] at hij
    have hne : ij.1 ≠ ij.2 := by
      have h1 := ((Bool.and_eq_true _ _).mp hij.2).1
      simp only [decide_eq_true_eq] at h1
      exact fun h => h1 (congrArg Fin.val h)
    exact le_of_lt (cycleArcLen_lt hne)
  · intro a
    simp only [arcPairsToArcs, codeArcSet, List.mem_map, List.mem_filter, List.mem_flatMap,
      List.mem_finRange, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨_, hne, hany⟩, rfl⟩
      exact ⟨(i, j), ⟨fun h => hne (congrArg Fin.val h), hany⟩, rfl⟩
    · rintro ⟨⟨i, j⟩, ⟨hne, hany⟩, rfl⟩
      exact ⟨(i, j), ⟨⟨i, j, rfl⟩, fun h => hne (Fin.ext h), hany⟩, rfl⟩

/-- Exact identifiability bridge for Markovian `cycleDAG L` codes. -/
theorem cycleCode_PGIdentifiable_iff {c : PGCode} (hc : IsCycleDAGCode c) :
    PGIdentifiableCode c ↔ hasUnitWindingL (c.1 - 1) (readCycleArcs c) = true := by
  simp only [IsCycleDAGCode, isCycleDAGCodeB, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hb, hlat0⟩ := hc
  obtain ⟨hL2, hL1, hdir, h𝒟, hX, hY⟩ := cycleBase_parts hb
  set L := c.1 - 1 with hLdef
  have h3 : 3 ≤ c.1 := by omega
  obtain ⟨harcs_map, harcs_le, harcs_iff⟩ := readCycleArcs_eq_map h3
  set 𝒜 := codeArcSet L c
  have h𝒜_ne : ∀ p ∈ 𝒜, p.1 ≠ p.2 := fun p hp => (Finset.mem_filter.mp hp).2.1
  let eV : Fin (L + 1) ≃ Fin c.1 := finCongr hL1
  let eU : Empty ≃ Fin (codeLatents c.1 c.2.2.1).length :=
    { toFun := Empty.elim
      invFun := fun i => absurd i.2 (by omega)
      left_inv := fun u => u.elim
      right_inv := fun i => absurd i.2 (by omega) }
  let iso : GraphIso (cycleDAG L (by omega)) c.toInstance.G :=
    { eV := eV
      eU := eU
      dir_iff := fun a b => by
        change (codeGraph c.1 c.2.1 c.2.2.1).dir (eV a) (eV b) ↔ cycleDir L a b
        rw [hdir (eV a) (eV b), cycleDir_iff_N]
        simp [eV]
      child₁ := fun u => u.elim
      child₂ := fun u => u.elim }
  have hpg : PGIdentifiableCode c ↔
      PGIdentifiable (cycleDAG L (by omega))
        (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ := by
    refine PGIdentifiable_iff_of_iso iso ?_ ?_ ?_ ?_
    · intro p' hp'
      change p' ∈ (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset at hp'
      rw [h𝒟] at hp'
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp'
      refine ⟨cycleBlockArcQuery L i j, Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩, ?_, ?_⟩
      · intro v
        change eV v ∈ codeFinset c.1 (cycleBlockArcXL L i.val j.val) ↔ v ∈ cycleBlockArcX L i j
        rw [← codeFinset_cycleBlockArcXL]
        simp [codeFinset, eV]
      · intro v
        change eV v ∈ codeFinset c.1 (cycleBlockArcYL L i.val j.val) ↔ v ∈ Finset.univ \ cycleBlockArcP L i j
        rw [← codeFinset_cycleBlockArcYL]
        simp [codeFinset, eV]
    · intro p hp
      obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨(codeFinset c.1 (cycleBlockArcXL L i.val j.val),
               codeFinset c.1 (cycleBlockArcYL L i.val j.val)), ?_, ?_, ?_⟩
      · change _ ∈ (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset
        rw [h𝒟]; exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
      · intro v
        change eV v ∈ codeFinset c.1 (cycleBlockArcXL L i.val j.val) ↔ v ∈ cycleBlockArcX L i j
        rw [← codeFinset_cycleBlockArcXL]
        simp [codeFinset, eV]
      · intro v
        change eV v ∈ codeFinset c.1 (cycleBlockArcYL L i.val j.val) ↔ v ∈ Finset.univ \ cycleBlockArcP L i j
        rw [← codeFinset_cycleBlockArcYL]
        simp [codeFinset, eV]
    · intro v
      change eV v ∈ codeFinset c.1 c.2.2.2.2.1 ↔ v ∈ ({cycleSink L} : Finset (Fin (L + 1)))
      rw [hX (eV v)]
      simp [eV, cycleSink, Fin.ext_iff]
    · intro v
      change eV v ∈ codeFinset c.1 c.2.2.2.2.2 ↔ v ∈ (∅ : Finset (Fin (L + 1)))
      rw [hY]; simp
  rw [hpg, cycleDAG_PGIdentifiable_iff_bool L hL2 𝒜 h𝒜_ne _ harcs_iff, harcs_map,
    hasUnitWindingL_eq_bool (by omega) _ harcs_le]

/-- Exact identifiability bridge for Confounded `cycleDAG_conf L` (`0 ↔ L`) codes. -/
theorem cycleConfCode_PGIdentifiable_iff {c : PGCode} (hc : IsCycleConfDAGCode c) :
    PGIdentifiableCode c ↔ hasUnitWindingL (c.1 - 1) (readCycleArcs c) = true := by
  simp only [IsCycleConfDAGCode, isCycleConfDAGCodeB, isConf0LLatent, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
  obtain ⟨hb, hlat1, hlat_pair⟩ := hc
  obtain ⟨hL2, hL1, hdir, h𝒟, hX, hY⟩ := cycleBase_parts hb
  set L := c.1 - 1 with hLdef
  have h3 : 3 ≤ c.1 := by omega
  obtain ⟨harcs_map, harcs_le, harcs_iff⟩ := readCycleArcs_eq_map h3
  set 𝒜 := codeArcSet L c
  have h𝒜_ne : ∀ p ∈ 𝒜, p.1 ≠ p.2 := fun p hp => (Finset.mem_filter.mp hp).2.1
  let eV : Fin (L + 1) ≃ Fin c.1 := finCongr hL1
  let eU : Unit ≃ Fin (codeLatents c.1 c.2.2.1).length :=
    { toFun := fun _ => ⟨0, by omega⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun i => Fin.ext (by omega) }
  have hp0 := hlat_pair ((codeLatents c.1 c.2.2.1)[0]'(by omega)) (List.getElem_mem (by omega))
  have hpg : PGIdentifiableCode c ↔
      PGIdentifiable (cycleDAG_conf L (by omega))
        (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ := by
    have hconf_swap : ∀ (G₁ : SemiMarkovianGraph (Fin (L + 1)) Unit),
        G₁.dir = (cycleDAG_conf L (by omega)).dir →
        (∀ u v, G₁.uHasChild u v ↔ (cycleDAG_conf L (by omega)).uHasChild u v) →
        (PGIdentifiable G₁ (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ ↔
         PGIdentifiable (cycleDAG_conf L (by omega))
           (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅) := by
      intro G₁ hd hu
      have tr : ∀ {G_a G_b : SemiMarkovianGraph (Fin (L + 1)) Unit},
          G_a.dir = G_b.dir →
          (∀ u v, G_a.uHasChild u v ↔ G_b.uHasChild u v) →
          ∀ {D : ObsDomain (Fin (L + 1))} (M : CausalModel G_a D),
            ∃ M' : CausalModel G_b D,
              (M'.IsPositive ↔ M.IsPositive) ∧ ∀ X Y obs, M'.QXY X Y obs = M.QXY X Y obs := by
        intro G_a G_b hda hua D M
        refine ⟨{
          DomU := M.DomU, finU := M.finU, decU := M.decU, nonemptyU := M.nonemptyU,
          pU := M.pU, pU_nonneg := M.pU_nonneg, pU_sum_one := M.pU_sum_one,
          pV := M.pV, pV_nonneg := M.pV_nonneg, pV_sum_one := M.pV_sum_one,
          pV_local := fun v o1 o2 l1 l2 hv hp hl =>
            M.pV_local v o1 o2 l1 l2 hv (fun w hw => hp w (by rw [← hda]; exact hw))
              (fun u hlu => hl u ((hua u v).mp hlu))
        }, Iff.rfl, fun _ _ _ => rfl⟩
      constructor
      · intro hID D M₁ M₂ h1 h2 heq obs
        obtain ⟨M₁', hp1, hq1⟩ := tr hd.symm (fun u v => (hu u v).symm) M₁
        obtain ⟨M₂', hp2, hq2⟩ := tr hd.symm (fun u v => (hu u v).symm) M₂
        rw [← hq1, ← hq2]
        exact hID D M₁' M₂' (hp1.mpr h1) (hp2.mpr h2)
          (fun p hp o => by rw [hq1, hq2]; exact heq p hp o) obs
      · intro hID D M₁ M₂ h1 h2 heq obs
        obtain ⟨M₁', hp1, hq1⟩ := tr hd hu M₁
        obtain ⟨M₂', hp2, hq2⟩ := tr hd hu M₂
        rw [← hq1, ← hq2]
        exact hID D M₁' M₂' (hp1.mpr h1) (hp2.mpr h2)
          (fun p hp o => by rw [hq1, hq2]; exact heq p hp o) obs
    let G₁ : SemiMarkovianGraph (Fin (L + 1)) Unit :=
      { dir := (cycleDAG_conf L (by omega)).dir
        decDir := (cycleDAG_conf L (by omega)).decDir
        acyclic := (cycleDAG_conf L (by omega)).acyclic
        uChild₁ := fun _ => eV.symm (c.toInstance.G.uChild₁ (eU ()))
        uChild₂ := fun _ => eV.symm (c.toInstance.G.uChild₂ (eU ()))
        uChild_ne := fun _ h => c.toInstance.G.uChild_ne (eU ()) (eV.symm.injective h) }
    let iso : GraphIso G₁ c.toInstance.G :=
      { eV := eV
        eU := eU
        dir_iff := fun a b => by
          change (codeGraph c.1 c.2.1 c.2.2.1).dir (eV a) (eV b) ↔ cycleDir L a b
          rw [hdir (eV a) (eV b), cycleDir_iff_N]
          simp [eV]
        child₁ := fun u => by cases u; exact (eV.apply_symm_apply _).symm
        child₂ := fun u => by cases u; exact (eV.apply_symm_apply _).symm }
    have hiso : PGIdentifiableCode c ↔
        PGIdentifiable G₁ (𝒜.image (fun p => cycleBlockArcQuery L p.1 p.2)) {cycleSink L} ∅ := by
      refine PGIdentifiable_iff_of_iso iso ?_ ?_ ?_ ?_
      · intro p' hp'
        change p' ∈ (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset at hp'
        rw [h𝒟] at hp'
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp'
        refine ⟨cycleBlockArcQuery L i j, Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩, ?_, ?_⟩
        · intro v
          change eV v ∈ codeFinset c.1 (cycleBlockArcXL L i.val j.val) ↔ v ∈ cycleBlockArcX L i j
          rw [← codeFinset_cycleBlockArcXL]
          simp [codeFinset, eV]
        · intro v
          change eV v ∈ codeFinset c.1 (cycleBlockArcYL L i.val j.val) ↔ v ∈ Finset.univ \ cycleBlockArcP L i j
          rw [← codeFinset_cycleBlockArcYL]
          simp [codeFinset, eV]
      · intro p hp
        obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hp
        refine ⟨(codeFinset c.1 (cycleBlockArcXL L i.val j.val),
                 codeFinset c.1 (cycleBlockArcYL L i.val j.val)), ?_, ?_, ?_⟩
        · change _ ∈ (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset
          rw [h𝒟]; exact Finset.mem_image.mpr ⟨(i, j), hij, rfl⟩
        · intro v
          change eV v ∈ codeFinset c.1 (cycleBlockArcXL L i.val j.val) ↔ v ∈ cycleBlockArcX L i j
          rw [← codeFinset_cycleBlockArcXL]
          simp [codeFinset, eV]
        · intro v
          change eV v ∈ codeFinset c.1 (cycleBlockArcYL L i.val j.val) ↔ v ∈ Finset.univ \ cycleBlockArcP L i j
          rw [← codeFinset_cycleBlockArcYL]
          simp [codeFinset, eV]
      · intro v
        change eV v ∈ codeFinset c.1 c.2.2.2.2.1 ↔ v ∈ ({cycleSink L} : Finset (Fin (L + 1)))
        rw [hX (eV v)]; simp [eV, cycleSink, Fin.ext_iff]
      · intro v
        change eV v ∈ codeFinset c.1 c.2.2.2.2.2 ↔ v ∈ (∅ : Finset (Fin (L + 1)))
        rw [hY]; simp
    rw [hiso]
    refine hconf_swap G₁ rfl fun u v => ?_
    cases u
    simp only [SemiMarkovianGraph.uHasChild, G₁, cycleDAG_conf, cycleSink, Fin.ext_iff, eV]
    change ((codeLatents c.1 c.2.2.1)[0]'(by omega)).1 = v.val ∨
      ((codeLatents c.1 c.2.2.1)[0]'(by omega)).2 = v.val ↔ 0 = v.val ∨ L = v.val
    rcases hp0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact or_comm
  rw [hpg, cycleDAG_conf_PGIdentifiable_iff_bool L hL2 𝒜 h𝒜_ne _ harcs_iff, harcs_map,
    hasUnitWindingL_eq_bool (by omega) _ harcs_le]

/-- Exact identifiability bridge for both Markovian and Confounded `L`-cycle codes. -/
theorem anyCycleCode_PGIdentifiable_iff {c : PGCode} (hc : IsAnyCycleCode c) :
    PGIdentifiableCode c ↔ hasUnitWindingL (c.1 - 1) (readCycleArcs c) = true := by
  simp only [IsAnyCycleCode, isAnyCycleCodeB, Bool.or_eq_true] at hc
  rcases hc with h | h
  · exact cycleCode_PGIdentifiable_iff h
  · exact cycleConfCode_PGIdentifiable_iff h

/-- Unconditional `Primrec` decider for `IsAnyCycleCode ∧ PGIdentifiableCode`. -/
def cycleDecideCode (c : PGCode) : Bool :=
  isAnyCycleCodeB c && hasUnitWindingL (c.1 - 1) (readCycleArcs c)

theorem cycleDecideCode_primrec : Primrec cycleDecideCode :=
  Primrec.and.comp isAnyCycleCodeB_primrec
    (primrec_hasUnitWindingL.comp
      (Primrec.nat_sub.comp primrec_codeN (Primrec.const 1)) readCycleArcs_primrec)

theorem cycleDecideCode_iff (c : PGCode) :
    (IsAnyCycleCode c ∧ PGIdentifiableCode c) ↔ cycleDecideCode c = true := by
  simp only [cycleDecideCode, IsAnyCycleCode, Bool.and_eq_true]
  constructor
  · rintro ⟨hc, hID⟩
    exact ⟨hc, (anyCycleCode_PGIdentifiable_iff hc).mp hID⟩
  · rintro ⟨hc, hw⟩
    exact ⟨hc, (anyCycleCode_PGIdentifiable_iff hc).mpr hw⟩

/-- Genuine `SoundRECalculus` for all Markovian and Confounded `L`-cycles (`L ≥ 2`, arbitrary `𝒜`). -/
def cycleCalculus : SoundRECalculus where
  check c _ := cycleDecideCode c
  computable := (cycleDecideCode_primrec.comp Primrec.fst).to_comp
  sound c _ h := ((cycleDecideCode_iff c).mpr h).2

/-- **HEADLINE THEOREM 1 — `cycleCalculus` is complete on ALL Markovian `L`-cycles (`L ≥ 2`):** -/
theorem cycleCalculus_completeOn_cycle :
    CompleteOn cycleCalculus IsCycleDAGCode := by
  intro c hc hID
  have hany : IsAnyCycleCode c := by
    simp only [IsAnyCycleCode, isAnyCycleCodeB, Bool.or_eq_true]; exact Or.inl hc
  exact ⟨0, (cycleDecideCode_iff c).mp ⟨hany, hID⟩⟩

/-- **HEADLINE THEOREM 2 — `cycleCalculus` is complete on ALL Confounded `L`-cycles (`0 ↔ L`, `L ≥ 2`):** -/
theorem cycleCalculus_completeOn_cycleConf :
    CompleteOn cycleCalculus IsCycleConfDAGCode := by
  intro c hc hID
  have hany : IsAnyCycleCode c := by
    simp only [IsAnyCycleCode, isAnyCycleCodeB, Bool.or_eq_true]; exact Or.inr hc
  exact ⟨0, (cycleDecideCode_iff c).mp ⟨hany, hID⟩⟩

/-- **HEADLINE THEOREM 3 — `cycleCalculus` is complete on `IsAnyCycleCode`:** -/
theorem cycleCalculus_completeOn_anyCycle :
    CompleteOn cycleCalculus IsAnyCycleCode :=
  fun c hc hID => ⟨0, (cycleDecideCode_iff c).mp ⟨hc, hID⟩⟩

/-- **HEADLINE THEOREM 4 — Unconditional `Δ₁⁰` Decidability on `PGCode` for ALL Markovian & Confounded
`L`-cycles (`L ≥ 2`, arbitrary arc sets, no `TSOracle`):** -/
theorem cycleDAG_isDelta01 :
    IsDelta01 (fun c : PGCode => IsCycleDAGCode c ∧ PGIdentifiableCode c) :=
  ⟨fun c => isCycleDAGCodeB c && hasUnitWindingL (c.1 - 1) (readCycleArcs c),
    (Primrec.and.comp isCycleDAGCodeB_primrec
      (primrec_hasUnitWindingL.comp
        (Primrec.nat_sub.comp primrec_codeN (Primrec.const 1)) readCycleArcs_primrec)).to_comp,
    fun c => by
      simp only [IsCycleDAGCode, Bool.and_eq_true]
      exact ⟨fun ⟨hc, hID⟩ => ⟨hc, (cycleCode_PGIdentifiable_iff hc).mp hID⟩,
        fun ⟨hc, hw⟩ => ⟨hc, (cycleCode_PGIdentifiable_iff hc).mpr hw⟩⟩⟩

theorem cycleConfDAG_isDelta01 :
    IsDelta01 (fun c : PGCode => IsCycleConfDAGCode c ∧ PGIdentifiableCode c) :=
  ⟨fun c => isCycleConfDAGCodeB c && hasUnitWindingL (c.1 - 1) (readCycleArcs c),
    (Primrec.and.comp isCycleConfDAGCodeB_primrec
      (primrec_hasUnitWindingL.comp
        (Primrec.nat_sub.comp primrec_codeN (Primrec.const 1)) readCycleArcs_primrec)).to_comp,
    fun c => by
      simp only [IsCycleConfDAGCode, Bool.and_eq_true]
      exact ⟨fun ⟨hc, hID⟩ => ⟨hc, (cycleConfCode_PGIdentifiable_iff hc).mp hID⟩,
        fun ⟨hc, hw⟩ => ⟨hc, (cycleConfCode_PGIdentifiable_iff hc).mpr hw⟩⟩⟩

theorem anyCycleDAG_isDelta01 :
    IsDelta01 (fun c : PGCode => IsAnyCycleCode c ∧ PGIdentifiableCode c) :=
  ⟨cycleDecideCode, cycleDecideCode_primrec.to_comp, cycleDecideCode_iff⟩

end SemanticBridge

/-! ## 4. Grand Unified `grandPGCalculus` Covering ALL SIX Complete Classes Simultaneously -/

section GrandCalculus

/-- Combined `Primrec₂` checker of `grandPGCalculus`: `masterPGCheck` OR `cycleDecideCode`. -/
def grandPGCheck (c : PGCode) (code : ℕ) : Bool :=
  masterPGCheck c code || cycleDecideCode c

theorem grandPGCheck_primrec : Primrec₂ grandPGCheck :=
  Primrec.or.comp masterPGCheck_primrec (cycleDecideCode_primrec.comp Primrec.fst)

/-- **Grand Unified Sound R.E. Proof Calculus (`grandPGCalculus`)** on `PGCode`: combines
1. `horizonCalculus` (arbitrary-topology latent-projected horizon),
2. `diamondFullCalculus` (all 4 `PosCert` clauses + all 20 `DupBlockOpSwap` path moves), and
3. `cycleCalculus` (exact winding-number `TNGenInv` calculus on all Markovian & confounded `L`-cycles). -/
def grandPGCalculus : SoundRECalculus where
  check := grandPGCheck
  computable := grandPGCheck_primrec.to_comp
  sound c code h := by
    simp only [grandPGCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · exact masterPGCalculus.sound c code h
    · exact cycleCalculus.sound c code h

/-- Combined `Primrec` recognizer for the union of ALL SIX complete classes on `PGCode`:
1. `IsAncestralInputsCode` (all classical `GID` / ancestral-input ADMGs, arbitrary size/topology),
2. `IsAncestralTargetCode` (all ancestral-target ADMGs, arbitrary non-ancestral inputs),
3. `IsCycleDAGCode` (all unbounded-arity Markovian `L`-cycles, `L ≥ 2`, arbitrary arc sets),
4. `IsCycleConfDAGCode` (all unbounded-arity confounded `L`-cycles `0 ↔ L`, `L ≥ 2`, arbitrary arc sets),
5. `IsDiamondCovCode` (all unbounded-arity AP & certificate-covered diamonds, all `k ≥ 1`),
6. `IsDiamondLe4Code` (all arbitrary `k ≤ 4` diamonds). -/
def isGrandCompleteCodeB (c : PGCode) : Bool :=
  isMasterCompleteCodeB c || isAnyCycleCodeB c

def IsGrandCompleteCode (c : PGCode) : Prop := isGrandCompleteCodeB c = true

theorem isGrandCompleteCodeB_primrec : Primrec isGrandCompleteCodeB :=
  Primrec.or.comp isMasterCompleteCodeB_primrec isAnyCycleCodeB_primrec

instance (c : PGCode) : Decidable (IsGrandCompleteCode c) := by
  unfold IsGrandCompleteCode; infer_instance

theorem isGrandCompleteCode_computablePred : ComputablePred IsGrandCompleteCode :=
  ⟨fun _ => inferInstance, isGrandCompleteCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsGrandCompleteCode]⟩

/-- **HEADLINE THEOREM 5 — Grand Unified Completeness of `grandPGCalculus` on `IsGrandCompleteCode`:** -/
theorem grandPGCalculus_completeOn_grand :
    CompleteOn grandPGCalculus IsGrandCompleteCode := by
  intro c hc hID
  simp only [IsGrandCompleteCode, isGrandCompleteCodeB, Bool.or_eq_true] at hc
  rcases hc with h | h
  · obtain ⟨code, hcode⟩ := masterPGCalculus_completeOn_master c h hID
    exact ⟨code, by
      change masterPGCheck c code || cycleDecideCode c = true
      rw [Bool.or_eq_true]; exact Or.inl hcode⟩
  · obtain ⟨code, hcode⟩ := cycleCalculus_completeOn_anyCycle c h hID
    exact ⟨code, by
      change masterPGCheck c code || cycleDecideCode c = true
      rw [Bool.or_eq_true]; exact Or.inr hcode⟩

/-- Unconditional `Primrec` decision procedure on `PGCode` for `IsGrandCompleteCode ∧ PGIdentifiableCode`. -/
def grandCompleteDecide (c : PGCode) : Bool :=
  masterCompleteDecide c || cycleDecideCode c

theorem grandCompleteDecide_primrec : Primrec grandCompleteDecide :=
  Primrec.or.comp masterCompleteDecide_primrec cycleDecideCode_primrec

theorem grandCompleteDecide_iff (c : PGCode) :
    (IsGrandCompleteCode c ∧ PGIdentifiableCode c) ↔ grandCompleteDecide c = true := by
  simp only [grandCompleteDecide, IsGrandCompleteCode, isGrandCompleteCodeB, Bool.or_eq_true]
  constructor
  · rintro ⟨h | h, hID⟩
    · exact Or.inl ((masterCompleteDecide_iff c).mp ⟨h, hID⟩)
    · exact Or.inr ((cycleDecideCode_iff c).mp ⟨h, hID⟩)
  · rintro (h | h)
    · obtain ⟨hc, hID⟩ := (masterCompleteDecide_iff c).mpr h
      exact ⟨Or.inl hc, hID⟩
    · obtain ⟨hc, hID⟩ := (cycleDecideCode_iff c).mpr h
      exact ⟨Or.inr hc, hID⟩

/-- **HEADLINE THEOREM 6 — Unconditional `Δ₁⁰` Decidability on `PGCode` for ALL SIX Unified Classes
(`IsGrandCompleteCode`, no `TSOracle`):** -/
theorem grandComplete_isDelta01 :
    IsDelta01 (fun c : PGCode => IsGrandCompleteCode c ∧ PGIdentifiableCode c) :=
  ⟨grandCompleteDecide, grandCompleteDecide_primrec.to_comp, grandCompleteDecide_iff⟩

end GrandCalculus

/-! ## 5. Kernel-Verified Concrete Examples (Confounded 5-Cycle ID, Markovian 5-Cycle Non-ID) -/

section Examples

/-- Construct a `PGCode` for `cycleDAG L` (or `cycleDAG_conf L` when `conf = true`) with arc pairs `pairs`. -/
def mkCycleCode (L : ℕ) (conf : Bool) (pairs : List (ℕ × ℕ)) : PGCode :=
  let E := ((List.range L).map fun u => (u, u + 1)) ++ [(0, L)]
  let Lv := if conf then [(0, L)] else []
  let D := pairs.map fun p => (cycleBlockArcXL L p.1 p.2, cycleBlockArcYL L p.1 p.2)
  (L + 1, E, Lv, D, [L], [])

/-- Identifiable 5-cycle (`L = 5`, arcs of lengths 2 and 3, `gcd(2, 3) = 1`) — confounded (`0 ↔ 5`). -/
def exCycle5ConfCode : PGCode :=
  mkCycleCode 5 true [(0, 2), (2, 4), (4, 1), (1, 3), (3, 0), (0, 3), (3, 1), (1, 4), (4, 2), (2, 0)]

/-- Non-identifiable 5-cycle (`L = 5`, ONLY length-2 arcs: cycle `0→2→4→1→3→0` has winding `2`, `gcd = 2 ≠ 1`). -/
def exCycle5NegCode : PGCode :=
  mkCycleCode 5 false [(0, 2), (2, 4), (4, 1), (1, 3), (3, 0)]

theorem exCycle5ConfCode_PGIdentifiable : PGIdentifiableCode exCycle5ConfCode := by
  have h : grandCompleteDecide exCycle5ConfCode = true := by decide +kernel
  exact ((grandCompleteDecide_iff exCycle5ConfCode).mpr h).2

theorem exCycle5NegCode_not_PGIdentifiable : ¬ PGIdentifiableCode exCycle5NegCode := by
  have hc : IsCycleDAGCode exCycle5NegCode := by decide +kernel
  have hf : hasUnitWindingL (exCycle5NegCode.1 - 1) (readCycleArcs exCycle5NegCode) = false := by
    decide +kernel
  rw [cycleCode_PGIdentifiable_iff hc, hf]
  decide

end Examples

end TCCycleCodeComplete
end Causality
