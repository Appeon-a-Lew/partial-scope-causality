import Causality.TCSupport

/-!
# A verified, kernel-checkable derivation checker for TC, and `decide`-checked certificates

A *TC certificate* is a list of rule applications (`Step`) over a list of inputs. `run` executes it
computably, producing the list of derived atoms `(X, P)` (meaning `Q(X, V \ P)`).

## Main results
* `run_sound`: every atom produced by `run` is `TCDerivable` (any graph).
* `checkTCID_sound`: a checked derivation of the target atom proves `PGIdentifiable`.
* `checkBridge_sound`: a checked derivation of a single-c-component c-factor `Q[S]` from
  `inputs ∪ {target}`, together with "no input is good for `S`" (the computable `goodB`), proves
  `¬ PGIdentifiable`. This is the c-factor bridge (`TCSupport.not_PGIdentifiable_of_cfactor_bridge`)
  made computable. No witness model is needed.
* `mkDAG`: a generic DAG constructor from an edge list (edges `i → j` with `i < j`).

All side conditions are decidable `Finset` computations, so instances are closed by `decide`
(kernel reduction, no `native_decide`).

`run` is a *sound* closure, not a complete one. A Lean statement "atom ∉ cl_TC" is not needed for
the bridge certificates: the non-derivability of `Q[S]` is supplied by the complete computable
criterion `goodB` through `tc_complete_singleCComp`.
-/

open scoped BigOperators

namespace Causality
namespace TCHorn

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open MultiInputSingleCComp MinCostInput

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Atoms `(X, P)`, standing for `Q(X, V \ P)`. -/
abbrev Atom (V : Type) := Finset V × Finset V

/-- One rule application. Natural-number arguments refer to earlier atoms of the derivation. -/
inductive Step (V : Type) where
  | inp (i : ℕ)
  | empty (P : Finset V)
  | cdown (k : ℕ)
  | cup (k : ℕ) (P : Finset V)
  | r1 (k : ℕ) (X' : Finset V)
  | r2 (k : ℕ) (C : Finset V)
  | r4 (k k₁ : ℕ) (S₁ S₂ : Finset V)
  | r3 (k₁ k₂ k₃ : ℕ) (A M L X : Finset V)

instance (G : SemiMarkovianGraph V U) (S₁ S₂ : Finset V) : Decidable (NoCrossLatent G S₁ S₂) := by
  unfold NoCrossLatent; infer_instance

/-- The atom produced by one step (or `none` if a side condition fails). -/
def stepRes (G : SemiMarkovianGraph V U) (ins : List (Atom V)) (acc : List (Atom V)) :
    Step V → Option (Atom V)
  | .inp i =>
    match ins[i]? with
    | some p => if Disjoint p.1 p.2 then some (p.1, Finset.univ \ p.2) else none
    | none => none
  | .empty P => some (∅, P)
  | .cdown k =>
    match acc[k]? with
    | some a => if a.1 ⊆ a.2 then some (a.1, G.ancIn a.2 a.1) else none
    | none => none
  | .cup k P =>
    match acc[k]? with
    | some a => if a.1 ⊆ P ∧ a.2 = G.ancIn P a.1 then some (a.1, P) else none
    | none => none
  | .r1 k X' =>
    match acc[k]? with
    | some a => if a.1 ⊆ a.2 ∧ X' ⊆ a.1 then some (X', a.2) else none
    | none => none
  | .r2 k C =>
    match acc[k]? with
    | some a =>
      if a.1 ⊆ a.2 ∧ G.ancIn a.2 a.1 = a.2 then
        some (PGIDHorizon.latProjCCompOfSet G (a.2 \ a.1) a.1 C,
          PGIDHorizon.latProjBlockB G (a.2 \ a.1)
            (PGIDHorizon.latProjCCompOfSet G (a.2 \ a.1) a.1 C))
      else none
    | none => none
  | .r4 k k₁ S₁ S₂ =>
    match acc[k]?, acc[k₁]? with
    | some a, some b =>
      if a.2 = S₁ ∪ S₂ ∧ b = (openIdx G a.1 (S₁ ∪ S₂) S₁, S₁) ∧ Disjoint S₁ S₂ ∧
          NoCrossLatent G S₁ S₂ ∧ (∀ v ∈ S₁, ∀ w ∈ S₂, G.dir w v → w ∈ a.1) ∧
          (∀ v ∈ S₂, ∀ w ∈ S₁, G.dir w v → w ∈ a.1) then
        some (openIdx G a.1 (S₁ ∪ S₂) S₂, S₂)
      else none
    | _, _ => none
  | .r3 k₁ k₂ k₃ A M L X =>
    match acc[k₁]?, acc[k₂]?, acc[k₃]? with
    | some a₁, some a₂, some a₃ =>
      if a₁ = (openIdx G X (A ∪ M ∪ L) (A ∪ M), A ∪ M) ∧
          a₂ = (openIdx G X (A ∪ M ∪ L) (M ∪ L), M ∪ L) ∧
          a₃ = (openIdx G X (A ∪ M ∪ L) M, M) ∧
          Disjoint A M ∧ Disjoint A L ∧ Disjoint M L ∧
          NoCrossLatent G A M ∧ NoCrossLatent G A L ∧ NoCrossLatent G M L then
        some (X, A ∪ M ∪ L)
      else none
    | _, _, _ => none

/-- Run a derivation from an accumulator, appending each produced atom. -/
def runFrom (G : SemiMarkovianGraph V U) (ins : List (Atom V)) :
    List (Atom V) → List (Step V) → Option (List (Atom V))
  | acc, [] => some acc
  | acc, s :: ss =>
    match stepRes G ins acc s with
    | some a => runFrom G ins (acc ++ [a]) ss
    | none => none

/-- Run a derivation from scratch. -/
def run (G : SemiMarkovianGraph V U) (ins : List (Atom V)) (ss : List (Step V)) :
    Option (List (Atom V)) :=
  runFrom G ins [] ss

variable {G : SemiMarkovianGraph V U}

lemma mem_of_getElem? {α : Type*} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) : a ∈ l := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.getElem_mem hk

/-- **Soundness of one step.** -/
theorem stepRes_sound (ins : List (Atom V)) (acc : List (Atom V))
    (hacc : ∀ a ∈ acc, TCDerivable G ins.toFinset a.1 a.2) (s : Step V) (a : Atom V)
    (hs : stepRes G ins acc s = some a) : TCDerivable G ins.toFinset a.1 a.2 := by
  cases s with
  | inp i =>
    simp only [stepRes] at hs
    split at hs
    · rename_i p hp
      split_ifs at hs with hd
      cases hs
      exact TCDerivable.input (List.mem_toFinset.mpr (mem_of_getElem? hp)) hd
    · cases hs
  | empty P =>
    simp only [stepRes, Option.some.injEq] at hs
    subst hs; exact TCDerivable.empty P
  | cdown k =>
    simp only [stepRes] at hs
    split at hs
    · rename_i b hb
      split_ifs at hs with hc
      cases hs
      exact TCDerivable.canon_down hc (hacc b (mem_of_getElem? hb))
    · cases hs
  | cup k P =>
    simp only [stepRes] at hs
    split at hs
    · rename_i b hb
      split_ifs at hs with hc
      cases hs
      have hb' := hacc b (mem_of_getElem? hb)
      rw [hc.2] at hb'
      exact TCDerivable.canon_up hc.1 hb'
    · cases hs
  | r1 k X' =>
    simp only [stepRes] at hs
    split at hs
    · rename_i b hb
      split_ifs at hs with hc
      cases hs
      exact TCDerivable.r1 hc.1 hc.2 (hacc b (mem_of_getElem? hb))
    · cases hs
  | r2 k C =>
    simp only [stepRes] at hs
    split at hs
    · rename_i b hb
      split_ifs at hs with hc
      cases hs
      have h := TCDerivable.r2 C hc.1 hc.2 (hacc b (mem_of_getElem? hb))
      rw [PGIDHorizon.latProjBlockB_eq]
      exact h
    · cases hs
  | r4 k k₁ S₁ S₂ =>
    simp only [stepRes] at hs
    split at hs
    · rename_i b c hb hc
      split_ifs at hs with h
      cases hs
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      have hb' := hacc b (mem_of_getElem? hb)
      have hc' := hacc c (mem_of_getElem? hc)
      rw [h1] at hb'
      rw [h2] at hc'
      exact TCDerivable.r4 h3 h4 h5 h6 hb' hc'
    · cases hs
  | r3 k₁ k₂ k₃ A M L X =>
    simp only [stepRes] at hs
    split at hs
    · rename_i a₁ a₂ a₃ h₁ h₂ h₃
      split_ifs at hs with h
      cases hs
      obtain ⟨e1, e2, e3, d1, d2, d3, l1, l2, l3⟩ := h
      have g1 := hacc a₁ (mem_of_getElem? h₁)
      have g2 := hacc a₂ (mem_of_getElem? h₂)
      have g3 := hacc a₃ (mem_of_getElem? h₃)
      rw [e1] at g1; rw [e2] at g2; rw [e3] at g3
      exact TCDerivable.r3 d1 d2 d3 l1 l2 l3 g1 g2 g3
    · cases hs

theorem runFrom_sound (ins : List (Atom V)) :
    ∀ (ss : List (Step V)) (acc out : List (Atom V)),
      (∀ a ∈ acc, TCDerivable G ins.toFinset a.1 a.2) → runFrom G ins acc ss = some out →
      ∀ a ∈ out, TCDerivable G ins.toFinset a.1 a.2 := by
  intro ss
  induction ss with
  | nil =>
    intro acc out hacc h
    simp only [runFrom, Option.some.injEq] at h
    subst h; exact hacc
  | cons s ss ih =>
    intro acc out hacc h
    simp only [runFrom] at h
    split at h
    · rename_i a ha
      apply ih (acc ++ [a]) out _ h
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hacc b hb
      · rw [List.mem_singleton.mp hb]
        exact stepRes_sound ins acc hacc s a ha
    · cases h

/-- **Soundness of `run`.** -/
theorem run_sound {ins : List (Atom V)} {ss : List (Step V)} {out : List (Atom V)}
    (h : run G ins ss = some out) : ∀ a ∈ out, TCDerivable G ins.toFinset a.1 a.2 :=
  runFrom_sound ins ss [] out (fun _ h => absurd h List.not_mem_nil) h

/-- `run` produced `goal` (as its last atom). -/
def derives (G : SemiMarkovianGraph V U) (ins : List (Atom V)) (ss : List (Step V))
    (goal : Atom V) : Bool :=
  match run G ins ss with
  | some out => decide (out.getLast? = some goal)
  | none => false

theorem derives_sound {ins : List (Atom V)} {ss : List (Step V)} {goal : Atom V}
    (h : derives G ins ss goal = true) : TCDerivable G ins.toFinset goal.1 goal.2 := by
  unfold derives at h
  split at h
  · rename_i out hout
    have hl : out.getLast? = some goal := of_decide_eq_true h
    exact run_sound hout goal (List.mem_of_getLast? hl)
  · cases h

/-! ### Certificates -/

/-- **TC-ID certificate**: a checked derivation of the target atom `(X, P)`. -/
theorem checkTCID_sound {ins : List (Atom V)} {ss : List (Step V)} {X P : Finset V}
    (h : derives G ins ss (X, P) = true) : PGIdentifiable G ins.toFinset X (Finset.univ \ P) :=
  TCDerivable.sound (derives_sound h)

/-- Decidable single-c-component test. -/
def isSingleCCompB (G : SemiMarkovianGraph V U) (S : Finset V) : Bool :=
  decide (S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, y ∈ G.ccompOf S x)

/-- The bridge certificate check: inputs disjoint; `S` a single c-component; no input good for
`S`; `Q[S] = (S, S)` derivable from `(X, V \ P) :: inputs`; `X ⊆ P`. -/
def checkBridge (G : SemiMarkovianGraph V U) (ins : List (Atom V)) (X P S : Finset V)
    (ss : List (Step V)) : Bool :=
  decide (∀ p ∈ ins, Disjoint p.1 p.2) && decide (X ⊆ P) && isSingleCCompB G S &&
    decide (∀ p ∈ ins, goodB G S p.1 p.2 = false) && derives G ((X, Finset.univ \ P) :: ins) ss (S, S)

/-- **Bridge certificate soundness.** A passing `checkBridge` proves that `P_{V \ P}(X)` is NOT
p-g-identifiable from the inputs, on all finite domains, with no witness model. -/
theorem checkBridge_sound {ins : List (Atom V)} {X P S : Finset V} {ss : List (Step V)}
    (h : checkBridge G ins X P S ss = true) :
    ¬ PGIdentifiable G ins.toFinset X (Finset.univ \ P) := by
  simp only [checkBridge, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hDisj, hXP⟩, hS⟩, hgood⟩, hder⟩ := h
  have hS' : G.IsSingleCComp S := by
    have h' : S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, y ∈ G.ccompOf S x := by
      simpa [isSingleCCompB] using hS
    exact h'
  have hDisj' : ∀ p ∈ ins.toFinset, Disjoint p.1 p.2 := fun p hp =>
    hDisj p (List.mem_toFinset.mp hp)
  have hnot : ¬ TCDerivable G ins.toFinset S S := by
    intro hd
    obtain ⟨p, hp, hgp⟩ := (PGIdentifiable_multi_iff hS' hDisj').mp
      ((tc_complete_singleCComp hS' hDisj').mpr hd)
    have := hgood p (List.mem_toFinset.mp hp)
    rw [goodB_iff.mpr hgp] at this
    exact absurd this (by decide)
  have hd := derives_sound hder
  have hset : ((X, Finset.univ \ P) :: ins).toFinset = insert (X, Finset.univ \ P) ins.toFinset := by
    simp
  rw [hset] at hd
  exact TCSupport.not_PGIdentifiable_of_cfactor_bridge hDisj' hnot hd

/-! ### σ = 1 completeness when the free table's parents are open in the target -/

/-- **σ = 1 completeness, open-parent case (any DAG).** Suppose every CPT except that of `v` is
TC-derivable from `𝒟`, and the target atom `(X, P)` has `v ∈ X` with every parent of `v` inside
`P` open (`∈ X`). If the target is not TC-derivable, it is not p-g-identifiable (on some finite
domain). Proof: R4 divides the target by the `v`-free block `[P \ {v}]` and yields `Q[{v}]`, so
`Q[{v}] ∈ cl_TC(𝒟 ∪ {T})`; `Q[{v}]` itself is not derivable (else every CPT would be, and then the
target by `tcDerivable_of_cpts`); conclude by the c-factor bridge. -/
theorem sigma_one_complete_openParents [IsEmpty U] {𝒟 : Finset (Finset V × Finset V)}
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (v : V)
    (hcpt : ∀ w, w ≠ v → TCDerivable G 𝒟 {w} {w}) {X P : Finset V} (hXP : X ⊆ P)
    (hvX : v ∈ X) (hpa : ∀ w ∈ P, G.dir w v → w ∈ X) (hT : ¬ TCDerivable G 𝒟 X P) :
    ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  classical
  have hnotv : ¬ TCDerivable G 𝒟 {v} {v} := by
    intro hv
    apply hT
    apply TCSupport.tcDerivable_of_cpts hXP
    intro w _
    by_cases hw : w = v
    · subst hw; exact hv
    · exact hcpt w hw
  set 𝒟' := insert (X, Finset.univ \ P) 𝒟
  have hsub : 𝒟 ⊆ 𝒟' := Finset.subset_insert _ _
  have hvP : v ∈ P := hXP hvX
  set S₁ := P \ {v}
  set S₂ : Finset V := {v}
  have hP : S₁ ∪ S₂ = P := by
    ext w; by_cases hw : w = v
    · subst hw; simp [S₁, S₂, hvP]
    · simp [S₁, S₂, hw]
  have hTd : TCDerivable G 𝒟' X (S₁ ∪ S₂) := by
    have h0 := TCDerivable.input (G := G) (𝒟 := 𝒟') (p := (X, Finset.univ \ P))
      (Finset.mem_insert_self _ _)
      (Finset.disjoint_right.mpr (fun x hx hxX => (Finset.mem_sdiff.mp hx).2 (hXP hxX)))
    rw [hP]
    simpa [TCSupport.compl_compl''] using h0
  have h1 : TCDerivable G 𝒟' (openIdx G X (S₁ ∪ S₂) S₁) S₁ := by
    apply TCSupport.tcDerivable_of_cpts (Finset.inter_subset_left)
    intro w hw
    have hwv : w ≠ v := by simpa [S₁] using (Finset.mem_sdiff.mp hw).2
    exact TCDerivable.mono hsub (hcpt w hwv)
  have hdisj : Disjoint S₁ S₂ := by simp [S₁, S₂]
  have h12 : ∀ u ∈ S₁, ∀ w ∈ S₂, G.dir w u → w ∈ X := by
    intro u _ w hw _
    rw [Finset.mem_singleton.mp hw]; exact hvX
  have h21 : ∀ u ∈ S₂, ∀ w ∈ S₁, G.dir w u → w ∈ X := by
    intro u hu w hw hdir
    rw [Finset.mem_singleton.mp hu] at hdir
    exact hpa w (Finset.mem_sdiff.mp hw).1 hdir
  have h4 := TCDerivable.r4 hdisj (fun u => isEmptyElim u) h12 h21 hTd h1
  have ho : openIdx G X (S₁ ∪ S₂) S₂ = {v} := by
    ext w
    simp only [openIdx, Finset.mem_inter, Finset.mem_union, S₂, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, Or.inl (h ▸ hvX)⟩
  rw [ho] at h4
  exact TCSupport.not_PGIdentifiable_of_cfactor_bridge hDisj hnotv h4

/-! ### Graph constructors -/

/-- A DAG on `Fin n` from an edge list, keeping only forward edges `i < j`. -/
def mkDAG (n : ℕ) (E : List (Fin n × Fin n)) : SemiMarkovianGraph (Fin n) Empty where
  dir x y := (x, y) ∈ E ∧ x < y
  decDir x y := inferInstanceAs (Decidable ((x, y) ∈ E ∧ x < y))
  uChild₁ u := u.elim
  uChild₂ u := u.elim
  uChild_ne u := u.elim
  acyclic v h := by
    have hlt : ∀ a b : Fin n, Relation.TransGen (fun x y : Fin n => (x, y) ∈ E ∧ x < y) a b →
        a < b := by
      intro a b hab
      induction hab with
      | single h1 => exact h1.2
      | tail _ h2 ih => exact lt_trans ih h2.2
    exact lt_irrefl v (hlt v v h)

/-- A semi-Markovian graph on `Fin n` from a forward edge list and a list of bidirected edges
(one latent per bidirected edge). -/
def mkADMG (n : ℕ) (E : List (Fin n × Fin n)) (B : List (Fin n × Fin n))
    (hB : ∀ p ∈ B, p.1 ≠ p.2) : SemiMarkovianGraph (Fin n) (Fin B.length) where
  dir x y := (x, y) ∈ E ∧ x < y
  decDir x y := inferInstanceAs (Decidable ((x, y) ∈ E ∧ x < y))
  uChild₁ i := (B.get i).1
  uChild₂ i := (B.get i).2
  uChild_ne i := hB _ (List.get_mem B i)
  acyclic v h := by
    have hlt : ∀ a b : Fin n, Relation.TransGen (fun x y : Fin n => (x, y) ∈ E ∧ x < y) a b →
        a < b := by
      intro a b hab
      induction hab with
      | single h1 => exact h1.2
      | tail _ h2 ih => exact lt_trans ih h2.2
    exact lt_irrefl v (hlt v v h)

end TCHorn
end Causality
