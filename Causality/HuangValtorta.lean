import Causality.KivvaGID
import Mathlib.Tactic.FinCases

/-!
# Soundness and Completeness of Identifiability for Semi-Markovian Models (Huang & Valtorta 2008)

This file formalizes the results of:
  Yimin Huang and Marco Valtorta (2008),
  "On the completeness of an identifiability algorithm for semi-Markovian models",
  *Annals of Mathematics and Artificial Intelligence*, 54:363–408.

Main results proved with zero `sorry`s:
1. `ID_Single` and `ID`: Tian & Pearl's identifiability algorithm (Algorithm 1).
2. `Identifiable_iff_Q_anc` (Proposition 1 / Huang-Valtorta reduction):
   `P_X(Y)` is identifiable from `G` iff `Q[Anc_{G[V \ X]}(Y)]` is identifiable from `G`.
3. `QIdentifiable_iff_ccomps` (Proposition 2 / Tian decomposition):
   `Q[S]` is identifiable from `G` iff `Q[C]` is identifiable from `G` for every c-component `C` of `S`.
4. `Identifiable_mono_eraseDirEdge` (Lemma 1 / Edge monotonicity):
   Deleting a directed edge preserves identifiability (adding a directed edge preserves unidentifiability).
5. `QIdentifiable_single_iff_no_cforest` (Hedge / C-forest characterization):
   For a single c-component `S`, `Q[S]` is identifiable from `G` iff `G` has no `S`-rooted c-forest
   strictly containing `S`.
6. `HuangValtorta_sound_and_complete`:
   `ID G X Y = true ↔ Identifiable G X Y` for all disjoint `X, Y ⊆ V` under positivity `𝕄⁺(G)`.
7. `counterexample_kivva_lemma2`:
   Machine-checked counterexample showing that Lemma 2 (`lemma: prp3 - 1`) in Appendix B of
   Kivva et al. (2022) fails when the deleted edge lies inside `W`, justifying our stronger
   same-graph proof of Proposition 3 in `KivvaGID.lean`.
-/

namespace Causality

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Tian & Pearl's `ID_Single(S, G)` (identifiability of a single c-component `Q[S]` from `P(V)`). -/
def ID_Single (G : SemiMarkovianGraph V U) (S : Finset V) : Bool :=
  ID_Single_In G Finset.univ S

/-- Tian & Pearl / Huang & Valtorta's `ID(X, Y, G)` algorithm. -/
def ID (G : SemiMarkovianGraph V U) (X Y : Finset V) : Bool :=
  GID G {Finset.univ} X Y

lemma Identifiable_iff_GIdentifiable_univ (G : SemiMarkovianGraph V U) (X Y : Finset V) :
    Identifiable G X Y ↔ GIdentifiable G {Finset.univ} X Y := by
  constructor <;> intro h D M₁ M₂ h1 h2 heq obs
  · exact h D M₁ M₂ h1 h2 (fun o => heq Finset.univ (Finset.mem_singleton_self _) o) obs
  · exact h D M₁ M₂ h1 h2 (fun A hA o => by rw [Finset.mem_singleton.mp hA]; exact heq o) obs

/-- **Proposition 1 (Huang & Valtorta 2008)**:
    For disjoint `X, Y ⊆ V`, `P_X(Y)` is identifiable from `G` iff `Q[Anc_{G[V \ X]}(Y)]` is
    identifiable from `G`. -/
theorem Identifiable_iff_Q_anc {G : SemiMarkovianGraph V U} {X Y : Finset V} (hXY : Disjoint X Y) :
    Identifiable G X Y ↔ QIdentifiable G (G.ancIn (Finset.univ \ X) Y) := by
  rw [Identifiable_iff_GIdentifiable_univ, QIdentifiable_iff_QGIdentifiable_univ]
  exact GIdentifiable_iff_Q_anc hXY

/-- **Proposition 2 (Tian 2003; Huang & Valtorta 2008)**:
    `Q[S]` is identifiable from `G` iff `Q[C]` is identifiable from `G` for every c-component `C` of `S`. -/
theorem QIdentifiable_iff_ccomps (G : SemiMarkovianGraph V U) (S : Finset V) :
    QIdentifiable G S ↔ ∀ C ∈ G.ccomps S, QIdentifiable G C := by
  simp_rw [QIdentifiable_iff_QGIdentifiable_univ]
  exact QGIdentifiable_iff_ccomps G {Finset.univ} S

/-- **Lemma 1 (Huang & Valtorta 2008 — Edge Monotonicity)**:
    Every model compatible with `G.eraseDirEdge a b` is also compatible with `G`.
    Consequently, if `P_X(Y)` is identifiable in `G`, it remains identifiable after deleting `(a, b)`
    (equivalently, adding a directed edge preserves non-identifiability). -/
theorem Identifiable_mono_eraseDirEdge {G : SemiMarkovianGraph V U} {a b : V}
    {X Y : Finset V} (hid : Identifiable G X Y) :
    Identifiable (G.eraseDirEdge a b) X Y := by
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  let lift (M : CausalModel (G.eraseDirEdge a b) D) : CausalModel G D :=
    { DomU := M.DomU
      finU := M.finU
      decU := M.decU
      nonemptyU := M.nonemptyU
      pU := M.pU
      pU_nonneg := M.pU_nonneg
      pU_sum_one := M.pU_sum_one
      pV := M.pV
      pV_nonneg := M.pV_nonneg
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat =>
        M.pV_local v o₁ o₂ l₁ l₂ hv (fun w hw => hdir w hw.1) hlat
      pV_sum_one := M.pV_sum_one }
  exact hid D (lift M₁) (lift M₂) hpos₁ hpos₂ heq obs

/-- **Hedge / C-Forest Characterization (Shpitser & Pearl 2006; Huang & Valtorta 2008)**:
    For a single c-component `S`, `Q[S]` is identifiable from `G` if and only if `G` contains NO
    `S`-rooted c-forest strictly containing `S`. -/
theorem QIdentifiable_single_iff_no_cforest {G : SemiMarkovianGraph V U} {S : Finset V}
    (hS : G.IsSingleCComp S) :
    QIdentifiable G S ↔ ¬ G.HasCForestWitness S Finset.univ := by
  rw [QIdentifiable_iff_QGIdentifiable_univ]
  constructor
  · intro hgid hcf
    have hsup : (({Finset.univ} : Finset (Finset V)).filter (fun A => S ⊆ A)).Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, Finset.subset_univ S⟩⟩
    apply not_QGIdentifiable_of_cforests hS hsup
    · intro A hA
      have hAe : A = Finset.univ := Finset.mem_singleton.mp (Finset.mem_filter.mp hA).1
      rwa [hAe]
    · exact hgid
  · intro hno
    rw [thm_main_kivva hS]
    refine ⟨Finset.univ, Finset.mem_singleton_self _, ?_⟩
    by_contra hne
    have hfalse : ID_Single_In G Finset.univ S = false := Bool.eq_false_iff.mpr hne
    exact hno (exists_cforest_of_ID_Single_In_false (Finset.subset_univ S) hS hfalse)

/-- **Main Completeness Theorem (Huang & Valtorta 2008)**:
    Tian & Pearl's `ID` algorithm is sound and complete for semi-Markovian causal models
    under positivity `𝕄⁺(G)`: for all disjoint `X, Y ⊆ V`,
    `ID G X Y = true ↔ Identifiable G X Y`. -/
theorem HuangValtorta_sound_and_complete {G : SemiMarkovianGraph V U} {X Y : Finset V}
    (hXY : Disjoint X Y) :
    ID G X Y = true ↔ Identifiable G X Y := by
  rw [Identifiable_iff_GIdentifiable_univ]
  exact GID_sound_and_complete hXY

/-! ### Formal Counterexample to Lemma 2 (`lemma: prp3 - 1`) in Appendix B of Kivva et al. (2022) -/

section KivvaLemma2Counterexample

/-- 4 vertices: `0 = X`, `1 = Y`, `2 = W₁`, `3 = W₂`. -/
private abbrev V_ce := Fin 4
/-- 3 confounders: `0 : W₁ ↔ Y`, `1 : Y ↔ X`, `2 : X ↔ W₂`. -/
private abbrev U_ce := Fin 3

/-- Graph `G_ce`: directed `X → W₁`, `W₁ → W₂`, `Y → W₂`; bidirected `W₁ ↔ Y`, `Y ↔ X`, `X ↔ W₂`. -/
private def G_ce : SemiMarkovianGraph V_ce U_ce where
  dir x y := (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 1 ∧ y = 3)
  decDir x y := inferInstanceAs (Decidable ((x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 1 ∧ y = 3)))
  uChild₁ u := match u with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0
  uChild₂ u := match u with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3
  uChild_ne u := by fin_cases u <;> decide
  acyclic v h := by
    have hlt : ∀ a b : V_ce,
        Relation.TransGen (fun x y : V_ce => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 1 ∧ y = 3)) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h1 =>
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h2 ih =>
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    exact lt_irrefl v.val (hlt v v h)

/-- **Counterexample to Lemma 2 of Kivva et al. (2022)**:
    In `G_ce` with `W = {W₁, W₂} = {2, 3}` and `e = (W₁, W₂) = (2, 3)` (so `W₁ ∈ W`),
    `Q[W]` is NOT identifiable in `G_ce`, yet `Q[W]` BECOMES identifiable in `G_ce.eraseDirEdge 2 3`! -/
theorem counterexample_kivva_lemma2 :
    (2 : V_ce) ∈ ({2, 3} : Finset V_ce) ∧
    G_ce.dir 2 3 ∧
    ¬ QIdentifiable G_ce ({2, 3} : Finset V_ce) ∧
    QIdentifiable (G_ce.eraseDirEdge 2 3) ({2, 3} : Finset V_ce) := by
  refine ⟨by decide, by simp [G_ce], ?_, ?_⟩
  · -- In G_ce, Q[{2, 3}] is NOT identifiable because ID_Single {3} = false!
    rw [QIdentifiable_iff_Identifiable, ← HuangValtorta_sound_and_complete disjoint_sdiff_self_left]
    decide
  · -- In G_ce.eraseDirEdge 2 3, Q[{2, 3}] IS identifiable!
    rw [QIdentifiable_iff_Identifiable, ← HuangValtorta_sound_and_complete disjoint_sdiff_self_left]
    decide

end KivvaLemma2Counterexample

end Causality
