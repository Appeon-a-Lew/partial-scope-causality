import Causality.PartialScopeCompleteness
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Soundness and Completeness of Single-Input Partial-Scope Identifiability (Case 4)

This file proves **Full Soundness AND Completeness** for Single-Input Partial-Scope General
Identifiability (`|𝒟| = 1`, single c-component target `Q[S]`, unrestricted finite domains):

Given a semi-Markovian graph `G`, disjoint `X₁, Y₁ ⊆ V`, and a single c-component `S ⊆ V`,
let `G_lp := latProjGraph G X₁ Y₁` be the latent-projection ADMG on `X₁` obtained by
marginalizing `W₁ = Anc_{G[V \ Y₁]}(X₁) \ X₁`. Then:

  `PGIdentifiable G {(X₁, Y₁)} S (Finset.univ \ S)`
  `↔ S ⊆ X₁ ∧ paOut G S ⊆ X₁ ∪ Y₁ ∧ ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true`
  `↔ S ⊆ X₁ ∧ paOut G S ⊆ X₁ ∪ Y₁ ∧ QIdentifiable (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁))`.

Main components:
1. `latProjGraph`: formal construction of the latent-projection semi-Markovian graph on `X₁`.
2. `LatProj_ID_Single_sound`: soundness by mirroring `ID_Single` on `G_lp` via ancestral
   marginalization and latent-projected Tian telescoping (`QXY_latProj_ccomp_telescoping`).
3. `exists_strictPos_counterexample_of_cforest`: strictly positive (`pV ≥ 1/4, pU = 1/4`)
   Walsh-Hadamard c-forest counterexample models on `G_lp`.
4. `depolK` / `depolKinv`: depolarizing noisy channels, chain composition, exact inversion,
   and algebraic perturbation bounds.
5. `lift_strictPos_latProj_model`: depolarizing noisy-channel lifting of strictly positive
   models from `G_lp` to `G`, preserving `QXY X₁ Y₁ = Pobs_lp` and `Q S = Q_lp S_lp`.
6. `LatProj_ID_Single_complete` & `PGIdentifiable_single_iff_latProj_ID`: full completeness
   and exact necessary-and-sufficient characterization.
-/

open scoped BigOperators

namespace Causality
namespace SingleInputLatProj

open GeneralizedQ PartialScope

section LatProjGraph

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Vertex type of the latent-projection ADMG on `X₁`. -/
abbrev Vlp (X₁ : Finset V) : Type := {v : V // v ∈ X₁}

/-- Directed edge in the latent projection when marginalizing `W`:
    a directed path `a → c →* b` whose intermediate vertices (including `c` if `c ≠ b`) lie in `W`. -/
def latProjDir (G : SemiMarkovianGraph V U) (W : Finset V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ c, G.dir a c ∧ reachVia G W c b

lemma reachVia_mono {G : SemiMarkovianGraph V U} {W' W : Finset V} (hsub : W' ⊆ W)
    {x y : V} (h : reachVia G W' x y) : reachVia G W x y :=
  Relation.ReflTransGen.mono (fun _ _ hp => ⟨hsub hp.1, hp.2⟩) x y h

lemma latProjBi_mono {G : SemiMarkovianGraph V U} {W' W : Finset V} (hsub : W' ⊆ W)
    {a b : V} (h : latProjBi G W' a b) : latProjBi G W a b := by
  rcases h with ⟨hne, ⟨w, hw, hwa, hwb⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
  · exact ⟨hne, Or.inl ⟨w, hsub hw, reachVia_mono hsub hwa, reachVia_mono hsub hwb⟩⟩
  · exact ⟨hne, Or.inr ⟨u, Or.inl ⟨reachVia_mono hsub h1, reachVia_mono hsub h2⟩⟩⟩
  · exact ⟨hne, Or.inr ⟨u, Or.inr ⟨reachVia_mono hsub h1, reachVia_mono hsub h2⟩⟩⟩

lemma reachVia_reflTransGen_dir {G : SemiMarkovianGraph V U} {W : Finset V}
    {x y : V} (h : reachVia G W x y) : Relation.ReflTransGen G.dir x y :=
  Relation.ReflTransGen.mono (fun _ _ hp => hp.2) x y h

lemma latProjDir_transGen {G : SemiMarkovianGraph V U} {W : Finset V}
    {a b : V} (h : latProjDir G W a b) : Relation.TransGen G.dir a b := by
  rcases h with ⟨_, c, hac, hcb⟩
  exact Relation.TransGen.head' hac (reachVia_reflTransGen_dir hcb)

/-- Unobserved confounder type of `latProjGraph G X₁ Y₁`: pairs `(a, b)` in `X₁`
    connected by a latent-projected bidirected edge across `W₁ = Anc_{G[V \ Y₁]}(X₁) \ X₁`. -/
abbrev Ulp (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) : Type :=
  {p : Vlp X₁ × Vlp X₁ // latProjBi G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) p.1.val p.2.val}

noncomputable instance (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    Fintype (Ulp G X₁ Y₁) := by
  classical exact Subtype.fintype _

instance (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    DecidableEq (Ulp G X₁ Y₁) :=
  Subtype.instDecidableEq

/-- The latent-projection semi-Markovian graph `G_lp` on `X₁` obtained by marginalizing
    `W₁ = Anc_{G[V \ Y₁]}(X₁) \ X₁`. -/
noncomputable def latProjGraph (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    SemiMarkovianGraph (Vlp X₁) (Ulp G X₁ Y₁) where
  dir a b := latProjDir G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) a.val b.val
  decDir a b := Classical.dec _
  uChild₁ p := p.val.1
  uChild₂ p := p.val.2
  uChild_ne p h := p.property.1 (congr_arg Subtype.val h)
  acyclic v h := by
    have hlift : ∀ a b : Vlp X₁,
        Relation.TransGen (fun x y : Vlp X₁ =>
          latProjDir G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) x.val y.val) a b →
        Relation.TransGen G.dir a.val b.val := by
      intro a b hab
      induction hab with
      | single h1 => exact latProjDir_transGen h1
      | tail _ h2 ih => exact ih.trans (latProjDir_transGen h2)
    exact G.acyclic v.val (hlift v v h)

/-- Any single c-component `S ⊆ X₁` in `G` remains a single c-component in `latProjGraph G X₁ Y₁`. -/
lemma isSingleCComp_latProj {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hS : G.IsSingleCComp S) (hSX : S ⊆ X₁) :
    (latProjGraph G X₁ Y₁).IsSingleCComp (S.subtype (· ∈ X₁)) := by
  let G_lp := latProjGraph G X₁ Y₁
  let S_lp := S.subtype (· ∈ X₁)
  refine ⟨?_, ?_⟩
  · rcases hS.1 with ⟨s₀, hs₀⟩
    exact ⟨⟨s₀, hSX hs₀⟩, Finset.mem_subtype.mpr hs₀⟩
  · intro x hx y hy
    have hxS : x.val ∈ S := Finset.mem_subtype.mp hx
    have hyS : y.val ∈ S := Finset.mem_subtype.mp hy
    have hpath := (G.mem_ccompOf_iff.mp (hS.2 x.val hxS y.val hyS)).2
    have hlift : ∀ a b : V, Relation.ReflTransGen (G.biAdjIn S) a b →
        ∀ (ha : a ∈ X₁) (hb : b ∈ X₁),
        Relation.ReflTransGen (G_lp.biAdjIn S_lp) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hp
      induction hp with
      | refl => intro ha hb; exact Relation.ReflTransGen.refl
      | @tail c d _ hcd ih =>
        intro ha hd
        have hcX : c ∈ X₁ := hSX hcd.1
        have hstep : G_lp.biAdjIn S_lp ⟨c, hcX⟩ ⟨d, hd⟩ := by
          rcases hcd with ⟨hcS, hdS, u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · have hne : c ≠ d := fun h => G.uChild_ne u (h1.trans (h.trans h2.symm))
            have hbi : latProjBi G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) c d :=
              ⟨hne, Or.inr ⟨u, Or.inl ⟨h1 ▸ Relation.ReflTransGen.refl, h2 ▸ Relation.ReflTransGen.refl⟩⟩⟩
            let p : Ulp G X₁ Y₁ := ⟨(⟨c, hcX⟩, ⟨d, hd⟩), hbi⟩
            exact ⟨Finset.mem_subtype.mpr hcS, Finset.mem_subtype.mpr hdS, p, Or.inl ⟨rfl, rfl⟩⟩
          · have hne : c ≠ d := fun h => G.uChild_ne u (h1.trans (h.symm.trans h2.symm))
            have hbi : latProjBi G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) c d :=
              ⟨hne, Or.inr ⟨u, Or.inr ⟨h2 ▸ Relation.ReflTransGen.refl, h1 ▸ Relation.ReflTransGen.refl⟩⟩⟩
            let p : Ulp G X₁ Y₁ := ⟨(⟨c, hcX⟩, ⟨d, hd⟩), hbi⟩
            exact ⟨Finset.mem_subtype.mpr hcS, Finset.mem_subtype.mpr hdS, p, Or.inl ⟨rfl, rfl⟩⟩
        exact Relation.ReflTransGen.tail (ih ha hcX) hstep
    exact G_lp.mem_ccompOf_iff.mpr ⟨hx, hlift x.val y.val hpath x.2 y.2⟩

/-- Equivalence between `QIdentifiable` and `ID_Single = true` on `latProjGraph G X₁ Y₁`. -/
lemma QIdentifiable_latProj_iff_ID_Single {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hS : G.IsSingleCComp S) (hSX : S ⊆ X₁) :
    QIdentifiable (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) ↔
    ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true := by
  have hS_lp := isSingleCComp_latProj (Y₁ := Y₁) hS hSX
  rw [QIdentifiable_iff_QGIdentifiable_univ, thm_main_kivva hS_lp]
  simp [ID_Single]

end LatProjGraph

/-! ### Part 2: Soundness of Latent-Projected `ID_Single` (Case 4) -/

section Soundness

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Helper: `QXY A (univ \ P)` equals `sumOver (P \ A) (Q P)` whenever `A ⊆ P`. -/
private lemma QXY_compl_eq_sumOver {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {A P : Finset V} (_hAP : A ⊆ P) (obs : ObsAssign D) :
    M.QXY A (Finset.univ \ P) obs = CausalModel.sumOver (P \ A) (M.Q P) obs := by
  rw [M.QXY_eq_sumOver]
  have h1 : Finset.univ \ (Finset.univ \ P) = P := by ext v; simp
  have h2 : Finset.univ \ (A ∪ (Finset.univ \ P)) = P \ A := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  rw [h1, h2]

/-- Helper: `G.ancIn (G.ancIn S X) X = G.ancIn S X`. -/
private lemma ancIn_ancIn_self (G : SemiMarkovianGraph V U) (S X : Finset V) :
    G.ancIn (G.ancIn S X) X = G.ancIn S X := by
  apply Finset.Subset.antisymm (G.ancIn_subset _ _)
  intro x hx
  rcases G.mem_ancIn_iff.mp hx with ⟨y, hy, hxS, hpath⟩
  have hyX : y ∈ X := (Finset.mem_inter.mp hy).1
  have hyA : y ∈ G.ancIn S X := G.inter_subset_ancIn S X hy
  have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn S) a b → b ∈ G.ancIn S X →
      Relation.ReflTransGen (G.dirIn (G.ancIn S X)) a b := by
    intro a b hp hb
    refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
    intro p q hpq hqb ih
    have hqA : q ∈ G.ancIn S X := by
      rcases G.mem_ancIn_iff.mp hb with ⟨y', hy', _, hby'⟩
      exact G.mem_ancIn_iff.mpr ⟨y', hy', hpq.2.1, hqb.trans hby'⟩
    have hpA : p ∈ G.ancIn S X := G.ancIn_closed hpq.1 hqA hpq.2.2
    exact Relation.ReflTransGen.head ⟨hpA, hqA, hpq.2.2⟩ ih
  exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨hyX, hyA⟩, hx, hlift x y hpath hyA⟩

/-- Helper: Any directed path in `G[P_A]` between `x ∈ A` and `b ∈ A` (where `P_A \ A ⊆ W₁`)
    projects to a directed path in `G_lp[A_lp]`. -/
private lemma dirIn_to_latProj_path {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {A_lp : Finset (Vlp X₁)} {P_A : Finset V}
    (hWA : P_A \ (A_lp.image Subtype.val) ⊆ G.ancIn (Finset.univ \ Y₁) X₁ \ X₁)
    {x b : V} (hxA : x ∈ A_lp.image Subtype.val) (hbA : b ∈ A_lp.image Subtype.val)
    (hpath : Relation.ReflTransGen (G.dirIn P_A) x b) :
    ∀ (hxX : x ∈ X₁) (hbX : b ∈ X₁),
      Relation.ReflTransGen ((latProjGraph G X₁ Y₁).dirIn A_lp) ⟨x, hxX⟩ ⟨b, hbX⟩ := by
  let A := A_lp.image Subtype.val
  let W₁ := G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
  let G_lp := latProjGraph G X₁ Y₁
  -- First, any path from c ∈ P_A to b ∈ A hits some first vertex a' ∈ A via W₁!
  have hfirst : ∀ c, Relation.ReflTransGen (G.dirIn P_A) c b →
      ∃ a' ∈ A, reachVia G W₁ c a' ∧ Relation.ReflTransGen (G.dirIn P_A) a' b := by
    intro c hp
    refine Relation.ReflTransGen.head_induction_on hp
      ⟨b, hbA, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩ ?_
    intro p q hpq hqb ih
    by_cases hpA : p ∈ A
    · exact ⟨p, hpA, Relation.ReflTransGen.refl, Relation.ReflTransGen.head hpq hqb⟩
    · rcases ih with ⟨a', ha'A, hqa', ha'b⟩
      have hpW : p ∈ W₁ := hWA (Finset.mem_sdiff.mpr ⟨hpq.1, hpA⟩)
      exact ⟨a', ha'A, Relation.ReflTransGen.head ⟨hpW, hpq.2.2⟩ hqa', ha'b⟩
  -- Strong induction on the path via `head_induction_on`? Better: prove for all `x ∈ A` by
  -- induction on the length of a `ReflTransGen` path (or by `WellFounded` on `TransGen G.dir`!).
  -- Since `G` is a finite DAG, `Relation.TransGen G.dir` is well-founded (actually `fun u v => G.dir v u` is WF),
  -- or simply induct on `n : ℕ` where `Relation.ReflTransGen` has `≤ n` steps!
  have hstep_n : ∀ n : ℕ, ∀ u : V, u ∈ A →
      (∃ l : List V, l.length ≤ n ∧ (∀ v ∈ l, v ∈ P_A) ∧
        (l = [] → u = b) ∧
        (∀ hne : l ≠ [], l.head hne = u ∧ G.dir (l.getLast hne) b) ∧
        (∀ i (hi : i + 1 < l.length), G.dir l[i] l[i + 1])) →
      ∀ (huX : u ∈ X₁) (hbX : b ∈ X₁),
        Relation.ReflTransGen (G_lp.dirIn A_lp) ⟨u, huX⟩ ⟨b, hbX⟩ := by
    intro n
    induction n with
    | zero =>
      intro u _ ⟨l, hlen, _, hemp, _, _⟩ huX hbX
      have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      have hub : u = b := hemp hl
      subst hub
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro u huA ⟨l, hlen, hlP, hemp, hhead, hchain⟩ huX hbX
      cases l with
      | nil =>
        have hub : u = b := hemp rfl
        subst hub
        exact Relation.ReflTransGen.refl
      | cons v rest =>
        have hvu : v = u := (hhead (List.cons_ne_nil v rest)).1
        subst v
        -- Follow `rest` until the first element in `A` (or `b` at the end)
        have hfind : ∀ (k : ℕ) (r : List V), r.length = k →
            (∀ z ∈ r, z ∈ P_A) →
            (r = [] → G.dir u b) →
            (∀ hne : r ≠ [], G.dir u (r.head hne) ∧ G.dir (r.getLast hne) b) →
            (∀ i (hi : i + 1 < r.length), G.dir r[i] r[i + 1]) →
            ∃ a' ∈ A, (∃ c, G.dir u c ∧ reachVia G W₁ c a') ∧
              (∃ l' : List V, l'.length ≤ r.length ∧ (∀ z ∈ l', z ∈ P_A) ∧
                (l' = [] → a' = b) ∧
                (∀ hne : l' ≠ [], l'.head hne = a' ∧ G.dir (l'.getLast hne) b) ∧
                (∀ i (hi : i + 1 < l'.length), G.dir l'[i] l'[i + 1])) := by
          intro k r
          induction k generalizing r with
          | zero =>
            intro hr _ hnil _ _
            have hr0 : r = [] := List.eq_nil_of_length_eq_zero hr
            exact ⟨b, hbA, ⟨b, hnil hr0, Relation.ReflTransGen.refl⟩,
              ⟨[], by simp, by simp, fun _ => rfl, fun h => absurd rfl h, fun _ hi => by simp at hi⟩⟩
          | succ k ihk =>
            intro hr hrP _ hne_dir hrchain
            cases r with
            | nil => simp at hr
            | cons c tail =>
              have huc : G.dir u c := (hne_dir (List.cons_ne_nil c tail)).1
              have hlast : G.dir ((c :: tail).getLast (List.cons_ne_nil c tail)) b :=
                (hne_dir (List.cons_ne_nil c tail)).2
              by_cases hcA : c ∈ A
              · refine ⟨c, hcA, ⟨c, huc, Relation.ReflTransGen.refl⟩,
                  ⟨c :: tail, le_rfl, hrP, fun h => absurd h (List.cons_ne_nil _ _),
                    fun _ => ⟨rfl, hlast⟩, hrchain⟩⟩
              · have hcW : c ∈ W₁ := hWA (Finset.mem_sdiff.mpr ⟨hrP c List.mem_cons_self, hcA⟩)
                have htail_find : ∀ (t : List V) (p : V),
                    p ∈ W₁ →
                    (∀ z ∈ t, z ∈ P_A) →
                    (t = [] → G.dir p b) →
                    (∀ hne : t ≠ [], G.dir p (t.head hne) ∧ G.dir (t.getLast hne) b) →
                    (∀ i (hi : i + 1 < t.length), G.dir t[i] t[i + 1]) →
                    ∃ a' ∈ A, reachVia G W₁ p a' ∧
                      (∃ l' : List V, l'.length ≤ t.length ∧ (∀ z ∈ l', z ∈ P_A) ∧
                        (l' = [] → a' = b) ∧
                        (∀ hne : l' ≠ [], l'.head hne = a' ∧ G.dir (l'.getLast hne) b) ∧
                        (∀ i (hi : i + 1 < l'.length), G.dir l'[i] l'[i + 1])) := by
                  intro t
                  induction t with
                  | nil =>
                    intro p hpW _ hpb _ _
                    exact ⟨b, hbA, Relation.ReflTransGen.single ⟨hpW, hpb rfl⟩,
                      ⟨[], by simp, by simp, fun _ => rfl, fun h => absurd rfl h,
                        fun _ hi => by simp at hi⟩⟩
                  | cons q ts iht =>
                    intro p hpW htP _ hne_t htchain
                    have hpq : G.dir p q := (hne_t (List.cons_ne_nil q ts)).1
                    have hlast_t : G.dir ((q :: ts).getLast (List.cons_ne_nil q ts)) b :=
                      (hne_t (List.cons_ne_nil q ts)).2
                    by_cases hqA : q ∈ A
                    · refine ⟨q, hqA, Relation.ReflTransGen.single ⟨hpW, hpq⟩,
                        ⟨q :: ts, le_rfl, htP, fun h => absurd h (List.cons_ne_nil _ _),
                          fun _ => ⟨rfl, hlast_t⟩, htchain⟩⟩
                    · have hqW : q ∈ W₁ :=
                        hWA (Finset.mem_sdiff.mpr ⟨htP q List.mem_cons_self, hqA⟩)
                      have htsP : ∀ z ∈ ts, z ∈ P_A := fun z hz => htP z (List.mem_cons_of_mem q hz)
                      have hts_nil : ts = [] → G.dir q b := by
                        rintro rfl; simpa using hlast_t
                      have hts_ne : ∀ hne : ts ≠ [], G.dir q (ts.head hne) ∧ G.dir (ts.getLast hne) b := by
                        intro hne
                        refine ⟨?_, ?_⟩
                        · have h0 := htchain 0 (by
                            have hpos : 0 < ts.length := List.length_pos_of_ne_nil hne
                            simp; omega)
                          simpa [List.head_eq_getElem_zero] using h0
                        · simpa [List.getLast_cons hne] using hlast_t
                      have hts_chain : ∀ i (hi : i + 1 < ts.length), G.dir ts[i] ts[i + 1] := by
                        intro i hi
                        exact htchain (i + 1) (by simp; omega)
                      rcases iht q hqW htsP hts_nil hts_ne hts_chain with ⟨a', ha'A, hqa', l', hl'len, hl'rest⟩
                      exact ⟨a', ha'A, Relation.ReflTransGen.head ⟨hpW, hpq⟩ hqa',
                        ⟨l', Nat.le_succ_of_le hl'len, hl'rest⟩⟩
                have htailP : ∀ z ∈ tail, z ∈ P_A := fun z hz => hrP z (List.mem_cons_of_mem c hz)
                have htail_nil : tail = [] → G.dir c b := by
                  rintro rfl; simpa using hlast
                have htail_ne : ∀ hne : tail ≠ [], G.dir c (tail.head hne) ∧ G.dir (tail.getLast hne) b := by
                  intro hne
                  refine ⟨?_, ?_⟩
                  · have h0 := hrchain 0 (by
                      have hpos : 0 < tail.length := List.length_pos_of_ne_nil hne
                      simp; omega)
                    simpa [List.head_eq_getElem_zero] using h0
                  · simpa [List.getLast_cons hne] using hlast
                have htail_chain : ∀ i (hi : i + 1 < tail.length), G.dir tail[i] tail[i + 1] := by
                  intro i hi; exact hrchain (i + 1) (by simp; omega)
                rcases htail_find tail c hcW htailP htail_nil htail_ne htail_chain with
                  ⟨a', ha'A, hca', l', hl'len, hl'rest⟩
                exact ⟨a', ha'A, ⟨c, huc, hca'⟩, ⟨l', Nat.le_succ_of_le hl'len, hl'rest⟩⟩
        have hrestP : ∀ z ∈ rest, z ∈ P_A := fun z hz => hlP z (List.mem_cons_of_mem u hz)
        have hrest_nil : rest = [] → G.dir u b := by
          rintro rfl; simpa using (hhead (List.cons_ne_nil u [])).2
        have hrest_ne : ∀ hne : rest ≠ [], G.dir u (rest.head hne) ∧ G.dir (rest.getLast hne) b := by
          intro hne
          refine ⟨?_, ?_⟩
          · have h0 := hchain 0 (by
              have hpos : 0 < rest.length := List.length_pos_of_ne_nil hne
              simp; omega)
            simpa [List.head_eq_getElem_zero] using h0
          · simpa [List.getLast_cons hne] using (hhead (List.cons_ne_nil u rest)).2
        have hrest_chain : ∀ i (hi : i + 1 < rest.length), G.dir rest[i] rest[i + 1] := by
          intro i hi; exact hchain (i + 1) (by simp; omega)
        rcases hfind rest.length rest rfl hrestP hrest_nil hrest_ne hrest_chain with
          ⟨a', ha'A, ⟨c, huc, hca'⟩, l', hl'len, hl'rest⟩
        have ha'X : a' ∈ X₁ := by
          rcases Finset.mem_image.mp ha'A with ⟨w, _, rfl⟩; exact w.2
        have hua'_ne : u ≠ a' := by
          intro h; subst h
          exact G.acyclic u (Relation.TransGen.head' huc (reachVia_reflTransGen_dir hca'))
        have hu_mem : (⟨u, huX⟩ : Vlp X₁) ∈ A_lp := by
          rcases Finset.mem_image.mp huA with ⟨w, hw, heq⟩
          have : w = ⟨u, huX⟩ := Subtype.ext heq
          rwa [← this]
        have ha'_mem : (⟨a', ha'X⟩ : Vlp X₁) ∈ A_lp := by
          rcases Finset.mem_image.mp ha'A with ⟨w, hw, heq⟩
          have : w = ⟨a', ha'X⟩ := Subtype.ext heq
          rwa [← this]
        have hdir_lp : G_lp.dirIn A_lp ⟨u, huX⟩ ⟨a', ha'X⟩ :=
          ⟨hu_mem, ha'_mem, hua'_ne, c, huc, hca'⟩
        have hlen' : l'.length ≤ n := by simp at hlen; omega
        exact Relation.ReflTransGen.head hdir_lp (ih a' ha'A ⟨l', hlen', hl'rest⟩ ha'X hbX)
  -- Convert `hpath : ReflTransGen (G.dirIn P_A) x b` into a list `l`
  have hlist : ∃ l : List V, (∀ v ∈ l, v ∈ P_A) ∧
      (l = [] → x = b) ∧
      (∀ hne : l ≠ [], l.head hne = x ∧ G.dir (l.getLast hne) b) ∧
      (∀ i (hi : i + 1 < l.length), G.dir l[i] l[i + 1]) := by
    refine Relation.ReflTransGen.head_induction_on hpath
      ⟨[], by simp, fun _ => rfl, fun h => absurd rfl h, fun _ hi => by simp at hi⟩ ?_
    intro p q hpq _ ih
    rcases ih with ⟨l, hlP, hnil, hne, hch⟩
    refine ⟨p :: l, ?_, fun h => absurd h (List.cons_ne_nil _ _), ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact hpq.1
      · exact hlP z hzl
    · intro _
      refine ⟨rfl, ?_⟩
      cases l with
      | nil => simpa [hnil rfl] using hpq.2.2
      | cons r rs => simpa [List.getLast_cons (List.cons_ne_nil r rs)] using (hne (List.cons_ne_nil r rs)).2
    · intro i hi
      cases i with
      | zero =>
        cases l with
        | nil => simp at hi
        | cons r rs =>
          have hrq : r = q := (hne (List.cons_ne_nil r rs)).1
          simpa [hrq] using hpq.2.2
      | succ j =>
        exact hch j (by simp at hi; omega)
  rcases hlist with ⟨l, hlP, hnil, hne, hch⟩
  exact fun hxX hbX => hstep_n l.length x hxA ⟨l, le_rfl, hlP, hnil, hne, hch⟩ hxX hbX

/-- Ancestral shrinking step for the latent-projected block invariant:
    if `P_A` is a valid block for `A_lp` and `B_lp` is ancestral in `G_lp[A_lp]`,
    then `P_B := G.ancIn P_A B` is a valid block for `B_lp` and
    `M.QXY B (V \ P_B) = sumOver (A \ B) (M.QXY A (V \ P_A))`. -/
private lemma ancestral_block_step {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {A_lp B_lp : Finset (Vlp X₁)} {P_A : Finset V}
    (hAnc_lp : (latProjGraph G X₁ Y₁).IsAncestralIn B_lp A_lp)
    (hAP : A_lp.image Subtype.val ⊆ P_A)
    (hPD : P_A ⊆ G.ancIn (Finset.univ \ Y₁) X₁)
    (hPX : P_A ∩ X₁ = A_lp.image Subtype.val) :
    let A := A_lp.image Subtype.val
    let B := B_lp.image Subtype.val
    let P_B := G.ancIn P_A B
    B ⊆ P_B ∧
    P_B ⊆ P_A ∧
    P_B ∩ X₁ = B ∧
    G.ancIn P_B B = P_B ∧
    (∀ {D : ObsDomain V} (M : CausalModel G D) (obs : ObsAssign D),
      M.QXY B (Finset.univ \ P_B) obs = CausalModel.sumOver (A \ B) (M.QXY A (Finset.univ \ P_A)) obs) := by
  intro A B P_B
  have hBA : B ⊆ A := Finset.image_subset_image hAnc_lp.1
  have hBP_A : B ⊆ P_A := hBA.trans hAP
  have hB_sub_PB : B ⊆ P_B := G.subset_ancIn hBP_A
  have hPB_sub_PA : P_B ⊆ P_A := G.ancIn_subset P_A B
  have hWA : P_A \ A ⊆ G.ancIn (Finset.univ \ Y₁) X₁ \ X₁ := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwP, hwA⟩
    refine Finset.mem_sdiff.mpr ⟨hPD hwP, ?_⟩
    intro hwX
    exact hwA (by dsimp only [A]; rw [← hPX]; exact Finset.mem_inter.mpr ⟨hwP, hwX⟩)
  have hPB_inter : P_B ∩ X₁ = B := by
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxPB, hxX⟩
      have hxA : x ∈ A := by dsimp only [A]; rw [← hPX]; exact Finset.mem_inter.mpr ⟨hPB_sub_PA hxPB, hxX⟩
      rcases G.mem_ancIn_iff.mp hxPB with ⟨b, hb, _, hpath⟩
      have hbB : b ∈ B := (Finset.mem_inter.mp hb).1
      have hbX : b ∈ X₁ := by
        rcases Finset.mem_image.mp hbB with ⟨w, _, rfl⟩; exact w.2
      have hlp_path := dirIn_to_latProj_path hWA hxA (hBA hbB) hpath hxX hbX
      have hb_lp : (⟨b, hbX⟩ : Vlp X₁) ∈ B_lp := by
        rcases Finset.mem_image.mp hbB with ⟨w, hw, heq⟩
        have : w = ⟨b, hbX⟩ := Subtype.ext heq
        rwa [← this]
      have hx_lp : (⟨x, hxX⟩ : Vlp X₁) ∈ B_lp := by
        refine Relation.ReflTransGen.head_induction_on hlp_path hb_lp ?_
        intro p q hpq _ ih
        exact hAnc_lp.2 p hpq.1 q ih hpq.2.2
      exact Finset.mem_image.mpr ⟨⟨x, hxX⟩, hx_lp, rfl⟩
    · intro x hx
      refine Finset.mem_inter.mpr ⟨hB_sub_PB hx, ?_⟩
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩; exact w.2
  refine ⟨hB_sub_PB, hPB_sub_PA, hPB_inter, ancIn_ancIn_self G P_A B, ?_⟩
  intro D M obs
  have hdisj_A : Disjoint A (Finset.univ \ P_A) :=
    Finset.disjoint_left.mpr (fun a ha hnot => (Finset.mem_sdiff.mp hnot).2 (hAP ha))
  have hdisj_B : Disjoint B (Finset.univ \ P_A) := Disjoint.mono_left hBA hdisj_A
  have hmarg := QXY_marginal M (X := A) (Y := Finset.univ \ P_A) (Z := A \ B)
    Finset.sdiff_subset hdisj_A obs
  rw [Finset.sdiff_sdiff_eq_self hBA] at hmarg
  rw [hmarg, M.QXY_eq_sumOver_anc hdisj_B obs]
  have hcomp : Finset.univ \ (Finset.univ \ P_A) = P_A := by ext v; simp
  rw [hcomp, QXY_compl_eq_sumOver M hB_sub_PB obs]

/-- Helper: Any `w ∈ P_k \ latProjBlock G W_k C_k` reaches some `b ∈ R_k` via `W_k`,
    where `P_k = G.ancIn P_B (C_k ∪ R_k)` and `W_k = P_k \ (C_k ∪ R_k)`. -/
private lemma reachVia_other_of_not_latProjBlock {G : SemiMarkovianGraph V U}
    {P_B C_k R_k : Finset V} (_hCR : C_k ∪ R_k ⊆ P_B)
    {w : V} (hw : w ∈ G.ancIn P_B (C_k ∪ R_k) \ latProjBlock G (G.ancIn P_B (C_k ∪ R_k) \ (C_k ∪ R_k)) C_k) :
    ∃ b ∈ R_k, reachVia G (G.ancIn P_B (C_k ∪ R_k) \ (C_k ∪ R_k)) w b := by
  classical
  let P_k := G.ancIn P_B (C_k ∪ R_k)
  let W_k := P_k \ (C_k ∪ R_k)
  rcases Finset.mem_sdiff.mp hw with ⟨hwP, hwNotB⟩
  have hmemB : ∀ v, v ∈ latProjBlock G W_k C_k ↔ v ∈ C_k ∨ (v ∈ W_k ∧ ∃ c ∈ C_k, reachVia G W_k v c) := by
    intro v; simp [latProjBlock]
  by_cases hwCR : w ∈ C_k ∪ R_k
  · rcases Finset.mem_union.mp hwCR with hwC | hwR
    · exact absurd ((hmemB w).mpr (Or.inl hwC)) hwNotB
    · exact ⟨w, hwR, Relation.ReflTransGen.refl⟩
  · rcases G.mem_ancIn_iff.mp hwP with ⟨x_end, hx_end, _, hpath⟩
    have hx_CR : x_end ∈ C_k ∪ R_k := (Finset.mem_inter.mp hx_end).1
    have hfirst : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a x_end → a ∈ P_k →
        ∃ x' ∈ C_k ∪ R_k, reachVia G W_k a x' := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp
        (fun _ => ⟨x_end, hx_CR, Relation.ReflTransGen.refl⟩) ?_
      intro p q hpq hqb ih hpP
      by_cases hpCR : p ∈ C_k ∪ R_k
      · exact ⟨p, hpCR, Relation.ReflTransGen.refl⟩
      · have hqP : q ∈ P_k := G.mem_ancIn_iff.mpr ⟨x_end, hx_end, hpq.2.1, hqb⟩
        rcases ih hqP with ⟨x', hx', hqx'⟩
        exact ⟨x', hx', Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpP, hpCR⟩, hpq.2.2⟩ hqx'⟩
    rcases hfirst w hpath hwP with ⟨x', hx'CR, hwx'⟩
    rcases Finset.mem_union.mp hx'CR with hx'C | hx'R
    · exact absurd ((hmemB w).mpr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hwP, hwCR⟩, x', hx'C, hwx'⟩)) hwNotB
    · exact ⟨x', hx'R, hwx'⟩

/-- **Latent-Projected Tian Telescoping Formula**:
    Given a valid block `P_B` for `B_lp` (`B ⊆ P_B ⊆ D₁`, `P_B ∩ X₁ = B`, `G.ancIn P_B B = P_B`),
    a c-component `C_lp ∈ G_lp.ccomps B_lp`, and a topological list `L_lp` of `B_lp` in `G_lp`,
    `M.QXY C (V \ latProjBlock G (P_B \ B) C)` equals the telescoping product of
    `M.QXY (Pre (k+1)) (V \ P_{k+1}) / M.QXY (Pre k) (V \ P_k)` over `k` with `L_lp[k] ∈ C_lp`! -/
theorem QXY_latProj_ccomp_telescoping {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {D : ObsDomain V} (M : CausalModel G D) (hpos : M.IsPositive)
    {B_lp C_lp : Finset (Vlp X₁)} {P_B : Finset V}
    (hBP : B_lp.image Subtype.val ⊆ P_B)
    (hPD : P_B ⊆ G.ancIn (Finset.univ \ Y₁) X₁)
    (hPX : P_B ∩ X₁ = B_lp.image Subtype.val)
    (hAncB : G.ancIn P_B (B_lp.image Subtype.val) = P_B)
    (hC : C_lp ∈ (latProjGraph G X₁ Y₁).ccomps B_lp)
    {L_lp : List (Vlp X₁)}
    (hmem : ∀ v, v ∈ L_lp ↔ v ∈ B_lp)
    (hord : ∀ (i j : ℕ) (hi : i < L_lp.length) (hj : j < L_lp.length),
      (latProjGraph G X₁ Y₁).dir L_lp[i] L_lp[j] → i < j)
    (obs : ObsAssign D) :
    let B := B_lp.image Subtype.val
    let C := C_lp.image Subtype.val
    let Pre (k : ℕ) : Finset V := (CausalModel.listPrefix L_lp k).image Subtype.val
    let Pk (k : ℕ) : Finset V := G.ancIn P_B (Pre k)
    M.QXY C (Finset.univ \ latProjBlock G (P_B \ B) C) obs =
      ∏ k ∈ (Finset.range L_lp.length).filter (fun k => ∃ hk : k < L_lp.length, L_lp[k] ∈ C_lp),
        M.QXY (Pre (k + 1)) (Finset.univ \ Pk (k + 1)) obs /
        M.QXY (Pre k) (Finset.univ \ Pk k) obs := by
  classical
  intro B C Pre Pk
  let G_lp := latProjGraph G X₁ Y₁
  let D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  let W₁ := D₁ \ X₁
  let Wk (k : ℕ) : Finset V := Pk k \ Pre k
  let Ck (k : ℕ) : Finset V := C ∩ Pre k
  let Rk (k : ℕ) : Finset V := (B \ C) ∩ Pre k
  let P1k (k : ℕ) : Finset V := latProjBlock G (Wk k) (Ck k)
  let P2k (k : ℕ) : Finset V := Pk k \ P1k k
  have hCB_lp : C_lp ⊆ B_lp := G_lp.ccomps_subset hC
  have hCB : C ⊆ B := Finset.image_subset_image hCB_lp
  have hWB_sub : P_B \ B ⊆ W₁ := by
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwP, hwB⟩
    exact Finset.mem_sdiff.mpr ⟨hPD hwP, fun hwX =>
      hwB (by dsimp only [B]; rw [← hPX]; exact Finset.mem_inter.mpr ⟨hwP, hwX⟩)⟩
  -- Properties of Pre k, Pk k, Wk k for every k
  have hstep_k : ∀ k,
      Pre k ⊆ Pk k ∧ Pk k ⊆ P_B ∧ Pk k ∩ X₁ = Pre k ∧ G.ancIn (Pk k) (Pre k) = Pk k ∧ Wk k ⊆ W₁ := by
    intro k
    have hAnc_k := CausalModel.listPrefix_isAncestralIn (G := G_lp) hmem hord k
    rcases ancestral_block_step hAnc_k hBP hPD hPX with ⟨h1, h2, h3, h4, _⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwPk, hwPre⟩
    exact Finset.mem_sdiff.mpr ⟨hPD (h2 hwPk), fun hwX =>
      hwPre (by dsimp only [Pre]; rw [← h3]; exact Finset.mem_inter.mpr ⟨hwPk, hwX⟩)⟩
  -- No latent-projected bidirected edge across W₁ between C and B \ C
  have hno_lp_W1 : ∀ a ∈ C, ∀ b ∈ B \ C, ¬ latProjBi G W₁ a b := by
    intro a ha b hb hbi
    rcases Finset.mem_image.mp ha with ⟨a', ha'C, rfl⟩
    rcases Finset.mem_sdiff.mp hb with ⟨hbB, hbNotC⟩
    rcases Finset.mem_image.mp hbB with ⟨b', hb'B, rfl⟩
    have hb'NotC : b' ∉ C_lp := fun h => hbNotC (Finset.mem_image.mpr ⟨b', h, rfl⟩)
    let p : Ulp G X₁ Y₁ := ⟨(a', b'), hbi⟩
    exact G_lp.ccomp_no_cross_confounder hC ha'C (Finset.mem_sdiff.mpr ⟨hb'B, hb'NotC⟩) (u := p) (Or.inl ⟨rfl, rfl⟩)
  -- Projected factorization at every k
  have hsplit_k : ∀ k,
      M.QXY (Pre k) (Finset.univ \ Pk k) obs =
      M.QXY (Ck k) (Finset.univ \ P1k k) obs * M.QXY (Rk k) (Finset.univ \ P2k k) obs := by
    intro k
    rcases hstep_k k with ⟨hPre_Pk, hPk_PB, _, hAnc_Pk, hWk_sub⟩
    have hPre_B : Pre k ⊆ B :=
      Finset.image_subset_image (CausalModel.listPrefix_isAncestralIn (G := G_lp) hmem hord k).1
    have hdisj_Y : Disjoint (Pre k) (Finset.univ \ Pk k) :=
      Finset.disjoint_left.mpr (fun x hx hnot => (Finset.mem_sdiff.mp hnot).2 (hPre_Pk hx))
    have hCR_disj : Disjoint (Ck k) (Rk k) :=
      Finset.disjoint_left.mpr (fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1)
    have hCR_union : Ck k ∪ Rk k = Pre k := by
      ext v; simp only [Ck, Rk, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hv
        by_cases hvC : v ∈ C
        · exact Or.inl ⟨hvC, hv⟩
        · exact Or.inr ⟨⟨hPre_B hv, hvC⟩, hv⟩
    have hanc_eq : G.ancIn (Finset.univ \ (Finset.univ \ Pk k)) (Pre k) = Pk k := by
      have hc : Finset.univ \ (Finset.univ \ Pk k) = Pk k := by ext v; simp
      rw [hc, hAnc_Pk]
    have hno_lp_k : ∀ a ∈ Ck k, ∀ b ∈ Rk k,
        ¬ latProjBi G (G.ancIn (Finset.univ \ (Finset.univ \ Pk k)) (Pre k) \ Pre k) a b := by
      intro a ha b hb hbi
      rw [hanc_eq] at hbi
      exact hno_lp_W1 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        (latProjBi_mono hWk_sub hbi)
    have hfac := QXY_factorize_latProj M hdisj_Y hCR_disj hCR_union hno_lp_k obs
    simpa only [hanc_eq, Wk, P1k, P2k] using hfac
  -- Monotonicity of Pre, Pk, Wk, P1k
  have hPre_mono : ∀ k, Pre k ⊆ Pre (k + 1) := by
    intro k
    by_cases hk : k < L_lp.length
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
      rw [CausalModel.listPrefix_succ hk]
      exact Finset.mem_insert_of_mem hv
    · have h1 : L_lp.take k = L_lp := List.take_of_length_le (Nat.le_of_not_lt hk)
      have h2 : L_lp.take (k + 1) = L_lp := List.take_of_length_le (by omega)
      simp [Pre, CausalModel.listPrefix, h1, h2]
  have hPk_mono : ∀ k, Pk k ⊆ Pk (k + 1) := fun k => G.ancIn_mono_right P_B (hPre_mono k)
  have hWk_mono : ∀ k, Wk k ⊆ Wk (k + 1) := by
    intro k w hw
    rcases Finset.mem_sdiff.mp hw with ⟨hwPk, hwPre⟩
    have hwNotX : w ∉ X₁ := fun hwX => hwPre ((hstep_k k).2.2.1 ▸ Finset.mem_inter.mpr ⟨hwPk, hwX⟩)
    have hwNotPre1 : w ∉ Pre (k + 1) := fun hw1 => by
      have : w ∈ X₁ := by rcases Finset.mem_image.mp hw1 with ⟨v, _, rfl⟩; exact v.2
      exact hwNotX this
    exact Finset.mem_sdiff.mpr ⟨hPk_mono k hwPk, hwNotPre1⟩
  have hP1k_mono : ∀ k, P1k k ⊆ P1k (k + 1) := by
    intro k w hw
    simp only [P1k, latProjBlock, Finset.mem_union, Finset.mem_filter] at hw ⊢
    rcases hw with hwC | ⟨hwW, c, hcC, hwc⟩
    · exact Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwC).1, hPre_mono k (Finset.mem_inter.mp hwC).2⟩)
    · exact Or.inr ⟨hWk_mono k hwW, c,
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hcC).1, hPre_mono k (Finset.mem_inter.mp hcC).2⟩,
        reachVia_mono (hWk_mono k) hwc⟩
  -- Key induction on m ≤ L_lp.length
  have hprefix_prod : ∀ m ≤ L_lp.length,
      M.QXY (Ck m) (Finset.univ \ P1k m) obs =
        ∏ k ∈ (Finset.range m).filter (fun k => ∃ hk : k < L_lp.length, L_lp[k] ∈ C_lp),
          M.QXY (Pre (k + 1)) (Finset.univ \ Pk (k + 1)) obs /
          M.QXY (Pre k) (Finset.univ \ Pk k) obs := by
    intro m hm
    induction m with
    | zero =>
      have hPre0 : Pre 0 = ∅ := by simp [Pre, CausalModel.listPrefix_zero]
      have hC0 : Ck 0 = ∅ := by simp [Ck, hPre0]
      have hP10 : P1k 0 = ∅ := by simp [P1k, latProjBlock, hC0]
      simp only [hC0, hP10, Finset.range_zero, Finset.filter_empty, Finset.prod_empty]
      rw [M.QXY_eq_Q_of_compl, M.Q_empty]
    | succ m ih =>
      have hm_lt : m < L_lp.length := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_succ_le hm)
      rw [Finset.range_add_one, Finset.filter_insert]
      have hPre_succ : Pre (m + 1) = insert L_lp[m].val (Pre m) := by
        simp [Pre, CausalModel.listPrefix_succ hm_lt]
      by_cases hLmC : L_lp[m] ∈ C_lp
      · have hcond : ∃ hk : m < L_lp.length, L_lp[m] ∈ C_lp := ⟨hm_lt, hLmC⟩
        rw [if_pos hcond, Finset.prod_insert (by simp), ← ih']
        have hLm_C : L_lp[m].val ∈ C := Finset.mem_image.mpr ⟨L_lp[m], hLmC, rfl⟩
        -- Show Rk (m + 1) = Rk m
        have hR_eq : Rk (m + 1) = Rk m := by
          ext v; simp only [Rk, hPre_succ, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hvB, hvNotC⟩, rfl | hvPre⟩
            · exact absurd hLm_C hvNotC
            · exact ⟨⟨hvB, hvNotC⟩, hvPre⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        -- Show P2k (m + 1) = P2k m!
        have hP2_eq : P2k (m + 1) = P2k m := by
          apply Finset.Subset.antisymm
          · -- P2k (m+1) ⊆ P2k m
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwPk1, hwNotP11⟩
            have hwNotP1 : w ∉ P1k m := fun h => hwNotP11 (hP1k_mono m h)
            refine Finset.mem_sdiff.mpr ⟨?_, hwNotP1⟩
            by_contra hwNotPk
            -- w ∈ Pk (m+1) \ Pk m: follow path in P_B to Pre (m+1); must hit L_lp[m].val via Wk (m+1)!
            rcases G.mem_ancIn_iff.mp hwPk1 with ⟨x_end, hx_end, _, hpath⟩
            have hx_end_Pre1 : x_end ∈ Pre (m + 1) := (Finset.mem_inter.mp hx_end).1
            -- Every vertex on the path to x_end is in Pk (m+1), and none can be in Pre m (else w ∈ Pk m)!
            have hnot_Pre : ∀ a, Relation.ReflTransGen (G.dirIn P_B) w a →
                Relation.ReflTransGen (G.dirIn P_B) a x_end → a ∉ Pre m := by
              intro a hwa hax haPre
              have haPB : a ∈ P_B := by
                have hPre_B : Pre m ⊆ B :=
                  Finset.image_subset_image (CausalModel.listPrefix_isAncestralIn (G := G_lp) hmem hord m).1
                exact hBP (hPre_B haPre)
              exact hwNotPk (G.mem_ancIn_iff.mpr ⟨a, Finset.mem_inter.mpr ⟨haPre, haPB⟩,
                (hstep_k (m + 1)).2.1 hwPk1, hwa⟩)
            have hx_eq : x_end = L_lp[m].val := by
              rw [hPre_succ] at hx_end_Pre1
              rcases Finset.mem_insert.mp hx_end_Pre1 with h | h
              · exact h
              · exact absurd h (hnot_Pre x_end hpath Relation.ReflTransGen.refl)
            subst hx_eq
            -- Now walk from w to L_lp[m].val; stop at first hit of L_lp[m].val; all prior vertices are in Wk (m+1)!
            have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P_B) a L_lp[m].val →
                Relation.ReflTransGen (G.dirIn P_B) w a →
                a ∈ Pk (m + 1) → reachVia G (Wk (m + 1)) a L_lp[m].val := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp
                (fun _ _ => Relation.ReflTransGen.refl) ?_
              intro p q hpq hqb ih hwp hpPk1
              by_cases hp_end : p = L_lp[m].val
              · subst hp_end; exact Relation.ReflTransGen.refl
              · have hpNotPre : p ∉ Pre m := hnot_Pre p hwp (Relation.ReflTransGen.head hpq hqb)
                have hpNotPre1 : p ∉ Pre (m + 1) := by
                  rw [hPre_succ]; simp [hp_end, hpNotPre]
                have hpWk1 : p ∈ Wk (m + 1) := Finset.mem_sdiff.mpr ⟨hpPk1, hpNotPre1⟩
                have hqPk1 : q ∈ Pk (m + 1) := G.mem_ancIn_iff.mpr ⟨L_lp[m].val, hx_end, hpq.2.1, hqb⟩
                exact Relation.ReflTransGen.head ⟨hpWk1, hpq.2.2⟩
                  (ih (Relation.ReflTransGen.tail hwp hpq) hqPk1)
            have hw_reach := hreach w hpath Relation.ReflTransGen.refl hwPk1
            have hLm_Ck1 : L_lp[m].val ∈ Ck (m + 1) :=
              Finset.mem_inter.mpr ⟨hLm_C, hPre_succ ▸ Finset.mem_insert_self _ _⟩
            by_cases hw_eq : w = L_lp[m].val
            · exact hwNotP11 (by simp [P1k, latProjBlock, hw_eq, hLm_Ck1])
            · have hwNotPre : w ∉ Pre m := fun h => hwNotPk ((hstep_k m).1 h)
              have hwNotPre1 : w ∉ Pre (m + 1) := by
                rw [hPre_succ]; simp [hw_eq, hwNotPre]
              exact hwNotP11 (by
                simp only [P1k, latProjBlock, Finset.mem_union, Finset.mem_filter]
                exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hwPk1, hwNotPre1⟩, L_lp[m].val, hLm_Ck1, hw_reach⟩)
          · -- P2k m ⊆ P2k (m+1)
            intro w hw
            rcases Finset.mem_sdiff.mp hw with ⟨hwPk, hwNotP1⟩
            refine Finset.mem_sdiff.mpr ⟨hPk_mono m hwPk, ?_⟩
            intro hwP11
            simp only [P1k, latProjBlock, Finset.mem_union, Finset.mem_filter] at hwP11
            rcases hwP11 with hwCk1 | ⟨hwWk1, c, hcCk1, hwc⟩
            · -- w ∈ Ck (m+1) ∩ Pk m ⇒ w ∈ C ∩ Pre m = Ck m ⊆ P1k m
              have hwX : w ∈ X₁ := by
                rcases Finset.mem_image.mp (Finset.mem_inter.mp hwCk1).2 with ⟨v, _, rfl⟩; exact v.2
              have hwPre : w ∈ Pre m := (hstep_k m).2.2.1 ▸ Finset.mem_inter.mpr ⟨hwPk, hwX⟩
              have hwCk : w ∈ Ck m := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwCk1).1, hwPre⟩
              exact hwNotP1 (by simp [P1k, latProjBlock, hwCk])
            · -- w ∈ Wk (m+1) ∩ Pk m ⇒ w ∈ Wk m; w ∈ P2k m reaches some b ∈ Rk m via Wk m!
              have hwW1 : w ∈ W₁ := (hstep_k (m + 1)).2.2.2.2 hwWk1
              have hCR_sub : Ck m ∪ Rk m = Pre m := by
                ext v; simp only [Ck, Rk, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                have hPre_B : Pre m ⊆ B :=
                  Finset.image_subset_image (CausalModel.listPrefix_isAncestralIn (G := G_lp) hmem hord m).1
                constructor
                · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
                · intro hv; by_cases hvC : v ∈ C
                  · exact Or.inl ⟨hvC, hv⟩
                  · exact Or.inr ⟨⟨hPre_B hv, hvC⟩, hv⟩
              have hPre_PB : Pre m ⊆ P_B := (hstep_k m).1.trans (hstep_k m).2.1
              have hw' : w ∈ G.ancIn P_B (Ck m ∪ Rk m) \
                  latProjBlock G (G.ancIn P_B (Ck m ∪ Rk m) \ (Ck m ∪ Rk m)) (Ck m) := by
                simpa only [hCR_sub] using hw
              rcases reachVia_other_of_not_latProjBlock (hCR_sub.symm ▸ hPre_PB) hw' with ⟨b, hbRk, hwb⟩
              rw [hCR_sub] at hwb
              have hcC : c ∈ C := (Finset.mem_inter.mp hcCk1).1
              have hbBC : b ∈ B \ C := (Finset.mem_inter.mp hbRk).1
              have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hbBC).2 (h ▸ hcC)
              exact hno_lp_W1 c hcC b hbBC
                ⟨hcb, Or.inl ⟨w, hwW1, reachVia_mono (hstep_k (m + 1)).2.2.2.2 hwc,
                  reachVia_mono (hstep_k m).2.2.2.2 hwb⟩⟩
        rw [hsplit_k (m + 1), hsplit_k m, hR_eq, hP2_eq]
        have hpos1 : M.QXY (Ck m) (Finset.univ \ P1k m) obs ≠ 0 :=
          ne_of_gt (M.QXY_pos_of_isPositive hpos _ _ obs)
        have hpos2 : M.QXY (Rk m) (Finset.univ \ P2k m) obs ≠ 0 :=
          ne_of_gt (M.QXY_pos_of_isPositive hpos _ _ obs)
        field_simp [hpos1, hpos2]
      · have hcond : ¬ ∃ hk : m < L_lp.length, L_lp[m] ∈ C_lp := by
          rintro ⟨_, h⟩; exact hLmC h
        rw [if_neg hcond, ← ih']
        have hLm_notC : L_lp[m].val ∉ C := by
          intro h; rcases Finset.mem_image.mp h with ⟨v, hvC, heq⟩
          exact hLmC (Subtype.ext heq ▸ hvC)
        have hC_eq : Ck (m + 1) = Ck m := by
          ext v; simp only [Ck, hPre_succ, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hvC, rfl | hvPre⟩
            · exact absurd hvC hLm_notC
            · exact ⟨hvC, hvPre⟩
          · rintro ⟨hvC, hvPre⟩; exact ⟨hvC, Or.inr hvPre⟩
        -- Show P1k (m + 1) = P1k m!
        have hP1_eq : P1k (m + 1) = P1k m := by
          apply Finset.Subset.antisymm _ (hP1k_mono m)
          intro w hw
          simp only [P1k, latProjBlock, hC_eq, Finset.mem_union, Finset.mem_filter] at hw ⊢
          rcases hw with hwC | ⟨hwWk1, c, hcCk, hwc⟩
          · exact Or.inl hwC
          · -- Every vertex on the reachVia G (Wk (m+1)) path from w to c ∈ Ck m ⊆ Pre m lies in Pk m!
            have hcPre : c ∈ Pre m := (Finset.mem_inter.mp hcCk).2
            have hcPB : c ∈ P_B := (hstep_k m).2.1 ((hstep_k m).1 hcPre)
            have hlift : ∀ a, reachVia G (Wk (m + 1)) a c →
                a ∈ Pk m ∧ reachVia G (Wk m) a c := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp
                ⟨(hstep_k m).1 hcPre, Relation.ReflTransGen.refl⟩ ?_
              intro p q ⟨hpWk1, hpq⟩ _ ⟨hqPk, hqc⟩
              have hpPB : p ∈ P_B := (hstep_k (m + 1)).2.1 (Finset.mem_sdiff.mp hpWk1).1
              have hpPk : p ∈ Pk m := G.ancIn_closed hpPB hqPk hpq
              have hpNotPre : p ∉ Pre m := fun h => (Finset.mem_sdiff.mp hpWk1).2 (hPre_mono m h)
              exact ⟨hpPk, Relation.ReflTransGen.head ⟨Finset.mem_sdiff.mpr ⟨hpPk, hpNotPre⟩, hpq⟩ hqc⟩
            rcases hlift w hwc with ⟨hwPk, hwc_m⟩
            have hwNotPre : w ∉ Pre m := fun h => (Finset.mem_sdiff.mp hwWk1).2 (hPre_mono m h)
            exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hwPk, hwNotPre⟩, c, hcCk, hwc_m⟩
        rw [hC_eq, hP1_eq]
  have hfinal := hprefix_prod L_lp.length le_rfl
  have hPreL : Pre L_lp.length = B := by
    simp only [Pre, CausalModel.listPrefix_length, B]
    ext v; simp only [Finset.mem_image, List.mem_toFinset, hmem]
  have hCL : Ck L_lp.length = C := by
    simp only [Ck, hPreL, Finset.inter_eq_left.mpr hCB]
  have hPkL : Pk L_lp.length = P_B := by simpa only [Pk, hPreL, B] using hAncB
  have hP1L : P1k L_lp.length = latProjBlock G (P_B \ B) C := by
    simp only [P1k, Wk, hPkL, hPreL, hCL]
  rwa [hCL, hP1L] at hfinal

/-- Corollary: Under positivity, agreeing on `QXY B (V \ P_B)` implies agreeing on
    `QXY C (V \ P_C)` for every c-component `C_lp ∈ G_lp.ccomps B_lp`, preserving the block invariant! -/
private lemma QXY_latProj_ccomp_step {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {B_lp C_lp : Finset (Vlp X₁)} {P_B : Finset V}
    (hBP : B_lp.image Subtype.val ⊆ P_B)
    (hPD : P_B ⊆ G.ancIn (Finset.univ \ Y₁) X₁)
    (hPX : P_B ∩ X₁ = B_lp.image Subtype.val)
    (hAncB : G.ancIn P_B (B_lp.image Subtype.val) = P_B)
    (hC : C_lp ∈ (latProjGraph G X₁ Y₁).ccomps B_lp) :
    let B := B_lp.image Subtype.val
    let C := C_lp.image Subtype.val
    let P_C := latProjBlock G (P_B \ B) C
    C ⊆ P_C ∧
    P_C ⊆ G.ancIn (Finset.univ \ Y₁) X₁ ∧
    P_C ∩ X₁ = C ∧
    G.ancIn P_C C = P_C ∧
    (∀ {D : ObsDomain V} {M₁ M₂ : CausalModel G D},
      M₁.IsPositive → M₂.IsPositive →
      (∀ obs, M₁.QXY B (Finset.univ \ P_B) obs = M₂.QXY B (Finset.univ \ P_B) obs) →
      ∀ obs, M₁.QXY C (Finset.univ \ P_C) obs = M₂.QXY C (Finset.univ \ P_C) obs) := by
  classical
  intro B C P_C
  let G_lp := latProjGraph G X₁ Y₁
  have hCB : C ⊆ B := Finset.image_subset_image (G_lp.ccomps_subset hC)
  have hC_sub_PC : C ⊆ P_C := by
    intro v hv; simp [P_C, latProjBlock, hv]
  have hPC_sub_PB : P_C ⊆ P_B := by
    intro v hv
    simp only [P_C, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvC | ⟨hvW, _⟩
    · exact hBP (hCB hvC)
    · exact (Finset.mem_sdiff.mp hvW).1
  have hPC_inter : P_C ∩ X₁ = C := by
    ext v; simp only [P_C, latProjBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hvC | ⟨hvW, _⟩, hvX⟩
      · exact hvC
      · exact absurd (by dsimp only [B]; rw [← hPX]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hvX⟩)
          (Finset.mem_sdiff.mp hvW).2
    · intro hvC
      refine ⟨Or.inl hvC, ?_⟩
      rcases Finset.mem_image.mp hvC with ⟨w, _, rfl⟩; exact w.2
  have hAncC : G.ancIn P_C C = P_C := by
    apply Finset.Subset.antisymm (G.ancIn_subset P_C C)
    intro v hv
    simp only [P_C, latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with hvC | ⟨hvW, c, hcC, hvc⟩
    · exact G.subset_ancIn hC_sub_PC hvC
    · have hlift : ∀ a, reachVia G (P_B \ B) a c → a ∈ G.ancIn P_C C := by
        intro a hp
        refine Relation.ReflTransGen.head_induction_on hp (G.subset_ancIn hC_sub_PC hcC) ?_
        intro p q ⟨hpW, hpq⟩ hqc ih
        have hpPC : p ∈ P_C := by
          simp only [P_C, latProjBlock, Finset.mem_union, Finset.mem_filter]
          exact Or.inr ⟨hpW, c, hcC, Relation.ReflTransGen.head ⟨hpW, hpq⟩ hqc⟩
        exact G.ancIn_closed hpPC ih hpq
      exact hlift v hvc
  refine ⟨hC_sub_PC, hPC_sub_PB.trans hPD, hPC_inter, hAncC, ?_⟩
  intro D M₁ M₂ hpos₁ hpos₂ heq obs
  rcases G_lp.exists_topo_list B_lp with ⟨L_lp, _, hmem, hord⟩
  rw [QXY_latProj_ccomp_telescoping M₁ hpos₁ hBP hPD hPX hAncB hC hmem hord obs,
      QXY_latProj_ccomp_telescoping M₂ hpos₂ hBP hPD hPX hAncB hC hmem hord obs]
  apply Finset.prod_congr rfl
  intro k _
  have hpref : ∀ m,
      M₁.QXY ((CausalModel.listPrefix L_lp m).image Subtype.val)
        (Finset.univ \ G.ancIn P_B ((CausalModel.listPrefix L_lp m).image Subtype.val)) obs =
      M₂.QXY ((CausalModel.listPrefix L_lp m).image Subtype.val)
        (Finset.univ \ G.ancIn P_B ((CausalModel.listPrefix L_lp m).image Subtype.val)) obs := by
    intro m
    have hAnc_m := CausalModel.listPrefix_isAncestralIn (G := G_lp) hmem hord m
    rcases ancestral_block_step hAnc_m hBP hPD hPX with ⟨_, _, _, _, hstep_m⟩
    rw [hstep_m M₁ obs, hstep_m M₂ obs]
    exact CausalModel.sumOver_congr (fun o _ => heq o)
  rw [hpref (k + 1), hpref k]

/-- **Soundness of Single-Input Latent-Projected `ID_Single` (Case 4)**:
    If `S` is a single c-component, `X₁, Y₁` are disjoint, `S ⊆ X₁`, `paOut G S ⊆ X₁ ∪ Y₁`,
    and `ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true`,
    then `Q[S]` is p-g-identifiable from `{(X₁, Y₁)}` on ALL finite domains! -/
theorem LatProj_ID_Single_sound {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hS : G.IsSingleCComp S) (hDisj : Disjoint X₁ Y₁)
    (hSX : S ⊆ X₁) (hpa : paOut G S ⊆ X₁ ∪ Y₁)
    (hid : ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true) :
    PGIdentifiable G {(X₁, Y₁)} S (Finset.univ \ S) := by
  let G_lp := latProjGraph G X₁ Y₁
  let S_lp := S.subtype (· ∈ X₁)
  let D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  have hS_lp : G_lp.IsSingleCComp S_lp := isSingleCComp_latProj hS hSX
  simp only [ID_Single, ID_Single_In, decide_eq_true_eq] at hid
  rcases hid with ⟨_, hfinal⟩
  intro Dom M₁ M₂ hpos₁ hpos₂ heq
  -- Invariant at step n for A_lp = (idStep G_lp S_lp)^[n] Finset.univ:
  -- there exists a block P_A with A ⊆ P_A ⊆ D₁, P_A ∩ X₁ = A, G.ancIn P_A A = P_A,
  -- and M₁.QXY A (V \ P_A) = M₂.QXY A (V \ P_A).
  have hinv : ∀ n : ℕ,
      let A_lp := (idStep G_lp S_lp)^[n] Finset.univ
      let A := A_lp.image Subtype.val
      S_lp ⊆ A_lp ∧
      ∃ P_A : Finset V,
        A ⊆ P_A ∧ P_A ⊆ D₁ ∧ P_A ∩ X₁ = A ∧ G.ancIn P_A A = P_A ∧
        ∀ obs, M₁.QXY A (Finset.univ \ P_A) obs = M₂.QXY A (Finset.univ \ P_A) obs := by
    intro n
    induction n with
    | zero =>
      refine ⟨Finset.subset_univ S_lp, D₁, ?_, Finset.Subset.rfl, ?_, ?_, ?_⟩
      · have himg : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
        rw [Function.iterate_zero, id_eq, himg]
        exact G.subset_ancIn (fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩)
      · have himg : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
        rw [Function.iterate_zero, id_eq, himg]
        exact Finset.inter_eq_right.mpr (G.subset_ancIn (fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩))
      · have himg : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
        rw [Function.iterate_zero, id_eq, himg]
        exact ancIn_ancIn_self G (Finset.univ \ Y₁) X₁
      · intro obs
        have himg : (Finset.univ : Finset (Vlp X₁)).image Subtype.val = X₁ := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨w, hw⟩ => hw ▸ w.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
        rw [Function.iterate_zero, id_eq, himg]
        have hX_D1 : X₁ ⊆ D₁ := G.subset_ancIn (fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩)
        rw [QXY_compl_eq_sumOver M₁ hX_D1 obs, QXY_compl_eq_sumOver M₂ hX_D1 obs,
            ← M₁.QXY_eq_sumOver_anc hDisj obs, ← M₂.QXY_eq_sumOver_anc hDisj obs]
        exact heq (X₁, Y₁) (Finset.mem_singleton_self _) obs
    | succ n ih =>
      rcases ih with ⟨hSA_lp, P_A, hAP, hPD, hPX, _, hQXY_A⟩
      rw [Function.iterate_succ_apply']
      set A_lp := (idStep G_lp S_lp)^[n] Finset.univ
      set B_lp := G_lp.ancIn A_lp S_lp
      set C_lp := idStep G_lp S_lp A_lp
      have hS_B : S_lp ⊆ B_lp := G_lp.subset_ancIn hSA_lp
      have hS_C : S_lp ⊆ C_lp := G_lp.subset_ccompOfSet hS_B
      -- Step (a): Ancestral marginalization in G_lp[A_lp]
      have hAnc_lp : G_lp.IsAncestralIn B_lp A_lp := G_lp.ancIn_isAncestralIn A_lp S_lp
      rcases ancestral_block_step hAnc_lp hAP hPD hPX with
        ⟨hBP, hPB_PA, hPB_X, hAncB, hmarg_B⟩
      have hQXY_B : ∀ obs,
          M₁.QXY (B_lp.image Subtype.val) (Finset.univ \ G.ancIn P_A (B_lp.image Subtype.val)) obs =
          M₂.QXY (B_lp.image Subtype.val) (Finset.univ \ G.ancIn P_A (B_lp.image Subtype.val)) obs := by
        intro obs
        rw [hmarg_B M₁ obs, hmarg_B M₂ obs]
        exact CausalModel.sumOver_congr (fun o _ => hQXY_A o)
      -- Step (b): Latent-projected c-component telescoping in G_lp[B_lp]
      rcases hS_lp.1 with ⟨s₀, hs₀⟩
      have hC_eq : C_lp = G_lp.ccompOf B_lp s₀ :=
        G_lp.ccompOfSet_eq_ccompOf_of_isSingleCComp hS_B hS_lp hs₀
      have hC_mem : C_lp ∈ G_lp.ccomps B_lp := by
        rw [hC_eq]; exact Finset.mem_image.mpr ⟨s₀, hS_B hs₀, rfl⟩
      rcases QXY_latProj_ccomp_step hBP (hPB_PA.trans hPD) hPB_X hAncB hC_mem with
        ⟨hCP, hPC_D, hPC_X, hAncC, htel⟩
      exact ⟨hS_C, _, hCP, hPC_D, hPC_X, hAncC, htel hpos₁ hpos₂ hQXY_B⟩
  -- Apply invariant at n = Fintype.card (Vlp X₁) where A_lp = S_lp!
  rcases hinv (Fintype.card (Vlp X₁)) with ⟨_, P_S, hSP, hPD, hPX, hAncS, hQXY_S⟩
  rw [hfinal] at hSP hPX hAncS hQXY_S
  have hS_img : S_lp.image Subtype.val = S := by
    ext v; simp only [S_lp, Finset.mem_image, Finset.mem_subtype]
    exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨⟨v, hSX hv⟩, hv, rfl⟩⟩
  rw [hS_img] at hSP hPX hAncS hQXY_S
  -- Because paOut G S ⊆ X₁ ∪ Y₁, P_S = S!
  have hPS_eq : P_S = S := by
    apply Finset.Subset.antisymm _ hSP
    intro w hwP
    by_contra hwNotS
    have hwAnc : w ∈ G.ancIn P_S S := hAncS.symm ▸ hwP
    rcases G.mem_ancIn_iff.mp hwAnc with ⟨s, hs, _, hpath⟩
    have hsS : s ∈ S := (Finset.mem_inter.mp hs).1
    -- Find the last edge on hpath entering S: p ∈ P_S \ S, s' ∈ S, G.dir p s'
    have hex_edge : ∀ a, Relation.ReflTransGen (G.dirIn P_S) a s → a ∉ S →
        ∃ p ∈ P_S, p ∉ S ∧ ∃ s' ∈ S, G.dir p s' := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hsS h) ?_
      intro p q hpq _ ih hpNotS
      by_cases hqS : q ∈ S
      · exact ⟨p, hpq.1, hpNotS, q, hqS, hpq.2.2⟩
      · exact ih hqS
    rcases hex_edge w hpath hwNotS with ⟨p, hpP, hpNotS, s', hs'S, hdir⟩
    have hp_pa : p ∈ paOut G S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpNotS, s', hs'S, hdir⟩
    have hp_XY : p ∈ X₁ ∪ Y₁ := hpa hp_pa
    have hp_notY : p ∉ Y₁ := (Finset.mem_sdiff.mp (G.ancIn_subset (Finset.univ \ Y₁) X₁ (hPD hpP))).2
    have hpX : p ∈ X₁ := (Finset.mem_union.mp hp_XY).resolve_right hp_notY
    exact hpNotS (hPX ▸ Finset.mem_inter.mpr ⟨hpP, hpX⟩)
  rw [hPS_eq] at hQXY_S
  exact hQXY_S

end Soundness

/-! ### Part 3: Strictly Positive Walsh-Hadamard C-Forest Counterexample -/

section StrictPosCForest

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

private def chiB (b : Bool) : ℝ := if b then -1 else 1

private lemma chiB_sq (b : Bool) : chiB b * chiB b = 1 := by
  cases b <;> simp [chiB]

private lemma prod_chiB_pm_one {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    ∏ a ∈ s, chiB (f a) = 1 ∨ ∏ a ∈ s, chiB (f a) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> cases f a <;> simp [chiB]

/-- Walsh-Hadamard expectation over an edge set `E` that connects `S`:
    the product of `chiB (lat u)` over all `v ∈ K` and `u ∈ E` touching `v`
    averages to `1` if `K = ∅` or `K = S`, and `0` for every proper nonempty `K ⊂ S`. -/
private lemma walsh_expectation_connected {G : SemiMarkovianGraph V U} {S : Finset V} {E : Finset U}
    (hE_sub : ∀ u ∈ E, G.uChild₁ u ∈ S ∧ G.uChild₂ u ∈ S)
    (hE_conn : ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (G.edgeAdj E S) x y)
    {K : Finset V} (hKS : K ⊆ S) :
    (∑ lat : U → Bool,
      (∏ v ∈ K, ∏ u ∈ E.filter (fun u => G.uHasChild u v), chiB (lat u)) *
      (∏ _u : U, ((1 : ℝ) / 2))) =
    if K = ∅ ∨ K = S then 1 else 0 := by
  have hswap : ∀ lat : U → Bool,
      (∏ v ∈ K, ∏ u ∈ E.filter (fun u => G.uHasChild u v), chiB (lat u)) =
      ∏ u : U, (if u ∈ E ∧ (G.uChild₁ u ∈ K ↔ ¬ G.uChild₂ u ∈ K) then chiB (lat u) else 1) := by
    intro lat
    have hstep1 : (∏ v ∈ K, ∏ u ∈ E.filter (fun u => G.uHasChild u v), chiB (lat u)) =
        ∏ v ∈ K, ∏ u : U, (if u ∈ E ∧ G.uHasChild u v then chiB (lat u) else 1) := by
      apply Finset.prod_congr rfl; intro v _
      rw [← Finset.prod_filter]; congr 1; ext u; simp
    rw [hstep1, Finset.prod_comm]
    apply Finset.prod_congr rfl; intro u _
    by_cases hu : u ∈ E
    · have hsub_pair : K.filter (fun v => G.uHasChild u v) =
          ({G.uChild₁ u, G.uChild₂ u} : Finset V).filter (fun v => v ∈ K) := by
        ext v; simp only [Finset.mem_filter, SemiMarkovianGraph.uHasChild, Finset.mem_insert,
          Finset.mem_singleton, eq_comm]; tauto
      have h1 : (∏ v ∈ K, if u ∈ E ∧ G.uHasChild u v then chiB (lat u) else 1) =
          ∏ v ∈ K.filter (fun v => G.uHasChild u v), chiB (lat u) := by
        rw [← Finset.prod_filter]; congr 1; ext v; simp [hu]
      rw [h1, hsub_pair, Finset.filter_insert, Finset.filter_singleton]
      by_cases h1K : G.uChild₁ u ∈ K <;> by_cases h2K : G.uChild₂ u ∈ K
      · simp [h1K, h2K, hu, G.uChild_ne u]; cases lat u <;> simp [chiB]
      · simp [h1K, h2K, hu]
      · simp [h1K, h2K, hu]
      · simp [h1K, h2K, hu]
    · simp [hu]
  simp_rw [hswap, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (u : U) (b : Bool) =>
    (if u ∈ E ∧ (G.uChild₁ u ∈ K ↔ ¬ G.uChild₂ u ∈ K) then chiB b else 1) * ((1 : ℝ) / 2))]
  have hfac : ∀ u : U,
      (∑ b : Bool, (if u ∈ E ∧ (G.uChild₁ u ∈ K ↔ ¬ G.uChild₂ u ∈ K) then chiB b else 1) *
        ((1 : ℝ) / 2)) =
      if u ∈ E ∧ (G.uChild₁ u ∈ K ↔ ¬ G.uChild₂ u ∈ K) then 0 else 1 := by
    intro u; split_ifs
    · simp [chiB]
    · simp
  simp_rw [hfac]
  split_ifs with htriv
  · apply Finset.prod_eq_one; intro u _; rw [if_neg]; rintro ⟨hu, hcross⟩
    rcases htriv with rfl | rfl
    · simp at hcross
    · have h12 := hE_sub u hu; simp [h12.1, h12.2] at hcross
  · push_neg at htriv
    have hKne : K.Nonempty := htriv.1
    have hSKne : (S \ K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      exact htriv.2 (Finset.Subset.antisymm hKS (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    rcases hKne with ⟨x, hxK⟩; rcases hSKne with ⟨y, hySK⟩
    have hyS : y ∈ S := (Finset.mem_sdiff.mp hySK).1
    have hyK : y ∉ K := (Finset.mem_sdiff.mp hySK).2
    have hpath := hE_conn x (hKS hxK) y hyS
    have hcross_ex : ∀ z, Relation.ReflTransGen (G.edgeAdj E S) x z → z ∉ K →
        ∃ u ∈ E, (G.uChild₁ u ∈ K ↔ ¬ G.uChild₂ u ∈ K) := by
      intro z hp
      induction hp with
      | refl => intro hxNot; exact absurd hxK hxNot
      | @tail a b _ hab ih =>
        intro hbK
        by_cases haK : a ∈ K
        · rcases hab with ⟨_, _, u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨u, hu, by simp [haK, hbK]⟩
          · exact ⟨u, hu, by simp [haK, hbK]⟩
        · exact ih haK
    rcases hcross_ex y hpath hyK with ⟨u, hu, hcross⟩
    exact Finset.prod_eq_zero (Finset.mem_univ u) (if_pos ⟨hu, hcross⟩)

/-- **Strictly Positive Walsh-Hadamard C-Forest Counterexample**:
    If `R` is a single c-component in `G` and `G` has an `R`-rooted c-forest `F` strictly
    containing `R`, then there exist TWO models `M₁, M₂ : CausalModel G (binObsDom V)` sharing
    the SAME latent domain `Bool × Bool` and uniform `pU = 1/4`, with EVERY conditional probability
    `pV v obs lat > 0` EVERYWHERE, such that `M₁.Pobs = M₂.Pobs` yet `M₁.Q R ≠ M₂.Q R`! -/
theorem exists_strictPos_counterexample_of_cforest {G : SemiMarkovianGraph V U} {R : Finset V}
    (hR : G.IsSingleCComp R) (hcf : G.HasCForestWitness R Finset.univ) :
    ∃ (M₁ M₂ : CausalModel G (binObsDom V)),
      M₁.DomU = (fun _ => Bool × Bool) ∧
      M₂.DomU = (fun _ => Bool × Bool) ∧
      (∀ u x, 0 < M₁.pU u x) ∧ (∀ u x, 0 < M₂.pU u x) ∧
      (∀ v obs lat, 0 < M₁.pV v obs lat) ∧ (∀ v obs lat, 0 < M₂.pV v obs lat) ∧
      (∀ obs, M₁.Pobs obs = M₂.Pobs obs) ∧
      (∃ obs, M₁.Q R obs ≠ M₂.Q R obs) := by
  classical
  rcases hcf with ⟨F, hRB_ssub, _⟩
  let B := F.verts
  have hRB : R ⊆ B := hRB_ssub.subset
  rcases hR.1 with ⟨s₀, hs₀R⟩
  have hdiff_ne : (B \ R).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hRB_ssub.not_subset h)
  rcases hdiff_ne with ⟨t₀, ht₀⟩
  have ht₀B : t₀ ∈ B := (Finset.mem_sdiff.mp ht₀).1
  have ht₀NotR : t₀ ∉ R := (Finset.mem_sdiff.mp ht₀).2
  -- Unique child map on B \ R
  let childF (w : V) : V :=
    if hw : w ∈ B \ R then (F.nonroot_unique_child w hw).exists.choose else s₀
  have hchildF_spec : ∀ w (hw : w ∈ B \ R), F.dirEdge w (childF w) := fun w hw => by
    dsimp only [childF]; rw [dif_pos hw]; exact (F.nonroot_unique_child w hw).exists.choose_spec
  have hchildF_mem : ∀ w ∈ B \ R, childF w ∈ B := fun w hw =>
    (F.dir_sub w (childF w) (hchildF_spec w hw)).2.1
  have hdir_iff_childF : ∀ w (hw : w ∈ B \ R) (v : V), F.dirEdge w v ↔ childF w = v := by
    intro w hw v
    constructor
    · intro h; exact ((F.nonroot_unique_child w hw).unique (hchildF_spec w hw) h)
    · rintro rfl; exact hchildF_spec w hw
  -- Coefficients c_v (on B) and d_r (on R):
  -- |c_v| = 1/4 for all v ∈ B, with sign flip at t₀;
  -- d_r = 1/4 for r ≠ s₀, and d_{s₀} = ± (1/4)^(B.card - R.card + 1) ≤ 1/16 < 1/4!
  let cCoeff (sn : Bool) (v : V) : ℝ :=
    if v = t₀ then (if sn then (1 : ℝ) / 4 else -(1 : ℝ) / 4) else (1 : ℝ) / 4
  let dCoeff (sn : Bool) (v : V) : ℝ :=
    if v = s₀ then (if sn then -((1 : ℝ) / 4) ^ (B.card - R.card + 1)
                    else ((1 : ℝ) / 4) ^ (B.card - R.card + 1))
    else (1 : ℝ) / 4
  have hc_abs : ∀ sn v, |cCoeff sn v| = 1 / 4 := by
    intro sn v; dsimp only [cCoeff]; split_ifs <;> norm_num
  have hd_abs_le : ∀ sn v, |dCoeff sn v| ≤ 1 / 4 := by
    intro sn v; dsimp only [dCoeff]
    split_ifs
    · rw [abs_neg, abs_of_pos (by positivity)]
      have hexp : 1 ≤ B.card - R.card + 1 := by omega
      calc ((1 : ℝ) / 4) ^ (B.card - R.card + 1) ≤ ((1 : ℝ) / 4) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        _ = 1 / 4 := pow_one _
    · rw [abs_of_pos (by positivity)]
      have hexp : 1 ≤ B.card - R.card + 1 := by omega
      calc ((1 : ℝ) / 4) ^ (B.card - R.card + 1) ≤ ((1 : ℝ) / 4) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
        _ = 1 / 4 := pow_one _
    · norm_num
  let parB (v : V) (obs : V → Bool) : ℝ :=
    ∏ w ∈ (B \ R).filter (fun w => F.dirEdge w v), chiB (obs w)
  let latB (v : V) (lat : U → Bool × Bool) : ℝ :=
    ∏ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), chiB (lat u).1
  let latR (v : V) (lat : U → Bool × Bool) : ℝ :=
    ∏ u ∈ (G.uIn R).filter (fun u => G.uHasChild u v), chiB (lat u).2
  let Xterm (sn : Bool) (v : V) (obs : V → Bool) (lat : U → Bool × Bool) : ℝ :=
    cCoeff sn v * chiB (obs v) * parB v obs * latB v lat
  let Yterm (sn : Bool) (v : V) (obs : V → Bool) (lat : U → Bool × Bool) : ℝ :=
    if v ∈ R then dCoeff sn v * chiB (obs v) * latR v lat else 0
  have hX_abs : ∀ sn v obs lat, |Xterm sn v obs lat| ≤ 1 / 4 := by
    intro sn v obs lat; dsimp only [Xterm, parB, latB]
    have h1 := prod_chiB_pm_one ((B \ R).filter (fun w => F.dirEdge w v)) obs
    have h2 := prod_chiB_pm_one (F.latEdges.filter (fun u => G.uHasChild u v)) (fun u => (lat u).1)
    have h3 : chiB (obs v) = 1 ∨ chiB (obs v) = -1 := by cases obs v <;> simp [chiB]
    rw [abs_mul, abs_mul, abs_mul, hc_abs sn v]
    rcases h1 with hp1 | hp1 <;> rcases h2 with hp2 | hp2 <;> rcases h3 with hp3 | hp3 <;>
      · rw [hp1, hp2, hp3]; norm_num
  have hY_abs : ∀ sn v obs lat, |Yterm sn v obs lat| ≤ 1 / 4 := by
    intro sn v obs lat; dsimp only [Yterm, latR]
    split_ifs
    · have h2 := prod_chiB_pm_one ((G.uIn R).filter (fun u => G.uHasChild u v)) (fun u => (lat u).2)
      have h3 : chiB (obs v) = 1 ∨ chiB (obs v) = -1 := by cases obs v <;> simp [chiB]
      rw [abs_mul, abs_mul]
      have hd := hd_abs_le sn v
      rcases h2 with hp2 | hp2 <;> rcases h3 with hp3 | hp3 <;>
        · rw [hp2, hp3]; simp only [abs_one, abs_neg, mul_one]; exact hd
    · norm_num
  let mkModel (sn : Bool) : CausalModel G (binObsDom V) :=
    { DomU := fun _ => Bool × Bool
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨(false, false)⟩
      pU := fun _ _ => 1 / 4
      pU_nonneg := fun _ _ => by norm_num
      pU_sum_one := fun _ => by simp
      pV := fun v obs lat =>
        if v ∈ B then ((1 : ℝ) / 2) * (1 + Xterm sn v obs lat + Yterm sn v obs lat)
        else (1 : ℝ) / 2
      pV_nonneg := fun v obs lat => by
        split_ifs
        · have hx := (abs_le.mp (hX_abs sn v obs lat)).1
          have hy := (abs_le.mp (hY_abs sn v obs lat)).1
          linarith
        · norm_num
      pV_local := fun v o₁ o₂ l₁ l₂ hv hdir hlat => by
        split_ifs with hvB
        · congr 1
          have hpar : parB v o₁ = parB v o₂ := by
            apply Finset.prod_congr rfl; intro w hw
            rw [hdir w (F.dir_sub w v (Finset.mem_filter.mp hw).2).2.2]
          have hlB : latB v l₁ = latB v l₂ := by
            apply Finset.prod_congr rfl; intro u hu
            rw [hlat u (Finset.mem_filter.mp hu).2]
          have hlR : latR v l₁ = latR v l₂ := by
            apply Finset.prod_congr rfl; intro u hu
            rw [hlat u (Finset.mem_filter.mp hu).2]
          simp only [Xterm, Yterm, hv, hpar, hlB, hlR]
        · rfl
      pV_sum_one := fun v obs lat => by
        by_cases hvB : v ∈ B
        · have hpar_upd : ∀ b : Bool, parB v (Function.update obs v b) = parB v obs := by
            intro b; apply Finset.prod_congr rfl; intro w hw
            have hdir := (F.dir_sub w v (Finset.mem_filter.mp hw).2).2.2
            have hwv : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hdir))
            rw [Function.update_of_ne hwv]
          rw [Fintype.sum_bool]
          simp only [if_pos hvB, Xterm, Yterm, Function.update_self, hpar_upd]
          split_ifs <;> simp only [show chiB true = -1 from rfl, show chiB false = 1 from rfl] <;> ring
        · rw [Fintype.sum_bool]; simp only [if_neg hvB]; norm_num }
  -- Product of `chiB (obs v) * parB v obs` over all `v ∈ B` equals `∏ r ∈ R, chiB (obs r)`!
  have hobs_cancel : ∀ obs : V → Bool,
      (∏ v ∈ B, chiB (obs v) * parB v obs) = ∏ r ∈ R, chiB (obs r) := by
    intro obs
    rw [Finset.prod_mul_distrib]
    have hpar_prod : (∏ v ∈ B, parB v obs) = ∏ w ∈ B \ R, chiB (obs w) := by
      have hfib := Finset.prod_fiberwise_of_maps_to (s := B \ R) (t := B) (g := childF)
        (fun w hw => hchildF_mem w hw) (fun w => chiB (obs w))
      rw [← hfib]
      apply Finset.prod_congr rfl; intro v _
      dsimp only [parB]
      congr 1; ext w; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, hd⟩ => ⟨hw, (hdir_iff_childF w hw v).mp hd⟩,
        fun ⟨hw, heq⟩ => ⟨hw, (hdir_iff_childF w hw v).mpr heq⟩⟩
    rw [hpar_prod]
    have hB_disj : Disjoint R (B \ R) := Finset.disjoint_sdiff
    have hB_prod_split : ∏ v ∈ B, chiB (obs v) =
        (∏ v ∈ R, chiB (obs v)) * (∏ v ∈ B \ R, chiB (obs v)) := by
      rw [← Finset.prod_union hB_disj, Finset.union_sdiff_of_subset hRB]
    rw [hB_prod_split, mul_assoc, ← Finset.prod_mul_distrib]
    have hsq : ∏ w ∈ B \ R, chiB (obs w) * chiB (obs w) = 1 :=
      Finset.prod_eq_one (fun w _ => chiB_sq (obs w))
    rw [hsq, mul_one]
  -- Product of cCoeff over B and dCoeff over R
  have hprod_c : ∀ sn : Bool,
      ∏ v ∈ B, cCoeff sn v = (if sn then 1 else -1) * ((1 : ℝ) / 4) ^ B.card := by
    intro sn
    rw [← Finset.mul_prod_erase B _ ht₀B]
    have hrest : ∏ v ∈ B.erase t₀, cCoeff sn v = ((1 : ℝ) / 4) ^ (B.card - 1) := by
      have h1 : ∀ v ∈ B.erase t₀, cCoeff sn v = (1 : ℝ) / 4 := fun v hv => by
        simp [cCoeff, (Finset.mem_erase.mp hv).1]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem ht₀B]
    rw [hrest]; dsimp only [cCoeff]; rw [if_pos rfl]
    have hpos_card : 1 ≤ B.card := Finset.card_pos.mpr ⟨t₀, ht₀B⟩
    split_ifs
    · rw [← pow_succ', Nat.sub_add_cancel hpos_card, one_mul]
    · rw [show (-(1 : ℝ) / 4) * ((1 : ℝ) / 4) ^ (B.card - 1) =
          -(((1 : ℝ) / 4) * ((1 : ℝ) / 4) ^ (B.card - 1)) by ring,
          ← pow_succ', Nat.sub_add_cancel hpos_card, neg_one_mul]
  have hprod_d : ∀ sn : Bool,
      ∏ r ∈ R, dCoeff sn r = (if sn then -1 else 1) * ((1 : ℝ) / 4) ^ B.card := by
    intro sn
    rw [← Finset.mul_prod_erase R _ hs₀R]
    have hrest : ∏ r ∈ R.erase s₀, dCoeff sn r = ((1 : ℝ) / 4) ^ (R.card - 1) := by
      have h1 : ∀ r ∈ R.erase s₀, dCoeff sn r = (1 : ℝ) / 4 := fun r hr => by
        simp [dCoeff, (Finset.mem_erase.mp hr).1]
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_erase_of_mem hs₀R]
    rw [hrest]; dsimp only [dCoeff]; rw [if_pos rfl]
    have hR_pos : 1 ≤ R.card := Finset.card_pos.mpr ⟨s₀, hs₀R⟩
    have hR_le : R.card ≤ B.card := Finset.card_le_card hRB
    have hexp : (B.card - R.card + 1) + (R.card - 1) = B.card := by omega
    split_ifs
    · rw [neg_mul, ← pow_add, hexp]; ring
    · rw [← pow_add, hexp]; ring
  -- Joint Walsh expectation over `lat : U → Bool × Bool`!
  let eLat : (U → Bool × Bool) ≃ (U → Bool) × (U → Bool) :=
    { toFun := fun f => (fun u => (f u).1, fun u => (f u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun f => by funext u; ext <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hjoint_exp : ∀ (K₁ K₂ : Finset V), K₁ ⊆ B → K₂ ⊆ R →
      (∑ lat : U → Bool × Bool,
        ((∏ v ∈ K₁, latB v lat) * (∏ v ∈ K₂, latR v lat)) * (∏ _u : U, ((1 : ℝ) / 4))) =
      (if K₁ = ∅ ∨ K₁ = B then 1 else 0) * (if K₂ = ∅ ∨ K₂ = R then 1 else 0) := by
    intro K₁ K₂ hK₁ hK₂
    rw [Fintype.sum_equiv eLat _ (fun p =>
      ((∏ v ∈ K₁, ∏ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), chiB (p.1 u)) *
       (∏ v ∈ K₂, ∏ u ∈ (G.uIn R).filter (fun u => G.uHasChild u v), chiB (p.2 u))) *
      ((∏ _u : U, ((1 : ℝ) / 2)) * (∏ _u : U, ((1 : ℝ) / 2)))) (fun lat => by
        simp only [eLat, latB, latR, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
        congr 1; apply Finset.prod_congr rfl; intro _ _; norm_num)]
    rw [Fintype.sum_prod_type]
    have hfact : ∀ p₁ p₂ : U → Bool,
        ((∏ v ∈ K₁, ∏ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), chiB (p₁ u)) *
         (∏ v ∈ K₂, ∏ u ∈ (G.uIn R).filter (fun u => G.uHasChild u v), chiB (p₂ u))) *
        ((∏ _u : U, ((1 : ℝ) / 2)) * (∏ _u : U, ((1 : ℝ) / 2))) =
        ((∏ v ∈ K₁, ∏ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), chiB (p₁ u)) *
         (∏ _u : U, ((1 : ℝ) / 2))) *
        ((∏ v ∈ K₂, ∏ u ∈ (G.uIn R).filter (fun u => G.uHasChild u v), chiB (p₂ u)) *
         (∏ _u : U, ((1 : ℝ) / 2))) := fun _ _ => by ring
    rw [show (∑ p₁ : U → Bool, ∑ p₂ : U → Bool,
        ((∏ v ∈ K₁, ∏ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), chiB (p₁ u)) *
         (∏ v ∈ K₂, ∏ u ∈ (G.uIn R).filter (fun u => G.uHasChild u v), chiB (p₂ u))) *
        ((∏ _u : U, ((1 : ℝ) / 2)) * (∏ _u : U, ((1 : ℝ) / 2)))) =
        (∑ p₁ : U → Bool, (∏ v ∈ K₁, ∏ u ∈ F.latEdges.filter (fun u => G.uHasChild u v), chiB (p₁ u)) *
          ∏ _u : U, ((1 : ℝ) / 2)) *
        (∑ p₂ : U → Bool, (∏ v ∈ K₂, ∏ u ∈ (G.uIn R).filter (fun u => G.uHasChild u v), chiB (p₂ u)) *
          ∏ _u : U, ((1 : ℝ) / 2)) by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro p₁ _
      apply Finset.sum_congr rfl; intro p₂ _
      exact hfact p₁ p₂]
    rw [walsh_expectation_connected F.lat_sub F.bi_connected hK₁,
        walsh_expectation_connected (E := G.uIn R)
          (fun u hu => (Finset.mem_filter.mp hu).2)
          (G.isConnectedBy_uIn_of_isSingleCComp hR) hK₂]
  -- Closed-form Q[A] for ANY A ⊆ V!
  have hQ_formula : ∀ (sn : Bool) (A : Finset V) (obs : V → Bool),
      (mkModel sn).Q A obs =
        ((1 : ℝ) / 2) ^ A.card *
          (1 + (if B ⊆ A then (∏ v ∈ B, cCoeff sn v) * (∏ r ∈ R, chiB (obs r)) else 0) +
               (if R ⊆ A then (∏ r ∈ R, dCoeff sn r) * (∏ r ∈ R, chiB (obs r)) else 0)) := by
    intro sn A obs
    unfold CausalModel.Q
    have hprod_split : ∀ lat : U → Bool × Bool,
        (∏ v ∈ A, (mkModel sn).pV v obs lat) =
        ((1 : ℝ) / 2) ^ A.card *
          ∑ K₁ ∈ (A ∩ B).powerset, ∑ K₂ ∈ ((A ∩ B) \ K₁).powerset,
            (∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat) := by
      intro lat
      have hpart : A = (A ∩ B) ∪ (A \ B) := by ext v; simp
      have hdisj : Disjoint (A ∩ B) (A \ B) :=
        Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
      conv_lhs => rw [hpart, Finset.prod_union hdisj]
      have hnotB : ∏ v ∈ A \ B, (mkModel sn).pV v obs lat = ((1 : ℝ) / 2) ^ (A \ B).card := by
        have h1 : ∀ v ∈ A \ B, (mkModel sn).pV v obs lat = (1 : ℝ) / 2 :=
          fun v hv => if_neg (Finset.mem_sdiff.mp hv).2
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      have hinB : ∏ v ∈ A ∩ B, (mkModel sn).pV v obs lat =
          ((1 : ℝ) / 2) ^ (A ∩ B).card *
            ∑ K₁ ∈ (A ∩ B).powerset, ∑ K₂ ∈ ((A ∩ B) \ K₁).powerset,
              (∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat) := by
        have h2 : ∏ v ∈ A ∩ B, (mkModel sn).pV v obs lat =
            ∏ v ∈ A ∩ B, (((1 : ℝ) / 2) * (Xterm sn v obs lat + (Yterm sn v obs lat + 1))) := by
          apply Finset.prod_congr rfl; intro v hv
          simp only [mkModel, if_pos (Finset.mem_inter.mp hv).2]; ring
        rw [h2, Finset.prod_mul_distrib, Finset.prod_const]
        congr 1
        rw [Finset.prod_add]
        apply Finset.sum_congr rfl; intro K₁ _
        rw [Finset.prod_add, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro K₂ _
        simp only [Finset.prod_const_one, mul_one]
      rw [hnotB, hinB]
      have hcard : A.card = (A ∩ B).card + (A \ B).card := by
        conv_lhs => rw [hpart, Finset.card_union_of_disjoint hdisj]
      rw [hcard, pow_add]; ring
    -- Pull ((1/2)^A.card) out and swap sums
    have hstep1 :
        (∑ lat : U → Bool × Bool, (∏ v ∈ A, (mkModel sn).pV v obs lat) * ∏ _u : U, ((1 : ℝ) / 4)) =
        ((1 : ℝ) / 2) ^ A.card *
          ∑ K₁ ∈ (A ∩ B).powerset, ∑ K₂ ∈ ((A ∩ B) \ K₁).powerset,
            ∑ lat : U → Bool × Bool,
              ((∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat)) *
              ∏ _u : U, ((1 : ℝ) / 4) := by
      have h1 : ∀ lat : U → Bool × Bool,
          (∏ v ∈ A, (mkModel sn).pV v obs lat) * ∏ _u : U, ((1 : ℝ) / 4) =
          ((1 : ℝ) / 2) ^ A.card *
            ∑ K₁ ∈ (A ∩ B).powerset, ∑ K₂ ∈ ((A ∩ B) \ K₁).powerset,
              ((∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat)) *
              ∏ _u : U, ((1 : ℝ) / 4) := by
        intro lat; rw [hprod_split lat, mul_assoc, Finset.sum_mul]
        congr 1; apply Finset.sum_congr rfl; intro K₁ _; rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun lat _ => h1 lat), ← Finset.mul_sum, Finset.sum_comm]
      congr 1; apply Finset.sum_congr rfl; intro K₁ _; rw [Finset.sum_comm]
    dsimp only [mkModel] at *
    rw [hstep1]; congr 1
    -- Evaluate each inner `(K₁, K₂)` sum
    have heval : ∀ K₁ ∈ (A ∩ B).powerset, ∀ K₂ ∈ ((A ∩ B) \ K₁).powerset,
        (∑ lat : U → Bool × Bool,
          ((∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat)) *
          ∏ _u : U, ((1 : ℝ) / 4)) =
        if (K₁ = ∅ ∨ K₁ = B) ∧ (K₂ = ∅ ∨ K₂ = R) then
          (∏ v ∈ K₁, cCoeff sn v * chiB (obs v) * parB v obs) *
          (∏ v ∈ K₂, dCoeff sn v * chiB (obs v))
        else 0 := by
      intro K₁ hK₁ K₂ hK₂
      have hK₁B : K₁ ⊆ B := (Finset.mem_powerset.mp hK₁).trans Finset.inter_subset_right
      by_cases hK₂R : K₂ ⊆ R
      · have hX_split : ∀ lat, ∏ v ∈ K₁, Xterm sn v obs lat =
            (∏ v ∈ K₁, cCoeff sn v * chiB (obs v) * parB v obs) * (∏ v ∈ K₁, latB v lat) := fun lat => by
          simp only [Xterm, Finset.prod_mul_distrib]
        have hY_split : ∀ lat, ∏ v ∈ K₂, Yterm sn v obs lat =
            (∏ v ∈ K₂, dCoeff sn v * chiB (obs v)) * (∏ v ∈ K₂, latR v lat) := fun lat => by
          have h1 : ∀ v ∈ K₂, Yterm sn v obs lat = (dCoeff sn v * chiB (obs v)) * latR v lat :=
            fun v hv => by simp [Yterm, hK₂R hv]
          rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]
        have hpull : ∀ lat,
            ((∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat)) * ∏ _u : U, ((1 : ℝ) / 4) =
            ((∏ v ∈ K₁, cCoeff sn v * chiB (obs v) * parB v obs) * (∏ v ∈ K₂, dCoeff sn v * chiB (obs v))) *
            (((∏ v ∈ K₁, latB v lat) * (∏ v ∈ K₂, latR v lat)) * ∏ _u : U, ((1 : ℝ) / 4)) := by
          intro lat; rw [hX_split lat, hY_split lat]; ring
        rw [Finset.sum_congr rfl (fun lat _ => hpull lat), ← Finset.mul_sum,
            hjoint_exp K₁ K₂ hK₁B hK₂R]
        split_ifs <;> simp_all
      · -- Some v ∈ K₂ has v ∉ R, so Yterm sn v = 0, hence whole product = 0!
        have hnot_triv : ¬ ((K₁ = ∅ ∨ K₁ = B) ∧ (K₂ = ∅ ∨ K₂ = R)) := by
          rintro ⟨_, rfl | rfl⟩
          · exact hK₂R (Finset.empty_subset R)
          · exact hK₂R Finset.Subset.rfl
        rw [if_neg hnot_triv]
        apply Finset.sum_eq_zero; intro lat _
        rcases Finset.not_subset.mp hK₂R with ⟨v, hvK₂, hvNotR⟩
        have h0 : ∏ w ∈ K₂, Yterm sn w obs lat = 0 :=
          Finset.prod_eq_zero hvK₂ (by simp [Yterm, hvNotR])
        rw [h0, mul_zero, zero_mul]
    -- Rewrite the double sum using `heval`
    have hsum_eq :
        (∑ K₁ ∈ (A ∩ B).powerset, ∑ K₂ ∈ ((A ∩ B) \ K₁).powerset,
          ∑ lat : U → Bool × Bool,
            ((∏ v ∈ K₁, Xterm sn v obs lat) * (∏ v ∈ K₂, Yterm sn v obs lat)) *
            ∏ _u : U, ((1 : ℝ) / 4)) =
        (∑ K₂ ∈ (A ∩ B).powerset, if K₂ = ∅ ∨ K₂ = R then ∏ v ∈ K₂, dCoeff sn v * chiB (obs v) else 0) +
        (if B ⊆ A then ∏ v ∈ B, cCoeff sn v * chiB (obs v) * parB v obs else 0) := by
      have h0_mem : (∅ : Finset V) ∈ (A ∩ B).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0_mem]
      congr 1
      · rw [Finset.sdiff_empty]
        apply Finset.sum_congr rfl; intro K₂ hK₂
        rw [heval ∅ h0_mem K₂ (by simpa using hK₂)]
        simp
      · by_cases hBA : B ⊆ A
        · rw [if_pos hBA]
          have hB_ne : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨t₀, ht₀B⟩
          have hB_mem : B ∈ (A ∩ B).powerset.erase ∅ :=
            Finset.mem_erase.mpr ⟨hB_ne, Finset.mem_powerset.mpr (Finset.subset_inter hBA Finset.Subset.rfl)⟩
          rw [Finset.sum_eq_single B]
          · have hsdiff : (A ∩ B) \ B = ∅ := by ext v; simp
            rw [hsdiff, Finset.powerset_empty, Finset.sum_singleton]
            rw [heval B (Finset.mem_erase.mp hB_mem).2 ∅ (by simp [hsdiff])]
            simp
          · intro K₁ hK₁ hK₁neB
            have hK₁ne0 : K₁ ≠ ∅ := (Finset.mem_erase.mp hK₁).1
            apply Finset.sum_eq_zero; intro K₂ hK₂
            rw [heval K₁ (Finset.mem_erase.mp hK₁).2 K₂ hK₂, if_neg]
            rintro ⟨h | h, _⟩
            · exact hK₁ne0 h
            · exact hK₁neB h
          · intro h; exact absurd hB_mem h
        · rw [if_neg hBA]
          apply Finset.sum_eq_zero; intro K₁ hK₁
          have hK₁ne0 : K₁ ≠ ∅ := (Finset.mem_erase.mp hK₁).1
          have hK₁neB : K₁ ≠ B := fun h => hBA (h ▸ (Finset.mem_powerset.mp (Finset.mem_erase.mp hK₁).2).trans
            Finset.inter_subset_left)
          apply Finset.sum_eq_zero; intro K₂ hK₂
          rw [heval K₁ (Finset.mem_erase.mp hK₁).2 K₂ hK₂, if_neg]
          rintro ⟨h | h, _⟩
          · exact hK₁ne0 h
          · exact hK₁neB h
    rw [hsum_eq]
    -- Evaluate the K₂ sum over `(A ∩ B).powerset`
    have hK₂_sum :
        (∑ K₂ ∈ (A ∩ B).powerset, if K₂ = ∅ ∨ K₂ = R then ∏ v ∈ K₂, dCoeff sn v * chiB (obs v) else 0) =
        1 + if R ⊆ A then (∏ r ∈ R, dCoeff sn r) * (∏ r ∈ R, chiB (obs r)) else 0 := by
      have h0_mem : (∅ : Finset V) ∈ (A ∩ B).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0_mem, if_pos (Or.inl rfl), Finset.prod_empty]
      congr 1
      by_cases hRA : R ⊆ A
      · rw [if_pos hRA]
        have hR_ne : R ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hR.1
        have hR_mem : R ∈ (A ∩ B).powerset.erase ∅ :=
          Finset.mem_erase.mpr ⟨hR_ne, Finset.mem_powerset.mpr (Finset.subset_inter hRA hRB)⟩
        rw [Finset.sum_eq_single R]
        · rw [if_pos (Or.inr rfl), Finset.prod_mul_distrib]
        · intro K₂ hK₂ hneR
          rw [if_neg]; rintro (h | h)
          · exact (Finset.mem_erase.mp hK₂).1 h
          · exact hneR h
        · intro h; exact absurd hR_mem h
      · rw [if_neg hRA]
        apply Finset.sum_eq_zero; intro K₂ hK₂
        have hne0 : K₂ ≠ ∅ := (Finset.mem_erase.mp hK₂).1
        have hneR : K₂ ≠ R := fun h => hRA (h ▸ (Finset.mem_powerset.mp (Finset.mem_erase.mp hK₂).2).trans
          Finset.inter_subset_left)
        rw [if_neg (fun h => h.elim hne0 hneR)]
    have hB_prod : ∏ v ∈ B, cCoeff sn v * chiB (obs v) * parB v obs =
        (∏ v ∈ B, cCoeff sn v) * (∏ r ∈ R, chiB (obs r)) := by
      have h1 : ∀ v ∈ B, cCoeff sn v * chiB (obs v) * parB v obs =
          cCoeff sn v * (chiB (obs v) * parB v obs) := fun _ _ => mul_assoc _ _ _
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, hobs_cancel obs]
    rw [hK₂_sum, hB_prod]; ring
  -- Assemble the two strictly positive models M₁ = mkModel false, M₂ = mkModel true!
  refine ⟨mkModel false, mkModel true, rfl, rfl,
    fun _ _ => by norm_num, fun _ _ => by norm_num,
    fun v obs lat => ?_, fun v obs lat => ?_,
    fun obs => ?_, ?_⟩
  · dsimp only [mkModel]; split_ifs
    · have hx := (abs_le.mp (hX_abs false v obs lat)).1
      have hy := (abs_le.mp (hY_abs false v obs lat)).1
      linarith
    · norm_num
  · dsimp only [mkModel]; split_ifs
    · have hx := (abs_le.mp (hX_abs true v obs lat)).1
      have hy := (abs_le.mp (hY_abs true v obs lat)).1
      linarith
    · norm_num
  · -- Pobs agrees identically!
    unfold CausalModel.Pobs
    rw [hQ_formula false Finset.univ obs, hQ_formula true Finset.univ obs]
    simp only [Finset.subset_univ, ↓reduceIte, hprod_c, hprod_d, Bool.false_eq_true]
    ring
  · -- Q[R] differs at obs₀ := fun _ => false!
    refine ⟨fun _ => false, ?_⟩
    rw [hQ_formula false R _, hQ_formula true R _]
    have hB_not_R : ¬ (B ⊆ R) := hRB_ssub.not_subset
    simp only [if_neg hB_not_R, Finset.Subset.rfl, ↓reduceIte, hprod_d, Bool.false_eq_true]
    have hchi1 : ∏ _r ∈ R, chiB false = 1 := Finset.prod_eq_one (fun _ _ => rfl)
    rw [hchi1]
    have hpow1 : (0 : ℝ) < ((1 : ℝ) / 2) ^ R.card := by positivity
    have hpow2 : (0 : ℝ) < ((1 : ℝ) / 4) ^ B.card := by positivity
    intro heq
    nlinarith

end StrictPosCForest

/-! ### Part 4: Depolarizing Noisy Channels, Exact Inversion & Algebraic Perturbation Bounds -/

section DepolarizingChannel

/-- Depolarizing channel `K_δ(y | x) = (1 - δ) δ_{y, x} + δ / |α|`. -/
noncomputable def depolK (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) (y x : α) : ℝ :=
  (1 - δ) * (if y = x then 1 else 0) + δ / (Fintype.card α : ℝ)

/-- Exact matrix inverse `K_δ⁻¹(x | y) = (1 / (1 - δ)) δ_{x, y} - δ / ((1 - δ) |α|)`. -/
noncomputable def depolKinv (α : Type*) [Fintype α] [DecidableEq α] (δ : ℝ) (x y : α) : ℝ :=
  (1 / (1 - δ)) * (if x = y then 1 else 0) - δ / ((1 - δ) * (Fintype.card α : ℝ))

lemma depolK_zero {α : Type*} [Fintype α] [DecidableEq α] (y x : α) :
    depolK α 0 y x = if y = x then 1 else 0 := by
  simp [depolK]

lemma depolKinv_zero {α : Type*} [Fintype α] [DecidableEq α] (x y : α) :
    depolKinv α 0 x y = if x = y then 1 else 0 := by
  simp [depolKinv]

lemma depolK_pos {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (y x : α) :
    0 < depolK α δ y x := by
  unfold depolK
  have hd : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm1 : 0 ≤ (1 - δ) * (if y = x then (1 : ℝ) else 0) := by
    split_ifs <;> linarith
  have hterm2 : 0 < δ / (Fintype.card α : ℝ) := div_pos h0 hd
  linarith

lemma depolK_sum_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (δ : ℝ) (x : α) :
    ∑ y : α, depolK α δ y x = 1 := by
  unfold depolK
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ x),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  field_simp [hd]; ring

lemma depolKinv_sum_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {δ : ℝ} (h1 : δ ≠ 1) (y : α) :
    ∑ x : α, depolKinv α δ x y = 1 := by
  unfold depolKinv
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', if_pos (Finset.mem_univ y),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have h1' : 1 - δ ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hd, h1']

lemma depolK_comp {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (δ₁ δ₂ : ℝ) (y x : α) :
    ∑ z : α, depolK α δ₁ z x * depolK α δ₂ y z =
    depolK α (1 - (1 - δ₁) * (1 - δ₂)) y x := by
  unfold depolK
  have hterm : ∀ z : α,
      ((1 - δ₁) * (if z = x then (1 : ℝ) else 0) + δ₁ / (Fintype.card α : ℝ)) *
      ((1 - δ₂) * (if y = z then (1 : ℝ) else 0) + δ₂ / (Fintype.card α : ℝ)) =
      (1 - δ₁) * (1 - δ₂) * (if z = x then (if y = z then (1 : ℝ) else 0) else 0) +
      (1 - δ₁) * (δ₂ / (Fintype.card α : ℝ)) * (if z = x then (1 : ℝ) else 0) +
      (δ₁ / (Fintype.card α : ℝ)) * (1 - δ₂) * (if y = z then (1 : ℝ) else 0) +
      (δ₁ / (Fintype.card α : ℝ)) * (δ₂ / (Fintype.card α : ℝ)) := by
    intro z; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : ∑ z : α, (if z = x then (if y = z then (1 : ℝ) else 0) else 0) =
      if y = x then 1 else 0 := by
    rw [Finset.sum_ite_eq']; simp
  have hs2 : ∑ z : α, (if z = x then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp
  have hs3 : ∑ z : α, (if y = z then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq]; simp
  rw [hs1, hs2, hs3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  field_simp [hd]; ring

lemma depolK_Kinv_id {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {δ : ℝ} (h1 : δ ≠ 1) (x x' : α) :
    ∑ y : α, depolK α δ y x * depolKinv α δ x' y = if x' = x then 1 else 0 := by
  unfold depolK depolKinv
  have hterm : ∀ y : α,
      ((1 - δ) * (if y = x then (1 : ℝ) else 0) + δ / (Fintype.card α : ℝ)) *
      ((1 / (1 - δ)) * (if x' = y then (1 : ℝ) else 0) - δ / ((1 - δ) * (Fintype.card α : ℝ))) =
      (1 - δ) * (1 / (1 - δ)) * (if y = x then (if x' = y then (1 : ℝ) else 0) else 0) -
      (1 - δ) * (δ / ((1 - δ) * (Fintype.card α : ℝ))) * (if y = x then (1 : ℝ) else 0) +
      (δ / (Fintype.card α : ℝ)) * (1 / (1 - δ)) * (if x' = y then (1 : ℝ) else 0) -
      (δ / (Fintype.card α : ℝ)) * (δ / ((1 - δ) * (Fintype.card α : ℝ))) := by
    intro y; split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs1 : ∑ y : α, (if y = x then (if x' = y then (1 : ℝ) else 0) else 0) =
      if x' = x then 1 else 0 := by
    rw [Finset.sum_ite_eq']; simp
  have hs2 : ∑ y : α, (if y = x then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp
  have hs3 : ∑ y : α, (if x' = y then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq]; simp
  rw [hs1, hs2, hs3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)
  have h1' : 1 - δ ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [hd, h1']; ring

/-- Marginalizing a `k`-hop depolarizing chain yields a single depolarizing channel with
    noise `1 - (1 - ε)^k`. -/
lemma depolK_chain_marginal {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ε : ℝ) : ∀ (k : ℕ) (x : α) (f : α → ℝ),
    ∑ r : Fin k → α,
      (∏ i : Fin k, depolK α ε (r i) (if h : i.val = 0 then x else r ⟨i.val - 1, by omega⟩)) *
      f (if h : k = 0 then x else r ⟨k - 1, by omega⟩) =
    ∑ y : α, depolK α (1 - (1 - ε) ^ k) y x * f y := by
  intro k
  induction k with
  | zero =>
    intro x f
    have huniq : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact i.elim0
    rw [huniq, Finset.sum_singleton]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, ↓reduceDIte, pow_zero, sub_self,
      depolK_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    intro x f
    let e : (Fin (k + 1) → α) ≃ (Fin k → α) × α :=
      { toFun := fun r => (fun i => r i.castSucc, r (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun r => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc]
        right_inv := fun ⟨r, y⟩ => by
          ext i
          · simp [Fin.snoc]
          · simp [Fin.snoc] }
    rw [Fintype.sum_equiv e _ (fun p =>
      (∏ i : Fin k, depolK α ε (p.1 i) (if h : i.val = 0 then x else p.1 ⟨i.val - 1, by omega⟩)) *
      (depolK α ε p.2 (if h : k = 0 then x else p.1 ⟨k - 1, by omega⟩) * f p.2)) (fun r => by
        dsimp only [e, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc, mul_assoc]
        simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        rfl)]
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro y _
    have hstep := ih x (fun z => depolK α ε y z * f y)
    rw [hstep]
    have hpull : (∑ z : α, depolK α (1 - (1 - ε) ^ k) z x * (depolK α ε y z * f y)) =
        (∑ z : α, depolK α (1 - (1 - ε) ^ k) z x * depolK α ε y z) * f y := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro z _; ring
    rw [hpull, depolK_comp]
    congr 2; rw [pow_succ]; ring

/-- Exact cancellation of a `k`-hop depolarizing chain against `depolKinv`. -/
lemma depolK_chain_Kinv_cancel {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {ε : ℝ} (hε : ε ≠ 1) (k : ℕ) (x x' : α) :
    ∑ r : Fin k → α,
      (∏ i : Fin k, depolK α ε (r i) (if h : i.val = 0 then x else r ⟨i.val - 1, by omega⟩)) *
      depolKinv α (1 - (1 - ε) ^ k) x' (if h : k = 0 then x else r ⟨k - 1, by omega⟩) =
    if x' = x then 1 else 0 := by
  rw [depolK_chain_marginal]
  have h1 : 1 - (1 - ε) ^ k ≠ 1 := by
    intro h
    have hp : (1 - ε) ^ k = 0 := by linarith
    exact sub_ne_zero.mpr hε.symm (eq_zero_of_pow_eq_zero hp)
  exact depolK_Kinv_id h1 x x'

/-- Perturbation bound on a single `depolKinv` entry when `0 ≤ δ ≤ 1/2`. -/
lemma depolKinv_sub_ite_abs_le {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (x y : α) :
    |depolKinv α δ x y - (if x = y then 1 else 0)| ≤ 2 * δ := by
  unfold depolKinv
  have h1m : (1 : ℝ) / 2 ≤ 1 - δ := by linarith
  have h1m_pos : 0 < 1 - δ := by linarith
  have hd_ge : (1 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by linarith
  have hrew : (1 / (1 - δ)) * (if x = y then (1 : ℝ) else 0) -
      δ / ((1 - δ) * (Fintype.card α : ℝ)) - (if x = y then 1 else 0) =
      (δ / (1 - δ)) * ((if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ)) := by
    field_simp [ne_of_gt h1m_pos, ne_of_gt hd_pos]; ring
  rw [hrew, abs_mul, abs_of_nonneg (div_nonneg h0 (le_of_lt h1m_pos))]
  have hfrac : δ / (1 - δ) ≤ 2 * δ := by
    rw [div_le_iff₀ h1m_pos]; nlinarith
  have hdiff_le : |(if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ)| ≤ 1 := by
    have hinv_pos : 0 < 1 / (Fintype.card α : ℝ) := div_pos one_pos hd_pos
    have hinv_le : 1 / (Fintype.card α : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]; exact hd_ge
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  calc (δ / (1 - δ)) * |(if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card α : ℝ)|
      ≤ (δ / (1 - δ)) * 1 := mul_le_mul_of_nonneg_left hdiff_le (div_nonneg h0 (le_of_lt h1m_pos))
    _ = δ / (1 - δ) := mul_one _
    _ ≤ 2 * δ := hfrac

/-- Elementary product perturbation bound over a `Finset`. -/
lemma prod_sub_prod_abs_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (ha : ∀ i ∈ s, |a i| ≤ 2) (hb : ∀ i ∈ s, |b i| ≤ 1)
    (hab : ∀ i ∈ s, |a i - b i| ≤ η) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| ≤ (s.card : ℝ) * (2 : ℝ) ^ s.card * η := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have ha_s : ∀ i ∈ s, |a i| ≤ 2 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb_s : ∀ i ∈ s, |b i| ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hab_s : ∀ i ∈ s, |a i - b i| ≤ η := fun i hi => hab i (Finset.mem_insert_of_mem hi)
    have hih := ih ha_s hb_s hab_s
    have hprod_b : |∏ i ∈ s, b i| ≤ 1 := by
      have hgen : ∀ t : Finset ι, (∀ i ∈ t, |b i| ≤ 1) → |∏ i ∈ t, b i| ≤ 1 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert y t hy iht =>
          rw [Finset.prod_insert hy, abs_mul]
          have h1 : |b y| ≤ 1 := ht y (Finset.mem_insert_self y t)
          have h2 : |∏ i ∈ t, b i| ≤ 1 := iht (fun i hi => ht i (Finset.mem_insert_of_mem hi))
          nlinarith [abs_nonneg (b y), abs_nonneg (∏ i ∈ t, b i)]
      exact hgen s hb_s
    have hax : |a x| ≤ 2 := ha x (Finset.mem_insert_self x s)
    have habx : |a x - b x| ≤ η := hab x (Finset.mem_insert_self x s)
    have hsplit : a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
        a x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) + (a x - b x) * (∏ i ∈ s, b i) := by ring
    rw [hsplit]
    calc |a x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) + (a x - b x) * (∏ i ∈ s, b i)|
        ≤ |a x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| + |(a x - b x) * (∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x| * |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| + |a x - b x| * |∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul]
      _ ≤ 2 * ((s.card : ℝ) * (2 : ℝ) ^ s.card * η) + η * 1 := by
          apply add_le_add
          · exact mul_le_mul hax hih (abs_nonneg _) (by norm_num)
          · exact mul_le_mul habx hprod_b (abs_nonneg _) hη
      _ ≤ ((s.card + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (s.card + 1) * η := by
          push_cast
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
          rw [pow_succ]; nlinarith

/-- Bernoulli bound: `1 - (1 - ε)^L ≤ L * ε` for `0 ≤ ε ≤ 1`. -/
lemma one_sub_pow_le_mul {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ L : ℕ, 1 - (1 - ε) ^ L ≤ (L : ℝ) * ε
  | 0 => by simp
  | L + 1 => by
    have ih := one_sub_pow_le_mul h0 h1 L
    have hmul : (1 - (L : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ L * (1 - ε) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hsq : 0 ≤ (L : ℝ) * ε * ε := by positivity
    push_cast; rw [pow_succ]; linarith

/-- Perturbation bound for a tensor product of `depolKinv` applied to a bounded function `f`. -/
lemma tensor_depolKinv_sub_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (L : ι → ℕ) (Lmax : ℕ) (hL : ∀ i, L i ≤ Lmax)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_small : ((Lmax : ℝ) + 1) * ε ≤ 1 / 2)
    (f : (∀ i, α i) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (w : ∀ i, α i) :
    |(∑ x : ∀ i, α i, f x * ∏ i : ι, depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i)) - f w| ≤
    (Fintype.card (∀ i, α i) : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ Fintype.card ι *
      (2 * ((Lmax : ℝ) + 1) * ε) := by
  have hε1 : ε ≤ 1 := by
    have : (1 : ℝ) ≤ (Lmax : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Lmax]
    nlinarith
  have hδ_bound : ∀ i : ι, 0 ≤ 1 - (1 - ε) ^ L i ∧ 1 - (1 - ε) ^ L i ≤ ((Lmax : ℝ) + 1) * ε := by
    intro i
    refine ⟨?_, ?_⟩
    · have : (1 - ε) ^ L i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    · calc 1 - (1 - ε) ^ L i ≤ (L i : ℝ) * ε := one_sub_pow_le_mul hε0 hε1 (L i)
        _ ≤ ((Lmax : ℝ) + 1) * ε := by
            apply mul_le_mul_of_nonneg_right _ hε0
            have : (L i : ℝ) ≤ (Lmax : ℝ) := Nat.cast_le.mpr (hL i)
            linarith
  have hfw : f w = ∑ x : ∀ i, α i, f x * ∏ i : ι, (if x i = w i then (1 : ℝ) else 0) := by
    rw [Finset.sum_eq_single w]
    · simp
    · intro x _ hxw
      have hex : ∃ i, x i ≠ w i := by
        by_contra hall; push_neg at hall; exact hxw (funext hall)
      rcases hex with ⟨i, hi⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
    · intro h; exact absurd (Finset.mem_univ w) h
  conv_lhs => rw [hfw, ← Finset.sum_sub_distrib]
  have hterm : ∀ x : ∀ i, α i,
      |f x * (∏ i : ι, depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i)) -
       f x * (∏ i : ι, (if x i = w i then (1 : ℝ) else 0))| ≤
      (Fintype.card ι : ℝ) * (2 : ℝ) ^ Fintype.card ι * (2 * ((Lmax : ℝ) + 1) * ε) := by
    intro x
    rw [← mul_sub, abs_mul, abs_of_nonneg (hf0 x)]
    have hη : 0 ≤ 2 * ((Lmax : ℝ) + 1) * ε := by positivity
    have hprod := prod_sub_prod_abs_le Finset.univ
      (fun i => depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i))
      (fun i => if x i = w i then (1 : ℝ) else 0)
      hη
      (fun i _ => by
        rcases hδ_bound i with ⟨hd0, hd_le⟩
        have hdiff := depolKinv_sub_ite_abs_le hd0 (hd_le.trans hε_small) (x i) (w i)
        have hite : |(if x i = w i then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have htri := abs_sub_abs_le_abs_sub
          (depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i)) (if x i = w i then (1 : ℝ) else 0)
        linarith)
      (fun i _ => by split_ifs <;> norm_num)
      (fun i _ => by
        rcases hδ_bound i with ⟨hd0, hd_le⟩
        exact (depolKinv_sub_ite_abs_le hd0 (hd_le.trans hε_small) (x i) (w i)).trans (by linarith))
    simp only [Finset.card_univ] at hprod
    calc f x * |(∏ i, depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i)) -
                (∏ i, if x i = w i then (1 : ℝ) else 0)|
        ≤ 1 * ((Fintype.card ι : ℝ) * (2 : ℝ) ^ Fintype.card ι * (2 * ((Lmax : ℝ) + 1) * ε)) :=
          mul_le_mul (hf1 x) hprod (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc |∑ x : ∀ i, α i,
          (f x * ∏ i : ι, depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i) -
           f x * ∏ i : ι, if x i = w i then (1 : ℝ) else 0)|
      ≤ ∑ x : ∀ i, α i,
          |f x * ∏ i : ι, depolKinv (α i) (1 - (1 - ε) ^ L i) (x i) (w i) -
           f x * ∏ i : ι, if x i = w i then (1 : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : ∀ i, α i,
          (Fintype.card ι : ℝ) * (2 : ℝ) ^ Fintype.card ι * (2 * ((Lmax : ℝ) + 1) * ε) :=
        Finset.sum_le_sum (fun x _ => hterm x)
    _ = (Fintype.card (∀ i, α i) : ℝ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ Fintype.card ι *
          (2 * ((Lmax : ℝ) + 1) * ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end DepolarizingChannel

/-! ### Part 5: Depolarizing Noisy-Channel Lifting from `latProjGraph G X₁ Y₁` to `G` -/

section NoisyChannelLifting

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- Directed edge subtype of `latProjGraph G X₁ Y₁`. -/
abbrev DirEdgeLp (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) : Type :=
  {e : Vlp X₁ × Vlp X₁ // (latProjGraph G X₁ Y₁).dir e.1 e.2}

noncomputable instance (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    Fintype (DirEdgeLp G X₁ Y₁) := by
  classical exact Subtype.fintype _

instance (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    DecidableEq (DirEdgeLp G X₁ Y₁) :=
  Subtype.instDecidableEq

/-- Unified index of all routed wires in the latent-projection lifting:
    `Sum.inl e` is the wire for projected directed edge `e`,
    `Sum.inr (p, false)` is the first leg of projected confounder `p`,
    `Sum.inr (p, true)` is the second leg of projected confounder `p`. -/
abbrev WireIdx (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) : Type :=
  DirEdgeLp G X₁ Y₁ ⊕ (Ulp G X₁ Y₁ × Bool)

/-- Target vertex in `Vlp X₁` of a wire. -/
def wireDst {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V} :
    WireIdx G X₁ Y₁ → Vlp X₁
  | Sum.inl e => e.1.2
  | Sum.inr (p, false) => p.1.1
  | Sum.inr (p, true) => p.1.2

/-- Value type transmitted along a wire. -/
abbrev wireVal {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (Dom_lp : ObsDomain (Vlp X₁)) (DomU_lp : Ulp G X₁ Y₁ → Type) :
    WireIdx G X₁ Y₁ → Type
  | Sum.inl e => Dom_lp.Dom e.1.1
  | Sum.inr (p, _) => DomU_lp p

instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (Dom_lp : ObsDomain (Vlp X₁)) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] (ω : WireIdx G X₁ Y₁) :
    Fintype (wireVal Dom_lp DomU_lp ω) := by
  cases ω with
  | inl e => exact Dom_lp.fin e.1.1
  | inr p => rcases p with ⟨p, _⟩; dsimp only [wireVal]; infer_instance

instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (Dom_lp : ObsDomain (Vlp X₁)) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, DecidableEq (DomU_lp p)] (ω : WireIdx G X₁ Y₁) :
    DecidableEq (wireVal Dom_lp DomU_lp ω) := by
  cases ω with
  | inl e => exact Dom_lp.dec e.1.1
  | inr p => rcases p with ⟨p, _⟩; dsimp only [wireVal]; infer_instance

instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (Dom_lp : ObsDomain (Vlp X₁)) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Nonempty (DomU_lp p)] (ω : WireIdx G X₁ Y₁) :
    Nonempty (wireVal Dom_lp DomU_lp ω) := by
  cases ω with
  | inl e => exact Dom_lp.nonempty e.1.1
  | inr p => rcases p with ⟨p, _⟩; dsimp only [wireVal]; infer_instance

/-- Extract a `Nodup` list of intermediate `W`-vertices from `reachVia G W c b` (when `b ∉ W`). -/
private lemma exists_reachVia_list {G : SemiMarkovianGraph V U} {W : Finset V} {c b : V}
    (hb : b ∉ W) (h : reachVia G W c b) :
    ∃ ws : List V,
      ws.Nodup ∧
      (∀ w ∈ ws, w ∈ W) ∧
      (ws = [] → c = b) ∧
      (∀ hne : ws ≠ [], ws.head hne = c ∧ G.dir (ws.getLast hne) b) ∧
      (∀ i (hi : i + 1 < ws.length), G.dir ws[i] ws[i + 1]) := by
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], List.nodup_nil, by simp, fun _ => rfl, fun h => absurd rfl h, fun _ hi => by simp at hi⟩
  · intro x y ⟨hxW, hxy⟩ _ ih
    rcases ih with ⟨ws, hnodup, hmemW, hnil, hne, hchain⟩
    have hx_not_mem : x ∉ ws := by
      intro hxws
      have hreach_y : ∀ k (hk : k < ws.length), Relation.ReflTransGen G.dir y ws[k] := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hne_ws : ws ≠ [] := List.ne_nil_of_length_pos hk
          have h0 : ws[0] = ws.head hne_ws := (List.head_eq_getElem_zero hne_ws).symm
          rw [h0, (hne hne_ws).1]
        | succ k ihk =>
          intro hk
          exact Relation.ReflTransGen.tail (ihk (by omega)) (hchain k hk)
      rcases List.mem_iff_getElem.mp hxws with ⟨k, hk, hkx⟩
      have hyx : Relation.ReflTransGen G.dir y x := hkx ▸ hreach_y k hk
      exact G.acyclic x (Relation.TransGen.head' hxy hyx)
    refine ⟨x :: ws, List.nodup_cons.mpr ⟨hx_not_mem, hnodup⟩, ?_,
      fun h => absurd h (List.cons_ne_nil _ _), ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hwws
      · exact hxW
      · exact hmemW w hwws
    · intro _
      refine ⟨rfl, ?_⟩
      cases ws with
      | nil => simpa [hnil rfl] using hxy
      | cons z zs => simpa [List.getLast_cons (List.cons_ne_nil z zs)] using (hne (List.cons_ne_nil z zs)).2
    · intro i hi
      cases i with
      | zero =>
        cases ws with
        | nil => simp at hi
        | cons z zs =>
          have hzy : z = y := (hne (List.cons_ne_nil z zs)).1
          simpa [hzy] using hxy
      | succ j => exact hchain j (by simp at hi; omega)

/-- Chosen routing of every projected directed edge and every projected bidirected edge of
    `latProjGraph G X₁ Y₁` through `W₁ = Anc_{G[V \ Y₁]}(X₁) \ X₁`. -/
structure RouteData (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) where
  biRoot : Ulp G X₁ Y₁ → V ⊕ U
  biRoot_fork_mem : ∀ p w₀, biRoot p = Sum.inl w₀ → w₀ ∈ G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
  nodes : WireIdx G X₁ Y₁ → List V
  nodes_nodup : ∀ ω, (nodes ω).Nodup
  nodes_mem : ∀ ω, ∀ w ∈ nodes ω, w ∈ G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
  nodes_step : ∀ ω (i : ℕ) (hi : i + 1 < (nodes ω).length), G.dir (nodes ω)[i] (nodes ω)[i + 1]
  nodes_last : ∀ ω (hne : nodes ω ≠ []), G.dir ((nodes ω).getLast hne) (wireDst ω).val
  dir_nil : ∀ e : DirEdgeLp G X₁ Y₁, nodes (Sum.inl e) = [] → G.dir e.1.1.val e.1.2.val
  dir_head : ∀ e : DirEdgeLp G X₁ Y₁, ∀ hne : nodes (Sum.inl e) ≠ [],
    G.dir e.1.1.val ((nodes (Sum.inl e)).head hne)
  fork_nil : ∀ (p : Ulp G X₁ Y₁) (side : Bool) (w₀ : V),
    biRoot p = Sum.inl w₀ → nodes (Sum.inr (p, side)) = [] →
    G.dir w₀ (wireDst (Sum.inr (p, side))).val
  fork_head : ∀ (p : Ulp G X₁ Y₁) (side : Bool) (w₀ : V),
    biRoot p = Sum.inl w₀ → ∀ hne : nodes (Sum.inr (p, side)) ≠ [],
    G.dir w₀ ((nodes (Sum.inr (p, side))).head hne)
  conf_nil : ∀ (p : Ulp G X₁ Y₁) (side : Bool) (u : U),
    biRoot p = Sum.inr u → nodes (Sum.inr (p, side)) = [] →
    G.uHasChild u (wireDst (Sum.inr (p, side))).val
  conf_head : ∀ (p : Ulp G X₁ Y₁) (side : Bool) (u : U),
    biRoot p = Sum.inr u → ∀ hne : nodes (Sum.inr (p, side)) ≠ [],
    G.uHasChild u ((nodes (Sum.inr (p, side))).head hne)

/-- Existence of a canonical `RouteData` for any `G, X₁, Y₁`. -/
private noncomputable def mkRouteData (G : SemiMarkovianGraph V U) (X₁ Y₁ : Finset V) :
    RouteData G X₁ Y₁ := by
  classical
  let W₁ := G.ancIn (Finset.univ \ Y₁) X₁ \ X₁
  have hX_notW : ∀ x : Vlp X₁, x.val ∉ W₁ := fun x hx => (Finset.mem_sdiff.mp hx).2 x.2
  -- Directed edge wires
  have hdir_ex : ∀ e : DirEdgeLp G X₁ Y₁,
      ∃ ws : List V, ws.Nodup ∧ (∀ w ∈ ws, w ∈ W₁) ∧
        (ws = [] → G.dir e.1.1.val e.1.2.val) ∧
        (∀ hne : ws ≠ [], G.dir e.1.1.val (ws.head hne) ∧ G.dir (ws.getLast hne) e.1.2.val) ∧
        (∀ i (hi : i + 1 < ws.length), G.dir ws[i] ws[i + 1]) := by
    intro e
    rcases e.2 with ⟨_, c, hac, hcb⟩
    rcases exists_reachVia_list (hX_notW e.1.2) hcb with ⟨ws, hnd, hm, hnil, hne, hst⟩
    exact ⟨ws, hnd, hm, fun h => hnil h ▸ hac,
      fun h => ⟨(hne h).1 ▸ hac, (hne h).2⟩, hst⟩
  -- Bidirected edge treks
  have hbi_ex : ∀ p : Ulp G X₁ Y₁,
      ∃ (rt : V ⊕ U) (ws1 ws2 : List V),
        (∀ w₀, rt = Sum.inl w₀ → w₀ ∈ W₁) ∧
        ws1.Nodup ∧ (∀ w ∈ ws1, w ∈ W₁) ∧
        (∀ i (hi : i + 1 < ws1.length), G.dir ws1[i] ws1[i + 1]) ∧
        (∀ hne : ws1 ≠ [], G.dir (ws1.getLast hne) p.1.1.val) ∧
        ws2.Nodup ∧ (∀ w ∈ ws2, w ∈ W₁) ∧
        (∀ i (hi : i + 1 < ws2.length), G.dir ws2[i] ws2[i + 1]) ∧
        (∀ hne : ws2 ≠ [], G.dir (ws2.getLast hne) p.1.2.val) ∧
        (∀ w₀, rt = Sum.inl w₀ →
          (ws1 = [] → G.dir w₀ p.1.1.val) ∧ (∀ hne, G.dir w₀ (ws1.head hne)) ∧
          (ws2 = [] → G.dir w₀ p.1.2.val) ∧ (∀ hne, G.dir w₀ (ws2.head hne))) ∧
        (∀ u, rt = Sum.inr u →
          (ws1 = [] → G.uHasChild u p.1.1.val) ∧ (∀ hne, G.uHasChild u (ws1.head hne)) ∧
          (ws2 = [] → G.uHasChild u p.1.2.val) ∧ (∀ hne, G.uHasChild u (ws2.head hne))) := by
    intro p
    rcases p.2.2 with ⟨w₀, hw₀W, hwa, hwb⟩ | ⟨u, h12⟩
    · have hwa_step : ∃ c1, G.dir w₀ c1 ∧ reachVia G W₁ c1 p.1.1.val := by
        rcases Relation.ReflTransGen.cases_head hwa with heq | ⟨c1, ⟨_, hdir⟩, hrest⟩
        · exact absurd (heq ▸ hw₀W) (hX_notW p.1.1)
        · exact ⟨c1, hdir, hrest⟩
      have hwb_step : ∃ c2, G.dir w₀ c2 ∧ reachVia G W₁ c2 p.1.2.val := by
        rcases Relation.ReflTransGen.cases_head hwb with heq | ⟨c2, ⟨_, hdir⟩, hrest⟩
        · exact absurd (heq ▸ hw₀W) (hX_notW p.1.2)
        · exact ⟨c2, hdir, hrest⟩
      rcases hwa_step with ⟨c1, h1d, h1r⟩
      rcases hwb_step with ⟨c2, h2d, h2r⟩
      rcases exists_reachVia_list (hX_notW p.1.1) h1r with ⟨ws1, hnd1, hm1, hnil1, hne1, hst1⟩
      rcases exists_reachVia_list (hX_notW p.1.2) h2r with ⟨ws2, hnd2, hm2, hnil2, hne2, hst2⟩
      refine ⟨Sum.inl w₀, ws1, ws2, ?_, hnd1, hm1, hst1, fun h => (hne1 h).2,
        hnd2, hm2, hst2, fun h => (hne2 h).2, ?_, ?_⟩
      · intro w' hw'; cases hw'; exact hw₀W
      · intro w' hw'; cases hw'
        exact ⟨fun h => hnil1 h ▸ h1d, fun h => (hne1 h).1 ▸ h1d,
               fun h => hnil2 h ▸ h2d, fun h => (hne2 h).1 ▸ h2d⟩
      · intro u hu; cases hu
    · have hlegs : ∃ c1 c2, G.uHasChild u c1 ∧ G.uHasChild u c2 ∧
          reachVia G W₁ c1 p.1.1.val ∧ reachVia G W₁ c2 p.1.2.val := by
        rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨G.uChild₁ u, G.uChild₂ u, Or.inl rfl, Or.inr rfl, h1, h2⟩
        · exact ⟨G.uChild₂ u, G.uChild₁ u, Or.inr rfl, Or.inl rfl, h1, h2⟩
      rcases hlegs with ⟨c1, c2, hc1, hc2, h1r, h2r⟩
      rcases exists_reachVia_list (hX_notW p.1.1) h1r with ⟨ws1, hnd1, hm1, hnil1, hne1, hst1⟩
      rcases exists_reachVia_list (hX_notW p.1.2) h2r with ⟨ws2, hnd2, hm2, hnil2, hne2, hst2⟩
      refine ⟨Sum.inr u, ws1, ws2, ?_, hnd1, hm1, hst1, fun h => (hne1 h).2,
        hnd2, hm2, hst2, fun h => (hne2 h).2, ?_, ?_⟩
      · intro w' hw'; cases hw'
      · intro w' hw'; cases hw'
      · intro u' hu'; cases hu'
        exact ⟨fun h => hnil1 h ▸ hc1, fun h => (hne1 h).1 ▸ hc1,
               fun h => hnil2 h ▸ hc2, fun h => (hne2 h).1 ▸ hc2⟩
  exact
    { biRoot := fun p => (hbi_ex p).choose
      biRoot_fork_mem := fun p w₀ h => (hbi_ex p).choose_spec.choose_spec.choose_spec.1 w₀ h
      nodes := fun ω => match ω with
        | Sum.inl e => (hdir_ex e).choose
        | Sum.inr (p, false) => (hbi_ex p).choose_spec.choose
        | Sum.inr (p, true) => (hbi_ex p).choose_spec.choose_spec.choose
      nodes_nodup := fun ω => by
        rcases ω with e | ⟨p, side⟩
        · exact (hdir_ex e).choose_spec.1
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.1
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
      nodes_mem := fun ω => by
        rcases ω with e | ⟨p, side⟩
        · exact (hdir_ex e).choose_spec.2.1
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.1
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
      nodes_step := fun ω => by
        rcases ω with e | ⟨p, side⟩
        · exact (hdir_ex e).choose_spec.2.2.2.2
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.1
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1
      nodes_last := fun ω hne => by
        rcases ω with e | ⟨p, side⟩
        · exact ((hdir_ex e).choose_spec.2.2.2.1 hne).2
        · cases side
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.1 hne
          · exact (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1 hne
      dir_nil := fun e h => (hdir_ex e).choose_spec.2.2.1 h
      dir_head := fun e hne => ((hdir_ex e).choose_spec.2.2.2.1 hne).1
      fork_nil := fun p side w₀ hrt hnil => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 w₀ hrt
        cases side
        · exact h.1 hnil
        · exact h.2.2.1 hnil
      fork_head := fun p side w₀ hrt hne => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1 w₀ hrt
        cases side
        · exact h.2.1 hne
        · exact h.2.2.2 hne
      conf_nil := fun p side u hrt hnil => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 u hrt
        cases side
        · exact h.1 hnil
        · exact h.2.2.1 hnil
      conf_head := fun p side u hrt hne => by
        have h := (hbi_ex p).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2 u hrt
        cases side
        · exact h.2.1 hne
        · exact h.2.2.2 hne }

/-- Root slots hosted at observed vertex `v ∉ X₁`. -/
abbrev RootSlot {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type) (v : V) : Type :=
  ∀ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, DomU_lp p.1

/-- Relay slots hosted at observed vertex `v ∉ X₁`. -/
abbrev RelaySlot {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type) (v : V) : Type :=
  ∀ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω}, wireVal Dom_lp DomU_lp ω.1

/-- Confounder slots hosted at latent variable `u : U`. -/
abbrev ConfSlot {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type) (u : U) : Type :=
  ∀ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}, DomU_lp p.1

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] (v : V) : Fintype (RootSlot R DomU_lp v) := by
  classical exact Pi.instFintype

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, DecidableEq (DomU_lp p)] (v : V) : DecidableEq (RootSlot R DomU_lp v) := by
  classical exact Fintype.decidablePiFintype

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Nonempty (DomU_lp p)] (v : V) : Nonempty (RootSlot R DomU_lp v) :=
  ⟨fun p => Classical.arbitrary (DomU_lp p.1)⟩

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] (v : V) : Fintype (RelaySlot R Dom_lp DomU_lp v) := by
  classical exact Pi.instFintype

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, DecidableEq (DomU_lp p)] (v : V) : DecidableEq (RelaySlot R Dom_lp DomU_lp v) := by
  classical exact Fintype.decidablePiFintype

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Nonempty (DomU_lp p)] (v : V) : Nonempty (RelaySlot R Dom_lp DomU_lp v) :=
  ⟨fun ω => Classical.arbitrary (wireVal Dom_lp DomU_lp ω.1)⟩

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] (u : U) : Fintype (ConfSlot R DomU_lp u) := by
  classical exact Pi.instFintype

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, DecidableEq (DomU_lp p)] (u : U) : DecidableEq (ConfSlot R DomU_lp u) := by
  classical exact Fintype.decidablePiFintype

noncomputable instance {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Nonempty (DomU_lp p)] (u : U) : Nonempty (ConfSlot R DomU_lp u) :=
  ⟨fun p => Classical.arbitrary (DomU_lp p.1)⟩

/-- Shared lifted observed domain on `V`: depends ONLY on `(R, Dom_lp, DomU_lp)`, NOT on `pV`, `pU`,
    or the noise parameter `ε`! -/
noncomputable def liftedDom {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)] :
    ObsDomain V where
  Dom v := if hv : v ∈ X₁ then Dom_lp.Dom ⟨v, hv⟩
           else RootSlot R DomU_lp v × RelaySlot R Dom_lp DomU_lp v
  fin v := by
    by_cases hv : v ∈ X₁
    · simp only [hv, ↓reduceDIte]; exact Dom_lp.fin ⟨v, hv⟩
    · simp only [hv, ↓reduceDIte]; infer_instance
  dec v := by
    by_cases hv : v ∈ X₁
    · simp only [hv, ↓reduceDIte]; exact Dom_lp.dec ⟨v, hv⟩
    · simp only [hv, ↓reduceDIte]; infer_instance
  nonempty v := by
    by_cases hv : v ∈ X₁
    · simp only [hv, ↓reduceDIte]; exact Dom_lp.nonempty ⟨v, hv⟩
    · simp only [hv, ↓reduceDIte]; exact ⟨(Classical.arbitrary _, Classical.arbitrary _)⟩

/-- Project an observed assignment on `liftedDom` down to `Vlp X₁`. -/
noncomputable def projObs {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (obs : ObsAssign (liftedDom R Dom_lp DomU_lp)) : ObsAssign Dom_lp :=
  fun x => cast (by simp [liftedDom, x.2]) (obs x.val)

/-- Extend an observed assignment on `Vlp X₁` to `liftedDom` (with arbitrary defaults outside `X₁`). -/
noncomputable def extendObs {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (obs_lp : ObsAssign Dom_lp) : ObsAssign (liftedDom R Dom_lp DomU_lp) :=
  fun v =>
    if hv : v ∈ X₁ then cast (by simp [liftedDom, hv]) (obs_lp ⟨v, hv⟩)
    else cast (by simp [liftedDom, hv]) (Classical.arbitrary (RootSlot R DomU_lp v × RelaySlot R Dom_lp DomU_lp v))

lemma projObs_extendObs {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (obs_lp : ObsAssign Dom_lp) :
    projObs (R := R) (DomU_lp := DomU_lp) (extendObs (R := R) (DomU_lp := DomU_lp) obs_lp) = obs_lp := by
  funext x
  simp [projObs, extendObs, x.2]

private noncomputable def obsW {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (obs : ObsAssign (liftedDom R Dom_lp DomU_lp)) {v : V} (hv : v ∉ X₁) :
    RootSlot R DomU_lp v × RelaySlot R Dom_lp DomU_lp v :=
  cast (by simp [liftedDom, hv]) (obs v)

private lemma cast_eq_of_eq {α β : Type} (h : α = β) {x y : α} (hxy : x = y) :
    cast h x = cast h y := by subst hxy; rfl

private lemma obsW_eq_of_eq {G : SemiMarkovianGraph V U} {X₁ Y₁ : Finset V}
    {R : RouteData G X₁ Y₁} {Dom_lp : ObsDomain (Vlp X₁)}
    {DomU_lp : Ulp G X₁ Y₁ → Type}
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    {o₁ o₂ : ObsAssign (liftedDom R Dom_lp DomU_lp)} {v : V} (hv : v ∉ X₁)
    (h : o₁ v = o₂ v) : obsW o₁ hv = obsW o₂ hv := by
  simp only [obsW]; exact cast_eq_of_eq _ h

set_option maxHeartbeats 1200000 in
/-- **Depolarizing Noisy-Channel Lifting Theorem**:
    Given `X₁, Y₁` disjoint, `S ⊆ X₁`, `paOut G S ⊆ X₁ ∪ Y₁`, and ANY model `M_lp` of
    `latProjGraph G X₁ Y₁` whose conditional probabilities `pV` and latent priors `pU` are
    strictly positive everywhere, there exists a strictly positive model `M` of `G` on the
    SHARED domain `liftedDom R Dom_lp DomU_lp` satisfying:
    1. `M.IsPositive`
    2. `∀ obs, M.QXY X₁ Y₁ obs = M_lp.Pobs (projObs obs)`
    3. `∀ obs, M.Q S obs = M_lp.Q (S.subtype (· ∈ X₁)) (projObs obs)`! -/
theorem lift_strictPos_latProj_model
    {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hDisj : Disjoint X₁ Y₁) (hSX : S ⊆ X₁) (hpa : paOut G S ⊆ X₁ ∪ Y₁)
    (R : RouteData G X₁ Y₁) (Dom_lp : ObsDomain (Vlp X₁))
    (DomU_lp : Ulp G X₁ Y₁ → Type)
    [∀ p, Fintype (DomU_lp p)] [∀ p, DecidableEq (DomU_lp p)] [∀ p, Nonempty (DomU_lp p)]
    (M_lp : CausalModel (latProjGraph G X₁ Y₁) Dom_lp)
    (hDomU : M_lp.DomU = DomU_lp)
    (hpU_pos : ∀ u x, 0 < M_lp.pU u x)
    (hpV_pos : ∀ v obs lat, 0 < M_lp.pV v obs lat) :
    ∃ M : CausalModel G (liftedDom R Dom_lp DomU_lp),
      M.IsPositive ∧
      (∀ obs, M.QXY X₁ Y₁ obs = M_lp.Pobs (projObs obs)) ∧
      (∀ obs, M.Q S obs = M_lp.Q (S.subtype (· ∈ X₁)) (projObs obs)) := by
  classical
  -- Transport M_lp along hDomU so M_lp.DomU is definitionally DomU_lp!
  subst hDomU
  let G_lp := latProjGraph G X₁ Y₁
  let D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  let W₁ := D₁ \ X₁
  let D := liftedDom R Dom_lp M_lp.DomU
  let InWires (b : Vlp X₁) := {ω : WireIdx G X₁ Y₁ // wireDst ω = b}
  have hW_notX : ∀ {w : V}, w ∈ W₁ → w ∉ X₁ := fun hw => (Finset.mem_sdiff.mp hw).2
  -- Source value of wire ω given (obs, lat)
  let srcVal (ω : WireIdx G X₁ Y₁) (obs : ObsAssign D) (lat : ∀ u : U, ConfSlot R M_lp.DomU u) :
      wireVal Dom_lp M_lp.DomU ω :=
    match ω with
    | Sum.inl e => projObs obs e.1.1
    | Sum.inr (p, _) =>
      match h : R.biRoot p with
      | Sum.inl w₀ => (obsW obs (hW_notX (R.biRoot_fork_mem p w₀ h))).1 ⟨p, h⟩
      | Sum.inr u => lat u ⟨p, h⟩
  -- Predecessor value of relay node `w ∈ R.nodes ω` at index `i`
  let relayPred (ω : WireIdx G X₁ Y₁) (i : Fin (R.nodes ω).length)
      (obs : ObsAssign D) (lat : ∀ u : U, ConfSlot R M_lp.DomU u) :
      wireVal Dom_lp M_lp.DomU ω :=
    if hi : i.val = 0 then srcVal ω obs lat
    else
      let w_prev := (R.nodes ω)[i.val - 1]'(by omega)
      have hw_prev_mem : w_prev ∈ R.nodes ω := List.getElem_mem (by omega)
      (obsW obs (hW_notX (R.nodes_mem ω w_prev hw_prev_mem))).2 ⟨ω, hw_prev_mem⟩
  -- Received value at `wireDst ω` from wire `ω`
  let recvVal (ω : WireIdx G X₁ Y₁) (obs : ObsAssign D) (lat : ∀ u : U, ConfSlot R M_lp.DomU u) :
      wireVal Dom_lp M_lp.DomU ω :=
    if h0 : (R.nodes ω).length = 0 then srcVal ω obs lat
    else
      let w_last := (R.nodes ω)[(R.nodes ω).length - 1]'(by omega)
      have hw_last_mem : w_last ∈ R.nodes ω := List.getElem_mem (by omega)
      (obsW obs (hW_notX (R.nodes_mem ω w_last hw_last_mem))).2 ⟨ω, hw_last_mem⟩
  -- Reconstruct (obs_lp, lat_lp) at target `b` from `obs_b` and `vals : ∀ ω : InWires b, wireVal ω.1`
  let defObs : ObsAssign Dom_lp := fun x => Classical.arbitrary (Dom_lp.Dom x)
  let defLat : ∀ p : Ulp G X₁ Y₁, M_lp.DomU p := fun p => Classical.arbitrary (M_lp.DomU p)
  let recObs (b : Vlp X₁) (val_b : Dom_lp.Dom b)
      (vals : ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ObsAssign Dom_lp :=
    fun a =>
      if hab : a = b then hab ▸ val_b
      else if hdir : G_lp.dir a b then vals ⟨Sum.inl ⟨(a, b), hdir⟩, rfl⟩
      else defObs a
  let recLat (b : Vlp X₁)
      (vals : ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ∀ p : Ulp G X₁ Y₁, M_lp.DomU p :=
    fun p =>
      if h1 : p.1.1 = b then vals ⟨Sum.inr (p, false), h1⟩
      else if h2 : p.1.2 = b then vals ⟨Sum.inr (p, true), h2⟩
      else defLat p
  -- Step 1: Choose ε ∈ (0, 1) small enough that the deconvolved pV at every `b : Vlp X₁` is > 0!
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ (b : Vlp X₁) (val_b : Dom_lp.Dom b)
        (w : ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
        0 < ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
          M_lp.pV b (recObs b val_b vals) (recLat b vals) *
          ∏ ω : InWires b,
            depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (w ω) := by
    by_cases hneX : Nonempty (Vlp X₁)
    · haveI : Nonempty (Vlp X₁) := hneX
      let Lmax : ℕ := Finset.univ.sup (fun ω : WireIdx G X₁ Y₁ => (R.nodes ω).length)
      let Cmax : ℕ := Finset.univ.sup (fun b : Vlp X₁ =>
        Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) *
        Fintype.card (InWires b) * 2 ^ Fintype.card (InWires b))
      let Tup := Vlp X₁ × ObsAssign Dom_lp × (∀ p : Ulp G X₁ Y₁, M_lp.DomU p)
      have hTup_ne : (Finset.univ : Finset Tup).Nonempty :=
        ⟨(Classical.arbitrary _, defObs, defLat), Finset.mem_univ _⟩
      obtain ⟨t₀, _, ht₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset Tup)
        (fun t => M_lp.pV t.1 t.2.1 t.2.2) hTup_ne
      let m : ℝ := M_lp.pV t₀.1 t₀.2.1 t₀.2.2
      have hm_pos : 0 < m := hpV_pos t₀.1 t₀.2.1 t₀.2.2
      have hm_le : ∀ b o l, m ≤ M_lp.pV b o l :=
        fun b o l => ht₀_min (b, o, l) (Finset.mem_univ _)
      have hpV_le_one : ∀ b o l, M_lp.pV b o l ≤ 1 := by
        intro b o l
        have hsum := M_lp.pV_sum_one b o l
        have hsingle : M_lp.pV b (Function.update o b (o b)) l ≤
            ∑ val : Dom_lp.Dom b, M_lp.pV b (Function.update o b val) l :=
          Finset.single_le_sum (fun val _ => M_lp.pV_nonneg b _ l) (Finset.mem_univ (o b))
        simpa [Function.update_eq_self, hsum] using hsingle
      let ε : ℝ := min (1 / (4 * ((Lmax : ℝ) + 1))) (m / (8 * ((Cmax : ℝ) + 1) * ((Lmax : ℝ) + 1)))
      have hε_pos : 0 < ε := by
        dsimp only [ε]; apply lt_min <;> positivity
      have hε_L : ((Lmax : ℝ) + 1) * ε ≤ 1 / 4 := by
        have h1 : ε ≤ 1 / (4 * ((Lmax : ℝ) + 1)) := min_le_left _ _
        have hposL : (0 : ℝ) < (Lmax : ℝ) + 1 := by positivity
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hposL)
        have hsimp : ((Lmax : ℝ) + 1) * (1 / (4 * ((Lmax : ℝ) + 1))) = 1 / 4 := by
          field_simp [ne_of_gt hposL]
        linarith
      have hε_lt1 : ε < 1 := by
        have hL1 : (1 : ℝ) ≤ (Lmax : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) Lmax]
        nlinarith
      have hε_err : (Cmax : ℝ) * (2 * ((Lmax : ℝ) + 1) * ε) ≤ m / 4 := by
        have h2 : ε ≤ m / (8 * ((Cmax : ℝ) + 1) * ((Lmax : ℝ) + 1)) := min_le_right _ _
        have hposC : (0 : ℝ) < (Cmax : ℝ) + 1 := by positivity
        have hposL : (0 : ℝ) < (Lmax : ℝ) + 1 := by positivity
        have hC_le : (Cmax : ℝ) ≤ (Cmax : ℝ) + 1 := by linarith
        calc (Cmax : ℝ) * (2 * ((Lmax : ℝ) + 1) * ε)
            ≤ ((Cmax : ℝ) + 1) * (2 * ((Lmax : ℝ) + 1) *
                (m / (8 * ((Cmax : ℝ) + 1) * ((Lmax : ℝ) + 1)))) := by
              apply mul_le_mul hC_le
              · exact mul_le_mul_of_nonneg_left h2 (by positivity)
              · positivity
              · linarith
          _ = m / 4 := by field_simp [ne_of_gt hposC, ne_of_gt hposL]; ring
      refine ⟨ε, hε_pos, hε_lt1, fun b val_b w => ?_⟩
      have hbound := tensor_depolKinv_sub_abs_le
        (ι := InWires b) (α := fun ω => wireVal Dom_lp M_lp.DomU ω.1)
        (L := fun ω => (R.nodes ω.1).length) (Lmax := Lmax)
        (fun ω => Finset.le_sup (f := fun ω' => (R.nodes ω').length) (Finset.mem_univ ω.1))
        (le_of_lt hε_pos) (by linarith)
        (fun vals => M_lp.pV b (recObs b val_b vals) (recLat b vals))
        (fun vals => M_lp.pV_nonneg _ _ _)
        (fun vals => hpV_le_one _ _ _)
        w
      have hCb : (Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) : ℝ) *
          (Fintype.card (InWires b) : ℝ) * (2 : ℝ) ^ Fintype.card (InWires b) ≤ (Cmax : ℝ) := by
        have hnat : Fintype.card (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) *
            Fintype.card (InWires b) * 2 ^ Fintype.card (InWires b) ≤ Cmax :=
          Finset.le_sup (f := fun b' : Vlp X₁ =>
            Fintype.card (∀ ω : InWires b', wireVal Dom_lp M_lp.DomU ω.1) *
            Fintype.card (InWires b') * 2 ^ Fintype.card (InWires b')) (Finset.mem_univ b)
        exact_mod_cast hnat
      have hdiff_le : |(∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b (recObs b val_b vals) (recLat b vals) *
            ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
              (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (w ω)) -
            M_lp.pV b (recObs b val_b w) (recLat b w)| ≤ m / 4 := by
        calc _ ≤ _ := hbound
          _ ≤ (Cmax : ℝ) * (2 * ((Lmax : ℝ) + 1) * ε) :=
              mul_le_mul_of_nonneg_right hCb (by positivity)
          _ ≤ m / 4 := hε_err
      have hlow := (abs_le.mp hdiff_le).1
      have hfw := hm_le b (recObs b val_b w) (recLat b w)
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun b => (hneX ⟨b⟩).elim⟩
  rcases hε_ex with ⟨ε, hε0, hε1, hε_pos_sum⟩
  -- Step 2: Construct the lifted CausalModel M on G and D!
  -- Helper: locality of srcVal, relayPred, recvVal
  have hsrc_local_dir : ∀ (e : DirEdgeLp G X₁ Y₁) (o₁ o₂ : ObsAssign D) (l₁ l₂),
      o₁ e.1.1.val = o₂ e.1.1.val → srcVal (Sum.inl e) o₁ l₁ = srcVal (Sum.inl e) o₂ l₂ := by
    intro e o₁ o₂ l₁ l₂ heq
    simp only [srcVal, projObs]; exact cast_eq_of_eq _ heq
  have hsrc_local_bi : ∀ (p : Ulp G X₁ Y₁) (side : Bool) (o₁ o₂ : ObsAssign D) (l₁ l₂),
      (∀ w₀, R.biRoot p = Sum.inl w₀ → o₁ w₀ = o₂ w₀) →
      (∀ u, R.biRoot p = Sum.inr u → l₁ u = l₂ u) →
      srcVal (Sum.inr (p, side)) o₁ l₁ = srcVal (Sum.inr (p, side)) o₂ l₂ := by
    intro p side o₁ o₂ l₁ l₂ ho hl
    dsimp only [srcVal]
    split
    · next w₀ h =>
      rw [obsW_eq_of_eq _ (ho w₀ h)]
    · next u h =>
      rw [hl u h]
  have hrecv_local : ∀ (b : Vlp X₁) (ω : InWires b) (o₁ o₂ : ObsAssign D) (l₁ l₂),
      (∀ w, G.dir w b.val → o₁ w = o₂ w) →
      (∀ u, G.uHasChild u b.val → l₁ u = l₂ u) →
      recvVal ω.1 o₁ l₁ = recvVal ω.1 o₂ l₂ := by
    intro b ⟨ω, hdst⟩ o₁ o₂ l₁ l₂ hdir hlat
    dsimp only [recvVal]
    split_ifs with h0
    · have hnil : R.nodes ω = [] := List.eq_nil_of_length_eq_zero h0
      cases ω with
      | inl e =>
        have hd : G.dir e.1.1.val b.val := by
          have := R.dir_nil e hnil; exact hdst ▸ this
        exact hsrc_local_dir e o₁ o₂ l₁ l₂ (hdir _ hd)
      | inr ps =>
        rcases ps with ⟨p, side⟩
        apply hsrc_local_bi p side o₁ o₂ l₁ l₂
        · intro w₀ hrt
          have hd : G.dir w₀ b.val := hdst ▸ R.fork_nil p side w₀ hrt hnil
          exact hdir w₀ hd
        · intro u hrt
          have hu : G.uHasChild u b.val := hdst ▸ R.conf_nil p side u hrt hnil
          exact hlat u hu
    · have hne : R.nodes ω ≠ [] := List.ne_nil_of_length_pos (Nat.pos_of_ne_zero h0)
      have hlast_eq : (R.nodes ω)[(R.nodes ω).length - 1]'(by omega) = (R.nodes ω).getLast hne :=
        (List.getLast_eq_getElem hne).symm
      have hd : G.dir ((R.nodes ω)[(R.nodes ω).length - 1]'(by omega)) b.val := by
        rw [hlast_eq]; exact hdst ▸ R.nodes_last ω hne
      rw [obsW_eq_of_eq _ (hdir _ hd)]
  -- Build M : CausalModel G D
  let M : CausalModel G D :=
    { DomU := fun u => ConfSlot R M_lp.DomU u
      finU := fun u => inferInstance
      decU := fun u => inferInstance
      nonemptyU := fun u => inferInstance
      pU := fun u val => ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}, M_lp.pU p.1 (val p)
      pU_nonneg := fun u val => Finset.prod_nonneg (fun p _ => M_lp.pU_nonneg p.1 (val p))
      pU_sum_one := fun u => by
        rw [← Fintype.prod_sum (fun (p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}) x => M_lp.pU p.1 x)]
        exact Finset.prod_eq_one (fun p _ => by convert M_lp.pU_sum_one p.1)
      pV := fun v obs lat =>
        if hv : v ∈ X₁ then
          let b : Vlp X₁ := ⟨v, hv⟩
          ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b (recObs b (projObs obs b) vals) (recLat b vals) *
            ∏ ω : InWires b,
              depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                (vals ω) (recvVal ω.1 obs lat)
        else
          let rw_val := obsW obs hv
          (∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rw_val.1 p)) *
          (∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
            depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rw_val.2 ω)
              (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat))
      pV_nonneg := fun v obs lat => by
        split_ifs with hv
        · exact le_of_lt (hε_pos_sum ⟨v, hv⟩ (projObs obs ⟨v, hv⟩) (fun ω => recvVal ω.1 obs lat))
        · apply mul_nonneg
          · exact Finset.prod_nonneg (fun p _ => M_lp.pU_nonneg p.1 _)
          · exact Finset.prod_nonneg (fun ω _ => le_of_lt (depolK_pos hε0 hε1 _ _))
      pV_local := fun v o₁ o₂ l₁ l₂ hv_eq hdir hlat => by
        split_ifs with hv
        · apply Finset.sum_congr rfl; intro vals _
          have hpb : projObs o₁ ⟨v, hv⟩ = projObs o₂ ⟨v, hv⟩ := by
            simp only [projObs]; exact cast_eq_of_eq _ hv_eq
          rw [hpb]
          congr 1
          apply Finset.prod_congr rfl; intro ω _
          rw [hrecv_local ⟨v, hv⟩ ω o₁ o₂ l₁ l₂ hdir hlat]
        · have how : obsW o₁ hv = obsW o₂ hv := obsW_eq_of_eq hv hv_eq
          dsimp only
          rw [how]
          congr 1
          apply Finset.prod_congr rfl; intro ⟨ω, hw⟩ _
          congr 1
          dsimp only [relayPred]
          split_ifs with hi0
          · have hne : R.nodes ω ≠ [] := List.ne_nil_of_mem hw
            have hhead : (R.nodes ω).head hne = v := by
              rw [List.head_eq_getElem_zero hne]
              have hidx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
              simpa [hi0] using hidx
            cases ω with
            | inl e =>
              have hd : G.dir e.1.1.val v := hhead ▸ R.dir_head e hne
              exact hsrc_local_dir e o₁ o₂ l₁ l₂ (hdir _ hd)
            | inr ps =>
              rcases ps with ⟨p, side⟩
              apply hsrc_local_bi p side o₁ o₂ l₁ l₂
              · intro w₀ hrt
                have hd : G.dir w₀ v := hhead ▸ R.fork_head p side w₀ hrt hne
                exact hdir w₀ hd
              · intro u hrt
                have hu : G.uHasChild u v := hhead ▸ R.conf_head p side u hrt hne
                exact hlat u hu
          · have hidx_lt : (R.nodes ω).idxOf v < (R.nodes ω).length :=
              List.idxOf_lt_length_iff.mpr hw
            have hstep : G.dir ((R.nodes ω)[(R.nodes ω).idxOf v - 1]'(by omega))
                ((R.nodes ω)[(R.nodes ω).idxOf v]'hidx_lt) := by
              have h1 := R.nodes_step ω ((R.nodes ω).idxOf v - 1) (by omega)
              simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using h1
            rw [List.getElem_idxOf hidx_lt] at hstep
            rw [obsW_eq_of_eq _ (hdir _ hstep)]
      pV_sum_one := fun v obs lat => by
        by_cases hv : v ∈ X₁
        · -- Sum over Dom_lp.Dom ⟨v, hv⟩ via cast equivalence!
          let b : Vlp X₁ := ⟨v, hv⟩
          have hdom_eq : D.Dom v = Dom_lp.Dom b := by simp [D, liftedDom, hv, b]
          let eV : D.Dom v ≃ Dom_lp.Dom b := Equiv.cast hdom_eq
          rw [Fintype.sum_equiv eV _ (fun val_b =>
            ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b (recObs b val_b vals) (recLat b vals) *
              ∏ ω : InWires b,
                depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
                  (vals ω) (recvVal ω.1 obs lat)) (fun val => by
            simp only [dif_pos hv, eV, Equiv.cast_apply]
            apply Finset.sum_congr rfl; intro vals _
            have hpb : projObs (Function.update obs v val) b = cast hdom_eq val := by
              simp [projObs, b, Function.update_self]
            rw [hpb]
            congr 1
            apply Finset.prod_congr rfl; intro ω _
            congr 1
            apply hrecv_local b ω (Function.update obs v val) obs lat lat
            · intro w hdir
              have hdir' : G.dir w v := hdir
              have hwv : w ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hdir'))
              exact Function.update_of_ne hwv val obs
            · intro _ _; rfl)]
          rw [Finset.sum_comm]
          have hinner : ∀ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
              (∑ val_b : Dom_lp.Dom b,
                M_lp.pV b (recObs b val_b vals) (recLat b vals) *
                ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                  (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvVal ω.1 obs lat)) =
              ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvVal ω.1 obs lat) := by
            intro vals
            rw [← Finset.sum_mul]
            have hupd : ∀ val_b : Dom_lp.Dom b,
                recObs b val_b vals = Function.update (recObs b (Classical.arbitrary _) vals) b val_b := by
              intro val_b; funext a
              by_cases hab : a = b
              · subst hab; dsimp only [recObs]; rw [dif_pos rfl, Function.update_self]
              · dsimp only [recObs]; rw [dif_neg hab, Function.update_of_ne hab, dif_neg hab]
            rw [Finset.sum_congr rfl (fun val_b _ => by rw [hupd val_b]), M_lp.pV_sum_one, one_mul]
          simp_rw [hinner]
          rw [← Fintype.prod_sum (fun (ω : InWires b) x =>
            depolKinv (wireVal Dom_lp M_lp.DomU ω.1) (1 - (1 - ε) ^ (R.nodes ω.1).length)
              x (recvVal ω.1 obs lat))]
          apply Finset.prod_eq_one; intro ω _
          have hne1 : 1 - (1 - ε) ^ (R.nodes ω.1).length ≠ 1 := by
            intro h; have hp : (1 - ε) ^ (R.nodes ω.1).length = 0 := by linarith
            exact sub_ne_zero.mpr (ne_of_gt hε1) (eq_zero_of_pow_eq_zero hp)
          exact depolKinv_sum_one hne1 _
        · -- v ∉ X₁: sum over RootSlot × RelaySlot!
          have hdom_eq : D.Dom v = (RootSlot R M_lp.DomU v × RelaySlot R Dom_lp M_lp.DomU v) := by
            simp [D, liftedDom, hv]
          let eW : D.Dom v ≃ RootSlot R M_lp.DomU v × RelaySlot R Dom_lp M_lp.DomU v := Equiv.cast hdom_eq
          rw [Fintype.sum_equiv eW _ (fun rw_val =>
            (∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rw_val.1 p)) *
            (∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rw_val.2 ω)
                (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat)))
            (fun val => by
              simp only [dif_neg hv, eW, Equiv.cast_apply]
              have how : obsW (Function.update obs v val) hv = cast hdom_eq val := by
                simp [obsW, Function.update_self]
              rw [how]
              congr 1
              apply Finset.prod_congr rfl; intro ⟨ω, hw⟩ _
              congr 1
              -- relayPred does NOT depend on obs v (its source/pred is a direct parent of v, hence ≠ v)!
              dsimp only [relayPred]
              split_ifs with hi0
              · have hne : R.nodes ω ≠ [] := List.ne_nil_of_mem hw
                have hhead : (R.nodes ω).head hne = v := by
                  rw [List.head_eq_getElem_zero hne]
                  simpa [hi0] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
                cases ω with
                | inl e =>
                  have hd : G.dir e.1.1.val v := hhead ▸ R.dir_head e hne
                  have hne_v : e.1.1.val ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hd))
                  exact hsrc_local_dir e _ obs lat lat (Function.update_of_ne hne_v val obs)
                | inr ps =>
                  rcases ps with ⟨p, side⟩
                  apply hsrc_local_bi p side _ obs lat lat
                  · intro w₀ hrt
                    have hd : G.dir w₀ v := hhead ▸ R.fork_head p side w₀ hrt hne
                    have hne_v : w₀ ≠ v := fun h => G.acyclic v (Relation.TransGen.single (h ▸ hd))
                    exact Function.update_of_ne hne_v val obs
                  · intro _ _; rfl
              · have hidx_lt : (R.nodes ω).idxOf v < (R.nodes ω).length :=
                  List.idxOf_lt_length_iff.mpr hw
                have hstep : G.dir ((R.nodes ω)[(R.nodes ω).idxOf v - 1]'(by omega))
                    ((R.nodes ω)[(R.nodes ω).idxOf v]'hidx_lt) := by
                  have h1 := R.nodes_step ω ((R.nodes ω).idxOf v - 1) (by omega)
                  simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using h1
                rw [List.getElem_idxOf hidx_lt] at hstep
                have hne_v : (R.nodes ω)[(R.nodes ω).idxOf v - 1]'(by omega) ≠ v := by
                  intro h; rw [h] at hstep; exact G.acyclic v (Relation.TransGen.single hstep)
                rw [obsW_eq_of_eq _ (Function.update_of_ne hne_v val obs)])]
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
          have h1 : (∑ rt : RootSlot R M_lp.DomU v,
              ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}, M_lp.pU p.1 (rt p)) = 1 := by
            rw [← Fintype.prod_sum (fun (p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl v}) x => M_lp.pU p.1 x)]
            exact Finset.prod_eq_one (fun p _ => by convert M_lp.pU_sum_one p.1)
          have h2 : (∑ rl : RelaySlot R Dom_lp M_lp.DomU v,
              ∏ ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω},
                depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rl ω)
                  (relayPred ω.1 ⟨(R.nodes ω.1).idxOf v, List.idxOf_lt_length_iff.mpr ω.2⟩ obs lat)) = 1 := by
            rw [← Fintype.prod_sum (fun (ω : {ω : WireIdx G X₁ Y₁ // v ∈ R.nodes ω}) x =>
              depolK (wireVal Dom_lp M_lp.DomU ω.1) ε x _)]
            exact Finset.prod_eq_one (fun ω _ => depolK_sum_one ε _)
          rw [h1, h2, mul_one] }
  -- Step 3: Shared equivalences for combining ConfSlots + RootSlots into Ulp, and RelaySlots into chains!
  let eLat : (∀ u : U, ConfSlot R M_lp.DomU u) × (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1) ≃
      (∀ p : Ulp G X₁ Y₁, M_lp.DomU p) :=
    { toFun := fun ⟨lat, roots⟩ p =>
        match h : R.biRoot p with
        | Sum.inl w₀ => roots ⟨w₀, R.biRoot_fork_mem p w₀ h⟩ ⟨p, h⟩
        | Sum.inr u => lat u ⟨p, h⟩
      invFun := fun lat_lp => (fun _ p => lat_lp p.1, fun _ p => lat_lp p.1)
      left_inv := fun ⟨lat, roots⟩ => by
        apply Prod.ext
        · funext u p; dsimp only; split
          · next w₀ h => rw [p.2] at h; cases h
          · next u' h => rw [p.2] at h; cases h; rfl
        · funext w p; dsimp only; split
          · next w₀ h => rw [p.2] at h; cases h; rfl
          · next u h => rw [p.2] at h; cases h
      right_inv := fun lat_lp => by
        funext p; dsimp only; split <;> rfl }
  have heLat_inl : ∀ lat roots p w₀ (h : R.biRoot p = Sum.inl w₀),
      eLat (lat, roots) p = roots ⟨w₀, R.biRoot_fork_mem p w₀ h⟩ ⟨p, h⟩ := by
    intro lat roots p w₀ h; dsimp only [eLat, Equiv.coe_fn_mk]; split
    · next w₀' h' => rw [h] at h'; cases h'; rfl
    · next u h' => rw [h] at h'; cases h'
  have heLat_inr : ∀ lat roots p u (h : R.biRoot p = Sum.inr u),
      eLat (lat, roots) p = lat u ⟨p, h⟩ := by
    intro lat roots p u h; dsimp only [eLat, Equiv.coe_fn_mk]; split
    · next w₀ h' => rw [h] at h'; cases h'
    · next u' h' => rw [h] at h'; cases h'; rfl
  have hpU_prod_eq : ∀ (lat : ∀ u : U, ConfSlot R M_lp.DomU u)
      (roots : ∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
      (∏ u : U, M.pU u (lat u)) *
      (∏ w : ↥W₁, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) =
      ∏ p : Ulp G X₁ Y₁, M_lp.pU p (eLat (lat, roots) p) := by
    intro lat roots
    -- Partition Ulp into confounder-rooted (isRight) vs fork-rooted (isLeft)
    let P_conf : Finset (Ulp G X₁ Y₁) := Finset.univ.filter (fun p => (R.biRoot p).isRight)
    let P_fork : Finset (Ulp G X₁ Y₁) := Finset.univ.filter (fun p => (R.biRoot p).isLeft)
    have hP_disj : Disjoint P_conf P_fork := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [P_conf, P_fork, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases h : R.biRoot p <;> simp [h] at h1 h2
    have hP_union : P_conf ∪ P_fork = Finset.univ := by
      ext p; simp only [P_conf, P_fork, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases h : R.biRoot p <;> simp
    rw [← hP_union, Finset.prod_union hP_disj]
    congr 1
    · -- Confounder product via sigma bijection (works even if U is empty!)
      dsimp only [M]
      rw [← Fintype.prod_sigma (fun x : (Σ u : U, {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inr u}) =>
        M_lp.pU x.2.1 (lat x.1 x.2))]
      refine Finset.prod_bij (fun x _ => x.2.1) ?_ ?_ ?_ ?_
      · intro ⟨u, ⟨p, hp⟩⟩ _; simp [P_conf, hp]
      · intro ⟨u₁, ⟨p₁, hp₁⟩⟩ _ ⟨u₂, ⟨p₂, hp₂⟩⟩ _ hpeq
        dsimp only at hpeq
        subst hpeq
        have hu : u₁ = u₂ := Sum.inr.inj (hp₁.symm.trans hp₂)
        subst hu; rfl
      · intro p hp
        simp only [P_conf, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        cases h : R.biRoot p with
        | inl _ => simp [h] at hp
        | inr u => exact ⟨⟨u, ⟨p, h⟩⟩, Finset.mem_univ _, rfl⟩
      · intro ⟨u, ⟨p, hp⟩⟩ _
        rw [heLat_inr lat roots p u hp]
    · -- Fork product via sigma bijection (works even if W₁ is empty!)
      rw [← Fintype.prod_sigma (fun x : (Σ w : ↥W₁, {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}) =>
        M_lp.pU x.2.1 (roots x.1 x.2))]
      refine Finset.prod_bij (fun x _ => x.2.1) ?_ ?_ ?_ ?_
      · intro ⟨w, ⟨p, hp⟩⟩ _; simp [P_fork, hp]
      · intro ⟨w₁, ⟨p₁, hp₁⟩⟩ _ ⟨w₂, ⟨p₂, hp₂⟩⟩ _ hpeq
        dsimp only at hpeq
        subst hpeq
        have hw : w₁ = w₂ := Subtype.ext (Sum.inl.inj (hp₁.symm.trans hp₂))
        subst hw; rfl
      · intro p hp
        simp only [P_fork, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        cases h : R.biRoot p with
        | inl w₀ =>
          exact ⟨⟨⟨w₀, R.biRoot_fork_mem p w₀ h⟩, ⟨p, h⟩⟩, Finset.mem_univ _, rfl⟩
        | inr _ => simp [h] at hp
      · intro ⟨w, ⟨p, hp⟩⟩ _
        rw [heLat_inl lat roots p w.1 hp]
  -- Relay equivalence: (∀ w : ↥W₁, RelaySlot w.1) ≃ (∀ ω : WireIdx, Fin (R.nodes ω).length → wireVal ω)
  let eRelay : (∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1) ≃
      (∀ ω : WireIdx G X₁ Y₁, Fin (R.nodes ω).length → wireVal Dom_lp M_lp.DomU ω) :=
    { toFun := fun rel ω i =>
        rel ⟨(R.nodes ω)[i.val], R.nodes_mem ω _ (List.getElem_mem i.isLt)⟩ ⟨ω, List.getElem_mem i.isLt⟩
      invFun := fun r w ω =>
        r ω.1 ⟨(R.nodes ω.1).idxOf w.1, List.idxOf_lt_length_iff.mpr ω.2⟩
      left_inv := fun rel => by
        funext w ⟨ω, hw⟩
        have hlt := List.idxOf_lt_length_iff.mpr hw
        have hget : (R.nodes ω)[(R.nodes ω).idxOf w.1]'hlt = w.1 := List.getElem_idxOf hlt
        dsimp only
        have hrel_eq : ∀ {w₁ w₂ : ↥W₁} (_hw : w₁ = w₂) (h1 : w₁.1 ∈ R.nodes ω) (h2 : w₂.1 ∈ R.nodes ω),
            rel w₁ ⟨ω, h1⟩ = rel w₂ ⟨ω, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hrel_eq (Subtype.ext hget) _ _
      right_inv := fun r => by
        funext ω i
        dsimp only
        have hidx : (R.nodes ω).idxOf ((R.nodes ω)[i.val]'i.isLt) = i.val :=
          List.Nodup.idxOf_getElem (R.nodes_nodup ω) i.val i.isLt
        congr 1; exact Fin.ext hidx }
  -- InWires equivalence: (∀ b : Vlp X₁, ∀ ω : InWires b, wireVal ω.1) ≃ (∀ ω : WireIdx, wireVal ω)
  let eInWires : (∀ b : Vlp X₁, ∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1) ≃
      (∀ ω : WireIdx G X₁ Y₁, wireVal Dom_lp M_lp.DomU ω) :=
    { toFun := fun f ω => f (wireDst ω) ⟨ω, rfl⟩
      invFun := fun g b ω => g ω.1
      left_inv := fun f => by
        funext b ⟨ω, hdst⟩
        subst hdst; rfl
      right_inv := fun g => by
        funext ω; rfl }
  -- Step 4: Prove M.IsPositive, M.QXY X₁ Y₁ = M_lp.Pobs, and M.Q S = M_lp.Q S_lp!
  refine ⟨M, ?_, ?_, ?_⟩
  · -- (1) M.IsPositive
    intro obs
    unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _
      apply mul_pos
      · apply Finset.prod_pos; intro v _
        dsimp only [M]; split_ifs with hv
        · exact hε_pos_sum ⟨v, hv⟩ (projObs obs ⟨v, hv⟩) (fun ω => recvVal ω.1 obs lat)
        · apply mul_pos
          · exact Finset.prod_pos (fun p _ => hpU_pos p.1 _)
          · exact Finset.prod_pos (fun ω _ => depolK_pos hε0 hε1 _ _)
      · exact Finset.prod_pos (fun u _ => Finset.prod_pos (fun p _ => hpU_pos p.1 _))
    · exact Finset.univ_nonempty
  · -- (2) M.QXY X₁ Y₁ obs = M_lp.Pobs (projObs obs)
    intro obs
    rw [M.QXY_eq_sumOver_anc hDisj obs]
    unfold CausalModel.sumOver CausalModel.Q
    -- Reindex {o // AgreeOn (univ \ W₁) o obs} via (roots, rel)
    let buildObs (roots : ∀ w : ↥W₁, RootSlot R M_lp.DomU w.1)
        (rel : ∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1) : ObsAssign D :=
      fun v =>
        if hvW : v ∈ W₁ then
          cast (by simp [D, liftedDom, hW_notX hvW]) (roots ⟨v, hvW⟩, rel ⟨v, hvW⟩)
        else obs v
    have hbuild_agree : ∀ roots rel, AgreeOn (Finset.univ \ W₁) (buildObs roots rel) obs := by
      intro roots rel v hv
      have hvNotW : v ∉ W₁ := (Finset.mem_sdiff.mp hv).2
      simp [buildObs, hvNotW]
    have hbuild_obsX : ∀ roots rel (x : Vlp X₁), projObs (buildObs roots rel) x = projObs obs x := by
      intro roots rel x
      have hxNotW : x.val ∉ W₁ := fun h => (hW_notX h) x.2
      simp only [projObs, buildObs, dif_neg hxNotW]
    have hbuild_obsW : ∀ roots rel (w : ↥W₁),
        obsW (buildObs roots rel) (hW_notX w.2) = (roots w, rel w) := by
      intro roots rel w
      simp [obsW, buildObs, w.2]
    -- Reindex sum over filtered obs' to sum over (roots, rel)
    have hsum_obs :
        (∑ o ∈ Finset.univ.filter (fun o : ObsAssign D => AgreeOn (Finset.univ \ W₁) o obs),
          ∑ lat : (∀ u : U, M.DomU u), (∏ v ∈ D₁, M.pV v o lat) * (∏ u : U, M.pU u (lat u))) =
        ∑ p : (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1) × (∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1),
          ∑ lat : (∀ u : U, M.DomU u),
            (∏ v ∈ D₁, M.pV v (buildObs p.1 p.2) lat) * (∏ u : U, M.pU u (lat u)) := by
      symm
      refine Finset.sum_bij (fun p _ => buildObs p.1 p.2) ?_ ?_ ?_ ?_
      · intro ⟨roots, rel⟩ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbuild_agree roots rel⟩
      · intro ⟨r₁, l₁⟩ _ ⟨r₂, l₂⟩ _ heq
        have hr : r₁ = r₂ := by
          funext w
          have h1 := congr_arg (fun o => (obsW o (hW_notX w.2)).1) heq
          simpa [hbuild_obsW] using h1
        have hl : l₁ = l₂ := by
          funext w
          have h1 := congr_arg (fun o => (obsW o (hW_notX w.2)).2) heq
          simpa [hbuild_obsW] using h1
        exact Prod.ext hr hl
      · intro o ho
        have hag := (Finset.mem_filter.mp ho).2
        let roots : ∀ w : ↥W₁, RootSlot R M_lp.DomU w.1 := fun w => (obsW o (hW_notX w.2)).1
        let rel : ∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1 := fun w => (obsW o (hW_notX w.2)).2
        refine ⟨(roots, rel), Finset.mem_univ _, ?_⟩
        funext v
        by_cases hvW : v ∈ W₁
        · simp [buildObs, hvW, roots, rel, obsW]
        · simp [buildObs, hvW, hag v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW⟩)]
      · intro _ _; rfl
    rw [hsum_obs, Fintype.sum_prod_type]
    -- Reorder sums to: ∑ lat_lp, ∑ r, ...
    have hD1_split : D₁ = X₁ ∪ W₁ := by
      have hXD : X₁ ⊆ D₁ := G.subset_ancIn (fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩)
      exact (Finset.union_sdiff_of_subset hXD).symm
    have hXW_disj : Disjoint X₁ W₁ := Finset.disjoint_sdiff
    -- Swap sums so (lat, roots) is outer and rel is inner!
    rw [Finset.sum_congr rfl (fun roots _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    rw [show (∑ y : (∀ u : U, M.DomU u), ∑ x : (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
        ∑ rel : (∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1),
          (∏ v ∈ D₁, M.pV v (buildObs x rel) y) * (∏ u : U, M.pU u (y u))) =
        ∑ p : (∀ u : U, M.DomU u) × (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
          ∑ rel : (∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1),
            (∏ v ∈ D₁, M.pV v (buildObs p.2 rel) p.1) * (∏ u : U, M.pU u (p.1 u)) by
      rw [Fintype.sum_prod_type]]
    -- Reindex (lat, roots) via eLat and rel via eRelay!
    let srcLp (ω : WireIdx G X₁ Y₁) (lat_lp : ∀ p : Ulp G X₁ Y₁, M_lp.DomU p) :
        wireVal Dom_lp M_lp.DomU ω :=
      match ω with
      | Sum.inl e => projObs obs e.1.1
      | Sum.inr (p, _) => lat_lp p
    have hsrc_eq : ∀ lat roots rel ω,
        srcVal ω (buildObs roots rel) lat = srcLp ω (eLat (lat, roots)) := by
      intro lat roots rel ω
      cases ω with
      | inl e => dsimp only [srcVal, srcLp]; exact hbuild_obsX roots rel e.1.1
      | inr ps =>
        rcases ps with ⟨p, side⟩
        dsimp only [srcVal, srcLp]
        split
        · next w₀ h =>
          rw [heLat_inl lat roots p w₀ h]
          have hw₀ := R.biRoot_fork_mem p w₀ h
          exact congr_fun (congr_arg Prod.fst (hbuild_obsW roots rel ⟨w₀, hw₀⟩)) ⟨p, h⟩
        · next u h =>
          rw [heLat_inr lat roots p u h]
    have hrecv_eq : ∀ lat roots rel ω,
        recvVal ω (buildObs roots rel) lat =
        if h0 : (R.nodes ω).length = 0 then srcLp ω (eLat (lat, roots))
        else eRelay rel ω ⟨(R.nodes ω).length - 1, by omega⟩ := by
      intro lat roots rel ω
      dsimp only [recvVal]
      split_ifs with h0
      · exact hsrc_eq lat roots rel ω
      · dsimp only [eRelay]
        exact congr_fun (congr_arg Prod.snd (hbuild_obsW roots rel
          ⟨(R.nodes ω)[(R.nodes ω).length - 1]'(by omega),
            R.nodes_mem ω _ (List.getElem_mem (by omega))⟩)) _
    have hpred_eq : ∀ lat roots rel ω (i : Fin (R.nodes ω).length),
        relayPred ω i (buildObs roots rel) lat =
        if hi : i.val = 0 then srcLp ω (eLat (lat, roots))
        else eRelay rel ω ⟨i.val - 1, by omega⟩ := by
      intro lat roots rel ω i
      dsimp only [relayPred]
      split_ifs with hi
      · exact hsrc_eq lat roots rel ω
      · dsimp only [eRelay]
        exact congr_fun (congr_arg Prod.snd (hbuild_obsW roots rel
          ⟨(R.nodes ω)[i.val - 1]'(by omega),
            R.nodes_mem ω _ (List.getElem_mem (by omega))⟩)) _
    -- Product of relay probabilities across W₁ equals product of chain probabilities across WireIdx!
    have hrelay_prod_eq : ∀ lat roots rel,
        (∏ w : ↥W₁, ∏ ω : {ω : WireIdx G X₁ Y₁ // w.1 ∈ R.nodes ω},
          depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rel w ω)
            (relayPred ω.1 ⟨(R.nodes ω.1).idxOf w.1, List.idxOf_lt_length_iff.mpr ω.2⟩
              (buildObs roots rel) lat)) =
        ∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (R.nodes ω).length,
          depolK (wireVal Dom_lp M_lp.DomU ω) ε (eRelay rel ω i)
            (if hi : i.val = 0 then srcLp ω (eLat (lat, roots))
             else eRelay rel ω ⟨i.val - 1, by omega⟩) := by
      intro lat roots rel
      rw [← Fintype.prod_sigma (fun x : (Σ w : ↥W₁, {ω : WireIdx G X₁ Y₁ // w.1 ∈ R.nodes ω}) =>
        depolK (wireVal Dom_lp M_lp.DomU x.2.1) ε (rel x.1 x.2)
          (relayPred x.2.1 ⟨(R.nodes x.2.1).idxOf x.1.1, List.idxOf_lt_length_iff.mpr x.2.2⟩
            (buildObs roots rel) lat)),
        ← Fintype.prod_sigma (fun y : (Σ ω : WireIdx G X₁ Y₁, Fin (R.nodes ω).length) =>
          depolK (wireVal Dom_lp M_lp.DomU y.1) ε (eRelay rel y.1 y.2)
            (if hi : y.2.val = 0 then srcLp y.1 (eLat (lat, roots))
             else eRelay rel y.1 ⟨y.2.val - 1, by omega⟩))]
      refine Finset.prod_bij
        (fun x _ => ⟨x.2.1, ⟨(R.nodes x.2.1).idxOf x.1.1, List.idxOf_lt_length_iff.mpr x.2.2⟩⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro ⟨w₁, ⟨ω₁, hw₁⟩⟩ _ ⟨w₂, ⟨ω₂, hw₂⟩⟩ _ heq
        have hω : ω₁ = ω₂ := congr_arg Sigma.fst heq
        subst hω
        have hi : (R.nodes ω₁).idxOf w₁.1 = (R.nodes ω₁).idxOf w₂.1 := by
          have := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          exact congr_arg Fin.val this
        have hw12 : w₁.1 = w₂.1 := by
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw₁)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw₂)
          rw [← h1, ← h2]; congr 1
        have hw_eq : w₁ = w₂ := Subtype.ext hw12
        subst hw_eq; rfl
      · intro ⟨ω, i⟩ _
        let w : ↥W₁ := ⟨(R.nodes ω)[i.val], R.nodes_mem ω _ (List.getElem_mem i.isLt)⟩
        refine ⟨⟨w, ⟨ω, List.getElem_mem i.isLt⟩⟩, Finset.mem_univ _, ?_⟩
        have hidx : (R.nodes ω).idxOf w.1 = i.val :=
          List.Nodup.idxOf_getElem (R.nodes_nodup ω) i.val i.isLt
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hidx))
      · intro ⟨w, ⟨ω, hw⟩⟩ _
        dsimp only
        rw [hpred_eq lat roots rel ω ⟨(R.nodes ω).idxOf w.1, List.idxOf_lt_length_iff.mpr hw⟩]
        congr 1
        have hlt := List.idxOf_lt_length_iff.mpr hw
        have hget : (R.nodes ω)[(R.nodes ω).idxOf w.1]'hlt = w.1 := List.getElem_idxOf hlt
        dsimp only [eRelay]
        have hrel_eq : ∀ {w₁ w₂ : ↥W₁} (_hw : w₁ = w₂) (h1 : w₁.1 ∈ R.nodes ω) (h2 : w₂.1 ∈ R.nodes ω),
            rel w₁ ⟨ω, h1⟩ = rel w₂ ⟨ω, h2⟩ := by rintro _ _ rfl _ _; rfl
        exact hrel_eq (Subtype.ext hget.symm) _ _
    -- Rewrite the outer sum using eLat and evaluate the inner sum over rel!
    have houter : ∀ (p : (∀ u : U, M.DomU u) × (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1)),
        (∑ rel : (∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1),
          (∏ v ∈ D₁, M.pV v (buildObs p.2 rel) p.1) * (∏ u : U, M.pU u (p.1 u))) =
        (∏ b : Vlp X₁, M_lp.pV b (projObs obs) (eLat p)) *
        (∏ q : Ulp G X₁ Y₁, M_lp.pU q (eLat p q)) := by
      rintro ⟨lat, roots⟩
      let lat_lp := eLat (lat, roots)
      -- Split ∏ v ∈ D₁ into X₁ and W₁, and pull out ∏ q, M_lp.pU q (lat_lp q)!
      have hterm_rel : ∀ rel : (∀ w : ↥W₁, RelaySlot R Dom_lp M_lp.DomU w.1),
          (∏ v ∈ D₁, M.pV v (buildObs roots rel) lat) * (∏ u : U, M.pU u (lat u)) =
          (∏ q : Ulp G X₁ Y₁, M_lp.pU q (lat_lp q)) *
          ((∏ b : Vlp X₁,
            ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b (recObs b (projObs obs b) vals) (recLat b vals) *
              ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcLp ω.1 lat_lp
                 else eRelay rel ω.1 ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
           (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (R.nodes ω).length,
              depolK (wireVal Dom_lp M_lp.DomU ω) ε (eRelay rel ω i)
                (if hi : i.val = 0 then srcLp ω lat_lp
                 else eRelay rel ω ⟨i.val - 1, by omega⟩))) := by
        intro rel
        rw [hD1_split, Finset.prod_union hXW_disj]
        have hX_prod : ∏ v ∈ X₁, M.pV v (buildObs roots rel) lat =
            ∏ b : Vlp X₁,
              ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
                M_lp.pV b (recObs b (projObs obs b) vals) (recLat b vals) *
                ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                  (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω)
                  (if h0 : (R.nodes ω.1).length = 0 then srcLp ω.1 lat_lp
                   else eRelay rel ω.1 ⟨(R.nodes ω.1).length - 1, by omega⟩) := by
          rw [← Finset.prod_attach X₁ (fun v => M.pV v (buildObs roots rel) lat)]
          apply Finset.prod_congr rfl; intro b _
          dsimp only [M]; rw [dif_pos b.2]
          apply Finset.sum_congr rfl; intro vals _
          rw [hbuild_obsX]
          congr 1; apply Finset.prod_congr rfl; intro ω _
          rw [hrecv_eq lat roots rel ω.1]
        have hW_prod : ∏ v ∈ W₁, M.pV v (buildObs roots rel) lat =
            (∏ w : ↥W₁, ∏ q : {q : Ulp G X₁ Y₁ // R.biRoot q = Sum.inl w.1}, M_lp.pU q.1 (roots w q)) *
            (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (R.nodes ω).length,
              depolK (wireVal Dom_lp M_lp.DomU ω) ε (eRelay rel ω i)
                (if hi : i.val = 0 then srcLp ω lat_lp
                 else eRelay rel ω ⟨i.val - 1, by omega⟩)) := by
          rw [← Finset.prod_attach W₁ (fun v => M.pV v (buildObs roots rel) lat)]
          have h1 : ∀ w : ↥W₁, M.pV w.1 (buildObs roots rel) lat =
              (∏ q : {q : Ulp G X₁ Y₁ // R.biRoot q = Sum.inl w.1}, M_lp.pU q.1 (roots w q)) *
              (∏ ω : {ω : WireIdx G X₁ Y₁ // w.1 ∈ R.nodes ω},
                depolK (wireVal Dom_lp M_lp.DomU ω.1) ε (rel w ω)
                  (relayPred ω.1 ⟨(R.nodes ω.1).idxOf w.1, List.idxOf_lt_length_iff.mpr ω.2⟩
                    (buildObs roots rel) lat)) := by
            intro w; dsimp only [M]; rw [dif_neg (hW_notX w.2), hbuild_obsW]
          rw [Finset.prod_congr rfl (fun w _ => h1 w), Finset.prod_mul_distrib]
          congr 1
          exact hrelay_prod_eq lat roots rel
        rw [hX_prod, hW_prod, ← hpU_prod_eq lat roots]; ring
      simp_rw [hterm_rel, ← Finset.mul_sum]
      rw [mul_comm]; congr 1
      -- Reindex rel via eRelay!
      rw [Fintype.sum_equiv eRelay _ (fun r =>
        (∏ b : Vlp X₁,
          ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
            M_lp.pV b (recObs b (projObs obs b) vals) (recLat b vals) *
            ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
              (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω)
              (if h0 : (R.nodes ω.1).length = 0 then srcLp ω.1 lat_lp
               else r ω.1 ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
        (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (R.nodes ω).length,
          depolK (wireVal Dom_lp M_lp.DomU ω) ε (r ω i)
            (if hi : i.val = 0 then srcLp ω lat_lp
             else r ω ⟨i.val - 1, by omega⟩))) (fun _ => rfl)]
      -- Expand ∏ b ∑ vals_b via Fintype.prod_sum and reindex via eInWires!
      have hexpand : ∀ r : (∀ ω : WireIdx G X₁ Y₁, Fin (R.nodes ω).length → wireVal Dom_lp M_lp.DomU ω),
          (∏ b : Vlp X₁,
            ∑ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
              M_lp.pV b (recObs b (projObs obs b) vals) (recLat b vals) *
              ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
                (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω)
                (if h0 : (R.nodes ω.1).length = 0 then srcLp ω.1 lat_lp
                 else r ω.1 ⟨(R.nodes ω.1).length - 1, by omega⟩)) *
          (∏ ω : WireIdx G X₁ Y₁, ∏ i : Fin (R.nodes ω).length,
            depolK (wireVal Dom_lp M_lp.DomU ω) ε (r ω i)
              (if hi : i.val = 0 then srcLp ω lat_lp
               else r ω ⟨i.val - 1, by omega⟩)) =
          ∑ vals : (∀ ω : WireIdx G X₁ Y₁, wireVal Dom_lp M_lp.DomU ω),
            (∏ b : Vlp X₁, M_lp.pV b (recObs b (projObs obs b) (fun ω => vals ω.1))
              (recLat b (fun ω => vals ω.1))) *
            (∏ ω : WireIdx G X₁ Y₁,
              (∏ i : Fin (R.nodes ω).length, depolK (wireVal Dom_lp M_lp.DomU ω) ε (r ω i)
                (if hi : i.val = 0 then srcLp ω lat_lp else r ω ⟨i.val - 1, by omega⟩)) *
              depolKinv (wireVal Dom_lp M_lp.DomU ω) (1 - (1 - ε) ^ (R.nodes ω).length) (vals ω)
                (if h0 : (R.nodes ω).length = 0 then srcLp ω lat_lp
                 else r ω ⟨(R.nodes ω).length - 1, by omega⟩)) := by
        intro r
        rw [Fintype.prod_sum]
        rw [Fintype.sum_equiv eInWires _ (fun vals =>
          (∏ b : Vlp X₁, M_lp.pV b (recObs b (projObs obs b) (fun ω => vals ω.1))
            (recLat b (fun ω => vals ω.1)) *
            ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
              (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω.1)
              (if h0 : (R.nodes ω.1).length = 0 then srcLp ω.1 lat_lp
               else r ω.1 ⟨(R.nodes ω.1).length - 1, by omega⟩))) (fun f => by
            apply Finset.prod_congr rfl; intro b _
            have hf : (fun ω : InWires b => eInWires f ω.1) = f b := by
              funext ⟨ω, hdst⟩; subst hdst; rfl
            congr 1
            · rw [hf]
            · apply Finset.prod_congr rfl; intro ⟨ω, hdst⟩ _; subst hdst; rfl)]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro vals _
        rw [Finset.prod_mul_distrib, mul_assoc]
        congr 1
        -- Combine ∏ b ∏ ω : InWires b with ∏ ω : WireIdx
        have hkinv_comb :
            (∏ b : Vlp X₁, ∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
              (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω.1)
              (if h0 : (R.nodes ω.1).length = 0 then srcLp ω.1 lat_lp
               else r ω.1 ⟨(R.nodes ω.1).length - 1, by omega⟩)) =
            ∏ ω : WireIdx G X₁ Y₁, depolKinv (wireVal Dom_lp M_lp.DomU ω)
              (1 - (1 - ε) ^ (R.nodes ω).length) (vals ω)
              (if h0 : (R.nodes ω).length = 0 then srcLp ω lat_lp
               else r ω ⟨(R.nodes ω).length - 1, by omega⟩) := by
          rw [← Fintype.prod_sigma (fun x : (Σ b : Vlp X₁, InWires b) =>
            depolKinv (wireVal Dom_lp M_lp.DomU x.2.1)
              (1 - (1 - ε) ^ (R.nodes x.2.1).length) (vals x.2.1)
              (if h0 : (R.nodes x.2.1).length = 0 then srcLp x.2.1 lat_lp
               else r x.2.1 ⟨(R.nodes x.2.1).length - 1, by omega⟩))]
          refine Finset.prod_bij (fun x _ => x.2.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro ⟨b₁, ⟨ω₁, h1⟩⟩ _ ⟨b₂, ⟨ω₂, h2⟩⟩ _ heq
            dsimp only at heq; subst heq; subst h1; subst h2; rfl
          · intro ω _
            exact ⟨⟨wireDst ω, ⟨ω, rfl⟩⟩, Finset.mem_univ _, rfl⟩
        rw [hkinv_comb, mul_comm, ← Finset.prod_mul_distrib]
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      -- For each fixed vals, sum over r factors across ω and cancels by depolK_chain_Kinv_cancel!
      have hvals_term : ∀ vals : (∀ ω : WireIdx G X₁ Y₁, wireVal Dom_lp M_lp.DomU ω),
          (∑ r : (∀ ω : WireIdx G X₁ Y₁, Fin (R.nodes ω).length → wireVal Dom_lp M_lp.DomU ω),
            (∏ b : Vlp X₁, M_lp.pV b (recObs b (projObs obs b) (fun ω => vals ω.1))
              (recLat b (fun ω => vals ω.1))) *
            (∏ ω : WireIdx G X₁ Y₁,
              (∏ i : Fin (R.nodes ω).length, depolK (wireVal Dom_lp M_lp.DomU ω) ε (r ω i)
                (if hi : i.val = 0 then srcLp ω lat_lp else r ω ⟨i.val - 1, by omega⟩)) *
              depolKinv (wireVal Dom_lp M_lp.DomU ω) (1 - (1 - ε) ^ (R.nodes ω).length) (vals ω)
                (if h0 : (R.nodes ω).length = 0 then srcLp ω lat_lp
                 else r ω ⟨(R.nodes ω).length - 1, by omega⟩))) =
          (∏ b : Vlp X₁, M_lp.pV b (recObs b (projObs obs b) (fun ω => vals ω.1))
            (recLat b (fun ω => vals ω.1))) *
          ∏ ω : WireIdx G X₁ Y₁, (if vals ω = srcLp ω lat_lp then (1 : ℝ) else 0) := by
        intro vals
        rw [← Finset.mul_sum]
        congr 1
        rw [← Fintype.prod_sum (fun (ω : WireIdx G X₁ Y₁)
          (r_ω : Fin (R.nodes ω).length → wireVal Dom_lp M_lp.DomU ω) =>
          (∏ i : Fin (R.nodes ω).length, depolK (wireVal Dom_lp M_lp.DomU ω) ε (r_ω i)
            (if hi : i.val = 0 then srcLp ω lat_lp else r_ω ⟨i.val - 1, by omega⟩)) *
          depolKinv (wireVal Dom_lp M_lp.DomU ω) (1 - (1 - ε) ^ (R.nodes ω).length) (vals ω)
            (if h0 : (R.nodes ω).length = 0 then srcLp ω lat_lp
             else r_ω ⟨(R.nodes ω).length - 1, by omega⟩))]
        apply Finset.prod_congr rfl; intro ω _
        exact depolK_chain_Kinv_cancel (ne_of_lt hε1) (R.nodes ω).length (srcLp ω lat_lp) (vals ω)
      simp_rw [hvals_term]
      rw [Finset.sum_eq_single (fun ω => srcLp ω lat_lp)]
      · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
        apply Finset.prod_congr rfl; intro b _
        apply M_lp.pV_local b _ _ _ _
        · dsimp only [recObs]; rw [dif_pos rfl]
        · intro a hdir
          have hdir' : G_lp.dir a b := hdir
          have hab : a ≠ b := fun h => G_lp.acyclic b (Relation.TransGen.single (h ▸ hdir'))
          dsimp only [recObs]
          rw [dif_neg hab, dif_pos hdir']
        · intro q hq
          rcases hq with h1 | h2
          · have hq1 : q.1.1 = b := h1
            dsimp only [recLat]
            rw [dif_pos hq1]
          · have hq2 : q.1.2 = b := h2
            have hne : q.1.1 ≠ b := fun h => G_lp.uChild_ne q (h.trans hq2.symm)
            dsimp only [recLat]
            rw [dif_neg hne, dif_pos hq2]
      · intro vals _ hne
        have hex : ∃ ω, vals ω ≠ srcLp ω lat_lp := by
          by_contra hall; push_neg at hall; exact hne (funext hall)
        rcases hex with ⟨ω, hω⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ ω) (if_neg hω), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [houter]
    rw [Fintype.sum_equiv eLat _ (fun lat_lp =>
      (∏ b : Vlp X₁, M_lp.pV b (projObs obs) lat_lp) *
      (∏ q : Ulp G X₁ Y₁, M_lp.pU q (lat_lp q))) (fun _ => rfl)]
    unfold CausalModel.Pobs CausalModel.Q
    convert rfl
  · -- (3) M.Q S obs = M_lp.Q (S.subtype (· ∈ X₁)) (projObs obs)
    intro obs
    -- Because paOut G S ⊆ X₁ ∪ Y₁, every wire entering S has 0 relay nodes and cannot be fork-rooted!
    have hW1_not_pa_S : ∀ w ∈ W₁, ∀ s ∈ S, ¬ G.dir w s := by
      intro w hw s hs hdir
      have hwNotX : w ∉ X₁ := hW_notX hw
      have hwNotS : w ∉ S := fun h => hwNotX (hSX h)
      have hwNotY : w ∉ Y₁ := (Finset.mem_sdiff.mp (G.ancIn_subset (Finset.univ \ Y₁) X₁
        (Finset.mem_sdiff.mp hw).1)).2
      have hpa_w : w ∈ paOut G S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwNotS, s, hs, hdir⟩
      exact (Finset.mem_union.mp (hpa hpa_w)).elim hwNotX hwNotY
    have hwire_S_nil : ∀ (ω : WireIdx G X₁ Y₁), (wireDst ω).val ∈ S → R.nodes ω = [] := by
      intro ω hdstS
      by_contra hne
      have hlast_mem : (R.nodes ω).getLast hne ∈ W₁ := R.nodes_mem ω _ (List.getLast_mem hne)
      exact hW1_not_pa_S _ hlast_mem _ hdstS (R.nodes_last ω hne)
    have hbi_S_conf : ∀ (p : Ulp G X₁ Y₁) (side : Bool),
        (wireDst (Sum.inr (p, side))).val ∈ S → ∃ u : U, R.biRoot p = Sum.inr u := by
      intro p side hdstS
      cases h : R.biRoot p with
      | inl w₀ =>
        have hnil := hwire_S_nil (Sum.inr (p, side)) hdstS
        exact absurd (R.fork_nil p side w₀ h hnil) (hW1_not_pa_S w₀ (R.biRoot_fork_mem p w₀ h) _ hdstS)
      | inr u => exact ⟨u, rfl⟩
    -- For every s ∈ S and any (lat, roots), M.pV s obs lat = M_lp.pV ⟨s, hSX hs⟩ (projObs obs) (eLat (lat, roots))!
    have hpV_S_eq : ∀ (b : Vlp X₁) (hbS : b.val ∈ S)
        (lat : ∀ u : U, M.DomU u) (roots : ∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
        M.pV b.val obs lat = M_lp.pV b (projObs obs) (eLat (lat, roots)) := by
      rintro ⟨v, hv⟩ hbS lat roots
      dsimp only [M]; rw [dif_pos hv]
      set b : Vlp X₁ := ⟨v, hv⟩
      have hlen0 : ∀ ω : InWires b, (R.nodes ω.1).length = 0 := fun ω =>
        List.length_eq_zero_iff.mpr (hwire_S_nil ω.1 (ω.2.symm ▸ hbS))
      have hterm : ∀ vals : (∀ ω : InWires b, wireVal Dom_lp M_lp.DomU ω.1),
          (∏ ω : InWires b, depolKinv (wireVal Dom_lp M_lp.DomU ω.1)
            (1 - (1 - ε) ^ (R.nodes ω.1).length) (vals ω) (recvVal ω.1 obs lat)) =
          ∏ ω : InWires b, (if vals ω = recvVal ω.1 obs lat then (1 : ℝ) else 0) := by
        intro vals; apply Finset.prod_congr rfl; intro ω _
        rw [hlen0 ω, pow_zero, sub_self, depolKinv_zero]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (fun ω : InWires b => recvVal ω.1 obs lat)]
      · simp only [↓reduceIte, Finset.prod_const_one, mul_one]
        apply M_lp.pV_local b _ _ _ _
        · dsimp only [recObs]; rw [dif_pos rfl]
        · intro a hdir
          have hdir' : G_lp.dir a b := hdir
          have hab : a ≠ b := fun h => G_lp.acyclic b (Relation.TransGen.single (h ▸ hdir'))
          have hnil : (R.nodes (Sum.inl ⟨(a, b), hdir'⟩)).length = 0 := hlen0 ⟨Sum.inl ⟨(a, b), hdir'⟩, rfl⟩
          dsimp only [recObs]
          rw [dif_neg hab, dif_pos hdir']
          dsimp only [recvVal]
          rw [dif_pos hnil]
        · intro q hq
          rcases hq with h1 | h2
          · have hq1 : q.1.1 = b := h1
            have hnil : (R.nodes (Sum.inr (q, false))).length = 0 := hlen0 ⟨Sum.inr (q, false), hq1⟩
            rcases hbi_S_conf q false (by change q.1.1.val ∈ S; rw [hq1]; exact hbS) with ⟨u, hu⟩
            dsimp only [recLat]
            rw [dif_pos hq1]
            dsimp only [recvVal]
            rw [dif_pos hnil]
            dsimp only [srcVal]
            rw [heLat_inr lat roots q u hu]
            split <;> (rename_i h; rw [hu] at h; cases h; try rfl)
          · have hq2 : q.1.2 = b := h2
            have hne : q.1.1 ≠ b := fun h => G_lp.uChild_ne q (h.trans hq2.symm)
            have hnil : (R.nodes (Sum.inr (q, true))).length = 0 := hlen0 ⟨Sum.inr (q, true), hq2⟩
            rcases hbi_S_conf q true (by change q.1.2.val ∈ S; rw [hq2]; exact hbS) with ⟨u, hu⟩
            dsimp only [recLat]
            rw [dif_neg hne, dif_pos hq2]
            dsimp only [recvVal]
            rw [dif_pos hnil]
            dsimp only [srcVal]
            rw [heLat_inr lat roots q u hu]
            split <;> (rename_i h; rw [hu] at h; cases h; try rfl)
      · intro vals _ hne
        have hex : ∃ ω, vals ω ≠ recvVal ω.1 obs lat := by
          by_contra hall; push_neg at hall; exact hne (funext hall)
        rcases hex with ⟨ω, hω⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ ω) (if_neg hω), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Multiply M.Q S obs by 1 = ∑ roots, ∏ w, ∏ p, M_lp.pU p.1 (roots w p) and reindex via eLat!
    have hroots_one : (∑ roots : (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
        ∏ w : ↥W₁, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p)) = 1 := by
      rw [← Fintype.prod_sum (fun (w : ↥W₁) (rt : RootSlot R M_lp.DomU w.1) =>
        ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (rt p))]
      apply Finset.prod_eq_one; intro w _
      rw [← Fintype.prod_sum (fun (p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}) x => M_lp.pU p.1 x)]
      exact Finset.prod_eq_one (fun p _ => by convert M_lp.pU_sum_one p.1)
    unfold CausalModel.Q
    rw [← mul_one (∑ lat : (∀ u : U, M.DomU u), _), ← hroots_one, Finset.sum_mul_sum]
    rw [show (∑ lat : (∀ u : U, M.DomU u), ∑ roots : (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
          ((∏ v ∈ S, M.pV v obs lat) * (∏ u : U, M.pU u (lat u))) *
          (∏ w : ↥W₁, ∏ p : {p : Ulp G X₁ Y₁ // R.biRoot p = Sum.inl w.1}, M_lp.pU p.1 (roots w p))) =
        ∑ p : (∀ u : U, M.DomU u) × (∀ w : ↥W₁, RootSlot R M_lp.DomU w.1),
          ((∏ v ∈ S, M.pV v obs p.1) * (∏ u : U, M.pU u (p.1 u))) *
          (∏ w : ↥W₁, ∏ q : {q : Ulp G X₁ Y₁ // R.biRoot q = Sum.inl w.1}, M_lp.pU q.1 (p.2 w q)) by
      rw [Fintype.sum_prod_type]]
    rw [Fintype.sum_equiv eLat _ (fun lat_lp =>
      (∏ b ∈ S.subtype (· ∈ X₁), M_lp.pV b (projObs obs) lat_lp) *
      (∏ q : Ulp G X₁ Y₁, M_lp.pU q (lat_lp q))) (fun ⟨lat, roots⟩ => by
        have hS_prod : ∏ s ∈ S, M.pV s obs lat =
            ∏ b ∈ S.subtype (· ∈ X₁), M_lp.pV b (projObs obs) (eLat (lat, roots)) := by
          symm
          refine Finset.prod_bij (fun b _ => b.val)
            (fun b hb => Finset.mem_subtype.mp hb)
            (fun b₁ _ b₂ _ h => Subtype.ext h)
            (fun s hs => ⟨⟨s, hSX hs⟩, Finset.mem_subtype.mpr hs, rfl⟩)
            (fun b hb => (hpV_S_eq b (Finset.mem_subtype.mp hb) lat roots).symm)
        rw [hS_prod, ← hpU_prod_eq lat roots]; ring)]
    convert rfl

end NoisyChannelLifting

/-! ### Part 6: Completeness & Full Characterization Theorem (Single-Input Case 4) -/

section Completeness

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Completeness of Single-Input Latent-Projected `ID_Single` (Case 4)**:
    For any single c-component `S` and disjoint `X₁, Y₁`, if `Q[S]` is p-g-identifiable from
    the single partial-scope input `{(X₁, Y₁)}` on unrestricted finite domains, then:
    1. `S ⊆ X₁`
    2. `paOut G S ⊆ X₁ ∪ Y₁`
    3. `ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true` (equivalently `QIdentifiable`)! -/
theorem LatProj_ID_Single_complete {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hS : G.IsSingleCComp S) (hDisj : Disjoint X₁ Y₁)
    (hid : PGIdentifiable G {(X₁, Y₁)} S (Finset.univ \ S)) :
    S ⊆ X₁ ∧ paOut G S ⊆ X₁ ∪ Y₁ ∧
    ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true := by
  -- Step 1: Parent-visibility necessity gives S ⊆ X₁ and paOut G S ⊆ X₁ ∪ Y₁!
  have hcov : S ⊆ X₁ ∧ paOut G S ⊆ X₁ ∪ Y₁ := by
    by_contra hnot
    exact not_QPGIdentifiable_of_no_parent_covering hS
      (fun p hp => by rw [Finset.mem_singleton.mp hp]; exact hnot) hid
  rcases hcov with ⟨hSX, hpa⟩
  refine ⟨hSX, hpa, ?_⟩
  -- Step 2: Contrapositive via c-forest + Walsh-Hadamard strictly positive pair + noisy-channel lifting!
  by_contra hne
  have hfalse : ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = false :=
    Bool.eq_false_iff.mpr hne
  have hS_lp := isSingleCComp_latProj (Y₁ := Y₁) hS hSX
  have hcf : (latProjGraph G X₁ Y₁).HasCForestWitness (S.subtype (· ∈ X₁)) Finset.univ :=
    exists_cforest_of_ID_Single_In_false (Finset.subset_univ _) hS_lp hfalse
  rcases exists_strictPos_counterexample_of_cforest hS_lp hcf with
    ⟨M₁_lp, M₂_lp, hDomU₁, hDomU₂, hpU₁, hpU₂, hpV₁, hpV₂, hPobs_eq, ⟨obs_lp, hQ_ne⟩⟩
  let R : RouteData G X₁ Y₁ := mkRouteData G X₁ Y₁
  let DomU_shared : Ulp G X₁ Y₁ → Type := fun _ => Bool × Bool
  rcases lift_strictPos_latProj_model hDisj hSX hpa R (binObsDom (Vlp X₁)) DomU_shared
      M₁_lp hDomU₁ hpU₁ hpV₁ with ⟨M₁, hpos₁, hQXY₁, hQ₁⟩
  rcases lift_strictPos_latProj_model hDisj hSX hpa R (binObsDom (Vlp X₁)) DomU_shared
      M₂_lp hDomU₂ hpU₂ hpV₂ with ⟨M₂, hpos₂, hQXY₂, hQ₂⟩
  have hagree : ∀ p ∈ ({(X₁, Y₁)} : Finset (Finset V × Finset V)),
      ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs := by
    intro p hp obs
    rw [Finset.mem_singleton.mp hp, hQXY₁ obs, hQXY₂ obs, hPobs_eq]
  let obs : ObsAssign (liftedDom R (binObsDom (Vlp X₁)) DomU_shared) := extendObs obs_lp
  have hdiff := hid (liftedDom R (binObsDom (Vlp X₁)) DomU_shared) M₁ M₂ hpos₁ hpos₂ hagree obs
  rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl, hQ₁ obs, hQ₂ obs, projObs_extendObs] at hdiff
  exact hQ_ne hdiff

/-- **Headline Characterization Theorem (Single-Input Case 4 — Algorithmic Form)**:
    For any semi-Markovian graph `G`, single c-component `S`, and disjoint `X₁, Y₁`,
    `Q[S]` is p-g-identifiable from `{(X₁, Y₁)}` on unrestricted finite domains **if and only if**
    `S ⊆ X₁`, `paOut G S ⊆ X₁ ∪ Y₁`, and `ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true`! -/
theorem PGIdentifiable_single_iff_latProj_ID {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hS : G.IsSingleCComp S) (hDisj : Disjoint X₁ Y₁) :
    PGIdentifiable G {(X₁, Y₁)} S (Finset.univ \ S) ↔
    S ⊆ X₁ ∧ paOut G S ⊆ X₁ ∪ Y₁ ∧
    ID_Single (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) = true :=
  ⟨LatProj_ID_Single_complete hS hDisj,
   fun ⟨hSX, hpa, hid⟩ => LatProj_ID_Single_sound hS hDisj hSX hpa hid⟩

/-- **Headline Characterization Theorem (Single-Input Case 4 — Semantic `QIdentifiable` Form)**:
    `PGIdentifiable G {(X₁, Y₁)} S (Finset.univ \ S)` holds **if and only if**
    `S ⊆ X₁`, `paOut G S ⊆ X₁ ∪ Y₁`, and `QIdentifiable (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁))`! -/
theorem PGIdentifiable_single_iff_latProj_QIdentifiable {G : SemiMarkovianGraph V U}
    {X₁ Y₁ S : Finset V} (hS : G.IsSingleCComp S) (hDisj : Disjoint X₁ Y₁) :
    PGIdentifiable G {(X₁, Y₁)} S (Finset.univ \ S) ↔
    S ⊆ X₁ ∧ paOut G S ⊆ X₁ ∪ Y₁ ∧
    QIdentifiable (latProjGraph G X₁ Y₁) (S.subtype (· ∈ X₁)) := by
  rw [PGIdentifiable_single_iff_latProj_ID hS hDisj]
  constructor <;> rintro ⟨hSX, hpa, h⟩
  · exact ⟨hSX, hpa, (QIdentifiable_latProj_iff_ID_Single hS hSX).mpr h⟩
  · exact ⟨hSX, hpa, (QIdentifiable_latProj_iff_ID_Single hS hSX).mp h⟩

end Completeness

end SingleInputLatProj
end Causality

