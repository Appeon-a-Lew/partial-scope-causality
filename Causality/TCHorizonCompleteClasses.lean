import Causality.TCAncestralInputs
import Causality.TCDiamondK4Complete

/-!
# Unbounded-Size Arbitrary-Topology ADMG Completeness of `horizonCalculus` & Unified `masterPGCalculus`
(`TCHorizonCompleteClasses`)

This module packages the library's general semi-Markovian ADMG completeness theorems
(`TCAncestralInputs`, `TCCompleteness`, `MultiInputSingleCComp`, `PGIDHorizon`) together with
the `Primrec` horizon checker (`TCHorizonComputable.horizonCalculus`) and the diamond completeness
results (`TCDiamondCompleteClasses`, `TCDiamondK4Complete`) into genuine Mathlib-computable
`CompleteOn` and unconditional `Δ₁⁰` decidability theorems on `PGCode`.

## Headline Results (zero `sorry`, zero `native_decide`, standard axioms only)
1. **Semantic Completeness of `PGID_Horizon` on TWO unbounded-size arbitrary-topology ADMG classes:**
   - `PGID_Horizon_complete_ancestralInputs`: for EVERY semi-Markovian ADMG `G`, EVERY finite
     family `𝒟` of disjoint ancestral partial-scope inputs (subsuming all classical `GID`
     full-scope problems), and EVERY disjoint query `(X, Y)`,
     `PGIdentifiable G 𝒟 X Y ↔ PGID_Horizon G 𝒟 X Y = true`.
   - `PGID_Horizon_complete_ancestralTarget`: for EVERY semi-Markovian ADMG `G`, EVERY finite
     family `𝒟` of **arbitrary (non-ancestral)** disjoint partial-scope inputs, and EVERY disjoint
     ancestral target `(X, Y)` (`G.ancIn (V \ Y) X = X`, subsuming all single- and
     multi-c-component `Q[S]` targets),
     `PGIdentifiable G 𝒟 X Y ↔ PGID_Horizon G 𝒟 X Y = true`.
2. **Code-level `Primrec` recognizers, `CompleteOn`, and unconditional `Δ₁⁰` decidability:**
   - `IsAncestralInputsCode`, `IsAncestralTargetCode`, `IsHorizonCompleteCode` (`Primrec` /
     `ComputablePred`);
   - `horizonCalculus_completeOn_ancestralInputs`, `horizonCalculus_completeOn_ancestralTarget`,
     `horizonCalculus_completeOn_ancestralInOrTarget`;
   - `horizonCompleteClass_isDelta01 : IsDelta01 (fun c => IsHorizonCompleteCode c ∧ PGIdentifiableCode c)`
     (unconditional, no `TSOracle`).
3. **Unified `masterPGCalculus : SoundRECalculus`** (`horizonCalculus` + `diamondFullCalculus`):
   - Simultaneously complete (`CompleteOn masterPGCalculus`) on the union `IsMasterCompleteCode` of:
     * all ancestral-input / classical `GID` ADMGs (`IsAncestralInputsCode`, arbitrary size/topology),
     * all ancestral-target / c-factor ADMGs with arbitrary non-ancestral inputs (`IsAncestralTargetCode`),
     * all unbounded-arity certificate-covered diamonds (`IsDiamondCovCode`, all `k ≥ 1`), and
     * all arbitrary `k ≤ 4` diamonds (`IsDiamondLe4Code`);
   - `masterComplete_isDelta01 : IsDelta01 (fun c => IsMasterCompleteCode c ∧ PGIdentifiableCode c)`
     (unconditional, no `TSOracle`).
-/

set_option autoImplicit false

namespace Causality
namespace TCHorizonCompleteClasses

open CausalModel GeneralizedQ PartialScope SingleInputLatProj MultiInputSingleCComp
open PGIDHorizon TCCompleteness TCAncestralInputs TCInfiniteHierarchy TCHorizonComputable
open TCComputabilityRestored TCDichotomyAndLinearGenInv TCDiamondCodeCalculus
open TCDiamondCompleteClasses TCDiamondK4Complete

/-! ## 1. Semantic Completeness of `PGID_Horizon` on Ancestral Inputs and Ancestral Targets -/

section SemanticCompleteness

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-- **Completeness of `PGID_Horizon` for ancestral inputs** (subsumes all classical `GID`
full-scope identifiability problems on arbitrary semi-Markovian ADMGs). -/
theorem PGID_Horizon_complete_ancestralInputs {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hXY : Disjoint X Y) (hanc : AncestralInputs G 𝒟) :
    PGIdentifiable G 𝒟 X Y ↔ PGID_Horizon G 𝒟 X Y = true := by
  constructor
  · intro hid
    have hgid : GID G (𝒟.image Prod.fst) Y X = true :=
      (PGIdentifiable_iff_GID_of_ancestral_inputs hXY.symm hanc).mp hid
    exact PGID_Horizon_subsumes_GID hXY hanc hgid
  · exact PGID_Horizon_sound hXY

/-! ### Helper lemmas connecting `GoodInput` to `LatProj_ID_Factor` -/

private lemma ancIn_mono_T (G : SemiMarkovianGraph V U) {T₁ T₂ S : Finset V} (hT : T₁ ⊆ T₂) :
    G.ancIn T₁ S ⊆ G.ancIn T₂ S := by
  intro v hv
  obtain ⟨s, hs, _, hpath⟩ := G.mem_ancIn_iff.mp hv
  exact G.mem_ancIn_iff.mpr ⟨s, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hs).1, hT (Finset.mem_inter.mp hs).2⟩,
    hT (G.ancIn_subset T₁ S hv),
    Relation.ReflTransGen.mono (fun _ _ hp => ⟨hT hp.1, hT hp.2.1, hp.2.2⟩) _ _ hpath⟩

private lemma ccompOfSet_mono_T (G : SemiMarkovianGraph V U) {T₁ T₂ S : Finset V} (hT : T₁ ⊆ T₂) :
    G.ccompOfSet T₁ S ⊆ G.ccompOfSet T₂ S := by
  intro v hv
  obtain ⟨s, hs, hpath⟩ := G.mem_ccompOfSet_iff.mp hv
  refine G.mem_ccompOfSet_iff.mpr ⟨s,
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hs).1, hT (Finset.mem_inter.mp hs).2⟩,
    Relation.ReflTransGen.mono (fun _ _ hp => ⟨hT hp.1, hT hp.2.1, hp.2.2⟩) _ _ hpath⟩

private lemma idStep_mono_T (G : SemiMarkovianGraph V U) (S : Finset V) {T₁ T₂ : Finset V}
    (hT : T₁ ⊆ T₂) : idStep G S T₁ ⊆ idStep G S T₂ :=
  ccompOfSet_mono_T G (ancIn_mono_T G hT)

private lemma idStep_iterate_mono_T (G : SemiMarkovianGraph V U) (S : Finset V) (k : ℕ)
    {T₁ T₂ : Finset V} (hT : T₁ ⊆ T₂) :
    (idStep G S)^[k] T₁ ⊆ (idStep G S)^[k] T₂ := by
  induction k with
  | zero => exact hT
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact idStep_mono_T G S ih

private lemma reachVia_sdiff_of_dirIn {G : SemiMarkovianGraph V U} {P A : Finset V}
    (_hAP : A ⊆ P) {x y : V} (hxA : x ∈ A) (hyA : y ∈ A)
    (hpath : Relation.ReflTransGen (G.dirIn P) x y) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ PGIDHorizon.latProjDir G (P \ A) u v) x y := by
  -- Induction on the directed path in `P`: decompose at every visit to `A`
  have haux : ∀ z, Relation.ReflTransGen (G.dirIn P) z y →
      (z ∈ A → Relation.ReflTransGen
        (fun u v => u ∈ A ∧ v ∈ A ∧ PGIDHorizon.latProjDir G (P \ A) u v) z y) ∧
      (z ∉ A → ∃ w ∈ A, PartialScope.reachVia G (P \ A) z w ∧
        Relation.ReflTransGen
          (fun u v => u ∈ A ∧ v ∈ A ∧ PGIDHorizon.latProjDir G (P \ A) u v) w y) := by
    intro z hp
    refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
    · exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd hyA h⟩
    · intro a b hab _ ih
      constructor
      · intro haA
        by_cases hbA : b ∈ A
        · have hdir : PGIDHorizon.latProjDir G (P \ A) a b :=
            ⟨fun h => G.acyclic a (Relation.TransGen.single (h ▸ hab.2.2)), b, hab.2.2,
              Relation.ReflTransGen.refl⟩
          exact Relation.ReflTransGen.head ⟨haA, hbA, hdir⟩ (ih.1 hbA)
        · obtain ⟨w, hwA, hbw, hwy⟩ := ih.2 hbA
          have hdir : PGIDHorizon.latProjDir G (P \ A) a w :=
            ⟨fun h => by
              subst h
              exact G.acyclic a (Relation.TransGen.head' hab.2.2
                (Relation.ReflTransGen.mono (fun _ _ hp => hp.2) b a hbw)),
             b, hab.2.2, hbw⟩
          exact Relation.ReflTransGen.head ⟨haA, hwA, hdir⟩ hwy
      · intro haNotA
        have haW : a ∈ P \ A := Finset.mem_sdiff.mpr ⟨hab.1, haNotA⟩
        by_cases hbA : b ∈ A
        · exact ⟨b, hbA, Relation.ReflTransGen.single ⟨haW, hab.2.2⟩, ih.1 hbA⟩
        · obtain ⟨w, hwA, hbw, hwy⟩ := ih.2 hbA
          exact ⟨w, hwA, Relation.ReflTransGen.head ⟨haW, hab.2.2⟩ hbw, hwy⟩
  exact (haux x hpath).1 hxA

private lemma finset_iterate_stabilizes {α : Type} [Fintype α] [DecidableEq α]
    (f : Finset α → Finset α) (h_inc : ∀ A, A ⊆ f A) (A₀ : Finset α) :
    f (f^[Fintype.card α] A₀) = f^[Fintype.card α] A₀ := by
  suffices h : ∃ k ≤ Fintype.card α, f (f^[k] A₀) = f^[k] A₀ by
    rcases h with ⟨k, hk, hfix⟩
    have hiter : ∀ m, f^[k + m] A₀ = f^[k] A₀ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
    have hcard : Fintype.card α = k + (Fintype.card α - k) := (Nat.add_sub_cancel' hk).symm
    rw [hcard, hiter, hfix]
  by_contra hno
  push Not at hno
  have hstrict : ∀ k ≤ Fintype.card α, (f^[k] A₀).card < (f^[k + 1] A₀).card := by
    intro k hk
    have hsub : f^[k] A₀ ⊆ f^[k + 1] A₀ := by
      rw [Function.iterate_succ_apply']; exact h_inc _
    have hne : f^[k] A₀ ≠ f^[k + 1] A₀ := by
      rw [Function.iterate_succ_apply']; exact Ne.symm (hno k hk)
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hge : ∀ k ≤ Fintype.card α + 1, k ≤ (f^[k] A₀).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk1 := ih (by omega)
      have hk2 := hstrict k (by omega)
      omega
  have hbig := hge (Fintype.card α + 1) le_rfl
  have hle := Finset.card_le_univ (f^[Fintype.card α + 1] A₀)
  omega

private lemma mem_latProjAncIn_of_path {G : SemiMarkovianGraph V U} {W A S : Finset V}
    {x y : V} (hy : y ∈ latProjAncIn G W A S)
    (hpath : Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ PGIDHorizon.latProjDir G W u v) x y) :
    x ∈ latProjAncIn G W A S := by
  have hfix : latProjAncStep G W A (latProjAncIn G W A S) = latProjAncIn G W A S :=
    finset_iterate_stabilizes (latProjAncStep G W A) (fun _ => Finset.subset_union_left) (S ∩ A)
  refine Relation.ReflTransGen.head_induction_on hpath hy ?_
  intro u v huv _ hv
  rw [← hfix]
  simp only [PGIDHorizon.latProjAncStep, Finset.mem_union, Finset.mem_filter]
  exact Or.inr ⟨huv.1, v, hv, (PGIDHorizon.latProjDirB_eq_true_iff G W u v).mpr huv.2.2⟩

private lemma latProjAncIn_subset_lp (G : SemiMarkovianGraph V U) {X₁ Y₁ A S : Finset V}
    {W : Finset V} (hAX : A ⊆ X₁) (_hSX : S ⊆ X₁)
    (hW : W ⊆ G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) :
    latProjAncIn G W A S ⊆
      ((latProjGraph G X₁ Y₁).ancIn (A.subtype (· ∈ X₁)) (S.subtype (· ∈ X₁))).image Subtype.val := by
  set Glp := latProjGraph G X₁ Y₁
  set A_lp := A.subtype (· ∈ X₁)
  set S_lp := S.subtype (· ∈ X₁)
  set T := (Glp.ancIn A_lp S_lp).image Subtype.val
  have hbase : S ∩ A ⊆ T := by
    intro v hv
    obtain ⟨hvS, hvA⟩ := Finset.mem_inter.mp hv
    have hvX : v ∈ X₁ := hAX hvA
    refine Finset.mem_image.mpr ⟨⟨v, hvX⟩, ?_, rfl⟩
    exact Glp.mem_ancIn_iff.mpr ⟨⟨v, hvX⟩,
      Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr hvS, Finset.mem_subtype.mpr hvA⟩,
      Finset.mem_subtype.mpr hvA, Relation.ReflTransGen.refl⟩
  have hstep : ∀ B : Finset V, B ⊆ T → latProjAncStep G W A B ⊆ T := by
    intro B hBT x hx
    simp only [latProjAncStep, Finset.mem_union, Finset.mem_filter] at hx
    rcases hx with hxB | ⟨hxA, y, hyB, hdirB⟩
    · exact hBT hxB
    · have hyT : y ∈ T := hBT hyB
      obtain ⟨⟨y', hy'X⟩, hy'Anc, rfl⟩ := Finset.mem_image.mp hyT
      have hdir : PGIDHorizon.latProjDir G W x y' := (latProjDirB_eq_true_iff G W x y').mp hdirB
      have hdir1 : SingleInputLatProj.latProjDir G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) x y' := by
        obtain ⟨hne, c, hxc, hcy⟩ := hdir
        exact ⟨hne, c, hxc, SingleInputLatProj.reachVia_mono hW hcy⟩
      have hxX : x ∈ X₁ := hAX hxA
      refine Finset.mem_image.mpr ⟨⟨x, hxX⟩, ?_, rfl⟩
      exact Glp.ancIn_closed (Finset.mem_subtype.mpr hxA) hy'Anc hdir1
  unfold latProjAncIn
  have hiter : ∀ n, (latProjAncStep G W A)^[n] (S ∩ A) ⊆ T := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  exact hiter (Fintype.card V)

private lemma latProjCCompOfSet_subset_lp (G : SemiMarkovianGraph V U) {X₁ Y₁ A S : Finset V}
    {W : Finset V} (hAX : A ⊆ X₁) (_hSX : S ⊆ X₁)
    (hW : W ⊆ G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) :
    latProjCCompOfSet G W A S ⊆
      ((latProjGraph G X₁ Y₁).ccompOfSet (A.subtype (· ∈ X₁)) (S.subtype (· ∈ X₁))).image Subtype.val := by
  set Glp := latProjGraph G X₁ Y₁
  set A_lp := A.subtype (· ∈ X₁)
  set S_lp := S.subtype (· ∈ X₁)
  intro y hy
  obtain ⟨x, hx, hpath⟩ := (PGIDHorizon.mem_latProjCCompOfSet_iff G).mp hy
  clear hy
  induction hpath with
  | refl =>
    obtain ⟨hxS, hxA⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_image.mpr ⟨⟨x, hAX hxA⟩, ?_, rfl⟩
    exact Glp.mem_ccompOfSet_iff.mpr
      ⟨⟨x, hAX hxA⟩, Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr hxS, Finset.mem_subtype.mpr hxA⟩,
       Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hbA, hcA, hbi⟩ := hbc
    obtain ⟨⟨b', hb'X⟩, hb'cc, rfl⟩ := Finset.mem_image.mp ih
    have hbi1 : latProjBi G (G.ancIn (Finset.univ \ Y₁) X₁ \ X₁) b' c :=
      PGIDHorizon.latProjBi_mono G hW hbi
    have hcX : c ∈ X₁ := hAX hcA
    have hadj : Glp.biAdjIn A_lp ⟨b', hb'X⟩ ⟨c, hcX⟩ :=
      ⟨Finset.mem_subtype.mpr hbA, Finset.mem_subtype.mpr hcA,
       ⟨(⟨b', hb'X⟩, ⟨c, hcX⟩), hbi1⟩, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨x0, hx0, hp0⟩ := Glp.mem_ccompOfSet_iff.mp hb'cc
    exact Finset.mem_image.mpr ⟨⟨c, hcX⟩,
      Glp.mem_ccompOfSet_iff.mpr ⟨x0, hx0, Relation.ReflTransGen.tail hp0 hadj⟩, rfl⟩

/-- Core simulation: any `GoodInput G S (X₁, Y₁)` is accepted by `LatProj_ID_Factor`. -/
theorem LatProj_ID_Factor_of_goodInput {G : SemiMarkovianGraph V U} {X₁ Y₁ S : Finset V}
    (hDisj : Disjoint X₁ Y₁) (hgood : GoodInput G S (X₁, Y₁)) :
    LatProj_ID_Factor G X₁ (G.ancIn (Finset.univ \ Y₁) X₁) S S = true := by
  obtain ⟨hSX, hpa, hid⟩ := hgood
  set D₁ := G.ancIn (Finset.univ \ Y₁) X₁
  set W₁ := D₁ \ X₁
  set Glp := latProjGraph G X₁ Y₁
  set S_lp := S.subtype (· ∈ X₁)
  unfold ID_Single ID_Single_In at hid
  simp only [decide_eq_true_eq] at hid
  obtain ⟨_, hfinal⟩ := hid
  have hPS_eq : ∀ P : Finset V, S ⊆ P → P ⊆ D₁ → P ∩ X₁ = S → G.ancIn P S = P → P = S := by
    intro P hSP hPD hPX hAncS
    apply Finset.Subset.antisymm _ hSP
    intro w hwP
    by_contra hwNotS
    have hwAnc : w ∈ G.ancIn P S := hAncS.symm ▸ hwP
    obtain ⟨s, hs, _, hpath⟩ := G.mem_ancIn_iff.mp hwAnc
    have hsS : s ∈ S := (Finset.mem_inter.mp hs).1
    have hex_edge : ∀ a, Relation.ReflTransGen (G.dirIn P) a s → a ∉ S →
        ∃ q ∈ P, q ∉ S ∧ ∃ s' ∈ S, G.dir q s' := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp (fun h => absurd hsS h) ?_
      intro q r hqr _ ih hqNotS
      by_cases hrS : r ∈ S
      · exact ⟨q, hqr.1, hqNotS, r, hrS, hqr.2.2⟩
      · exact ih hrS
    obtain ⟨q, hqP, hqNotS, s', hs'S, hdir⟩ := hex_edge w hpath hwNotS
    have hq_pa : q ∈ paOut G S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqNotS, s', hs'S, hdir⟩
    have hq_XY : q ∈ X₁ ∪ Y₁ := hpa hq_pa
    have hq_notY : q ∉ Y₁ :=
      (Finset.mem_sdiff.mp (G.ancIn_subset (Finset.univ \ Y₁) X₁ (hPD hqP))).2
    have hqX : q ∈ X₁ := (Finset.mem_union.mp hq_XY).resolve_right hq_notY
    exact hqNotS (hPX ▸ Finset.mem_inter.mpr ⟨hqP, hqX⟩)
  have hmain : ∀ (m fuel : ℕ) (A P : Finset V),
      A.card = m → m ≤ fuel → S ⊆ A → A ⊆ X₁ → A ⊆ P → P ⊆ D₁ → P ∩ X₁ = A → G.ancIn P A = P →
      (∃ k, (idStep Glp S_lp)^[k] (A.subtype (· ∈ X₁)) = S_lp) →
      LatProj_ID_FactorAux G fuel A P S S = true := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro fuel A P hcard hmfuel hSA hAX hAP hPD hPX hPanc ⟨k, hk⟩
      by_cases hAS : A = S
      · subst hAS
        have hPeq : P = A := hPS_eq P hAP hPD hPX hPanc
        subst hPeq
        cases fuel <;> simp [LatProj_ID_FactorAux]
      · have hS_lt : S ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hSA, fun h => hAS h.symm⟩
        have hm_pos : 0 < m := by
          rw [← hcard]
          exact Finset.card_pos.mpr (by
            rcases Finset.exists_of_ssubset hS_lt with ⟨a, haA, _⟩; exact ⟨a, haA⟩)
        obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
        unfold LatProj_ID_FactorAux
        dsimp only
        have hSP : S ⊆ P := hSA.trans hAP
        simp only [hAS, false_and, ↓reduceIte, hSA, hSP, and_self, not_true_eq_false]
        set W := P \ A
        have hWW₁ : W ⊆ W₁ := by
          intro w hw
          obtain ⟨hwP, hwA⟩ := Finset.mem_sdiff.mp hw
          refine Finset.mem_sdiff.mpr ⟨hPD hwP, fun hwX => hwA ?_⟩
          rw [← hPX]; exact Finset.mem_inter.mpr ⟨hwP, hwX⟩
        split_ifs with hAnc_ne hK_ne
        · set A' := latProjAncIn G W A S
          set P' := G.ancIn P A'
          have hA'A : A' ⊆ A := latProjAncIn_subset G W A S
          have hSA' : S ⊆ A' := by
            intro s hs
            exact PGIDHorizon.inter_subset_latProjAncIn G W A S (Finset.mem_inter.mpr ⟨hs, hSA hs⟩)
          have hA'card : A'.card < m := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA'A, hAnc_ne⟩)
          have hA'P' : A' ⊆ P' := G.subset_ancIn (hA'A.trans hAP)
          have hP'P : P' ⊆ P := G.ancIn_subset P A'
          have hP'X : P' ∩ X₁ = A' := by
            apply Finset.Subset.antisymm
            · intro x hx
              obtain ⟨hxP', hxX⟩ := Finset.mem_inter.mp hx
              have hxA : x ∈ A := by rw [← hPX]; exact Finset.mem_inter.mpr ⟨hP'P hxP', hxX⟩
              obtain ⟨a', ha', _, hpath⟩ := G.mem_ancIn_iff.mp hxP'
              have ha'A' : a' ∈ A' := (Finset.mem_inter.mp ha').1
              exact mem_latProjAncIn_of_path ha'A' (reachVia_sdiff_of_dirIn hAP hxA (hA'A ha'A') hpath)
            · intro x hx
              exact Finset.mem_inter.mpr ⟨hA'P' hx, hAX (hA'A hx)⟩
          have hk' : (idStep Glp S_lp)^[k] (A'.subtype (· ∈ X₁)) = S_lp := by
            apply Finset.Subset.antisymm
            · exact (idStep_iterate_mono_T Glp S_lp k (fun v hv =>
                Finset.mem_subtype.mpr (hA'A (Finset.mem_subtype.mp hv)))).trans (le_of_eq hk)
            · have hSsub : S_lp ⊆ A'.subtype (· ∈ X₁) := fun v hv =>
                Finset.mem_subtype.mpr (hSA' (Finset.mem_subtype.mp hv))
              clear hk
              induction k with
              | zero => exact hSsub
              | succ j ihj =>
                rw [Function.iterate_succ_apply']
                exact subset_idStep Glp ihj
          exact ih A'.card hA'card fuel' A' P' rfl (by omega) hSA' (hA'A.trans hAX)
            hA'P' (hP'P.trans hPD) hP'X (ancIn_ancIn G P A') ⟨k, hk'⟩
        · set K := latProjCCompOfSet G W A S
          set P_K := latProjBlockB G W K
          have hKA : K ⊆ A := latProjCCompOfSet_subset G W A S
          have hSK : S ⊆ K := fun s hs =>
            PGIDHorizon.inter_subset_latProjCCompOfSet G W A S (Finset.mem_inter.mpr ⟨hs, hSA hs⟩)
          have hKcard : K.card < m := by
            rw [← hcard]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hKA, hK_ne⟩)
          have hPK_eq : P_K = latProjBlock G W K := latProjBlockB_eq G W K
          have hKPK : K ⊆ P_K := hPK_eq ▸ PGIDHorizon.subset_latProjBlock G W K
          have hPK_P : P_K ⊆ P := by
            rw [hPK_eq]
            intro v hv
            simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hv
            rcases hv with hvK | ⟨hvW, _⟩
            · exact hAP (hKA hvK)
            · exact (Finset.mem_sdiff.mp hvW).1
          have hPK_X : P_K ∩ X₁ = K := by
            apply Finset.Subset.antisymm
            · intro v hv
              obtain ⟨hvPK, hvX⟩ := Finset.mem_inter.mp hv
              rw [hPK_eq] at hvPK
              simp only [latProjBlock, Finset.mem_union, Finset.mem_filter] at hvPK
              rcases hvPK with hvK | ⟨hvW, _⟩
              · exact hvK
              · obtain ⟨hvP, hvA⟩ := Finset.mem_sdiff.mp hvW
                exact absurd (hPX ▸ Finset.mem_inter.mpr ⟨hvP, hvX⟩) hvA
            · intro v hv
              exact Finset.mem_inter.mpr ⟨hKPK hv, hAX (hKA hv)⟩
          have hPK_anc : G.ancIn P_K K = P_K :=
            hPK_eq ▸ PGIDHorizon.ancIn_latProjBlock_eq_self G W K
          have hk' : (idStep Glp S_lp)^[k] (K.subtype (· ∈ X₁)) = S_lp := by
            apply Finset.Subset.antisymm
            · exact (idStep_iterate_mono_T Glp S_lp k (fun v hv =>
                Finset.mem_subtype.mpr (hKA (Finset.mem_subtype.mp hv)))).trans (le_of_eq hk)
            · have hSsub : S_lp ⊆ K.subtype (· ∈ X₁) := fun v hv =>
                Finset.mem_subtype.mpr (hSK (Finset.mem_subtype.mp hv))
              clear hk
              induction k with
              | zero => exact hSsub
              | succ j ihj =>
                rw [Function.iterate_succ_apply']
                exact subset_idStep Glp ihj
          exact ih K.card hKcard fuel' K P_K rfl (by omega) hSK (hKA.trans hAX)
            hKPK (hPK_P.trans hPD) hPK_X hPK_anc ⟨k, hk'⟩
        · exfalso
          push Not at hAnc_ne hK_ne
          -- Squeeze: `A = latProjAncIn G W A S ⊆ img(Glp.ancIn A_lp S_lp) ⊆ A`
          set A_lp := A.subtype (· ∈ X₁)
          have hAnc_lp : Glp.ancIn A_lp S_lp = A_lp := by
            apply Finset.Subset.antisymm (Glp.ancIn_subset A_lp S_lp)
            intro v hv
            have hvA : v.val ∈ A := Finset.mem_subtype.mp hv
            have hvImg : v.val ∈ (Glp.ancIn A_lp S_lp).image Subtype.val :=
              latProjAncIn_subset_lp G hAX hSX hWW₁ (hAnc_ne.symm ▸ hvA)
            obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hvImg
            exact (Subtype.ext huv) ▸ hu
          -- Squeeze: `A = latProjCCompOfSet G W A S ⊆ img(Glp.ccompOfSet A_lp S_lp) ⊆ A`
          have hCC_lp : Glp.ccompOfSet A_lp S_lp = A_lp := by
            apply Finset.Subset.antisymm (Glp.ccompOfSet_subset A_lp S_lp)
            intro v hv
            have hvA : v.val ∈ A := Finset.mem_subtype.mp hv
            have hvImg : v.val ∈ (Glp.ccompOfSet A_lp S_lp).image Subtype.val :=
              latProjCCompOfSet_subset_lp G hAX hSX hWW₁ (hK_ne.symm ▸ hvA)
            obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hvImg
            exact (Subtype.ext huv) ▸ hu
          have hfix : idStep Glp S_lp A_lp = A_lp := by
            unfold idStep; rw [hAnc_lp, hCC_lp]
          have hiter : ∀ n, (idStep Glp S_lp)^[n] A_lp = A_lp := by
            intro n; induction n with
            | zero => rfl
            | succ n ihn => rw [Function.iterate_succ_apply', ihn, hfix]
          have hEq_lp : A_lp = S_lp := (hiter k).symm.trans hk
          apply hAS
          ext v
          constructor
          · intro hvA
            have hv : (⟨v, hAX hvA⟩ : Vlp X₁) ∈ S_lp := hEq_lp ▸ Finset.mem_subtype.mpr hvA
            exact Finset.mem_subtype.mp hv
          · exact fun hv => hSA hv
  have hX₁_sub_D₁ : X₁ ⊆ D₁ := G.subset_ancIn (fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hDisj hx⟩)
  have hD₁_X : D₁ ∩ X₁ = X₁ := Finset.inter_eq_right.mpr hX₁_sub_D₁
  have hUniv : X₁.subtype (· ∈ X₁) = (Finset.univ : Finset (Vlp X₁)) := by
    ext v; simp
  exact hmain X₁.card (Fintype.card V) X₁ D₁ rfl (Finset.card_le_univ X₁) hSX Finset.Subset.rfl
    hX₁_sub_D₁ Finset.Subset.rfl hD₁_X (ancIn_ancIn G (Finset.univ \ Y₁) X₁)
    ⟨Fintype.card (Vlp X₁), hUniv.symm ▸ hfinal⟩

/-- **Completeness of `PGID_Horizon` for ancestral targets** (including ALL single- and
multi-c-component targets `Q[S]`), with **arbitrary (non-ancestral)** disjoint partial-scope
inputs `𝒟` on ANY semi-Markovian ADMG `G`. -/
theorem PGID_Horizon_complete_ancestralTarget {G : SemiMarkovianGraph V U}
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hXY : Disjoint X Y) (hanc : G.ancIn (Finset.univ \ Y) X = X)
    (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) :
    PGIdentifiable G 𝒟 X Y ↔ PGID_Horizon G 𝒟 X Y = true := by
  constructor
  · intro hid
    -- Reduce `P_Y(X)` to `Q[X]`, then decompose into c-components of `X`
    have hQX : PGIdentifiable G 𝒟 X (Finset.univ \ X) := by
      intro Dom M₁ M₂ h1 h2 heq obs
      have h := hid Dom M₁ M₂ h1 h2 heq obs
      rwa [PGIDHorizon.QXY_eq_QXY_sdiff_anc M₁ hXY obs,
           PGIDHorizon.QXY_eq_QXY_sdiff_anc M₂ hXY obs, hanc] at h
    simp only [PGID_Horizon, decide_eq_true_eq]
    refine ⟨X, Finset.mem_powerset.mpr (by rw [hanc]), Finset.Subset.rfl, ?_⟩
    have hW0 : G.ancIn (Finset.univ \ Y) X \ X = ∅ := by rw [hanc, Finset.sdiff_self]
    rw [hW0]
    intro C hC
    -- `C ∈ latProjCComps G ∅ X = G.ccomps X`
    have hC' : C ∈ G.ccomps X := by
      have hlat : latProjCComps G ∅ X = G.ccomps X := by
        ext T
        simp only [latProjCComps, SemiMarkovianGraph.ccomps, Finset.mem_image]
        have hco : ∀ v, latProjCCompOf G ∅ X v = G.ccompOf X v := by
          intro v
          unfold latProjCCompOf SemiMarkovianGraph.ccompOf
          have hstep : ∀ A, A ⊆ X → latProjCCompStep G ∅ X A = G.ccompStep X A := by
            intro A hAX; ext y
            have hbi0 : ∀ a b, latProjBi G ∅ a b ↔
                ∃ u : U, (G.uChild₁ u = a ∧ G.uChild₂ u = b) ∨ (G.uChild₁ u = b ∧ G.uChild₂ u = a) := by
              intro a b
              constructor
              · rintro ⟨_, ⟨w, hw, _⟩ | ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩
                · simp at hw
                · rw [reachVia_empty_iff] at h1 h2; exact ⟨u, Or.inl ⟨h1, h2⟩⟩
                · rw [reachVia_empty_iff] at h1 h2; exact ⟨u, Or.inr ⟨h2, h1⟩⟩
              · rintro ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · refine ⟨fun h => G.uChild_ne u (h1.trans (h.trans h2.symm)), Or.inr ⟨u, Or.inl ?_⟩⟩
                  rw [reachVia_empty_iff, reachVia_empty_iff]; exact ⟨h1, h2⟩
                · refine ⟨fun h => G.uChild_ne u (h1.trans (h.symm.trans h2.symm)), Or.inr ⟨u, Or.inr ?_⟩⟩
                  rw [reachVia_empty_iff, reachVia_empty_iff]; exact ⟨h2, h1⟩
            simp only [latProjCCompStep, SemiMarkovianGraph.ccompStep, Finset.mem_union]
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [latProjBiB_eq_true_iff, SemiMarkovianGraph.biAdjIn, hbi0]
            constructor
            · rintro (hy | ⟨hyX, a, ha, hu⟩)
              · exact Or.inl hy
              · exact Or.inr ⟨hyX, a, ha, hAX ha, hyX, hu⟩
            · rintro (hy | ⟨hyX, a, ha, _, _, hu⟩)
              · exact Or.inl hy
              · exact Or.inr ⟨hyX, a, ha, hu⟩
          have h0 : (if v ∈ X then ({v} : Finset V) else ∅) ⊆ X := by
            split_ifs with hv
            · exact Finset.singleton_subset_iff.mpr hv
            · exact Finset.empty_subset _
          have hiter : ∀ n,
              (latProjCCompStep G ∅ X)^[n] (if v ∈ X then {v} else ∅) =
                (G.ccompStep X)^[n] (if v ∈ X then {v} else ∅) ∧
              (G.ccompStep X)^[n] (if v ∈ X then {v} else ∅) ⊆ X := by
            intro n; induction n with
            | zero => exact ⟨rfl, h0⟩
            | succ n ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
              exact ⟨hstep _ ih.2, G.ccompStep_subset X _ ih.2⟩
          exact (hiter (Fintype.card V)).1
        simp_rw [hco]
      rwa [← hlat]
    have hQC : PGIdentifiable G 𝒟 C (Finset.univ \ C) := by
      intro Dom M₁ M₂ h1 h2 heq obs
      rw [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl]
      refine CausalModel.Q_ccomp_eq_of_Q_eq h1 h2 hC' (fun o => ?_) obs
      have := hQX Dom M₁ M₂ h1 h2 heq o
      rwa [M₁.QXY_eq_Q_of_compl, M₂.QXY_eq_Q_of_compl] at this
    obtain ⟨p, hp, hgood⟩ := PGIdentifiable_multi_complete (G.ccomps_isSingleCComp hC') hDisj hQC
    refine ⟨p, hp, hDisj p hp, ?_⟩
    rw [latProjBlockB_eq, latProjBlock_empty_W]
    exact LatProj_ID_Factor_of_goodInput (hDisj p hp) hgood
  · exact PGID_Horizon_sound hXY

end SemanticCompleteness

/-! ## 2. `Primrec` Code-Level Recognizers, `CompleteOn`, and Unconditional `Δ₁⁰` Decidability -/

section CodeLevel

/-- Code-level recognizer for ancestral-input ADMGs (`Disjoint X Y` and every `(X_i, Y_i) ∈ 𝒟`
is disjoint and satisfies `G.ancIn (V \ Y_i) X_i = X_i`). Subsumes all classical `GID` problems. -/
def isAncestralInputsCodeB (c : PGCode) : Bool :=
  disjL c.1 c.2.2.2.2.1 c.2.2.2.2.2 &&
  c.2.2.2.1.all (fun p =>
    disjL c.1 p.1 p.2 &&
    setEqL c.1 (ancInL c.1 c.2.1 (complL c.1 p.2) p.1) p.1)

/-- Code-level recognizer for ancestral-target ADMGs (`Disjoint X Y`, every `(X_i, Y_i) ∈ 𝒟` is
disjoint, and `G.ancIn (V \ Y) X = X`). Subsumes all single- and multi-c-component `Q[S]` targets
with arbitrary non-ancestral partial-scope inputs. -/
def isAncestralTargetCodeB (c : PGCode) : Bool :=
  disjL c.1 c.2.2.2.2.1 c.2.2.2.2.2 &&
  c.2.2.2.1.all (fun p => disjL c.1 p.1 p.2) &&
  setEqL c.1 (ancInL c.1 c.2.1 (complL c.1 c.2.2.2.2.2) c.2.2.2.2.1) c.2.2.2.2.1

/-- Union of the two unbounded-size arbitrary-topology ADMG classes on which `horizonCalculus`
is complete. -/
def isHorizonCompleteCodeB (c : PGCode) : Bool :=
  isAncestralInputsCodeB c || isAncestralTargetCodeB c

def IsAncestralInputsCode (c : PGCode) : Prop := isAncestralInputsCodeB c = true
def IsAncestralTargetCode (c : PGCode) : Prop := isAncestralTargetCodeB c = true
def IsHorizonCompleteCode (c : PGCode) : Prop := isHorizonCompleteCodeB c = true

theorem isAncestralInputsCodeB_primrec : Primrec isAncestralInputsCodeB := by
  have hn : Primrec fun c : PGCode => c.1 := Primrec.fst
  have hE : Primrec fun c : PGCode => c.2.1 := Primrec.fst.comp Primrec.snd
  have hDs : Primrec fun c : PGCode => c.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hX : Primrec fun c : PGCode => c.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hY : Primrec fun c : PGCode => c.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.and.comp (primrec_disjL hn hX hY)
    (Primrec.list_all hDs
      (Primrec.and.comp
        (primrec_disjL (hn.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd))
        (primrec_setEqL (hn.comp Primrec.fst)
          (primrec_ancInL (hn.comp Primrec.fst) (hE.comp Primrec.fst)
            (primrec_complL (hn.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
            (Primrec.fst.comp Primrec.snd))
          (Primrec.fst.comp Primrec.snd))))

theorem isAncestralTargetCodeB_primrec : Primrec isAncestralTargetCodeB := by
  have hn : Primrec fun c : PGCode => c.1 := Primrec.fst
  have hE : Primrec fun c : PGCode => c.2.1 := Primrec.fst.comp Primrec.snd
  have hDs : Primrec fun c : PGCode => c.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hX : Primrec fun c : PGCode => c.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hY : Primrec fun c : PGCode => c.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.and.comp
    (Primrec.and.comp (primrec_disjL hn hX hY)
      (Primrec.list_all hDs
        (primrec_disjL (hn.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd))))
    (primrec_setEqL hn (primrec_ancInL hn hE (primrec_complL hn hY) hX) hX)

theorem isHorizonCompleteCodeB_primrec : Primrec isHorizonCompleteCodeB :=
  Primrec.or.comp isAncestralInputsCodeB_primrec isAncestralTargetCodeB_primrec

instance (c : PGCode) : Decidable (IsAncestralInputsCode c) := by
  unfold IsAncestralInputsCode; infer_instance

instance (c : PGCode) : Decidable (IsAncestralTargetCode c) := by
  unfold IsAncestralTargetCode; infer_instance

instance (c : PGCode) : Decidable (IsHorizonCompleteCode c) := by
  unfold IsHorizonCompleteCode; infer_instance

theorem isAncestralInputsCode_computablePred : ComputablePred IsAncestralInputsCode :=
  ⟨fun _ => inferInstance, isAncestralInputsCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsAncestralInputsCode]⟩

theorem isAncestralTargetCode_computablePred : ComputablePred IsAncestralTargetCode :=
  ⟨fun _ => inferInstance, isAncestralTargetCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsAncestralTargetCode]⟩

theorem isHorizonCompleteCode_computablePred : ComputablePred IsHorizonCompleteCode :=
  ⟨fun _ => inferInstance, isHorizonCompleteCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsHorizonCompleteCode]⟩

/-- Semantic meaning of `IsAncestralInputsCode c`. -/
theorem isAncestralInputsCode_spec {c : PGCode} (h : IsAncestralInputsCode c) :
    Disjoint c.toInstance.X c.toInstance.Y ∧
    AncestralInputs c.toInstance.G c.toInstance.𝒟 := by
  simp only [IsAncestralInputsCode, isAncestralInputsCodeB, Bool.and_eq_true,
    List.all_eq_true] at h
  refine ⟨(disjL_iff _ _ _).mp h.1, ancestralInputs_iff.mpr ?_⟩
  intro p hp
  let p' : Finset (Fin c.1) × Finset (Fin c.1) := p
  have hp' : p' ∈ codeD c.1 c.2.2.2.1 := hp
  rw [codeD, List.mem_toFinset, List.mem_map] at hp'
  obtain ⟨q, hq, hqp⟩ := hp'
  change Disjoint p'.1 p'.2 ∧ (codeGraph c.1 c.2.1 c.2.2.1).ancIn (Finset.univ \ p'.2) p'.1 = p'.1
  rw [← hqp]
  obtain ⟨hd, ha⟩ := h.2 q hq
  refine ⟨(disjL_iff _ _ _).mp hd, ?_⟩
  have hEq := (setEqL_iff _ _ _).mp ha
  rw [codeFinset_ancInL (L := c.2.2.1), codeFinset_complL] at hEq
  exact hEq

/-- Semantic meaning of `IsAncestralTargetCode c`. -/
theorem isAncestralTargetCode_spec {c : PGCode} (h : IsAncestralTargetCode c) :
    Disjoint c.toInstance.X c.toInstance.Y ∧
    (∀ p ∈ c.toInstance.𝒟, Disjoint p.1 p.2) ∧
    c.toInstance.G.ancIn (Finset.univ \ c.toInstance.Y) c.toInstance.X = c.toInstance.X := by
  simp only [IsAncestralTargetCode, isAncestralTargetCodeB, Bool.and_eq_true,
    List.all_eq_true] at h
  refine ⟨(disjL_iff _ _ _).mp h.1.1, ?_, ?_⟩
  · intro p hp
    let p' : Finset (Fin c.1) × Finset (Fin c.1) := p
    have hp' : p' ∈ codeD c.1 c.2.2.2.1 := hp
    rw [codeD, List.mem_toFinset, List.mem_map] at hp'
    obtain ⟨q, hq, hqp⟩ := hp'
    change Disjoint p'.1 p'.2
    rw [← hqp]
    exact (disjL_iff _ _ _).mp (h.1.2 q hq)
  · have hEq := (setEqL_iff _ _ _).mp h.2
    rw [codeFinset_ancInL (L := c.2.2.1), codeFinset_complL] at hEq
    exact hEq

/-- **HEADLINE THEOREM 1 — `horizonCalculus` is complete on ALL ancestral-input ADMGs
(arbitrary size & topology, subsuming all classical `GID` instances):** -/
theorem horizonCalculus_completeOn_ancestralInputs :
    CompleteOn horizonCalculus IsAncestralInputsCode := by
  intro c hc hID
  obtain ⟨hXY, hanc⟩ := isAncestralInputsCode_spec hc
  have hhor : PGID_Horizon c.toInstance.G c.toInstance.𝒟 c.toInstance.X c.toInstance.Y = true :=
    (PGID_Horizon_complete_ancestralInputs hXY hanc).mp hID
  refine ⟨0, ?_⟩
  change horizonCheck c.toInstance = true
  simp [horizonCheck, hXY, hhor]

/-- **HEADLINE THEOREM 2 — `horizonCalculus` is complete on ALL ancestral-target ADMGs
(arbitrary size & topology, arbitrary non-ancestral disjoint partial-scope inputs, including
every single- and multi-c-component `Q[S]` target):** -/
theorem horizonCalculus_completeOn_ancestralTarget :
    CompleteOn horizonCalculus IsAncestralTargetCode := by
  intro c hc hID
  obtain ⟨hXY, hDisj, hanc⟩ := isAncestralTargetCode_spec hc
  have hhor : PGID_Horizon c.toInstance.G c.toInstance.𝒟 c.toInstance.X c.toInstance.Y = true :=
    (PGID_Horizon_complete_ancestralTarget hXY hanc hDisj).mp hID
  refine ⟨0, ?_⟩
  change horizonCheck c.toInstance = true
  simp [horizonCheck, hXY, hhor]

/-- **HEADLINE THEOREM 3 — `horizonCalculus` is complete on the union `IsHorizonCompleteCode`:** -/
theorem horizonCalculus_completeOn_ancestralInOrTarget :
    CompleteOn horizonCalculus IsHorizonCompleteCode := by
  intro c hc hID
  simp only [IsHorizonCompleteCode, isHorizonCompleteCodeB, Bool.or_eq_true] at hc
  rcases hc with h | h
  · exact horizonCalculus_completeOn_ancestralInputs c h hID
  · exact horizonCalculus_completeOn_ancestralTarget c h hID

/-- Unconditional `Primrec` decider for `IsHorizonCompleteCode ∧ PGIdentifiableCode`. -/
def horizonCompleteDecide (c : PGCode) : Bool :=
  isHorizonCompleteCodeB c && horizonL c

theorem horizonCompleteDecide_primrec : Primrec horizonCompleteDecide :=
  Primrec.and.comp isHorizonCompleteCodeB_primrec primrec_horizonL

theorem horizonCompleteDecide_iff (c : PGCode) :
    (IsHorizonCompleteCode c ∧ PGIdentifiableCode c) ↔ horizonCompleteDecide c = true := by
  simp only [horizonCompleteDecide, IsHorizonCompleteCode, Bool.and_eq_true, horizonL_eq]
  constructor
  · rintro ⟨hc, hID⟩
    obtain ⟨_, hchk⟩ := horizonCalculus_completeOn_ancestralInOrTarget c hc hID
    exact ⟨hc, hchk⟩
  · rintro ⟨hc, hchk⟩
    exact ⟨hc, horizonCheck_sound hchk⟩

/-- **HEADLINE THEOREM 4 — Unconditional `Δ₁⁰` Decidability on `PGCode` for ALL ancestral-input
and ancestral-target semi-Markovian ADMGs (no `TSOracle`):** -/
theorem horizonCompleteClass_isDelta01 :
    IsDelta01 (fun c : PGCode => IsHorizonCompleteCode c ∧ PGIdentifiableCode c) :=
  ⟨horizonCompleteDecide, horizonCompleteDecide_primrec.to_comp, horizonCompleteDecide_iff⟩

end CodeLevel

/-! ## 3. Unified `masterPGCalculus` Covering All Four Complete Classes Simultaneously -/

section MasterCalculus

/-- Combined `Primrec₂` checker of `masterPGCalculus`: accepts if `horizonL c` holds OR
`diamondFullCheck c code` holds. -/
def masterPGCheck (c : PGCode) (code : ℕ) : Bool :=
  horizonL c || diamondFullCheck c code

theorem masterPGCheck_primrec : Primrec₂ masterPGCheck :=
  Primrec.or.comp (primrec_horizonL.comp Primrec.fst) diamondFullCheck_primrec

/-- **Unified Master Sound R.E. Proof Calculus (`masterPGCalculus`)** on `PGCode`: combines
the arbitrary-topology latent-projected horizon calculus (`horizonCalculus`) with the full
2-layer diamond calculus (`diamondFullCalculus` = all 4 `PosCert` clauses + all 20
`DupBlockOpSwap` path moves). -/
def masterPGCalculus : SoundRECalculus where
  check := masterPGCheck
  computable := masterPGCheck_primrec.to_comp
  sound c code h := by
    simp only [masterPGCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [horizonL_eq] at h
      exact horizonCheck_sound h
    · exact diamondFullCalculus.sound c code h

/-- Combined `Primrec` recognizer for the union of ALL four complete classes on `PGCode`:
1. `IsAncestralInputsCode` (all classical `GID` / ancestral-input ADMGs, arbitrary size/topology),
2. `IsAncestralTargetCode` (all ancestral-target / c-factor ADMGs, arbitrary non-ancestral inputs),
3. `IsDiamondCovCode` (all unbounded-arity AP & certificate-covered diamonds, all `k ≥ 1`),
4. `IsDiamondLe4Code` (all arbitrary `k ≤ 4` diamonds). -/
def isMasterCompleteCodeB (c : PGCode) : Bool :=
  isHorizonCompleteCodeB c || isDiamondCovCodeB c || isDiamondLe4CodeB c

def IsMasterCompleteCode (c : PGCode) : Prop := isMasterCompleteCodeB c = true

theorem isMasterCompleteCodeB_primrec : Primrec isMasterCompleteCodeB :=
  Primrec.or.comp (Primrec.or.comp isHorizonCompleteCodeB_primrec isDiamondCovCodeB_primrec)
    isDiamondLe4CodeB_primrec

instance (c : PGCode) : Decidable (IsMasterCompleteCode c) := by
  unfold IsMasterCompleteCode; infer_instance

theorem isMasterCompleteCode_computablePred : ComputablePred IsMasterCompleteCode :=
  ⟨fun _ => inferInstance, isMasterCompleteCodeB_primrec.to_comp.of_eq fun c => by
    simp [IsMasterCompleteCode]⟩

/-- **HEADLINE THEOREM 5 — Unified Completeness of `masterPGCalculus` on `IsMasterCompleteCode`:** -/
theorem masterPGCalculus_completeOn_master :
    CompleteOn masterPGCalculus IsMasterCompleteCode := by
  intro c hc hID
  simp only [IsMasterCompleteCode, isMasterCompleteCodeB, Bool.or_eq_true] at hc
  rcases hc with (h | h) | h
  · obtain ⟨code, hcode⟩ := horizonCalculus_completeOn_ancestralInOrTarget c h hID
    exact ⟨code, by
      change horizonL c || diamondFullCheck c code = true
      rw [Bool.or_eq_true, horizonL_eq]
      exact Or.inl hcode⟩
  · obtain ⟨code, hcode⟩ := diamondFullCalculus_completeOn_cov c h hID
    exact ⟨code, by
      change horizonL c || diamondFullCheck c code = true
      rw [Bool.or_eq_true]
      exact Or.inr hcode⟩
  · obtain ⟨code, hcode⟩ := diamondFullCalculus_completeOn_le4 c h hID
    exact ⟨code, by
      change horizonL c || diamondFullCheck c code = true
      rw [Bool.or_eq_true]
      exact Or.inr hcode⟩

/-- Unconditional `Primrec` decision procedure on `PGCode` for `IsMasterCompleteCode ∧ PGIdentifiableCode`. -/
def masterCompleteDecide (c : PGCode) : Bool :=
  horizonCompleteDecide c || diamondCovDecideCode c || diamondLe4Decide c

theorem masterCompleteDecide_primrec : Primrec masterCompleteDecide :=
  Primrec.or.comp (Primrec.or.comp horizonCompleteDecide_primrec diamondCovDecideCode_primrec)
    diamondLe4Decide_primrec

theorem masterCompleteDecide_iff (c : PGCode) :
    (IsMasterCompleteCode c ∧ PGIdentifiableCode c) ↔ masterCompleteDecide c = true := by
  simp only [masterCompleteDecide, IsMasterCompleteCode, isMasterCompleteCodeB, Bool.or_eq_true]
  constructor
  · rintro ⟨(h | h) | h, hID⟩
    · exact Or.inl (Or.inl ((horizonCompleteDecide_iff c).mp ⟨h, hID⟩))
    · exact Or.inl (Or.inr ((diamondCovDecideCode_iff c).mp ⟨h, hID⟩))
    · exact Or.inr ((diamondLe4Decide_iff c).mp ⟨h, hID⟩)
  · rintro ((h | h) | h)
    · obtain ⟨hc, hID⟩ := (horizonCompleteDecide_iff c).mpr h
      exact ⟨Or.inl (Or.inl hc), hID⟩
    · obtain ⟨hc, hID⟩ := (diamondCovDecideCode_iff c).mpr h
      exact ⟨Or.inl (Or.inr hc), hID⟩
    · obtain ⟨hc, hID⟩ := (diamondLe4Decide_iff c).mpr h
      exact ⟨Or.inr hc, hID⟩

/-- **HEADLINE THEOREM 6 — Unconditional `Δ₁⁰` Decidability on `PGCode` for the Unified Class
`IsMasterCompleteCode` (no `TSOracle`):** -/
theorem masterComplete_isDelta01 :
    IsDelta01 (fun c : PGCode => IsMasterCompleteCode c ∧ PGIdentifiableCode c) :=
  ⟨masterCompleteDecide, masterCompleteDecide_primrec.to_comp, masterCompleteDecide_iff⟩

end MasterCalculus

end TCHorizonCompleteClasses
end Causality
