import Causality.QFunction
import Causality.SpanningTree
import Causality.KivvaCase1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# General Identifiability (gID): Soundness & Completeness (Kivva et al. 2022)

This file completes the formalization of:
  Yaroslav Kivva, Ehsan Mokhtarian, Jalal Etesami, and Negar Kiyavash (UAI 2022),
  "Revisiting the General Identifiability Problem".

Main theorems:
1. `ID_Single_In`, `GID_Single`, `GID` (Algorithms 1 & 2)
2. `ID_Single_In_sound` & `exists_cforest_of_ID_Single_In_false`
3. `QGIdentifiable_iff_ccomps` (Proposition 4)
4. `not_QGIdentifiable_of_all_not_subset` (Theorem 1, Case 2 — Walsh-Hadamard proof)
5. `thm_main_kivva` (Theorem 1): Single c-component `Q[S]` is g-identifiable from `(𝒜, G)` iff
   `∃ A ∈ 𝒜, S ⊆ A ∧ ID_Single_In G A S = true`.
6. `QGIdentifiable_eraseDirEdge_from_S` (Lemma 2 / `lemma: prp3 - 1`)
7. `not_GIdentifiable_erase_of_edge` (Lemma 3 / `lemma: prp3 - 2`)
8. `GIdentifiable_iff_Q_of_all_reach` (Lemma 4 / `lemma: prp3 - 3`)
9. `GIdentifiable_iff_Q_anc` (Proposition 3)
10. `GID_sound_and_complete` (Theorem 2)
-/

open scoped BigOperators

namespace Causality

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### 1. Algorithms `ID_Single_In`, `GID_Single`, and `GID` -/

/-- One reduction step of Tian & Pearl's `ID_Single`: take ancestors of `S` in `G[T]`,
    then take the c-component of `S` inside that ancestral set. -/
def idStep (G : SemiMarkovianGraph V U) (S T : Finset V) : Finset V :=
  G.ccompOfSet (G.ancIn T S) S

/-- Algorithm 1 subroutine `ID_Single(S, G[A])`: decides whether `Q[S]` is identifiable from `Q[A]`. -/
def ID_Single_In (G : SemiMarkovianGraph V U) (A S : Finset V) : Bool :=
  decide (S ⊆ A ∧ (idStep G S)^[Fintype.card V] A = S)

/-- Algorithm 2 subroutine `GID_Single(S, 𝒜, G)`: checks if some `A ∈ 𝒜` identifies `Q[S]`. -/
def GID_Single (G : SemiMarkovianGraph V U) (𝒜 : Finset (Finset V)) (S : Finset V) : Bool :=
  decide (∃ A ∈ 𝒜, ID_Single_In G A S = true)

/-- Algorithm 2 `GID(X, Y, 𝒜, G)` of Kivva et al. (2022). -/
def GID (G : SemiMarkovianGraph V U) (𝒜 : Finset (Finset V)) (X Y : Finset V) : Bool :=
  decide (∀ S ∈ G.ccomps (G.ancIn (Finset.univ \ X) Y), GID_Single G 𝒜 S = true)

lemma idStep_subset (G : SemiMarkovianGraph V U) (S T : Finset V) :
    idStep G S T ⊆ T :=
  Finset.Subset.trans (G.ccompOfSet_subset _ S) (G.ancIn_subset T S)

lemma subset_idStep (G : SemiMarkovianGraph V U) {S T : Finset V} (hST : S ⊆ T) :
    S ⊆ idStep G S T :=
  G.subset_ccompOfSet (G.subset_ancIn hST)

private lemma idStep_iterate_subset (G : SemiMarkovianGraph V U) (S T : Finset V) (n : ℕ) :
    (idStep G S)^[n] T ⊆ T := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans (idStep_subset G S _) ih

private lemma subset_idStep_iterate (G : SemiMarkovianGraph V U) {S T : Finset V} (hST : S ⊆ T) (n : ℕ) :
    S ⊆ (idStep G S)^[n] T := by
  induction n with
  | zero => exact hST
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact subset_idStep G ih

private lemma idStep_stabilizes (G : SemiMarkovianGraph V U) (S A : Finset V) :
    idStep G S ((idStep G S)^[Fintype.card V] A) = (idStep G S)^[Fintype.card V] A := by
  suffices h : ∃ k ≤ Fintype.card V, idStep G S ((idStep G S)^[k] A) = (idStep G S)^[k] A by
    rcases h with ⟨k, hk, hfix⟩
    have hiter : ∀ m, (idStep G S)^[k + m] A = (idStep G S)^[k] A := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
    have hcard : Fintype.card V = k + (Fintype.card V - k) := (Nat.add_sub_cancel' hk).symm
    rw [hcard, hiter, hfix]
  by_contra hno
  push_neg at hno
  have hstrict : ∀ k ≤ Fintype.card V, ((idStep G S)^[k + 1] A).card < ((idStep G S)^[k] A).card := by
    intro k hk
    have hsub : (idStep G S)^[k + 1] A ⊆ (idStep G S)^[k] A := by
      rw [Function.iterate_succ_apply']
      exact idStep_subset G S _
    have hne : (idStep G S)^[k + 1] A ≠ (idStep G S)^[k] A := by
      rw [Function.iterate_succ_apply']
      exact hno k hk
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have hdrop : ∀ k ≤ Fintype.card V + 1, ((idStep G S)^[k] A).card + k ≤ A.card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ Fintype.card V := Nat.le_of_succ_le_succ hk
      have h1 := ih (Nat.le_succ_of_le hk')
      have h2 := hstrict k hk'
      omega
  have hge := hdrop (Fintype.card V + 1) le_rfl
  have hle : A.card ≤ Fintype.card V := Finset.card_le_univ A
  omega

/-- **Soundness of `ID_Single_In`**: If `S` is a single c-component and `ID_Single_In G A S = true`,
    then any two positive models agreeing on `Q[A]` agree on `Q[S]`. -/
theorem ID_Single_In_sound {G : SemiMarkovianGraph V U} {A S : Finset V}
    (hS : G.IsSingleCComp S) (hid : ID_Single_In G A S = true)
    {D : ObsDomain V} {M₁ M₂ : CausalModel G D}
    (hpos₁ : M₁.IsPositive) (hpos₂ : M₂.IsPositive)
    (heq : ∀ obs, M₁.Q A obs = M₂.Q A obs) :
    ∀ obs, M₁.Q S obs = M₂.Q S obs := by
  simp only [ID_Single_In, decide_eq_true_eq] at hid
  rcases hid with ⟨hSA, hfinal⟩
  have hstep : ∀ n, ∀ obs, M₁.Q ((idStep G S)^[n] A) obs = M₂.Q ((idStep G S)^[n] A) obs := by
    intro n
    induction n with
    | zero => exact heq
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set T := (idStep G S)^[n] A
      have hST : S ⊆ T := subset_idStep_iterate G hSA n
      have hAnc : G.IsAncestralIn (G.ancIn T S) T := G.ancIn_isAncestralIn T S
      have heq_anc : ∀ obs, M₁.Q (G.ancIn T S) obs = M₂.Q (G.ancIn T S) obs :=
        CausalModel.Q_ancestral_eq_of_Q_eq hAnc ih
      rcases hS.1 with ⟨s₀, hs₀⟩
      have hS_anc : S ⊆ G.ancIn T S := G.subset_ancIn hST
      have hcc_eq : idStep G S T = G.ccompOf (G.ancIn T S) s₀ :=
        G.ccompOfSet_eq_ccompOf_of_isSingleCComp hS_anc hS hs₀
      have hC_mem : idStep G S T ∈ G.ccomps (G.ancIn T S) := by
        rw [hcc_eq]
        exact Finset.mem_image.mpr ⟨s₀, hS_anc hs₀, rfl⟩
      exact CausalModel.Q_ccomp_eq_of_Q_eq hpos₁ hpos₂ hC_mem heq_anc
  intro obs
  rw [← hfinal]
  exact hstep (Fintype.card V) obs

/-- **Failure Witness of `ID_Single_In`**: If `S ⊆ A`, `S` is a single c-component, and
    `ID_Single_In G A S = false`, then `G` contains an `S`-rooted c-forest `F` with `S ⊂ F.verts ⊆ A`. -/
lemma exists_cforest_of_ID_Single_In_false {G : SemiMarkovianGraph V U} {A S : Finset V}
    (hSA : S ⊆ A) (hS : G.IsSingleCComp S) (hfalse : ID_Single_In G A S = false) :
    G.HasCForestWitness S A := by
  simp only [ID_Single_In, decide_eq_false_iff_not, not_and] at hfalse
  set T := (idStep G S)^[Fintype.card V] A
  have hne : T ≠ S := hfalse hSA
  have hST : S ⊆ T := subset_idStep_iterate G hSA (Fintype.card V)
  have hTA : T ⊆ A := idStep_iterate_subset G S A (Fintype.card V)
  have hfix : idStep G S T = T := idStep_stabilizes G S A
  have hAnc_eq : G.ancIn T S = T := by
    apply Finset.Subset.antisymm (G.ancIn_subset T S)
    calc T = idStep G S T := hfix.symm
      _ ⊆ G.ancIn T S := G.ccompOfSet_subset (G.ancIn T S) S
  have hSingleT : G.IsSingleCComp T := by
    rcases hS.1 with ⟨s₀, hs₀⟩
    have hcc : T = G.ccompOf T s₀ := by
      calc T = idStep G S T := hfix.symm
        _ = G.ccompOfSet (G.ancIn T S) S := rfl
        _ = G.ccompOfSet T S := by rw [hAnc_eq]
        _ = G.ccompOf T s₀ := G.ccompOfSet_eq_ccompOf_of_isSingleCComp hST hS hs₀
    rw [hcc]
    exact G.ccompOf_isSingleCComp (hST hs₀)
  have hssub : S ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne.symm⟩
  rcases G.exists_cforest_of_fixpoint hssub hAnc_eq hSingleT with ⟨F, hFv⟩
  exact ⟨F, hFv.symm ▸ hssub, hFv.symm ▸ hTA⟩

/-! ### 2. Proposition 4 (C-component decomposition of g-identifiability) -/

/-- **Proposition 4 (Kivva et al. 2022)**:
    `Q[S]` is g-identifiable from `(𝒜, G)` iff `Q[C]` is g-identifiable for every c-component `C` of `S`. -/
theorem QGIdentifiable_iff_ccomps (G : SemiMarkovianGraph V U) (𝒜 : Finset (Finset V)) (S : Finset V) :
    QGIdentifiable G 𝒜 S ↔ ∀ C ∈ G.ccomps S, QGIdentifiable G 𝒜 C := by
  constructor
  · intro h C hC D M₁ M₂ hpos₁ hpos₂ heq
    exact CausalModel.Q_ccomp_eq_of_Q_eq hpos₁ hpos₂ hC (h D M₁ M₂ hpos₁ hpos₂ heq)
  · intro h D M₁ M₂ hpos₁ hpos₂ heq obs
    rw [M₁.Q_factorize_ccomps S obs, M₂.Q_factorize_ccomps S obs]
    apply Finset.prod_congr rfl
    intro C hC
    exact h C hC D M₁ M₂ hpos₁ hpos₂ heq obs

/-! ### 3. Theorem 1, Case 2 (`∀ A ∈ 𝒜, ¬ (S ⊆ A)`) — Walsh-Hadamard Proof -/

section Case2

private def chi (b : Bool) : ℝ := if b then -1 else 1

private lemma chi_sq (b : Bool) : chi b * chi b = 1 := by
  cases b <;> simp [chi]

private lemma sum_chi_mul_half : ∑ b : Bool, chi b * ((1 : ℝ) / 2) = 0 := by
  simp [chi]

private lemma prod_chi_eq_pm_one {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Bool) :
    ∏ a ∈ s, chi (f a) = 1 ∨ ∏ a ∈ s, chi (f a) = -1 := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases ih with h | h <;> rw [h] <;> cases f a <;> simp [chi]

private def case2Dom (S : Finset V) : ObsDomain V where
  Dom v := if v ∈ S then Bool else Unit
  fin v := by by_cases h : v ∈ S <;> simp [h] <;> infer_instance
  dec v := by by_cases h : v ∈ S <;> simp [h] <;> infer_instance
  nonempty v := by by_cases h : v ∈ S <;> simp [h] <;> exact ⟨default⟩

/-- **Theorem 1, Case 2 (Appendix C of Kivva et al. 2022)**:
    If `S` is a single c-component and NO `A ∈ 𝒜` contains `S`, then `Q[S]` is NOT g-identifiable
    from `(𝒜, G)` over `𝕄⁺(G)`. -/
theorem not_QGIdentifiable_of_all_not_subset {G : SemiMarkovianGraph V U}
    {𝒜 : Finset (Finset V)} {S : Finset V}
    (hS : G.IsSingleCComp S) (hnot : ∀ A ∈ 𝒜, ¬ (S ⊆ A)) :
    ¬ QGIdentifiable G 𝒜 S := by
  intro hgid
  rcases hS.1 with ⟨v₀, hv₀S⟩
  let D : ObsDomain V := case2Dom S
  have hDom_pos : ∀ {v}, v ∈ S → D.Dom v = Bool := fun hv => by dsimp only [D, case2Dom]; exact if_pos hv
  have hDom_neg : ∀ {v}, v ∉ S → D.Dom v = Unit := fun hv => by dsimp only [D, case2Dom]; exact if_neg hv
  let valS : ObsAssign D → V → Bool := fun obs v =>
    if hv : v ∈ S then cast (hDom_pos hv) (obs v) else false
  let c : ℝ := 1 / 2
  let coeff (signNeg : Bool) (v : V) : ℝ :=
    if signNeg ∧ v = v₀ then -c else c
  let mkModel (signNeg : Bool) : CausalModel G D :=
    { DomU := fun _ => Bool
      finU := fun _ => inferInstance
      decU := fun _ => inferInstance
      nonemptyU := fun _ => ⟨false⟩
      pU := fun _ _ => 1 / 2
      pU_nonneg := fun _ _ => by norm_num
      pU_sum_one := fun _ => by simp
      pV := fun v obs lat =>
        if v ∈ S then
          ((1 : ℝ) / 2) * (1 + coeff signNeg v * chi (valS obs v) *
            ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u))
        else 1
      pV_nonneg := fun v obs lat => by
        split_ifs with hv
        · have hprod := prod_chi_eq_pm_one ((G.uIn S).filter (fun u => G.uHasChild u v)) lat
          have hcv : coeff signNeg v = 1 / 2 ∨ coeff signNeg v = -(1 / 2) := by
            dsimp only [coeff, c]; split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          rcases hprod with hp | hp <;> rcases hcv with hc | hc <;>
            · rw [hp, hc]; cases valS obs v <;> norm_num [chi]
        · norm_num
      pV_local := fun v obs₁ obs₂ lat₁ lat₂ hv _ hlat => by
        split_ifs with hvS
        · have hval : valS obs₁ v = valS obs₂ v := by simp [valS, hvS, hv]
          rw [hval]
          congr 3
          apply Finset.prod_congr rfl
          intro u hu
          rw [hlat u (Finset.mem_filter.mp hu).2]
        · rfl
      pV_sum_one := fun v obs lat => by
        by_cases hvS : v ∈ S
        · let e : D.Dom v ≃ Bool := Equiv.cast (hDom_pos hvS)
          rw [Fintype.sum_equiv e _ (fun b : Bool =>
              ((1 : ℝ) / 2) * (1 + coeff signNeg v * chi b *
                ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)))]
          · rw [Fintype.sum_bool]; dsimp only [chi]; norm_num; ring
          · intro x
            simp only [if_pos hvS, valS, dif_pos hvS, Function.update_self, e, Equiv.cast_apply]
        · let e : D.Dom v ≃ Unit := Equiv.cast (hDom_neg hvS)
          rw [Fintype.sum_equiv e _ (fun _ : Unit => (1 : ℝ))]
          · simp
          · intro x; simp [if_neg hvS] }
  have hpos : ∀ sn : Bool, (mkModel sn).IsPositive := by
    intro sn obs
    unfold CausalModel.Pobs CausalModel.Q
    apply Finset.sum_pos
    · intro lat _
      apply mul_pos
      · apply Finset.prod_pos
        intro v _
        dsimp only [mkModel]
        split_ifs with hv
        · have hprod := prod_chi_eq_pm_one ((G.uIn S).filter (fun u => G.uHasChild u v)) lat
          have hcv : coeff sn v = 1 / 2 ∨ coeff sn v = -(1 / 2) := by
            dsimp only [coeff, c]; split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          rcases hprod with hp | hp <;> rcases hcv with hc | hc <;>
            · rw [hp, hc]; cases valS obs v <;> norm_num [chi]
        · norm_num
      · apply Finset.prod_pos; intro _ _; norm_num
    · exact Finset.univ_nonempty
  -- Walsh-Hadamard expectation lemma
  have hexp : ∀ T : Finset V, T ⊆ S →
      (∑ lat : (U → Bool),
        (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)) *
        (∏ _u : U, ((1 : ℝ) / 2))) =
      if T = ∅ ∨ T = S then 1 else 0 := by
    intro T hTS
    have hswap : ∀ lat : (U → Bool),
        (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)) =
        ∏ u : U,
          (if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then chi (lat u) else 1) := by
      intro lat
      have hstep1 : (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)) =
          ∏ v ∈ T, ∏ u : U, (if u ∈ G.uIn S ∧ G.uHasChild u v then chi (lat u) else 1) := by
        apply Finset.prod_congr rfl
        intro v _
        rw [← Finset.prod_filter]
        congr 1; ext u; simp
      rw [hstep1, Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro u _
      by_cases hu : u ∈ G.uIn S
      · have hsub_pair : (T.filter (fun v => G.uHasChild u v)) =
            ({G.uChild₁ u, G.uChild₂ u} : Finset V).filter (fun v => v ∈ T) := by
          ext v; constructor
          · intro h; rcases Finset.mem_filter.mp h with ⟨hvT, hch⟩
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_insert.mpr (hch.imp Eq.symm (fun h => Finset.mem_singleton.mpr h.symm)), hvT⟩
          · intro h; rcases Finset.mem_filter.mp h with ⟨hch, hvT⟩
            rcases Finset.mem_insert.mp hch with rfl | h2
            · exact Finset.mem_filter.mpr ⟨hvT, Or.inl rfl⟩
            · exact Finset.mem_filter.mpr ⟨hvT, Or.inr (Finset.mem_singleton.mp h2).symm⟩
        have h1 : (∏ v ∈ T, if u ∈ G.uIn S ∧ G.uHasChild u v then chi (lat u) else 1) =
            ∏ v ∈ T.filter (fun v => G.uHasChild u v), chi (lat u) := by
          rw [← Finset.prod_filter]
          congr 1; ext v; simp [hu]
        rw [h1, hsub_pair, Finset.filter_insert, Finset.filter_singleton]
        by_cases h1T : G.uChild₁ u ∈ T <;> by_cases h2T : G.uChild₂ u ∈ T
        · simp [h1T, h2T, hu, G.uChild_ne u]; cases lat u <;> simp [chi]
        · simp [h1T, h2T, hu]
        · simp [h1T, h2T, hu]
        · simp [h1T, h2T, hu]
      · simp [hu]
    simp_rw [hswap, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (u : U) (b : Bool) =>
      (if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then chi b else 1) * ((1 : ℝ) / 2))]
    have hfac : ∀ u : U,
        (∑ b : Bool, (if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then chi b else 1) *
          ((1 : ℝ) / 2)) =
        if u ∈ G.uIn S ∧ (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) then 0 else 1 := by
      intro u
      split_ifs
      · exact sum_chi_mul_half
      · simp
    simp_rw [hfac]
    split_ifs with htriv
    · apply Finset.prod_eq_one
      intro u _
      rw [if_neg]
      rintro ⟨hu, hcross⟩
      rcases htriv with rfl | rfl
      · simp at hcross
      · have h12 := (Finset.mem_filter.mp hu).2
        simp [h12.1, h12.2] at hcross
    · push_neg at htriv
      have hTne : T.Nonempty := htriv.1
      have hSTne : (S \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact htriv.2 (Finset.Subset.antisymm hTS (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rcases hTne with ⟨x, hxT⟩
      rcases hSTne with ⟨y, hyST⟩
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hyST).1
      have hyT : y ∉ T := (Finset.mem_sdiff.mp hyST).2
      have hpath := G.isConnectedBy_uIn_of_isSingleCComp hS x (hTS hxT) y hyS
      have hcross_ex : ∀ z, Relation.ReflTransGen (G.edgeAdj (G.uIn S) S) x z → z ∉ T →
          ∃ u ∈ G.uIn S, (G.uChild₁ u ∈ T ↔ ¬ G.uChild₂ u ∈ T) := by
        intro z hp
        induction hp with
        | refl => intro hxNot; exact absurd hxT hxNot
        | @tail a b _ hab ih =>
          intro hbT
          by_cases haT : a ∈ T
          · rcases hab with ⟨_, _, u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨u, hu, by simp [haT, hbT]⟩
            · exact ⟨u, hu, by simp [haT, hbT]⟩
          · exact ih haT
      rcases hcross_ex y hpath hyT with ⟨u, hu, hcross⟩
      exact Finset.prod_eq_zero (Finset.mem_univ u) (if_pos ⟨hu, hcross⟩)
  -- Closed-form expansion of Q[A] for `mkModel sn`
  have hQ_formula : ∀ (sn : Bool) (A : Finset V) (obs : ObsAssign D),
      (mkModel sn).Q A obs =
        ((1 : ℝ) / 2) ^ (A ∩ S).card *
          (1 + if S ⊆ A then ∏ v ∈ S, (coeff sn v * chi (valS obs v)) else 0) := by
    intro sn A obs
    unfold CausalModel.Q
    have hprod_inter : ∀ lat : (U → Bool),
        (∏ v ∈ A, (mkModel sn).pV v obs lat) =
        ((1 : ℝ) / 2) ^ (A ∩ S).card *
          ∑ T ∈ (A ∩ S).powerset,
            (∏ v ∈ T, (coeff sn v * chi (valS obs v))) *
            (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)) := by
      intro lat
      have h1 : (∏ v ∈ A, (mkModel sn).pV v obs lat) =
          ∏ v ∈ A ∩ S, (mkModel sn).pV v obs lat :=
        (Finset.prod_subset Finset.inter_subset_left (fun v hvA hvAS => by
          have hvS : v ∉ S := fun h => hvAS (Finset.mem_inter.mpr ⟨hvA, h⟩)
          simp [mkModel, hvS])).symm
      rw [h1]
      have h2 : (∏ v ∈ A ∩ S, (mkModel sn).pV v obs lat) =
          ∏ v ∈ A ∩ S, (((1 : ℝ) / 2) *
            ((coeff sn v * chi (valS obs v)) *
              (∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)) + 1)) := by
        apply Finset.prod_congr rfl
        intro v hv
        simp only [mkModel, if_pos (Finset.mem_inter.mp hv).2, add_comm]
      rw [h2, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro T _
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    simp_rw [hprod_inter, mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hT_eval : ∀ T ∈ (A ∩ S).powerset,
        (∑ lat : (U → Bool),
          (∏ v ∈ T, coeff sn v * chi (valS obs v)) *
          (∏ v ∈ T, ∏ u ∈ (G.uIn S).filter (fun u => G.uHasChild u v), chi (lat u)) *
          ∏ _u : U, ((1 : ℝ) / 2)) =
        if T = ∅ ∨ T = S then ∏ v ∈ T, (coeff sn v * chi (valS obs v)) else 0 := by
      intro T hT
      have hTS : T ⊆ S := Finset.Subset.trans (Finset.mem_powerset.mp hT) Finset.inter_subset_right
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hexp T hTS]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hT_eval]
    have hSne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS.1
    by_cases hSA : S ⊆ A
    · rw [if_pos hSA]
      have hAS : S ∈ (A ∩ S).powerset := Finset.mem_powerset.mpr (Finset.subset_inter hSA Finset.Subset.rfl)
      have h0 : (∅ : Finset V) ∈ (A ∩ S).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ h0, if_pos (Or.inl rfl), Finset.prod_empty]
      have hS_er : S ∈ (A ∩ S).powerset.erase ∅ := Finset.mem_erase.mpr ⟨hSne, hAS⟩
      rw [← Finset.add_sum_erase _ _ hS_er, if_pos (Or.inr rfl)]
      have hrest : ∑ T ∈ ((A ∩ S).powerset.erase ∅).erase S,
          (if T = ∅ ∨ T = S then ∏ v ∈ T, coeff sn v * chi (valS obs v) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hneS : T ≠ S := (Finset.mem_erase.mp hT).1
        have hne0 : T ≠ ∅ := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
        rw [if_neg (by tauto)]
      rw [hrest, add_zero]
    · rw [if_neg hSA, add_zero]
      have h0 : (∅ : Finset V) ∈ (A ∩ S).powerset := Finset.empty_mem_powerset _
      rw [Finset.sum_eq_single ∅]
      · simp
      · intro T hT hne0
        rw [if_neg]
        rintro (rfl | rfl)
        · exact hne0 rfl
        · exact hSA (Finset.Subset.trans (Finset.mem_powerset.mp hT) Finset.inter_subset_left)
      · intro h; exact absurd h0 h
  -- Both models agree on every A ∈ 𝒜 (since ¬ S ⊆ A)
  have hagree : ∀ A ∈ 𝒜, ∀ obs, (mkModel false).Q A obs = (mkModel true).Q A obs := by
    intro A hA obs
    rw [hQ_formula false A obs, hQ_formula true A obs, if_neg (hnot A hA), if_neg (hnot A hA)]
  -- Yet they disagree on Q[S] at obs₀ (all false on S)!
  let obs₀ : ObsAssign D := fun v =>
    if hv : v ∈ S then cast (hDom_pos hv).symm false else cast (hDom_neg hv).symm ()
  have hval0 : ∀ v ∈ S, valS obs₀ v = false := by
    intro v hv; simp [valS, obs₀, hv]
  have hdiff := hgid D (mkModel false) (mkModel true) (hpos false) (hpos true) hagree obs₀
  rw [hQ_formula false S obs₀, hQ_formula true S obs₀] at hdiff
  simp only [Finset.Subset.rfl, ↓reduceIte] at hdiff
  have hprod_f : ∏ v ∈ S, coeff false v * chi (valS obs₀ v) = ((1 : ℝ) / 2) ^ S.card := by
    have h1 : ∀ v ∈ S, coeff false v * chi (valS obs₀ v) = (1 : ℝ) / 2 := by
      intro v hv; simp [coeff, c, hval0 v hv, chi]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
  have hprod_t : ∏ v ∈ S, coeff true v * chi (valS obs₀ v) = -(((1 : ℝ) / 2) ^ S.card) := by
    rw [← Finset.mul_prod_erase S _ hv₀S]
    have h0 : coeff true v₀ * chi (valS obs₀ v₀) = -((1 : ℝ) / 2) := by
      simp [coeff, c, hval0 v₀ hv₀S, chi]
    have hrest : ∀ v ∈ S.erase v₀, coeff true v * chi (valS obs₀ v) = (1 : ℝ) / 2 := by
      intro v hv
      have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
      simp [coeff, c, hne, hval0 v hvS, chi]
    rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem hv₀S]
    have hpos_card : 1 ≤ S.card := Finset.card_pos.mpr hS.1
    rw [neg_mul, ← pow_succ', Nat.sub_add_cancel hpos_card]
  rw [hprod_f, hprod_t] at hdiff
  have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ S.card := by positivity
  have hpow_inter : (0 : ℝ) < ((1 : ℝ) / 2) ^ (S ∩ S).card := by positivity
  nlinarith

end Case2

/-! ### 4. Theorem 1 of Kivva et al. (2022) -/

/-- **Theorem 1 (Kivva et al. 2022)**:
    For a single c-component `S`, `Q[S]` is g-identifiable from `(𝒜, G)` under positivity `𝕄⁺(G)`
    if and only if there exists `A ∈ 𝒜` with `S ⊆ A` and `ID_Single_In G A S = true`. -/
theorem thm_main_kivva {G : SemiMarkovianGraph V U} {𝒜 : Finset (Finset V)} {S : Finset V}
    (hS : G.IsSingleCComp S) :
    QGIdentifiable G 𝒜 S ↔ ∃ A ∈ 𝒜, ID_Single_In G A S = true := by
  constructor
  · intro hgid
    by_contra hno
    push_neg at hno
    have hfalse : ∀ A ∈ 𝒜, ID_Single_In G A S = false := fun A hA =>
      Bool.eq_false_iff.mpr (hno A hA)
    by_cases hsup : (𝒜.filter (fun A => S ⊆ A)).Nonempty
    · apply not_QGIdentifiable_of_cforests hS hsup
      · intro A hA
        have hA_in : A ∈ 𝒜 := (Finset.mem_filter.mp hA).1
        have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
        exact exists_cforest_of_ID_Single_In_false hSA hS (hfalse A hA_in)
      · exact hgid
    · rw [Finset.not_nonempty_iff_eq_empty] at hsup
      have hnot : ∀ A ∈ 𝒜, ¬ (S ⊆ A) := by
        intro A hA hSA
        have : A ∈ 𝒜.filter (fun A => S ⊆ A) := Finset.mem_filter.mpr ⟨hA, hSA⟩
        rw [hsup] at this
        simp at this
      exact not_QGIdentifiable_of_all_not_subset hS hnot hgid
  · rintro ⟨A, hA, hid⟩ D M₁ M₂ hpos₁ hpos₂ heq
    exact ID_Single_In_sound hS hid hpos₁ hpos₂ (heq A hA)

lemma GID_Single_iff_QGIdentifiable {G : SemiMarkovianGraph V U} {𝒜 : Finset (Finset V)}
    {S : Finset V} (hS : G.IsSingleCComp S) :
    GID_Single G 𝒜 S = true ↔ QGIdentifiable G 𝒜 S := by
  rw [thm_main_kivva hS]
  simp [GID_Single]

/-! ### 5. Lemmas for Proposition 3 (Appendix B of Kivva et al. 2022 & Huang-Valtorta 2008) -/

/-- Deleting an outgoing directed edge `(x₁, z)` with `x₁ ∈ S` does NOT change `ancIn T S`
    for any `T ⊇ S`! -/
lemma ancIn_eraseDirEdge_from_S (G : SemiMarkovianGraph V U) {S T : Finset V} {x₁ z : V}
    (hx₁ : x₁ ∈ S) (hST : S ⊆ T) :
    (G.eraseDirEdge x₁ z).ancIn T S = G.ancIn T S := by
  ext v
  rw [(G.eraseDirEdge x₁ z).mem_ancIn_iff, G.mem_ancIn_iff]
  constructor
  · rintro ⟨y, hy, hvT, hpath⟩
    exact ⟨y, hy, hvT, Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) v y hpath⟩
  · rintro ⟨y, hy, hvT, hpath⟩
    refine Relation.ReflTransGen.head_induction_on hpath (fun hvT' => ⟨y, hy, hvT', Relation.ReflTransGen.refl⟩) ?_ hvT
    intro a b hab _ ih _
    by_cases haS : a ∈ S
    · exact ⟨a, Finset.mem_inter.mpr ⟨haS, hab.1⟩, hab.1, Relation.ReflTransGen.refl⟩
    · rcases ih hab.2.1 with ⟨y', hy', _, hpath'⟩
      have hne : a ≠ x₁ := fun h => haS (h ▸ hx₁)
      exact ⟨y', hy', hab.1,
        Relation.ReflTransGen.head ⟨hab.1, hab.2.1, hab.2.2, fun h => hne h.1⟩ hpath'⟩

/-- Deleting a directed edge `(x₁, z)` with `x₁ ∈ S` does NOT change `ID_Single_In G A S`. -/
lemma ID_Single_In_eraseDirEdge_from_S (G : SemiMarkovianGraph V U) {A S : Finset V} {x₁ z : V}
    (hx₁ : x₁ ∈ S) :
    ID_Single_In (G.eraseDirEdge x₁ z) A S = ID_Single_In G A S := by
  by_cases hSA : S ⊆ A
  · have hstep : ∀ T, S ⊆ T → idStep (G.eraseDirEdge x₁ z) S T = idStep G S T := by
      intro T hST
      unfold idStep
      rw [ancIn_eraseDirEdge_from_S G hx₁ hST]
      -- Bidirected edges are identical in G and G.eraseDirEdge x₁ z!
      rfl
    have hiter : ∀ n, (idStep (G.eraseDirEdge x₁ z) S)^[n] A = (idStep G S)^[n] A := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hstep _ (subset_idStep_iterate G hSA n)
    simp [ID_Single_In, hSA, hiter]
  · simp [ID_Single_In, hSA]

/-! ### 5. Proposition 3 (Ancestral Reduction — Bug-Free Same-Graph Perturbation!) -/

/-- Helper: `M.QXY Y X obs ≤ 1` for every model `M` and disjoint `X, Y`. -/
lemma CausalModel.QXY_le_one {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {X Y : Finset V} (hXY : Disjoint X Y) (obs : ObsAssign D) :
    M.QXY Y X obs ≤ 1 := by
  -- Summing QXY Y X over Y gives QXY ∅ X = Q ∅ = 1, and every term is ≥ 0!
  have hsum_one : CausalModel.sumOver Y (M.QXY Y X) obs = 1 := by
    have hanc : G.IsAncestralIn ∅ (Finset.univ \ X) := ⟨Finset.empty_subset _, fun _ _ _ h => by simp at h⟩
    have h1 : CausalModel.sumOver Y (M.QXY Y X) obs =
        CausalModel.sumOver (Finset.univ \ X) (M.Q (Finset.univ \ X)) obs := by
      have hdisj : Disjoint Y (Finset.univ \ (Y ∪ X)) := by
        rw [Finset.disjoint_right]; intro v hv; simp at hv; exact hv.1
      have hunion : Y ∪ (Finset.univ \ (Y ∪ X)) = Finset.univ \ X := by
        ext v; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
        constructor
        · rintro (hvY | ⟨_, hvX⟩)
          · exact Finset.disjoint_right.mp hXY hvY
          · exact hvX
        · intro hvX
          by_cases hvY : v ∈ Y
          · exact Or.inl hvY
          · exact Or.inr ⟨hvY, hvX⟩
      -- Prove via `sumOver_union` directly!
      have hsumOver_union : ∀ (Z₁ Z₂ : Finset V), Disjoint Z₁ Z₂ →
          ∀ (f : ObsAssign D → ℝ) (o : ObsAssign D),
            CausalModel.sumOver (Z₁ ∪ Z₂) f o =
              CausalModel.sumOver Z₁ (fun o' => CausalModel.sumOver Z₂ f o') o := by
        intro Z₁ Z₂ hd f o
        induction Z₁ using Finset.induction_on generalizing f o with
        | empty => rw [Finset.empty_union, CausalModel.sumOver_empty]
        | @insert a s has ih =>
          have haZ₂ : a ∉ Z₂ := Finset.disjoint_left.mp hd (Finset.mem_insert_self a s)
          have ha_union : a ∉ s ∪ Z₂ := by simp [has, haZ₂]
          have hd' : Disjoint s Z₂ := Disjoint.mono_left (Finset.subset_insert a s) hd
          rw [Finset.insert_union, CausalModel.sumOver_insert ha_union, CausalModel.sumOver_insert has,
              ih hd' (fun o' => ∑ val : D.Dom a, f (Function.update o' a val)) o]
          apply CausalModel.sumOver_congr
          intro o' _
          unfold CausalModel.sumOver
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro val _
          refine Finset.sum_bij (fun o'' _ => Function.update o'' a val) ?_ ?_ ?_ ?_
          · intro o'' ho''
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho'' ⊢
            intro v hv
            by_cases hva : v = a
            · subst hva; simp
            · rw [Function.update_of_ne hva, Function.update_of_ne hva]; exact ho'' v hv
          · intro o₁ ho₁ o₂ ho₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho₁ ho₂
            funext v
            by_cases hva : v = a
            · rw [hva, ho₁ a haZ₂, ho₂ a haZ₂]
            · have := congr_fun heq v; simpa [Function.update_of_ne hva] using this
          · intro o'' ho''
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho''
            refine ⟨Function.update o'' a (o' a), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
              intro v hv
              by_cases hva : v = a
              · subst hva; simp
              · rw [Function.update_of_ne hva]
                have := ho'' v hv; rwa [Function.update_of_ne hva] at this
            · funext v
              by_cases hva : v = a
              · rw [hva]; have h1 := ho'' a haZ₂; simp at h1; simp [h1]
              · simp [Function.update_of_ne hva]
          · intro _ _; rfl
      have h2 := hsumOver_union Y (Finset.univ \ (Y ∪ X)) hdisj (M.Q (Finset.univ \ X)) obs
      rw [hunion] at h2
      rw [h2]
      unfold CausalModel.sumOver CausalModel.QXY
      apply Finset.sum_congr rfl
      intro o _
      congr 1; ext o'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hset : Finset.univ \ (Finset.univ \ (Y ∪ X)) = Y ∪ X := by ext v; simp
      rw [hset]
    rw [h1]
    have hmarg := M.Q_marginal_ancestral hanc obs
    rw [Finset.sdiff_empty, M.Q_empty] at hmarg
    exact hmarg
  rw [← hsum_one]
  unfold CausalModel.sumOver
  exact Finset.single_le_sum (fun o _ => M.QXY_nonneg Y X o) (by simp [AgreeOn])

/-- Summing `QXY Y X` over a single variable `y₁ ∈ Y` yields `QXY (Y.erase y₁) X`. -/
lemma CausalModel.sum_QXY_single {G : SemiMarkovianGraph V U} {D : ObsDomain V}
    (M : CausalModel G D) {X Y : Finset V} {y₁ : V} (hy₁ : y₁ ∈ Y) (hy₁X : y₁ ∉ X)
    (obs : ObsAssign D) :
    ∑ val : D.Dom y₁, M.QXY Y X (Function.update obs y₁ val) = M.QXY (Y.erase y₁) X obs := by
  simp_rw [M.QXY_eq_sumOver]
  have hsplit : Finset.univ \ (Y.erase y₁ ∪ X) = insert y₁ (Finset.univ \ (Y ∪ X)) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase,
      Finset.mem_insert, not_or, not_and]
    constructor
    · intro ⟨h1, hvX⟩
      by_cases hvy : v = y₁
      · exact Or.inl hvy
      · exact Or.inr ⟨fun hvY => h1 hvy hvY, hvX⟩
    · rintro (rfl | ⟨hvY, hvX⟩)
      · exact ⟨fun h _ => h rfl, hy₁X⟩
      · exact ⟨fun _ hvY' => hvY hvY', hvX⟩
  have hnotmem : y₁ ∉ Finset.univ \ (Y ∪ X) := by simp [hy₁]
  rw [hsplit, CausalModel.sumOver_insert hnotmem]
  -- Swap sumOver and ∑ val : D.Dom y₁
  unfold CausalModel.sumOver
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro val _
  have hy₁_nn : ¬ y₁ ∉ Y ∪ X := not_not.mpr (Finset.mem_union_left X hy₁)
  refine Finset.sum_bij (fun o _ => Function.update o y₁ (obs y₁)) ?_ ?_ ?_ ?_
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho ⊢
    intro v hv
    by_cases hvy : v = y₁
    · rcases hvy.symm with rfl; simp
    · rw [Function.update_of_ne hvy]
      have h1 := ho v hv
      rwa [Function.update_of_ne hvy] at h1
  · intro o₁ ho₁ o₂ ho₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho₁ ho₂
    funext v
    by_cases hvy : v = y₁
    · rcases hvy.symm with rfl
      have h1 := ho₁ y₁ hy₁_nn
      have h2 := ho₂ y₁ hy₁_nn
      simp only [Function.update_self] at h1 h2
      rw [h1, h2]
    · have := congr_fun heq v; simpa [Function.update_of_ne hvy] using this
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho
    refine ⟨Function.update o y₁ val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff]
      intro v hv
      by_cases hvy : v = y₁
      · rcases hvy.symm with rfl; simp
      · rw [Function.update_of_ne hvy, Function.update_of_ne hvy]; exact ho v hv
    · funext v
      by_cases hvy : v = y₁
      · rcases hvy.symm with rfl
        have h1 := ho y₁ hy₁_nn; simp [h1]
      · simp [Function.update_of_ne hvy]
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, AgreeOn, Finset.mem_sdiff] at ho
    congr 1; funext v
    by_cases hvy : v = y₁
    · rcases hvy.symm with rfl
      have h1 := ho y₁ hy₁_nn; simp only [Function.update_self] at h1; simp [h1]
    · simp [Function.update_of_ne hvy]

private def perturbDom (D : ObsDomain V) (y₂ : V) : ObsDomain V where
  Dom v := if v = y₂ then D.Dom y₂ × Bool else D.Dom v
  fin v := by by_cases h : v = y₂ <;> simp [h] <;> infer_instance
  dec v := by by_cases h : v = y₂ <;> simp [h] <;> infer_instance
  nonempty v := by
    by_cases h : v = y₂
    · simp [h]; exact ⟨D.nonempty y₂, ⟨false⟩⟩
    · simp [h]; exact D.nonempty v

/-- **Bug-Free Strengthened Lemma 3 (`not_GIdentifiable_erase_of_edge`)**:
    Suppose `X` and `Y` are disjoint, and `G.dir y₁ y₂` holds with `y₁, y₂ ∈ Y`.
    If `P_X(Y)` is NOT g-identifiable from `(𝒜, G)`, then `P_X(Y.erase y₁)` is NOT g-identifiable
    from `(𝒜, G)` — **directly on the SAME graph `G`, avoiding the flawed Lemma 2 of Kivva et al.!** -/
theorem not_GIdentifiable_erase_of_edge {G : SemiMarkovianGraph V U} {𝒜 : Finset (Finset V)}
    {X Y : Finset V} {y₁ y₂ : V}
    (hXY : Disjoint X Y) (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ Y) (hdir : G.dir y₁ y₂)
    (hnot : ¬ GIdentifiable G 𝒜 X Y) :
    ¬ GIdentifiable G 𝒜 X (Y.erase y₁) := by
  classical
  have hy₁₂ : y₁ ≠ y₂ := fun h => G.acyclic y₁ (Relation.TransGen.single (h ▸ hdir))
  have hy₁X : y₁ ∉ X := Finset.disjoint_right.mp hXY hy₁
  have hy₂X : y₂ ∉ X := Finset.disjoint_right.mp hXY hy₂
  -- Extract D, M₁, M₂ ∈ 𝕄⁺(G) agreeing on 𝒜 and disagreeing on QXY Y X at obs₀
  unfold GIdentifiable at hnot
  push_neg at hnot
  rcases hnot with ⟨D, M₁₀, M₂₀, hpos₁₀, hpos₂₀, hagree₀, obs₀, hneq₀⟩
  -- WLOG swap M₁₀, M₂₀ so that d₁ > d₂!
  have hordered : ∃ (M₁ M₂ : CausalModel G D),
      M₁.IsPositive ∧ M₂.IsPositive ∧
      (∀ A ∈ 𝒜, ∀ obs, M₁.Q A obs = M₂.Q A obs) ∧
      M₂.QXY Y X obs₀ < M₁.QXY Y X obs₀ := by
    rcases lt_or_gt_of_ne hneq₀ with hlt | hgt
    · exact ⟨M₂₀, M₁₀, hpos₂₀, hpos₁₀, fun A hA o => (hagree₀ A hA o).symm, hlt⟩
    · exact ⟨M₁₀, M₂₀, hpos₁₀, hpos₂₀, hagree₀, hgt⟩
  rcases hordered with ⟨M₁, M₂, hpos₁, hpos₂, hagree, hlt⟩
  set d₁ := M₁.QXY Y X obs₀
  set d₂ := M₂.QXY Y X obs₀
  have hd₂_pos : 0 < d₂ := M₂.QXY_pos_of_isPositive hpos₂ Y X obs₀
  have hd₁_le : d₁ ≤ 1 := M₁.QXY_le_one hXY obs₀
  let ε : ℝ := (d₁ - d₂) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < 1 := by dsimp only [ε]; linarith
  -- Perturbation kernel ψ : Bool → D.Dom y₁ → ℝ
  let ψ (k : Bool) (val₁ : D.Dom y₁) : ℝ :=
    if val₁ = obs₀ y₁ then (1 : ℝ) / 2
    else if k = false then ε else 1 - ε
  have hψ_pos : ∀ k val₁, 0 < ψ k val₁ := by
    intro k val₁; dsimp only [ψ]; split_ifs <;> linarith
  have hψ_sum : ∀ val₁, ∑ k : Bool, ψ k val₁ = 1 := by
    intro val₁; rw [Fintype.sum_bool]; dsimp only [ψ]; by_cases h : val₁ = obs₀ y₁ <;> simp [h] <;> norm_num
  -- Enlarged domain D': replace Dom y₂ with Dom y₂ × Bool
  let D' : ObsDomain V := perturbDom D y₂
  have hDom'_pos : ∀ {v}, v = y₂ → D'.Dom v = (D.Dom y₂ × Bool) := fun hv => by
    dsimp only [D', perturbDom]; exact if_pos hv
  have hDom'_neg : ∀ {v}, v ≠ y₂ → D'.Dom v = D.Dom v := fun hv => by
    dsimp only [D', perturbDom]; exact if_neg hv
  let proj : ObsAssign D' → ObsAssign D := fun obs' v =>
    if hv : v = y₂ then hv.symm ▸ (cast (hDom'_pos hv) (obs' v) : D.Dom y₂ × Bool).1
    else cast (hDom'_neg hv) (obs' v)
  let tag2 : ObsAssign D' → Bool := fun obs' =>
    (cast (hDom'_pos rfl) (obs' y₂) : D.Dom y₂ × Bool).2
  let mkPerturb (M : CausalModel G D) : CausalModel G D' :=
    { DomU := M.DomU
      finU := M.finU
      decU := M.decU
      nonemptyU := M.nonemptyU
      pU := M.pU
      pU_nonneg := M.pU_nonneg
      pU_sum_one := M.pU_sum_one
      pV := fun v obs' lat =>
        if v = y₂ then M.pV y₂ (proj obs') lat * ψ (tag2 obs') (proj obs' y₁)
        else M.pV v (proj obs') lat
      pV_nonneg := fun v obs' lat => by
        split_ifs
        · exact mul_nonneg (M.pV_nonneg _ _ _) (le_of_lt (hψ_pos _ _))
        · exact M.pV_nonneg _ _ _
      pV_local := fun v obs₁' obs₂' lat₁ lat₂ hv hdir' hlat => by
        have hproj_v : proj obs₁' v = proj obs₂' v := by
          dsimp only [proj]; split_ifs with h <;> simp [hv]
        have hproj_pa : ∀ w, G.dir w v → proj obs₁' w = proj obs₂' w := by
          intro w hw
          have hweq := hdir' w hw
          dsimp only [proj]; split_ifs with h <;> simp [hweq]
        split_ifs with hvy₂
        · rcases hvy₂.symm with rfl
          have htag : tag2 obs₁' = tag2 obs₂' := by simp [tag2, hv]
          have hy₁_eq : proj obs₁' y₁ = proj obs₂' y₁ := hproj_pa y₁ hdir
          rw [htag, hy₁_eq, M.pV_local y₂ (proj obs₁') (proj obs₂') lat₁ lat₂ hproj_v hproj_pa hlat]
        · exact M.pV_local v (proj obs₁') (proj obs₂') lat₁ lat₂ hproj_v hproj_pa hlat
      pV_sum_one := fun v obs' lat => by
        by_cases hvy₂ : v = y₂
        · rcases hvy₂.symm with rfl
          let e : D'.Dom y₂ ≃ D.Dom y₂ × Bool := Equiv.cast (hDom'_pos rfl)
          rw [Fintype.sum_equiv e _ (fun p : D.Dom y₂ × Bool =>
              M.pV y₂ (Function.update (proj obs') y₂ p.1) lat * ψ p.2 (proj obs' y₁))]
          · rw [Fintype.sum_prod_type]
            simp_rw [← Finset.mul_sum, hψ_sum, mul_one]
            exact M.pV_sum_one y₂ (proj obs') lat
          · intro val
            simp only [↓reduceIte]
            have hproj_upd : proj (Function.update obs' y₂ val) = Function.update (proj obs') y₂ (e val).1 := by
              funext w
              by_cases hw : w = y₂
              · rcases hw.symm with rfl; simp [proj, e]
              · simp [proj, hw, Function.update_of_ne hw]
            have htag_upd : tag2 (Function.update obs' y₂ val) = (e val).2 := by
              simp [tag2, e]
            rw [hproj_upd, htag_upd, Function.update_of_ne hy₁₂]
        · let e : D'.Dom v ≃ D.Dom v := Equiv.cast (hDom'_neg hvy₂)
          rw [Fintype.sum_equiv e _ (fun val : D.Dom v => M.pV v (Function.update (proj obs') v val) lat)]
          · exact M.pV_sum_one v (proj obs') lat
          · intro val
            simp only [if_neg hvy₂]
            have hproj_upd : proj (Function.update obs' v val) = Function.update (proj obs') v (e val) := by
              funext w
              by_cases hwv : w = v
              · rcases hwv.symm with rfl; simp [proj, hvy₂, e]
              · by_cases hwy₂ : w = y₂
                · rcases hwy₂.symm with rfl; simp [proj, Function.update_of_ne hwv]
                · simp [proj, hwy₂, Function.update_of_ne hwv]
            rw [hproj_upd] }
  let M₁' := mkPerturb M₁
  let M₂' := mkPerturb M₂
  -- Formula for Q^{mkPerturb M}[A](obs')
  have hQ_pert : ∀ (M : CausalModel G D) (A : Finset V) (obs' : ObsAssign D'),
      (mkPerturb M).Q A obs' =
        (if y₂ ∈ A then ψ (tag2 obs') (proj obs' y₁) else 1) * M.Q A (proj obs') := by
    intro M A obs'
    unfold CausalModel.Q
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro lat _
    have hprod : ∏ v ∈ A, (mkPerturb M).pV v obs' lat =
        (if y₂ ∈ A then ψ (tag2 obs') (proj obs' y₁) else 1) * ∏ v ∈ A, M.pV v (proj obs') lat := by
      by_cases hy₂A : y₂ ∈ A
      · rw [if_pos hy₂A, ← Finset.mul_prod_erase A _ hy₂A, ← Finset.mul_prod_erase A _ hy₂A]
        have hrest : ∏ v ∈ A.erase y₂, (mkPerturb M).pV v obs' lat =
            ∏ v ∈ A.erase y₂, M.pV v (proj obs') lat := by
          apply Finset.prod_congr rfl
          intro v hv; simp [mkPerturb, (Finset.mem_erase.mp hv).1]
        rw [hrest]; simp [mkPerturb]; ring
      · rw [if_neg hy₂A, one_mul]
        apply Finset.prod_congr rfl
        intro v hv
        have hne : v ≠ y₂ := fun h => hy₂A (h ▸ hv)
        simp [mkPerturb, hne]
    rw [hprod]; ring
  have hpos1' : M₁'.IsPositive := by
    intro obs'
    unfold CausalModel.Pobs
    rw [hQ_pert M₁ Finset.univ obs', if_pos (Finset.mem_univ y₂)]
    exact mul_pos (hψ_pos _ _) (hpos₁ (proj obs'))
  have hpos2' : M₂'.IsPositive := by
    intro obs'
    unfold CausalModel.Pobs
    rw [hQ_pert M₂ Finset.univ obs', if_pos (Finset.mem_univ y₂)]
    exact mul_pos (hψ_pos _ _) (hpos₂ (proj obs'))
  have hagree' : ∀ A ∈ 𝒜, ∀ obs', M₁'.Q A obs' = M₂'.Q A obs' := by
    intro A hA obs'
    rw [hQ_pert M₁ A obs', hQ_pert M₂ A obs', hagree A hA (proj obs')]
  -- Lift obs₀ to obs₀' with tag2 obs₀' = false
  let obs₀' : ObsAssign D' := fun v =>
    if hv : v = y₂ then cast (hDom'_pos hv).symm (obs₀ y₂, false)
    else cast (hDom'_neg hv).symm (obs₀ v)
  have hproj₀ : proj obs₀' = obs₀ := by
    funext v; by_cases hv : v = y₂
    · rcases hv with rfl; simp [proj, obs₀']
    · simp [proj, obs₀', hv]
  have htag₀ : tag2 obs₀' = false := by simp [tag2, obs₀']
  -- Compute (mkPerturb M).QXY Y X obs' when tag2 obs' = false:
  have hQXY_Y : ∀ (M : CausalModel G D) (obs' : ObsAssign D'),
      (mkPerturb M).QXY Y X obs' = ψ (tag2 obs') (proj obs' y₁) * M.QXY Y X (proj obs') := by
    intro M obs'
    unfold CausalModel.QXY
    have hy₂_in : y₂ ∈ Finset.univ \ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y₂, hy₂X⟩
    have hterm : ∀ o' ∈ Finset.univ.filter (fun o' : ObsAssign D' => AgreeOn (Y ∪ X) o' obs'),
        (mkPerturb M).Q (Finset.univ \ X) o' =
          ψ (tag2 obs') (proj obs' y₁) * M.Q (Finset.univ \ X) (proj o') := by
      intro o' ho'
      have hag := (Finset.mem_filter.mp ho').2
      have ho2 : o' y₂ = obs' y₂ := hag y₂ (Finset.mem_union_left X hy₂)
      have ho1 : o' y₁ = obs' y₁ := hag y₁ (Finset.mem_union_left X hy₁)
      rw [hQ_pert M (Finset.univ \ X) o', if_pos hy₂_in]
      have ht : tag2 o' = tag2 obs' := by simp [tag2, ho2]
      have hp1 : proj o' y₁ = proj obs' y₁ := by simp [proj, hy₁₂, ho1]
      rw [ht, hp1]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun o' _ => proj o') ?_ ?_ ?_ ?_
    · intro o' ho'
      have hag := (Finset.mem_filter.mp ho').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      have hveq := hag v hv
      dsimp only [proj]; split_ifs <;> simp [hveq]
    · intro o₁' ho₁' o₂' ho₂' heq
      have hag₁ := (Finset.mem_filter.mp ho₁').2
      have hag₂ := (Finset.mem_filter.mp ho₂').2
      funext v
      by_cases hv : v = y₂
      · rcases hv.symm with rfl
        rw [hag₁ y₂ (Finset.mem_union_left X hy₂), hag₂ y₂ (Finset.mem_union_left X hy₂)]
      · have h1 := congr_fun heq v
        simp only [proj, dif_neg hv] at h1
        have hcast := congr_arg (cast (hDom'_neg hv).symm) h1
        simpa using hcast
    · intro o ho
      have hag := (Finset.mem_filter.mp ho).2
      refine ⟨fun v => if hv : v = y₂ then cast (hDom'_pos hv).symm (o y₂, tag2 obs')
                       else cast (hDom'_neg hv).symm (o v), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        have hveq := hag v hv
        by_cases hvy : v = y₂
        · rcases hvy.symm with rfl
          simp only [dite_true]
          have h1 : (o y₂, tag2 obs') = cast (hDom'_pos rfl) (obs' y₂) := by
            ext
            · simp [hveq, proj]
            · simp [tag2]
          rw [h1]; simp
        · simp only [dif_neg hvy]
          simp only [proj, dif_neg hvy] at hveq
          rw [hveq]; simp
      · funext v
        by_cases hvy : v = y₂
        · rcases hvy.symm with rfl; simp [proj]
        · simp [proj, hvy]
    · intro _ _; rfl
  -- Now compare M₁'.QXY (Y.erase y₁) X obs₀' vs M₂'.QXY (Y.erase y₁) X obs₀'
  have hexpand : ∀ (M : CausalModel G D),
      (mkPerturb M).QXY (Y.erase y₁) X obs₀' =
        ∑ val₁ : D.Dom y₁, ψ false val₁ * M.QXY Y X (Function.update obs₀ y₁ val₁) := by
    intro M
    rw [← (mkPerturb M).sum_QXY_single hy₁ hy₁X obs₀']
    let e : D'.Dom y₁ ≃ D.Dom y₁ := Equiv.cast (hDom'_neg hy₁₂)
    rw [Fintype.sum_equiv e _ (fun val₁ : D.Dom y₁ =>
        ψ false val₁ * M.QXY Y X (Function.update obs₀ y₁ val₁))]
    intro val'
    rw [hQXY_Y M (Function.update obs₀' y₁ val')]
    have htag : tag2 (Function.update obs₀' y₁ val') = false := by
      simp [tag2, Function.update_of_ne hy₁₂.symm, obs₀']
    have hproj : proj (Function.update obs₀' y₁ val') = Function.update obs₀ y₁ (e val') := by
      funext v
      by_cases hv1 : v = y₁
      · rcases hv1 with rfl; simp [proj, hy₁₂, e]
      · by_cases hv2 : v = y₂
        · rcases hv2 with rfl; simp [proj, Function.update_of_ne hv1, obs₀']
        · simp [proj, hv2, Function.update_of_ne hv1, obs₀']
    rw [htag, hproj, Function.update_self]
  -- Lower bound for M₁': ≥ (1/2) * d₁
  have hM1'_ge : (1 / 2 : ℝ) * d₁ ≤ M₁'.QXY (Y.erase y₁) X obs₀' := by
    rw [hexpand M₁]
    have hle := Finset.single_le_sum
      (f := fun val₁ => ψ false val₁ * M₁.QXY Y X (Function.update obs₀ y₁ val₁))
      (fun val₁ _ => mul_nonneg (le_of_lt (hψ_pos false val₁)) (M₁.QXY_nonneg Y X (Function.update obs₀ y₁ val₁)))
      (Finset.mem_univ (obs₀ y₁))
    simp only [ψ, if_pos rfl, Function.update_eq_self] at hle
    exact hle
  -- Upper bound for M₂': ≤ (1/2) * d₂ + ε < (1/2) * d₁
  have hM2'_lt : M₂'.QXY (Y.erase y₁) X obs₀' < (1 / 2 : ℝ) * d₁ := by
    rw [hexpand M₂, ← Finset.add_sum_erase _ _ (Finset.mem_univ (obs₀ y₁))]
    simp only [ψ, if_pos rfl, ↓reduceIte, Function.update_eq_self]
    have hrest_le : ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁),
        (if val₁ = obs₀ y₁ then (1 : ℝ) / 2 else ε) * M₂.QXY Y X (Function.update obs₀ y₁ val₁) ≤ ε := by
      have h1 : ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁),
          (if val₁ = obs₀ y₁ then (1 : ℝ) / 2 else ε) * M₂.QXY Y X (Function.update obs₀ y₁ val₁) =
          ε * ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁), M₂.QXY Y X (Function.update obs₀ y₁ val₁) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro val₁ hval₁
        rw [if_neg (Finset.mem_erase.mp hval₁).1]
      rw [h1]
      have hsum_le : ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁), M₂.QXY Y X (Function.update obs₀ y₁ val₁) ≤ 1 := by
        calc ∑ val₁ ∈ Finset.univ.erase (obs₀ y₁), M₂.QXY Y X (Function.update obs₀ y₁ val₁)
            ≤ ∑ val₁ : D.Dom y₁, M₂.QXY Y X (Function.update obs₀ y₁ val₁) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => M₂.QXY_nonneg Y X _)
          _ = M₂.QXY (Y.erase y₁) X obs₀ := M₂.sum_QXY_single hy₁ hy₁X obs₀
          _ ≤ 1 := M₂.QXY_le_one (Disjoint.mono_right (Finset.erase_subset y₁ Y) hXY) obs₀
      nlinarith
    change (1 / 2 : ℝ) * d₂ + _ < (1 / 2 : ℝ) * d₁
    dsimp only [ε] at hrest_le ⊢
    linarith
  -- Contradict `GIdentifiable G 𝒜 X (Y.erase y₁)`
  intro hgid'
  have heq' := hgid' D' M₁' M₂' hpos1' hpos2' hagree' obs₀'
  linarith

/-- **Proposition 3 (Kivva et al. 2022) — Bug-Free Proof**:
    For disjoint `X, Y ⊆ V`, `P_X(Y)` is g-identifiable from `(𝒜, G)` under positivity `𝕄⁺(G)`
    if and only if `Q[Anc_{G[V \ X]}(Y)]` is g-identifiable from `(𝒜, G)`. -/
theorem GIdentifiable_iff_Q_anc {G : SemiMarkovianGraph V U} {𝒜 : Finset (Finset V)}
    {X Y : Finset V} (hXY : Disjoint X Y) :
    GIdentifiable G 𝒜 X Y ↔ QGIdentifiable G 𝒜 (G.ancIn (Finset.univ \ X) Y) := by
  let W := G.ancIn (Finset.univ \ X) Y
  have hY_sub : Y ⊆ Finset.univ \ X := by
    intro y hy; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, Finset.disjoint_right.mp hXY hy⟩
  have hYW : Y ⊆ W := G.subset_ancIn hY_sub
  have hWX : Disjoint X W := by
    rw [Finset.disjoint_right]
    intro v hvW
    exact (Finset.mem_sdiff.mp (G.ancIn_subset _ _ hvW)).2
  constructor
  · -- Necessary direction: contrapositive using topological peeling + `not_GIdentifiable_erase_of_edge`!
    intro hgid
    by_contra hnotQ
    -- First, `¬ QGIdentifiable G 𝒜 W` implies `¬ GIdentifiable G 𝒜 (univ \ W) W`
    have hnot_W : ¬ GIdentifiable G 𝒜 (Finset.univ \ W) W := by
      rwa [← QGIdentifiable_iff_GIdentifiable]
    -- Also note `GIdentifiable G 𝒜 X Y ↔ GIdentifiable G 𝒜 (univ \ W) Y` because `QXY Y X = QXY Y (univ \ W)`!
    have hQXY_eq : ∀ (D : ObsDomain V) (M : CausalModel G D) (obs : ObsAssign D),
        M.QXY Y X obs = M.QXY Y (Finset.univ \ W) obs := by
      intro D M obs
      rw [M.QXY_eq_sumOver_anc hXY.symm obs]
      have hdisj_W : Disjoint Y (Finset.univ \ W) := by
        rw [Finset.disjoint_left]; intro y hy; simp [hYW hy]
      rw [M.QXY_eq_sumOver_anc hdisj_W obs]
      have hcompl : Finset.univ \ (Finset.univ \ W) = W := by ext v; simp
      rw [hcompl]
      -- ancIn W Y = W!
      have hancW : G.ancIn W Y = W := by
        apply Finset.Subset.antisymm (G.ancIn_subset W Y)
        intro v hvW
        rcases G.mem_ancIn_iff.mp hvW with ⟨y, hy, _, hpath⟩
        have hyY : y ∈ Y := (Finset.mem_inter.mp hy).1
        refine G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨hyY, hYW hyY⟩, hvW, ?_⟩
        have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn (Finset.univ \ X)) a b →
            b ∈ W → Relation.ReflTransGen (G.dirIn W) a b := by
          intro a b hp hbW
          refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
          intro p q hpq hqb ih
          have hqW : q ∈ W := by
            rcases G.mem_ancIn_iff.mp hbW with ⟨y', hy', _, hby'⟩
            exact G.mem_ancIn_iff.mpr ⟨y', hy', hpq.2.1, hqb.trans hby'⟩
          have hpW : p ∈ W := G.ancIn_closed hpq.1 hqW hpq.2.2
          exact Relation.ReflTransGen.head ⟨hpW, hqW, hpq.2.2⟩ ih
        exact hlift v y hpath (hYW hyY)
      rw [hancW]
    have hgid_W : GIdentifiable G 𝒜 (Finset.univ \ W) Y := by
      intro D M₁ M₂ h1 h2 heq obs
      rw [← hQXY_eq D M₁ obs, ← hQXY_eq D M₂ obs]
      exact hgid D M₁ M₂ h1 h2 heq obs
    -- Topological order L on W
    obtain ⟨L, hnodup, hmemL, hordL⟩ := G.exists_topo_list W
    have hpeel : ∀ (n : ℕ) (Y' : Finset V),
        (Y' \ Y).card = n → Y ⊆ Y' → Y' ⊆ W →
        (∀ w ∈ Y' \ Y, ∃ y ∈ Y, Relation.ReflTransGen (G.dirIn Y') w y) →
        ¬ GIdentifiable G 𝒜 (Finset.univ \ W) Y' →
        ¬ GIdentifiable G 𝒜 (Finset.univ \ W) Y := by
      intro n
      induction n with
      | zero =>
        intro Y' hcard hYY' _ _ hnot'
        have hEq : Y' = Y := Finset.Subset.antisymm
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)) hYY'
        rwa [← hEq]
      | succ n ih =>
        intro Y' hcard hYY' hY'W hreach hnot'
        have hne : (Y' \ Y).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨y₁, hy₁_diff, hy₁_min⟩ :=
          Finset.exists_min_image (Y' \ Y) (fun v => L.idxOf v) hne
        have hy₁_in : y₁ ∈ Y' := (Finset.mem_sdiff.mp hy₁_diff).1
        have hy₁_notY : y₁ ∉ Y := (Finset.mem_sdiff.mp hy₁_diff).2
        obtain ⟨y_end, hy_end, hpath₁⟩ := hreach y₁ hy₁_diff
        have hex_child : ∃ y₂ ∈ Y', G.dir y₁ y₂ := by
          rcases Relation.ReflTransGen.cases_head hpath₁ with rfl | ⟨z, h1z, _⟩
          · exact absurd hy_end hy₁_notY
          · exact ⟨z, h1z.2.1, h1z.2.2⟩
        rcases hex_child with ⟨y₂, hy₂_in, hdir₁₂⟩
        have hdisj' : Disjoint (Finset.univ \ W) Y' := by
          rw [Finset.disjoint_right]; intro v hv; simp [hY'W hv]
        have hnot_er := not_GIdentifiable_erase_of_edge hdisj' hy₁_in hy₂_in hdir₁₂ hnot'
        apply ih (Y'.erase y₁)
        · have hsdiff : (Y'.erase y₁) \ Y = (Y' \ Y).erase y₁ := by
            ext v; simp [Finset.mem_erase, Finset.mem_sdiff]; tauto
          rw [hsdiff, Finset.card_erase_of_mem hy₁_diff, hcard]; omega
        · intro y hy; exact Finset.mem_erase.mpr ⟨fun h => hy₁_notY (h ▸ hy), hYY' hy⟩
        · exact Finset.Subset.trans (Finset.erase_subset y₁ Y') hY'W
        · intro w hw
          have hw_ne : w ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).1
          have hw_Y' : w ∈ Y' := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2
          have hw_notY : w ∉ Y := (Finset.mem_sdiff.mp hw).2
          have hw_diff : w ∈ Y' \ Y := Finset.mem_sdiff.mpr ⟨hw_Y', hw_notY⟩
          obtain ⟨y, hyY, hpw⟩ := hreach w hw_diff
          have hlift : ∀ a, Relation.ReflTransGen (G.dirIn Y') a y →
              (a ∈ Y ∨ (a ∈ Y' \ Y ∧ L.idxOf y₁ < L.idxOf a)) →
              ∃ y' ∈ Y, Relation.ReflTransGen (G.dirIn (Y'.erase y₁)) a y' := by
            intro a hpa
            refine Relation.ReflTransGen.head_induction_on hpa
              (fun _ => ⟨y, hyY, Relation.ReflTransGen.refl⟩) ?_
            intro p q hpq _ ihp
            rintro (hpY | ⟨hp_diff, hp_gt⟩)
            · exact ⟨p, hpY, Relation.ReflTransGen.refl⟩
            · have hp_ne : p ≠ y₁ := fun h => by subst h; exact lt_irrefl _ hp_gt
              have hp_er : p ∈ Y'.erase y₁ := Finset.mem_erase.mpr ⟨hp_ne, hpq.1⟩
              by_cases hqY : q ∈ Y
              · have hq_er : q ∈ Y'.erase y₁ :=
                  Finset.mem_erase.mpr ⟨fun h => hy₁_notY (h ▸ hqY), hpq.2.1⟩
                exact ⟨q, hqY, Relation.ReflTransGen.single ⟨hp_er, hq_er, hpq.2.2⟩⟩
              · have hq_diff : q ∈ Y' \ Y := Finset.mem_sdiff.mpr ⟨hpq.2.1, hqY⟩
                have hp_idx : L.idxOf p < L.idxOf q := by
                  have hpL : p ∈ L := (hmemL p).mpr (hY'W hpq.1)
                  have hqL : q ∈ L := (hmemL q).mpr (hY'W hpq.2.1)
                  have hp_lt : L.idxOf p < L.length := List.idxOf_lt_length_iff.mpr hpL
                  have hq_lt : L.idxOf q < L.length := List.idxOf_lt_length_iff.mpr hqL
                  have hgetp : L[L.idxOf p] = p := List.getElem_idxOf hp_lt
                  have hgetq : L[L.idxOf q] = q := List.getElem_idxOf hq_lt
                  exact hordL (L.idxOf p) (L.idxOf q) hp_lt hq_lt (by rw [hgetp, hgetq]; exact hpq.2.2)
                have hq_gt : L.idxOf y₁ < L.idxOf q := lt_trans hp_gt hp_idx
                have hq_ne : q ≠ y₁ := fun h => by subst h; exact lt_irrefl _ hq_gt
                have hq_er : q ∈ Y'.erase y₁ := Finset.mem_erase.mpr ⟨hq_ne, hpq.2.1⟩
                obtain ⟨y', hy'Y, hpath_q⟩ := ihp (Or.inr ⟨hq_diff, hq_gt⟩)
                exact ⟨y', hy'Y, Relation.ReflTransGen.head ⟨hp_er, hq_er, hpq.2.2⟩ hpath_q⟩
          have hw_gt : L.idxOf y₁ < L.idxOf w := by
            have hle := hy₁_min w hw_diff
            have hne_idx : L.idxOf y₁ ≠ L.idxOf w := by
              intro heq
              have hy₁L : y₁ ∈ L := (hmemL y₁).mpr (hY'W hy₁_in)
              have hwL : w ∈ L := (hmemL w).mpr (hY'W hw_Y')
              have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hy₁L)
              have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hwL)
              have : y₁ = w := by rw [← h1, ← h2]; simp [heq]
              exact hw_ne this.symm
            omega
          exact hlift w hpw (Or.inr ⟨hw_diff, hw_gt⟩)
        · exact hnot_er
    -- Verify initial reachability invariant for Y' = W
    have hreach_W : ∀ w ∈ W \ Y, ∃ y ∈ Y, Relation.ReflTransGen (G.dirIn W) w y := by
      intro w hw
      have hwW : w ∈ W := (Finset.mem_sdiff.mp hw).1
      rcases G.mem_ancIn_iff.mp hwW with ⟨y, hy, _, hpath⟩
      have hyY : y ∈ Y := (Finset.mem_inter.mp hy).1
      refine ⟨y, hyY, ?_⟩
      have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn (Finset.univ \ X)) a b →
          b ∈ W → Relation.ReflTransGen (G.dirIn W) a b := by
        intro a b hp hbW
        refine Relation.ReflTransGen.head_induction_on hp Relation.ReflTransGen.refl ?_
        intro p q hpq hqb ih
        have hqW : q ∈ W := by
          rcases G.mem_ancIn_iff.mp hbW with ⟨y', hy', _, hby'⟩
          exact G.mem_ancIn_iff.mpr ⟨y', hy', hpq.2.1, hqb.trans hby'⟩
        have hpW : p ∈ W := G.ancIn_closed hpq.1 hqW hpq.2.2
        exact Relation.ReflTransGen.head ⟨hpW, hqW, hpq.2.2⟩ ih
      exact hlift w y hpath (hYW hyY)
    exact hpeel (W \ Y).card W rfl hYW Finset.Subset.rfl hreach_W hnot_W hgid_W
  · -- Sufficient direction: `QXY Y X = sumOver (W \ Y) (Q W)`!
    intro hQ D M₁ M₂ hpos₁ hpos₂ heq obs
    rw [M₁.QXY_eq_sumOver_anc hXY.symm obs, M₂.QXY_eq_sumOver_anc hXY.symm obs]
    exact CausalModel.sumOver_congr (fun o _ => hQ D M₁ M₂ hpos₁ hpos₂ heq o)

/-! ### 6. Theorem 2 of Kivva et al. (2022): Soundness & Completeness of `GID` -/

/-- **Theorem 2 (Kivva et al. 2022)**:
    Algorithm 2 (`GID`) is sound and complete for general identifiability under positivity `𝕄⁺(G)`:
    for any disjoint `X, Y ⊆ V`, `GID G 𝒜 X Y = true ↔ GIdentifiable G 𝒜 X Y`. -/
theorem GID_sound_and_complete {G : SemiMarkovianGraph V U} {𝒜 : Finset (Finset V)}
    {X Y : Finset V} (hXY : Disjoint X Y) :
    GID G 𝒜 X Y = true ↔ GIdentifiable G 𝒜 X Y := by
  rw [GIdentifiable_iff_Q_anc hXY, QGIdentifiable_iff_ccomps]
  simp only [GID, decide_eq_true_eq]
  apply forall₂_congr
  intro C hC
  exact GID_Single_iff_QGIdentifiable (G.ccomps_isSingleCComp hC)

end Causality

