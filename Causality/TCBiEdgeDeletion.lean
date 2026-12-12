import Causality.TCStrata

/-!
# Bidirected-Edge Deletion Monotonicity and `(dir + bi)`-Critical Reduction

Extends the directed edge-deletion reduction of `Causality.TCStrata` (`complete_of_edgeCritical_all`)
to **bidirected-edge deletion** on arbitrary semi-Markovian ADMGs `G : SemiMarkovianGraph V U`.

## Main results
* `delBiEdge G u₀`: deletes a single bidirected edge `u₀ : U` (`SemiMarkovianGraph V {u : U // u ≠ u₀}`).
* `liftModelOfDelBiEdge`: embeds any `CausalModel (delBiEdge G u₀) D` into `CausalModel G D` by
  assigning `u₀` a trivial `PUnit` latent domain (`pU u₀ () = 1`), preserving positivity and every
  query `Q[S]` / `QXY X Y` identically.
* `PGIdentifiable_of_delBiEdge`: bidirected-edge deletion preserves `PGIdentifiable` (all finite domains).
* `tcDerivable_cfactor_of_delBiEdge`: c-factor derivability survives bidirected-edge deletion
  (so `Miss` and `σ` never grow).
* `DirBiCritical`: a triple `(G, 𝒟, X, P)` is `(dir + bi)`-critical if deleting ANY single directed
  edge OR ANY single bidirected edge makes `(X, P)` TC-derivable.
* `complete_of_dirBiCritical_all`: general TC completeness on ALL semi-Markovian ADMGs reduces by
  strong induction on `edgeCount G + Fintype.card U` to `(dir + bi)`-critical triples!
-/

open scoped BigOperators Classical

namespace Causality
namespace TCBiEdgeDeletion

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness TCStrata

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Deleting a single bidirected edge -/

section DelBiEdge

/-- Delete a single bidirected edge `u₀ : U` from `G`, keeping all directed edges unchanged. -/
def delBiEdge (G : SemiMarkovianGraph V U) (u₀ : U) : SemiMarkovianGraph V {u : U // u ≠ u₀} where
  dir := G.dir
  decDir := G.decDir
  uChild₁ u := G.uChild₁ u.val
  uChild₂ u := G.uChild₂ u.val
  uChild_ne u := G.uChild_ne u.val
  acyclic := G.acyclic

/-- Latent domain type of `liftModelOfDelBiEdge M`: `PUnit` at `u₀`, `M.DomU ⟨u, h⟩` elsewhere. -/
def liftDomU {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) (u : U) : Type :=
  if h : u = u₀ then PUnit else M.DomU ⟨u, h⟩

private instance liftDomU_fintype {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) (u : U) : Fintype (liftDomU M u) := by
  unfold liftDomU; split_ifs <;> infer_instance

private instance liftDomU_decEq {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) (u : U) : DecidableEq (liftDomU M u) := by
  unfold liftDomU; split_ifs <;> infer_instance

/-- Lift any `CausalModel (delBiEdge G u₀) D` to `CausalModel G D` by giving `u₀` a trivial
1-point latent domain `PUnit` with `pU u₀ () = 1`. -/
def liftModelOfDelBiEdge {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) : CausalModel G D where
  DomU := liftDomU M
  finU u := liftDomU_fintype M u
  decU u := liftDomU_decEq M u
  nonemptyU u := by
    unfold liftDomU; split_ifs with h
    · exact ⟨PUnit.unit⟩
    · exact M.nonemptyU ⟨u, h⟩
  pU u l :=
    if h : u = u₀ then 1
    else M.pU ⟨u, h⟩ (cast (by simp [liftDomU, h]) l)
  pU_nonneg u l := by
    by_cases h : u = u₀
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact M.pU_nonneg ⟨u, h⟩ _
  pU_sum_one u := by
    by_cases h : u = u₀
    · subst h
      have hcard : Fintype.card (liftDomU M u) = 1 := by
        let e : liftDomU M u ≃ PUnit := Equiv.cast (by simp [liftDomU])
        rw [Fintype.card_congr e, Fintype.card_punit]
      simp only [↓reduceDIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard,
        Nat.cast_one]
    · let e : liftDomU M u ≃ M.DomU ⟨u, h⟩ := Equiv.cast (by simp [liftDomU, h])
      have hterm : ∀ l : liftDomU M u,
          (if h' : u = u₀ then (1 : ℝ) else M.pU ⟨u, h'⟩ (cast (by simp [liftDomU, h']) l)) =
          M.pU ⟨u, h⟩ (e l) := fun l => by simp [h, e]
      simp_rw [hterm]
      rw [Equiv.sum_comp e (M.pU ⟨u, h⟩)]
      exact M.pU_sum_one ⟨u, h⟩
  pV w o l := M.pV w o (fun u => cast (by simp [liftDomU, u.2]) (l u.val))
  pV_nonneg w o l := M.pV_nonneg w o _
  pV_local w o₁ o₂ l₁ l₂ hw hdir hlat := by
    refine M.pV_local w o₁ o₂ _ _ hw hdir (fun u hu => ?_)
    have h1 := hlat u.val hu
    exact congrArg (cast (by simp [liftDomU, u.2])) h1
  pV_sum_one w o l := M.pV_sum_one w o _

/-- Equivalence between latent assignments of `liftModelOfDelBiEdge M` and `M`. -/
private def liftLatEquiv {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) :
    (∀ u : U, (liftModelOfDelBiEdge M).DomU u) ≃ (∀ u : {u : U // u ≠ u₀}, M.DomU u) where
  toFun l u := cast (by simp [liftModelOfDelBiEdge, liftDomU, u.2]) (l u.val)
  invFun l u :=
    if h : u = u₀ then cast (by simp [liftModelOfDelBiEdge, liftDomU, h]) PUnit.unit
    else cast (by simp [liftModelOfDelBiEdge, liftDomU, h]) (l ⟨u, h⟩)
  left_inv l := by
    funext u
    by_cases h : u = u₀
    · subst h
      let e : (liftModelOfDelBiEdge M).DomU u ≃ PUnit := Equiv.cast (by simp [liftModelOfDelBiEdge, liftDomU])
      exact e.injective (Subsingleton.elim _ _)
    · simp [h, cast_cast]
  right_inv l := by
    funext u
    simp [u.2, cast_cast]

lemma liftModelOfDelBiEdge_Q {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) (S : Finset V) (o : ObsAssign D) :
    (liftModelOfDelBiEdge M).Q S o = M.Q S o := by
  unfold CausalModel.Q
  refine Fintype.sum_equiv (liftLatEquiv M) _ _ (fun l => ?_)
  refine congrArg ((∏ v ∈ S, M.pV v o (liftLatEquiv M l)) * ·) ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀)]
  have hu₀ : (liftModelOfDelBiEdge M).pU u₀ (l u₀) = 1 := by
    simp [liftModelOfDelBiEdge]
  rw [hu₀, one_mul]
  refine Finset.prod_bij (fun u hu => ⟨u, Finset.ne_of_mem_erase hu⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun u _ => ⟨u.val, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
    (fun u hu => ?_)
  have hne : u ≠ u₀ := Finset.ne_of_mem_erase hu
  simp only [liftModelOfDelBiEdge, liftLatEquiv, Equiv.coe_fn_mk, hne, ↓reduceDIte]; rfl

lemma liftModelOfDelBiEdge_pos {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    {M : CausalModel (delBiEdge G u₀) D} (hpos : M.IsPositive) :
    (liftModelOfDelBiEdge M).IsPositive := by
  intro obs
  unfold CausalModel.Pobs
  rw [liftModelOfDelBiEdge_Q]
  exact hpos obs

lemma liftModelOfDelBiEdge_QXY {G : SemiMarkovianGraph V U} {u₀ : U} {D : ObsDomain V}
    (M : CausalModel (delBiEdge G u₀) D) (X Y : Finset V) (obs : ObsAssign D) :
    (liftModelOfDelBiEdge M).QXY X Y obs = M.QXY X Y obs := by
  unfold CausalModel.QXY
  apply Finset.sum_congr rfl; intro o' _
  exact liftModelOfDelBiEdge_Q M _ o'

/-- **Bidirected-Edge Deletion Monotonicity (all finite domains):**
Identifiability in `G` implies identifiability in `delBiEdge G u₀`! -/
theorem PGIdentifiable_of_delBiEdge {G : SemiMarkovianGraph V U} (u₀ : U)
    {𝒟 : Finset (Finset V × Finset V)} {X Y : Finset V}
    (hid : PGIdentifiable G 𝒟 X Y) :
    PGIdentifiable (delBiEdge G u₀) 𝒟 X Y := by
  intro D M₁ M₂ h₁ h₂ heq obs
  have h1 := hid D (liftModelOfDelBiEdge M₁) (liftModelOfDelBiEdge M₂)
    (liftModelOfDelBiEdge_pos h₁) (liftModelOfDelBiEdge_pos h₂)
    (fun p hp o => by rw [liftModelOfDelBiEdge_QXY, liftModelOfDelBiEdge_QXY]; exact heq p hp o)
    obs
  rwa [liftModelOfDelBiEdge_QXY, liftModelOfDelBiEdge_QXY] at h1

/-- **C-factor derivability survives bidirected-edge deletion** (`Miss` never grows!). -/
theorem tcDerivable_cfactor_of_delBiEdge {G : SemiMarkovianGraph V U} (u₀ : U)
    {𝒟 : Finset (Finset V × Finset V)} (hDisj : ∀ p ∈ 𝒟, Disjoint p.1 p.2) {S : Finset V}
    (h : TCDerivable G 𝒟 S S) :
    TCDerivable (delBiEdge G u₀) 𝒟 S S :=
  (tc_complete_cfactor hDisj).mp
    (PGIdentifiable_of_delBiEdge u₀ ((tc_complete_cfactor hDisj).mpr h))

end DelBiEdge

/-! ### Part 2: `(dir + bi)`-Critical Reduction for ALL Semi-Markovian ADMGs -/

section DirBiCritical

/-- A triple `(G, 𝒟, X, P)` is **`(dir + bi)`-critical** if deleting ANY single directed edge
OR ANY single bidirected edge makes `(X, P)` TC-derivable! -/
def DirBiCritical (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X P : Finset V) : Prop :=
  EdgeCritical G 𝒟 X P ∧ ∀ u₀ : U, TCDerivable (delBiEdge G u₀) 𝒟 X P

/-- **General ADMG Completeness Reduces to `(dir + bi)`-Critical Triples:**
Fix a set `S ⊆ V` of free vertices (e.g. `S = Finset.univ` for full general TC completeness).
If TC is complete on all `(dir + bi)`-critical triples with `Miss ⊆ S` across all graphs on `V`,
then TC is complete on ALL semi-Markovian ADMGs on `V` with `Miss ⊆ S`! -/
theorem complete_of_dirBiCritical_all (S : Finset V)
    (hcrit : ∀ (U : Type) [Fintype U] [DecidableEq U] (G : SemiMarkovianGraph V U)
      (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V),
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → (∀ w, w ∉ S → TCDerivable G 𝒟 {w} {w}) →
      DirBiCritical G 𝒟 X P → ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P)) :
    ∀ (U : Type) [Fintype U] [DecidableEq U] (G : SemiMarkovianGraph V U)
      (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V),
      (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → (∀ w, w ∉ S → TCDerivable G 𝒟 {w} {w}) →
      ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) := by
  suffices h : ∀ n : ℕ, ∀ (U : Type) [Fintype U] [DecidableEq U] (G : SemiMarkovianGraph V U),
      edgeCount G + Fintype.card U = n →
      ∀ (𝒟 : Finset (Finset V × Finset V)) (X P : Finset V),
        (∀ p ∈ 𝒟, Disjoint p.1 p.2) → X ⊆ P → (∀ w, w ∉ S → TCDerivable G 𝒟 {w} {w}) →
        ¬ TCDerivable G 𝒟 X P → ¬ PGIdentifiable G 𝒟 X (Finset.univ \ P) from
    fun U _ _ G => h (edgeCount G + Fintype.card U) U G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U _ _ G hn 𝒟 X P hD hXP hS hnd hid
    by_cases hdir : EdgeCritical G 𝒟 X P
    · by_cases hbi : ∀ u₀ : U, TCDerivable (delBiEdge G u₀) 𝒟 X P
      · exact hcrit U G 𝒟 X P hD hXP hS ⟨hdir, hbi⟩ hnd hid
      · push Not at hbi
        obtain ⟨u₀, hnd'⟩ := hbi
        have hlt : edgeCount (delBiEdge G u₀) + Fintype.card {u : U // u ≠ u₀} < n := by
          have hed : edgeCount (delBiEdge G u₀) = edgeCount G := rfl
          have hcard : Fintype.card {u : U // u ≠ u₀} = Fintype.card U - 1 := by
            have h1 : Fintype.card {u : U // u = u₀} = 1 := Fintype.card_unique
            rw [Fintype.card_subtype_compl, h1]
          have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨u₀⟩
          omega
        exact ih _ hlt {u : U // u ≠ u₀} (delBiEdge G u₀) rfl 𝒟 X P hD hXP
          (fun w hw => tcDerivable_cfactor_of_delBiEdge u₀ hD (hS w hw))
          hnd' (PGIdentifiable_of_delBiEdge u₀ hid)
    · simp only [EdgeCritical, not_forall] at hdir
      obtain ⟨a, b, hab, hnd'⟩ := hdir
      have hlt : edgeCount (delEdge G a b) + Fintype.card U < n := by
        have := edgeCount_delEdge_lt hab; omega
      exact ih _ hlt U (delEdge G a b) rfl 𝒟 X P hD hXP
        (fun w hw => tcDerivable_cfactor_of_isDirSub (delEdge_isDirSub a b) hD (hS w hw))
        hnd' (PGIdentifiable_of_isDirSub (delEdge_isDirSub a b) hid)

end DirBiCritical

end TCBiEdgeDeletion
end Causality
