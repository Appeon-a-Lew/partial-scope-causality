import Causality.TCSingleInputSigmaOne

/-!
# Boundary Obstruction Dichotomy (O1)–(O4) for Single-Input σ = 1

Given a Markovian DAG `G`, free vertex `v`, and normalized (R4-reduced, canonical, `v`-reading)
single input `E = (X_E, P_E)` and target `T = (X_T, P_T)` with `¬ SingleDerives G v X_E P_E X_T P_T`,
define the intersection `R4`-component:
`B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v`, `W_B := B \ X_E`, `X_B := B ∩ X_E`.

This module proves **`boundary_obstruction_dichotomy`**: at least one of four structural
obstructions holds:
- **(O1)**: `∃ w ∈ W_B, w ∈ X_T` (`W_B ∩ X_T ≠ ∅`);
- **(O2)**: `∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u` (`ch(W_B) ∩ (P_T \ P_E) ≠ ∅`);
- **(O3)**: `∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b` (`pa(B) ∩ (W_E \ P_T) ≠ ∅`);
- **(O4)**: (O1)–(O3) all fail, AND after marginalizing `X' \ (X_B ∪ K)` via one `R1` step and
  applying `R4`, there exists `(X''', P''') ∈ SingleReach G v X_E P_E` such that:
  1. `X''' ⊆ P'''`, `B ⊆ P'''`, `X''' ∩ B = X_B`, `B ⊆ P_T`, `W_B ⊆ P_T \ X_T`,
     `∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B`,
  2. `P_out := P''' \ B` is nonempty, `K_out := X''' \ B ⊆ paSet G B` (**every** observed vertex
     outside `B` has a child in `B`!), and NO summed vertex outside `B` has an edge into `B`,
  3. There exist `w* ∈ W_B`, `a₀ ∈ P_out` with `G.dir w* a₀`, and `C := r4Comp G K_out P_out a₀`
     such that:
     - `a₀ ∈ C ⊆ P_out`,
     - `X_C := K_out ∩ C` is nonempty (and every `k ∈ X_C` has a child in `B`!),
     - `G.ancIn C X_C = C` (in particular, there is a directed path in `C` from `a₀` to `X_C`!),
     - NO `r4Adj` edge of `(K_out, P_out)` crosses between `C` and `P_out \ C`,
     - NO child `a ∈ C` of any `w ∈ W_B` lies in `P_T`!

Because `X_C ⊆ K` (zero non-`K` observed vertices in `C`), the rank-1 annihilation on `C` reduces
to a single binary channel `M[0, 0] > M[0, 1]` along one directed path from `a₀` to `X_C` inside `C`!
-/

open scoped BigOperators

namespace Causality
namespace TCBoundaryTheorem

open CausalModel GeneralizedQ PartialScope TransferCalculus TCCompleteness
open TCSupport TCSigmaOneDisjunction TCSingleInputSigmaOne

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

section Dichotomy

variable (G : SemiMarkovianGraph V U)

/-- Helper: `SingleReach` is closed under `R1 + canon_down` followed by `R4` (one `Safe-R1 + R4` step). -/
lemma singleReach_safeR1_r4 {v : V} {X_E P_E X P X_B : Finset V}
    (hreach : SingleReach G v X_E P_E X P) (hXP : X ⊆ P) (hXB : X_B ⊆ X)
    (hv : v ∈ G.ancIn P X_B) :
    let P₁ := G.ancIn P X_B
    let X₁ := X ∩ P₁
    let P₂ := r4Comp G X₁ P₁ v
    let X₂ := X₁ ∩ P₂
    SingleReach G v X_E P_E X₂ P₂ := by
  intro P₁ X₁ P₂ X₂
  have h1 : SingleReach G v X_E P_E X₁ P₁ := by
    have hX1X : X₁ ⊆ X := Finset.inter_subset_left
    have hanc : G.ancIn P X₁ = P₁ := by
      apply Finset.Subset.antisymm
      · intro w hw
        rcases G.mem_ancIn_iff.mp hw with ⟨y, hy, _, hpath⟩
        have hyP1 : y ∈ P₁ := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).2
        have hlift : ∀ a, Relation.ReflTransGen (G.dirIn P) a y → a ∈ P₁ := by
          intro a hp
          refine Relation.ReflTransGen.head_induction_on hp hyP1 ?_
          intro p q hpq _ ih
          exact G.ancIn_closed hpq.1 ih hpq.2.2
        exact hlift w hpath
      · exact G.ancIn_mono_right P (fun w hw =>
          Finset.mem_inter.mpr ⟨hXB hw, G.subset_ancIn (hXB.trans hXP) hw⟩)
    rw [← hanc]
    exact SingleReach.r1_canon hreach hX1X (hanc ▸ hv)
  exact SingleReach.r4_step h1

/-- **Boundary Obstruction Dichotomy (O1)–(O4):**
If `E = (X_E, P_E)` and `T = (X_T, P_T)` are canonical, R4-reduced, `v`-reading, and
`¬ SingleDerives G v X_E P_E X_T P_T`, then at least one of (O1), (O2), (O3), or (O4) holds! -/
theorem boundary_obstruction_dichotomy {v : V} {X_E P_E X_T P_T : Finset V}
    (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hvE : v ∈ P_E) (hvT : v ∈ P_T)
    (hcanE : G.ancIn P_E X_E = P_E) (hcanT : G.ancIn P_T X_T = P_T)
    (hr4E : r4Comp G X_E P_E v = P_E)
    (hnot : ¬ SingleDerives G v X_E P_E X_T P_T) :
    let B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
    let W_B := B \ X_E
    let X_B := B ∩ X_E
    -- (O1): `W_B ∩ X_T ≠ ∅`
    (∃ w ∈ W_B, w ∈ X_T) ∨
    -- (O2): `ch(W_B) ∩ (P_T \ P_E) ≠ ∅`
    (∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u) ∨
    -- (O3): `pa(B) ∩ (W_E \ P_T) ≠ ∅`
    (∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b) ∨
    -- (O4): reduced `(X''', P''') ∈ SingleReach` where EVERY observed node outside `B` is in `pa(B)`!
    (∃ X''' P''' : Finset V,
      SingleReach G v X_E P_E X''' P''' ∧
      X''' ⊆ P''' ∧
      r4Comp G X''' P''' v = P''' ∧
      B ⊆ P''' ∧
      X''' ∩ B = X_B ∧
      G.ancIn B X_B = B ∧
      B ⊆ P_T ∧
      W_B ⊆ P_T \ X_T ∧
      (∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B) ∧
      let P_out := P''' \ B
      let K_out := X''' \ B
      P_out.Nonempty ∧
      K_out ⊆ paSet G B ∧
      (∀ b ∈ B, ∀ q ∈ P''' \ X''', G.dir q b → q ∈ B) ∧
      ∃ w_star ∈ W_B, ∃ a₀ ∈ P_out, G.dir w_star a₀ ∧
        let C := r4Comp G K_out P_out a₀
        let X_C := K_out ∩ C
        a₀ ∈ C ∧
        C ⊆ P_out ∧
        X_C.Nonempty ∧
        G.ancIn C X_C = C ∧
        (∀ a ∈ P_out \ C, ∀ b ∈ C, G.dir b a → b ∈ K_out) ∧
        (∀ a ∈ C, ∀ b ∈ P_out \ C, G.dir b a → b ∈ K_out) ∧
        (∀ w ∈ W_B, ∀ a ∈ C, G.dir w a → a ∉ P_T)) := by
  classical
  intro B W_B X_B
  by_cases hO1 : ∃ w ∈ W_B, w ∈ X_T
  · exact Or.inl hO1
  by_cases hO2 : ∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u
  · exact Or.inr (Or.inl hO2)
  by_cases hO3 : ∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b
  · exact Or.inr (Or.inr (Or.inl hO3))
  right; right; right
  push Not at hO1 hO2 hO3
  have hvB : v ∈ B := self_mem_r4Comp G (Finset.mem_inter.mpr ⟨hvE, hvT⟩)
  have hB_sub_PE : B ⊆ P_E := (r4Comp_subset G _ _ _).trans Finset.inter_subset_left
  have hB_sub_PT : B ⊆ P_T := (r4Comp_subset G _ _ _).trans Finset.inter_subset_right
  have hWB_sub_WT : W_B ⊆ P_T \ X_T := fun w hw =>
    Finset.mem_sdiff.mpr ⟨hB_sub_PT (Finset.mem_sdiff.mp hw).1, hO1 w hw⟩
  -- Every child of `W_B` in `P_T` lies in `B`!
  have hch_WB : ∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B := by
    intro w hw u huPT hdir
    have hwB : w ∈ B := (Finset.mem_sdiff.mp hw).1
    have hwXE : w ∉ X_E := (Finset.mem_sdiff.mp hw).2
    have huPE : u ∈ P_E := by
      by_contra huNot
      exact hO2 w hw u (Finset.mem_sdiff.mpr ⟨huPT, huNot⟩) hdir
    have hvw := ((mem_r4Comp_iff G).mp hwB).2
    have hvu : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v u :=
      Relation.ReflTransGen.tail hvw (Or.inl ⟨Finset.mem_inter.mpr ⟨hB_sub_PE hwB, hB_sub_PT hwB⟩,
        Finset.mem_inter.mpr ⟨huPE, huPT⟩, fun h => hwXE (Finset.mem_inter.mp h).1, hdir⟩)
    exact (mem_r4Comp_iff G).mpr ⟨Finset.mem_inter.mpr ⟨huPE, huPT⟩, hvu⟩
  -- Canonicity of `(X_B, B)`: `G.ancIn B X_B = B`!
  have hcanB : G.ancIn B X_B = B := by
    apply Finset.Subset.antisymm (G.ancIn_subset _ _)
    intro b hbB
    have hbAncT : b ∈ G.ancIn P_T X_T := hcanT.symm ▸ hB_sub_PT hbB
    rcases G.mem_ancIn_iff.mp hbAncT with ⟨x, hx, _, hpath⟩
    have hxXT : x ∈ X_T := (Finset.mem_inter.mp hx).1
    have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P_T) a x → a ∈ B → a ∈ G.ancIn B X_B := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro hxB
        have hxXE : x ∈ X_E := by
          by_contra hxNot
          exact hO1 x (Finset.mem_sdiff.mpr ⟨hxB, hxNot⟩) hxXT
        exact G.subset_ancIn Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hxB, hxXE⟩)
      · intro p q hpq _ ih hpB
        by_cases hpXE : p ∈ X_E
        · exact G.subset_ancIn Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hpB, hpXE⟩)
        · have hqB : q ∈ B := hch_WB p (Finset.mem_sdiff.mpr ⟨hpB, hpXE⟩) q hpq.2.1 hpq.2.2
          exact G.ancIn_closed hpB (ih hqB) hpq.2.2
    exact hreach b hpath hbB
  -- Notice `openIdx G X_T P_T B ⊆ X_B`!
  have hopenB : openIdx G X_T P_T B ⊆ X_B := by
    intro w hw
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
    obtain ⟨hwB, hwXT | ⟨u, ⟨huPT, huNotB⟩, hdir⟩⟩ := hw
    · refine Finset.mem_inter.mpr ⟨hwB, ?_⟩
      by_contra hwNot; exact hO1 w (Finset.mem_sdiff.mpr ⟨hwB, hwNot⟩) hwXT
    · refine Finset.mem_inter.mpr ⟨hwB, ?_⟩
      by_contra hwNot; exact huNotB (hch_WB w (Finset.mem_sdiff.mpr ⟨hwB, hwNot⟩) u huPT hdir)
  -- Step 1: Reach the `Safe-R1 + R4` fixed point `(X', P')` with `G.ancIn P' X_B = P'`!
  have hex_min : ∃ X' P' : Finset V,
      SingleReach G v X_E P_E X' P' ∧ X' ⊆ P' ∧ P' ⊆ P_E ∧ X' = X_E ∩ P' ∧
      B ⊆ P' ∧ G.ancIn P' X' = P' ∧ r4Comp G X' P' v = P' ∧
      G.ancIn P' X_B = P' := by
    have haux : ∀ n : ℕ, ∀ X' P' : Finset V, P'.card = n →
        SingleReach G v X_E P_E X' P' → X' ⊆ P' → P' ⊆ P_E → X' = X_E ∩ P' →
        B ⊆ P' → G.ancIn P' X' = P' → r4Comp G X' P' v = P' →
        ∃ X'' P'' : Finset V,
          SingleReach G v X_E P_E X'' P'' ∧ X'' ⊆ P'' ∧ P'' ⊆ P_E ∧ X'' = X_E ∩ P'' ∧
          B ⊆ P'' ∧ G.ancIn P'' X'' = P'' ∧ r4Comp G X'' P'' v = P'' ∧
          G.ancIn P'' X_B = P'' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro X' P' hn hreach hX'P' hP'PE hX'eq hBP' hcan' hr4'
        by_cases hfix : G.ancIn P' X_B = P'
        · exact ⟨X', P', hreach, hX'P', hP'PE, hX'eq, hBP', hcan', hr4', hfix⟩
        · set P₁ := G.ancIn P' X_B
          set X₁ := X' ∩ P₁
          set P₂ := r4Comp G X₁ P₁ v
          set X₂ := X₁ ∩ P₂
          have hXB_X' : X_B ⊆ X' := by
            rw [hX'eq]; intro w hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hBP' (Finset.mem_inter.mp hw).1⟩
          have hB_P1 : B ⊆ P₁ := by
            intro w hw
            have h1 : w ∈ G.ancIn B X_B := hcanB.symm ▸ hw
            rcases G.mem_ancIn_iff.mp h1 with ⟨y, hy, _, hpath⟩
            have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn B) a b →
                Relation.ReflTransGen (G.dirIn P') a b := by
              intro a b hp; induction hp with
              | refl => exact Relation.ReflTransGen.refl
              | @tail c d _ hcd ihp => exact Relation.ReflTransGen.tail ihp ⟨hBP' hcd.1, hBP' hcd.2.1, hcd.2.2⟩
            exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
              hBP' (Finset.mem_inter.mp hy).2⟩, hBP' hw, hlift w y hpath⟩
          have hvP1 : v ∈ P₁ := hB_P1 hvB
          have hB_P2 : B ⊆ P₂ := by
            intro w hw
            refine (mem_r4Comp_iff G).mpr ⟨hB_P1 hw, ?_⟩
            have hvw := ((mem_r4Comp_iff G).mp hw).2
            have hlift : ∀ a, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v a →
                a ∈ B → Relation.ReflTransGen (r4Adj G X₁ P₁) v a := by
              intro a hp; induction hp with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail c d hvc hcd ihp =>
                intro hdB
                have hcB : c ∈ B := (mem_r4Comp_iff G).mpr ⟨by
                  rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
                have hstep : r4Adj G X₁ P₁ c d := by
                  rcases hcd with ⟨hc, hd, hcNot, hdir⟩ | ⟨hd, hc, hdNot, hdir⟩
                  · exact Or.inl ⟨hB_P1 hcB, hB_P1 hdB, fun h => hcNot (Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp (hX'eq ▸ (Finset.mem_inter.mp h).1)).1, hB_sub_PT hcB⟩), hdir⟩
                  · exact Or.inr ⟨hB_P1 hdB, hB_P1 hcB, fun h => hdNot (Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp (hX'eq ▸ (Finset.mem_inter.mp h).1)).1, hB_sub_PT hdB⟩), hdir⟩
                exact Relation.ReflTransGen.tail (ihp hcB) hstep
            exact hlift w hvw hw
          have hP2_sub_P1 : P₂ ⊆ P₁ := r4Comp_subset G _ _ _
          have hP1_sub_P' : P₁ ⊆ P' := G.ancIn_subset _ _
          have hP2_lt : P₂.card < n := by
            rw [← hn]
            have h1 : P₂.card ≤ P₁.card := Finset.card_le_card hP2_sub_P1
            have h2 : P₁.card < P'.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hP1_sub_P', hfix⟩)
            omega
          have hreach2 : SingleReach G v X_E P_E X₂ P₂ :=
            singleReach_safeR1_r4 G hreach hX'P' hXB_X' hvP1
          have hX2_eq : X₂ = X_E ∩ P₂ := by
            ext w; simp only [X₂, X₁, Finset.mem_inter]
            constructor
            · rintro ⟨⟨hwX', _⟩, hwP2⟩
              exact ⟨(Finset.mem_inter.mp (hX'eq ▸ hwX')).1, hwP2⟩
            · rintro ⟨hwXE, hwP2⟩
              exact ⟨⟨hX'eq.symm ▸ Finset.mem_inter.mpr ⟨hwXE, hP1_sub_P' (hP2_sub_P1 hwP2)⟩,
                hP2_sub_P1 hwP2⟩, hwP2⟩
          have hcan2 : G.ancIn P₂ X₂ = P₂ := by
            apply Finset.Subset.antisymm (G.ancIn_subset _ _)
            intro w hwP2
            have hwP1 : w ∈ G.ancIn P' X_B := hP2_sub_P1 hwP2
            rcases G.mem_ancIn_iff.mp hwP1 with ⟨x, hx, _, hpath⟩
            have hxXB : x ∈ X_B := (Finset.mem_inter.mp hx).1
            have hreachX2 : ∀ a, Relation.ReflTransGen (G.dirIn P') a x → a ∈ P₂ → a ∈ G.ancIn P₂ X₂ := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
              · intro hxP2
                have hxX2 : x ∈ X₂ := hX2_eq.symm ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxXB).2, hxP2⟩
                exact G.subset_ancIn Finset.inter_subset_right hxX2
              · intro p q hpq hqx ihp hpP2
                by_cases hpX2 : p ∈ X₂
                · exact G.subset_ancIn Finset.inter_subset_right hpX2
                · have hqP1 : q ∈ P₁ := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                  have hpNotX1 : p ∉ X₁ := fun h => hpX2 (Finset.mem_inter.mpr ⟨h, hpP2⟩)
                  have hvp := ((mem_r4Comp_iff G).mp hpP2).2
                  have hvq : Relation.ReflTransGen (r4Adj G X₁ P₁) v q :=
                    Relation.ReflTransGen.tail hvp (Or.inl ⟨hP2_sub_P1 hpP2, hqP1, hpNotX1, hpq.2.2⟩)
                  have hqP2 : q ∈ P₂ := (mem_r4Comp_iff G).mpr ⟨hqP1, hvq⟩
                  exact G.ancIn_closed hpP2 (ihp hqP2) hpq.2.2
            exact hreachX2 w hpath hwP2
          have hr4_2 : r4Comp G X₂ P₂ v = P₂ := by
            apply Finset.Subset.antisymm (r4Comp_subset G _ _ _)
            intro w hwP2
            refine (mem_r4Comp_iff G).mpr ⟨hwP2, ?_⟩
            have hvw := ((mem_r4Comp_iff G).mp hwP2).2
            have hlift : ∀ a, Relation.ReflTransGen (r4Adj G X₁ P₁) v a →
                a ∈ P₂ → Relation.ReflTransGen (r4Adj G X₂ P₂) v a := by
              intro a hp; induction hp with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail c d hvc hcd ihp =>
                intro hdP2
                have hcP2 : c ∈ P₂ := (mem_r4Comp_iff G).mpr ⟨by
                  rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
                have hstep : r4Adj G X₂ P₂ c d := by
                  rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
                  · exact Or.inl ⟨hcP2, hdP2, fun h => hcNot (Finset.mem_inter.mp h).1, hdir⟩
                  · exact Or.inr ⟨hdP2, hcP2, fun h => hdNot (Finset.mem_inter.mp h).1, hdir⟩
                exact Relation.ReflTransGen.tail (ihp hcP2) hstep
            exact hlift w hvw hwP2
          exact ih P₂.card hP2_lt X₂ P₂ rfl hreach2 Finset.inter_subset_right
            (hP2_sub_P1.trans (hP1_sub_P'.trans hP'PE)) hX2_eq hB_P2 hcan2 hr4_2
    exact haux P_E.card X_E P_E rfl (SingleReach.start hXE hvE) hXE Finset.Subset.rfl
      (Finset.inter_eq_left.mpr hXE).symm hB_sub_PE hcanE hr4E
  obtain ⟨X', P', hreach, hX'P', hP'PE, hX'eq, hBP', hcan', hr4', hancXB⟩ := hex_min
  -- No summed vertex of `(X', P')` outside `B` has an edge into `B`!
  have hno_Wout_to_B : ∀ b ∈ B, ∀ q ∈ P' \ X', G.dir q b → q ∈ B := by
    intro b hbB q hq hdir
    obtain ⟨hqP', hqNotX'⟩ := Finset.mem_sdiff.mp hq
    have hqNotXE : q ∉ X_E := fun h => hqNotX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, hqP'⟩)
    have hqPE : q ∈ P_E := hP'PE hqP'
    have hqPT : q ∈ P_T := by
      by_contra hqNotPT
      exact hO3 q (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hqPE, hqNotXE⟩, hqNotPT⟩) b hbB hdir
    have hvb := ((mem_r4Comp_iff G).mp hbB).2
    have hvq : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v q :=
      Relation.ReflTransGen.tail hvb (Or.inr ⟨Finset.mem_inter.mpr ⟨hqPE, hqPT⟩,
        Finset.mem_inter.mpr ⟨hB_sub_PE hbB, hB_sub_PT hbB⟩,
        fun h => hqNotXE (Finset.mem_inter.mp h).1, hdir⟩)
    exact (mem_r4Comp_iff G).mpr ⟨Finset.mem_inter.mpr ⟨hqPE, hqPT⟩, hvq⟩
  -- Step 2 (THE KEY SIMPLIFICATION): Marginalize `X' \ (X_B ∪ K)` via ONE `R1` step, then apply `R4`!
  set K := (X' \ B) ∩ paSet G B
  set X'' := X_B ∪ K
  have hX''_sub_X' : X'' ⊆ X' := by
    intro w hw; rcases Finset.mem_union.mp hw with hwXB | hwK
    · rw [hX'eq]; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwXB).2, hBP' (Finset.mem_inter.mp hwXB).1⟩
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwK).1).1
  have hanc_X'' : G.ancIn P' X'' = P' := by
    apply Finset.Subset.antisymm (G.ancIn_subset _ _)
    calc P' = G.ancIn P' X_B := hancXB.symm
      _ ⊆ G.ancIn P' X'' := G.ancIn_mono_right P' Finset.subset_union_left
  have hreach'' : SingleReach G v X_E P_E X'' P' := by
    have h := SingleReach.r1_canon hreach hX''_sub_X' (hanc_X''.symm ▸ hBP' hvB)
    rwa [hanc_X''] at h
  -- Check: STILL no summed vertex of `(X'', P')` outside `B` has an edge into `B`!
  have hno_W''_to_B : ∀ b ∈ B, ∀ q ∈ P' \ X'', G.dir q b → q ∈ B := by
    intro b hbB q hq hdir
    obtain ⟨hqP', hqNotX''⟩ := Finset.mem_sdiff.mp hq
    by_cases hqB : q ∈ B
    · exact hqB
    · by_cases hqX' : q ∈ X'
      · exfalso
        have hqK : q ∈ K := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqX', hqB⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hbB, hdir⟩⟩
        exact hqNotX'' (Finset.mem_union_right _ hqK)
      · exact hno_Wout_to_B b hbB q (Finset.mem_sdiff.mpr ⟨hqP', hqX'⟩) hdir
  -- Apply `R4` to `(X'', P')`!
  set P''' := r4Comp G X'' P' v
  set X''' := X'' ∩ P'''
  have hreach''' : SingleReach G v X_E P_E X''' P''' := SingleReach.r4_step hreach''
  have hP'''_sub_P' : P''' ⊆ P' := r4Comp_subset G _ _ _
  have hX'''_sub_P''' : X''' ⊆ P''' := Finset.inter_subset_right
  have hX''_inter_B : X'' ∩ B = X_B := by
    ext w; simp only [X'', K, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hXB | ⟨⟨_, hwNotB⟩, _⟩, hwB⟩
      · exact hXB
      · exact absurd hwB hwNotB
    · intro hwXB; exact ⟨Or.inl hwXB, (Finset.mem_inter.mp hwXB).1⟩
  have hB_sub_P''' : B ⊆ P''' := by
    intro w hw
    refine (mem_r4Comp_iff G).mpr ⟨hBP' hw, ?_⟩
    have hvw := ((mem_r4Comp_iff G).mp hw).2
    have hlift : ∀ a, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v a →
        a ∈ B → Relation.ReflTransGen (r4Adj G X'' P') v a := by
      intro a hp; induction hp with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail c d hvc hcd ihp =>
        intro hdB
        have hcB : c ∈ B := (mem_r4Comp_iff G).mpr ⟨by
          rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
        have hstep : r4Adj G X'' P' c d := by
          rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
          · exact Or.inl ⟨hBP' hcB, hBP' hdB, fun h => hcNot (Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp (hX''_inter_B ▸ Finset.mem_inter.mpr ⟨h, hcB⟩)).2, hB_sub_PT hcB⟩), hdir⟩
          · exact Or.inr ⟨hBP' hdB, hBP' hcB, fun h => hdNot (Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp (hX''_inter_B ▸ Finset.mem_inter.mpr ⟨h, hdB⟩)).2, hB_sub_PT hdB⟩), hdir⟩
        exact Relation.ReflTransGen.tail (ihp hcB) hstep
    exact hlift w hvw hw
  have hX'''_inter_B : X''' ∩ B = X_B := by
    ext w; simp only [X''', Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact hX''_inter_B ▸ Finset.mem_inter.mpr ⟨h1, h2⟩
    · intro h; exact ⟨⟨(Finset.mem_inter.mp (hX''_inter_B.symm ▸ h)).1,
        hB_sub_P''' (Finset.mem_inter.mp h).1⟩, (Finset.mem_inter.mp h).1⟩
  have hr4''' : r4Comp G X''' P''' v = P''' := by
    apply Finset.Subset.antisymm (r4Comp_subset G _ _ _)
    intro w hwP'''
    refine (mem_r4Comp_iff G).mpr ⟨hwP''', ?_⟩
    have hvw := ((mem_r4Comp_iff G).mp hwP''').2
    have hlift : ∀ a, Relation.ReflTransGen (r4Adj G X'' P') v a →
        a ∈ P''' → Relation.ReflTransGen (r4Adj G X''' P''') v a := by
      intro a hp; induction hp with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail c d hvc hcd ihp =>
        intro hdP
        have hcP : c ∈ P''' := (mem_r4Comp_iff G).mpr ⟨by
          rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
        have hstep : r4Adj G X''' P''' c d := by
          rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
          · exact Or.inl ⟨hcP, hdP, fun h => hcNot (Finset.mem_inter.mp h).1, hdir⟩
          · exact Or.inr ⟨hdP, hcP, fun h => hdNot (Finset.mem_inter.mp h).1, hdir⟩
        exact Relation.ReflTransGen.tail (ihp hcP) hstep
    exact hlift w hvw hwP'''
  set P_out := P''' \ B
  set K_out := X''' \ B
  have hPout_ne : P_out.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hPB : P''' = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hB_sub_P'''
    apply hnot
    refine ⟨X''', P''', hreach''', hPB ▸ hB_sub_PT, ?_⟩
    rw [hPB]
    have hX'''XB : X''' = X_B := by rw [← hX'''_inter_B, ← hPB, Finset.inter_eq_left.mpr hX'''_sub_P''']
    rw [hX'''XB]; exact hopenB
  have hKout_pa : K_out ⊆ paSet G B := by
    intro w hw
    obtain ⟨hwX''', hwNotB⟩ := Finset.mem_sdiff.mp hw
    have hwX'' : w ∈ X'' := (Finset.mem_inter.mp hwX''').1
    rcases Finset.mem_union.mp hwX'' with hwXB | hwK
    · exact absurd (Finset.mem_inter.mp hwXB).1 hwNotB
    · exact (Finset.mem_inter.mp hwK).2
  have hno_W'''_to_B : ∀ b ∈ B, ∀ q ∈ P''' \ X''', G.dir q b → q ∈ B := by
    intro b hbB q hq hdir
    obtain ⟨hqP''', hqNotX'''⟩ := Finset.mem_sdiff.mp hq
    have hqNotX'' : q ∉ X'' := fun h => hqNotX''' (Finset.mem_inter.mpr ⟨h, hqP'''⟩)
    exact hno_W''_to_B b hbB q (Finset.mem_sdiff.mpr ⟨hP'''_sub_P' hqP''', hqNotX''⟩) hdir
  -- Since `P''' = r4Comp G X''' P''' v` and `P_out` is nonempty, find a crossing edge `w_star → a₀`!
  have hex_cross : ∃ w_star ∈ W_B, ∃ a₀ ∈ P_out, G.dir w_star a₀ := by
    obtain ⟨u₀, hu₀Out⟩ := hPout_ne
    have hu₀P : u₀ ∈ P''' := (Finset.mem_sdiff.mp hu₀Out).1
    have hu₀NotB : u₀ ∉ B := (Finset.mem_sdiff.mp hu₀Out).2
    have hvu₀ := ((mem_r4Comp_iff G).mp (hr4'''.symm ▸ hu₀P)).2
    have hfind : ∀ a, Relation.ReflTransGen (r4Adj G X''' P''') v a → a ∉ B →
        ∃ w_star ∈ W_B, ∃ a₀ ∈ P_out, G.dir w_star a₀ := by
      intro a hp; induction hp with
      | refl => intro h; exact absurd hvB h
      | @tail c d hvc hcd ihp =>
        intro hdNotB
        by_cases hcB : c ∈ B
        · have hdOut : d ∈ P_out := Finset.mem_sdiff.mpr ⟨by rcases hcd with h | h; exact h.2.1; exact h.1, hdNotB⟩
          rcases hcd with ⟨hcP, hdP, hcNotX''', hdir⟩ | ⟨hdP, hcP, hdNotX''', hdir⟩
          · have hcWB : c ∈ W_B := Finset.mem_sdiff.mpr ⟨hcB, fun hcXE => by
              have hcXB : c ∈ X_B := Finset.mem_inter.mpr ⟨hcB, hcXE⟩
              have hcX''' : c ∈ X''' := (Finset.mem_inter.mp (hX'''_inter_B.symm ▸ hcXB)).1
              exact hcNotX''' hcX'''⟩
            exact ⟨c, hcWB, d, hdOut, hdir⟩
          · exfalso; exact hdNotB (hno_W'''_to_B c hcB d (Finset.mem_sdiff.mpr ⟨hdP, hdNotX'''⟩) hdir)
        · exact ihp hcB
    exact hfind u₀ hvu₀ hu₀NotB
  obtain ⟨w_star, hw_star, a₀, ha₀Out, hwa₀⟩ := hex_cross
  set C := r4Comp G K_out P_out a₀
  set X_C := K_out ∩ C
  have ha₀C : a₀ ∈ C := self_mem_r4Comp G ha₀Out
  have hC_sub_Pout : C ⊆ P_out := r4Comp_subset G _ _ _
  -- Prove `G.ancIn C X_C = C`!
  have hcanC : G.ancIn C X_C = C := by
    apply Finset.Subset.antisymm (G.ancIn_subset _ _)
    intro u huC
    have huP' : u ∈ P' := hP'''_sub_P' (Finset.mem_sdiff.mp (hC_sub_Pout huC)).1
    have huAnc : u ∈ G.ancIn P' X_B := hancXB.symm ▸ huP'
    rcases G.mem_ancIn_iff.mp huAnc with ⟨x, hx, _, hpath⟩
    have hxB : x ∈ B := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    have hreachXC : ∀ a, Relation.ReflTransGen (G.dirIn P') a x → a ∈ C → a ∈ G.ancIn C X_C := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp
        (fun hxC => absurd hxB (Finset.mem_sdiff.mp (hC_sub_Pout hxC)).2) ?_
      intro p q hpq _ ihp hpC
      by_cases hpK : p ∈ K_out
      · exact G.subset_ancIn Finset.inter_subset_right (Finset.mem_inter.mpr ⟨hpK, hpC⟩)
      · have hpOut : p ∈ P_out := hC_sub_Pout hpC
        have hpP''' : p ∈ P''' := (Finset.mem_sdiff.mp hpOut).1
        have hpNotB : p ∉ B := (Finset.mem_sdiff.mp hpOut).2
        have hpNotX''' : p ∉ X''' := fun h => hpK (Finset.mem_sdiff.mpr ⟨h, hpNotB⟩)
        have hpNotX'' : p ∉ X'' := fun h => hpNotX''' (Finset.mem_inter.mpr ⟨h, hpP'''⟩)
        -- `q` cannot be in `B` by `hno_W''_to_B`!
        have hqNotB : q ∉ B := fun hqB => hpNotB (hno_W''_to_B q hqB p (Finset.mem_sdiff.mpr ⟨hpq.1, hpNotX''⟩) hpq.2.2)
        -- And `p → q` is a `sumDir` edge of `(X'', P')`, so `q ∈ P'''`!
        have hvp := ((mem_r4Comp_iff G).mp hpP''').2
        have hvq : Relation.ReflTransGen (r4Adj G X'' P') v q :=
          Relation.ReflTransGen.tail hvp (Or.inl ⟨hpq.1, hpq.2.1, hpNotX'', hpq.2.2⟩)
        have hqP''' : q ∈ P''' := (mem_r4Comp_iff G).mpr ⟨hpq.2.1, hvq⟩
        have hqOut : q ∈ P_out := Finset.mem_sdiff.mpr ⟨hqP''', hqNotB⟩
        -- And `p → q` is a `sumDir` edge of `(K_out, P_out)`, so `q ∈ C`!
        have ha₀p := ((mem_r4Comp_iff G).mp hpC).2
        have ha₀q : Relation.ReflTransGen (r4Adj G K_out P_out) a₀ q :=
          Relation.ReflTransGen.tail ha₀p (Or.inl ⟨hpOut, hqOut, hpK, hpq.2.2⟩)
        have hqC : q ∈ C := (mem_r4Comp_iff G).mpr ⟨hqOut, ha₀q⟩
        exact G.ancIn_closed hpC (ihp hqC) hpq.2.2
    exact hreachXC u hpath huC
  have hXC_ne : X_C.Nonempty := by
    have ha₀Anc : a₀ ∈ G.ancIn C X_C := hcanC.symm ▸ ha₀C
    rcases G.mem_ancIn_iff.mp ha₀Anc with ⟨x, hx, _, _⟩
    exact ⟨x, (Finset.mem_inter.mp hx).1⟩
  obtain ⟨hC1, hC2⟩ := r4Comp_cross_open G (X := K_out) (P := P_out) (v := a₀)
  refine ⟨X''', P''', hreach''', hX'''_sub_P''', hr4''', hB_sub_P''', hX'''_inter_B, hcanB,
    hB_sub_PT, hWB_sub_WT, hch_WB, hPout_ne, hKout_pa, hno_W'''_to_B,
    w_star, hw_star, a₀, ha₀Out, hwa₀, ha₀C, hC_sub_Pout, hXC_ne, hcanC, hC1, hC2, ?_⟩
  intro w hw a haC hwa haPT
  exact (Finset.mem_sdiff.mp (hC_sub_Pout haC)).2 (hch_WB w hw a haPT hwa)

/-- **Step-1 Boundary Obstruction Dichotomy (`boundary_obstruction_dichotomy_orig`):**
Exports the Step-1 fixed point `(X', P')` BEFORE Step-2's `X'' := X_B ∪ K` marginalization,
so `X' = X_E ∩ P'` preserves the EXACT observed set of the original input `E = (X_E, P_E)`!
In case **(O4)**, `P_out := P' \ B` is nonempty, `X_out := X' \ B`, `K := X_out ∩ paSet G B`,
`A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)`:
1. Every `u ∈ P_out \ K` has a directed child `c ∈ P_out`,
2. Every `u ∈ P_out` is `r4Adj G X_out P_out`-connected to some entry `a ∈ A_ent`,
3. `A_ent.Nonempty`, `A_ent ⊆ P_out`, `Disjoint P_T A_ent`,
4. No summed vertex `q ∈ P_E \ X_E` outside `B` has an edge into `B`. -/
theorem boundary_obstruction_dichotomy_orig {v : V} {X_E P_E X_T P_T : Finset V}
    (hXE : X_E ⊆ P_E) (hXT : X_T ⊆ P_T)
    (hvE : v ∈ P_E) (hvT : v ∈ P_T)
    (hcanE : G.ancIn P_E X_E = P_E) (hcanT : G.ancIn P_T X_T = P_T)
    (hr4E : r4Comp G X_E P_E v = P_E)
    (hnot : ¬ SingleDerives G v X_E P_E X_T P_T) :
    let B := r4Comp G (X_E ∩ P_T) (P_E ∩ P_T) v
    let W_B := B \ X_E
    let X_B := B ∩ X_E
    (∃ w ∈ W_B, w ∈ X_T) ∨
    (∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u) ∨
    (∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b) ∨
    (∃ X' P' : Finset V,
      X' ⊆ P' ∧
      P' ⊆ P_E ∧
      X' = X_E ∩ P' ∧
      B ⊆ P' ∧
      G.ancIn P' X_B = P' ∧
      r4Comp G X' P' v = P' ∧
      G.ancIn B X_B = B ∧
      B ⊆ P_T ∧
      W_B ⊆ P_T \ X_T ∧
      (∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B) ∧
      (∀ b ∈ B, ∀ q ∈ P_E \ X_E, G.dir q b → q ∈ B) ∧
      let P_out := P' \ B
      let X_out := X' \ B
      let K := X_out ∩ paSet G B
      let A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)
      P_out.Nonempty ∧
      A_ent.Nonempty ∧
      Disjoint P_T A_ent ∧
      (∀ u ∈ P_out \ K, ∃ c ∈ P_out, G.dir u c) ∧
      (∀ u ∈ P_out, ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) u a)) := by
  classical
  intro B W_B X_B
  by_cases hO1 : ∃ w ∈ W_B, w ∈ X_T
  · exact Or.inl hO1
  by_cases hO2 : ∃ w ∈ W_B, ∃ u ∈ P_T \ P_E, G.dir w u
  · exact Or.inr (Or.inl hO2)
  by_cases hO3 : ∃ q ∈ (P_E \ X_E) \ P_T, ∃ b ∈ B, G.dir q b
  · exact Or.inr (Or.inr (Or.inl hO3))
  right; right; right
  push Not at hO1 hO2 hO3
  have hvB : v ∈ B := self_mem_r4Comp G (Finset.mem_inter.mpr ⟨hvE, hvT⟩)
  have hB_sub_PE : B ⊆ P_E := (r4Comp_subset G _ _ _).trans Finset.inter_subset_left
  have hB_sub_PT : B ⊆ P_T := (r4Comp_subset G _ _ _).trans Finset.inter_subset_right
  have hWB_sub_WT : W_B ⊆ P_T \ X_T := fun w hw =>
    Finset.mem_sdiff.mpr ⟨hB_sub_PT (Finset.mem_sdiff.mp hw).1, hO1 w hw⟩
  have hch_WB : ∀ w ∈ W_B, ∀ u ∈ P_T, G.dir w u → u ∈ B := by
    intro w hw u huPT hdir
    have hwB : w ∈ B := (Finset.mem_sdiff.mp hw).1
    have hwXE : w ∉ X_E := (Finset.mem_sdiff.mp hw).2
    have huPE : u ∈ P_E := by
      by_contra huNot
      exact hO2 w hw u (Finset.mem_sdiff.mpr ⟨huPT, huNot⟩) hdir
    have hvw := ((mem_r4Comp_iff G).mp hwB).2
    have hvu : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v u :=
      Relation.ReflTransGen.tail hvw (Or.inl ⟨Finset.mem_inter.mpr ⟨hB_sub_PE hwB, hB_sub_PT hwB⟩,
        Finset.mem_inter.mpr ⟨huPE, huPT⟩, fun h => hwXE (Finset.mem_inter.mp h).1, hdir⟩)
    exact (mem_r4Comp_iff G).mpr ⟨Finset.mem_inter.mpr ⟨huPE, huPT⟩, hvu⟩
  have hno_WE_to_B : ∀ b ∈ B, ∀ q ∈ P_E \ X_E, G.dir q b → q ∈ B := by
    intro b hbB q hq hdir
    obtain ⟨hqPE, hqNotXE⟩ := Finset.mem_sdiff.mp hq
    have hqPT : q ∈ P_T := by
      by_contra hqNotPT
      exact hO3 q (Finset.mem_sdiff.mpr ⟨hq, hqNotPT⟩) b hbB hdir
    have hvb := ((mem_r4Comp_iff G).mp hbB).2
    have hvq : Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v q :=
      Relation.ReflTransGen.tail hvb (Or.inr ⟨Finset.mem_inter.mpr ⟨hqPE, hqPT⟩,
        Finset.mem_inter.mpr ⟨hB_sub_PE hbB, hB_sub_PT hbB⟩,
        fun h => hqNotXE (Finset.mem_inter.mp h).1, hdir⟩)
    exact (mem_r4Comp_iff G).mpr ⟨Finset.mem_inter.mpr ⟨hqPE, hqPT⟩, hvq⟩
  have hcanB : G.ancIn B X_B = B := by
    apply Finset.Subset.antisymm (G.ancIn_subset _ _)
    intro b hbB
    have hbAncT : b ∈ G.ancIn P_T X_T := hcanT.symm ▸ hB_sub_PT hbB
    rcases G.mem_ancIn_iff.mp hbAncT with ⟨x, hx, _, hpath⟩
    have hxXT : x ∈ X_T := (Finset.mem_inter.mp hx).1
    have hreach : ∀ a, Relation.ReflTransGen (G.dirIn P_T) a x → a ∈ B → a ∈ G.ancIn B X_B := by
      intro a hp
      refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
      · intro hxB
        have hxXE : x ∈ X_E := by
          by_contra hxNot
          exact hO1 x (Finset.mem_sdiff.mpr ⟨hxB, hxNot⟩) hxXT
        exact G.subset_ancIn Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hxB, hxXE⟩)
      · intro p q hpq _ ih hpB
        by_cases hpXE : p ∈ X_E
        · exact G.subset_ancIn Finset.inter_subset_left (Finset.mem_inter.mpr ⟨hpB, hpXE⟩)
        · have hqB : q ∈ B := hch_WB p (Finset.mem_sdiff.mpr ⟨hpB, hpXE⟩) q hpq.2.1 hpq.2.2
          exact G.ancIn_closed hpB (ih hqB) hpq.2.2
    exact hreach b hpath hbB
  have hopenB : openIdx G X_T P_T B ⊆ X_B := by
    intro w hw
    simp only [openIdx, paSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff] at hw
    obtain ⟨hwB, hwXT | ⟨u, ⟨huPT, huNotB⟩, hdir⟩⟩ := hw
    · refine Finset.mem_inter.mpr ⟨hwB, ?_⟩
      by_contra hwNot; exact hO1 w (Finset.mem_sdiff.mpr ⟨hwB, hwNot⟩) hwXT
    · refine Finset.mem_inter.mpr ⟨hwB, ?_⟩
      by_contra hwNot; exact huNotB (hch_WB w (Finset.mem_sdiff.mpr ⟨hwB, hwNot⟩) u huPT hdir)
  -- Step 1 fixed point `(X', P')` (exact same strong induction as `boundary_obstruction_dichotomy`)
  have hex_min : ∃ X' P' : Finset V,
      SingleReach G v X_E P_E X' P' ∧ X' ⊆ P' ∧ P' ⊆ P_E ∧ X' = X_E ∩ P' ∧
      B ⊆ P' ∧ G.ancIn P' X' = P' ∧ r4Comp G X' P' v = P' ∧
      G.ancIn P' X_B = P' := by
    have haux : ∀ n : ℕ, ∀ X' P' : Finset V, P'.card = n →
        SingleReach G v X_E P_E X' P' → X' ⊆ P' → P' ⊆ P_E → X' = X_E ∩ P' →
        B ⊆ P' → G.ancIn P' X' = P' → r4Comp G X' P' v = P' →
        ∃ X'' P'' : Finset V,
          SingleReach G v X_E P_E X'' P'' ∧ X'' ⊆ P'' ∧ P'' ⊆ P_E ∧ X'' = X_E ∩ P'' ∧
          B ⊆ P'' ∧ G.ancIn P'' X'' = P'' ∧ r4Comp G X'' P'' v = P'' ∧
          G.ancIn P'' X_B = P'' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro X' P' hn hreach hX'P' hP'PE hX'eq hBP' hcan' hr4'
        by_cases hfix : G.ancIn P' X_B = P'
        · exact ⟨X', P', hreach, hX'P', hP'PE, hX'eq, hBP', hcan', hr4', hfix⟩
        · set P₁ := G.ancIn P' X_B
          set X₁ := X' ∩ P₁
          set P₂ := r4Comp G X₁ P₁ v
          set X₂ := X₁ ∩ P₂
          have hXB_X' : X_B ⊆ X' := by
            rw [hX'eq]; intro w hw
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hBP' (Finset.mem_inter.mp hw).1⟩
          have hB_P1 : B ⊆ P₁ := by
            intro w hw
            have h1 : w ∈ G.ancIn B X_B := hcanB.symm ▸ hw
            rcases G.mem_ancIn_iff.mp h1 with ⟨y, hy, _, hpath⟩
            have hlift : ∀ a b, Relation.ReflTransGen (G.dirIn B) a b →
                Relation.ReflTransGen (G.dirIn P') a b := by
              intro a b hp; induction hp with
              | refl => exact Relation.ReflTransGen.refl
              | @tail c d _ hcd ihp => exact Relation.ReflTransGen.tail ihp ⟨hBP' hcd.1, hBP' hcd.2.1, hcd.2.2⟩
            exact G.mem_ancIn_iff.mpr ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
              hBP' (Finset.mem_inter.mp hy).2⟩, hBP' hw, hlift w y hpath⟩
          have hvP1 : v ∈ P₁ := hB_P1 hvB
          have hB_P2 : B ⊆ P₂ := by
            intro w hw
            refine (mem_r4Comp_iff G).mpr ⟨hB_P1 hw, ?_⟩
            have hvw := ((mem_r4Comp_iff G).mp hw).2
            have hlift : ∀ a, Relation.ReflTransGen (r4Adj G (X_E ∩ P_T) (P_E ∩ P_T)) v a →
                a ∈ B → Relation.ReflTransGen (r4Adj G X₁ P₁) v a := by
              intro a hp; induction hp with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail c d hvc hcd ihp =>
                intro hdB
                have hcB : c ∈ B := (mem_r4Comp_iff G).mpr ⟨by
                  rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
                have hstep : r4Adj G X₁ P₁ c d := by
                  rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
                  · exact Or.inl ⟨hB_P1 hcB, hB_P1 hdB, fun h => hcNot (Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp (hX'eq ▸ (Finset.mem_inter.mp h).1)).1, hB_sub_PT hcB⟩), hdir⟩
                  · exact Or.inr ⟨hB_P1 hdB, hB_P1 hcB, fun h => hdNot (Finset.mem_inter.mpr
                      ⟨(Finset.mem_inter.mp (hX'eq ▸ (Finset.mem_inter.mp h).1)).1, hB_sub_PT hdB⟩), hdir⟩
                exact Relation.ReflTransGen.tail (ihp hcB) hstep
            exact hlift w hvw hw
          have hP2_sub_P1 : P₂ ⊆ P₁ := r4Comp_subset G _ _ _
          have hP1_sub_P' : P₁ ⊆ P' := G.ancIn_subset _ _
          have hP2_lt : P₂.card < n := by
            rw [← hn]
            have h1 : P₂.card ≤ P₁.card := Finset.card_le_card hP2_sub_P1
            have h2 : P₁.card < P'.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hP1_sub_P', hfix⟩)
            omega
          have hreach2 : SingleReach G v X_E P_E X₂ P₂ :=
            singleReach_safeR1_r4 G hreach hX'P' hXB_X' hvP1
          have hX2_eq : X₂ = X_E ∩ P₂ := by
            ext w; simp only [X₂, X₁, Finset.mem_inter]
            constructor
            · rintro ⟨⟨hwX', _⟩, hwP2⟩
              exact ⟨(Finset.mem_inter.mp (hX'eq ▸ hwX')).1, hwP2⟩
            · rintro ⟨hwXE, hwP2⟩
              exact ⟨⟨hX'eq.symm ▸ Finset.mem_inter.mpr ⟨hwXE, hP1_sub_P' (hP2_sub_P1 hwP2)⟩,
                hP2_sub_P1 hwP2⟩, hwP2⟩
          have hcan2 : G.ancIn P₂ X₂ = P₂ := by
            apply Finset.Subset.antisymm (G.ancIn_subset _ _)
            intro w hwP2
            have hwP1 : w ∈ G.ancIn P' X_B := hP2_sub_P1 hwP2
            rcases G.mem_ancIn_iff.mp hwP1 with ⟨x, hx, _, hpath⟩
            have hxXB : x ∈ X_B := (Finset.mem_inter.mp hx).1
            have hreachX2 : ∀ a, Relation.ReflTransGen (G.dirIn P') a x → a ∈ P₂ → a ∈ G.ancIn P₂ X₂ := by
              intro a hp
              refine Relation.ReflTransGen.head_induction_on hp ?_ ?_
              · intro hxP2
                have hxX2 : x ∈ X₂ := hX2_eq.symm ▸ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxXB).2, hxP2⟩
                exact G.subset_ancIn Finset.inter_subset_right hxX2
              · intro p q hpq hqx ihp hpP2
                by_cases hpX2 : p ∈ X₂
                · exact G.subset_ancIn Finset.inter_subset_right hpX2
                · have hqP1 : q ∈ P₁ := G.mem_ancIn_iff.mpr ⟨x, hx, hpq.2.1, hqx⟩
                  have hpNotX1 : p ∉ X₁ := fun h => hpX2 (Finset.mem_inter.mpr ⟨h, hpP2⟩)
                  have hvp := ((mem_r4Comp_iff G).mp hpP2).2
                  have hvq : Relation.ReflTransGen (r4Adj G X₁ P₁) v q :=
                    Relation.ReflTransGen.tail hvp (Or.inl ⟨hP2_sub_P1 hpP2, hqP1, hpNotX1, hpq.2.2⟩)
                  have hqP2 : q ∈ P₂ := (mem_r4Comp_iff G).mpr ⟨hqP1, hvq⟩
                  exact G.ancIn_closed hpP2 (ihp hqP2) hpq.2.2
            exact hreachX2 w hpath hwP2
          have hr4_2 : r4Comp G X₂ P₂ v = P₂ := by
            apply Finset.Subset.antisymm (r4Comp_subset G _ _ _)
            intro w hwP2
            refine (mem_r4Comp_iff G).mpr ⟨hwP2, ?_⟩
            have hvw := ((mem_r4Comp_iff G).mp hwP2).2
            have hlift : ∀ a, Relation.ReflTransGen (r4Adj G X₁ P₁) v a →
                a ∈ P₂ → Relation.ReflTransGen (r4Adj G X₂ P₂) v a := by
              intro a hp; induction hp with
              | refl => intro _; exact Relation.ReflTransGen.refl
              | @tail c d hvc hcd ihp =>
                intro hdP2
                have hcP2 : c ∈ P₂ := (mem_r4Comp_iff G).mpr ⟨by
                  rcases hcd with h | h; exact h.1; exact h.2.1, hvc⟩
                have hstep : r4Adj G X₂ P₂ c d := by
                  rcases hcd with ⟨_, _, hcNot, hdir⟩ | ⟨_, _, hdNot, hdir⟩
                  · exact Or.inl ⟨hcP2, hdP2, fun h => hcNot (Finset.mem_inter.mp h).1, hdir⟩
                  · exact Or.inr ⟨hdP2, hcP2, fun h => hdNot (Finset.mem_inter.mp h).1, hdir⟩
                exact Relation.ReflTransGen.tail (ihp hcP2) hstep
            exact hlift w hvw hwP2
          exact ih P₂.card hP2_lt X₂ P₂ rfl hreach2 Finset.inter_subset_right
            (hP2_sub_P1.trans (hP1_sub_P'.trans hP'PE)) hX2_eq hB_P2 hcan2 hr4_2
    exact haux P_E.card X_E P_E rfl (SingleReach.start hXE hvE) hXE Finset.Subset.rfl
      (Finset.inter_eq_left.mpr hXE).symm hB_sub_PE hcanE hr4E
  obtain ⟨X', P', hreach, hX'P', hP'PE, hX'eq, hBP', hcan', hr4', hancXB⟩ := hex_min
  set P_out := P' \ B
  set X_out := X' \ B
  set K := X_out ∩ paSet G B
  set A_ent := P_out.filter (fun a => ∃ w ∈ W_B, G.dir w a)
  have hPout_ne : P_out.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hPB : P' = B := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hBP'
    apply hnot
    refine ⟨X', P', hreach, hPB ▸ hB_sub_PT, ?_⟩
    rw [hPB]
    have hX'XB : X' = X_B := by rw [hX'eq, hPB, Finset.inter_comm]
    rw [hX'XB]; exact hopenB
  have hdisj_PT_A : Disjoint P_T A_ent := by
    rw [Finset.disjoint_left]; intro a haPT haA
    obtain ⟨haOut, w, hwWB, hwa⟩ := Finset.mem_filter.mp haA
    exact (Finset.mem_sdiff.mp haOut).2 (hch_WB w hwWB a haPT hwa)
  have hchild_out : ∀ u ∈ P_out \ K, ∃ c ∈ P_out, G.dir u c := by
    intro u hu
    obtain ⟨huOut, huNotK⟩ := Finset.mem_sdiff.mp hu
    obtain ⟨huP', huNotB⟩ := Finset.mem_sdiff.mp huOut
    have huAnc : u ∈ G.ancIn P' X_B := hancXB.symm ▸ huP'
    rcases G.mem_ancIn_iff.mp huAnc with ⟨x, hx, _, hpath⟩
    rcases Relation.ReflTransGen.cases_head hpath with rfl | ⟨c, huc, _⟩
    · exact absurd (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1 huNotB
    · have hcNotB : c ∉ B := by
        intro hcB
        by_cases huX' : u ∈ X'
        · exact huNotK (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huX', huNotB⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hcB, huc.2.2⟩⟩)
        · have huNotXE : u ∉ X_E := fun h => huX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, huP'⟩)
          exact huNotB (hno_WE_to_B c hcB u (Finset.mem_sdiff.mpr ⟨hP'PE huP', huNotXE⟩) huc.2.2)
      exact ⟨c, Finset.mem_sdiff.mpr ⟨huc.2.1, hcNotB⟩, huc.2.2⟩
  have hconn_A : ∀ u ∈ P_out, ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) u a := by
    intro u huOut
    obtain ⟨huP', huNotB⟩ := Finset.mem_sdiff.mp huOut
    have hvu := ((mem_r4Comp_iff G).mp (hr4'.symm ▸ huP')).2
    have hwalk : ∀ z, Relation.ReflTransGen (r4Adj G X' P') v z → z ∉ B →
        ∃ a ∈ A_ent, Relation.ReflTransGen (r4Adj G X_out P_out) z a := by
      intro z hp; induction hp with
      | refl => intro h; exact absurd hvB h
      | @tail c d hvc hcd ihp =>
        intro hdNotB
        have hdP' : d ∈ P' := by rcases hcd with h | h; exact h.2.1; exact h.1
        have hdOut : d ∈ P_out := Finset.mem_sdiff.mpr ⟨hdP', hdNotB⟩
        by_cases hcB : c ∈ B
        · rcases hcd with ⟨hcP', _, hcNotX', hdir⟩ | ⟨_, _, hdNotX', hdir⟩
          · have hcNotXE : c ∉ X_E := fun h => hcNotX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, hcP'⟩)
            have hcWB : c ∈ W_B := Finset.mem_sdiff.mpr ⟨hcB, hcNotXE⟩
            exact ⟨d, Finset.mem_filter.mpr ⟨hdOut, c, hcWB, hdir⟩, Relation.ReflTransGen.refl⟩
          · exfalso
            have hdNotXE : d ∉ X_E := fun h => hdNotX' (hX'eq.symm ▸ Finset.mem_inter.mpr ⟨h, hdP'⟩)
            exact hdNotB (hno_WE_to_B c hcB d (Finset.mem_sdiff.mpr ⟨hP'PE hdP', hdNotXE⟩) hdir)
        · obtain ⟨a, haA, hca⟩ := ihp hcB
          have hcP' : c ∈ P' := by rcases hcd with h | h; exact h.1; exact h.2.1
          have hcOut : c ∈ P_out := Finset.mem_sdiff.mpr ⟨hcP', hcB⟩
          have hstep : r4Adj G X_out P_out d c := by
            rcases hcd with ⟨_, _, hcNotX', hdir⟩ | ⟨_, _, hdNotX', hdir⟩
            · exact Or.inr ⟨hcOut, hdOut, fun h => hcNotX' (Finset.mem_sdiff.mp h).1, hdir⟩
            · exact Or.inl ⟨hdOut, hcOut, fun h => hdNotX' (Finset.mem_sdiff.mp h).1, hdir⟩
          exact ⟨a, haA, Relation.ReflTransGen.head hstep hca⟩
    exact hwalk u hvu huNotB
  have hA_ne : A_ent.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hPout_ne
    obtain ⟨a, haA, _⟩ := hconn_A u₀ hu₀
    exact ⟨a, haA⟩
  exact ⟨X', P', hX'P', hP'PE, hX'eq, hBP', hancXB, hr4', hcanB, hB_sub_PT, hWB_sub_WT,
    hch_WB, hno_WE_to_B, hPout_ne, hA_ne, hdisj_PT_A, hchild_out, hconn_A⟩

end Dichotomy

end TCBoundaryTheorem
end Causality
