import Causality.TCWalshMultiChar

/-!
# General-$n$ Telescoping XOR Hyper-Trek Walsh-Fourier Engine (`TCWalshHyperTrek`)

Formalizes the general-$n$ **Telescoping XOR Hyper-Trek Walsh-Fourier Model** on arbitrary
semi-Markovian ADMGs `G : SemiMarkovianGraph V U` — the single elementary mechanism that yields
exact rational two-model non-identifiability witnesses for **all 63 / 63** 4-node ADMG
`(dir + bi)`-critical `σ ≥ 3` triples and all non-Leibniz Markovian trek-cancellation cases.

## Architecture
1. **`HyperTrekGadget G L1`**: An independent Channel-0 Walsh-Fourier gadget attached to a single
   Channel-1 bit `target : ObsBit L1`, consisting of:
   - its own local `WalshLayout G` (Channel-0 observed bits and independent latent bits),
   - fixed couplings `c0 : ObsBit layout → ℝ` (`|c0 vb| < 1`),
   - a target parity character `(gammaObs, gammaLat)` on valid parents of `target.1` in `G`,
   - a cancellation constant `cTrek : ℝ`, defining the bounded bilinear gate
     `Γ_g(o, l) = (∏ pb ∈ gammaObs, wchi (o pb)) * (∏ lb ∈ gammaLat, wchi (l lb)) - cTrek`.
2. **`hypertrekModel` & `hypertrekModel_pos`**: Combines a Channel-1 `WalshLayout G` with any
   finite family `gs : ι → HyperTrekGadget G L1` into a strictly positive `CausalModel G` whenever
   `∀ vb, |c1 vb| * ∏ g ∈ att vb, (1 + |cTrek g|) < 1`.
3. **`hypertrekModel_QXY_expand`**: Exact factored query expansion! Because Channel-1 and every
   gadget `g : ι` occupy disjoint observed and latent bit coordinates, for every `(X, Y)` and `obs`,
   `QXY X Y obs` expands over Channel-1 `WalshValid` subsets `M ⊆ activeBits L1 P` with each
   gadget `g` contributing `gadgetExpectGamma (gs g) X Y (obs0 g)` when `(gs g).target ∈ M` and
   `gadgetExpectOne (gs g) X Y (obs0 g)` when `(gs g).target ∉ M`.
4. **`gadgetExpectGamma_expand`, `telescoping_xor_annihilates`, `telescoping_xor_survives`**:
   - Exact Walsh expansion of `gadgetExpectGamma` for any gadget `g`.
   - **Telescoping XOR Annihilation Theorem**: If `A ⊆ activeBits g.layout P` supports `g.c0`,
     telescopes mod 2 onto `(g.gammaObs, g.gammaLat)` with `g.cTrek = ∏ vb ∈ A, g.c0 vb`, and
     `∅` is the unique `WalshValid` subset of `A` for `(X, P)`, then `gadgetExpectGamma g X Y o0 = 0`
     identically for EVERY observation `o0`!
   - **Telescoping XOR Survival Theorem**: If `g.c0 ≥ 0`, `g.cTrek > 0`, and no `WalshValidGamma`
     subset of `A ∩ activeBits g.layout P_T` exists (e.g., an intervention `Y_T` removes a bit of
     the telescope), then `gadgetExpectGamma g X_T Y_T obsFalse < 0` (strictly nonzero!).
5. **Master Hyper-Trek Non-Identifiability Theorems (`not_PGIdentifiable_of_hypertrek_monomials`,
   `not_PGIdentifiable_of_hypertrek_z2`, `not_PGIdentifiable_of_hypertrek_torus`)**:
   Any `ℤ₂` sign-flip or `ℝ_{>0}`-torus scaling matching all non-annihilated Channel-1 valid
   monomials of every input `p ∈ 𝒟` while moving the target `T` proves `¬ PGIdentifiable G 𝒟 X_T Y_T`.
-/

open scoped BigOperators Classical

namespace Causality
namespace TCWalshHyperTrek

open CausalModel GeneralizedQ PartialScope TCWalshMultiChar

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Hyper-Trek Gadget Specification and Expectation Operators -/

section GadgetDef

variable {G : SemiMarkovianGraph V U}

/-- An independent Channel-0 Hyper-Trek gadget attached to a single Channel-1 bit `target` of `L1`. -/
structure HyperTrekGadget (G : SemiMarkovianGraph V U) (L1 : WalshLayout G) where
  target : ObsBit L1
  layout : WalshLayout G
  c0 : ObsBit layout → ℝ
  hc0 : ∀ vb, |c0 vb| < 1
  gammaObs : Finset (ObsBit layout)
  gammaLat : Finset (LatBit layout)
  gammaObs_dir : ∀ pb ∈ gammaObs, G.dir pb.1 target.1
  gammaLat_child : ∀ lb ∈ gammaLat, G.uHasChild lb.1 target.1
  cTrek : ℝ

variable {L1 : WalshLayout G}

/-- The bounded bilinear cancellation gate `Γ_g(o, l) = χ_{gammaObs}(o) * χ_{gammaLat}(l) - cTrek`. -/
def gammaVal (g : HyperTrekGadget G L1)
    (o : ObsAssign (walshDom g.layout)) (l : ∀ u : U, g.layout.BitU u → Bool) : ℝ :=
  (∏ pb ∈ g.gammaObs, wchi (o pb.1 pb.2)) * (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2)) - g.cTrek

lemma abs_gammaVal_le (g : HyperTrekGadget G L1)
    (o : ObsAssign (walshDom g.layout)) (l : ∀ u : U, g.layout.BitU u → Bool) :
    |gammaVal g o l| ≤ 1 + |g.cTrek| := by
  unfold gammaVal
  have h1 : |(∏ pb ∈ g.gammaObs, wchi (o pb.1 pb.2)) *
      (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))| = 1 := by
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod,
      Finset.prod_eq_one (fun _ _ => abs_wchi _),
      Finset.prod_eq_one (fun _ _ => abs_wchi _), mul_one]
  calc |(∏ pb ∈ g.gammaObs, wchi (o pb.1 pb.2)) *
        (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2)) - g.cTrek|
      ≤ |(∏ pb ∈ g.gammaObs, wchi (o pb.1 pb.2)) *
          (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))| + |g.cTrek| := abs_sub _ _
    _ = 1 + |g.cTrek| := by rw [h1]

/-- Gadget expectation WITHOUT `Γ_g` (just the gadget's own `QXY X Y obs`). -/
noncomputable def gadgetExpectOne (g : HyperTrekGadget G L1)
    (X Y : Finset V) (obs : ObsAssign (walshDom g.layout)) : ℝ :=
  (walshModel g.layout g.c0 g.hc0).QXY X Y obs

/-- Gadget expectation WITH `Γ_g` multiplied inside the `(o', l)` sum of `QXY X Y obs`. -/
noncomputable def gadgetExpectGamma (g : HyperTrekGadget G L1)
    (X Y : Finset V) (obs : ObsAssign (walshDom g.layout)) : ℝ :=
  ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
    ∑ l : ∀ u : U, g.layout.BitU u → Bool,
      gammaVal g o' l *
      (∏ v ∈ Finset.univ \ Y, (walshModel g.layout g.c0 g.hc0).pV v o' l) *
      (∏ u : U, (walshModel g.layout g.c0 g.hc0).pU u (l u))

/-- Occurrence count of observed bit `qb` in `N` shifted by `gammaObs`. -/
def obsOccGamma (g : HyperTrekGadget G L1) (N : Finset (ObsBit g.layout))
    (qb : ObsBit g.layout) : ℕ :=
  obsOcc g.layout N qb + if qb ∈ g.gammaObs then 1 else 0

/-- Occurrence count of latent bit `lb` in `N` shifted by `gammaLat`. -/
def latOccGamma (g : HyperTrekGadget G L1) (N : Finset (ObsBit g.layout))
    (lb : LatBit g.layout) : ℕ :=
  latOcc g.layout N lb + if lb ∈ g.gammaLat then 1 else 0

/-- `WalshValidGamma g X P N`: every summed observed bit and every latent bit has EVEN total
occurrence count in `N` plus the `Γ_g` character. -/
def WalshValidGamma (g : HyperTrekGadget G L1) (X P : Finset V)
    (N : Finset (ObsBit g.layout)) : Prop :=
  (∀ qb : ObsBit g.layout, qb.1 ∈ P \ X → Even (obsOccGamma g N qb)) ∧
  (∀ lb : LatBit g.layout, Even (latOccGamma g N lb))

/-- **Exact Walsh Expansion of `gadgetExpectGamma` (`gadgetExpectGamma_expand`):**
Evaluates `gadgetExpectGamma g X Y obs` as a positive constant times the difference between the
`WalshValidGamma` sum and `g.cTrek` times the `WalshValid` sum! -/
theorem gadgetExpectGamma_expand (g : HyperTrekGadget G L1)
    (X Y : Finset V) (obs : ObsAssign (walshDom g.layout)) :
    let P := Finset.univ \ Y
    let SumObs := Finset.univ.filter (fun qb : ObsBit g.layout => qb.1 ∈ P \ X)
    gadgetExpectGamma g X Y obs =
      (1 / 2 : ℝ) ^ ((activeBits g.layout P).card - SumObs.card) *
      ((∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValidGamma g X P),
          (∏ vb ∈ N, g.c0 vb) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g N qb)) -
       g.cTrek *
       (∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValid g.layout X P),
          (∏ vb ∈ N, g.c0 vb) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc g.layout N qb))) := by
  intro P SumObs
  -- Split `gammaVal = χ_gamma - cTrek` inside `gadgetExpectGamma`!
  have hsplit : gadgetExpectGamma g X Y obs =
      (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
        ∑ l : ∀ u : U, g.layout.BitU u → Bool,
          ((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) *
           (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
          (∏ v ∈ P, (walshModel g.layout g.c0 g.hc0).pV v o' l) *
          (∏ u : U, (walshModel g.layout g.c0 g.hc0).pU u (l u))) -
      g.cTrek * (walshModel g.layout g.c0 g.hc0).QXY X Y obs := by
    unfold gadgetExpectGamma gammaVal CausalModel.QXY CausalModel.Q
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro o' _
    change (∑ l : ∀ u : U, g.layout.BitU u → Bool, _) =
      (∑ l : ∀ u : U, g.layout.BitU u → Bool, _) -
      g.cTrek * ∑ l : ∀ u : U, g.layout.BitU u → Bool, _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [hsplit, walshModel_QXY_expand g.layout g.c0 g.hc0 X Y obs]
  -- Now expand the first term (with `χ_gamma`) identically to `walshModel_QXY_expand`!
  let L := g.layout
  let eL : (∀ u : U, L.BitU u → Bool) ≃ (LatBit L → Bool) :=
    { toFun := fun l lb => l lb.1 lb.2
      invFun := fun f u b => f ⟨u, b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPU_const : ∀ l : ∀ u : U, L.BitU u → Bool,
      ∏ u : U, (walshModel L g.c0 g.hc0).pU u (l u) = (1 / 2 : ℝ) ^ Fintype.card (LatBit L) := by
    intro l
    show ∏ u : U, (1 / 2 : ℝ) ^ Fintype.card (L.BitU u) = (1 / 2 : ℝ) ^ Fintype.card (LatBit L)
    rw [Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
  have hPV_expand : ∀ (o' : ObsAssign (walshDom L)) (l : ∀ u : U, L.BitU u → Bool),
      ((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) *
       (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
      (∏ v ∈ P, (walshModel L g.c0 g.hc0).pV v o' l) =
      (1 / 2 : ℝ) ^ (activeBits L P).card *
      ∑ N ∈ (activeBits L P).powerset,
        (∏ vb ∈ N, g.c0 vb) *
        (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
        (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb) := by
    intro o' l
    have hflat : ∏ v ∈ P, (walshModel L g.c0 g.hc0).pV v o' l =
        ∏ vb ∈ activeBits L P, (1 / 2 : ℝ) * (1 + g.c0 vb * bitChar L vb.1 vb.2 o' l) := by
      show ∏ v ∈ P, ∏ b : L.BitV v, (1 / 2 : ℝ) * (1 + g.c0 ⟨v, b⟩ * bitChar L v b o' l) = _
      rw [← Finset.prod_sigma P (fun v => (Finset.univ : Finset (L.BitV v)))
        (fun vb => (1 / 2 : ℝ) * (1 + g.c0 vb * bitChar L vb.1 vb.2 o' l))]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext ⟨v, b⟩; simp [activeBits]
    rw [hflat, Finset.prod_mul_distrib, Finset.prod_const]
    have hcomm : ∏ vb ∈ activeBits L P, (1 + g.c0 vb * bitChar L vb.1 vb.2 o' l) =
        ∏ vb ∈ activeBits L P, (g.c0 vb * bitChar L vb.1 vb.2 o' l + 1) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [hcomm, Finset.prod_add]
    rw [show ((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) * (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
        ((1 / 2 : ℝ) ^ (activeBits L P).card *
          ∑ N ∈ (activeBits L P).powerset,
            (∏ vb ∈ N, g.c0 vb * bitChar L vb.1 vb.2 o' l) * ∏ _ ∈ activeBits L P \ N, (1 : ℝ)) =
        (1 / 2 : ℝ) ^ (activeBits L P).card *
        (((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) * (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
          ∑ N ∈ (activeBits L P).powerset,
            (∏ vb ∈ N, g.c0 vb * bitChar L vb.1 vb.2 o' l) * ∏ _ ∈ activeBits L P \ N, (1 : ℝ)) by ring]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro N _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    have hchar : ∏ vb ∈ N, bitChar L vb.1 vb.2 o' l =
        (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L N qb) *
        (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L N lb) := by
      unfold bitChar
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · have h1 : ∏ vb ∈ N, wchi (o' vb.1 vb.2) =
            ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ (N.filter (fun vb => vb = qb)).card := by
          have hfib : ∀ qb : ObsBit L,
              wchi (o' qb.1 qb.2) ^ (N.filter (fun vb => vb = qb)).card =
              ∏ vb ∈ N.filter (fun vb => vb = qb), wchi (o' vb.1 vb.2) := by
            intro qb; rw [← Finset.prod_const]
            exact Finset.prod_congr rfl (fun vb hvb => by rw [(Finset.mem_filter.mp hvb).2])
          symm; simp_rw [hfib]
          exact Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (ObsBit L))) (g := id)
            (f := fun vb => wchi (o' vb.1 vb.2)) (fun _ _ => Finset.mem_univ _)
        have h2 : ∏ vb ∈ N, ∏ pb ∈ L.paObs vb.1 vb.2, wchi (o' pb.1 pb.2) =
            ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ (N.filter (fun vb => qb ∈ L.paObs vb.1 vb.2)).card := by
          have hrew : ∏ vb ∈ N, ∏ pb ∈ L.paObs vb.1 vb.2, wchi (o' pb.1 pb.2) =
              ∏ vb ∈ N, ∏ qb : ObsBit L, if qb ∈ L.paObs vb.1 vb.2 then wchi (o' qb.1 qb.2) else 1 := by
            apply Finset.prod_congr rfl; intro vb _
            rw [← Finset.prod_filter]
            refine Finset.prod_congr (by ext qb; simp) (fun _ _ => rfl)
          rw [hrew, Finset.prod_comm]
          apply Finset.prod_congr rfl; intro qb _
          rw [← Finset.prod_filter, Finset.prod_const]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun qb _ => by rw [← pow_add]; rfl)
      · have hrew : ∏ vb ∈ N, ∏ lb ∈ L.paLat vb.1 vb.2, wchi (l lb.1 lb.2) =
            ∏ vb ∈ N, ∏ lb : LatBit L, if lb ∈ L.paLat vb.1 vb.2 then wchi (l lb.1 lb.2) else 1 := by
          apply Finset.prod_congr rfl; intro vb _
          rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext lb; simp) (fun _ _ => rfl)
        rw [hrew, Finset.prod_comm]
        apply Finset.prod_congr rfl; intro lb _
        rw [← Finset.prod_filter, Finset.prod_const]; rfl
    have hgObs : ∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2) =
        ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ (if qb ∈ g.gammaObs then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun qb => qb ∈ g.gammaObs)]
      have h1 : ∏ qb ∈ Finset.univ.filter (fun qb => qb ∈ g.gammaObs),
          wchi (o' qb.1 qb.2) ^ (if qb ∈ g.gammaObs then 1 else 0) =
          ∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2) := by
        refine Finset.prod_congr (by ext qb; simp) (fun qb hqb => by simp [hqb])
      have h2 : ∏ qb ∈ Finset.univ.filter (fun qb => ¬ qb ∈ g.gammaObs),
          wchi (o' qb.1 qb.2) ^ (if qb ∈ g.gammaObs then 1 else 0) = 1 :=
        Finset.prod_eq_one (fun qb hqb => by
          have hm : qb ∉ g.gammaObs := (Finset.mem_filter.mp hqb).2
          simp [hm])
      rw [h1, h2, mul_one]
    have hgLat : ∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2) =
        ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ (if lb ∈ g.gammaLat then 1 else 0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun lb => lb ∈ g.gammaLat)]
      have h1 : ∏ lb ∈ Finset.univ.filter (fun lb => lb ∈ g.gammaLat),
          wchi (l lb.1 lb.2) ^ (if lb ∈ g.gammaLat then 1 else 0) =
          ∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2) := by
        refine Finset.prod_congr (by ext lb; simp) (fun lb hlb => by simp [hlb])
      have h2 : ∏ lb ∈ Finset.univ.filter (fun lb => ¬ lb ∈ g.gammaLat),
          wchi (l lb.1 lb.2) ^ (if lb ∈ g.gammaLat then 1 else 0) = 1 :=
        Finset.prod_eq_one (fun lb hlb => by
          have hm : lb ∉ g.gammaLat := (Finset.mem_filter.mp hlb).2
          simp [hm])
      rw [h1, h2, mul_one]
    have hcombObs : (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ (if qb ∈ g.gammaObs then 1 else 0)) *
        (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L N qb) =
        ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun qb _ => by rw [← pow_add, add_comm]; rfl)
    have hcombLat : (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ (if lb ∈ g.gammaLat then 1 else 0)) *
        (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L N lb) =
        ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun lb _ => by rw [← pow_add, add_comm]; rfl)
    rw [hchar, hgObs, hgLat]
    calc ((∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ if qb ∈ g.gammaObs then 1 else 0) *
          (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ if lb ∈ g.gammaLat then 1 else 0)) *
          ((∏ vb ∈ N, g.c0 vb) *
           ((∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L N qb) *
            (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L N lb)))
        = (∏ vb ∈ N, g.c0 vb) *
          ((∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ if qb ∈ g.gammaObs then 1 else 0) *
           (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L N qb)) *
          ((∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ if lb ∈ g.gammaLat then 1 else 0) *
           (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L N lb)) := by ring
      _ = (∏ vb ∈ N, g.c0 vb) *
          (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
          (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb) := by rw [hcombObs, hcombLat]
  have hFirst :
      (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
        ∑ l : ∀ u : U, L.BitU u → Bool,
          ((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) *
           (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
          (∏ v ∈ P, (walshModel L g.c0 g.hc0).pV v o' l) *
          (∏ u : U, (walshModel L g.c0 g.hc0).pU u (l u))) =
      (1 / 2 : ℝ) ^ ((activeBits L P).card - SumObs.card) *
      ∑ N ∈ (activeBits L P).powerset.filter (WalshValidGamma g X P),
        (∏ vb ∈ N, g.c0 vb) *
        (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g N qb) := by
    have hstep1 :
        (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
          ∑ l : ∀ u : U, L.BitU u → Bool,
            ((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) *
             (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
            (∏ v ∈ P, (walshModel L g.c0 g.hc0).pV v o' l) *
            (∏ u : U, (walshModel L g.c0 g.hc0).pU u (l u))) =
        (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
        ∑ N ∈ (activeBits L P).powerset,
          (∏ vb ∈ N, g.c0 vb) *
          (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
            ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
          (∑ l : ∀ u : U, L.BitU u → Bool,
            ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb) := by
      have hrw : ∀ o' l,
          ((∏ pb ∈ g.gammaObs, wchi (o' pb.1 pb.2)) *
           (∏ lb ∈ g.gammaLat, wchi (l lb.1 lb.2))) *
          (∏ v ∈ P, (walshModel L g.c0 g.hc0).pV v o' l) *
          (∏ u : U, (walshModel L g.c0 g.hc0).pU u (l u)) =
          ((1 / 2 : ℝ) ^ (activeBits L P).card *
            ∑ N ∈ (activeBits L P).powerset,
              (∏ vb ∈ N, g.c0 vb) *
              (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
              (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb)) *
          (1 / 2 : ℝ) ^ Fintype.card (LatBit L) := fun o' l => by rw [hPV_expand o' l, hPU_const l]
      trans (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
          ∑ l : ∀ u : U, L.BitU u → Bool,
            ((1 / 2 : ℝ) ^ (activeBits L P).card *
              ∑ N ∈ (activeBits L P).powerset,
                (∏ vb ∈ N, g.c0 vb) *
                (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
                (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb)) *
            (1 / 2 : ℝ) ^ Fintype.card (LatBit L))
      · exact Finset.sum_congr rfl (fun o' _ => Finset.sum_congr rfl (fun l _ => hrw o' l))
      rw [Finset.mul_sum]
      trans (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
          ∑ N ∈ (activeBits L P).powerset,
            (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
            (∏ vb ∈ N, g.c0 vb) *
            (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
            (∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb))
      · apply Finset.sum_congr rfl; intro o' _
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro N _
        apply Finset.sum_congr rfl; intro l _; ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro N _
        symm
        rw [show (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
              ((∏ vb ∈ N, g.c0 vb) *
                (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
                  ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) *
                ∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb) =
            ((1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
              (∏ vb ∈ N, g.c0 vb) *
              ∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb) *
              ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
                ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb by ring]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro o' _; ring
    rw [hstep1]
    have hLatSum : ∀ N : Finset (ObsBit L),
        (∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOccGamma g N lb) =
        if ∀ lb : LatBit L, Even (latOccGamma g N lb) then (2 : ℝ) ^ Fintype.card (LatBit L) else 0 := by
      intro N
      rw [← Equiv.sum_comp eL.symm]
      have hsimp : ∀ f : LatBit L → Bool,
          ∏ lb : LatBit L, wchi (eL.symm f lb.1 lb.2) ^ latOccGamma g N lb =
          ∏ lb : LatBit L, wchi (f lb) ^ latOccGamma g N lb := fun _ => rfl
      simp_rw [hsimp]
      rw [← Fintype.prod_sum (fun lb b => wchi b ^ latOccGamma g N lb)]
      simp_rw [sum_wchi_pow_bool]
      split_ifs with hall
      · rw [Finset.prod_congr rfl (fun lb _ => if_pos (hall lb)), Finset.prod_const, Finset.card_univ]
      · obtain ⟨lb, hlb⟩ := Classical.not_forall.mp hall
        exact Finset.prod_eq_zero (Finset.mem_univ lb) (if_neg hlb)
    have hObsSum : ∀ N : Finset (ObsBit L),
        (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
          ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb) =
        (if ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOccGamma g N qb) then (2 : ℝ) ^ SumObs.card else 0) *
        (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g N qb) := by
      intro N
      let mkO : (SumObs → Bool) → ObsAssign (walshDom L) := fun f v b =>
        if h : (⟨v, b⟩ : ObsBit L) ∈ SumObs then f ⟨⟨v, b⟩, h⟩ else obs v b
      have hAg_iff : ∀ o' : ObsAssign (walshDom L),
          AgreeOn (X ∪ Y) o' obs ↔ ∀ qb : ObsBit L, qb ∉ SumObs → o' qb.1 qb.2 = obs qb.1 qb.2 := by
        intro o'; constructor
        · intro h qb hqb
          have hv : qb.1 ∈ X ∪ Y := by
            by_contra hnot; apply hqb
            simp only [SumObs, P, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            exact ⟨fun hy => hnot (Finset.mem_union_right _ hy),
              fun hx => hnot (Finset.mem_union_left _ hx)⟩
          exact congrFun (h qb.1 hv) qb.2
        · intro h v hv; funext b; apply h ⟨v, b⟩
          simp only [SumObs, P, L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          rintro ⟨hvY, hvX⟩
          rcases Finset.mem_union.mp hv with h1 | h2
          · exact hvX h1
          · exact hvY h2
      have hbij : ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
            ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOccGamma g N qb =
          ∑ f : SumObs → Bool,
            (∏ qb : SumObs, wchi (f qb) ^ obsOccGamma g N qb.val) *
            (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g N qb) := by
        refine Finset.sum_bij (fun o' _ qb => o' qb.val.1 qb.val.2)
          (fun _ _ => Finset.mem_univ _)
          (fun o₁ ho₁ o₂ ho₂ heq => by
            funext v b
            by_cases hmem : (⟨v, b⟩ : ObsBit L) ∈ SumObs
            · exact congrFun heq ⟨⟨v, b⟩, hmem⟩
            · rw [(hAg_iff o₁).mp (Finset.mem_filter.mp ho₁).2 ⟨v, b⟩ hmem,
                (hAg_iff o₂).mp (Finset.mem_filter.mp ho₂).2 ⟨v, b⟩ hmem])
          (fun f _ => ⟨mkO f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (hAg_iff (mkO f)).mpr (fun qb hqb => by simp [mkO, hqb])⟩, by
              funext qb; simp [mkO, qb.2]⟩)
          (fun o' ho' => by
            rw [← Finset.prod_sdiff (Finset.subset_univ SumObs), mul_comm]
            congr 1
            · rw [← Finset.prod_coe_sort SumObs]
            · apply Finset.prod_congr rfl; intro qb hqb
              rw [(hAg_iff o').mp (Finset.mem_filter.mp ho').2 qb (Finset.mem_sdiff.mp hqb).2])
      rw [hbij, ← Finset.sum_mul]
      congr 1
      rw [← Fintype.prod_sum (fun (qb : SumObs) (b : Bool) => wchi b ^ obsOccGamma g N qb.val)]
      simp_rw [sum_wchi_pow_bool]
      have hiff : (∀ qb : SumObs, Even (obsOccGamma g N qb.val)) ↔
          (∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOccGamma g N qb)) := by
        constructor
        · intro h qb hqb; exact h ⟨qb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqb⟩⟩
        · intro h qb; exact h qb.val (Finset.mem_filter.mp qb.2).2
      by_cases hall : ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOccGamma g N qb)
      · rw [if_pos hall]
        have h1 : ∀ qb : SumObs, (if Even (obsOccGamma g N qb.val) then (2 : ℝ) else 0) = 2 :=
          fun qb => if_pos (hiff.mpr hall qb)
        simp_rw [h1]; simp [Fintype.card_coe]
      · rw [if_neg hall]
        have hnot : ¬ ∀ qb : SumObs, Even (obsOccGamma g N qb.val) := fun h => hall (hiff.mp h)
        obtain ⟨qb, hqb⟩ := Classical.not_forall.mp hnot
        exact Finset.prod_eq_zero (Finset.mem_univ qb) (if_neg hqb)
    simp_rw [hLatSum, hObsSum]
    have hSum_le : SumObs.card ≤ (activeBits L P).card :=
      Finset.card_le_card (fun qb hqb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqb).2).1⟩)
    have hpow_comb : (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
        (2 : ℝ) ^ SumObs.card * (2 : ℝ) ^ Fintype.card (LatBit L) =
        (1 / 2 : ℝ) ^ ((activeBits L P).card - SumObs.card) := by
      have hlat : (1 / 2 : ℝ) ^ Fintype.card (LatBit L) * (2 : ℝ) ^ Fintype.card (LatBit L) = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      have hobs : (1 / 2 : ℝ) ^ (activeBits L P).card * (2 : ℝ) ^ SumObs.card =
          (1 / 2 : ℝ) ^ ((activeBits L P).card - SumObs.card) := by
        have hadd : (activeBits L P).card = ((activeBits L P).card - SumObs.card) + SumObs.card := by omega
        conv_lhs => rw [hadd, pow_add]
        have h1 : (1 / 2 : ℝ) ^ SumObs.card * (2 : ℝ) ^ SumObs.card = 1 := by
          rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
        rw [mul_assoc, h1, mul_one]
      calc (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
            (2 : ℝ) ^ SumObs.card * (2 : ℝ) ^ Fintype.card (LatBit L)
          = ((1 / 2 : ℝ) ^ (activeBits L P).card * (2 : ℝ) ^ SumObs.card) *
            ((1 / 2 : ℝ) ^ Fintype.card (LatBit L) * (2 : ℝ) ^ Fintype.card (LatBit L)) := by ring
        _ = (1 / 2 : ℝ) ^ ((activeBits L P).card - SumObs.card) * 1 := by rw [hobs, hlat]
        _ = _ := mul_one _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro N _
    by_cases hV : WalshValidGamma g X P N
    · have hV1 : ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOccGamma g N qb) := hV.1
      have hV2 : ∀ lb : LatBit L, Even (latOccGamma g N lb) := hV.2
      rw [if_pos hV, if_pos hV1, if_pos hV2, ← hpow_comb]; ring
    · simp only [hV, ↓reduceIte, mul_zero]
      by_cases h1 : ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOccGamma g N qb)
      · have h2 : ¬ ∀ lb : LatBit L, Even (latOccGamma g N lb) := fun h => hV ⟨h1, h⟩
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
  rw [hFirst]; ring

/-- At `obsFalse`, `gadgetExpectGamma` simplifies to a pure difference of coupling-monomial sums! -/
lemma gadgetExpectGamma_obsFalse (g : HyperTrekGadget G L1) (X Y : Finset V) :
    let P := Finset.univ \ Y
    let SumObs := Finset.univ.filter (fun qb : ObsBit g.layout => qb.1 ∈ P \ X)
    gadgetExpectGamma g X Y (obsFalse g.layout) =
      (1 / 2 : ℝ) ^ ((activeBits g.layout P).card - SumObs.card) *
      ((∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValidGamma g X P), ∏ vb ∈ N, g.c0 vb) -
       g.cTrek *
       (∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValid g.layout X P), ∏ vb ∈ N, g.c0 vb)) := by
  intro P SumObs
  rw [gadgetExpectGamma_expand]
  congr 1; congr 1
  · apply Finset.sum_congr rfl; intro N _
    have h1 : ∏ qb ∈ Finset.univ \ SumObs, wchi (obsFalse g.layout qb.1 qb.2) ^ obsOccGamma g N qb = 1 :=
      Finset.prod_eq_one (fun _ _ => by simp [obsFalse, wchi])
    rw [h1, mul_one]
  · congr 1; apply Finset.sum_congr rfl; intro N _
    have h1 : ∏ qb ∈ Finset.univ \ SumObs, wchi (obsFalse g.layout qb.1 qb.2) ^ obsOcc g.layout N qb = 1 :=
      Finset.prod_eq_one (fun _ _ => by simp [obsFalse, wchi])
    rw [h1, mul_one]

/-! ### Part 2: General-$n$ Telescoping XOR Annihilation & Survival Theorems -/

/-- A subset `A` of gadget bits is a **Telescoping XOR Hyper-Trek** for `g` if:
1. `g.c0` is supported on `A` (`vb ∉ A → g.c0 vb = 0`),
2. The parity of `A` telescopes identically onto `(g.gammaObs, g.gammaLat)` for EVERY bit
   (both observed and latent!),
3. `g.cTrek = ∏ vb ∈ A, g.c0 vb`. -/
def IsTelescopingXOR (g : HyperTrekGadget G L1) (A : Finset (ObsBit g.layout)) : Prop :=
  (∀ vb, vb ∉ A → g.c0 vb = 0) ∧
  (∀ qb : ObsBit g.layout, Even (obsOccGamma g A qb)) ∧
  (∀ lb : LatBit g.layout, Even (latOccGamma g A lb)) ∧
  g.cTrek = ∏ vb ∈ A, g.c0 vb

private lemma obsOcc_add_sdiff {L : WalshLayout G} {A N : Finset (ObsBit L)} (hNA : N ⊆ A)
    (qb : ObsBit L) :
    obsOcc L N qb + obsOcc L (A \ N) qb = obsOcc L A qb := by
  unfold obsOcc
  have hdisj : Disjoint N (A \ N) := Finset.disjoint_sdiff
  have hunion : N ∪ (A \ N) = A := Finset.union_sdiff_of_subset hNA
  have h1 : (N.filter (fun vb => vb = qb)).card + ((A \ N).filter (fun vb => vb = qb)).card =
      (A.filter (fun vb => vb = qb)).card := by
    rw [← Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hunion]
  have h2 : (N.filter (fun vb => qb ∈ L.paObs vb.1 vb.2)).card +
      ((A \ N).filter (fun vb => qb ∈ L.paObs vb.1 vb.2)).card =
      (A.filter (fun vb => qb ∈ L.paObs vb.1 vb.2)).card := by
    rw [← Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ← Finset.filter_union, hunion]
  omega

private lemma latOcc_add_sdiff {L : WalshLayout G} {A N : Finset (ObsBit L)} (hNA : N ⊆ A)
    (lb : LatBit L) :
    latOcc L N lb + latOcc L (A \ N) lb = latOcc L A lb := by
  unfold latOcc
  have hdisj : Disjoint N (A \ N) := Finset.disjoint_sdiff
  have hunion : N ∪ (A \ N) = A := Finset.union_sdiff_of_subset hNA
  rw [← Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    ← Finset.filter_union, hunion]

/-- **Complement Involution Lemma:** Under `IsTelescopingXOR g A`, for ANY `N ⊆ A`,
`WalshValidGamma g X P N ↔ WalshValid g.layout X P (A \ N)`! -/
lemma walshValidGamma_iff_sdiff (g : HyperTrekGadget G L1) {A : Finset (ObsBit g.layout)}
    (htel : IsTelescopingXOR g A) (X P : Finset V) {N : Finset (ObsBit g.layout)} (hNA : N ⊆ A) :
    WalshValidGamma g X P N ↔ WalshValid g.layout X P (A \ N) := by
  obtain ⟨_, hObsE, hLatE, _⟩ := htel
  constructor
  · rintro ⟨hO, hL⟩
    refine ⟨fun qb hqb => ?_, fun lb => ?_⟩
    · have h1 := hO qb hqb
      have h2 := hObsE qb
      have hadd := obsOcc_add_sdiff hNA qb
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
      unfold obsOccGamma at hk1 hk2
      refine ⟨k2 + k1 - obsOcc g.layout N qb - (if qb ∈ g.gammaObs then 1 else 0), ?_⟩; omega
    · have h1 := hL lb
      have h2 := hLatE lb
      have hadd := latOcc_add_sdiff hNA lb
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
      unfold latOccGamma at hk1 hk2
      refine ⟨k2 + k1 - latOcc g.layout N lb - (if lb ∈ g.gammaLat then 1 else 0), ?_⟩; omega
  · rintro ⟨hO, hL⟩
    refine ⟨fun qb hqb => ?_, fun lb => ?_⟩
    · have h1 := hO qb hqb
      have h2 := hObsE qb
      have hadd := obsOcc_add_sdiff hNA qb
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
      unfold obsOccGamma at hk2 ⊢
      refine ⟨k2 - k1, ?_⟩; omega
    · have h1 := hL lb
      have h2 := hLatE lb
      have hadd := latOcc_add_sdiff hNA lb
      obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
      unfold latOccGamma at hk2 ⊢
      refine ⟨k2 - k1, ?_⟩; omega

/-- **General-$n$ Telescoping XOR Annihilation Theorem (`telescoping_xor_annihilates`):**
If `A` is a Telescoping XOR Hyper-Trek for `g`, all bits of `A` are active in `P = univ \ Y`
(`A ⊆ activeBits g.layout P`), and `∅` is the ONLY `WalshValid` subset of `A` for `(X, P)`,
then `gadgetExpectGamma g X Y obs = 0` identically for **EVERY** observation `obs`! -/
theorem telescoping_xor_annihilates (g : HyperTrekGadget G L1) {A : Finset (ObsBit g.layout)}
    (htel : IsTelescopingXOR g A) (X Y : Finset V)
    (hA_act : A ⊆ activeBits g.layout (Finset.univ \ Y))
    (huniq : ∀ N ⊆ A, WalshValid g.layout X (Finset.univ \ Y) N → N = ∅)
    (obs : ObsAssign (walshDom g.layout)) :
    gadgetExpectGamma g X Y obs = 0 := by
  set P := Finset.univ \ Y
  set SumObs := Finset.univ.filter (fun qb : ObsBit g.layout => qb.1 ∈ P \ X)
  rw [gadgetExpectGamma_expand]
  suffices hzero :
      (∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValidGamma g X P),
          (∏ vb ∈ N, g.c0 vb) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g N qb)) -
      g.cTrek *
      (∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValid g.layout X P),
          (∏ vb ∈ N, g.c0 vb) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc g.layout N qb)) = 0 by
    rw [hzero, mul_zero]
  obtain ⟨hsupp, hObsE, hLatE, hcTrek⟩ := htel
  have hprod0 : ∀ N : Finset (ObsBit g.layout), ¬ N ⊆ A → ∏ vb ∈ N, g.c0 vb = 0 := by
    intro N hnot
    obtain ⟨vb, hvbN, hvbNotA⟩ := Finset.not_subset.mp hnot
    exact Finset.prod_eq_zero hvbN (hsupp vb hvbNotA)
  -- First sum reduces to `N = A`!
  have hSum1 :
      (∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValidGamma g X P),
          (∏ vb ∈ N, g.c0 vb) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g N qb)) = g.cTrek := by
    have hA_mem : A ∈ (activeBits g.layout P).powerset.filter (WalshValidGamma g X P) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_act,
        ⟨fun qb _ => hObsE qb, fun lb => hLatE lb⟩⟩
    rw [Finset.sum_eq_single A]
    · have h1 : ∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOccGamma g A qb = 1 :=
        Finset.prod_eq_one (fun qb _ => wchi_pow_even (hObsE qb) _)
      rw [h1, mul_one, hcTrek]
    · intro N hN hne
      by_cases hNA : N ⊆ A
      · exfalso
        have hV : WalshValid g.layout X P (A \ N) :=
          (walshValidGamma_iff_sdiff g ⟨hsupp, hObsE, hLatE, hcTrek⟩ X P hNA).mp
            (Finset.mem_filter.mp hN).2
        have hemp : A \ N = ∅ := huniq (A \ N) Finset.sdiff_subset hV
        exact hne (Finset.Subset.antisymm hNA (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      · rw [hprod0 N hNA, zero_mul]
    · intro h; exact absurd hA_mem h
  -- Second sum reduces to `N = ∅`!
  have hSum0 :
      (∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValid g.layout X P),
          (∏ vb ∈ N, g.c0 vb) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc g.layout N qb)) = 1 := by
    have hemp_mem : (∅ : Finset (ObsBit g.layout)) ∈
        (activeBits g.layout P).powerset.filter (WalshValid g.layout X P) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
      exact ⟨fun qb _ => by simp [obsOcc], fun lb => by simp [latOcc]⟩
    rw [Finset.sum_eq_single ∅]
    · have h1 : ∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc g.layout ∅ qb = 1 :=
        Finset.prod_eq_one (fun qb _ => by simp [obsOcc])
      simp [h1]
    · intro N hN hne
      by_cases hNA : N ⊆ A
      · exact absurd (huniq N hNA (Finset.mem_filter.mp hN).2) hne
      · rw [hprod0 N hNA, zero_mul]
    · intro h; exact absurd hemp_mem h
  rw [hSum1, hSum0]; ring

/-- **General-$n$ Telescoping XOR Survival Theorem (`telescoping_xor_survives`):**
If `g.c0` is nonnegative on `A` and zero outside `A`, `g.cTrek > 0`, and NO subset
`N ⊆ A ∩ activeBits g.layout P_T` is `WalshValidGamma g X_T P_T` (e.g. `Y_T` intervenes on a node
of the telescope), then `gadgetExpectGamma g X_T Y_T (obsFalse g.layout) < 0` (strictly nonzero)! -/
theorem telescoping_xor_survives (g : HyperTrekGadget G L1) {A : Finset (ObsBit g.layout)}
    (hsupp : ∀ vb, vb ∉ A → g.c0 vb = 0) (hc0_nonneg : ∀ vb ∈ A, 0 ≤ g.c0 vb)
    (hcTrek_pos : 0 < g.cTrek) (X_T Y_T : Finset V)
    (hnoGamma : ∀ N ⊆ A ∩ activeBits g.layout (Finset.univ \ Y_T),
      ¬ WalshValidGamma g X_T (Finset.univ \ Y_T) N) :
    gadgetExpectGamma g X_T Y_T (obsFalse g.layout) < 0 := by
  set P := Finset.univ \ Y_T
  rw [gadgetExpectGamma_obsFalse]
  have hS1 : ∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValidGamma g X_T P),
      ∏ vb ∈ N, g.c0 vb = 0 := by
    apply Finset.sum_eq_zero; intro N hN
    by_cases hNA : N ⊆ A
    · exfalso
      exact hnoGamma N (Finset.subset_inter hNA (Finset.mem_powerset.mp (Finset.mem_filter.mp hN).1))
        (Finset.mem_filter.mp hN).2
    · obtain ⟨vb, hvbN, hvbNotA⟩ := Finset.not_subset.mp hNA
      exact Finset.prod_eq_zero hvbN (hsupp vb hvbNotA)
  have hS0 : 0 < ∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValid g.layout X_T P),
      ∏ vb ∈ N, g.c0 vb := by
    have hemp_mem : (∅ : Finset (ObsBit g.layout)) ∈
        (activeBits g.layout P).powerset.filter (WalshValid g.layout X_T P) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        ⟨fun qb _ => by simp [obsOcc], fun lb => by simp [latOcc]⟩⟩
    refine Finset.sum_pos' (fun N _ => ?_) ⟨∅, hemp_mem, by simp⟩
    by_cases hNA : N ⊆ A
    · exact Finset.prod_nonneg (fun vb hvb => hc0_nonneg vb (hNA hvb))
    · obtain ⟨vb, hvbN, hvbNotA⟩ := Finset.not_subset.mp hNA
      rw [Finset.prod_eq_zero hvbN (hsupp vb hvbNotA)]
  rw [hS1, zero_sub]
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ ((activeBits g.layout P).card -
      (Finset.univ.filter (fun qb : ObsBit g.layout => qb.1 ∈ P \ X_T)).card) := by positivity
  have hprod_pos : 0 < g.cTrek * ∑ N ∈ (activeBits g.layout P).powerset.filter (WalshValid g.layout X_T P),
      ∏ vb ∈ N, g.c0 vb := mul_pos hcTrek_pos hS0
  exact mul_neg_of_pos_of_neg hpow (neg_lt_zero.mpr hprod_pos)

end GadgetDef

/-! ### Part 3: Combined Hyper-Trek `CausalModel` & Exact Factored Expansion -/

section CombinedModel

variable {G : SemiMarkovianGraph V U} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Combined observation domain: Channel-1 bits `L1.BitV v → Bool` × per-gadget Channel-0 bits. -/
def hypertrekDom (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1) : ObsDomain V where
  Dom v := (L1.BitV v → Bool) × (∀ g : ι, (gs g).layout.BitV v → Bool)
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨(fun _ => false, fun _ _ => false)⟩

/-- All-false observation assignment on `hypertrekDom L1 gs`. -/
def htObsFalse (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1) :
    ObsAssign (hypertrekDom L1 gs) :=
  fun _ => (fun _ => false, fun _ _ => false)

/-- Extract Channel-1 observation assignment from combined observation assignment. -/
def obsCh1 {L1 : WalshLayout G} {gs : ι → HyperTrekGadget G L1}
    (o : ObsAssign (hypertrekDom L1 gs)) : ObsAssign (walshDom L1) :=
  fun v => (o v).1

/-- Extract gadget `g`'s Channel-0 observation assignment from combined observation assignment. -/
def obsCh0 {L1 : WalshLayout G} {gs : ι → HyperTrekGadget G L1}
    (o : ObsAssign (hypertrekDom L1 gs)) (g : ι) : ObsAssign (walshDom (gs g).layout) :=
  fun v => (o v).2 g

/-- Extract Channel-1 latent assignment from combined latent assignment. -/
def latCh1 {L1 : WalshLayout G} {gs : ι → HyperTrekGadget G L1}
    (l : ∀ u : U, (L1.BitU u → Bool) × (∀ g : ι, (gs g).layout.BitU u → Bool)) :
    ∀ u : U, L1.BitU u → Bool :=
  fun u => (l u).1

/-- Extract gadget `g`'s Channel-0 latent assignment from combined latent assignment. -/
def latCh0 {L1 : WalshLayout G} {gs : ι → HyperTrekGadget G L1}
    (l : ∀ u : U, (L1.BitU u → Bool) × (∀ g : ι, (gs g).layout.BitU u → Bool)) (g : ι) :
    ∀ u : U, (gs g).layout.BitU u → Bool :=
  fun u => (l u).2 g

/-- Gadgets attached to Channel-1 bit `vb`. -/
def attGadgets {L1 : WalshLayout G} (gs : ι → HyperTrekGadget G L1) (vb : ObsBit L1) :
    Finset ι :=
  Finset.univ.filter (fun g : ι => (gs g).target = vb)

/-- Strictly positive combined Hyper-Trek `CausalModel G (hypertrekDom L1 gs)`. -/
noncomputable def hypertrekModel (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c1 : ObsBit L1 → ℝ)
    (hc1 : ∀ vb, |c1 vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1) :
    CausalModel G (hypertrekDom L1 gs) where
  DomU u := (L1.BitU u → Bool) × (∀ g : ι, (gs g).layout.BitU u → Bool)
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨(fun _ => false, fun _ _ => false)⟩
  pU u l :=
    (1 / 2 : ℝ) ^ Fintype.card (L1.BitU u) *
    ∏ g : ι, (1 / 2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u)
  pU_nonneg _ _ := by positivity
  pU_sum_one u := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi,
      Fintype.card_fun, Fintype.card_bool, Finset.prod_const, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    have h1 : (2 : ℝ) ^ Fintype.card (L1.BitU u) * ((2 : ℝ) ^ Fintype.card (L1.BitU u))⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    have h2 : (∏ g : ι, (2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u)) *
        (∏ g : ι, ((2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u))⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one (fun g _ => mul_inv_cancel₀ (by positivity))
    calc (2 : ℝ) ^ Fintype.card (L1.BitU u) *
          (∏ g : ι, (2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u)) *
          (((2 : ℝ) ^ Fintype.card (L1.BitU u))⁻¹ *
           ∏ g : ι, ((2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u))⁻¹)
        = ((2 : ℝ) ^ Fintype.card (L1.BitU u) * ((2 : ℝ) ^ Fintype.card (L1.BitU u))⁻¹) *
          ((∏ g : ι, (2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u)) *
           (∏ g : ι, ((2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u))⁻¹)) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := mul_one 1
  pV v o l :=
    (∏ b : L1.BitV v, (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ * bitChar L1 v b (obsCh1 o) (latCh1 l) *
      ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 o g) (latCh0 l g))) *
    (∏ g : ι, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (obsCh0 o g) (latCh0 l g))
  pV_nonneg v o l := by
    refine mul_nonneg (Finset.prod_nonneg (fun b _ => ?_))
      (Finset.prod_nonneg (fun g _ => (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV_nonneg v _ _))
    have hprod_le : |∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 o g) (latCh0 l g)| ≤
        ∏ g ∈ attGadgets gs ⟨v, b⟩, (1 + |(gs g).cTrek|) := by
      rw [Finset.abs_prod]
      induction (attGadgets gs ⟨v, b⟩) using Finset.induction_on with
      | empty => simp
      | @insert g s hg ih =>
        rw [Finset.prod_insert hg, Finset.prod_insert hg]
        exact mul_le_mul (abs_gammaVal_le (gs g) _ _) ih (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    have hterm : |c1 ⟨v, b⟩ * bitChar L1 v b (obsCh1 o) (latCh1 l) *
        ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 o g) (latCh0 l g)| < 1 := by
      rw [abs_mul, abs_mul, abs_bitChar, mul_one]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)) (hc1 ⟨v, b⟩)
    linarith [(abs_lt.mp hterm).1]
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    congr 1
    · apply Finset.prod_congr rfl; intro b _
      congr 2; congr 1; congr 1
      · unfold bitChar
        congr 1; congr 1
        · exact congrArg (fun p => wchi (p.1 b)) hv
        · apply Finset.prod_congr rfl; intro pb hpb
          exact congrArg (fun p => wchi (p.1 pb.2)) (hdir pb.1 (L1.paObs_dir v b pb hpb))
        · apply Finset.prod_congr rfl; intro lb hlb
          exact congrArg (fun p => wchi (p.1 lb.2)) (hlat lb.1 (L1.paLat_child v b lb hlb))
      · apply Finset.prod_congr rfl; intro g hg
        have htgt : (gs g).target = ⟨v, b⟩ := (Finset.mem_filter.mp hg).2
        unfold gammaVal; congr 1; congr 1
        · apply Finset.prod_congr rfl; intro pb hpb
          have hdir' : G.dir pb.1 v := by
            have := (gs g).gammaObs_dir pb hpb
            rwa [htgt] at this
          exact congrArg (fun p => wchi (p.2 g pb.2)) (hdir pb.1 hdir')
        · apply Finset.prod_congr rfl; intro lb hlb
          have hlat' : G.uHasChild lb.1 v := by
            have := (gs g).gammaLat_child lb hlb
            rwa [htgt] at this
          exact congrArg (fun p => wchi (p.2 g lb.2)) (hlat lb.1 hlat')
    · apply Finset.prod_congr rfl; intro g _
      exact (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV_local v _ _ _ _
        (congrArg (fun p => p.2 g) hv)
        (fun p hp => congrArg (fun q => q.2 g) (hdir p hp))
        (fun u hu => congrArg (fun q => q.2 g) (hlat u hu))
  pV_sum_one v o l := by
    -- Split the sum over `(x1, x0)` into product of Channel-1 sum and Channel-0 product sum!
    have hgamma_indep : ∀ (x : (hypertrekDom L1 gs).Dom v)
        (b : L1.BitV v) (g : ι), g ∈ attGadgets gs ⟨v, b⟩ →
        gammaVal (gs g) (obsCh0 (Function.update o v x) g) (latCh0 l g) =
        gammaVal (gs g) (obsCh0 o g) (latCh0 l g) := by
      intro x b g hg
      have htgt : (gs g).target = ⟨v, b⟩ := (Finset.mem_filter.mp hg).2
      unfold gammaVal; congr 1; congr 1
      apply Finset.prod_congr rfl; intro pb hpb
      have hdir' : G.dir pb.1 v := by
        have := (gs g).gammaObs_dir pb hpb; rwa [htgt] at this
      have hne : pb.1 ≠ v := fun e => G.acyclic v (Relation.TransGen.single (e ▸ hdir'))
      have hupd : Function.update o v x pb.1 = o pb.1 := Function.update_of_ne hne x o
      dsimp only [obsCh0]; rw [hupd]
    have hch1_indep : ∀ (x1 : L1.BitV v → Bool) (x0 : ∀ g : ι, (gs g).layout.BitV v → Bool)
        (b : L1.BitV v),
        bitChar L1 v b (obsCh1 (Function.update o v (x1, x0))) (latCh1 l) =
        wchi (x1 b) * (∏ pb ∈ L1.paObs v b, wchi (obsCh1 o pb.1 pb.2)) *
        (∏ lb ∈ L1.paLat v b, wchi (latCh1 l lb.1 lb.2)) := by
      intro x1 x0 b; unfold bitChar
      have hself : Function.update o v (x1, x0) v = (x1, x0) := Function.update_self v (x1, x0) o
      dsimp only [obsCh1]; rw [hself]
      congr 2; apply Finset.prod_congr rfl; intro pb hpb
      have hne : pb.1 ≠ v := fun e => G.acyclic v (Relation.TransGen.single (e ▸ L1.paObs_dir v b pb hpb))
      have hupd : Function.update o v (x1, x0) pb.1 = o pb.1 := Function.update_of_ne hne (x1, x0) o
      rw [hupd]
    have hch0_upd : ∀ (x1 : L1.BitV v → Bool) (x0 : ∀ g : ι, (gs g).layout.BitV v → Bool) (g : ι),
        obsCh0 (Function.update o v (x1, x0)) g = Function.update (obsCh0 o g) v (x0 g) := by
      intro x1 x0 g; funext w
      by_cases hw : w = v
      · subst hw
        have h1 : obsCh0 (Function.update o w (x1, x0)) g w = x0 g := by
          dsimp only [obsCh0]
          have hs : Function.update o w (x1, x0) w = (x1, x0) := Function.update_self w (x1, x0) o
          rw [hs]
        have h2 : Function.update (obsCh0 o g) w (x0 g) w = x0 g :=
          Function.update_self w (x0 g) (obsCh0 o g)
        rw [h1, h2]
      · have h1 : obsCh0 (Function.update o v (x1, x0)) g w = obsCh0 o g w := by
          dsimp only [obsCh0]
          have hs : Function.update o v (x1, x0) w = o w := Function.update_of_ne hw (x1, x0) o
          rw [hs]
        have h2 : Function.update (obsCh0 o g) v (x0 g) w = obsCh0 o g w :=
          Function.update_of_ne hw (x0 g) (obsCh0 o g)
        rw [h1, h2]
    change ∑ x : (L1.BitV v → Bool) × (∀ g : ι, (gs g).layout.BitV v → Bool), _ = 1
    rw [Fintype.sum_prod_type]
    have hrw : ∀ (x1 : L1.BitV v → Bool) (x0 : ∀ g : ι, (gs g).layout.BitV v → Bool),
        (∏ b : L1.BitV v, (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ *
          bitChar L1 v b (obsCh1 (Function.update o v (x1, x0))) (latCh1 l) *
          ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 (Function.update o v (x1, x0)) g) (latCh0 l g))) *
        (∏ g : ι, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v
          (obsCh0 (Function.update o v (x1, x0)) g) (latCh0 l g)) =
        (∏ b : L1.BitV v, (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ *
          (wchi (x1 b) * (∏ pb ∈ L1.paObs v b, wchi (obsCh1 o pb.1 pb.2)) *
           (∏ lb ∈ L1.paLat v b, wchi (latCh1 l lb.1 lb.2))) *
          ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 o g) (latCh0 l g))) *
        (∏ g : ι, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v
          (Function.update (obsCh0 o g) v (x0 g)) (latCh0 l g)) := by
      intro x1 x0; congr 1
      · apply Finset.prod_congr rfl; intro b _
        rw [hch1_indep x1 x0 b]
        congr 2; congr 1
        exact Finset.prod_congr rfl (fun g hg => hgamma_indep (x1, x0) b g hg)
      · exact Finset.prod_congr rfl (fun g _ => by rw [hch0_upd])
    simp_rw [hrw, ← Finset.mul_sum]
    have hsum0 : ∑ x0 : ∀ g : ι, (gs g).layout.BitV v → Bool,
        ∏ g : ι, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v
          (Function.update (obsCh0 o g) v (x0 g)) (latCh0 l g) = 1 := by
      rw [← Fintype.prod_sum (fun (g : ι) (y : (gs g).layout.BitV v → Bool) =>
        (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v
          (Function.update (obsCh0 o g) v y) (latCh0 l g))]
      exact Finset.prod_eq_one (fun g _ =>
        (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV_sum_one v (obsCh0 o g) (latCh0 l g))
    simp_rw [hsum0, mul_one]
    rw [← Fintype.prod_sum (fun (b : L1.BitV v) (y : Bool) =>
      (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ *
        (wchi y * (∏ pb ∈ L1.paObs v b, wchi (obsCh1 o pb.1 pb.2)) *
         (∏ lb ∈ L1.paLat v b, wchi (latCh1 l lb.1 lb.2))) *
        ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 o g) (latCh0 l g)))]
    apply Finset.prod_eq_one; intro b _
    rw [Fintype.sum_bool]
    simp only [wchi, Bool.false_eq_true, ↓reduceIte]; ring

lemma hypertrekModel_pos (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c1 : ObsBit L1 → ℝ)
    (hc1 : ∀ vb, |c1 vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1) :
    (hypertrekModel L1 gs c1 hc1).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  refine Finset.sum_pos (fun l _ => mul_pos ?_ ?_) Finset.univ_nonempty
  · apply Finset.prod_pos; intro v _
    refine mul_pos (Finset.prod_pos (fun b _ => ?_)) (Finset.prod_pos (fun g _ => ?_))
    · have hprod_le : |∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 obs g) (latCh0 l g)| ≤
          ∏ g ∈ attGadgets gs ⟨v, b⟩, (1 + |(gs g).cTrek|) := by
        rw [Finset.abs_prod]
        induction (attGadgets gs ⟨v, b⟩) using Finset.induction_on with
        | empty => simp
        | @insert g s hg ih =>
          rw [Finset.prod_insert hg, Finset.prod_insert hg]
          exact mul_le_mul (abs_gammaVal_le (gs g) _ _) ih (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
      have hterm : |c1 ⟨v, b⟩ * bitChar L1 v b (obsCh1 obs) (latCh1 l) *
          ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (obsCh0 obs g) (latCh0 l g)| < 1 := by
        rw [abs_mul, abs_mul, abs_bitChar, mul_one]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)) (hc1 ⟨v, b⟩)
      linarith [(abs_lt.mp hterm).1]
    · apply Finset.prod_pos; intro b _
      have hab : |bitChar (gs g).layout v b (obsCh0 obs g) (latCh0 l g)| = 1 :=
        abs_bitChar (gs g).layout v b _ _
      have hmul : |(gs g).c0 ⟨v, b⟩ * bitChar (gs g).layout v b (obsCh0 obs g) (latCh0 l g)| < 1 := by
        rw [abs_mul, hab, mul_one]; exact (gs g).hc0 ⟨v, b⟩
      linarith [(abs_lt.mp hmul).1]
  · apply Finset.prod_pos; intro u _
    show (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card (L1.BitU u) *
      ∏ g : ι, (1 / 2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u)
    positivity

/-- **Exact Factored Hyper-Trek Query Expansion (`hypertrekModel_QXY_expand`):**
For ANY semi-Markovian ADMG `G`, ANY Channel-1 layout `L1`, ANY finite family of gadgets `gs`,
ANY query `(X, Y)` (`P := univ \ Y`), and ANY observation `obs`:
`QXY X Y obs` factors cleanly across Channel-1 `WalshValid` subsets `M ⊆ activeBits L1 P` and
independent per-gadget expectations `gadgetExpectGamma` (for `(gs g).target ∈ M`) /
`gadgetExpectOne` (for `(gs g).target ∉ M`)! -/
theorem hypertrekModel_QXY_expand (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c1 : ObsBit L1 → ℝ)
    (hc1 : ∀ vb, |c1 vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    (X Y : Finset V) (obs : ObsAssign (hypertrekDom L1 gs)) :
    let P := Finset.univ \ Y
    let Sum1 := Finset.univ.filter (fun qb : ObsBit L1 => qb.1 ∈ P \ X)
    (hypertrekModel L1 gs c1 hc1).QXY X Y obs =
      (1 / 2 : ℝ) ^ ((activeBits L1 P).card - Sum1.card) *
      ∑ M ∈ (activeBits L1 P).powerset.filter (WalshValid L1 X P),
        (∏ vb ∈ M, c1 vb) *
        (∏ qb ∈ Finset.univ \ Sum1, wchi (obsCh1 obs qb.1 qb.2) ^ obsOcc L1 M qb) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X Y (obsCh0 obs g)
          else gadgetExpectOne (gs g) X Y (obsCh0 obs g)) := by
  intro P Sum1
  -- Equivalence splitting combined `ObsAssign` into `(ObsAssign L1) × (∀ g, ObsAssign (gs g).layout)`
  let eO : ObsAssign (hypertrekDom L1 gs) ≃
      (ObsAssign (walshDom L1) × (∀ g : ι, ObsAssign (walshDom (gs g).layout))) :=
    { toFun := fun o => (obsCh1 o, obsCh0 o)
      invFun := fun p v => (p.1 v, fun g => p.2 g v)
      left_inv := fun o => by funext v; rfl
      right_inv := fun ⟨p1, p0⟩ => by ext <;> rfl }
  -- Equivalence splitting combined `LatAssign` into `(LatAssign L1) × (∀ g, LatAssign (gs g).layout)`
  let eL : (∀ u : U, (hypertrekModel L1 gs c1 hc1).DomU u) ≃
      ((∀ u : U, L1.BitU u → Bool) × (∀ g : ι, ∀ u : U, (gs g).layout.BitU u → Bool)) :=
    { toFun := fun l => (latCh1 l, latCh0 l)
      invFun := fun p u => (p.1 u, fun g => p.2 g u)
      left_inv := fun l => by funext u; rfl
      right_inv := fun ⟨l1, l0⟩ => by ext <;> rfl }
  -- AgreeOn splits cleanly!
  have hAg_split : ∀ p1 p0,
      AgreeOn (X ∪ Y) (eO.symm (p1, p0)) obs ↔
      AgreeOn (X ∪ Y) p1 (obsCh1 obs) ∧ ∀ g : ι, AgreeOn (X ∪ Y) (p0 g) (obsCh0 obs g) := by
    intro p1 p0; constructor
    · intro h
      refine ⟨fun v hv => congrArg Prod.fst (h v hv), fun g v hv => congrFun (congrArg Prod.snd (h v hv)) g⟩
    · rintro ⟨h1, h0⟩ v hv
      exact Prod.ext (h1 v hv) (funext (fun g => h0 g v hv))
  -- Expand Channel-1 product for fixed `(o1, o0, l1, l0)`!
  have hCh1_expand : ∀ (o1 : ObsAssign (walshDom L1)) (o0 : ∀ g : ι, ObsAssign (walshDom (gs g).layout))
      (l1 : ∀ u : U, L1.BitU u → Bool) (l0 : ∀ g : ι, ∀ u : U, (gs g).layout.BitU u → Bool),
      (∏ v ∈ P, ∏ b : L1.BitV v, (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ * bitChar L1 v b o1 l1 *
        ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (o0 g) (l0 g))) =
      (1 / 2 : ℝ) ^ (activeBits L1 P).card *
      ∑ M ∈ (activeBits L1 P).powerset,
        (∏ vb ∈ M, c1 vb) *
        (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
        (∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb) *
        (∏ g : ι, if (gs g).target ∈ M then gammaVal (gs g) (o0 g) (l0 g) else 1) := by
    intro o1 o0 l1 l0
    have hflat : (∏ v ∈ P, ∏ b : L1.BitV v, (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ * bitChar L1 v b o1 l1 *
          ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (o0 g) (l0 g))) =
        ∏ vb ∈ activeBits L1 P, (1 / 2 : ℝ) * (1 + c1 vb * bitChar L1 vb.1 vb.2 o1 l1 *
          ∏ g ∈ attGadgets gs vb, gammaVal (gs g) (o0 g) (l0 g)) := by
      rw [← Finset.prod_sigma P (fun v => (Finset.univ : Finset (L1.BitV v)))
        (fun vb => (1 / 2 : ℝ) * (1 + c1 vb * bitChar L1 vb.1 vb.2 o1 l1 *
          ∏ g ∈ attGadgets gs vb, gammaVal (gs g) (o0 g) (l0 g)))]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext ⟨v, b⟩; simp [activeBits]
    rw [hflat, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    have hcomm : ∏ vb ∈ activeBits L1 P, (1 + c1 vb * bitChar L1 vb.1 vb.2 o1 l1 *
          ∏ g ∈ attGadgets gs vb, gammaVal (gs g) (o0 g) (l0 g)) =
        ∏ vb ∈ activeBits L1 P, (c1 vb * bitChar L1 vb.1 vb.2 o1 l1 *
          (∏ g ∈ attGadgets gs vb, gammaVal (gs g) (o0 g) (l0 g)) + 1) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [hcomm, Finset.prod_add]
    apply Finset.sum_congr rfl; intro M _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hchar : ∏ vb ∈ M, bitChar L1 vb.1 vb.2 o1 l1 =
        (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
        (∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb) := by
      unfold bitChar
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · have h1 : ∏ vb ∈ M, wchi (o1 vb.1 vb.2) =
            ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ (M.filter (fun vb => vb = qb)).card := by
          have hfib : ∀ qb : ObsBit L1,
              wchi (o1 qb.1 qb.2) ^ (M.filter (fun vb => vb = qb)).card =
              ∏ vb ∈ M.filter (fun vb => vb = qb), wchi (o1 vb.1 vb.2) := by
            intro qb; rw [← Finset.prod_const]
            exact Finset.prod_congr rfl (fun vb hvb => by rw [(Finset.mem_filter.mp hvb).2])
          symm; simp_rw [hfib]
          exact Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (ObsBit L1))) (g := id)
            (f := fun vb => wchi (o1 vb.1 vb.2)) (fun _ _ => Finset.mem_univ _)
        have h2 : ∏ vb ∈ M, ∏ pb ∈ L1.paObs vb.1 vb.2, wchi (o1 pb.1 pb.2) =
            ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ (M.filter (fun vb => qb ∈ L1.paObs vb.1 vb.2)).card := by
          have hrew : ∏ vb ∈ M, ∏ pb ∈ L1.paObs vb.1 vb.2, wchi (o1 pb.1 pb.2) =
              ∏ vb ∈ M, ∏ qb : ObsBit L1, if qb ∈ L1.paObs vb.1 vb.2 then wchi (o1 qb.1 qb.2) else 1 := by
            apply Finset.prod_congr rfl; intro vb _
            rw [← Finset.prod_filter]
            refine Finset.prod_congr (by ext qb; simp) (fun _ _ => rfl)
          rw [hrew, Finset.prod_comm]
          apply Finset.prod_congr rfl; intro qb _
          rw [← Finset.prod_filter, Finset.prod_const]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun qb _ => by rw [← pow_add]; rfl)
      · have hrew : ∏ vb ∈ M, ∏ lb ∈ L1.paLat vb.1 vb.2, wchi (l1 lb.1 lb.2) =
            ∏ vb ∈ M, ∏ lb : LatBit L1, if lb ∈ L1.paLat vb.1 vb.2 then wchi (l1 lb.1 lb.2) else 1 := by
          apply Finset.prod_congr rfl; intro vb _
          rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext lb; simp) (fun _ _ => rfl)
        rw [hrew, Finset.prod_comm]
        apply Finset.prod_congr rfl; intro lb _
        rw [← Finset.prod_filter, Finset.prod_const]; rfl
    have hgam : ∏ vb ∈ M, ∏ g ∈ attGadgets gs vb, gammaVal (gs g) (o0 g) (l0 g) =
        ∏ g : ι, if (gs g).target ∈ M then gammaVal (gs g) (o0 g) (l0 g) else 1 := by
      rw [← Finset.prod_filter]
      symm
      exact (Finset.prod_fiberwise_of_maps_to (s := Finset.univ.filter (fun g : ι => (gs g).target ∈ M))
        (t := M) (g := fun g : ι => (gs g).target) (f := fun g => gammaVal (gs g) (o0 g) (l0 g))
        (fun g hg => (Finset.mem_filter.mp hg).2)).symm.trans
        (Finset.prod_congr rfl (fun vb hvb => Finset.prod_congr (by
          ext g; simp only [attGadgets, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h ▸ hvb, h⟩, fun h => h.2⟩) (fun _ _ => rfl))).symm
    rw [hchar, hgam]; ring
  -- Rewrite QXY using `eO.symm` and `eL.symm`, swap `∑ M` outside, and factor into Channel-1 × ∏_g!
  unfold CausalModel.QXY CausalModel.Q
  rw [Finset.sum_filter, ← Equiv.sum_comp eO.symm, Fintype.sum_prod_type]
  have hterm_rw : ∀ (o1 : ObsAssign (walshDom L1)) (o0 : ∀ g : ι, ObsAssign (walshDom (gs g).layout)),
      (if AgreeOn (X ∪ Y) (eO.symm (o1, o0)) obs then
        ∑ l : ∀ u : U, (hypertrekModel L1 gs c1 hc1).DomU u,
          (∏ v ∈ P, (hypertrekModel L1 gs c1 hc1).pV v (eO.symm (o1, o0)) l) *
          (∏ u : U, (hypertrekModel L1 gs c1 hc1).pU u (l u))
       else 0) =
      ∑ M ∈ (activeBits L1 P).powerset,
        ((if AgreeOn (X ∪ Y) o1 (obsCh1 obs) then
            (1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
            (∏ vb ∈ M, c1 vb) *
            (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
            (∑ l1 : ∀ u : U, L1.BitU u → Bool,
              ∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb)
          else 0) *
         (∏ g : ι,
            if AgreeOn (X ∪ Y) (o0 g) (obsCh0 obs g) then
              ∑ l0g : ∀ u : U, (gs g).layout.BitU u → Bool,
                (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) l0g else 1) *
                (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) l0g) *
                (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u))
            else 0)) := by
    intro o1 o0
    by_cases h1 : AgreeOn (X ∪ Y) o1 (obsCh1 obs)
    · by_cases h0 : ∀ g : ι, AgreeOn (X ∪ Y) (o0 g) (obsCh0 obs g)
      · rw [if_pos ((hAg_split o1 o0).mpr ⟨h1, h0⟩)]
        rw [← Equiv.sum_comp eL.symm, Fintype.sum_prod_type]
        have hinner : ∀ (l1 : ∀ u : U, L1.BitU u → Bool)
            (l0 : ∀ g : ι, ∀ u : U, (gs g).layout.BitU u → Bool),
            (∏ v ∈ P, (hypertrekModel L1 gs c1 hc1).pV v (eO.symm (o1, o0)) (eL.symm (l1, l0))) *
            (∏ u : U, (hypertrekModel L1 gs c1 hc1).pU u ((eL.symm (l1, l0)) u)) =
            ∑ M ∈ (activeBits L1 P).powerset,
              ((1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
               (∏ vb ∈ M, c1 vb) *
               (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
               (∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb)) *
              (∏ g : ι,
                (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) (l0 g) else 1) *
                (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) (l0 g)) *
                (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0 g u))) := by
          intro l1 l0
          have hpv : ∏ v ∈ P, (hypertrekModel L1 gs c1 hc1).pV v (eO.symm (o1, o0)) (eL.symm (l1, l0)) =
              (∏ v ∈ P, ∏ b : L1.BitV v, (1 / 2 : ℝ) * (1 + c1 ⟨v, b⟩ * bitChar L1 v b o1 l1 *
                ∏ g ∈ attGadgets gs ⟨v, b⟩, gammaVal (gs g) (o0 g) (l0 g))) *
              (∏ g : ι, ∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) (l0 g)) := by
            show ∏ v ∈ P, ((∏ b : L1.BitV v, _) * (∏ g : ι, _)) = _
            rw [Finset.prod_mul_distrib, Finset.prod_comm]; rfl
          have hpu : ∏ u : U, (hypertrekModel L1 gs c1 hc1).pU u ((eL.symm (l1, l0)) u) =
              (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
              (∏ g : ι, ∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0 g u)) := by
            show ∏ u : U, ((1 / 2 : ℝ) ^ Fintype.card (L1.BitU u) *
              ∏ g : ι, (1 / 2 : ℝ) ^ Fintype.card ((gs g).layout.BitU u)) = _
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.card_sigma, Finset.prod_comm]
            rfl
          rw [hpv, hpu, hCh1_expand o1 o0 l1 l0]
          rw [show ((1 / 2 : ℝ) ^ (activeBits L1 P).card *
              ∑ M ∈ (activeBits L1 P).powerset,
                (∏ vb ∈ M, c1 vb) *
                (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
                (∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb) *
                (∏ g : ι, if (gs g).target ∈ M then gammaVal (gs g) (o0 g) (l0 g) else 1)) *
              (∏ g : ι, ∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) (l0 g)) *
              ((1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
               (∏ g : ι, ∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0 g u))) =
              ((1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
               (∏ g : ι, ∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) (l0 g)) *
               (∏ g : ι, ∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0 g u))) *
              ∑ M ∈ (activeBits L1 P).powerset,
                (∏ vb ∈ M, c1 vb) *
                (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
                (∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb) *
                (∏ g : ι, if (gs g).target ∈ M then gammaVal (gs g) (o0 g) (l0 g) else 1) by ring]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro M _
          simp_rw [Finset.prod_mul_distrib]; ring
        simp_rw [hinner]
        -- Swap `∑ M` outside `∑ l1` and `∑ l0`!
        trans (∑ l1 : ∀ u : U, L1.BitU u → Bool, ∑ M ∈ (activeBits L1 P).powerset,
            ((1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
             (∏ vb ∈ M, c1 vb) *
             (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
             (∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb)) *
            (∏ g : ι, ∑ l0g : ∀ u : U, (gs g).layout.BitU u → Bool,
              (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) l0g else 1) *
              (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) l0g) *
              (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u))))
        · apply Finset.sum_congr rfl; intro l1 _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro M _
          rw [← Finset.mul_sum]
          congr 1
          exact (Fintype.prod_sum (fun (g : ι) (l0g : ∀ u : U, (gs g).layout.BitU u → Bool) =>
            (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) l0g else 1) *
            (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) l0g) *
            (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u)))).symm
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro M _
          rw [if_pos h1]
          have h0rw : ∀ g : ι, (if AgreeOn (X ∪ Y) (o0 g) (obsCh0 obs g) then
              ∑ l0g : ∀ u : U, (gs g).layout.BitU u → Bool,
                (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) l0g else 1) *
                (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) l0g) *
                (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u))
              else 0) =
              ∑ l0g : ∀ u : U, (gs g).layout.BitU u → Bool,
                (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) l0g else 1) *
                (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) l0g) *
                (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u)) :=
            fun g => if_pos (h0 g)
          simp_rw [h0rw]
          rw [← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
      · rw [if_neg (fun h => h0 ((hAg_split o1 o0).mp h).2)]
        symm; apply Finset.sum_eq_zero; intro M _
        obtain ⟨g₀, hg₀⟩ := Classical.not_forall.mp h0
        have hp0 : ∏ g : ι, (if AgreeOn (X ∪ Y) (o0 g) (obsCh0 obs g) then
            ∑ l0g : ∀ u : U, (gs g).layout.BitU u → Bool,
              (if (gs g).target ∈ M then gammaVal (gs g) (o0 g) l0g else 1) *
              (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v (o0 g) l0g) *
              (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u))
            else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ g₀) (if_neg hg₀)
        rw [hp0, mul_zero]
    · rw [if_neg (fun h => h1 ((hAg_split o1 o0).mp h).1)]
      symm; apply Finset.sum_eq_zero; intro M _
      rw [if_neg h1, zero_mul]
  rw [Finset.sum_congr rfl (fun o1 _ => Finset.sum_congr rfl (fun o0 _ => hterm_rw o1 o0))]
  -- Swap `∑ M` outside `∑ o1` and `∑ o0`!
  trans (∑ M ∈ (activeBits L1 P).powerset,
      ((1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
        (∏ vb ∈ M, c1 vb) *
        (∑ o1 ∈ Finset.univ.filter (fun o1 => AgreeOn (X ∪ Y) o1 (obsCh1 obs)),
          ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
        (∑ l1 : ∀ u : U, L1.BitU u → Bool,
          ∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb)) *
      (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X Y (obsCh0 obs g)
        else gadgetExpectOne (gs g) X Y (obsCh0 obs g)))
  · trans (∑ o1 : ObsAssign (walshDom L1), ∑ M ∈ (activeBits L1 P).powerset,
        (if AgreeOn (X ∪ Y) o1 (obsCh1 obs) then
            (1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
            (∏ vb ∈ M, c1 vb) *
            (∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
            (∑ l1 : ∀ u : U, L1.BitU u → Bool,
              ∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb)
          else 0) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X Y (obsCh0 obs g)
          else gadgetExpectOne (gs g) X Y (obsCh0 obs g)))
    · apply Finset.sum_congr rfl; intro o1 _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro M _
      rw [← Finset.mul_sum]
      congr 1
      rw [← Fintype.prod_sum (fun (g : ι) (o0g : ObsAssign (walshDom (gs g).layout)) =>
        if AgreeOn (X ∪ Y) o0g (obsCh0 obs g) then
          ∑ l0g : ∀ u : U, (gs g).layout.BitU u → Bool,
            (if (gs g).target ∈ M then gammaVal (gs g) o0g l0g else 1) *
            (∏ v ∈ P, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pV v o0g l0g) *
            (∏ u : U, (walshModel (gs g).layout (gs g).c0 (gs g).hc0).pU u (l0g u))
        else 0)]
      apply Finset.prod_congr rfl; intro g _
      rw [← Finset.sum_filter]
      by_cases hmem : (gs g).target ∈ M
      · rw [if_pos hmem]
        unfold gadgetExpectGamma
        apply Finset.sum_congr rfl; intro o0g _
        apply Finset.sum_congr rfl; intro l0g _
        rw [if_pos hmem]
      · rw [if_neg hmem]
        unfold gadgetExpectOne CausalModel.QXY CausalModel.Q
        apply Finset.sum_congr rfl; intro o0g _
        apply Finset.sum_congr rfl; intro l0g _
        rw [if_neg hmem, one_mul]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro M _
      rw [← Finset.sum_mul]
      congr 1
      rw [← Finset.sum_filter]
      rw [show (1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
          (∏ vb ∈ M, c1 vb) *
          (∑ o1 ∈ Finset.univ.filter (fun o1 => AgreeOn (X ∪ Y) o1 (obsCh1 obs)),
            ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) *
          (∑ l1 : ∀ u : U, L1.BitU u → Bool, ∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb) =
          ((1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
            (∏ vb ∈ M, c1 vb) *
            (∑ l1 : ∀ u : U, L1.BitU u → Bool, ∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb)) *
          ∑ o1 ∈ Finset.univ.filter (fun o1 => AgreeOn (X ∪ Y) o1 (obsCh1 obs)),
            ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb by ring]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o1 _; ring
  -- Finally, evaluate the Channel-1 observed and latent sums identically to `walshModel_QXY_expand`!
  let eL1 : (∀ u : U, L1.BitU u → Bool) ≃ (LatBit L1 → Bool) :=
    { toFun := fun l lb => l lb.1 lb.2
      invFun := fun f u b => f ⟨u, b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLatSum1 : ∀ M : Finset (ObsBit L1),
      (∑ l1 : ∀ u : U, L1.BitU u → Bool, ∏ lb : LatBit L1, wchi (l1 lb.1 lb.2) ^ latOcc L1 M lb) =
      if ∀ lb : LatBit L1, Even (latOcc L1 M lb) then (2 : ℝ) ^ Fintype.card (LatBit L1) else 0 := by
    intro M
    rw [← Equiv.sum_comp eL1.symm]
    have hsimp : ∀ f : LatBit L1 → Bool,
        ∏ lb : LatBit L1, wchi (eL1.symm f lb.1 lb.2) ^ latOcc L1 M lb =
        ∏ lb : LatBit L1, wchi (f lb) ^ latOcc L1 M lb := fun _ => rfl
    simp_rw [hsimp]
    rw [← Fintype.prod_sum (fun lb b => wchi b ^ latOcc L1 M lb)]
    simp_rw [sum_wchi_pow_bool]
    split_ifs with hall
    · rw [Finset.prod_congr rfl (fun lb _ => if_pos (hall lb)), Finset.prod_const, Finset.card_univ]
    · obtain ⟨lb, hlb⟩ := Classical.not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ lb) (if_neg hlb)
  have hObsSum1 : ∀ M : Finset (ObsBit L1),
      (∑ o1 ∈ Finset.univ.filter (fun o1 => AgreeOn (X ∪ Y) o1 (obsCh1 obs)),
        ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb) =
      (if ∀ qb : ObsBit L1, qb.1 ∈ P \ X → Even (obsOcc L1 M qb) then (2 : ℝ) ^ Sum1.card else 0) *
      (∏ qb ∈ Finset.univ \ Sum1, wchi (obsCh1 obs qb.1 qb.2) ^ obsOcc L1 M qb) := by
    intro M
    let mkO : (Sum1 → Bool) → ObsAssign (walshDom L1) := fun f v b =>
      if h : (⟨v, b⟩ : ObsBit L1) ∈ Sum1 then f ⟨⟨v, b⟩, h⟩ else obsCh1 obs v b
    have hAg_iff : ∀ o1 : ObsAssign (walshDom L1),
        AgreeOn (X ∪ Y) o1 (obsCh1 obs) ↔ ∀ qb : ObsBit L1, qb ∉ Sum1 → o1 qb.1 qb.2 = obsCh1 obs qb.1 qb.2 := by
      intro o1; constructor
      · intro h qb hqb
        have hv : qb.1 ∈ X ∪ Y := by
          by_contra hnot; apply hqb
          simp only [Sum1, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun hy => hnot (Finset.mem_union_right _ hy),
            fun hx => hnot (Finset.mem_union_left _ hx)⟩
        exact congrFun (h qb.1 hv) qb.2
      · intro h v hv; funext b; apply h ⟨v, b⟩
        simp only [Sum1, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        rintro ⟨hvY, hvX⟩
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact hvX h1
        · exact hvY h2
    have hbij : ∑ o1 ∈ Finset.univ.filter (fun o1 => AgreeOn (X ∪ Y) o1 (obsCh1 obs)),
          ∏ qb : ObsBit L1, wchi (o1 qb.1 qb.2) ^ obsOcc L1 M qb =
        ∑ f : Sum1 → Bool,
          (∏ qb : Sum1, wchi (f qb) ^ obsOcc L1 M qb.val) *
          (∏ qb ∈ Finset.univ \ Sum1, wchi (obsCh1 obs qb.1 qb.2) ^ obsOcc L1 M qb) := by
      refine Finset.sum_bij (fun o1 _ qb => o1 qb.val.1 qb.val.2)
        (fun _ _ => Finset.mem_univ _)
        (fun o₁ ho₁ o₂ ho₂ heq => by
          funext v b
          by_cases hmem : (⟨v, b⟩ : ObsBit L1) ∈ Sum1
          · exact congrFun heq ⟨⟨v, b⟩, hmem⟩
          · rw [(hAg_iff o₁).mp (Finset.mem_filter.mp ho₁).2 ⟨v, b⟩ hmem,
              (hAg_iff o₂).mp (Finset.mem_filter.mp ho₂).2 ⟨v, b⟩ hmem])
        (fun f _ => ⟨mkO f, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hAg_iff (mkO f)).mpr (fun qb hqb => by simp [mkO, hqb])⟩, by
            funext qb; simp [mkO, qb.2]⟩)
        (fun o1 ho1 => by
          rw [← Finset.prod_sdiff (Finset.subset_univ Sum1), mul_comm]
          congr 1
          · rw [← Finset.prod_coe_sort Sum1]
          · apply Finset.prod_congr rfl; intro qb hqb
            rw [(hAg_iff o1).mp (Finset.mem_filter.mp ho1).2 qb (Finset.mem_sdiff.mp hqb).2])
    rw [hbij, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun (qb : Sum1) (b : Bool) => wchi b ^ obsOcc L1 M qb.val)]
    simp_rw [sum_wchi_pow_bool]
    have hiff : (∀ qb : Sum1, Even (obsOcc L1 M qb.val)) ↔
        (∀ qb : ObsBit L1, qb.1 ∈ P \ X → Even (obsOcc L1 M qb)) := by
      constructor
      · intro h qb hqb; exact h ⟨qb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqb⟩⟩
      · intro h qb; exact h qb.val (Finset.mem_filter.mp qb.2).2
    by_cases hall : ∀ qb : ObsBit L1, qb.1 ∈ P \ X → Even (obsOcc L1 M qb)
    · rw [if_pos hall]
      have h1 : ∀ qb : Sum1, (if Even (obsOcc L1 M qb.val) then (2 : ℝ) else 0) = 2 :=
        fun qb => if_pos (hiff.mpr hall qb)
      simp_rw [h1]; simp [Fintype.card_coe]
    · rw [if_neg hall]
      have hnot : ¬ ∀ qb : Sum1, Even (obsOcc L1 M qb.val) := fun h => hall (hiff.mp h)
      obtain ⟨qb, hqb⟩ := Classical.not_forall.mp hnot
      exact Finset.prod_eq_zero (Finset.mem_univ qb) (if_neg hqb)
  simp_rw [hLatSum1, hObsSum1]
  have hSum_le : Sum1.card ≤ (activeBits L1 P).card :=
    Finset.card_le_card (fun qb hqb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqb).2).1⟩)
  have hpow_comb : (1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
      (2 : ℝ) ^ Sum1.card * (2 : ℝ) ^ Fintype.card (LatBit L1) =
      (1 / 2 : ℝ) ^ ((activeBits L1 P).card - Sum1.card) := by
    have hlat : (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) * (2 : ℝ) ^ Fintype.card (LatBit L1) = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hobs : (1 / 2 : ℝ) ^ (activeBits L1 P).card * (2 : ℝ) ^ Sum1.card =
        (1 / 2 : ℝ) ^ ((activeBits L1 P).card - Sum1.card) := by
      have hadd : (activeBits L1 P).card = ((activeBits L1 P).card - Sum1.card) + Sum1.card := by omega
      conv_lhs => rw [hadd, pow_add]
      have h1 : (1 / 2 : ℝ) ^ Sum1.card * (2 : ℝ) ^ Sum1.card = 1 := by
        rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
      rw [mul_assoc, h1, mul_one]
    calc (1 / 2 : ℝ) ^ (activeBits L1 P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L1) *
          (2 : ℝ) ^ Sum1.card * (2 : ℝ) ^ Fintype.card (LatBit L1)
        = ((1 / 2 : ℝ) ^ (activeBits L1 P).card * (2 : ℝ) ^ Sum1.card) *
          ((1 / 2 : ℝ) ^ Fintype.card (LatBit L1) * (2 : ℝ) ^ Fintype.card (LatBit L1)) := by ring
      _ = (1 / 2 : ℝ) ^ ((activeBits L1 P).card - Sum1.card) * 1 := by rw [hobs, hlat]
      _ = _ := mul_one _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro M _
  by_cases hV : WalshValid L1 X P M
  · have hV1 : ∀ qb : ObsBit L1, qb.1 ∈ P \ X → Even (obsOcc L1 M qb) := hV.1
    have hV2 : ∀ lb : LatBit L1, Even (latOcc L1 M lb) := hV.2
    rw [if_pos hV, if_pos hV1, if_pos hV2, ← hpow_comb]; ring
  · simp only [hV, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ qb : ObsBit L1, qb.1 ∈ P \ X → Even (obsOcc L1 M qb)
    · have h2 : ¬ ∀ lb : LatBit L1, Even (latOcc L1 M lb) := fun h => hV ⟨h1, h⟩
      simp only [h1, h2, ↓reduceIte, mul_zero, zero_mul]
    · simp only [h1, ↓reduceIte, zero_mul, mul_zero]

/-- At `htObsFalse`, all Channel-1 character factors evaluate to `+1`! -/
lemma hypertrekModel_QXY_obsFalse (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c1 : ObsBit L1 → ℝ)
    (hc1 : ∀ vb, |c1 vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    (X Y : Finset V) :
    let P := Finset.univ \ Y
    let Sum1 := Finset.univ.filter (fun qb : ObsBit L1 => qb.1 ∈ P \ X)
    (hypertrekModel L1 gs c1 hc1).QXY X Y (htObsFalse L1 gs) =
      (1 / 2 : ℝ) ^ ((activeBits L1 P).card - Sum1.card) *
      ∑ M ∈ (activeBits L1 P).powerset.filter (WalshValid L1 X P),
        (∏ vb ∈ M, c1 vb) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X Y (obsFalse (gs g).layout)
          else gadgetExpectOne (gs g) X Y (obsFalse (gs g).layout)) := by
  intro P Sum1
  rw [hypertrekModel_QXY_expand]
  congr 1; apply Finset.sum_congr rfl; intro M _
  have h1 : ∏ qb ∈ Finset.univ \ Sum1, wchi (obsCh1 (htObsFalse L1 gs) qb.1 qb.2) ^ obsOcc L1 M qb = 1 :=
    Finset.prod_eq_one (fun _ _ => by simp [obsCh1, htObsFalse, wchi])
  rw [h1, mul_one]
  rfl

/-! ### Part 4: Master Hyper-Trek Non-Identifiability Criteria -/

/-- **Master Hyper-Trek Non-Identifiability Theorem (`not_PGIdentifiable_of_hypertrek_monomials`):**
Given Channel-1 layout `L1`, gadgets `gs`, and two Channel-1 coupling vectors `c₁, c₂` satisfying
the positivity bound:
1. For every input `p ∈ 𝒟` and every Channel-1 `WalshValid` subset `M`, EITHER some attached gadget
   `g` with `(gs g).target ∈ M` annihilates `p` (`∀ o0, gadgetExpectGamma (gs g) p.1 p.2 o0 = 0`),
   OR the monomials agree (`∏ vb ∈ M, c₁ vb = ∏ vb ∈ M, c₂ vb`);
2. On the target `(X_T, Y_T)`, the gadget-weighted sums at `obsFalse` differ.
Then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem not_PGIdentifiable_of_hypertrek_monomials (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c₁ c₂ : ObsBit L1 → ℝ)
    (hc₁ : ∀ vb, |c₁ vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    (hc₂ : ∀ vb, |c₂ vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hagree : ∀ p ∈ 𝒟, ∀ M ∈ (activeBits L1 (Finset.univ \ p.2)).powerset.filter
        (WalshValid L1 p.1 (Finset.univ \ p.2)),
      (∃ g : ι, (gs g).target ∈ M ∧ ∀ o0, gadgetExpectGamma (gs g) p.1 p.2 o0 = 0) ∨
      ∏ vb ∈ M, c₁ vb = ∏ vb ∈ M, c₂ vb)
    (hdiff :
      ∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L1 X_T (Finset.univ \ Y_T)),
        (∏ vb ∈ M, c₁ vb) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
          else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout)) ≠
      ∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L1 X_T (Finset.univ \ Y_T)),
        (∏ vb ∈ M, c₂ vb) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
          else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout))) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  intro hid
  have hEq := hid (hypertrekDom L1 gs) (hypertrekModel L1 gs c₁ hc₁) (hypertrekModel L1 gs c₂ hc₂)
    (hypertrekModel_pos L1 gs c₁ hc₁) (hypertrekModel_pos L1 gs c₂ hc₂) (fun p hp obs => by
      rw [hypertrekModel_QXY_expand, hypertrekModel_QXY_expand]
      congr 1; apply Finset.sum_congr rfl; intro M hM
      rcases hagree p hp M hM with ⟨g₀, hg₀_mem, hg₀_zero⟩ | heq
      · have hprod0 : (∏ g : ι, if (gs g).target ∈ M
            then gadgetExpectGamma (gs g) p.1 p.2 (obsCh0 obs g)
            else gadgetExpectOne (gs g) p.1 p.2 (obsCh0 obs g)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ g₀) (by rw [if_pos hg₀_mem, hg₀_zero])
        rw [hprod0, mul_zero, mul_zero]
      · rw [heq]) (htObsFalse L1 gs)
  rw [hypertrekModel_QXY_obsFalse, hypertrekModel_QXY_obsFalse] at hEq
  exact hdiff (mul_left_cancel₀ (by positivity) hEq)

/-- **`ℤ₂` Sign-Flip Hyper-Trek Engine (`not_PGIdentifiable_of_hypertrek_z2`):**
Flipping signs of `c₁` by `g_sgn : ObsBit L1 → Bool` preserves positivity automatically and
yields `¬ PGIdentifiable G 𝒟 X_T Y_T` whenever every non-annihilated input monomial has even sign
while the target has a nonzero flipped contribution! -/
theorem not_PGIdentifiable_of_hypertrek_z2 (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c₁ : ObsBit L1 → ℝ)
    (hc₁ : ∀ vb, |c₁ vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    (g_sgn : ObsBit L1 → Bool)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (heven : ∀ p ∈ 𝒟, ∀ M ∈ (activeBits L1 (Finset.univ \ p.2)).powerset.filter
        (WalshValid L1 p.1 (Finset.univ \ p.2)),
      (∃ g : ι, (gs g).target ∈ M ∧ ∀ o0, gadgetExpectGamma (gs g) p.1 p.2 o0 = 0) ∨
      ∏ vb ∈ M, wchi (g_sgn vb) = 1)
    (hdiff :
      ∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L1 X_T (Finset.univ \ Y_T)),
        (1 - ∏ vb ∈ M, wchi (g_sgn vb)) * (∏ vb ∈ M, c₁ vb) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
          else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout)) ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let c₂ : ObsBit L1 → ℝ := fun vb => wchi (g_sgn vb) * c₁ vb
  have hc₂ : ∀ vb, |c₂ vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1 := fun vb => by
    dsimp only [c₂]; rw [abs_mul, abs_wchi, one_mul]; exact hc₁ vb
  apply not_PGIdentifiable_of_hypertrek_monomials L1 gs c₁ c₂ hc₁ hc₂
  · intro p hp M hM
    rcases heven p hp M hM with hAnn | h1
    · exact Or.inl hAnn
    · right; dsimp only [c₂]; rw [Finset.prod_mul_distrib, h1, one_mul]
  · intro hEq; apply hdiff
    have h1 :
        ∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L1 X_T (Finset.univ \ Y_T)),
          (1 - ∏ vb ∈ M, wchi (g_sgn vb)) * (∏ vb ∈ M, c₁ vb) *
          (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
            else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout)) =
        (∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L1 X_T (Finset.univ \ Y_T)),
          (∏ vb ∈ M, c₁ vb) *
          (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
            else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout))) -
        (∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L1 X_T (Finset.univ \ Y_T)),
          (∏ vb ∈ M, c₂ vb) *
          (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
            else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro M _
      dsimp only [c₂]; rw [Finset.prod_mul_distrib]; ring
    rw [h1, hEq, sub_self]

/-- **`ℝ_{>0}`-Torus Scaling Hyper-Trek Engine (`not_PGIdentifiable_of_hypertrek_torus`):**
Scaling `c₁` by `t ^ (w vb)` yields `¬ PGIdentifiable G 𝒟 X_T Y_T` whenever every non-annihilated
input monomial has total weight `∑ vb ∈ M, w vb = 0` while the target's gadget-weighted sum moves! -/
theorem not_PGIdentifiable_of_hypertrek_torus (L1 : WalshLayout G) (gs : ι → HyperTrekGadget G L1)
    (c₁ : ObsBit L1 → ℝ) (w : ObsBit L1 → ℤ) (t : ℝ) (ht_pos : 0 < t)
    (hc₁ : ∀ vb, |c₁ vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    (hc₂ : ∀ vb, |t ^ (w vb) * c₁ vb| * ∏ g ∈ attGadgets gs vb, (1 + |(gs g).cTrek|) < 1)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hzero : ∀ p ∈ 𝒟, ∀ M ∈ (activeBits L1 (Finset.univ \ p.2)).powerset.filter
        (WalshValid L1 p.1 (Finset.univ \ p.2)),
      (∃ g : ι, (gs g).target ∈ M ∧ ∀ o0, gadgetExpectGamma (gs g) p.1 p.2 o0 = 0) ∨
      ∑ vb ∈ M, w vb = 0)
    (hdiff :
      ∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L1 X_T (Finset.univ \ Y_T)),
        (t ^ (∑ vb ∈ M, w vb) - 1) * (∏ vb ∈ M, c₁ vb) *
        (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
          else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout)) ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let c₂ : ObsBit L1 → ℝ := fun vb => t ^ (w vb) * c₁ vb
  have hprod_zpow : ∀ M : Finset (ObsBit L1), ∏ vb ∈ M, t ^ (w vb) = t ^ (∑ vb ∈ M, w vb) := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | @insert a M ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (ne_of_gt ht_pos)]
  apply not_PGIdentifiable_of_hypertrek_monomials L1 gs c₁ c₂ hc₁ hc₂
  · intro p hp M hM
    rcases hzero p hp M hM with hAnn | h0
    · exact Or.inl hAnn
    · right; dsimp only [c₂]; rw [Finset.prod_mul_distrib, hprod_zpow M, h0, zpow_zero, one_mul]
  · intro hEq; apply hdiff
    have h1 :
        ∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L1 X_T (Finset.univ \ Y_T)),
          (t ^ (∑ vb ∈ M, w vb) - 1) * (∏ vb ∈ M, c₁ vb) *
          (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
            else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout)) =
        (∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L1 X_T (Finset.univ \ Y_T)),
          (∏ vb ∈ M, c₂ vb) *
          (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
            else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout))) -
        (∑ M ∈ (activeBits L1 (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L1 X_T (Finset.univ \ Y_T)),
          (∏ vb ∈ M, c₁ vb) *
          (∏ g : ι, if (gs g).target ∈ M then gadgetExpectGamma (gs g) X_T Y_T (obsFalse (gs g).layout)
            else gadgetExpectOne (gs g) X_T Y_T (obsFalse (gs g).layout))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro M _
      dsimp only [c₂]; rw [Finset.prod_mul_distrib, hprod_zpow M]; ring
    rw [h1, hEq, sub_self]

end CombinedModel

end TCWalshHyperTrek
end Causality
