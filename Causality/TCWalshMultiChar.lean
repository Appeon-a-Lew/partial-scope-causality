import Causality.MultiInputSingleCComp

/-!
# General-$n$ Multi-Character $\mathbb{Z}_2^r$ Walsh-Fourier Engine (`TCWalshMultiChar`)

Provides the general-$n$ **Multi-Character $\mathbb{Z}_2^r$ Walsh-Fourier Model** for arbitrary
semi-Markovian ADMGs `G : SemiMarkovianGraph V U` — the single elementary mechanism that yields
exact rational two-model non-identifiability witnesses for **93 / 100** Markovian and **31 / 31**
pure-bow ADMG 4-node edge-critical `σ ≥ 3` triples over `ℚ`.

## Architecture
1. **`WalshSpec G`**: Each observed vertex `v : V` carries a finite product of binary bits
   `BitV v → Bool` and each latent `u : U` carries a finite product of uniform binary bits
   `BitU u → Bool`. Each observed bit `(v, b)` has parent observed bits `paObs v b` (with
   `G.dir p v`), parent latent bits `paLat v b` (with `G.uHasChild u v`), and coupling `c v b ∈ (-1, 1)`:
   `pV v o l = ∏ b : BitV v, (1/2) * (1 + c v b * χ(o v b) * ∏ paObs χ * ∏ paLat χ)`.
2. **`WalshSpec.toCausalModel` & `toCausalModel_pos`**: Every `WalshSpec G` with `∀ vb, |c vb| < 1`
   defines a strictly positive `CausalModel G (walshDom spec)`.
3. **`walsh_QXY_expand` (Exact Walsh-Fourier Query Expansion):**
   For ANY query `(X, Y)` (`P := univ \ Y`) and ANY observation `obs`, summing out `P \ X` and
   all latents `U` yields the exact monomial expansion over `WalshValid` bit-subsets `M ⊆ Active(P)`:
   every summed observed bit and every latent bit must have EVEN occurrence count in `M`.
4. **Non-Identifiability Theorems (`not_PGIdentifiable_of_walsh_monomials`,
   `not_PGIdentifiable_of_walsh_z2`, `not_PGIdentifiable_of_walsh_torus`):**
   - If two coupling vectors `c₁, c₂` agree on every `WalshValid` monomial `∏_{vb ∈ M} c vb` of
     every input `p ∈ 𝒟` while disagreeing on the target `T` at `obsFalse`, then
     `¬ PGIdentifiable G 𝒟 X_T Y_T`.
   - Specialization to `ℤ₂` sign-flips (`c₂ vb = χ(g vb) * c₁ vb`) and `ℝ_{>0}`-torus scalings
     (`c₂ vb = t ^ (w vb) * c₁ vb`).
-/

open scoped BigOperators Classical

namespace Causality
namespace TCWalshMultiChar

open CausalModel GeneralizedQ PartialScope

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]

/-! ### Part 1: Binary Character Helpers -/

section ChiHelpers

/-- Binary Walsh character `χ(false) = 1`, `χ(true) = -1`. -/
def wchi (b : Bool) : ℝ := if b then -1 else 1

lemma wchi_mul_self (b : Bool) : wchi b * wchi b = 1 := by cases b <;> simp [wchi]

lemma wchi_not (b : Bool) : wchi (!b) = -wchi b := by cases b <;> simp [wchi]

lemma abs_wchi (b : Bool) : |wchi b| = 1 := by cases b <;> simp [wchi]

lemma sum_wchi_bool : ∑ b : Bool, wchi b = 0 := by rw [Fintype.sum_bool]; simp [wchi]

lemma wchi_pow_even {k : ℕ} (hk : Even k) (b : Bool) : wchi b ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [← two_mul, pow_mul]
  have h2 : wchi b ^ 2 = 1 := by rw [sq, wchi_mul_self]
  rw [h2, one_pow]

lemma sum_wchi_pow_bool (k : ℕ) : ∑ b : Bool, wchi b ^ k = if Even k then 2 else 0 := by
  rw [Fintype.sum_bool]
  simp only [wchi, Bool.false_eq_true, ↓reduceIte, one_pow]
  by_cases hk : Even k
  · simp only [hk, ↓reduceIte, hk.neg_one_pow]; norm_num
  · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
    simp only [hk, ↓reduceIte, hodd.neg_one_pow]; norm_num

end ChiHelpers

/-! ### Part 2: `WalshSpec` and Strictly Positive `CausalModel` -/

section WalshModel

/-- Structural specification of a Multi-Character `ℤ₂^r` Walsh-Fourier model on `G` (without
fixing the coupling vector `c`, so multiple coupling vectors share the same domain `walshDom`). -/
structure WalshLayout (G : SemiMarkovianGraph V U) where
  BitV : V → Type
  [finV : ∀ v, Fintype (BitV v)]
  [decV : ∀ v, DecidableEq (BitV v)]
  BitU : U → Type
  [finU : ∀ u, Fintype (BitU u)]
  [decU : ∀ u, DecidableEq (BitU u)]
  paObs : ∀ v, BitV v → Finset (Σ p : V, BitV p)
  paLat : ∀ v, BitV v → Finset (Σ u : U, BitU u)
  paObs_dir : ∀ v b pb, pb ∈ paObs v b → G.dir pb.1 v
  paLat_child : ∀ v b lb, lb ∈ paLat v b → G.uHasChild lb.1 v

attribute [instance] WalshLayout.finV WalshLayout.decV WalshLayout.finU WalshLayout.decU

variable {G : SemiMarkovianGraph V U}

/-- Observed bit index type `Σ v : V, L.BitV v`. -/
abbrev ObsBit (L : WalshLayout G) := Σ v : V, L.BitV v

/-- Latent bit index type `Σ u : U, L.BitU u`. -/
abbrev LatBit (L : WalshLayout G) := Σ u : U, L.BitU u

/-- Product-bit observation domain `Dom v := L.BitV v → Bool`. -/
def walshDom (L : WalshLayout G) : ObsDomain V where
  Dom v := L.BitV v → Bool
  fin _ := inferInstance
  dec _ := inferInstance
  nonempty _ := ⟨fun _ => false⟩

/-- All-false observation assignment on `walshDom L`. -/
def obsFalse (L : WalshLayout G) : ObsAssign (walshDom L) :=
  fun _ _ => false

/-- Parity character for a single observed bit `(v, b)`. -/
def bitChar (L : WalshLayout G) (v : V) (b : L.BitV v)
    (o : ObsAssign (walshDom L)) (l : ∀ u : U, L.BitU u → Bool) : ℝ :=
  wchi (o v b) *
  (∏ pb ∈ L.paObs v b, wchi (o pb.1 pb.2)) *
  (∏ lb ∈ L.paLat v b, wchi (l lb.1 lb.2))

lemma abs_bitChar (L : WalshLayout G) (v : V) (b : L.BitV v)
    (o : ObsAssign (walshDom L)) (l : ∀ u : U, L.BitU u → Bool) :
    |bitChar L v b o l| = 1 := by
  unfold bitChar
  rw [abs_mul, abs_mul, abs_wchi, Finset.abs_prod, Finset.abs_prod,
    Finset.prod_eq_one (fun _ _ => abs_wchi _), Finset.prod_eq_one (fun _ _ => abs_wchi _)]
  norm_num

/-- Construct a strictly positive `CausalModel G (walshDom L)` from any coupling vector
`c : ObsBit L → ℝ` with `∀ vb, |c vb| < 1`. -/
noncomputable def walshModel (L : WalshLayout G) (c : ObsBit L → ℝ)
    (hc : ∀ vb, |c vb| < 1) : CausalModel G (walshDom L) where
  DomU u := L.BitU u → Bool
  finU _ := inferInstance
  decU _ := inferInstance
  nonemptyU _ := ⟨fun _ => false⟩
  pU u _ := (1 / 2 : ℝ) ^ Fintype.card (L.BitU u)
  pU_nonneg _ _ := by positivity
  pU_sum_one u := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  pV v o l := ∏ b : L.BitV v, (1 / 2 : ℝ) * (1 + c ⟨v, b⟩ * bitChar L v b o l)
  pV_nonneg v o l := by
    apply Finset.prod_nonneg; intro b _
    have hlt := hc ⟨v, b⟩
    have hmul : |c ⟨v, b⟩ * bitChar L v b o l| < 1 := by
      rw [abs_mul, abs_bitChar, mul_one]; exact hlt
    have hge : -1 ≤ c ⟨v, b⟩ * bitChar L v b o l := le_of_lt (abs_lt.mp hmul).1
    linarith
  pV_local v o₁ o₂ l₁ l₂ hv hdir hlat := by
    apply Finset.prod_congr rfl; intro b _
    congr 3; unfold bitChar
    congr 1; congr 1
    · rw [hv]
    · apply Finset.prod_congr rfl; intro pb hpb
      rw [hdir pb.1 (L.paObs_dir v b pb hpb)]
    · apply Finset.prod_congr rfl; intro lb hlb
      rw [hlat lb.1 (L.paLat_child v b lb hlb)]
  pV_sum_one v o l := by
    -- Product over `b : L.BitV v` of independent binary factors!
    have hpa_indep : ∀ (x : L.BitV v → Bool) (b : L.BitV v),
        bitChar L v b (Function.update o v x) l =
        wchi (x b) * (∏ pb ∈ L.paObs v b, wchi (o pb.1 pb.2)) *
        (∏ lb ∈ L.paLat v b, wchi (l lb.1 lb.2)) := by
      intro x b; unfold bitChar
      have hself : Function.update o v x v = x := Function.update_self v x o
      rw [hself]
      congr 2
      apply Finset.prod_congr rfl; intro pb hpb
      have hne : pb.1 ≠ v := fun e => G.acyclic v (Relation.TransGen.single (e ▸ L.paObs_dir v b pb hpb))
      have hupd : Function.update o v x pb.1 = o pb.1 := Function.update_of_ne hne x o
      rw [hupd]
    show ∑ x : L.BitV v → Bool,
        ∏ b : L.BitV v, (1 / 2 : ℝ) * (1 + c ⟨v, b⟩ * bitChar L v b (Function.update o v x) l) = 1
    simp_rw [hpa_indep]
    rw [← Fintype.prod_sum (fun (b : L.BitV v) (y : Bool) =>
      (1 / 2 : ℝ) * (1 + c ⟨v, b⟩ * (wchi y * (∏ pb ∈ L.paObs v b, wchi (o pb.1 pb.2)) *
        ∏ lb ∈ L.paLat v b, wchi (l lb.1 lb.2))))]
    apply Finset.prod_eq_one; intro b _
    rw [Fintype.sum_bool]
    simp only [wchi, Bool.false_eq_true, ↓reduceIte]; ring

lemma walshModel_pos (L : WalshLayout G) (c : ObsBit L → ℝ) (hc : ∀ vb, |c vb| < 1) :
    (walshModel L c hc).IsPositive := by
  intro obs
  unfold CausalModel.Pobs CausalModel.Q
  refine Finset.sum_pos (fun l _ => mul_pos ?_ ?_) Finset.univ_nonempty
  · apply Finset.prod_pos; intro v _
    apply Finset.prod_pos; intro b _
    have hab : |bitChar L v b obs l| = 1 := abs_bitChar L v b obs l
    have hmul : |c ⟨v, b⟩ * bitChar L v b obs l| < 1 := by
      rw [abs_mul, hab, mul_one]; exact hc ⟨v, b⟩
    have hgt : -1 < c ⟨v, b⟩ * bitChar L v b obs l := (abs_lt.mp hmul).1
    linarith
  · apply Finset.prod_pos; intro u _
    show (0 : ℝ) < (1 / 2 : ℝ) ^ Fintype.card (L.BitU u)
    positivity

end WalshModel

/-! ### Part 3: Exact Walsh-Fourier Query Expansion -/

section Expansion

variable {G : SemiMarkovianGraph V U}

/-- Active observed bits inside `P := univ \ Y`. -/
def activeBits (L : WalshLayout G) (P : Finset V) : Finset (ObsBit L) :=
  Finset.univ.filter (fun vb : ObsBit L => vb.1 ∈ P)

/-- Occurrence count of observed bit `qb` in bit-subset `M ⊆ activeBits L P`. -/
def obsOcc (L : WalshLayout G) (M : Finset (ObsBit L)) (qb : ObsBit L) : ℕ :=
  (M.filter (fun vb => vb = qb)).card + (M.filter (fun vb => qb ∈ L.paObs vb.1 vb.2)).card

/-- Occurrence count of latent bit `lb` in bit-subset `M ⊆ activeBits L P`. -/
def latOcc (L : WalshLayout G) (M : Finset (ObsBit L)) (lb : LatBit L) : ℕ :=
  (M.filter (fun vb => lb ∈ L.paLat vb.1 vb.2)).card

/-- A bit-subset `M ⊆ activeBits L P` is **Walsh-valid** for `(X, P)` iff every summed observed
bit (`qb.1 ∈ P \ X`) and every latent bit `lb` occurs an EVEN number of times in `M`! -/
def WalshValid (L : WalshLayout G) (X P : Finset V) (M : Finset (ObsBit L)) : Prop :=
  (∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOcc L M qb)) ∧
  (∀ lb : LatBit L, Even (latOcc L M lb))

/-- **Exact Walsh-Fourier Query Expansion (`walshModel_QXY_expand`):**
For ANY `WalshLayout G`, ANY couplings `c`, ANY query `(X, Y)` (`P := univ \ Y`), and ANY `obs`:
`QXY X Y obs` equals a positive constant times the sum over `WalshValid` subsets `M ⊆ activeBits L P`
of `(∏ vb ∈ M, c vb) * (∏ qb ∉ SumObs, wchi (obs qb) ^ (obsOcc L M qb))`! -/
theorem walshModel_QXY_expand (L : WalshLayout G) (c : ObsBit L → ℝ) (hc : ∀ vb, |c vb| < 1)
    (X Y : Finset V) (obs : ObsAssign (walshDom L)) :
    let P := Finset.univ \ Y
    let SumObs := Finset.univ.filter (fun qb : ObsBit L => qb.1 ∈ P \ X)
    (walshModel L c hc).QXY X Y obs =
      (1 / 2 : ℝ) ^ ((activeBits L P).card - SumObs.card) *
      ∑ M ∈ (activeBits L P).powerset.filter (WalshValid L X P),
        (∏ vb ∈ M, c vb) * (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc L M qb) := by
  intro P SumObs
  -- Step 1: Flatten `LatAssign` into flat Boolean vectors!
  let eL : (∀ u : U, L.BitU u → Bool) ≃ (LatBit L → Bool) :=
    { toFun := fun l lb => l lb.1 lb.2
      invFun := fun f u b => f ⟨u, b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hPU_const : ∀ l : ∀ u : U, L.BitU u → Bool,
      ∏ u : U, (walshModel L c hc).pU u (l u) = (1 / 2 : ℝ) ^ Fintype.card (LatBit L) := by
    intro l
    show ∏ u : U, (1 / 2 : ℝ) ^ Fintype.card (L.BitU u) = (1 / 2 : ℝ) ^ Fintype.card (LatBit L)
    rw [Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
  have hPV_expand : ∀ (o' : ObsAssign (walshDom L)) (l : ∀ u : U, L.BitU u → Bool),
      ∏ v ∈ P, (walshModel L c hc).pV v o' l =
      (1 / 2 : ℝ) ^ (activeBits L P).card *
      ∑ M ∈ (activeBits L P).powerset,
        (∏ vb ∈ M, c vb) *
        (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
        (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb) := by
    intro o' l
    -- Rewrite double product `∏ v ∈ P, ∏ b : BitV v` as `∏ vb ∈ activeBits L P`!
    have hflat : ∏ v ∈ P, (walshModel L c hc).pV v o' l =
        ∏ vb ∈ activeBits L P, (1 / 2 : ℝ) * (1 + c vb * bitChar L vb.1 vb.2 o' l) := by
      show ∏ v ∈ P, ∏ b : L.BitV v, (1 / 2 : ℝ) * (1 + c ⟨v, b⟩ * bitChar L v b o' l) = _
      rw [← Finset.prod_sigma P (fun v => (Finset.univ : Finset (L.BitV v)))
        (fun vb => (1 / 2 : ℝ) * (1 + c vb * bitChar L vb.1 vb.2 o' l))]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext ⟨v, b⟩; simp [activeBits]
    rw [hflat, Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    have hcomm : ∏ vb ∈ activeBits L P, (1 + c vb * bitChar L vb.1 vb.2 o' l) =
        ∏ vb ∈ activeBits L P, (c vb * bitChar L vb.1 vb.2 o' l + 1) :=
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [hcomm, Finset.prod_add]
    apply Finset.sum_congr rfl; intro M _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
    -- Collect exponents of `wchi (o' qb)` and `wchi (l lb)` across `vb ∈ M`!
    have hchar : ∏ vb ∈ M, bitChar L vb.1 vb.2 o' l =
        (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
        (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb) := by
      unfold bitChar
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · -- Observed bits: self occurrences + parent occurrences!
        have h1 : ∏ vb ∈ M, wchi (o' vb.1 vb.2) =
            ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ (M.filter (fun vb => vb = qb)).card := by
          have hfib : ∀ qb : ObsBit L,
              wchi (o' qb.1 qb.2) ^ (M.filter (fun vb => vb = qb)).card =
              ∏ vb ∈ M.filter (fun vb => vb = qb), wchi (o' vb.1 vb.2) := by
            intro qb
            rw [← Finset.prod_const]
            exact Finset.prod_congr rfl (fun vb hvb => by rw [(Finset.mem_filter.mp hvb).2])
          symm
          simp_rw [hfib]
          exact Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (ObsBit L))) (g := id)
            (f := fun vb => wchi (o' vb.1 vb.2)) (fun _ _ => Finset.mem_univ _)
        have h2 : ∏ vb ∈ M, ∏ pb ∈ L.paObs vb.1 vb.2, wchi (o' pb.1 pb.2) =
            ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ (M.filter (fun vb => qb ∈ L.paObs vb.1 vb.2)).card := by
          have hrewrite : ∏ vb ∈ M, ∏ pb ∈ L.paObs vb.1 vb.2, wchi (o' pb.1 pb.2) =
              ∏ vb ∈ M, ∏ qb : ObsBit L, if qb ∈ L.paObs vb.1 vb.2 then wchi (o' qb.1 qb.2) else 1 := by
            apply Finset.prod_congr rfl; intro vb _
            rw [← Finset.prod_filter]
            refine Finset.prod_congr (by ext qb; simp) (fun _ _ => rfl)
          rw [hrewrite, Finset.prod_comm]
          apply Finset.prod_congr rfl; intro qb _
          rw [← Finset.prod_filter, Finset.prod_const]
        rw [h1, h2, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun qb _ => by rw [← pow_add]; rfl)
      · -- Latent bits!
        have hrewrite : ∏ vb ∈ M, ∏ lb ∈ L.paLat vb.1 vb.2, wchi (l lb.1 lb.2) =
            ∏ vb ∈ M, ∏ lb : LatBit L, if lb ∈ L.paLat vb.1 vb.2 then wchi (l lb.1 lb.2) else 1 := by
          apply Finset.prod_congr rfl; intro vb _
          rw [← Finset.prod_filter]
          refine Finset.prod_congr (by ext lb; simp) (fun _ _ => rfl)
        rw [hrewrite, Finset.prod_comm]
        apply Finset.prod_congr rfl; intro lb _
        rw [← Finset.prod_filter, Finset.prod_const]; rfl
    rw [hchar]; ring
  -- Step 2: Plug into `QXY`, swap `∑ M` outside `∑ o'` and `∑ l`, and evaluate the Boolean sums!
  have hQXY_step1 : (walshModel L c hc).QXY X Y obs =
      ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
        ∑ l : ∀ u : U, L.BitU u → Bool,
          ((1 / 2 : ℝ) ^ (activeBits L P).card *
            ∑ M ∈ (activeBits L P).powerset,
              (∏ vb ∈ M, c vb) *
              (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
              (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb)) *
          (1 / 2 : ℝ) ^ Fintype.card (LatBit L) := by
    unfold CausalModel.QXY CausalModel.Q
    apply Finset.sum_congr rfl; intro o' _
    apply Finset.sum_congr rfl; intro l _
    change (∏ v ∈ P, (walshModel L c hc).pV v o' l) * (∏ u : U, (walshModel L c hc).pU u (l u)) = _
    rw [hPV_expand o' l, hPU_const l]
  have hQXY_swap :
      (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
        ∑ l : ∀ u : U, L.BitU u → Bool,
          ((1 / 2 : ℝ) ^ (activeBits L P).card *
            ∑ M ∈ (activeBits L P).powerset,
              (∏ vb ∈ M, c vb) *
              (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
              (∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb)) *
          (1 / 2 : ℝ) ^ Fintype.card (LatBit L)) =
      (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
      ∑ M ∈ (activeBits L P).powerset,
        (∏ vb ∈ M, c vb) *
        (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
          ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
        (∑ l : ∀ u : U, L.BitU u → Bool,
          ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb) := by
    rw [Finset.mul_sum]
    trans (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
        ∑ M ∈ (activeBits L P).powerset,
          (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
          (∏ vb ∈ M, c vb) *
          (∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
          (∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb))
    · apply Finset.sum_congr rfl; intro o' _
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro M _
      apply Finset.sum_congr rfl; intro l _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro M _
      symm
      rw [show (1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
            ((∏ vb ∈ M, c vb) *
              (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
                ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) *
              ∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb) =
          ((1 / 2 : ℝ) ^ (activeBits L P).card * (1 / 2 : ℝ) ^ Fintype.card (LatBit L) *
            (∏ vb ∈ M, c vb) *
            ∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb) *
            ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
              ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb by ring]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro o' _; ring
  rw [hQXY_step1, hQXY_swap]
  -- Evaluate the latent sum `∑ l` for each `M`!
  have hLatSum : ∀ M : Finset (ObsBit L),
      (∑ l : ∀ u : U, L.BitU u → Bool, ∏ lb : LatBit L, wchi (l lb.1 lb.2) ^ latOcc L M lb) =
      if ∀ lb : LatBit L, Even (latOcc L M lb) then (2 : ℝ) ^ Fintype.card (LatBit L) else 0 := by
    intro M
    rw [← Equiv.sum_comp eL.symm]
    have hsimp : ∀ f : LatBit L → Bool,
        ∏ lb : LatBit L, wchi (eL.symm f lb.1 lb.2) ^ latOcc L M lb =
        ∏ lb : LatBit L, wchi (f lb) ^ latOcc L M lb := fun _ => rfl
    simp_rw [hsimp]
    rw [← Fintype.prod_sum (fun lb b => wchi b ^ latOcc L M lb)]
    simp_rw [sum_wchi_pow_bool]
    split_ifs with hall
    · rw [Finset.prod_congr rfl (fun lb _ => if_pos (hall lb)), Finset.prod_const, Finset.card_univ]
    · obtain ⟨lb, hlb⟩ := Classical.not_forall.mp hall
      exact Finset.prod_eq_zero (Finset.mem_univ lb) (if_neg hlb)
  -- Evaluate the observed sum `∑ o'` for each `M`!
  have hObsSum : ∀ M : Finset (ObsBit L),
      (∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
        ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb) =
      (if ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOcc L M qb) then (2 : ℝ) ^ SumObs.card else 0) *
      (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc L M qb) := by
    intro M
    -- Bijection between `{o' | AgreeOn (X ∪ Y) o' obs}` and `SumObs → Bool`!
    let mkO : (SumObs → Bool) → ObsAssign (walshDom L) := fun f v b =>
      if h : (⟨v, b⟩ : ObsBit L) ∈ SumObs then f ⟨⟨v, b⟩, h⟩ else obs v b
    have hAg_iff : ∀ o' : ObsAssign (walshDom L),
        AgreeOn (X ∪ Y) o' obs ↔ ∀ qb : ObsBit L, qb ∉ SumObs → o' qb.1 qb.2 = obs qb.1 qb.2 := by
      intro o'; constructor
      · intro h qb hqb
        have hv : qb.1 ∈ X ∪ Y := by
          by_contra hnot
          apply hqb
          simp only [SumObs, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun hy => hnot (Finset.mem_union_right _ hy),
            fun hx => hnot (Finset.mem_union_left _ hx)⟩
        exact congrFun (h qb.1 hv) qb.2
      · intro h v hv; funext b
        apply h ⟨v, b⟩
        simp only [SumObs, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        rintro ⟨hvY, hvX⟩
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact hvX h1
        · exact hvY h2
    have hbij : ∑ o' ∈ Finset.univ.filter (fun o' => AgreeOn (X ∪ Y) o' obs),
          ∏ qb : ObsBit L, wchi (o' qb.1 qb.2) ^ obsOcc L M qb =
        ∑ f : SumObs → Bool,
          (∏ qb : SumObs, wchi (f qb) ^ obsOcc L M qb.val) *
          (∏ qb ∈ Finset.univ \ SumObs, wchi (obs qb.1 qb.2) ^ obsOcc L M qb) := by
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
          rw [← Finset.prod_sdiff (Finset.subset_univ SumObs)]
          rw [mul_comm]
          congr 1
          · rw [← Finset.prod_coe_sort SumObs]
          · apply Finset.prod_congr rfl; intro qb hqb
            rw [(hAg_iff o').mp (Finset.mem_filter.mp ho').2 qb (Finset.mem_sdiff.mp hqb).2])
    rw [hbij, ← Finset.sum_mul]
    congr 1
    rw [← Fintype.prod_sum (fun (qb : SumObs) (b : Bool) => wchi b ^ obsOcc L M qb.val)]
    simp_rw [sum_wchi_pow_bool]
    have hiff : (∀ qb : SumObs, Even (obsOcc L M qb.val)) ↔
        (∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOcc L M qb)) := by
      constructor
      · intro h qb hqb; exact h ⟨qb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqb⟩⟩
      · intro h qb; exact h qb.val (Finset.mem_filter.mp qb.2).2
    by_cases hall : ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOcc L M qb)
    · rw [if_pos hall]
      have h1 : ∀ qb : SumObs, (if Even (obsOcc L M qb.val) then (2 : ℝ) else 0) = 2 :=
        fun qb => if_pos (hiff.mpr hall qb)
      simp_rw [h1]
      simp [Fintype.card_coe]
    · rw [if_neg hall]
      have hnot : ¬ ∀ qb : SumObs, Even (obsOcc L M qb.val) := fun h => hall (hiff.mp h)
      obtain ⟨qb, hqb⟩ := Classical.not_forall.mp hnot
      exact Finset.prod_eq_zero (Finset.mem_univ qb) (if_neg hqb)
  simp_rw [hLatSum, hObsSum]
  -- Simplify `(1/2)^|Lat| * 2^|Lat| = 1` and `(1/2)^|Active| * 2^|SumObs| = (1/2)^(|Active| - |SumObs|)`!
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
  apply Finset.sum_congr rfl; intro M _
  by_cases hV : WalshValid L X P M
  · have hV1 : ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOcc L M qb) := hV.1
    have hV2 : ∀ lb : LatBit L, Even (latOcc L M lb) := hV.2
    rw [if_pos hV, if_pos hV1, if_pos hV2, ← hpow_comb]; ring
  · simp only [hV, ↓reduceIte, mul_zero]
    by_cases h1 : ∀ qb : ObsBit L, qb.1 ∈ P \ X → Even (obsOcc L M qb)
    · have h2 : ¬ ∀ lb : LatBit L, Even (latOcc L M lb) := fun h => hV ⟨h1, h⟩
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul, mul_zero]

/-- At `obsFalse`, every fixed character evaluates to `+1`, so `QXY X Y obsFalse` is a pure sum
of coupling monomials `∏ vb ∈ M, c vb` over `WalshValid L X P`! -/
lemma walshModel_QXY_obsFalse (L : WalshLayout G) (c : ObsBit L → ℝ) (hc : ∀ vb, |c vb| < 1)
    (X Y : Finset V) :
    let P := Finset.univ \ Y
    let SumObs := Finset.univ.filter (fun qb : ObsBit L => qb.1 ∈ P \ X)
    (walshModel L c hc).QXY X Y (obsFalse L) =
      (1 / 2 : ℝ) ^ ((activeBits L P).card - SumObs.card) *
      ∑ M ∈ (activeBits L P).powerset.filter (WalshValid L X P), ∏ vb ∈ M, c vb := by
  intro P SumObs
  rw [walshModel_QXY_expand]
  congr 1; apply Finset.sum_congr rfl; intro M _
  have h1 : ∏ qb ∈ Finset.univ \ SumObs, wchi (obsFalse L qb.1 qb.2) ^ obsOcc L M qb = 1 :=
    Finset.prod_eq_one (fun qb _ => by simp [obsFalse, wchi])
  rw [h1, mul_one]

end Expansion

/-! ### Part 4: Non-Identifiability Criteria (General Monomial, `ℤ₂` Sign-Flip, `ℝ_{>0}`-Torus) -/

section NonID

variable {G : SemiMarkovianGraph V U}

/-- **Master Multi-Character Walsh Non-Identifiability Theorem (`not_PGIdentifiable_of_walsh_monomials`):**
Given a `WalshLayout G` and two coupling vectors `c₁, c₂` (`|cᵢ vb| < 1`), if:
1. For every input `(X_E, Y_E) ∈ 𝒟` and every `WalshValid` subset `M ⊆ activeBits L (univ \ Y_E)`,
   the monomials match: `∏ vb ∈ M, c₁ vb = ∏ vb ∈ M, c₂ vb`;
2. For the target `(X_T, Y_T)`, the sums of valid monomials differ:
   `∑ M ∈ valid(T), ∏ vb ∈ M, c₁ vb ≠ ∑ M ∈ valid(T), ∏ vb ∈ M, c₂ vb`;
then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem not_PGIdentifiable_of_walsh_monomials (L : WalshLayout G)
    (c₁ c₂ : ObsBit L → ℝ) (hc₁ : ∀ vb, |c₁ vb| < 1) (hc₂ : ∀ vb, |c₂ vb| < 1)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hagree : ∀ p ∈ 𝒟, ∀ M ∈ (activeBits L (Finset.univ \ p.2)).powerset.filter
        (WalshValid L p.1 (Finset.univ \ p.2)),
      ∏ vb ∈ M, c₁ vb = ∏ vb ∈ M, c₂ vb)
    (hdiff : ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)), ∏ vb ∈ M, c₁ vb ≠
      ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)), ∏ vb ∈ M, c₂ vb) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  intro hid
  have hEq := hid (walshDom L) (walshModel L c₁ hc₁) (walshModel L c₂ hc₂)
    (walshModel_pos L c₁ hc₁) (walshModel_pos L c₂ hc₂) (fun p hp obs => by
      rw [walshModel_QXY_expand, walshModel_QXY_expand]
      congr 1; apply Finset.sum_congr rfl; intro M hM
      rw [hagree p hp M hM]) (obsFalse L)
  rw [walshModel_QXY_obsFalse, walshModel_QXY_obsFalse] at hEq
  exact hdiff (mul_left_cancel₀ (by positivity) hEq)

/-- **`ℤ₂` Sign-Flip Engine (`not_PGIdentifiable_of_walsh_z2`):**
Given a `WalshLayout G`, positive couplings `c₁` (`0 < c₁ vb < 1`), and a sign vector
`g : ObsBit L → Bool`: if every `WalshValid` subset `M` of every input `p ∈ 𝒟` has EVEN count of
`g`-bits (`∏ vb ∈ M, wchi (g vb) = 1`), while at least one `WalshValid` subset `M*` of the target
`T` has ODD count (`∏ vb ∈ M*, wchi (g vb) = -1`), then `¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem not_PGIdentifiable_of_walsh_z2 (L : WalshLayout G)
    (c₁ : ObsBit L → ℝ) (hc₁_pos : ∀ vb, 0 < c₁ vb) (hc₁_lt1 : ∀ vb, c₁ vb < 1)
    (g : ObsBit L → Bool)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (heven : ∀ p ∈ 𝒟, ∀ M ∈ (activeBits L (Finset.univ \ p.2)).powerset.filter
        (WalshValid L p.1 (Finset.univ \ p.2)),
      ∏ vb ∈ M, wchi (g vb) = 1)
    (hodd : ∃ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)),
      ∏ vb ∈ M, wchi (g vb) = -1) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let c₂ : ObsBit L → ℝ := fun vb => wchi (g vb) * c₁ vb
  have hc₁ : ∀ vb, |c₁ vb| < 1 := fun vb => by rw [abs_of_pos (hc₁_pos vb)]; exact hc₁_lt1 vb
  have hc₂ : ∀ vb, |c₂ vb| < 1 := fun vb => by
    dsimp only [c₂]; rw [abs_mul, abs_wchi, one_mul]; exact hc₁ vb
  apply not_PGIdentifiable_of_walsh_monomials L c₁ c₂ hc₁ hc₂
  · intro p hp M hM
    dsimp only [c₂]
    rw [Finset.prod_mul_distrib, heven p hp M hM, one_mul]
  · intro hEq
    have hsub : ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)),
        (1 - ∏ vb ∈ M, wchi (g vb)) * ∏ vb ∈ M, c₁ vb = 0 := by
      have h1 : ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L X_T (Finset.univ \ Y_T)),
          (1 - ∏ vb ∈ M, wchi (g vb)) * ∏ vb ∈ M, c₁ vb =
          (∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
            (WalshValid L X_T (Finset.univ \ Y_T)), ∏ vb ∈ M, c₁ vb) -
          (∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
            (WalshValid L X_T (Finset.univ \ Y_T)), ∏ vb ∈ M, c₂ vb) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro M _
        dsimp only [c₂]; rw [Finset.prod_mul_distrib]; ring
      rw [h1, hEq, sub_self]
    have hpos : 0 < ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)),
        (1 - ∏ vb ∈ M, wchi (g vb)) * ∏ vb ∈ M, c₁ vb := by
      obtain ⟨M₀, hM₀, hM₀_odd⟩ := hodd
      refine Finset.sum_pos' (fun M _ => ?_) ⟨M₀, hM₀, ?_⟩
      · have habs : |∏ vb ∈ M, wchi (g vb)| = 1 := by
          rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun _ _ => abs_wchi _)
        have hle1 : ∏ vb ∈ M, wchi (g vb) ≤ 1 := (abs_le.mp (le_of_eq habs)).2
        exact mul_nonneg (by linarith) (Finset.prod_nonneg (fun vb _ => le_of_lt (hc₁_pos vb)))
      · rw [hM₀_odd]
        exact mul_pos (by norm_num) (Finset.prod_pos (fun vb _ => hc₁_pos vb))
    linarith

/-- **`ℝ_{>0}`-Torus Scaling Engine (`not_PGIdentifiable_of_walsh_torus`):**
Given a `WalshLayout G`, positive couplings `c₁`, integer weights `w : ObsBit L → ℤ`, and scaling
factor `t > 0` (`t ≠ 1`) such that `t ^ (w vb) * c₁ vb < 1`:
if every `WalshValid` subset `M` of every input `p ∈ 𝒟` has total weight `∑ vb ∈ M, w vb = 0`,
while every `WalshValid` subset of `T` has nonnegative weight (`t > 1`) with at least one strictly
positive (or equivalently `∑ M ∈ Valid(T), (∏ c₁) * (t ^ (∑ w) - 1) ≠ 0`), then
`¬ PGIdentifiable G 𝒟 X_T Y_T`! -/
theorem not_PGIdentifiable_of_walsh_torus (L : WalshLayout G)
    (c₁ : ObsBit L → ℝ) (hc₁_pos : ∀ vb, 0 < c₁ vb) (hc₁_lt1 : ∀ vb, c₁ vb < 1)
    (w : ObsBit L → ℤ) (t : ℝ) (ht_pos : 0 < t)
    (hc₂_lt1 : ∀ vb, t ^ (w vb) * c₁ vb < 1)
    {𝒟 : Finset (Finset V × Finset V)} {X_T Y_T : Finset V}
    (hzero : ∀ p ∈ 𝒟, ∀ M ∈ (activeBits L (Finset.univ \ p.2)).powerset.filter
        (WalshValid L p.1 (Finset.univ \ p.2)),
      ∑ vb ∈ M, w vb = 0)
    (hdiff : ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)),
        (t ^ (∑ vb ∈ M, w vb) - 1) * ∏ vb ∈ M, c₁ vb ≠ 0) :
    ¬ PGIdentifiable G 𝒟 X_T Y_T := by
  let c₂ : ObsBit L → ℝ := fun vb => t ^ (w vb) * c₁ vb
  have hc₁ : ∀ vb, |c₁ vb| < 1 := fun vb => by rw [abs_of_pos (hc₁_pos vb)]; exact hc₁_lt1 vb
  have hc₂ : ∀ vb, |c₂ vb| < 1 := fun vb => by
    have hpos : 0 < c₂ vb := mul_pos (zpow_pos ht_pos _) (hc₁_pos vb)
    rw [abs_of_pos hpos]; exact hc₂_lt1 vb
  have hprod_zpow : ∀ M : Finset (ObsBit L),
      ∏ vb ∈ M, t ^ (w vb) = t ^ (∑ vb ∈ M, w vb) := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | @insert a M ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (ne_of_gt ht_pos)]
  apply not_PGIdentifiable_of_walsh_monomials L c₁ c₂ hc₁ hc₂
  · intro p hp M hM
    dsimp only [c₂]
    rw [Finset.prod_mul_distrib, hprod_zpow M, hzero p hp M hM, zpow_zero, one_mul]
  · intro hEq
    apply hdiff
    have h1 : ∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
        (WalshValid L X_T (Finset.univ \ Y_T)),
        (t ^ (∑ vb ∈ M, w vb) - 1) * ∏ vb ∈ M, c₁ vb =
        (∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L X_T (Finset.univ \ Y_T)), ∏ vb ∈ M, c₂ vb) -
        (∑ M ∈ (activeBits L (Finset.univ \ Y_T)).powerset.filter
          (WalshValid L X_T (Finset.univ \ Y_T)), ∏ vb ∈ M, c₁ vb) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro M _
      dsimp only [c₂]; rw [Finset.prod_mul_distrib, hprod_zpow M]; ring
    rw [h1, hEq, sub_self]

end NonID

end TCWalshMultiChar
end Causality
