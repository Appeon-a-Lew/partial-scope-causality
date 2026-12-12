import Causality.TCInfiniteHierarchy
import Causality.PGIDHorizon

/-!
# The horizon checker is computable on codes (unconditionally)

`TCInfiniteHierarchy.horizonCheck` (disjointness guard + `PGIDHorizon.PGID_Horizon`) is stated
on `PGInstance`, whose vertex sets are dependent `Finset (Fin n)`. This module proves, without
any extra hypothesis, that the map `c ↦ horizonCheck c.toInstance` on numeric codes `PGCode` is
Mathlib-`Primrec`, hence `Computable` (`horizonCheck_code_primrec`,
`horizonCheck_code_computable`), and packages it as a genuine `SoundRECalculus`
(`horizonCalculus`, which proves the coded 3-node chain: `horizonCalculus_provable_chain3`).

**Method.** Every function used by `PGID_Horizon` is re-implemented on raw code data: a vertex
set is an arbitrary `List ℕ`, read as a subset of `Fin n` through `codeFinset n` (entries `≥ n`
are ignored; no normal form is maintained). For each function `f` there is

* a list-level version `fL` (`ancInL`, `reachViaSetL`, `latProjDirBL`, `latProjBiBL`,
  `latProjBlockBL`, `latProjCCompOfL`, `latProjCCompOfSetL`, `latProjAncInL`, `auxL`,
  `PGID_HorizonL`, …), built only from `List.range`, `filter`, `any`, `all`, `++`, `map`,
  `foldr` and `Nat.iterate` (fixpoints are iterated exactly `n = Fintype.card (Fin n)` times, as
  in the original definitions);
* an agreement lemma `codeFinset n (fL …) = f (codeGraph n E L) … (codeFinset n …)` (or the
  `Bool` analogue);
* a `Primrec` lemma in relative form (`Primrec fun a => fL (n a) (E a) …` from `Primrec`
  hypotheses on the arguments).

The fuel-bounded recursion `LatProj_ID_FactorAux` becomes `Nat.iterate` of a step on states
`(A, P, Option Bool)` (`auxStepL`), with a decided state absorbing; the powerset quantifier in
`PGID_Horizon` becomes a quantifier over all sub-lists (`subsL`, a `foldr`).
No `decide`-implies-computable principle is used: every `Primrec` proof is assembled from
Mathlib's `Primrec` combinators.
-/

namespace Causality
namespace TCHorizonComputable

open TCInfiniteHierarchy PGIDHorizon Primrec

/-! ## 0. Toolkit -/

section Toolkit

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem primrec_list_filter {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec₂ p) : Primrec fun a => (f a).filter (p a) :=
  (list_foldr hf (const []) (to₂ <| cond (hp.comp fst (fst.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd))).of_eq fun a => by
    induction f a with
    | nil => rfl
    | cons b l ih =>
      simp only [List.foldr_cons, ih, List.filter_cons]
      cases p a b <;> rfl

end Toolkit

/-- Bool membership in a list of naturals. -/
def memL (l : List ℕ) (i : ℕ) : Bool := l.any (fun j => decide (j = i))

theorem memL_eq_true {l : List ℕ} {i : ℕ} : memL l i = true ↔ i ∈ l := by
  simp [memL]

theorem primrec_memL {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => memL (f a) (g a) :=
  list_any hf (Primrec.eq.decide.comp snd (hg.comp fst))

theorem mem_codeFinset {n : ℕ} {l : List ℕ} {i : Fin n} : i ∈ codeFinset n l ↔ i.val ∈ l := by
  simp [codeFinset]

/-- Directed edge test of `codeGraph`. -/
def dirL (E : List (ℕ × ℕ)) (p q : ℕ) : Bool :=
  decide (p < q) && E.any (fun e => decide (e = (p, q)))

theorem dirL_eq_true {E : List (ℕ × ℕ)} {p q : ℕ} : dirL E p q = true ↔ p < q ∧ (p, q) ∈ E := by
  simp [dirL]

theorem primrec_dirL {α : Type} [Primcodable α] {E : α → List (ℕ × ℕ)} {p q : α → ℕ}
    (hE : Primrec E) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => dirL (E a) (p a) (q a) :=
  Primrec.and.comp (nat_lt.decide.comp hp hq)
    (list_any hE (Primrec.eq.decide.comp snd ((hp.comp fst).pair (hq.comp fst))))

theorem codeGraph_dir {n : ℕ} {E L : List (ℕ × ℕ)} (p q : Fin n) :
    (codeGraph n E L).dir p q ↔ dirL E p.val q.val = true := by
  rw [dirL_eq_true]; rfl

theorem codeFinset_iterate {n : ℕ} {fL : List ℕ → List ℕ} {f : Finset (Fin n) → Finset (Fin n)}
    (h : ∀ l, codeFinset n (fL l) = f (codeFinset n l)) (k : ℕ) (l : List ℕ) :
    codeFinset n (fL^[k] l) = f^[k] (codeFinset n l) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

/-! ## 1. Ancestors (`ancStep`, `ancIn`) -/

def ancStepL (n : ℕ) (E : List (ℕ × ℕ)) (S A : List ℕ) : List ℕ :=
  A ++ S.filter (fun x => A.any (fun y => decide (y < n) && dirL E x y))

def ancInL (n : ℕ) (E : List (ℕ × ℕ)) (S Y : List ℕ) : List ℕ :=
  (ancStepL n E S)^[n] (Y.filter (fun y => memL S y))

theorem codeFinset_ancStepL (n : ℕ) (E L : List (ℕ × ℕ)) (S A : List ℕ) :
    codeFinset n (ancStepL n E S A) =
      (codeGraph n E L).ancStep (codeFinset n S) (codeFinset n A) := by
  ext x
  simp only [ancStepL, SemiMarkovianGraph.ancStep, mem_codeFinset, Finset.mem_union,
    Finset.mem_filter, List.mem_append, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, codeGraph_dir]
  constructor
  · rintro (h | ⟨hS, y, hy, hyn, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hS, ⟨y, hyn⟩, by simpa using hy, hd⟩
  · rintro (h | ⟨hS, y, hy, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hS, y.val, by simpa using hy, y.isLt, hd⟩

theorem codeFinset_inter (n : ℕ) (A B : List ℕ) :
    codeFinset n (A.filter (fun y => memL B y)) = codeFinset n A ∩ codeFinset n B := by
  ext x
  simp [mem_codeFinset, memL_eq_true]

theorem codeFinset_ancInL (n : ℕ) (E L : List (ℕ × ℕ)) (S Y : List ℕ) :
    codeFinset n (ancInL n E S Y) =
      (codeGraph n E L).ancIn (codeFinset n S) (codeFinset n Y) := by
  rw [ancInL, codeFinset_iterate (codeFinset_ancStepL n E L S), codeFinset_inter,
    SemiMarkovianGraph.ancIn, Fintype.card_fin]

theorem primrec_ancStepL {α : Type} [Primcodable α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    {S A : α → List ℕ} (hn : Primrec n) (hE : Primrec E) (hS : Primrec S) (hA : Primrec A) :
    Primrec fun a => ancStepL (n a) (E a) (S a) (A a) :=
  list_append.comp hA <| primrec_list_filter hS <|
    list_any (hA.comp fst) <| Primrec.and.comp (nat_lt.decide.comp snd (hn.comp (fst.comp fst)))
      (primrec_dirL (hE.comp (fst.comp fst)) (snd.comp fst) snd)

theorem primrec_ancInL {α : Type} [Primcodable α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    {S Y : α → List ℕ} (hn : Primrec n) (hE : Primrec E) (hS : Primrec S) (hY : Primrec Y) :
    Primrec fun a => ancInL (n a) (E a) (S a) (Y a) :=
  nat_iterate hn (primrec_list_filter hY (primrec_memL (hS.comp fst) snd))
    (primrec_ancStepL (hn.comp fst) (hE.comp fst) (hS.comp fst) snd)

/-! ## 2. Reachability through `W` (`reachViaStep`, `reachViaSet`) -/

def reachViaStepL (n : ℕ) (E : List (ℕ × ℕ)) (W A : List ℕ) : List ℕ :=
  A ++ (List.range n).filter (fun q => A.any (fun p => decide (p < n) && memL W p && dirL E p q))

def reachViaSetL (n : ℕ) (E : List (ℕ × ℕ)) (W : List ℕ) (a : ℕ) : List ℕ :=
  (reachViaStepL n E W)^[n] [a]

theorem codeFinset_reachViaStepL (n : ℕ) (E L : List (ℕ × ℕ)) (W A : List ℕ) :
    codeFinset n (reachViaStepL n E W A) =
      reachViaStep (codeGraph n E L) (codeFinset n W) (codeFinset n A) := by
  ext q
  simp only [reachViaStepL, reachViaStep, mem_codeFinset, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and, List.mem_append, List.mem_filter,
    List.mem_range, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, codeGraph_dir,
    memL_eq_true]
  constructor
  · rintro (h | ⟨_, p, hp, ⟨hpn, hW⟩, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨p, hpn⟩, hp, hW, hd⟩
  · rintro (h | ⟨p, hp, hW, hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q.isLt, p.val, hp, ⟨p.isLt, hW⟩, hd⟩

theorem codeFinset_singleton (n : ℕ) (a : Fin n) : codeFinset n [a.val] = {a} := by
  ext x
  simp [mem_codeFinset, Fin.val_inj]

theorem codeFinset_reachViaSetL (n : ℕ) (E L : List (ℕ × ℕ)) (W : List ℕ) (a : Fin n) :
    codeFinset n (reachViaSetL n E W a.val) =
      reachViaSet (codeGraph n E L) (codeFinset n W) a := by
  rw [reachViaSetL, codeFinset_iterate (codeFinset_reachViaStepL n E L W), codeFinset_singleton,
    reachViaSet, Fintype.card_fin]

theorem primrec_reachViaStepL {α : Type} [Primcodable α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    {W A : α → List ℕ} (hn : Primrec n) (hE : Primrec E) (hW : Primrec W) (hA : Primrec A) :
    Primrec fun a => reachViaStepL (n a) (E a) (W a) (A a) :=
  list_append.comp hA <| primrec_list_filter (list_range.comp hn) <|
    list_any (hA.comp fst) <| Primrec.and.comp
      (Primrec.and.comp (nat_lt.decide.comp snd (hn.comp (fst.comp fst)))
        (primrec_memL (hW.comp (fst.comp fst)) snd))
      (primrec_dirL (hE.comp (fst.comp fst)) snd (snd.comp fst))

theorem primrec_reachViaSetL {α : Type} [Primcodable α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    {W : α → List ℕ} {v : α → ℕ} (hn : Primrec n) (hE : Primrec E) (hW : Primrec W)
    (hv : Primrec v) : Primrec fun a => reachViaSetL (n a) (E a) (W a) (v a) :=
  nat_iterate hn (list_cons.comp hv (const []))
    (primrec_reachViaStepL (hn.comp fst) (hE.comp fst) (hW.comp fst) snd)

/-- `decide` with an arbitrary (unified, not synthesized) instance. -/
theorem decide_inst_iff {p : Prop} {inst : Decidable p} : @decide p inst = true ↔ p :=
  @decide_eq_true_iff p inst

theorem mem_reachViaSet_code {n : ℕ} {E L : List (ℕ × ℕ)} {W : List ℕ} {a b : Fin n} :
    b ∈ reachViaSet (codeGraph n E L) (codeFinset n W) a ↔ b.val ∈ reachViaSetL n E W a.val := by
  rw [← codeFinset_reachViaSetL n E L W a, mem_codeFinset]

theorem codeFinset_nil (n : ℕ) : codeFinset n [] = ∅ := by
  ext x; simp [mem_codeFinset]

theorem exists_mem_list_iff_fin {γ : Type} (l : List γ) (P : γ → Prop) :
    (∃ x ∈ l, P x) ↔ ∃ u : Fin l.length, P l[u] := by
  constructor
  · rintro ⟨x, hx, hP⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨i, hi⟩, hP⟩
  · rintro ⟨u, hP⟩
    exact ⟨_, List.getElem_mem u.isLt, hP⟩

theorem primrec_codeLatents {α : Type} [Primcodable α] {n : α → ℕ} {L : α → List (ℕ × ℕ)}
    (hn : Primrec n) (hL : Primrec L) : Primrec fun a => codeLatents (n a) (L a) := by
  have h : Primrec fun a => (L a).filter (fun p => decide (p.1 < n a) &&
      (decide (p.2 < n a) && !decide (p.1 = p.2))) :=
    primrec_list_filter hL (Primrec.and.comp (nat_lt.decide.comp (fst.comp snd) (hn.comp fst))
      (Primrec.and.comp (nat_lt.decide.comp (snd.comp snd) (hn.comp fst))
        (Primrec.not.comp (Primrec.eq.decide.comp (fst.comp snd) (snd.comp snd)))))
  refine h.of_eq fun a => ?_
  unfold codeLatents
  apply List.filter_congr
  intro p _
  simp

/-! ## 3. Latent-projected edges and blocks -/

def latProjDirBL (n : ℕ) (E : List (ℕ × ℕ)) (W : List ℕ) (a b : ℕ) : Bool :=
  !decide (a = b) && (List.range n).any (fun c => dirL E a c && memL (reachViaSetL n E W c) b)

theorem latProjDirBL_eq (n : ℕ) (E L : List (ℕ × ℕ)) (W : List ℕ) (a b : Fin n) :
    latProjDirBL n E W a.val b.val = latProjDirB (codeGraph n E L) (codeFinset n W) a b := by
  rw [Bool.eq_iff_iff, latProjDirB, decide_inst_iff]
  simp only [latProjDirBL, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, List.mem_range, memL_eq_true, codeGraph_dir, Fin.val_inj,
    mem_reachViaSet_code]
  constructor
  · rintro ⟨hne, c, hc, hd, hm⟩
    exact ⟨hne, ⟨c, hc⟩, hd, hm⟩
  · rintro ⟨hne, c, hd, hm⟩
    exact ⟨hne, c.val, c.isLt, hd, hm⟩

theorem primrec_latProjDirBL {α : Type} [Primcodable α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    {W : α → List ℕ} {a b : α → ℕ} (hn : Primrec n) (hE : Primrec E) (hW : Primrec W)
    (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => latProjDirBL (n x) (E x) (W x) (a x) (b x) :=
  Primrec.and.comp (Primrec.not.comp (Primrec.eq.decide.comp ha hb)) <|
    list_any (list_range.comp hn) <| Primrec.and.comp
      (primrec_dirL (hE.comp fst) (ha.comp fst) snd)
      (primrec_memL (primrec_reachViaSetL (hn.comp fst) (hE.comp fst) (hW.comp fst) snd)
        (hb.comp fst))

def latProjBiBL (n : ℕ) (E Lv : List (ℕ × ℕ)) (W : List ℕ) (a b : ℕ) : Bool :=
  !decide (a = b) &&
    (W.any (fun w => decide (w < n) && memL (reachViaSetL n E W w) a &&
        memL (reachViaSetL n E W w) b) ||
      Lv.any (fun l => (memL (reachViaSetL n E W l.1) a && memL (reachViaSetL n E W l.2) b) ||
        (memL (reachViaSetL n E W l.2) a && memL (reachViaSetL n E W l.1) b)))

theorem latProjBiBL_eq (n : ℕ) (E L : List (ℕ × ℕ)) (W : List ℕ) (a b : Fin n) :
    latProjBiBL n E (codeLatents n L) W a.val b.val =
      latProjBiB (codeGraph n E L) (codeFinset n W) a b := by
  rw [Bool.eq_iff_iff, latProjBiB, decide_inst_iff]
  simp only [latProjBiBL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true, memL_eq_true, Fin.val_inj, decide_eq_true_eq,
    mem_reachViaSet_code, mem_codeFinset]
  refine and_congr Iff.rfl (or_congr ?_ ?_)
  · constructor
    · rintro ⟨w, hw, ⟨hwn, h1⟩, h2⟩
      exact ⟨⟨w, hwn⟩, hw, h1, h2⟩
    · rintro ⟨w, hw, h1, h2⟩
      exact ⟨w.val, hw, ⟨w.isLt, h1⟩, h2⟩
  · rw [exists_mem_list_iff_fin]
    exact Iff.rfl

theorem primrec_latProjBiBL {α : Type} [Primcodable α] {n : α → ℕ} {E Lv : α → List (ℕ × ℕ)}
    {W : α → List ℕ} {a b : α → ℕ} (hn : Primrec n) (hE : Primrec E) (hLv : Primrec Lv)
    (hW : Primrec W) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => latProjBiBL (n x) (E x) (Lv x) (W x) (a x) (b x) := by
  have hR : ∀ {β : Type} [Primcodable β] {g : β → α} {v : β → ℕ}, Primrec g → Primrec v →
      Primrec fun y => reachViaSetL (n (g y)) (E (g y)) (W (g y)) (v y) :=
    fun hg hv => primrec_reachViaSetL (hn.comp hg) (hE.comp hg) (hW.comp hg) hv
  exact Primrec.and.comp (Primrec.not.comp (Primrec.eq.decide.comp ha hb)) <|
    Primrec.or.comp
      (list_any hW <| Primrec.and.comp
        (Primrec.and.comp (nat_lt.decide.comp snd (hn.comp fst))
          (primrec_memL (hR fst snd) (ha.comp fst)))
        (primrec_memL (hR fst snd) (hb.comp fst)))
      (list_any hLv <| Primrec.or.comp
        (Primrec.and.comp (primrec_memL (hR fst (fst.comp snd)) (ha.comp fst))
          (primrec_memL (hR fst (snd.comp snd)) (hb.comp fst)))
        (Primrec.and.comp (primrec_memL (hR fst (snd.comp snd)) (ha.comp fst))
          (primrec_memL (hR fst (fst.comp snd)) (hb.comp fst))))

def latProjBlockBL (n : ℕ) (E : List (ℕ × ℕ)) (W C : List ℕ) : List ℕ :=
  C ++ W.filter (fun w => C.any (fun c => decide (c < n) && memL (reachViaSetL n E W w) c))

theorem codeFinset_latProjBlockBL (n : ℕ) (E L : List (ℕ × ℕ)) (W C : List ℕ) :
    codeFinset n (latProjBlockBL n E W C) =
      latProjBlockB (codeGraph n E L) (codeFinset n W) (codeFinset n C) := by
  ext x
  simp only [latProjBlockBL, latProjBlockB, mem_codeFinset, Finset.mem_union, Finset.mem_filter,
    List.mem_append, List.mem_filter, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    memL_eq_true, mem_reachViaSet_code]
  constructor
  · rintro (h | ⟨hW, c, hc, hcn, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hW, ⟨c, hcn⟩, hc, hm⟩
  · rintro (h | ⟨hW, c, hc, hm⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hW, c.val, hc, c.isLt, hm⟩

theorem primrec_latProjBlockBL {α : Type} [Primcodable α] {n : α → ℕ} {E : α → List (ℕ × ℕ)}
    {W C : α → List ℕ} (hn : Primrec n) (hE : Primrec E) (hW : Primrec W) (hC : Primrec C) :
    Primrec fun x => latProjBlockBL (n x) (E x) (W x) (C x) :=
  list_append.comp hC <| primrec_list_filter hW <| list_any (hC.comp fst) <|
    Primrec.and.comp (nat_lt.decide.comp snd (hn.comp (fst.comp fst)))
      (primrec_memL (primrec_reachViaSetL (hn.comp (fst.comp fst)) (hE.comp (fst.comp fst))
        (hW.comp (fst.comp fst)) (snd.comp fst)) snd)

/-! ## 4. Latent-projected c-components and ancestors -/

def latProjCCompStepL (n : ℕ) (E Lv : List (ℕ × ℕ)) (W H A : List ℕ) : List ℕ :=
  A ++ H.filter (fun y => A.any (fun a => decide (a < n) && latProjBiBL n E Lv W a y))

def latProjCCompOfL (n : ℕ) (E Lv : List (ℕ × ℕ)) (W H : List ℕ) (v : ℕ) : List ℕ :=
  (latProjCCompStepL n E Lv W H)^[n] (bif memL H v then [v] else [])

def latProjCCompOfSetL (n : ℕ) (E Lv : List (ℕ × ℕ)) (W H C : List ℕ) : List ℕ :=
  (latProjCCompStepL n E Lv W H)^[n] (C.filter (fun y => memL H y))

theorem codeFinset_latProjCCompStepL (n : ℕ) (E L : List (ℕ × ℕ)) (W H A : List ℕ) :
    codeFinset n (latProjCCompStepL n E (codeLatents n L) W H A) =
      latProjCCompStep (codeGraph n E L) (codeFinset n W) (codeFinset n H) (codeFinset n A) := by
  ext y
  simp only [latProjCCompStepL, latProjCCompStep, mem_codeFinset, Finset.mem_union,
    Finset.mem_filter, List.mem_append, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hH, a, ha, han, hb⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hH, ⟨a, han⟩, ha, ?_⟩
      rw [← latProjBiBL_eq]; exact hb
  · rintro (h | ⟨hH, a, ha, hb⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hH, a.val, ha, a.isLt, ?_⟩
      rw [latProjBiBL_eq n E L W a y]; exact hb

theorem codeFinset_latProjCCompOfL (n : ℕ) (E L : List (ℕ × ℕ)) (W H : List ℕ) (v : Fin n) :
    codeFinset n (latProjCCompOfL n E (codeLatents n L) W H v.val) =
      latProjCCompOf (codeGraph n E L) (codeFinset n W) (codeFinset n H) v := by
  rw [latProjCCompOfL, codeFinset_iterate (codeFinset_latProjCCompStepL n E L W H),
    latProjCCompOf, Fintype.card_fin]
  congr 1
  by_cases h : v.val ∈ H
  · have h' : v ∈ codeFinset n H := mem_codeFinset.mpr h
    rw [(memL_eq_true.mpr h : memL H v.val = true)]
    simp only [h', ↓reduceIte, Bool.cond_true]
    exact codeFinset_singleton n v
  · have h' : v ∉ codeFinset n H := fun h'' => h (mem_codeFinset.mp h'')
    have hf : memL H v.val = false := by
      cases hm : memL H v.val
      · rfl
      · exact absurd (memL_eq_true.mp hm) h
    rw [hf]
    simp only [h', ↓reduceIte, Bool.cond_false]
    exact codeFinset_nil n

theorem codeFinset_latProjCCompOfSetL (n : ℕ) (E L : List (ℕ × ℕ)) (W H C : List ℕ) :
    codeFinset n (latProjCCompOfSetL n E (codeLatents n L) W H C) =
      latProjCCompOfSet (codeGraph n E L) (codeFinset n W) (codeFinset n H) (codeFinset n C) := by
  rw [latProjCCompOfSetL, codeFinset_iterate (codeFinset_latProjCCompStepL n E L W H),
    codeFinset_inter, latProjCCompOfSet, Fintype.card_fin]

theorem primrec_latProjCCompStepL {α : Type} [Primcodable α] {n : α → ℕ}
    {E Lv : α → List (ℕ × ℕ)} {W H A : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hLv : Primrec Lv) (hW : Primrec W) (hH : Primrec H) (hA : Primrec A) :
    Primrec fun x => latProjCCompStepL (n x) (E x) (Lv x) (W x) (H x) (A x) :=
  list_append.comp hA <| primrec_list_filter hH <| list_any (hA.comp fst) <|
    Primrec.and.comp (nat_lt.decide.comp snd (hn.comp (fst.comp fst)))
      (primrec_latProjBiBL (hn.comp (fst.comp fst)) (hE.comp (fst.comp fst))
        (hLv.comp (fst.comp fst)) (hW.comp (fst.comp fst)) snd (snd.comp fst))

theorem primrec_latProjCCompOfL {α : Type} [Primcodable α] {n : α → ℕ}
    {E Lv : α → List (ℕ × ℕ)} {W H : α → List ℕ} {v : α → ℕ} (hn : Primrec n) (hE : Primrec E)
    (hLv : Primrec Lv) (hW : Primrec W) (hH : Primrec H) (hv : Primrec v) :
    Primrec fun x => latProjCCompOfL (n x) (E x) (Lv x) (W x) (H x) (v x) :=
  nat_iterate hn (cond (primrec_memL hH hv) (list_cons.comp hv (const [])) (const []))
    (primrec_latProjCCompStepL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hW.comp fst)
      (hH.comp fst) snd)

theorem primrec_latProjCCompOfSetL {α : Type} [Primcodable α] {n : α → ℕ}
    {E Lv : α → List (ℕ × ℕ)} {W H C : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hLv : Primrec Lv) (hW : Primrec W) (hH : Primrec H) (hC : Primrec C) :
    Primrec fun x => latProjCCompOfSetL (n x) (E x) (Lv x) (W x) (H x) (C x) :=
  nat_iterate hn (primrec_list_filter hC (primrec_memL (hH.comp fst) snd))
    (primrec_latProjCCompStepL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hW.comp fst)
      (hH.comp fst) snd)

def latProjAncStepL (n : ℕ) (E : List (ℕ × ℕ)) (W H A : List ℕ) : List ℕ :=
  A ++ H.filter (fun x => A.any (fun y => decide (y < n) && latProjDirBL n E W x y))

def latProjAncInL (n : ℕ) (E : List (ℕ × ℕ)) (W H S : List ℕ) : List ℕ :=
  (latProjAncStepL n E W H)^[n] (S.filter (fun y => memL H y))

theorem codeFinset_latProjAncStepL (n : ℕ) (E L : List (ℕ × ℕ)) (W H A : List ℕ) :
    codeFinset n (latProjAncStepL n E W H A) =
      latProjAncStep (codeGraph n E L) (codeFinset n W) (codeFinset n H) (codeFinset n A) := by
  ext x
  simp only [latProjAncStepL, latProjAncStep, mem_codeFinset, Finset.mem_union,
    Finset.mem_filter, List.mem_append, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hH, y, hy, hyn, hb⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hH, ⟨y, hyn⟩, hy, ?_⟩
      rw [← latProjDirBL_eq]; exact hb
  · rintro (h | ⟨hH, y, hy, hb⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hH, y.val, hy, y.isLt, ?_⟩
      rw [latProjDirBL_eq n E L W x y]; exact hb

theorem codeFinset_latProjAncInL (n : ℕ) (E L : List (ℕ × ℕ)) (W H S : List ℕ) :
    codeFinset n (latProjAncInL n E W H S) =
      latProjAncIn (codeGraph n E L) (codeFinset n W) (codeFinset n H) (codeFinset n S) := by
  rw [latProjAncInL, codeFinset_iterate (codeFinset_latProjAncStepL n E L W H),
    codeFinset_inter, latProjAncIn, Fintype.card_fin]

theorem primrec_latProjAncStepL {α : Type} [Primcodable α] {n : α → ℕ}
    {E : α → List (ℕ × ℕ)} {W H A : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hW : Primrec W) (hH : Primrec H) (hA : Primrec A) :
    Primrec fun x => latProjAncStepL (n x) (E x) (W x) (H x) (A x) :=
  list_append.comp hA <| primrec_list_filter hH <| list_any (hA.comp fst) <|
    Primrec.and.comp (nat_lt.decide.comp snd (hn.comp (fst.comp fst)))
      (primrec_latProjDirBL (hn.comp (fst.comp fst)) (hE.comp (fst.comp fst))
        (hW.comp (fst.comp fst)) (snd.comp fst) snd)

theorem primrec_latProjAncInL {α : Type} [Primcodable α] {n : α → ℕ}
    {E : α → List (ℕ × ℕ)} {W H S : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hW : Primrec W) (hH : Primrec H) (hS : Primrec S) :
    Primrec fun x => latProjAncInL (n x) (E x) (W x) (H x) (S x) :=
  nat_iterate hn (primrec_list_filter hS (primrec_memL (hH.comp fst) snd))
    (primrec_latProjAncStepL (hn.comp fst) (hE.comp fst) (hW.comp fst) (hH.comp fst) snd)

/-! ## 5. Set operations: equality, inclusion, difference, complement, disjointness -/

def setEqL (n : ℕ) (A B : List ℕ) : Bool :=
  (List.range n).all (fun i => decide (memL A i = memL B i))

def subL (n : ℕ) (A B : List ℕ) : Bool :=
  (List.range n).all (fun i => !memL A i || memL B i)

def sdiffL (A B : List ℕ) : List ℕ :=
  A.filter (fun x => !memL B x)

def complL (n : ℕ) (Y : List ℕ) : List ℕ :=
  (List.range n).filter (fun i => !memL Y i)

def disjL (n : ℕ) (A B : List ℕ) : Bool :=
  (List.range n).all (fun i => !(memL A i && memL B i))

theorem bool_imp_iff {a b : Bool} : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

theorem bool_nand_iff {a b : Bool} : (!(a && b)) = true ↔ (a = true → ¬ b = true) := by
  cases a <;> cases b <;> simp

theorem bool_not_iff {a : Bool} : (!a) = true ↔ ¬ a = true := by
  cases a <;> simp

theorem memL_eq_memL_iff {A B : List ℕ} {i : ℕ} : memL A i = memL B i ↔ (i ∈ A ↔ i ∈ B) := by
  rw [Bool.eq_iff_iff, memL_eq_true, memL_eq_true]

theorem setEqL_iff (n : ℕ) (A B : List ℕ) :
    setEqL n A B = true ↔ codeFinset n A = codeFinset n B := by
  simp only [setEqL, List.all_eq_true, List.mem_range, decide_eq_true_eq, Finset.ext_iff,
    mem_codeFinset, Fin.forall_iff, memL_eq_memL_iff]

theorem subL_iff (n : ℕ) (A B : List ℕ) :
    subL n A B = true ↔ codeFinset n A ⊆ codeFinset n B := by
  simp only [subL, List.all_eq_true, List.mem_range, bool_imp_iff, memL_eq_true,
    Finset.subset_iff, mem_codeFinset, Fin.forall_iff]

theorem codeFinset_sdiffL (n : ℕ) (A B : List ℕ) :
    codeFinset n (sdiffL A B) = codeFinset n A \ codeFinset n B := by
  ext x
  simp only [sdiffL, mem_codeFinset, Finset.mem_sdiff, List.mem_filter, bool_not_iff,
    memL_eq_true]

theorem codeFinset_complL (n : ℕ) (Y : List ℕ) :
    codeFinset n (complL n Y) = Finset.univ \ codeFinset n Y := by
  ext x
  simp only [complL, mem_codeFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
    List.mem_filter, List.mem_range, bool_not_iff, memL_eq_true, x.isLt]

theorem disjL_iff (n : ℕ) (A B : List ℕ) :
    disjL n A B = true ↔ Disjoint (codeFinset n A) (codeFinset n B) := by
  simp only [disjL, List.all_eq_true, List.mem_range, bool_nand_iff, memL_eq_true,
    Finset.disjoint_left, mem_codeFinset, Fin.forall_iff]

section SetPrimrec

variable {α : Type} [Primcodable α] {n : α → ℕ} {A B : α → List ℕ}

theorem primrec_setEqL (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun x => setEqL (n x) (A x) (B x) :=
  list_all (list_range.comp hn) (Primrec.eq.decide.comp (primrec_memL (hA.comp fst) snd)
    (primrec_memL (hB.comp fst) snd))

theorem primrec_subL (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun x => subL (n x) (A x) (B x) :=
  list_all (list_range.comp hn) (Primrec.or.comp
    (Primrec.not.comp (primrec_memL (hA.comp fst) snd)) (primrec_memL (hB.comp fst) snd))

theorem primrec_sdiffL (hA : Primrec A) (hB : Primrec B) :
    Primrec fun x => sdiffL (A x) (B x) :=
  primrec_list_filter hA (Primrec.not.comp (primrec_memL (hB.comp fst) snd))

theorem primrec_complL (hn : Primrec n) (hA : Primrec A) :
    Primrec fun x => complL (n x) (A x) :=
  primrec_list_filter (list_range.comp hn) (Primrec.not.comp (primrec_memL (hA.comp fst) snd))

theorem primrec_disjL (hn : Primrec n) (hA : Primrec A) (hB : Primrec B) :
    Primrec fun x => disjL (n x) (A x) (B x) :=
  list_all (list_range.comp hn) (Primrec.not.comp (Primrec.and.comp
    (primrec_memL (hA.comp fst) snd) (primrec_memL (hB.comp fst) snd)))

end SetPrimrec

/-! ## 6. The fuel-bounded single-input recursion `LatProj_ID_FactorAux` -/

/-- State of the iteration: current `(A, P)` and, once decided, the answer. -/
abbrev AuxState : Type := List ℕ × List ℕ × Option Bool

/-- One unfolding of `LatProj_ID_FactorAux` on an undecided state `(A, P)`. -/
def auxBodyL (n : ℕ) (E Lv : List (ℕ × ℕ)) (C PC A P : List ℕ) : AuxState :=
  bif setEqL n A C && setEqL n P PC then (A, P, some true)
  else bif !(subL n C A && subL n PC P) then (A, P, some false)
  else bif !setEqL n (latProjAncInL n E (sdiffL P A) A C) A then
    (latProjAncInL n E (sdiffL P A) A C, ancInL n E P (latProjAncInL n E (sdiffL P A) A C), none)
  else bif !setEqL n (latProjCCompOfSetL n E Lv (sdiffL P A) A C) A then
    (latProjCCompOfSetL n E Lv (sdiffL P A) A C,
      latProjBlockBL n E (sdiffL P A) (latProjCCompOfSetL n E Lv (sdiffL P A) A C), none)
  else (A, P, some false)

def auxStepL (n : ℕ) (E Lv : List (ℕ × ℕ)) (C PC : List ℕ) (s : AuxState) : AuxState :=
  bif s.2.2.isSome then s else auxBodyL n E Lv C PC s.1 s.2.1

def auxFinL (n : ℕ) (C PC : List ℕ) (s : AuxState) : Bool :=
  s.2.2.getD (setEqL n s.1 C && setEqL n s.2.1 PC)

def auxL (n : ℕ) (E Lv : List (ℕ × ℕ)) (fuel : ℕ) (A P C PC : List ℕ) : Bool :=
  auxFinL n C PC ((auxStepL n E Lv C PC)^[fuel] (A, P, none))

theorem auxStepL_iterate_decided (n : ℕ) (E Lv : List (ℕ × ℕ)) (C PC A P : List ℕ) (b : Bool)
    (k : ℕ) : (auxStepL n E Lv C PC)^[k] (A, P, some b) = (A, P, some b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

theorem auxL_eq (n : ℕ) (E L : List (ℕ × ℕ)) (C PC : List ℕ) (fuel : ℕ) :
    ∀ A P : List ℕ, auxL n E (codeLatents n L) fuel A P C PC =
      LatProj_ID_FactorAux (codeGraph n E L) fuel (codeFinset n A) (codeFinset n P)
        (codeFinset n C) (codeFinset n PC) := by
  induction fuel with
  | zero =>
    intro A P
    rw [Bool.eq_iff_iff, LatProj_ID_FactorAux, decide_inst_iff]
    simp only [auxL, Function.iterate_zero, id_eq, auxFinL, Option.getD_none, Bool.and_eq_true,
      setEqL_iff]
  | succ fuel ih =>
    intro A P
    have hstep : auxL n E (codeLatents n L) (fuel + 1) A P C PC =
        auxFinL n C PC ((auxStepL n E (codeLatents n L) C PC)^[fuel]
          (auxBodyL n E (codeLatents n L) C PC A P)) := by
      rw [auxL, Function.iterate_succ_apply]; rfl
    rw [hstep, LatProj_ID_FactorAux]
    dsimp only
    rw [← codeFinset_sdiffL, ← codeFinset_latProjAncInL n E L, ← codeFinset_ancInL n E L,
      ← codeFinset_latProjCCompOfSetL n E L, ← codeFinset_latProjBlockBL n E L]
    unfold auxBodyL
    cases h1 : (setEqL n A C && setEqL n P PC)
    · have h1' : ¬ (codeFinset n A = codeFinset n C ∧ codeFinset n P = codeFinset n PC) := by
        rw [← setEqL_iff, ← setEqL_iff, ← Bool.and_eq_true, h1]; simp
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1')]
      cases h2 : (subL n C A && subL n PC P)
      · have h2' : ¬ (codeFinset n C ⊆ codeFinset n A ∧ codeFinset n PC ⊆ codeFinset n P) := by
          rw [← subL_iff, ← subL_iff, ← Bool.and_eq_true, h2]; simp
        rw [ite_eq_left_of_eq_true _ _ (eq_true h2')]
        simp only [Bool.cond_false, Bool.not_false, Bool.cond_true]
        rw [auxStepL_iterate_decided]; rfl
      · have h2' : ¬ ¬ (codeFinset n C ⊆ codeFinset n A ∧ codeFinset n PC ⊆ codeFinset n P) := by
          rw [← subL_iff, ← subL_iff, ← Bool.and_eq_true, h2]; simp
        rw [ite_eq_right_of_eq_false _ _ (eq_false h2')]
        simp only [Bool.cond_false, Bool.not_true]
        cases h3 : setEqL n (latProjAncInL n E (sdiffL P A) A C) A
        · have h3' : codeFinset n (latProjAncInL n E (sdiffL P A) A C) ≠ codeFinset n A := by
            rw [ne_eq, ← setEqL_iff, h3]; simp
          rw [ite_eq_left_of_eq_true _ _ (eq_true h3')]
          simp only [Bool.not_false, Bool.cond_true]
          exact ih _ _
        · have h3' : ¬ codeFinset n (latProjAncInL n E (sdiffL P A) A C) ≠ codeFinset n A := by
            rw [ne_eq, ← setEqL_iff, h3]; simp
          rw [ite_eq_right_of_eq_false _ _ (eq_false h3')]
          simp only [Bool.not_true, Bool.cond_false]
          cases h4 : setEqL n (latProjCCompOfSetL n E (codeLatents n L) (sdiffL P A) A C) A
          · have h4' : codeFinset n (latProjCCompOfSetL n E (codeLatents n L) (sdiffL P A) A C) ≠
                codeFinset n A := by
              rw [ne_eq, ← setEqL_iff, h4]; simp
            rw [ite_eq_left_of_eq_true _ _ (eq_true h4')]
            simp only [Bool.not_false, Bool.cond_true]
            exact ih _ _
          · have h4' : ¬ codeFinset n (latProjCCompOfSetL n E (codeLatents n L) (sdiffL P A) A C) ≠
                codeFinset n A := by
              rw [ne_eq, ← setEqL_iff, h4]; simp
            rw [ite_eq_right_of_eq_false _ _ (eq_false h4')]
            simp only [Bool.not_true, Bool.cond_false]
            rw [auxStepL_iterate_decided]; rfl
    · have h1' : codeFinset n A = codeFinset n C ∧ codeFinset n P = codeFinset n PC := by
        rw [← setEqL_iff, ← setEqL_iff, ← Bool.and_eq_true, h1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1')]
      simp only [Bool.cond_true]
      rw [auxStepL_iterate_decided]; rfl

section AuxPrimrec

variable {α : Type} [Primcodable α] {n : α → ℕ} {E Lv : α → List (ℕ × ℕ)}
  {C PC A P : α → List ℕ}

theorem primrec_auxBodyL (hn : Primrec n) (hE : Primrec E) (hLv : Primrec Lv) (hC : Primrec C)
    (hPC : Primrec PC) (hA : Primrec A) (hP : Primrec P) :
    Primrec fun x => auxBodyL (n x) (E x) (Lv x) (C x) (PC x) (A x) (P x) := by
  have hW : Primrec fun x => sdiffL (P x) (A x) := primrec_sdiffL hP hA
  have hA' : Primrec fun x => latProjAncInL (n x) (E x) (sdiffL (P x) (A x)) (A x) (C x) :=
    primrec_latProjAncInL hn hE hW hA hC
  have hK : Primrec fun x =>
      latProjCCompOfSetL (n x) (E x) (Lv x) (sdiffL (P x) (A x)) (A x) (C x) :=
    primrec_latProjCCompOfSetL hn hE hLv hW hA hC
  exact cond (Primrec.and.comp (primrec_setEqL hn hA hC) (primrec_setEqL hn hP hPC))
    (hA.pair (hP.pair (const (some true))))
    (cond (Primrec.not.comp (Primrec.and.comp (primrec_subL hn hC hA) (primrec_subL hn hPC hP)))
      (hA.pair (hP.pair (const (some false))))
      (cond (Primrec.not.comp (primrec_setEqL hn hA' hA))
        (hA'.pair ((primrec_ancInL hn hE hP hA').pair (const none)))
        (cond (Primrec.not.comp (primrec_setEqL hn hK hA))
          (hK.pair ((primrec_latProjBlockBL hn hE hW hK).pair (const none)))
          (hA.pair (hP.pair (const (some false)))))))

theorem primrec_auxL {fuel : α → ℕ} (hn : Primrec n) (hE : Primrec E) (hLv : Primrec Lv)
    (hfuel : Primrec fuel) (hA : Primrec A) (hP : Primrec P) (hC : Primrec C)
    (hPC : Primrec PC) :
    Primrec fun x => auxL (n x) (E x) (Lv x) (fuel x) (A x) (P x) (C x) (PC x) := by
  have hstep : Primrec₂ fun x (s : AuxState) => auxStepL (n x) (E x) (Lv x) (C x) (PC x) s :=
    cond (option_isSome.comp (snd.comp (snd.comp snd))) snd
      (primrec_auxBodyL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hC.comp fst) (hPC.comp fst)
        (fst.comp snd) (fst.comp (snd.comp snd)))
  have hit := nat_iterate hfuel (hA.pair (hP.pair (const (none : Option Bool)))) hstep
  exact option_getD.comp (snd.comp (snd.comp hit))
    (Primrec.and.comp (primrec_setEqL hn (fst.comp hit) hC)
      (primrec_setEqL hn (fst.comp (snd.comp hit)) hPC))

end AuxPrimrec

/-! ## 7. Enumerating sub-lists (for the powerset quantifier) -/

/-- All sub-lists of `l` (with multiplicity), as a `foldr`. -/
def subsL (l : List ℕ) : List (List ℕ) :=
  l.foldr (fun a r => r ++ r.map (a :: ·)) [[]]

theorem subset_of_mem_subsL {l s : List ℕ} (hs : s ∈ subsL l) : ∀ x ∈ s, x ∈ l := by
  induction l generalizing s with
  | nil =>
    simp only [subsL, List.foldr_nil, List.mem_singleton] at hs
    subst hs; simp
  | cons a l ih =>
    simp only [subsL, List.foldr_cons, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨t, ht, rfl⟩
    · intro x hx; exact List.mem_cons_of_mem a (ih hs x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih ht x hx)

theorem filter_mem_subsL (l : List ℕ) (p : ℕ → Bool) : l.filter p ∈ subsL l := by
  induction l with
  | nil => simp [subsL]
  | cons a l ih =>
    simp only [subsL, List.foldr_cons, List.mem_append, List.mem_map, List.filter_cons]
    cases p a
    · exact Or.inl ih
    · exact Or.inr ⟨_, ih, rfl⟩

theorem primrec_subsL {α : Type} [Primcodable α] {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun x => subsL (f x) := by
  have h2 : Primrec₂ fun (p : ℕ × List (List ℕ)) (t : List ℕ) => p.1 :: t :=
    list_cons.comp (fst.comp fst) snd
  have h1 : Primrec fun p : ℕ × List (List ℕ) => p.2 ++ p.2.map (p.1 :: ·) :=
    list_append.comp snd (list_map snd h2)
  have h : Primrec₂ fun (_ : α) (p : ℕ × List (List ℕ)) => p.2 ++ p.2.map (p.1 :: ·) :=
    h1.comp snd
  exact list_foldr hf (const [[]]) h

/-- The powerset quantifier over a coded set, as a quantifier over sub-lists. -/
theorem exists_powerset_code_iff (n : ℕ) (D : List ℕ) (Q : Finset (Fin n) → Prop) :
    (∃ H ∈ (codeFinset n D).powerset, Q H) ↔ ∃ s ∈ subsL D, Q (codeFinset n s) := by
  constructor
  · rintro ⟨H, hH, hQ⟩
    rw [Finset.mem_powerset] at hH
    refine ⟨D.filter (fun x => if h : x < n then decide (⟨x, h⟩ ∈ H) else false),
      filter_mem_subsL _ _, ?_⟩
    have hEq : codeFinset n (D.filter (fun x => if h : x < n then decide (⟨x, h⟩ ∈ H) else false))
        = H := by
      ext y
      simp only [mem_codeFinset, List.mem_filter, y.isLt, ↓reduceDIte, Fin.eta,
        decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨mem_codeFinset.mp (hH h), h⟩⟩
    rw [hEq]; exact hQ
  · rintro ⟨s, hs, hQ⟩
    refine ⟨codeFinset n s, ?_, hQ⟩
    rw [Finset.mem_powerset]
    intro y hy
    exact mem_codeFinset.mpr (subset_of_mem_subsL hs _ (mem_codeFinset.mp hy))

/-! ## 8. The horizon test `PGID_Horizon` -/

/-- The premise family of a code, as in `PGCode.toInstance`. -/
abbrev codeD (n : ℕ) (Ds : List (List ℕ × List ℕ)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (Ds.map (fun p => (codeFinset n p.1, codeFinset n p.2))).toFinset

/-- Some premise identifies the component `CL` with block `PCL`. -/
def premiseL (n : ℕ) (E Lv : List (ℕ × ℕ)) (Ds : List (List ℕ × List ℕ)) (CL PCL : List ℕ) :
    Bool :=
  Ds.any (fun q => disjL n q.1 q.2 && auxL n E Lv n q.1 (ancInL n E (complL n q.2) q.1) CL PCL)

/-- The marginalized set `W_H = Anc_{G[V \ Y]}(H) \ H`. -/
def horizonWL (n : ℕ) (E : List (ℕ × ℕ)) (Y H : List ℕ) : List ℕ :=
  sdiffL (ancInL n E (complL n Y) H) H

def horizonInnerL (n : ℕ) (E Lv : List (ℕ × ℕ)) (Ds : List (List ℕ × List ℕ)) (X Y H : List ℕ) :
    Bool :=
  subL n X H && H.all (fun v => !decide (v < n) ||
    premiseL n E Lv Ds (latProjCCompOfL n E Lv (horizonWL n E Y H) H v)
      (latProjBlockBL n E (horizonWL n E Y H) (latProjCCompOfL n E Lv (horizonWL n E Y H) H v)))

/-- List-level `PGID_Horizon`. -/
def PGID_HorizonL (n : ℕ) (E Lv : List (ℕ × ℕ)) (Ds : List (List ℕ × List ℕ)) (X Y : List ℕ) :
    Bool :=
  (subsL (ancInL n E (complL n Y) X)).any (fun H => horizonInnerL n E Lv Ds X Y H)

theorem auxL_factor_eq (n : ℕ) (E L : List (ℕ × ℕ)) (q1 q2 CL PCL : List ℕ) :
    auxL n E (codeLatents n L) n q1 (ancInL n E (complL n q2) q1) CL PCL =
      LatProj_ID_Factor (codeGraph n E L) (codeFinset n q1)
        ((codeGraph n E L).ancIn (Finset.univ \ codeFinset n q2) (codeFinset n q1))
        (codeFinset n CL) (codeFinset n PCL) := by
  rw [auxL_eq, codeFinset_ancInL n E L, codeFinset_complL, LatProj_ID_Factor, Fintype.card_fin]

theorem premiseL_iff (n : ℕ) (E L : List (ℕ × ℕ)) (Ds : List (List ℕ × List ℕ))
    (CL PCL : List ℕ) :
    premiseL n E (codeLatents n L) Ds CL PCL = true ↔
      ∃ p ∈ codeD n Ds, Disjoint p.1 p.2 ∧
        LatProj_ID_Factor (codeGraph n E L) p.1
          ((codeGraph n E L).ancIn (Finset.univ \ p.2) p.1)
          (codeFinset n CL) (codeFinset n PCL) = true := by
  rw [premiseL, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    rw [Bool.and_eq_true, disjL_iff, auxL_factor_eq n E L] at h
    exact ⟨(codeFinset n q.1, codeFinset n q.2),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩), h.1, h.2⟩
  · rintro ⟨p, hp, hd, hf⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    refine ⟨q, hq, ?_⟩
    rw [Bool.and_eq_true, disjL_iff, auxL_factor_eq n E L]
    exact ⟨hd, hf⟩

theorem horizonInnerL_iff (n : ℕ) (E L : List (ℕ × ℕ)) (Ds : List (List ℕ × List ℕ))
    (X Y H : List ℕ) :
    horizonInnerL n E (codeLatents n L) Ds X Y H = true ↔
      (codeFinset n X ⊆ codeFinset n H ∧
        ∀ C ∈ latProjCComps (codeGraph n E L)
            ((codeGraph n E L).ancIn (codeFinset n (complL n Y)) (codeFinset n H) \
              codeFinset n H) (codeFinset n H),
          ∃ p ∈ codeD n Ds, Disjoint p.1 p.2 ∧
            LatProj_ID_Factor (codeGraph n E L) p.1
              ((codeGraph n E L).ancIn (Finset.univ \ p.2) p.1) C
              (latProjBlockB (codeGraph n E L)
                ((codeGraph n E L).ancIn (codeFinset n (complL n Y)) (codeFinset n H) \
                  codeFinset n H) C) = true) := by
  rw [horizonInnerL, Bool.and_eq_true, subL_iff]
  refine and_congr Iff.rfl ?_
  have hW : codeFinset n (horizonWL n E Y H) =
      (codeGraph n E L).ancIn (codeFinset n (complL n Y)) (codeFinset n H) \ codeFinset n H := by
    rw [horizonWL, codeFinset_sdiffL, codeFinset_ancInL n E L]
  rw [← hW, latProjCComps, Finset.forall_mem_image, List.all_eq_true]
  constructor
  · intro h v hv
    have h1 := bool_imp_iff.mp (h v.val (mem_codeFinset.mp hv)) (decide_eq_true v.isLt)
    rw [premiseL_iff n E L, codeFinset_latProjBlockBL n E L, codeFinset_latProjCCompOfL n E L]
      at h1
    exact h1
  · intro h v hv
    rw [bool_imp_iff]
    intro hvn
    have hvn' : v < n := of_decide_eq_true hvn
    have h1 := h (mem_codeFinset.mpr hv : (⟨v, hvn'⟩ : Fin n) ∈ codeFinset n H)
    rw [premiseL_iff n E L, codeFinset_latProjBlockBL n E L,
      codeFinset_latProjCCompOfL n E L _ _ ⟨v, hvn'⟩]
    exact h1

theorem PGID_HorizonL_eq (n : ℕ) (E L : List (ℕ × ℕ)) (Ds : List (List ℕ × List ℕ))
    (X Y : List ℕ) :
    PGID_HorizonL n E (codeLatents n L) Ds X Y =
      PGID_Horizon (codeGraph n E L) (codeD n Ds) (codeFinset n X) (codeFinset n Y) := by
  rw [Bool.eq_iff_iff, PGID_Horizon]
  dsimp only
  rw [decide_inst_iff, ← codeFinset_complL, ← codeFinset_ancInL n E L,
    exists_powerset_code_iff, PGID_HorizonL, List.any_eq_true]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  exact horizonInnerL_iff n E L Ds X Y s

/-! ## 9. The headline theorems -/

/-- List-level horizon checker on codes. -/
def horizonL (c : PGCode) : Bool :=
  disjL c.1 c.2.2.2.2.1 c.2.2.2.2.2 &&
    PGID_HorizonL c.1 c.2.1 (codeLatents c.1 c.2.2.1) c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2

theorem horizonL_eq (c : PGCode) : horizonL c = horizonCheck c.toInstance := by
  show _ = (decide (Disjoint (codeFinset c.1 c.2.2.2.2.1) (codeFinset c.1 c.2.2.2.2.2)) &&
      PGID_Horizon (codeGraph c.1 c.2.1 c.2.2.1) (codeD c.1 c.2.2.2.1)
        (codeFinset c.1 c.2.2.2.2.1) (codeFinset c.1 c.2.2.2.2.2))
  rw [horizonL, PGID_HorizonL_eq]
  congr 1
  rw [Bool.eq_iff_iff, disjL_iff, decide_inst_iff]

section HorizonPrimrec

variable {α : Type} [Primcodable α] {n : α → ℕ} {E Lv : α → List (ℕ × ℕ)}
  {Ds : α → List (List ℕ × List ℕ)}

theorem primrec_premiseL {CL PCL : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hLv : Primrec Lv) (hDs : Primrec Ds) (hCL : Primrec CL) (hPCL : Primrec PCL) :
    Primrec fun x => premiseL (n x) (E x) (Lv x) (Ds x) (CL x) (PCL x) :=
  list_any hDs <| Primrec.and.comp (primrec_disjL (hn.comp fst) (fst.comp snd) (snd.comp snd))
    (primrec_auxL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hn.comp fst) (fst.comp snd)
      (primrec_ancInL (hn.comp fst) (hE.comp fst) (primrec_complL (hn.comp fst) (snd.comp snd))
        (fst.comp snd)) (hCL.comp fst) (hPCL.comp fst))

theorem primrec_horizonWL {Y H : α → List ℕ} (hn : Primrec n) (hE : Primrec E) (hY : Primrec Y)
    (hH : Primrec H) : Primrec fun x => horizonWL (n x) (E x) (Y x) (H x) :=
  primrec_sdiffL (primrec_ancInL hn hE (primrec_complL hn hY) hH) hH

theorem primrec_horizonInnerL {X Y H : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hLv : Primrec Lv) (hDs : Primrec Ds) (hX : Primrec X) (hY : Primrec Y) (hH : Primrec H) :
    Primrec fun x => horizonInnerL (n x) (E x) (Lv x) (Ds x) (X x) (Y x) (H x) := by
  have hW := primrec_horizonWL hn hE hY hH
  have hCL : Primrec fun p : α × ℕ =>
      latProjCCompOfL (n p.1) (E p.1) (Lv p.1) (horizonWL (n p.1) (E p.1) (Y p.1) (H p.1))
        (H p.1) p.2 :=
    primrec_latProjCCompOfL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hW.comp fst)
      (hH.comp fst) snd
  exact Primrec.and.comp (primrec_subL hn hX hH) <| list_all hH <|
    Primrec.or.comp (Primrec.not.comp (nat_lt.decide.comp snd (hn.comp fst)))
      (primrec_premiseL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hDs.comp fst) hCL
        (primrec_latProjBlockBL (hn.comp fst) (hE.comp fst) (hW.comp fst) hCL))

theorem primrec_PGID_HorizonL {X Y : α → List ℕ} (hn : Primrec n) (hE : Primrec E)
    (hLv : Primrec Lv) (hDs : Primrec Ds) (hX : Primrec X) (hY : Primrec Y) :
    Primrec fun x => PGID_HorizonL (n x) (E x) (Lv x) (Ds x) (X x) (Y x) :=
  list_any (primrec_subsL (primrec_ancInL hn hE (primrec_complL hn hY) hX))
    (primrec_horizonInnerL (hn.comp fst) (hE.comp fst) (hLv.comp fst) (hDs.comp fst)
      (hX.comp fst) (hY.comp fst) snd)

end HorizonPrimrec

theorem primrec_horizonL : Primrec horizonL := by
  have hn : Primrec fun c : PGCode => c.1 := fst
  have hE : Primrec fun c : PGCode => c.2.1 := fst.comp snd
  have hL : Primrec fun c : PGCode => c.2.2.1 := fst.comp (snd.comp snd)
  have hDs : Primrec fun c : PGCode => c.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hX : Primrec fun c : PGCode => c.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have hY : Primrec fun c : PGCode => c.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  exact Primrec.and.comp (primrec_disjL hn hX hY)
    (primrec_PGID_HorizonL hn hE (primrec_codeLatents hn hL) hDs hX hY)

/-- **The horizon checker on codes is primitive recursive** (unconditionally). -/
theorem horizonCheck_code_primrec : Primrec (fun c : PGCode => horizonCheck c.toInstance) :=
  primrec_horizonL.of_eq horizonL_eq

/-- **The horizon checker on codes is Mathlib-`Computable`** (unconditionally). -/
theorem horizonCheck_code_computable : Computable (fun c : PGCode => horizonCheck c.toInstance) :=
  horizonCheck_code_primrec.to_comp

/-- **A genuine sound r.e. calculus from the horizon checker** (ignores the proof code). -/
def horizonCalculus : SoundRECalculus where
  check c _ := horizonCheck c.toInstance
  computable := horizonCheck_code_computable.comp Computable.fst
  sound _ _ h := horizonCheck_sound h

/-- `horizonCalculus` proves the coded 3-node chain. -/
theorem horizonCalculus_provable_chain3 : horizonCalculus.Provable chain3Code :=
  ⟨0, by
    show horizonCheck chain3Code.toInstance = true
    rw [chain3Code_toInstance]
    exact horizonCheck_chain3⟩

end TCHorizonComputable
end Causality
