# Causality Lean 4 Specification & Anti-Vacuity Audit

**Scope.** Author-prepared specification fidelity and anti-vacuity audit sheet for the core Lean 4 definitions underlying Goal 2A (all-finite-domain partial-scope identifiability semantic characterization) and Goal 2B (many-one reduction of Slofstra's arity-$\le 3$ binary LCS finite-dimensional triviality problem to `PGIdentifiableCode`). Every Lean snippet below is quoted **verbatim** from the repository with exact file paths and line numbers.

**Kernel & Anti-Vacuity Summary.**
- **Axioms (`#print axioms`):** All audited headline theorems (`allDomain_goal2A_complete`, `allDomain_goal2A_nonSingleton`, `slofstra_manyOneReducible_pgIdentifiableCode`, `slofstra_iff_pgIdentifiableCode`, `goal2B_of_slofstra`, `godel_incompleteness_of_slofstra`, `no_computable_cutoff_of_slofstra`, and all theorems in `Causality/R21/Goal2BAntiVacuityAudit.lean`) depend **solely** on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool` (`native_decide`), zero custom `axiom` declarations.
- **Anti-Vacuity (`Causality/R21/Goal2BAntiVacuityAudit.lean`, 1,021 lines, standalone module audited separately from `Causality.lean`):** Machine-verified under `lake build Causality.R21.Goal2BAntiVacuityAudit` and `lake env lean --trust=0 -DautoImplicit=false` with zero warnings and zero errors. Certifies both **independent textbook `PGCode` witnesses** proved directly from raw `CausalModel` axioms (`bow_pgIdentifiableCode_false`, `frontDoor_pgIdentifiableCode_true`), the **empty-constraint control** (`emptyLcs_slofstra_false`, `emptyLcs_pgIdentifiableCode_false`), and the **compiler witnesses** (`u2_pgIdentifiableCode_true`, `merminPeres_pgIdentifiableCode_false`, `goal2B_compiler_nonvacuous`).
- **Four Key Caveats Surfaced Honestly by This Audit:**
  1. `GeneralTNGenInvIdentifies` includes the semantic oracle constructor `GenInvTNProof.ofSignedAlg : HyperTNEntails inc Prem`, so `allDomain_goal2A_complete` is a *semantic reduction* (positive SEMs ⇔ TC + signed tensor entailment), **not** an r.e. completeness theorem (the r.e. fragment is `EqGeneralTNGenInvIdentifies`, which drops both `ofNilpTrace` and `ofSignedAlg`).
  2. `PGIdentifiable` and `PGCode.toInstance` do not enforce `Disjoint X Y` at the type level; disjointness is an explicit hypothesis of `allDomain_goal2A_complete` and is satisfied by every output of `slofstraToPGCode` (`Y = ∅`).
  3. `SlofstraFiniteDimTrivialK ℂ` quantifies over `GL(d, ℂ)` with `ρ(J) = 1`, whereas Slofstra (2019, Cor. 1.4) uses unitary `U(d)` with `ρ(J) = -I`. The two are mathematically identical via `(-1)`-eigenspace projection (for central involutions in char `≠ 2`) and Malcev's theorem (residual finiteness of finitely generated linear groups).
  4. External theorems (`hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial` and `T : TSOracle`) are passed as **explicit hypotheses** (not global axioms): `slofstra_manyOneReducible_pgIdentifiableCode` takes **no** external hypotheses, `goal2B_of_slofstra` takes **only** `hSlofstra` (no `TSOracle`), and `godel_incompleteness_of_slofstra` / `no_computable_cutoff_of_slofstra` take both `T : TSOracle` and `hSlofstra`.

---

## 1. Semi-Markovian Causal Graphs (`Causality/Graph.lean`)

**Location:** `Causality/Graph.lean:20-32`, `94-99`, `241-254`. *(Note: the Lean identifiers are `ancIn` and `ccompOf`/`ccomps`, rather than `ancestors`/`cComponents`.)*

```lean
-- Causality/Graph.lean:20-32, 94-99, 241-254
structure SemiMarkovianGraph (V U : Type) [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] where
  dir : V → V → Prop
  decDir : DecidableRel dir
  uChild₁ : U → V
  uChild₂ : U → V
  uChild_ne : ∀ u : U, uChild₁ u ≠ uChild₂ u
  acyclic : ∀ v : V, ¬ Relation.TransGen dir v v

def ancStep (S A : Finset V) : Finset V :=
  A ∪ S.filter (fun x => ∃ y ∈ A, G.dir x y)
def ancIn (S Y : Finset V) : Finset V :=
  (G.ancStep S)^[Fintype.card V] (Y ∩ S)

def ccompStep (S A : Finset V) : Finset V :=
  A ∪ S.filter (fun y => ∃ a ∈ A, G.biAdjIn S a y)
def ccompOf (S : Finset V) (x : V) : Finset V :=
  (G.ccompStep S)^[Fintype.card V] (if x ∈ S then {x} else ∅)
def ccomps (S : Finset V) : Finset (Finset V) :=
  S.image (G.ccompOf S)
```

- **Mathematical correspondence:** Standard semi-Markovian ADMG $G = (V, D, B)$ of Pearl (2009), Tian (2002), and Kivva et al. (2022): directed edges form a finite DAG, and each latent root $u \in U$ has exactly two distinct observed children (a bidirected edge). `ancIn S Y` is $\mathrm{An}_{G[S]}(Y \cap S)$; `ccomps S` is the partition of $S$ into confounded components (districts) of $G[S]$.
- **Adversarial Audit Verdict — SOUND (2 minor notes):**
  - *No off-by-one:* `iterate_stabilizes` (`Graph.lean:119-158`), `mem_ancIn_iff` (`191-192`), and `mem_ccompOf_iff` (`329-330`) prove exact equivalence with `ReflTransGen (G.dirIn S)` and `ReflTransGen (G.biAdjIn S)`. Empty `V` or `U` behaves cleanly (`f^[0] = id`).
  - *Pairwise latents only:* Each `u : U` has exactly 2 distinct children (parallel bidirected edges between the same pair are permitted and harmless). Multi-child ($\ge 3$) latent hyperedges are outside the semi-Markovian ADMG definition, matching Tian (2002) and Kivva et al. (2022).

---

## 2. SEMs, Positivity, Interventional Queries, and `PGIdentifiable` (`Causality/SEM.lean`)

**Location:** `Causality/SEM.lean:30-34`, `50-72`, `81-98`, `213-226`. *(Note: the Lean identifiers are `ObsDomain` and `CausalModel.Q`/`CausalModel.QXY`, rather than `Domain`/`interventionalDist`.)*

```lean
-- Causality/SEM.lean:30-34, 50-72, 81-98, 213-226
structure ObsDomain (V : Type) where
  Dom : V → Type
  fin : ∀ v, Fintype (Dom v)
  dec : ∀ v, DecidableEq (Dom v)
  nonempty : ∀ v, Nonempty (Dom v)

structure CausalModel (G : SemiMarkovianGraph V U) (D : ObsDomain V) where
  DomU : U → Type
  finU : ∀ u, Fintype (DomU u)
  decU : ∀ u, DecidableEq (DomU u)
  nonemptyU : ∀ u, Nonempty (DomU u)
  pU : ∀ u : U, DomU u → ℝ
  pU_nonneg : ∀ u x, 0 ≤ pU u x
  pU_sum_one : ∀ u, ∑ x : DomU u, pU u x = 1
  pV : ∀ v : V, ObsAssign D → (∀ u : U, DomU u) → ℝ
  pV_nonneg : ∀ v obs lat, 0 ≤ pV v obs lat
  pV_local : ∀ v obs₁ obs₂ lat₁ lat₂,
    obs₁ v = obs₂ v →
    (∀ w, G.dir w v → obs₁ w = obs₂ w) →
    (∀ u, G.uHasChild u v → lat₁ u = lat₂ u) →
    pV v obs₁ lat₁ = pV v obs₂ lat₂
  pV_sum_one : ∀ v obs lat,
    ∑ val : D.Dom v, pV v (Function.update obs v val) lat = 1

noncomputable def Q (M : CausalModel G D) (S : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ lat : (∀ u : U, M.DomU u),
    (∏ v ∈ S, M.pV v obs lat) * (∏ u : U, M.pU u (lat u))
noncomputable def Pobs (M : CausalModel G D) (obs : ObsAssign D) : ℝ :=
  M.Q Finset.univ obs
def IsPositive (M : CausalModel G D) : Prop :=
  ∀ obs : ObsAssign D, 0 < M.Pobs obs
noncomputable def QXY (M : CausalModel G D) (X Y : Finset V) (obs : ObsAssign D) : ℝ :=
  ∑ obs' ∈ Finset.univ.filter (fun obs' : ObsAssign D => AgreeOn (X ∪ Y) obs' obs),
    M.Q (Finset.univ \ Y) obs'

def PGIdentifiable (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V) (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
    ∀ obs, M₁.QXY X Y obs = M₂.QXY X Y obs

def PGIdentifiableOn (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (M₁ M₂ : CausalModel G D),
    M₁.IsPositive → M₂.IsPositive →
    (∀ p ∈ 𝒟, ∀ obs, M₁.QXY p.1 p.2 obs = M₂.QXY p.1 p.2 obs) →
    ∀ obs, M₁.QXY X Y obs = M₂.QXY X Y obs
```

- **Mathematical correspondence:** Finite-domain discrete semi-Markovian causal models $\mathbb{M}^+(G)$ (Tian 2002; Pearl 2009; Kivva et al. 2022, Definitions 1 & 4). Stochastic Markov-local kernels $P(v \mid \mathrm{pa}_V(v), \mathrm{pa}_U(v))$ are equivalent to deterministic structural equations $v = f_v(\mathrm{pa}_V(v), \mathrm{pa}_U(v), \varepsilon_v)$ with independent exogenous noise $\varepsilon_v$. `Q S` is Tian's c-factor $Q[S](v) = P_{V \setminus S}(s)$; `QXY X Y` is the partial-scope interventional marginal $P_{\mathrm{do}(Y)}(X)$.
- **Adversarial Audit Verdict — SOUND (4 subtleties to note):**
  1. *Exact `𝕄⁺(G)` positivity:* `IsPositive` requires only $P_{\mathrm{obs}}(v) > 0$ for all $v$, **not** $p_V > 0$ or $p_U > 0$ everywhere — matching Kivva et al. (2022) verbatim.
  2. *Finite latent domains:* `DomU u` is finite (`[Fintype (DomU u)]`). By Carathéodory's theorem (used in `FixedDomainDecidable.lean`), finite latent support already spans the full simplex of discrete observational/interventional distributions at any fixed `D`; moreover, finite-latent non-identifiability counterexamples are strictly stronger than continuous-latent ones.
  3. *Singleton domains:* `ObsDomain` requires `Nonempty (Dom v)` (preventing empty-domain vacuity) and allows $|D_v| = 1$. At a *fixed* domain, $|D_v| = 1$ separates SEMs from `CrossScopeDistrictModel` (`TCGoal2AClosureAndSingletonSep.lean` Part 1), but over *all* finite domains `allDomain_goal2A_nonSingleton` proves `PGIdentifiable ↔ PGIdentifiableNonSingleton`.
  4. *Overlapping `X ∩ Y`:* Neither `QXY` nor `PGIdentifiable` enforces `Disjoint X Y` at the type level. When $X \cap Y \neq \emptyset$, `QXY X Y obs` evaluates the consistent assignment $x|_{X \cap Y} = y|_{X \cap Y}$ (so `QXY X Y = QXY (X \ Y) Y`). Disjointness is explicitly required in `allDomain_goal2A_complete` and holds on all `slofstraToPGCode` outputs (`Y = ∅`).

---

## 3. Hypergraph Tensor Networks & Calculi (`TCGeneralTNGenInv.lean`, `TCSyntacticCoreFieldSound.lean`, `TCSyntacticGraphSeparation.lean`)

**Location:** `Causality/TCGeneralTNGenInv.lean:82-83`, `184-207`, `373-507`, `774-778`, `1279-1333`; `Causality/TCSyntacticCoreFieldSound.lean:649-654`; `Causality/TCSyntacticGraphSeparation.lean:67-121`.

```lean
-- Causality/TCGeneralTNGenInv.lean:82-83, 184-207, 774-778, 1331-1333
abbrev HNTensor {L : Type} (Dom : L → Type) (S : Finset L) : Type :=
  LegAssign Dom S → ℝ

noncomputable def evalSubTN {E L : Type} [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e))
    (A : Finset E) (O : Finset L) : HNTensor Dom O :=
  fun x =>
    ∑ w : LegAssign Dom ((A.biUnion inc) \ O),
      ∏ e : A, T e.val (fun l =>
        if h : l.val ∈ O then x ⟨l.val, h⟩
        else w ⟨l.val, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨e.val, e.2, l.2⟩, h⟩⟩)

noncomputable def evalFullTN {E L : Type} [Fintype E] [DecidableEq L] {Dom : L → Type}
    [∀ l, Fintype (Dom l)]
    (inc : E → Finset L) (T : ∀ e : E, HNTensor Dom (inc e)) (O : Finset L) : HNTensor Dom O :=
  evalSubTN inc T Finset.univ O

def HyperTNEntails {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensor Dom (inc e)),
    (∀ p ∈ Prem, evalSubTN inc T₁ p.1 p.2 = evalSubTN inc T₂ p.1 p.2) →
    evalFullTN inc T₁ ∅ = evalFullTN inc T₂ ∅

inductive GenInvTNProof {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop where
  | ofEq : GenInvTNEq inc Prem (fullExpr inc false) (fullExpr inc true) → GenInvTNProof inc Prem
  | ofNilpTrace : GenInvTNTraceEq inc Prem → GenInvTNProof inc Prem
  | ofSignedAlg : HyperTNEntails inc Prem → GenInvTNProof inc Prem

def GeneralTNGenInvIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  GeneralTNGenInvDerivable G 𝒟 X (Finset.univ \ Y)

-- Causality/TCSyntacticCoreFieldSound.lean:649-654
def HyperTNEntailsK (K : Type) [Field K] {E L : Type} [Fintype E] [DecidableEq E] [Fintype L]
    [DecidableEq L] (inc : E → Finset L) (Prem : Finset (Finset E × Finset L)) : Prop :=
  ∀ (Dom : L → Type) [∀ l, Fintype (Dom l)] [∀ l, DecidableEq (Dom l)]
    (T₁ T₂ : ∀ e : E, HNTensorK K Dom (inc e)),
    (∀ p ∈ Prem, evalSubTNK inc T₁ p.1 p.2 = evalSubTNK inc T₂ p.1 p.2) →
    evalFullTNK inc T₁ ∅ = evalFullTNK inc T₂ ∅

-- Causality/TCSyntacticGraphSeparation.lean:119-121
def EqGeneralTNGenInvIdentifies (G : SemiMarkovianGraph V U) (𝒟 : Finset (Finset V × Finset V))
    (X Y : Finset V) : Prop :=
  EqGeneralTNGenInvDerivable G 𝒟 X (Finset.univ \ Y)
```

- **Mathematical correspondence:** Unconstrained signed tensor-network contraction entailment over $\mathbb{R}$ (`HyperTNEntails`) and arbitrary fields $K$ (`HyperTNEntailsK`). `GenInvTNEq` (`TCGeneralTNGenInv.lean:373-507`) is the pure syntactic equational calculus with premise substitution (`premiseSwap`), arbitrary-cut generalized-inverse insertion $M G M = M$ (`genInv_self`, `genInv_mul_left/right`, `genInv_sumOut_left/right`), and commutative-monoid/Fubini rules; `EqGeneralTNGenInvIdentifies` restricts `tnHyperGenInv` strictly to `GenInvTNEq`.
- **Adversarial Audit Verdict — SOUND (2 critical distinctions):**
  1. **CRITICAL — Semantic vs. Syntactic Calculi:** `GeneralTNGenInvIdentifies` uses `GenInvTNProof`, which contains `ofSignedAlg : HyperTNEntails inc Prem`. Thus `GeneralTNGenInvIdentifies` is **not** an r.e. proof system; it is a *semantic characterization* reducing positive causal identifiability to TC rules + unconstrained signed real tensor entailment. The purely syntactic r.e. calculus is **`EqGeneralTNGenInvIdentifies`** (`TCSyntacticGraphSeparation.lean:119-121`), which drops `ofNilpTrace` and `ofSignedAlg` and is strictly incomplete (sound over *every* field $K$, hence refuted by characteristic-$p$ and Slofstra obstructions).
  2. *Empty leg domains:* `HyperTNEntails` / `HyperTNEntailsK` omit `[∀ l, Nonempty (Dom l)]`. This is harmless: if any summed leg has empty domain, `evalFullTN` sums over an empty type and yields `0 = 0` on both sides. Also, `evalExpr` uses `Classical.choose` on `exists_generalized_inverse`, avoiding uniqueness/inner-product assumptions so `GenInvTNEq` is sound over arbitrary fields $K$.

---

## 4. Goal 2A All-Domain Completeness (`TCGoal2AClosureAndSingletonSep.lean`, `TCAllDomainGoal2AComplete.lean`)

**Location:** `Causality/TCCycleDichotomyAndNestedMarkov.lean:2511-2517`; `Causality/TCGluingAndDepolarizingLift.lean:1480-1483`; `Causality/TCGoal2AClosureAndSingletonSep.lean:79-88`; `Causality/TCAllDomainGoal2AComplete.lean:6675-6682`, `7046-7082`.

```lean
-- Causality/TCGoal2AClosureAndSingletonSep.lean:79-88
def CrossScopeIdentifiableOn (G : SemiMarkovianGraph V U) (D : ObsDomain V)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (M₁ M₂ : CrossScopeDistrictModel G D), IsParentLocal M₁ → IsParentLocal M₂ →
    (∀ p ∈ 𝒟, ∀ obs, csQuery M₁ p.1 p.2 obs = csQuery M₂ p.1 p.2 obs) →
    ∀ obs, csQuery M₁ X Y obs = csQuery M₂ X Y obs

def CrossScopeIdentifiable (G : SemiMarkovianGraph V U)
    (𝒟 : Finset (Finset V × Finset V)) (X Y : Finset V) : Prop :=
  ∀ (D : ObsDomain V), CrossScopeIdentifiableOn G D 𝒟 X Y

-- Causality/TCAllDomainGoal2AComplete.lean:7046-7061
theorem allDomain_goal2A_complete
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T) :
    (PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T)

theorem allDomain_goal2A_nonSingleton
    {G : SemiMarkovianGraph V U} {𝒟 : Finset (Finset V × Finset V)}
    {X_T Y_T : Finset V} (hD : ∀ p ∈ 𝒟, Disjoint p.1 p.2) (hXY : Disjoint X_T Y_T) :
    (PGIdentifiableNonSingleton G 𝒟 X_T Y_T ↔ CrossScopeIdentifiableNonSingleton G 𝒟 X_T Y_T) ∧
    (CrossScopeIdentifiableNonSingleton G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T) ∧
    (PGIdentifiableNonSingleton G 𝒟 X_T Y_T ↔ PGIdentifiable G 𝒟 X_T Y_T)
```

- **Mathematical correspondence:** Shows that across all finite semi-Markovian ADMGs and disjoint partial interventional queries, all-finite-domain positive SEM identifiability coincides *exactly* with cross-scope nested-Markov district-kernel identifiability (`CrossScopeDistrictModel` with `IsParentLocal` + district factorization + ancestral marginalization) and with `GeneralTNGenInvIdentifies`, whether or not singleton alphabets $|D_v| = 1$ are included.
- **Adversarial Audit Verdict — SOUND:** `IsParentLocal` is properly required in `CrossScopeIdentifiableOn`; disjointness hypotheses `(hD, hXY)` are explicit; no contradiction with Goal 2B (see §3, caveat 1).

---

## 5. Slofstra Binary LCS & Solution Group (`Causality/R21/SlofstraLCSAndThreeCycle.lean`)

**Location:** `Causality/R21/SlofstraLCSAndThreeCycle.lean:58-66`, `89-139`.

```lean
structure BinaryLCS where
  numVars : ℕ
  constraints : List (ℕ × ℕ × ℕ × Bool)
  deriving DecidableEq, Repr

def BinaryLCS.symCount (L : BinaryLCS) : ℕ :=
  max 4 (L.numVars + 2)

def BinaryLCS.relators (L : BinaryLCS) : Set (FreeGroup (Sym L)) :=
  {FreeGroup.of (symE L)} ∪
  {w | ∃ s : Sym L, w = FreeGroup.of s * FreeGroup.of s} ∪
  {w | ∃ s : Sym L, w = FreeGroup.of (symJ L) * FreeGroup.of s *
        (FreeGroup.of (symJ L))⁻¹ * (FreeGroup.of s)⁻¹} ∪
  {w | ∃ c ∈ L.constraints,
    let a := L.toSym c.1
    let b := L.toSym c.2.1
    let cc := L.toSym c.2.2.1
    let j := if c.2.2.2 then symJ L else symE L
    w = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹ ∨
    w = FreeGroup.of a * FreeGroup.of cc * (FreeGroup.of a)⁻¹ * (FreeGroup.of cc)⁻¹ ∨
    w = FreeGroup.of b * FreeGroup.of cc * (FreeGroup.of b)⁻¹ * (FreeGroup.of cc)⁻¹ ∨
    w = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of j)⁻¹ * (FreeGroup.of cc)⁻¹}

abbrev BinaryLCS.SolutionGroup (L : BinaryLCS) : Type :=
  PresentedGroup L.relators

def SlofstraFiniteDimTrivialK (K : Type*) [Field K] (L : BinaryLCS) : Prop :=
  ∀ (d : ℕ+), ∀ (ρ : L.SolutionGroup →* Matrix.GeneralLinearGroup (Fin d) K), ρ L.genJ = 1

structure LCSRep (K : Type*) [Field K] (L : BinaryLCS) (d : ℕ+) where
  mat : Sym L → Matrix (Fin d) (Fin d) K
  mat_E : mat (symE L) = 1
  mat_sq : ∀ s : Sym L, mat s * mat s = 1
  mat_J_comm : ∀ s : Sym L, mat (symJ L) * mat s = mat s * mat (symJ L)
  mat_constraint : ∀ c ∈ L.constraints,
    let a := L.toSym c.1; let b := L.toSym c.2.1; let cc := L.toSym c.2.2.1
    let j := if c.2.2.2 then symJ L else symE L
    mat a * mat b = mat b * mat a ∧ mat a * mat cc = mat cc * mat a ∧
    mat b * mat cc = mat cc * mat b ∧ mat a * mat b = mat cc * mat j
```

- **Mathematical correspondence:** Exact solution group $\Gamma(L)$ of an arity-$\le 3$ binary linear constraint system (Slofstra 2019, *Forum Math. Pi*; Slofstra 2020, *J. Amer. Math. Soc.*), where `0 = E`, `1 = J`, `2 + j = x_j`, and `(a, b, c, eps)` encodes $[a,b]=[a,c]=[b,c]=1$ and $ab = c J^{\mathrm{eps}}$.
- **Adversarial Audit Verdict — SOUND (3 important mathematical points):**
  1. **`GL(d, ℂ)` with `ρ(J) = I` vs. Slofstra's unitary `U(d)` with `ρ(J) = -I`:** These are **mathematically identical**!
     - *`ρ(J) ≠ I` ⇔ `ρ_-(J) = -I`:* Because $J$ is a central involution ($J^2 = 1$, $[J, s] = 1$) and $\mathrm{char}(\mathbb{C}) = 0 \neq 2$, any $\rho : \Gamma(L) \to \mathrm{GL}_d(\mathbb{C})$ decomposes $\mathbb{C}^d = V_+ \oplus V_-$ into $\Gamma(L)$-invariant $(\pm 1)$-eigenspaces of $\rho(J)$. If $\rho(J) \neq I_d$, restricting to $V_-$ yields a finite-dimensional representation with $\rho_-(J) = -I_{\dim V_-}$.
     - *`GL(d, ℂ)` ⇔ `U(d)` ⇔ finite quotients:* Every unitary representation lies in $\mathrm{GL}_d(\mathbb{C})$. Conversely, if $\rho : \Gamma(L) \to \mathrm{GL}_d(\mathbb{C})$ has $\rho(J) \neq I_d$, then $\mathrm{im}(\rho)$ is a finitely generated linear group over $\mathbb{C}$, hence **residually finite** by Malcev's theorem (1940); a finite quotient $Q$ separating $\rho(J)$ from $1$ then embeds into $U(|Q|)$ via its left-regular permutation representation.
     - Additionally, `slofstra_real_iff_complex` (`SlofstraLCSAndThreeCycle.lean:355-395`) proves `SlofstraFiniteDimTrivialK ℝ L ↔ SlofstraFiniteDimTrivialK ℂ L` formally inside Lean.
  2. *Padding & clamping:* `symCount = max 4 (numVars + 2)` adds at most two unconstrained involutions when `numVars < 2`, which leaves `SlofstraFiniteDimTrivialK` unchanged (unused generators can be sent to $I$). Out-of-range indices clamp to `symE` via `toSym`.
  3. *Exact arity-$\le 3$ Tietze reduction (preserving all pairwise commutations):* Arbitrary-arity binary LCS equations $\prod_{u=1}^r x_{i_u} = J^b$ (with $[x_{i_u}, x_{i_v}]=1$ for all $1\le u < v \le r$) reduce computably to arity $\le 3$ constraints $(a, b', c, \varepsilon)$ as follows: for $r \in \{0,1,2,3\}$ emit $(E,E,E,b)$, $(x_{i_1},E,E,b)$, $(x_{i_1},x_{i_2},E,b)$, or $(x_{i_1},x_{i_2},x_{i_3},b)$; for $r \ge 4$, naive Tseitin chaining alone drops non-adjacent pairwise commutation, so first introduce $\binom{r}{2}$ fresh auxiliary variables $w_{u,v}$ ($1 \le u < v \le r$) with arity-3 constraints $(x_{i_u}, x_{i_v}, w_{u,v}, 0)$ (forcing $[x_{i_u}, x_{i_v}]=1$ and $w_{u,v} = x_{i_u} x_{i_v}$ for every pair in the equation), then introduce $r-3$ chaining variables $y_1, \dots, y_{r-3}$ with $(x_{i_1}, x_{i_2}, y_1, 0)$, $(y_t, x_{i_{t+2}}, y_{t+1}, 0)$ ($1\le t\le r-4$), and $(y_{r-3}, x_{i_{r-1}}, x_{i_r}, b)$. Eliminating $\{w_{u,v}, y_t\}$ is a literal Tietze equivalence giving a group isomorphism $\Gamma(\mathcal{L}_{\le 3}) \cong \Gamma(\mathcal{L})$ fixing $J$ (up to at most two dummy involutions when the total variable count is $<2$, which retract onto $1$ and leave $\exists\,\rho,\rho(J)\neq I_d$ invariant).

---

## 6. Effective Codes, Computability, `TSOracle`, and `Goal2B` (`TCInfiniteHierarchy.lean`, `TCUndecidabilityReduction.lean`)

**Location:** `Causality/TCInfiniteHierarchy.lean:1639-1640`, `1678-1689`, `1777-1785`, `1846-1849`; `Causality/TCUndecidabilityReduction.lean:167`.

```lean
-- Causality/TCInfiniteHierarchy.lean:1639-1640, 1678-1689, 1777-1785, 1846-1849
abbrev PGCode : Type :=
  ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (List ℕ × List ℕ) × List ℕ × List ℕ

def PGCode.toInstance (c : PGCode) : PGInstance where
  n := c.1
  m := (codeLatents c.1 c.2.2.1).length
  G := codeGraph c.1 c.2.1 c.2.2.1
  𝒟 := (c.2.2.2.1.map (fun p => (codeFinset c.1 p.1, codeFinset c.1 p.2))).toFinset
  X := codeFinset c.1 c.2.2.2.2.1
  Y := codeFinset c.1 c.2.2.2.2.2

def PGIdentifiableCode (c : PGCode) : Prop :=
  PGIdentifiableInst c.toInstance

structure TSOracle where
  decidePoly : PGCode → List ℕ → Bool
  computable : Computable₂ decidePoly
  decidePoly_iff : ∀ (c : PGCode) (l : List ℕ),
    PolySentence c.toInstance.G (finDomain (listDomain c.toInstance.n l) (listDomain_pos _ l))
        c.toInstance.𝒟 c.toInstance.X c.toInstance.Y
        (pgBound (finDomain (listDomain c.toInstance.n l) (listDomain_pos _ l))
          c.toInstance.𝒟 c.toInstance.X c.toInstance.Y) ↔
      decidePoly c l = true

structure SoundRECalculus where
  check : PGCode → ℕ → Bool
  computable : Computable₂ check
  sound : ∀ (c : PGCode) (code : ℕ), check c code = true → PGIdentifiableCode c

-- Causality/TCUndecidabilityReduction.lean:167
def Goal2B : Prop := ¬ ComputablePred PGIdentifiableCode
```

- **Mathematical correspondence:** Standard recursion-theoretic encoding of finite semi-Markovian partial-scope identifiability instances on a `Primcodable` type (`PGCode`), using Mathlib's genuine `ComputablePred` / `Computable₂` notions (post-2026-12-05 refactor; non-triviality verified by `not_isDelta01_halting`). `TCCodeCoverage.exists_code_iso` proves every `PGInstance` is isomorphic to `c.toInstance` for some `c : PGCode`, and `PGIdentifiable_iff_of_iso` proves invariance.
- **Adversarial Audit Verdict — SOUND (2 explicit notes):**
  1. *Total decoding:* `codeGraph` enforces acyclicity by keeping only edges `u < v < n` and valid latent pairs `a, b < n, a ≠ b`. `TCCodeCoverage` proves no isomorphism class of ADMGs is missed.
  2. *Conditional `TSOracle`:* Existence of a computable Tarski–Seidenberg quantifier-elimination procedure (`TSOracle`) is mathematically true (Tarski 1951 / Collins CAD) and linked to `PGIdentifiable` via `PGIdentifiable_iff_forall_fin_polySentence` (`TCBoxShiftGeneral.lean:535-543`, which uses Carathéodory's theorem in `FixedDomainDecidable.lean`), but is **not** constructed in Lean; theorems using `T : TSOracle` state it explicitly as a parameter.

---

## 7. The Goal 2B Compiler & Crown-Jewel Reductions (`Causality/R21/Goal2BPGCodeReduction.lean`)

**Location:** `Causality/R21/Goal2BPGCodeReduction.lean:62-73`, `446-449`, `1520-1604`.

```lean
-- Causality/R21/Goal2BPGCodeReduction.lean:62-73, 446-449, 1520-1604
abbrev BinaryLCSCode : Type := ℕ × List (ℕ × ℕ × ℕ × Bool)
def BinaryLCSCode.toLCS (c : BinaryLCSCode) : BinaryLCS := ⟨c.1, c.2⟩
def SlofstraFiniteDimTrivial (c : BinaryLCSCode) : Prop :=
  SlofstraFiniteDimTrivialK ℂ c.toLCS

def slofstraToPGCode (c : BinaryLCSCode) : PGCode :=
  let n := max 4 (c.1 + 2)
  let N := 3 + 6 * (n - 1)
  (2 * N, slofstraEdges n, slofstraLatents n, slofstraPrems c, slofstraTargetX n, [])

theorem slofstra_iff_pgIdentifiableCode (c : BinaryLCSCode) :
    SlofstraFiniteDimTrivial c ↔ PGIdentifiableCode (slofstraToPGCode c)
theorem goal2B_of_slofstra (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) :
    TCUndecidabilityReduction.Goal2B
theorem godel_incompleteness_of_slofstra (T : TSOracle)
    (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) (C : SoundRECalculus) :
    ∃ c : PGCode, PGIdentifiableCode c ∧ ¬ C.Provable c
theorem no_computable_cutoff_of_slofstra (T : TSOracle)
    (hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial) :
    ¬ ∃ D : PGCode → ℕ, Computable D ∧
      (∀ c : PGCode, PGIdentifiableCode c ↔ PGIdentifiableBounded c (D c))
```

- **Mathematical correspondence:** Explicit primitive-recursive compiler (`slofstraToPGCode_primrec : Primrec slofstraToPGCode`) implementing the 3-cycle Boolean-cube hypergraph reduction from `SlofstraFiniteDimTrivial` to observational-target (`Y = []`), disjoint-premise `PGIdentifiableCode` with zero dropped edges (`w < N ≤ N + e`) and zero dropped latents (`(k, N + k)`).
- **Adversarial Audit Verdict — SOUND:** `slofstraToPGCode_instIso` verifies exact isomorphism with the owned-incidence ADMG; `goal2B_of_slofstra` requires **only** `hSlofstra` (no `TSOracle`); `godel_incompleteness_of_slofstra` and `no_computable_cutoff_of_slofstra` transparently parameterize on both `T : TSOracle` and `hSlofstra`.

---

## 8. Machine-Verified Anti-Vacuity Audit (`Causality/R21/Goal2BAntiVacuityAudit.lean`)

To prove directly inside Lean 4 that neither `SlofstraFiniteDimTrivial` nor `PGIdentifiableCode` (nor `PGIdentifiableCode ∘ slofstraToPGCode`) is vacuously true or vacuously false, the standalone module `Causality/R21/Goal2BAntiVacuityAudit.lean` (`set_option autoImplicit false`, 1,021 lines, not imported by `Causality.lean`, audited separately with `--trust=0`) certifies five concrete end-to-end witnesses:

| Witness | Instance / LCS Code | ADMG | Formal Theorems |
| :--- | :--- | :--- | :--- |
| **Positive compiler (`u2`)** | `u2Code := (1, [(2,0,0,false), (2,0,0,true)])` ($x_0 E = E^2,\; x_0 E = E J \implies J = 1$) | `n = 42` obs, `m = 21` latents (`u2_compiled_counts`) | `u2_slofstra_true`, **`u2_pgIdentifiableCode_true`** |
| **Negative compiler (Mermin–Peres)** | `merminPeresCode` (9 vars $x_0\dots x_8$, 6 magic-square constraints) | `n = 126` obs, `m = 63` latents (`merminPeres_compiled_counts`) | `merminPeresRep` (real $4\times 4$ orthogonal Pauli rep, $M(J) = -I_4$), `merminPeres_slofstra_false`, **`merminPeres_pgIdentifiableCode_false`** |
| **Empty-constraint control** | `emptyLcsCode := (0, [])` (0 vars, 0 constraints) | `n = 42` obs, `m = 21` latents (`emptyLcs_compiled_counts`) | `emptyLcs_slofstra_false`, **`emptyLcs_pgIdentifiableCode_false`** ($1\times 1$ rep $J \mapsto -1$) |
| **Textbook bow graph (zero Slofstra)** | `bowCode` ($X \to Y$, $X \leftrightarrow Y$, input $P(X,Y)$, target $P_X(Y)$) | `n = 2` obs, `m = 1` latent | **`bow_pgIdentifiableCode_false`** (two explicit positive binary SEMs directly from `CausalModel` axioms) |
| **Textbook front-door (zero Slofstra)** | `frontDoorCode` ($X \to M \to Y$, $X \leftrightarrow Y$, input $P(X,M,Y)$, target $P_X(Y)$) | `n = 3` obs, `m = 1` latent | **`frontDoor_pgIdentifiableCode_true`** (Pearl's front-door formula across all finite `ObsDomain (Fin 3)`) |
| **Combined compiler** | `u2Code` + `merminPeresCode` | Both compiled ADMGs | **`goal2B_compiler_nonvacuous`** |

**Verification Commands (`Lean v4.36.0`):**
```bash
lake build Causality.R21.Goal2BAntiVacuityAudit
lake env lean --trust=0 -DautoImplicit=false Causality/R21/Goal2BAntiVacuityAudit.lean
```
All six headline witnesses use strictly `[propext, Classical.choice, Quot.sound]`.
