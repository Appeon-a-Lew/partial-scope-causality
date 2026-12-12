# Partial-Scope Causal Identifiability & Tensor-Network Entailment (Lean 4)

Formalized in **Lean 4 (`v4.36.0`) + Mathlib** by **Ismail Safa Toy** (Technical University of Munich).

- **Website & Technical Essay:** [ismailsafatoy.com](https://ismailsafatoy.com) · [Interactive ADMG Mini-Lab](https://ismailsafatoy.com/interests.html)
- **Companion Paper I (59 pp):** [PDF](papers/unified_paper_I_identifiability_and_completeness.pdf) · [Zenodo DOI 10.5281/zenodo.25108107](https://doi.org/10.5281/zenodo.25108107)
- **Companion Paper II (55 pp):** [PDF](papers/unified_paper_II_calculi_cutoffs_undecidability.pdf) · [Zenodo DOI 10.5281/zenodo.25108248](https://doi.org/10.5281/zenodo.25108248)
- **Verbatim Specification & External-Bridge Audit:** [DEFINITIONS_AUDIT.md](DEFINITIONS_AUDIT.md)

---

## Overview of Results

### Whole-Library Kernel Audit (`--trust=0 -DautoImplicit=false`)
- **155** top-level modules + **40** imported modular subfiles (`Causality/R17/`, `R18/`, `R19/`, `R21/`)
- **44,435** theorems, **16,424** definitions, and **1,580** audited headline theorems in `Causality.*`
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms** — strictly `[propext, Classical.choice, Quot.sound]`
- Standalone anti-vacuity module [`Causality/R21/Goal2BAntiVacuityAudit.lean`](Causality/R21/Goal2BAntiVacuityAudit.lean) (audited separately with `--trust=0`) certifies independent textbook `PGCode` witnesses (`bow_pgIdentifiableCode_false`, `frontDoor_pgIdentifiableCode_true`), an empty-constraint control (`emptyLcs_pgIdentifiableCode_false`), and compiler witnesses (`u2_pgIdentifiableCode_true`, `merminPeres_pgIdentifiableCode_false`).

### Headline Theorems
- **Classical `ID` / `GID` & Fixed-Domain Dichotomy (Paper I):**
  - First machine-checked completeness proofs of Huang–Valtorta's `ID` and Kivva et al.'s `GID` (catching and formalizing a 4-node counterexample to Appendix B Lemma 2 of Kivva et al. 2022, with an edge-deletion-free repair of Proposition 3).
  - Exact fixed-domain binary-vs.-ternary cardinality phase transition (`|W|=1 ∨ |T|≤2 ∨ |S|=1`), Carathéodory latent-alphabet bound, and complete graphical characterization + minimum-cost partial-scope input design for $c$-component targets $Q[S]$ via latent projection.
- **Goal 2A — Unconditional Semantic Tensor-Network Characterization (`Causality/TCAllDomainGoal2AComplete.lean`, Module `#133`):**
  For every finite semi-Markovian ADMG $G$ and every disjoint partial-scope query $(\mathcal{D}, X_T, Y_T)$:
  $$\mathsf{PGIdentifiable}(G, \mathcal{D}, X_T, Y_T) \;\Longleftrightarrow\; \mathsf{CrossScopeIdentifiable}(G, \mathcal{D}, X_T, Y_T) \;\Longleftrightarrow\; \mathsf{GeneralTNGenInvIdentifies}(G, \mathcal{D}, X_T, Y_T).$$
  *(Disclosure: `GeneralTNGenInvIdentifies` is a semantic characterization reducing strictly positive SEM identifiability to TC rules plus unconstrained signed real tensor-network entailment via `ofSignedAlg : HyperTNEntails → GenInvTNProof`. It is not an r.e. proof-system completeness theorem; the purely syntactic r.e. fragment is `EqGeneralTNGenInvIdentifies`. See [DEFINITIONS_AUDIT.md](DEFINITIONS_AUDIT.md).)*
- **Goal 2B — Machine-Checked Primitive-Recursive Reduction to `PGIdentifiableCode` (`Causality/TCGoal2BUndecidability.lean`, Module `#154`):**
  - **Unconditional Lean 4 core:** `slofstraToPGCode` is a primitive-recursive (`Primrec`) many-one reduction (`slofstra_manyOneReducible_pgIdentifiableCode`) from finite-dimensional triviality of arity-$\le 3$ binary linear constraint system (LCS) solution groups (`SlofstraFiniteDimTrivial`) into `PGIdentifiableCode` via a planar treewidth-2 3-cycle of leaf switches (`threeCycle_soundness` for arbitrary singular rectangular tensors over every field $K$; `threeCycle_completeness` over every char-0 field).
  - **Conditional Lean 4 theorems + paper-level literature bridges:** `goal2B_of_slofstra` (undecidability) takes the explicit hypothesis `hSlofstra : ¬ ComputablePred SlofstraFiniteDimTrivial` (bridged at the paper level to Slofstra 2019, Cor. 1.4 via Paper II Remark `rem:slofstra_bridge_params`); `godel_incompleteness_of_slofstra` and `no_computable_cutoff_of_slofstra` additionally take an explicit `T : TSOracle` parameter (classically inhabited by Tarski–Seidenberg quantifier elimination).
- **Fixed-Leg Calculi, Sharp Cutoffs, & Field Separations (Paper II):**
  - Sharp dimension cutoffs (for exact-boundary premises over $\mathbb{R}$ and $\mathbb{C}$) across `524,288` separate-hub $\Theta(2,2,2)$ (cutoff 2 over $\mathbb{R}$, 1 over $\mathbb{C}$), `4,294,967,296` ($2^{32}$) 4-arm $\Theta(2,2,2,2)$, unanchored $\Theta(3,2,2)$, and `32,768` subsets of 15 fixed crossing scopes on $C_3 \vee C_4$; plus `16,384`-menu $\le 4$-site connected exact-boundary field universality ($\mathbb{C} \Rightarrow$ every field) and all-field entailment for Disjoint-Union families on plain 5-arm $\Theta$.
  - Pure fixed-leg `GenInvTNEq` compilers, bounded ($\prod d_\ell \le 8$) Plemmons Boolean soundness (with $4\times 4$ and $5\times 5$ counterexamples beyond), universal one-sided invertible 3-arm $\Theta$ collapse, No-Width-3 Spectral Gap (matrix theorem over $\mathbb{C}$), Borromean $Q_8$ $1 \to 2$ jump (over $\mathbb{C}$ and $\mathbb{Q}(i)$) and mixed-$\Theta$ $2\to 4$ / $4\to 8$ transitions, and a characteristic-2 vs. characteristic-$\ne 2$ connected exact-boundary separator on a $\Theta$-graph (`Causality/TCOneSidedCollapseCharTwoAndNonFano.lean`, Module `#155`, extending $C_3$ winding-2 in Module `#136`).

---

## Repository Layout

- `Causality.lean`, `Causality/` — Complete 155-module Lean 4 + Mathlib library (`R17/`, `R18/`, `R19/`, `R21/` subfiles).
- `ProofAudit.lean` — Whole-library transitive axiom and required-theorem auditor.
- `Causality/R21/Goal2BAntiVacuityAudit.lean` — Standalone `--trust=0` anti-vacuity audit (`bow`, `frontDoor`, `emptyLcs`, `u2`, `merminPeres`).
- `DEFINITIONS_AUDIT.md` — Verbatim definition and external-bridge transparency sheet.
- `papers/` — Companion monographs and technical essay:
  - `unified_paper_I_identifiability_and_completeness.{tex,pdf}` — Companion Paper I (59 pp)
  - `unified_paper_II_calculi_cutoffs_undecidability.{tex,pdf}` — Companion Paper II (55 pp)
  - `blog_post.md` — Long-form intuitive walkthrough

---

## Building and Auditing in Lean 4

Requires Lean `v4.36.0` (managed automatically via `elan` and `lean-toolchain`):

```bash
lake exe cache get   # optional: download prebuilt Mathlib oleans
lake build Causality
lake env lean --trust=0 -DautoImplicit=false ProofAudit.lean
lake env lean --trust=0 -DautoImplicit=false Causality/R21/Goal2BAntiVacuityAudit.lean
```

Expected `ProofAudit.lean` output:
```text
PASS: 44435 theorems and 16424 definitions in Causality.* use only propext, Classical.choice, Quot.sound; all 1580 required theorems present
```
