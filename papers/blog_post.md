# When Graphs Aren't Enough: Partial-Scope Causal Inference, Tensor Networks, and Undecidability

*How a practical question about combining incomplete medical datasets turned into a tour through binary-vs.-ternary rank traps, Fourier coin flips, unconditional tensor-network completeness (Goal 2A), zero-subtraction matrix calculi, quantum magic squares, and a planar treewidth-2 proof of undecidability and Gödel incompleteness (Goal 2B)—machine-checked in 44,435 Lean 4 theorems.*

**Ismail Safa Toy** · Technical University of Munich · ~38 min read · 155 Lean 4 Modules · 44,435 Theorems · 0 Sorrys

---

## Preface: The One-Minute Story & Epistemic Honesty Ledger

For twenty years, causal inference has enjoyed a clean mathematical paradise. Hand an algorithm a causal diagram—arrows showing cause and effect, plus dashed arcs marking hidden confounders—and give it the full joint probability table of all observed variables. Thanks to the completeness theorems of Jin Tian, Ilya Shpitser, Judea Pearl, Yimin Huang, Marco Valtorta, Sanghack Lee, Juan Correa, Elias Bareinboim, and Yaroslav Kivva et al., deciding whether an interventional effect is uniquely determined is **purely graphical** and polynomial-time. You never need to know variable alphabet sizes or leave graph theory.

That paradise rests on one silent premise: **full scope**—every dataset must observe *every* non-intervened variable simultaneously. Real science rarely looks like that. One clinic records biomarker and treatment without survival; a second records treatment and survival without the biomarker; a randomized trial intervenes on the biomarker and records only survival. Stitching together such overlapping, incomplete datasets—**partial-scope causal identifiability**—shatters the classical graphical picture and reveals three dramatic surprises:

1. **Graphs fail on fixed domains:** On a tiny 3-node diagram, the same three partial studies uniquely identify a treatment effect when the treatment is *binary*, yet fail when it is *ternary*—driven by a five-line matrix-rank trap.
2. **Positivity vanishes over all finite domains (Goal 2A solved):** Asking for identifiability across all finite alphabet sizes dissolves every nonlinear probability inequality—positivity, sum-to-one, Cauchy–Schwarz, even Bell's inequality. Every all-domain causal query on every diagram reduces unconditionally to linear **tensor-network entailment**.
3. **Undecidability and Gödel incompleteness hit at treewidth 2 (Goal 2B solved):** Encoding quantum magic squares and William Slofstra's linear constraint systems inside a single planar triangle of leaf switches proves that *no* general algorithm, *no* computable domain-size cutoff, and *no* sound recursively enumerable proof system can ever decide or prove all partial-scope causal identifiability truths.

Assuming only undergraduate linear algebra and discrete probability, this essay builds every piece from scratch with diagrams and worked numbers. Every major claim carries an explicit verification tag:

> **Epistemic Honesty Ledger.** Every headline claim carries one of three explicit tags:
>
> - `[Lean]` — Machine-checked end-to-end in Lean 4 (`v4.36.0` + Mathlib) in our `Causality` library: **155 top-level modules** (+ 40 imported modular subfiles in `R17`–`R21`, plus standalone `Goal2BAntiVacuityAudit.lean`), **44,435 theorems**, **16,424 definitions**, **1,580 audited headline theorems**, **0 `sorry`s**, **0 `native_decide`**, audited under `--trust=0` with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) by `ProofAudit.lean`. **Goal 2A (Module #133) is proved unconditionally in Lean 4; Goal 2B (Module #154) proves the unconditional primitive-recursive reduction in Lean 4, yielding undecidability and Gödel incompleteness when combined with Slofstra's theorem (2019, Cor. 1.4) and Tarski–Seidenberg.**
> - `[Paper + Exact-Comp]` — Dimension-free mathematical proofs in the companion monographs backed by zero-floating-point exact computation (`int`, `Fraction`, `SymPy`, `Z3`, $\mathbb{F}_p$, OpenMP C++; `15/15` standalone verifiers across Rounds 20–21), not yet translated into Lean 4.
> - `[Open]` — Genuinely unresolved mathematical questions beyond Goal 2A and Goal 2B.

---

## 1. What Is Causal Identifiability—and What Breaks When Data Is Partial?

Imagine you are a medical statistician asking a concrete question: *If a public-health campaign shifts a risk factor $W$ (say, smoking habits), which alters tar deposits $T$ in the lungs, which in turn affects five-year survival $S$, what is the true causal effect of $W$ on $S$?*

Every statistics student knows why raw correlation fails: **confounding**. An unmeasured genetic or socioeconomic factor $U$ may influence both $W$ and $S$, mixing the true causal chain $W \to T \to S$ with a spurious back-door path through $U$.

Judea Pearl modeled such webs with **causal diagrams**—formally *semi-Markovian acyclic directed mixed graphs* (**ADMGs**):

- **Nodes** are observed variables ($W, T, S$), each taking values in a finite alphabet $D_v$ (e.g. $\{0, 1\}$ or $\{0, 1, 2\}$).
- **Solid directed arrows** ($W \to T$) represent direct causal mechanisms without directed cycles.
- **Dashed bidirected arcs** ($W \leftrightarrow S$) represent an unmeasured common cause $U$ ($W \leftarrow U \to S$). Nodes linked by dashed arcs form a confounded cluster called a **district** (or *c-component*).

A **structural causal model** (SEM) on $G$ assigns a distribution $P(u)$ to each hidden confounder and a conditional probability table $P(v \mid \text{parents})$ to each observed node. We work with **strictly positive** models $\mathcal{M}^+(G)$, where every table entry is strictly positive so all conditionals are well-defined. Intervening on $Y$—written $\mathrm{do}(Y = y)$—performs **graph surgery**: sever every arrow and dashed arc entering $Y$, clamp $Y = y$, and keep every other mechanism unchanged, yielding $P(X \mid \mathrm{do}(Y))$ (or $Q(X, Y)$).

Nonparametric causal identifiability asks a single uniqueness question:

> Given a causal diagram $G$ and available datasets $\mathcal{D}$, does every pair of strictly positive models $\mathcal{M}_1, \mathcal{M}_2 \in \mathcal{M}^+(G)$ agreeing on all datasets in $\mathcal{D}$ necessarily agree on $P(X \mid \mathrm{do}(Y))$?

If two valid worlds $\mathcal{M}_1, \mathcal{M}_2$ generate identical data in every study yet disagree on $P(X \mid \mathrm{do}(Y))$, no estimator—even with infinite samples—can separate them, so the target is **unidentifiable**. Otherwise, it is **identifiable**.

> *[Tufte SVG Diagram in HTML edition: Full-scope front-door causal diagram versus three partial-scope overlapping studies.]*
>
> **Figure 1.** Full-scope vs. partial-scope causal inference on the classic front-door diagram $W \to T \to S$ with hidden confounder $W \leftrightarrow S$. Observing the full three-way table $P(W, T, S)$ identifies $P(S \mid \mathrm{do}(W))$ by Pearl's front-door formula. Splitting the exact same variables across three pairwise registries—each marginalizing out one dashed node—erases the three-way interaction and breaks identifiability immediately.

In the classical full-scope world—both for a single observational study $P(V)$ (Huang–Valtorta and Shpitser–Pearl's `ID`) and for multiple full-scope randomized experiments $\{P(V \setminus Y_i \mid \mathrm{do}(Y_i))\}_{i=1}^m$ (Lee–Correa–Bareinboim and Kivva et al.'s `GID`)—every input observes *every* non-intervened variable. In **partial-scope causal identifiability** (also called *partial observability* by Lee and Bareinboim), each available study $i$ intervenes on a subset $N_i$ and measures only a disjoint subset $M_i$:

$$\mathcal{D} \;=\; \bigl\{\, P(M_i \mid \mathrm{do}(N_i)) \,\bigr\}_{i=1}^m, \qquad M_i \cap N_i = \emptyset,\;\; M_i \cup N_i \subseteq V.$$

Every variable lying outside $M_i \cup N_i$ is **marginalized out** (summed over) in study $i$. That tiny change splits identifiability into two distinct questions:

- **Fixed finite domains** (`PGIdentifiableOn`): Fix the alphabet size $|D_v|$ of every variable in advance (say, all binary, or all ternary). Is $P(X \mid \mathrm{do}(Y))$ uniquely determined on those fixed alphabets?
- **All finite domains** (`PGIdentifiable`): Is $P(X \mid \mathrm{do}(Y))$ uniquely determined across *every* finite choice of alphabets $(D_v)_{v \in V}$?

Under full scope, these two notions collapse into one, and both are decided purely by looking at the arrows of $G$. Under partial scope, even the mildest possible omission breaks Pearl's celebrated front-door formula—as we can see with plain arithmetic in five lines.

> **Worked Example 1 (Why Marginalizing One Column Breaks Pearl's Front-Door Formula).** Consider the 3-node front-door diagram $W \to T \to S$ with hidden confounder $W \leftrightarrow S$ and target $P(S \mid \mathrm{do}(W))$ (Unified Paper I, Example 2.3).
>
> **Full scope succeeds:** Given the complete three-way table $P(W, T, S)$, Pearl's front-door formula recovers $P(S=s \mid \mathrm{do}(W=w))$ on every finite domain:
>
> $$P(S = s \mid \mathrm{do}(W = w)) \;=\; \sum_{t} P(T = t \mid W = w) \sum_{w'} P(W = w')\, P(S = s \mid W = w', T = t).$$
>
> **Partial scope fails—even with all three pairwise tables:** Suppose three clinics report $P(W, T)$, $P(T, S)$, and $P(W, S)$. Every variable appears in two studies, and every adjacent pair is jointly measured, yet no study records $(W, T, S)$ together. Take binary variables $W, T, S, U \in \{0, 1\}$, and build two strictly positive worlds $\mathcal{M}_1$ and $\mathcal{M}_2$ sharing the exact same latent prior and first two mechanisms:
>
> $$P(U = 1) = \tfrac{1}{2}, \qquad P(W = u \mid U = u) = \tfrac{3}{4}, \qquad P(T = w \mid W = w) = \tfrac{3}{4}.$$
>
> They differ *only* in how survival $S$ responds to $(T, U)$:
>
> $$P^{\mathcal{M}_1}(S = 1 \mid t, u) \;=\; \tfrac{1}{2}, \qquad P^{\mathcal{M}_2}(S = 1 \mid t, u) \;=\; \begin{cases} \tfrac{11}{16}, & t = u, \\[2pt] \tfrac{3}{16}, & t \neq u. \end{cases}$$
>
> Now check the numbers. Both models are 100% strictly positive, and summing out the missing variable in each study produces **identical** pairwise tables in $\mathcal{M}_1$ and $\mathcal{M}_2$:
>
> $$P(W = w, T = t) = \begin{cases} \tfrac{3}{8}, & w = t, \\ \tfrac{1}{8}, & w \neq t, \end{cases} \qquad P(T = t, S = s) = P(W = w, S = s) = \tfrac{1}{4}\;\;\forall w, t, s.$$
>
> How can $\mathcal{M}_2$'s outcome rule—which averages only $\tfrac{1}{2}(\tfrac{11}{16} + \tfrac{3}{16}) = \tfrac{7}{16}$ when $T$ and $U$ are independent—still look like a completely fair coin in $P(T, S)$ and $P(W, S)$? Watch the cancellation happen in plain arithmetic: in observational data, $T$ and $U$ are positively correlated through $W$, giving $P(T=0, U=0) = \tfrac{5}{16}$ versus $P(T=0, U=1) = \tfrac{3}{16}$. Weighting $\mathcal{M}_2$'s outcome probabilities by those observational weights boosts the rate back up to
>
> $$P^{\mathcal{M}_2}(T = 0, S = 1) \;=\; \frac{5}{16}\cdot\frac{11}{16} + \frac{3}{16}\cdot\frac{3}{16} \;=\; \frac{55 + 9}{256} \;=\; \frac{64}{256} \;=\; \frac{1}{4}.$$
>
> The exact same balancing act happens for $P(W, S)$, so **every single entry** of all three pairwise tables matches $\mathcal{M}_1$ identically! Yet the moment we perform the intervention $\mathrm{do}(W = w)$, graph surgery severs $U \to W$, making $T$ and $U$ independent again ($t = u$ and $t \neq u$ occur equally often, $\tfrac{1}{2}$ each) and unmasking the causal gap:
>
> $$P^{\mathcal{M}_1}(S = 1 \mid \mathrm{do}(W = w)) \;=\; \frac{1}{2} \;\neq\; \frac{7}{16} \;=\; P^{\mathcal{M}_2}(S = 1 \mid \mathrm{do}(W = w)) \qquad (w \in \{0, 1\}).$$
>
> Notice why Pearl's full-scope front-door formula succeeds where pairwise marginals fail: full scope sees the three-way conditional $P^{\mathcal{M}_2}(S=1 \mid W=0, T=0) = \tfrac{9}{16}$ versus $P^{\mathcal{M}_2}(S=1 \mid W=1, T=0) = \tfrac{5}{16}$ (whose average is $\tfrac{7}{16}$). Marginalizing even a single column per study washes out that three-way interaction and renders $P(S \mid \mathrm{do}(W))$ unidentifiable even on binary variables.

---

## 2. Plot Twist #1: Why Graphs Alone Fail (Binary vs. Ternary)

After Worked Example 1, a natural hope remains: *Okay, dropping full scope makes some identifiable queries unidentifiable—but maybe there is still a purely graphical rule that decides identifiability just by inspecting the arrows of $G$ and the variable lists $(M_i, N_i)$ of the studies?*

In full-scope causal inference, that hope is famously true: whether variables are binary, ternary, or have ten thousand categories never changes whether a causal effect is identifiable. Under partial scope, that hope dies on a graph with just **three nodes**.

Keep the exact same front-door graph $G_{\text{phase}}$ ($W \to T \to S$ with hidden confounder $W \leftrightarrow S$), and suppose we now want the direct treatment effect $P(S \mid \mathrm{do}(T))$—which equals the single-vertex c-factor $Q[\{S\}] = P(S \mid \mathrm{do}(W, T))$, since $T$ is the only observed direct parent of $S$. Suppose our three partial-scope datasets are:

$$\mathcal{D}_{\text{phase}} \;=\; \bigl\{\, P(T, S),\;\; P(W, T),\;\; P(S \mid \mathrm{do}(W)) \,\bigr\}.$$

Notice how realistic these three datasets are: one observational registry records biomarker and treatment $(W, T)$; a second registry records treatment and survival $(T, S)$; and a randomized experiment intervenes on $W$ and measures only survival $S$. No study ever records $(W, T, S)$ together. Now ask: *Does $\mathcal{D}_{\text{phase}}$ uniquely determine $P(S \mid \mathrm{do}(T))$?*

Any purely graphical criterion sees only the diagram $G_{\text{phase}}$ and the list of variable names $\mathcal{D}_{\text{phase}}$—so it must output a single blanket "yes" or "no." Yet the mathematical truth depends sharply on how many categories the treatment $T$ has `[Lean]` (`phase_identifiable_iff_card`):

> **Theorem (The Binary-vs.-Ternary Phase Transition).** On the 3-node graph $G_{\text{phase}}$ with inputs $\mathcal{D}_{\text{phase}} = \{P(T, S),\, P(W, T),\, P(S \mid \mathrm{do}(W))\}$, the causal effect $P(S \mid \mathrm{do}(T))$ is identifiable across all strictly positive models on finite domains $(D_W, D_T, D_S)$ **if and only if**
>
> $$|D_W| = 1 \;\;\lor\;\; |D_T| \le 2 \;\;\lor\;\; |D_S| = 1.$$

Read that condition slowly. Whenever $W$ and $S$ are nontrivial (at least two categories each), **identifiability holds on binary treatments ($|D_T| = 2$) and suddenly breaks on ternary treatments ($|D_T| = 3$)!** Even if you make $W$ take a thousand values ($|D_W| = 1{,}000$), giving you a thousand equations for three unknowns, identifiability still fails at $|D_T| = 3$.

Why on Earth does the number $2$ behave completely differently from the number $3$? Five lines of undergraduate linear algebra make the entire mystery click into focus:

1. **Read off the transition matrix:** Since $P(W, T)$ is observed and strictly positive, dividing by the marginal $P(W)$ uniquely gives us the $|D_W| \times |D_T|$ transition matrix $K_{w, t}:= P(T = t \mid W = w)$.
2. **Write the linear system:** When we intervene on $W$, the confounder $W \leftrightarrow S$ is severed, so the causal effect of $W$ on $S$ simply flows through $T$:

  $$P(S = s \mid \mathrm{do}(W = w)) \;=\; \sum_{t \in D_T} K_{w, t}\, f(s, t), \qquad \text{where } f(s, t) := P(S = s \mid \mathrm{do}(T = t)).$$

  For each fixed outcome $s$, this is a standard linear equation $K \mathbf{f}_s = \mathbf{b}_s$, where $K$ and $\mathbf{b}_s$ are completely known and $\mathbf{f}_s$ is the unknown vector we want to recover!
3. **Full column rank wins immediately:** Whenever $\operatorname{rank}(K) = |D_T|$, the matrix $K$ has a left inverse, so $K \mathbf{f}_s = \mathbf{b}_s$ has a *unique* solution and we recover $f(s, t)$ right away—without even looking at $P(T, S)$!
4. **Why binary ($|D_T| = 2$) has NO trap:** If $K$ loses full column rank $2$, its rank *must be $1$*. Since every row of $K$ sums to $1$, all rows are identical—meaning $W \perp T$. That independence kills the confounding path $T \leftarrow W \leftrightarrow S$, so our backup dataset $P(T, S)$ immediately recovers $f(s, t) = P(t, s) / P(t)$! Either the experiment wins (rank $2$), or the observational registry wins (rank $1$).
5. **Why ternary ($|D_T| = 3$) opens a rank-$2$ trap:** Between rank $1$ (independence) and rank $3$ (invertibility) lies **rank $2$**. Now $K$ has a 1D nullspace to hide perturbations in $f$ (freezing $P(S \mid \mathrm{do}(W)) = K \mathbf{f}_s$), *and* $W \not\perp T$, keeping the confounder $W \leftrightarrow S$ alive so $P(T, S)$ stays frozen too!

> *[Tufte SVG Diagram in HTML edition: G_phase and purely Markovian G_markov graphs alongside binary versus ternary rank trap diagram.]*
>
> **Figure 2.** Both the 3-node semi-Markovian graph $G_{\text{phase}}$ (top left) and the 4-node purely Markovian DAG $G_{\text{markov}}$ with zero hidden confounders (top right) exhibit the exact same binary-vs.-ternary transition. On $|T|=2$, every transition matrix $K_{w,t}=P(t\mid w)$ has either rank $1$ (independence) or rank $2$ (full column rank). On $|T|=3$, the vermilion rank-$2$ trap opens between them.

Two companion facts make this phase transition even more striking:

- **You don't even need hidden confounders!** Replace the dashed arc $W \leftrightarrow S$ with an ordinary *observed* vertex $Z$ sending arrows $Z \to W$ and $Z \to S$, forming the 4-node purely Markovian DAG $G_{\text{markov}}$ in Figure 2. Simply omitting $Z$ from the three dataset scopes $\mathcal{D}_{\text{phase}}$ reproduces the exact same dichotomy: identifiable if and only if $|D_Z|=1 \lor |D_W|=1 \lor |D_T| \le 2 \lor |D_S|=1$ `[Lean]` (`markovPhase_identifiable_iff_card`, `no_graphical_criterion_markovian_fixed_domains`). Even on pure DAGs, fixed-domain partial-scope identifiability is not graphical.
- **Everywhere vs. generic identifiability splits apart:** On ternary domains $\{0, 1, 2\}$, a "generic" (randomly chosen) $3 \times 3$ transition matrix $K$ has full rank $3$ with probability $1$—the rank-$2$ trap is a thin measure-zero surface where $\det K = 0$. Consequently, on ternary domains, $G_{\text{phase}}$ strictly separates *everywhere-positive* identifiability (**false**) from *generic* (almost-everywhere) identifiability (**true**) `[Lean]` (`phase_ternary_everywhere_vs_generic`). Fixed-domain identifiability lives in real algebraic geometry—still decidable in principle via a Lean-proved Carathéodory latent-alphabet bound combined with Tarski–Seidenberg quantifier elimination, yet forever beyond pure graph theory.

Wait—what if we step back from fixed domains and ask about **all finite domains** (`PGIdentifiable`)? Does the graphical paradise survive there?

For one important special class of queries, the answer is a resounding **yes**! When your target is a single **c-component factor** $Q[S]$—meaning you intervene on every variable outside a single bidirected district $S$ and observe all of $S$—we proved that all-domain identifiability *does* collapse back to a clean, polynomial-time graphical test on latent-projected graphs, completely settling Lee and Bareinboim's `GID-PO` completeness conjecture for single c-factor targets `[Lean]` (Unified Paper I, Theorem 5.2). On $G_{\text{phase}}$ itself, since $P(S \mid \mathrm{do}(T)) = Q[\{S\}]$ fails at $|T| = 3$, it is unidentifiable over all finite domains—matching the graphical answer.

For *general* partial-scope targets $P(X \mid \mathrm{do}(Y))$ (where variables inside the target can also be marginalized out, or multiple districts interact), however, something far stranger happens. Graphs are not enough—but probabilities simplify in an astonishing way.

---

## 3. Plot Twist #2: Smuggling Negative Numbers Into Probabilities (The Walsh–Hadamard Lift)

Pause and think about why probability theory normally feels so much uglier than linear algebra. In linear algebra, you can add, subtract, and scale numbers freely; entries of a matrix can be $+5$, $0$, or $-17$. In causal inference, every conditional probability table $p_v(x_v \mid x_{\text{pa}(v)})$ is chained down by two nonlinear-looking constraints:

1. **Strict positivity:** every entry must satisfy $p_v > 0$.
2. **Normalization:** for every parent setting, the entries must sum to $1$: $\sum_{x_v} p_v(x_v \mid x_{\text{pa}(v)}) = 1$.

Because of positivity and normalization, you might expect all-domain causal identifiability to be an intractable swamp of semialgebraic inequalities. Yet over all finite domains, a magic trick makes *both* constraints evaporate completely.

The trick is the **edge-bit Walsh–Hadamard carrier lift** `[Lean]` (Module #76, `dag_PGIdentifiable_iff_signedDAGIdentifiable`).

Here is the intuition before a single symbol appears. Suppose you have two completely unconstrained collections of **signed real numbers** (positive, negative, zero—no positivity, no sum-to-1!) sitting on the vertices of a DAG, such that they produce the same sums on every partial-scope premise yet different sums on the target. Can you smuggle those wild signed numbers inside a pair of 100% genuine, strictly positive probability distributions?

Yes! Think of how an AM radio station sends a positive-or-negative audio wave over a positive-intensity radio carrier: you ride a tiny ripple $\pm \varepsilon w$ on top of a huge constant baseline $\tfrac{1}{2}$ so the signal never dips below zero! To keep every node's probabilities summing to $1$ and to make sure unwanted cross-terms vanish when unobserved nodes are summed out, we attach a single fair-coin "carrier bit" $\tau_e \in \{+1, -1\}$ to every directed edge $e$ of the graph (and a private self-bit $\sigma_v \in \{+1, -1\}$ to any sink node with no outgoing edges).

Each node $v$ owns the carrier bits on its outgoing edges and reads the carrier bits arriving on its incoming edges, multiplying them together into a single sign $\chi_v \in \{+1, -1\}$:

$$\chi_v(o) \;:=\; \Bigl(\prod_{c \in \mathrm{Ch}(v)} \tau_{v \to c}\Bigr)\cdot \sigma_v \cdot \Bigl(\prod_{p \in \mathrm{Pa}(v)} \tau_{p \to v}\Bigr) \;\in\; \{+1, -1\}.$$

Now define $v$'s conditional probability table by perturbing the uniform distribution by a tiny scale $\varepsilon > 0$ times $\chi_v$ times our arbitrary signed real weight $f_v$:

$$p_v(o_v \mid o_{\mathrm{Pa}(v)}) \;=\; \frac{1}{|D_v|} \;+\; \varepsilon\, \chi_v(o)\, f_v(\text{payload}).$$

Check the two probability rules right away! First, for small $\varepsilon > 0$, every entry hovers safely near $1/|D_v|$, so **strict positivity holds automatically** even when $f_v$ is negative! Second, because $v$ owns at least one coin flip ($\tau_{v \to c}$ or $\sigma_v$) appearing with exponent $1$ inside $\chi_v$, summing over $v$'s own bits adds $+1$ and $-1$ equally, which cancels to $0$—so **every row sums identically to $1$**!

Now watch what happens when we compute a partial-scope marginal by multiplying the CPTs together and summing out an unobserved variable $w$. The entire engine runs on three kindergarten identities about a sign bit $\tau \in \{+1, -1\}$:

$$\sum_{\tau \in \{+1,-1\}} 1 \;=\; 2, \qquad \sum_{\tau \in \{+1,-1\}} \tau \;=\; 0, \qquad \sum_{\tau \in \{+1,-1\}} \tau^2 \;=\; 2.$$

Expand the product $\prod_v \bigl(|D_v|^{-1} + \varepsilon \chi_v f_v\bigr)$ like multiplying out $(a + b)(c + d)$: each node either picks the constant baseline $|D_v|^{-1}$ or picks the perturbation branch $\varepsilon \chi_v f_v$. For any marginalized node $w$ and outgoing edge $w \to c$, the edge-bit $\tau_{w \to c}$ appears *only* in $\chi_w$ and $\chi_c$. If one of $\{w, c\}$ picked the perturbation branch and the other picked the baseline, then $\tau_{w \to c}$ sits alone to the first power—and summing over $\tau_{w \to c} \in \{+1, -1\}$ annihilates that entire cross-term to **exact zero**! The *only* terms that survive marginalization are those where every internal bit pairs up ($\tau^2 = +1$)—yielding the exact, unconstrained signed tensor contraction of the weights $f_v$!

> *[Tufte SVG Diagram in HTML edition: Edge-bit Walsh-Hadamard carrier lift on the 2-edge chain A to B to C.]*
>
> **Figure 3.** The edge-bit Walsh–Hadamard carrier lift on $A \to B \to C$. Every directed edge carries a $\pm 1$ parity bit shared by its endpoints. When unobserved nodes are marginalized out, unpaired signs vanish ($\sum \tau = 0$) and paired signs square to $+1$, extracting the exact linear contraction $f_A f_B f_C$ from strictly positive probabilities.

Let's watch this magic happen with explicit fractions so there is zero hand-waving.

> **Worked Example 2 (Watching Positivity Vanish in Exact Numbers).** Take the 2-edge Markovian chain $A \to B \to C$ (zero hidden confounders) with two partial-scope premises $\mathcal{D} = \{P(B \mid \mathrm{do}(C)),\; P(C \mid \mathrm{do}(A))\}$ and target $P(C)$ (Unified Paper I, Example 8.3).
>
> Start from the simplest possible *negative, unnormalized* signed twin $(T_+, T_-)$ on singleton payloads (just one real scalar per vertex):
>
> $$T_+ : (f_A, f_B, f_C) = (+1, +1, +1), \qquad T_- : (f_A, f_B, f_C) = (-1, -1, -1).$$
>
> Both signed worlds agree on the two premise contractions ($f_A f_B = (+1)^2 = (-1)^2 = 1$ and $f_B f_C = 1$), yet disagree on the full product ($f_A f_B f_C = +1 \neq -1$). Now plug $\varepsilon = \tfrac{1}{4}$ into the Walsh lift of Figure 3! Each variable becomes a binary coin $\{\pm 1\}$ with strictly positive conditional probability tables (every entry is either $\tfrac{1}{4}$ or $\tfrac{3}{4}$, and every row sums to $1$):
>
> $$p_A^{(s)}(\tau_{AB}) = \frac{1}{2} + \frac{s}{4}\tau_{AB}, \qquad p_B^{(s)}(\tau_{BC} \mid \tau_{AB}) = \frac{1}{2} + \frac{s}{4}\tau_{AB}\tau_{BC}, \qquad p_C^{(s)}(\sigma_C \mid \tau_{BC}) = \frac{1}{2} + \frac{s}{4}\tau_{BC}\sigma_C,$$
>
> where $s = +1$ gives model $M_+$ and $s = -1$ gives model $M_-$. Now check both premises by direct summation over the missing bit:
>
> $$\begin{aligned}
            P_{M_s}(B = \tau_{BC} \mid \mathrm{do}(C)) &= \sum_{\tau_{AB} \in \{\pm 1\}} \!\Bigl(\tfrac{1}{2} + \tfrac{s}{4}\tau_{AB}\Bigr)\!\Bigl(\tfrac{1}{2} + \tfrac{s}{4}\tau_{AB}\tau_{BC}\Bigr) = \frac{1}{2} + \frac{s^2}{8}\tau_{BC} = \frac{1}{2} + \frac{1}{8}\tau_{BC}, \\
            P_{M_s}(C = \sigma_C \mid \mathrm{do}(A = \tau_{AB})) &= \sum_{\tau_{BC} \in \{\pm 1\}} \!\Bigl(\tfrac{1}{2} + \tfrac{s}{4}\tau_{AB}\tau_{BC}\Bigr)\!\Bigl(\tfrac{1}{2} + \tfrac{s}{4}\tau_{BC}\sigma_C\Bigr) = \frac{1}{2} + \frac{s^2}{8}\tau_{AB}\sigma_C = \frac{1}{2} + \frac{1}{8}\tau_{AB}\sigma_C.
            \end{aligned}$$
>
> Because $s^2 = (+1)^2 = (-1)^2 = 1$, **every single premise entry matches identically** between $M_+$ and $M_-$: $P(B = +1 \mid \mathrm{do}(C)) = \tfrac{5}{8}$, $P(B = -1 \mid \mathrm{do}(C)) = \tfrac{3}{8}$, and $P(C = \sigma_C \mid \mathrm{do}(A = \tau_{AB})) \in \{\tfrac{5}{8}, \tfrac{3}{8}\}$. Yet summing out *both* internal bits $(\tau_{AB}, \tau_{BC})$ for the target $P(C)$ yields an $s^3$ term:
>
> $$P_{M_s}(C = \sigma_C) \;=\; \frac{1}{2} + \frac{s^3}{16}\sigma_C \;=\; \frac{1}{2} + \frac{s}{16}\sigma_C,$$
>
> which splits cleanly at $\sigma_C = +1$:
>
> $$P_{M_+}(C = +1) \;=\; \frac{9}{16} \;\neq\; \frac{7}{16} \;=\; P_{M_-}(C = +1) \qquad \Bigl(\text{exact gap } \frac{1}{8}\Bigr).$$
>
> Every negative sign of $T_- = (-1, -1, -1)$ was smuggled painlessly inside strictly positive numbers $\tfrac{1}{4}$ and $\tfrac{3}{4}$!

On cleanly structured ("carrier-clean") Markovian DAGs—including all multi-path diamonds and directed cycles—Theorem 8.2 (`dag_PGIdentifiable_iff_signedDAGIdentifiable` `[Lean]`) proves that positivity and normalization add *zero* identifying power over all finite domains: `PGIdentifiable` is literally equivalent to unconstrained signed tensor-network entailment (`HyperTNEntails`).

Wait: what happens when a diagram is *not* a clean Markovian DAG—when it has tangled **hidden confounders** (dashed bidirected arcs), overlapping non-carrier-clean scopes, and arbitrary interventional targets? That was our first great open problem: **Goal 2A**.

---

## 4. Solving Open Problem 1 (Goal 2A): Every Causal Graph Reduces to Tensor Networks

When a causal diagram contains hidden confounders (dashed bidirected arcs $A \leftrightarrow B$), variables linked by dashed arcs clump together into **districts** (also called *c-components*). Within any structural causal model, the joint probability distribution factors as a product over districts, where each district factor $q_C(x)$ obeys the graph's parent-locality and ancestral-marginalization laws.

What happens if you keep all those exact algebraic factorization rules of the districts, but throw away the requirement that the district factors come from real, positive, latent-variable probability distributions? You get a purely algebraic relaxation called a **cross-scope district model** (`CrossScopeDistrictModel`). And paired with a three-axiom generalized-inverse calculus on hypergraphs (`GeneralTNGenInv`), we immediately get a chain of three notions of identifiability:

$$\mathsf{GeneralTNGenInvIdentifies} \;\Longrightarrow\; \mathsf{CrossScopeIdentifiable} \;\Longrightarrow\; \mathsf{PGIdentifiable}.$$

The downward arrows are easy (soundness): every genuine strictly positive SEM is a valid cross-scope district model, and every valid tensor-network derivation holds across all cross-scope models. **Open Problem 1 (Goal 2A)** asked whether the arrows reverse: *Could the positivity of probabilities or the hidden-variable geometry of confounders EVER identify a causal query that unconstrained signed tensor networks cannot?*

For a long time, there were frightening reasons to think the answer might be *yes*! On **fixed domains**, we actually proved three concrete, sharp obstructions showing that genuine positive SEMs are not even topologically dense inside cross-scope district models `[Lean]`:

| Fixed-Domain Obstruction `[Lean]` | Causal Diagram | What Goes Wrong on Fixed Alphabets |
| --- | --- | --- |
| **Cauchy–Schwarz Non-Density** (`triangle_crossScope_not_in_sem_closure`) | Binary bidirected triangle $0 \leftrightarrow 1 \leftrightarrow 2 \leftrightarrow 0$ | Every positive SEM obeys the quadratic inequality $P(1,1,1)^2 \le Q[\{0\}]Q[\{1\}]Q[\{2\}]$ by Cauchy–Schwarz on the hidden confounders; a cross-scope mixture breaks it by $+569/6400 > 0$. |
| **Bell / CHSH Bound $2 < 3$** (`exclusive_parent_chsh_obstruction`) | Protected-pair confounded ADMG | Every genuine local-hidden-variable SEM obeys the classical Bell/CHSH inequality $\le 2$, whereas an abstract cross-scope model hits $3 > 2$! |
| **Bow-Free Singleton Separation** (`singletonSep_SEM_PGIdentifiableOn`) | 4-node bow-free ADMG with one singleton variable ($\|D_0\| = 1$) | Positive SEMs uniquely identify the target $P(1,2)$, while an intact cross-scope twin separates it cleanly ($1/8 \neq 3/8$). |

Even the simple Walsh lift from Chapter 3 fails on general semi-Markovian graphs—in fact, Module #126 proved that on a 4-node confounded graph (`walshObsGraph`), a naive "common-mask" Walsh lift gets trapped and forces equality even when two genuine binary SEMs disagree ($3/8 \neq 5/8$)! So on fixed alphabets, probability inequalities like Cauchy–Schwarz and Bell/CHSH carve out a strictly smaller, curved island inside the flat world of cross-scope tensors.

### The "Aha!" Insight and Four-Stage Machine of Module #133

How could a gap enforced by Bell's inequality itself possibly vanish? The breakthrough in Module #133 (`TCAllDomainGoal2AComplete` `[Lean]`) came from stepping back and noticing one liberating geometric fact:

> **Over all finite domains, we are allowed to enlarge the observed alphabets!**

Why does enlarging the alphabets defeat Cauchy–Schwarz and Bell/CHSH completely? Because those inequalities only bite near the *boundary* of the probability simplex, where correlations saturate. Giving each variable auxiliary coin-flip slots lets us embed *any* signed cross-scope twin inside a tiny $\varepsilon$-ball around the **uniform distribution**—deep in the smooth interior of the simplex where no boundary inequality can touch it!

The real challenge is ensuring that **every partial-scope premise cancels to exact zero residual** on an arbitrary tangled ADMG. Module #133 achieves this via a four-stage machine:

> *[Tufte SVG Diagram in HTML edition: Four-stage Goal 2A proof pipeline in Module 133 and 4-vertex mixed-graph witness schematic.]*
>
> **Figure 4.** Top: The four-stage rational SEM lifting pipeline in Module #133 closing Goal 2A unconditionally for every finite semi-Markovian ADMG. Bottom: The concrete 4-vertex mixed-graph witness $G_5^*$ (Unified Paper I, Example 10.6), where a latent anchor $x$ and noisy channel $y$ force every one of the 24 premise entries to cancel identically while splitting the target by exactly $1/1024$.

Walk through the four stages in Figure 4 in plain English:

1. **District-Guard Stabilization (`stabilize`):** Iteratively apply ancestral marginalizations and district factorizations until reaching a stationary *district-guard hypergraph*, splitting $\mathcal{D}$ into retained tensor-network premises and rejected premises.
2. **Bidirected Spanning-Tree Coins (`treeLabel_expect_eq_fullFactor`):** On a spanning tree of bidirected edges inside each district $C$, attach uniform binary coins $z_e \in \{\pm 1\}$; multiplying adjacent coins annihilates proper subsets while pairing up ($z_e^2 = +1$) on all of $C$ to realize any signed district factor $q_C$ as a positive expectation.
3. **Latent Anchors (`projected_component_has_vertex_or_latent_anchor`):** Prove structurally that every unselected component of a rejected premise touches an observed vertex or hidden confounder (a *latent anchor*) where Worlds $0$ and $1$ can cleanly diverge.
4. **Routed XOR Rejection Channels (`xorRoute_zero_at_each_report`):** Route XOR-masked parity bits from those anchors through strictly positive depolarizing channels so every rejected premise cancels to exact zero (e.g., $\mathbb{E}_x[(1-4x)(1+bx/4)] = 1-b = 0$ at $b = +1$ in Figure 4), while the target's top-degree $t^{|T|}$ coefficient equals a positive multiple of the tensor-network gap.

You can see all four gears clicking together in the bottom panel of Figure 4 on the concrete 4-vertex mixed graph $G_5^*$ (vertices $r, c, d, b \in \{\pm 1\}$, directed chain $d \to b \to c$, and three independent binary confounders $z$ for $r \leftrightarrow c$, $x$ for $r \leftrightarrow d$, and $y$ for $d \leftrightarrow b$ `[Lean]`). Setting $t = \tfrac{1}{16}$ and conditional means $\mu_d = \tfrac{xy}{2}$, $\mu_b = \tfrac{dy}{2}$, $\mu_r = t\theta z(1 - 4x)$, and $\mu_c = t z\,\mathbf{1}_{b=+1}$ for $\theta \in \{1, 2\}$ makes every probability strictly positive (in $[\tfrac{3}{16}, \tfrac{13}{16}]$), forces all $16$ observational cells of $P(r,c,d,b)$ to equal $\tfrac{1}{16}$ identically and all $8$ split-intervention cells of $P(c \mid \mathrm{do}(r, b))$ to equal $\tfrac{1}{2}$ identically—yet separates the target $P(r=+, c=+ \mid \mathrm{do}(b=+))$ as

$$\frac{1 + \theta/256}{4} \;\implies\; \frac{257}{1024} \;\neq\; \frac{129}{512} \qquad \Bigl(\text{exact gap } \frac{1}{1024}\Bigr).$$

Running this four-stage machine in general delivers the **Unconditional Closure of Goal 2A** `[Lean]` (`allDomain_goal2A_complete`, `allDomain_goal2A_nonSingleton`):

> **Theorem (Unconditional All-Domain Completeness — Goal 2A Resolved).** For **every** finite semi-Markovian ADMG $G$ and **every** disjoint partial-scope query $(\mathcal{D}, X_T, Y_T)$ (both unrestricted and restricted to non-singleton alphabets $|D_v| \ge 2$):
>
> $$\mathsf{PGIdentifiable} \;\iff\; \mathsf{CrossScopeIdentifiable} \;\iff\; \mathsf{GeneralTNGenInvIdentifies}.$$

Pause to appreciate what just happened. Every probability inequality, every positivity constraint, every hidden-variable realizability condition, every Cauchy–Schwarz and Bell/CHSH barrier has vanished completely over all finite domains. Whether a causal effect is identifiable across all finite domains is **100% equivalent** to an unconstrained linear-algebra question: **tensor-network entailment** (`HyperTNEntails`).

With Goal 2A closed unconditionally, we step through the doorway into **Goal 2B**: understanding the surprisingly wild algebra, proof theory, and computability of partial-scope tensor networks themselves.

---

## 5. A Gentle Tour of Tensor-Network Entailment and Dimension Jumps

If you have ever multiplied two matrices together—$(AB)_{ik} = \sum_j A_{ij} B_{jk}$—you already know what a **tensor network** is!

Think of a matrix $A_{ij}$ as a node (*site*) with two wires ($i$ and $j$). Gluing the right wire of $A$ to the left wire of $B$ sums over $j$—ordinary matrix multiplication $AB$. Closing a loop gives the **matrix trace** $\operatorname{tr}(ABCD)$, a single scalar! A 3-wire site is a 3D array $T_{ijk}$, and a **hyperedge** is a wire touching $3$ or more sites simultaneously. The index size $d$ along a wire is its **bond dimension** (for 2-wire sites, simply the matrix size).

In **partial-scope tensor-network entailment** (`HyperTNEntails`), Alice (World 0) and Bob (World 1) each place arbitrary finite-dimensional tensors $\{T_v^{(0)}\}, \{T_v^{(1)}\}$ on the same diagram $G$. They agree on a premise patch $A$ if contracting all internal wires of $A$ yields the exact same tensor on the open boundary wires:

> Does agreement on every premise patch $A \in \mathcal{P}$ force identical global scalar contractions $Z(T^{(0)}) = Z(T^{(1)})$ across **all** finite bond dimensions $d \ge 1$?

You might guess that any failing network already breaks at bond dimension $d = 1$ (ordinary scalars). A tiny square of four matrices destroys that guess!

> **Worked Example 3 (Why Scalars Fail to Spot a $2\times 2$ Counterexample on $C_4$).** Take a 4-cycle $C_4$ of four matrices $(A, B, C, D)$ wired in a closed loop, so the global scalar target is the trace $Z = \operatorname{tr}(ABCD)$ (Module #119 `[Lean]`). Give Alice and Bob all four consecutive 3-matrix arc premises:
>
> $$A_0 B_0 C_0 = A_1 B_1 C_1, \qquad B_0 C_0 D_0 = B_1 C_1 D_1, \qquad C_0 D_0 A_0 = C_1 D_1 A_1, \qquad D_0 A_0 B_0 = D_1 A_1 B_1.$$
>
> **In bond dimension $d = 1$ over $\mathbb{R}$ (ordinary real numbers), entailment HOLDS!** Why? If any scalar is $0$, the premises force both full products to be $0$. Otherwise, let $r_A = A_1/A_0$, $r_B = B_1/B_0$, $r_C = C_1/C_0$, $r_D = D_1/D_0$ be the nonzero real ratios. The four premises say $r_A r_B r_C = 1$, $r_B r_C r_D = 1$, $r_C r_D r_A = 1$, and $r_D r_A r_B = 1$. Multiplying all four equations together gives
>
> $$(r_A r_B r_C r_D)^3 \;=\; 1.$$
>
> Because the *only* real cube root of $1$ is $1$, we are forced to conclude $r_A r_B r_C r_D = 1$, so $A_0 B_0 C_0 D_0 = A_1 B_1 C_1 D_1$! Every scalar test in $\mathbb{R}$ says "entails!"
>
> **Now step up to bond dimension $d = 2$ ($2 \times 2$ real matrices), and entailment BREAKS!** Let Alice set all four matrices to the identity $I_2$, and let Bob set all four matrices to the $120^\circ$ rotation / companion matrix
>
> $$M \;=\; \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix}.$$
>
> Check $M^3$ by hand: $M^2 = \bigl(\begin{smallmatrix} -1 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$, and $M^3 = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 1 \end{smallmatrix}\bigr) = I_2$! Therefore **every 3-matrix arc matches identically** ($M^3 = I_2 = I_2^3$). Yet the closed 4-matrix trace splits cleanly:
>
> $$Z(T^{(0)}) \;=\; \operatorname{tr}(I_2^4) \;=\; 2 \;\neq\; -1 \;=\; \operatorname{tr}(M) \;=\; \operatorname{tr}(M^4) \;=\; Z(T^{(1)}).$$
>
> Why did dimension $2$ crack open a counterexample that dimension $1$ could never see? Because the real line $\mathbb{R}$ has no nontrivial cube roots of unity, whereas the real plane $\mathbb{R}^2$ has a $120^\circ$ rotation!

> *[Tufte SVG Diagram in HTML edition: Tensor-network diagrams for the 4-cycle C4 and the 3-arm theta graph Theta(2,2,2).]*
>
> **Figure 5.** Two foundational tensor-network geometries. Left: the 4-cycle $C_4$, where real scalars ($d=1$) force equality via $r^3 = 1 \Rightarrow r = 1$ while $2\times 2$ real rotations ($d=2$) break it ($2 \neq -1$). Right: the 3-arm theta graph $\Theta(2,2,2)$, where every one of the $2^{19} = 524{,}288$ separate-hub premise suites collapses to complex cutoff $1$ and real cutoff $2$.

That $C_4$ example immediately reveals a second surprise: **the underlying number field matters!** Over $\mathbb{C}$, $C_4$ already separates in dimension $1$ (just plug in the cube root of unity $\omega = e^{2\pi i/3}$ instead of a $2\times 2$ real matrix). Does realification (turning a $d\times d$ complex matrix into a $2d \times 2d$ real matrix) mean $\mathbb{R}$ and $\mathbb{C}$ always agree across all finite dimensions? Almost—except when a network has a *single shared hyperedge* or specific field-sensitive constraints! Let's look at two crisp, machine-checked illustrations side by side.

> **Worked Example 4 ($\mathbb{R}$ vs. $\mathbb{C}$ Cutoff $1 \to 2$ on $\Theta(2,2,2)$ & the 5-Site $\sqrt{-1}$ Field Separator).**
>
> **Part A — Cutoff $1$ over $\mathbb{C}$ vs. Cutoff $2$ over $\mathbb{R}$ on $\Theta(2,2,2)$** (Unified Paper II, Example 8.2 `[Lean]`, Module #137): On the 3-arm theta graph in Figure 5, take the 5 separate-hub premises
>
> $$P_1 = \{L\}, \quad P_2 = \{L, a_1, a_2\}, \quad P_3 = \{L, a_1, a_3\}, \quad P_4 = \{R, a_2, a_3\}, \quad P_5 = \{R, a_1\}.$$
>
> Count how many times each site $(L, R, a_1, a_2, a_3)$ appears in $P_1 + P_2 + P_3 + 2 P_4 + P_5$: the sum is $(3, 3, 3, 3, 3)$! So in **real dimension $1$**, $(r_L r_R r_{a_1} r_{a_2} r_{a_3})^3 = 1$, forcing $Z(T^{(0)}) = Z(T^{(1)})$. Over **complex dimension $1$**, setting $\omega = e^{2\pi i/3}$, $T^{(0)} \equiv 1$, and $T^{(1)} = (1, \omega^2, \omega, \omega^2, \omega^2)$ matches all five premises identically while giving $Z(T^{(0)}) = 1 \neq \omega = Z(T^{(1)})$. Turning $\mathbb{Q}[\omega]$ into $2\times 2$ rational matrices gives an explicit width-$2$ real separator matching all $5$ premises while splitting the global scalar cleanly as
>
> $$Z(T^{(0)}) \;=\; 2 \;\neq\; -1 \;=\; Z(T^{(1)}).$$
>
> **Part B — A 5-Site Network That Holds in EVERY Real Dimension Yet Fails at $d = 1$ Over $\mathbb{Q}(i)$** (Unified Paper II, Example 11.2 `[Lean]`, Module #139): Now place 5 sites $\{e_1, e_2, e_3, e_4, e_5\}$ on a single shared 5-way hyperedge $\ell$, with the 5 premises
>
> $$\mathcal{P}_{\text{gauss5}} \;=\; \bigl\{\{e_2, e_3, e_5\},\; \{e_1, e_4, e_5\},\; \{e_1, e_3, e_5\},\; \{e_1, e_2, e_5\},\; \{e_1, e_2, e_3, e_4\}\bigr\}.$$
>
> Because all five sites share one hyperedge, every premise evaluates pointwise at each index $u \in \{1, \dots, d\}$. For any fixed $u$, nonzero ratios satisfy $r_2 r_3 r_5 = r_1 r_4 r_5 = r_1 r_3 r_5 = r_1 r_2 r_5 = r_1 r_2 r_3 r_4 = 1$. Canceling pairs immediately forces $r_1 = r_2 = r_3 = r_4 =: a$, with $a^4 = 1$ and $r_5 = a^{-2}$. Over any field $K$ where $-1$ has **no square root** (such as $\mathbb{R}$ or $\mathbb{Q}$), $(a^2 - 1)(a^2 + 1) = 0$ forces $a^2 = 1$, hence $r_5 = 1$ and $\prod_{j=1}^5 r_j = a^4 r_5 = 1$ at *every* index $u$—proving entailment in **every finite dimension $d \ge 1$**! Yet over $\mathbb{Q}(i)$ or $\mathbb{C}$ (where $i^2 = -1$), a single $d = 1$ scalar pair
>
> $$T^{(0)} = (1, 1, 1, 1, 1), \qquad T^{(1)} = (i, i, i, i, -1)$$
>
> evaluates every 3-site premise to $i \cdot i \cdot (-1) = 1$ and $\{e_1, e_2, e_3, e_4\}$ to $i^4 = 1$, matching all five premises identically while splitting the target cleanly as $Z(T^{(0)}) = 1 \neq -1 = Z(T^{(1)})$!

### Calm Valleys and Sheer Algebraic Cliffs

Before we discovered undecidability, we explored a huge atlas of small tensor networks hoping to find a clean, computable rule for the **minimum separating bond dimension** $d_{\min}$—the smallest matrix size $d$ where a non-entailing network first breaks. If $d_{\min}$ always had a computable upper bound in terms of the graph size, then partial-scope causal identifiability would be decidable!

What we found instead looked like a Swiss mountain range: **enormous flat valleys** of cutoff $1$ and $2$, followed by **sheer, vertical algebraic cliffs**.

First, the calm valleys—certified across *billions* of premise suites:

- **All $524{,}288$ ($2^{19}$) separate-hub $\Theta(2,2,2)$ suites** `[Lean]` (Module #137): Using a Lean-formalized **Kronecker pencil decomposition** (splitting any matrix pencil $M_0 + \lambda M_1$ into elementary Jordan and minimal-index blocks), every failing suite separates at **cutoff $1$ over $\mathbb{C}$** and **cutoff $2$ over $\mathbb{R}$** ($512{,}530$ entail, $11{,}742$ fail at $\mathbb{R}$-dim $1$, and $16$ need $\mathbb{R}$-dim $2$).
- **All $4{,}294{,}967{,}296$ ($2^{32}$, 4.29 billion!) separate-hub 4-arm $\Theta(2,2,2,2)$ suites** `[Lean]` (Module #146): Even though the integer-lattice criterion breaks at 4 arms, **every single suite** still collapses to sharp cutoff $2$ over $\mathbb{R}$ and $\mathbb{C}$ (arbitrary singular maps included!), certified inside Lean's kernel via a $14{,}391$-node orbit tree with zero `native_decide`.
- **$99.9999854\%$ of all $1.162 \times 10^9$ singular $\Theta(3,3,2)$ suites ($99.9999988\%$ in char $2$!)** `[Lean]` + `[Paper + Exact-Comp]`: Our **Dimension-Free Nilpotent Bridge Theorem** (Module #152)—whenever $(M_x - M_y)^2 = 0$, trace agrees in every dimension over every field!—plus its $K$-layer generalization $(M_x - M_y)^K = 0$ and $100$ exact integer witnesses closed $1{,}162{,}261{,}297$ of $1{,}162{,}261{,}467$ suites, leaving just $170$ suites ($44$ orbits) over $\mathbb{R}$ and $14$ suites ($5$ orbits) in characteristic $2$.

Then, just one step outside those valleys, sheer algebraic cliffs drop away:

- **First Sharp $2 \to 3$ Jumps:** Five-arm $\Theta(2,2,2,2,2)$ has a 7-premise suite that entails for all $d \le 2$ (arbitrary singular maps) and breaks sharply at **$d = 3$** ($1 \neq 0$) `[Lean]` (Module #139). Likewise, the exotic mixed $\Theta(2,2,2)$ orbit $\{15,19,20,27,29,30\}$ has a $\{-1, 0, +1\}$ width-$3$ witness ($3 \neq -3$, Module #152 `[Lean]`) paired with an exhaustive Kronecker pivot-tree ruling out $d \le 2$ over $\mathbb{C}$ `[Paper + Exact-Comp]`.
- **The Unconditional No-Width-3 Spectral Gap ($d_{\min}(P) \neq 3$):** Given any finite set of cycle lengths $P \subset \mathbb{N}_{\ge 1}$, what is the smallest matrix size $d$ admitting $X^0, X^1 \in M_d(\mathbb{C})$ with $(X^0)^p \sim (X^1)^p$ for all $p \in P$ yet $\operatorname{tr}(X^0) \neq \operatorname{tr}(X^1)$? Module #155 `[Lean]` (`no_width3_spectral_gap_complex`) proves **$d_{\min}(P)$ is NEVER $3$**: either $P$ splits into two parts each with $\gcd > 1$ ($d_{\min} \le 2$), or $d_{\min}(P) \ge 4$ unconditionally—attained sharply at $d = 4$ on $P_1 = \{6, 10, 14, 15, 21, 35\}$ over $\mathbb{Q}(\zeta_{30})$!
- **Borromean Entanglement, $Q_8$, and Baer's Odd-Order Collapse:** Can a 3-arm $\Theta$ network be *Borromean*—dropping *any* arm forces entailment, yet all three arms together still separate? Module #153 `[Lean]` built the first Borromean $1 \to 2$ jump on $\Theta(5,5,5)$ using the quaternion group $Q_8$ at shape $(1, 2, 2)$ over $\mathbb{Z}[i]$ (gap $4i$). Why can't odd extraspecial $p$-groups like $3^{1+2}$ give Borromean $d = 3$? Round 20c `[Paper + Exact-Comp]` proved **Baer's Odd-Order Collapse**: in any odd-order class-$2$ nilpotent group, $x \oplus y:= x y [x, y]^{-1/2}$ turns the group abelian while preserving every subgroup, collapsing it back to $d = 1$ ($Q_8$ uniquely escapes because $2$ is not invertible mod $2$). Smashing past $d = 2$ required a prime-cycle Borromean lift on $\Theta(10, 10, 3)$ from primes $(2, 3, 5)$ forcing $\min(d_1, d_2) \ge 4$ for arbitrary singular separators (sharp at $(4, 4, 1)$, generalizing to $d = 2^{m-1}$ `[Paper + Exact-Comp]`).
- **Super-Polynomial Prime-Power Growth:** Winding coprime prime cycles around an $(L + 1)$-node Markovian cycle forces $d_{\min}(n) \ge 2^{\Omega(\sqrt{n / \log n})}$ `[Lean]`, while coprime spectral balance drives sharp jumps $2 \to 4$ on $\Theta(10,10,10)$ and $4 \to 8$ on $\Theta(17,17,17)$ `[Lean]` (Module #150).

| Network Family / Topology | Sharp Cutoff $d_{\min}$ | Status | Algebraic Mechanism |
| --- | --- | --- | --- |
| All $524{,}288$ sep.-hub $\Theta(2,2,2)$ | $1$ ($\mathbb{C}$), $2$ ($\mathbb{R}$) | `[Lean]` (#137) | Kronecker pencil + $\mathbb{Z}$-lattice |
| All $2^{32}$ ($4.29$B) 4-arm $\Theta$ | $2$ ($\mathbb{R}$ & $\mathbb{C}$) | `[Lean]` (#146) | $14{,}391$-node kernel orbit tree |
| $99.9999854\%$ singular $\Theta(3,3,2)$ | $2$ ($170$ open; $14$ char $2$) | `[Lean]` + `[Paper + Exact-Comp]` | $K$-layer nilpotence + $100$ int seeds |
| 5-arm $\Theta(2,2,2,2,2)$ & exotic mixed $\Theta$ | $3$ ($\mathbb{R}$ & $\mathbb{C}$) | `[Lean]` (#139, #152) + `[Paper + Exact-Comp]` | First sharp $2 \to 3$ jumps |
| Single-matrix power-trace $P$ | Never $3$ (sharp $4$ on $P_1$) | `[Lean]` (#155) | Unconditional No-Width-3 Spectral Gap |
| Borromean $\Theta(5,5,5)$ & $\Theta(10,10,3)$ | $2$ ($Q_8$) & $4$ (family $2^{m-1}$) | `[Lean]` (#153) + `[Paper + Exact-Comp]` | $Q_8$ escapes Baer; primes $(2,3,5)$ trace |
| Markovian $(L+1)$-cycles | $\ge 2^{\Omega(\sqrt{n/\log n})}$ | `[Lean]` | Super-polynomial prime-power growth |
| **Planar unicyclic 2-ary (tw 2)** | **No computable cutoff!** | `[Lean]` (#154) | **3-Cycle Slofstra LCS Compiler** |

Before climbing to that final undecidability peak in Chapter 7, let's look at the *flip side* of counterexamples: how do you actually **prove** that a tensor-network identity holds across every dimension, even when matrices are singular and rectangular?

---

## 6. Proofs Without Subtraction: `{1}`-Inverses, Projective Planes, and an Infinite Semigroup Wall

Suppose someone hands you three matrices $(U, M, W)$ in a chain—the exact tensor network of a 3-node causal chain $A \to B \to C$—and tells you that Alice and Bob agree on $UM$, on $M$, and on $MW$. Do they have to agree on the full product $UMW$?

If $M$ is an invertible square matrix, the proof takes half a second:

$$U_1 M_1 W_1 \;=\; (U_1 M_1)\, M_1^{-1}\, (M_1 W_1) \;=\; (U_2 M_2)\, M_2^{-1}\, (M_2 W_2) \;=\; U_2 M_2 W_2.$$

Wait—what if $M$ is **singular** ($\det M = 0$) or **rectangular** (say, $3 \times 2$, because variable $A$ has three categories and variable $B$ has two)? Then $M^{-1}$ does not even exist! You might worry that the proof collapses completely.

It doesn't—thanks to one of the most underrated gems of elementary linear algebra: a **`{1}`-generalized inverse** (also called a von Neumann regular inverse). Given *any* $m \times n$ matrix $M$ over *any* field—square or rectangular, full-rank or rank-$1$, real or finite-field—there always exists an $n \times m$ matrix $G$ satisfying the single sandwich equation

$$M G M \;=\; M.$$

Look at what happens when you replace $M^{-1}$ by *any* `{1}`-inverse $G$ of $M:= M_1 = M_2$:

$$U_1 M_1 W_1 \;=\; U_1 (M_1 G M_1) W_1 \;=\; (U_1 M_1)\, G\, (M_1 W_1) \;=\; (U_2 M_2)\, G\, (M_2 W_2) \;=\; U_2 (M_2 G M_2) W_2 \;=\; U_2 M_2 W_2.$$

Not a single determinant, not a single squareness requirement, not even a single minus sign! Let's watch this sandwich work on a concrete singular matrix where ordinary inversion crashes.

> **Concrete `{1}`-Inverse Sandwich on a Singular Rank-1 Matrix** (Unified Paper I, Example 7.5): Take the singular rank-$1$ matrix $M = \bigl(\begin{smallmatrix} 1 & 2 \\ 2 & 4 \end{smallmatrix}\bigr)$ ($\det M = 0$, so $M^{-1}$ does not exist), and give Alice and Bob two *completely different* outer pairs:
>
> $$U_1 = \begin{pmatrix} 1 & 1 \\ 2 & 0 \end{pmatrix},\quad U_2 = \begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}, \qquad W_1 = \begin{pmatrix} 3 & 0 \\ 1 & 2 \end{pmatrix},\quad W_2 = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}.$$
>
> Direct multiplication checks that both worlds induce identical premises despite disagreeing on both $U$ and $W$: $U_1 M = U_2 M = \bigl(\begin{smallmatrix} 3 & 6 \\ 2 & 4 \end{smallmatrix}\bigr)$ and $M W_1 = M W_2 = \bigl(\begin{smallmatrix} 5 & 4 \\ 10 & 8 \end{smallmatrix}\bigr)$. Now pick the ultra-sparse `{1}`-inverse $G = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$ (or the Moore–Penrose pseudoinverse $G^+ = \tfrac{1}{25}\bigl(\begin{smallmatrix} 1 & 2 \\ 2 & 4 \end{smallmatrix}\bigr)$—both satisfy $M G M = M$!). Multiplying $(U_1 M)\, G\, (M W_1)$ gives
>
> $$\begin{pmatrix} 3 & 6 \\ 2 & 4 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}\begin{pmatrix} 5 & 4 \\ 10 & 8 \end{pmatrix} \;=\; \begin{pmatrix} 15 & 12 \\ 10 & 8 \end{pmatrix} \;=\; U_1 M W_1 \;=\; U_2 M W_2.$$
>
> Even though neither $U$ nor $W$ can ever be recovered individually, the hidden singular mediator $M$ vanishes cleanly in one line!

Our cleanest syntactic proof system for tensor networks, **`GenInvTNEq`**, builds an entire calculus around just **three axioms**: (1) rearranging sums and products (Fubini/commutativity), (2) swapping any premise patch from World $0$ to World $1$, and (3) inserting or collapsing a `{1}`-inverse sandwich $M \leftrightarrow M G M$ on the original wire labels—using **zero subtraction** and **zero fresh wire labels**.

How much of causal inference and tensor algebra can three subtraction-free axioms conquer? Far more than anyone expected:

- **Strict 12-Level & Duplication Hierarchies:** Inside `GenInvTNEq`, inserting nested sandwiches builds a strict 12-level proof-theoretic hierarchy (plus an infinite bounded-arity hierarchy `[Lean]`), and its $K$-duplication rule (`DupBlockOpSwap`) gives an exact algebraic home for the Copy Lemma and Quantum/Causal Inflation techniques!
- **Massive Complete Compilations `[Lean]`:** Pure fixed-leg `GenInvTNEq` automatically compiles **100% of all $512{,}530$** entailing separate-hub $\Theta(2,2,2)$ families (Module #142), **100% of all $2^{32}$** separate-hub 4-arm $\Theta$ families (Module #148), **100% of all $24{,}770$** crossing $C_3 \vee C_4$ menus (Module #151), and every entailing cycle and closed-lobe figure-eight (Module #140).
- **Projective Planes & Matroid Rigidity ($\mathbb{R}P^2$, Fano, and Non-Fano):** Can classical topological torsion (like the real projective plane $\mathbb{R}P^2$, whose homology has 2-torsion) or matroid obstructions (like the Fano plane $F_7$, representable only in characteristic $2$, versus the Non-Fano plane $F_7^-$, representable only in characteristic $\neq 2$) break all-field tensor rigidity? Remarkably, **all three collapse to unconditional all-field rigidity**:
  - On the full 15-wire complete graph $K_6$ carrying the 6-vertex triangulation of $\mathbb{R}P^2$, just **5 faces** $\{012, 034, 124, 452, 341\}$ compile into a literal **340-step pure fixed-leg `GenInvTNEq` proof** (1 split on site $0$, 8 flips, zero subtraction `[Paper + Exact-Comp]`), closing all $15$ $A_5$-orbits over every field!
  - On full 21-wire $K_7$, the Fano plane $F_7 \cup \{0123\}$ closes via a 17-flip 1-block `{1}`-inverse proof `[Paper + Exact-Comp]`.
  - Deleting the 7th Fano line $\{2,4,5\}$ to form the **Non-Fano plane $F_7^- \cup \{0123\}$** breaks all $119$ 1-block `{1}`-inverse expansions and all $21$ single-wire cuts—yet cutting **4 wires / 2 hyperedges** yields an explicit $16 + 16$-flip 2-copy square-zero nilpotent bridge $(M_x - M_y)^2 = 0$, proving Non-Fano unconditionally **all-field rigid** across all $12/12$ minimal extensions `[Lean]` (Module #155, `nonFano_0123_entails_allFields`)!

> **The Characteristic-2 Frobenius Surprise: Suite `(1025, 44068)`** (`[Lean]` Module #155, `char2_vs_charZero_connected_separator`; Unified Paper II, Example 11.4). If $\mathbb{R}P^2$, Fano, and Non-Fano all collapse to all-field rigidity, can a connected exact-boundary tensor network *ever* tell characteristic $2$ apart from characteristic $0$?
>
> **Yes!** In any field of prime characteristic $p$, the Freshman's Dream $(a + b)^p = a^p + b^p$ implies the **Frobenius Trace Bridge**: whenever $M_x^p = M_y^p$,
>
> $$\operatorname{tr}(M_x)^p \;=\; \operatorname{tr}(M_x^p) \;=\; \operatorname{tr}(M_y^p) \;=\; \operatorname{tr}(M_y)^p \;\implies\; \operatorname{tr}(M_x) \;=\; \operatorname{tr}(M_y).$$
>
> On the connected 7-site, 8-wire graph $\Theta(3,3,2)$, the **8-premise** suite `(1025, 44068)` ($2$ left-hub + $6$ right-hub premises) has a **4-flip** proof of $M_\emptyset^2 = M_{\{A_1\}}^2$ across wire $e_3 = (L, B_1)$—so by the Frobenius Trace Bridge, it **entails unconditionally in every characteristic-$2$ field** across all dimensions and arbitrary singular maps! Yet an explicit width-$2$ integer witness matches all $8$ premises with zero residual over $\mathbb{Z}$ while evaluating the closed trace to
>
> $$Z_0 \;=\; -1 \;\neq\; +1 \;=\; Z_1 \qquad (Z_0 - Z_1 = -2),$$
>
> breaking entailment over $\mathbb{Q}, \mathbb{R}, \mathbb{C}$, and every odd prime field $\mathbb{F}_3, \mathbb{F}_5, \dots$, while collapsing to $-1 \equiv +1 \pmod{2}$ over $\mathbb{F}_2$! Altogether, $55$ of our $100$ exact integer $\Theta(3,3,2)$ witnesses are genuine characteristic-$2$ vs. characteristic-$\neq 2$ separators `[Paper + Exact-Comp]`.

Now ask a razor-sharp foundational question about `GenInvTNEq`: *Can zero-subtraction `{1}`-inverses plus cyclic trace prove every dimension-free matrix law—in particular, our square-zero nilpotent bridge $(X - Y)^2 = 0 \Rightarrow \operatorname{tr}(X) = \operatorname{tr}(Y)$?*

Rewrite $(X - Y)^2 = 0$ without a single minus sign by strengthening it to the pure semigroup equations $X^2 = YX$ and $Y^2 = XY$ (notice $(X - Y)^2 = X^2 - XY - YX + Y^2 = 0$ immediately!):

$$X^2 = Y X, \qquad Y^2 = X Y \qquad \stackrel{?}{\Longrightarrow} \qquad \operatorname{tr}(X) = \operatorname{tr}(Y).$$

Because `GenInvTNEq` uses only multiplication, cyclic trace, and `{1}`-inverses $M G M = M$, any proof in `GenInvTNEq` must hold in *every* von Neumann regular semigroup with a cyclic trace—even over the **Boolean semiring** $\mathbb{B} = (\{0, 1\}, \vee, \wedge)$ where $1 + 1 = 1$ and subtraction does not exist! That opened the door to one of our sharpest surprises: a dramatic split between *finite* and *infinite* regular semigroups.

> **Worked Example 5 (The $4 \times 4$ Boolean Obstruction & the Infinite Regular Semigroup Wall).** (Unified Paper II, Example 6.4 & Theorem 6.6; Module #151 `[Lean]` + Round 20a `[Paper + Exact-Comp]`.)
>
> **Step 1 — A $4 \times 4$ Boolean obstruction to depth-$1$ proofs `[Lean]`:** Work over Boolean matrices $M_4(\mathbb{B})$ (matrix multiplication with logical OR $\vee$ and AND $\wedge$, and Boolean trace $\operatorname{tr}_{\mathbb{B}}(A):= \bigvee_i A_{ii}$). Consider the verified $4 \times 4$ matrices from Module #151 (`boolCounterexample_4x4`):
>
> $$X_4 = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 1 & 0 & 1 & 0 \\ 0 & 1 & 0 & 1 \\ 1 & 1 & 1 & 0 \end{pmatrix}, \qquad Y_4 = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 1 & 1 & 0 & 1 \\ 1 & 1 & 1 & 1 \end{pmatrix}.$$
>
> Boolean multiplication checks $X_4^2 = Y_4 X_4$ and $Y_4^2 = X_4 Y_4$ identically, yet the diagonal traces split:
>
> $$\operatorname{tr}_{\mathbb{B}}(X_4) = 0 \vee 0 \vee 0 \vee 0 = 0 \;\neq\; 1 = 0 \vee 0 \vee 0 \vee 1 = \operatorname{tr}_{\mathbb{B}}(Y_4)!$$
>
> All three matrices $X_4$, $Y_4$, and $X_4 Y_4$ possess Boolean `{1}`-inverses—so $(X_4, Y_4)$ destroys every depth-$1$ zero-subtraction proof! Why doesn't it destroy *all* depths? Because $X_4^2$ fails to have a Boolean `{1}`-inverse (at the single $(3, 2)$ entry, $0$ vs. $1$)!
>
> **Step 2 — No *finite* regular semigroup can break ALL depths `[Paper + Exact-Comp]`:** In fact, we proved a 6-line *Finite Regular Semigroup No-Go Theorem*: in any **finite** von Neumann regular semigroup with cyclic trace, iterating $\operatorname{tr}(x) = \operatorname{tr}(x^{m+1} g_m)$ eventually lands on idempotents $e_x = x^m$ and $e_y = y^m$, forcing $\operatorname{tr}(x) = \operatorname{tr}(y)$!
>
> **Step 3 — An *infinite* regular Boolean semigroup smashes ALL depths at once `[Paper + Exact-Comp]`:** Move to Boolean relations $\mathcal{B}(\mathbb{N})$ on the natural numbers $\mathbb{N}$ with cyclic fixed-point trace $\operatorname{tr}(R):= \mathbf{1}[\exists k,\, k \in R(k)] \in \{0, 1\}$. Pair the standard right/left shifts $S, S^*$ with two perturbed shifts acting on $\{0, 1, 2\}$:
>
> $$\begin{aligned}
            X:\;\; & 0 \mapsto \{1, 2, 3\},\;\; 1 \mapsto \{0, 2, 3\},\;\; 2 \mapsto \{1, 3\},\;\; k \mapsto \{k-1\}\;\; (k \ge 3), \\
            Y:\;\; & 0 \mapsto \{0, 1, 2, 3\},\;\; 1 \mapsto \{0, 2, 3\},\;\; 2 \mapsto \{1\},\;\; k \mapsto \{k-1\}\;\; (k \ge 3).
            \end{aligned}$$
>
> Look at $0$: under $X$, $0 \notin X(0)$ (and no $k$ maps to itself), so $\operatorname{tr}(X) = 0$; under $Y$, $0 \in Y(0)$, so $\operatorname{tr}(Y) = 1$! Yet $X^2 = YX$, $Y^2 = XY$, and via a 4-element commuting idempotent chain $E_0 \le E_1 \le E_2 \le E_3$, **every single word $R$ in the infinite subsemigroup $\mathcal{S} = \langle X, Y, S, S^* \rangle$ has an explicit bicyclic `{1}`-inverse $(S^*)^q S^p \in \mathcal{S}$!** Thus zero-subtraction `{1}`-inverses plus cyclic trace are unconditionally incomplete at *all* depths $d \in \mathbb{N}$!

That infinite semigroup wall was already an astonishing proof-theoretic discovery—and it hinted at something far bigger looming just ahead. What if *not even adding subtraction, polynomials, or any finite set of rules at all* could ever be complete?

---

## 7. Quantum Magic Squares and Undecidability (Closing Goal 2B at Treewidth 2)

Now play a famous $3 \times 3$ puzzle by N. David Mermin and Asher Peres (1990)—the **Mermin–Peres Quantum Magic Square**. Try filling nine cells $x_0, \dots, x_8$ with numbers from $\{+1, -1\}$ so that each of the three rows and the first two columns multiply to $+1$, while the **third column multiplies to $-1$**. With scalars this is impossible: multiplying all three rows gives $+1$, while multiplying all three columns gives $-1$.

Now allow **$d \times d$ matrices** satisfying $x_j^2 = I_d$, where matrices sharing a row or column commute and $\pm 1$ means $\pm I_d$. Suddenly a solution appears at **$d = 4$**! Using the real integer matrices $X = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$, $Z = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\bigr)$, and $J_2:= XZ = \bigl(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr)$, the nine $4 \times 4$ Pauli tensor products in Figure 6 satisfy every row and column rule—because $XZ = -ZX$ sneaks the minus sign into column 3 without disturbing any row!

> *[Tufte SVG Diagram in HTML edition: The 3 by 3 Mermin-Peres Quantum Magic Square showing classical impossibility versus 4 by 4 Pauli matrix solution.]*
>
> **Figure 6.** The Mermin–Peres $3 \times 3$ Quantum Magic Square—the simplest nontrivial binary Linear Constraint System (LCS). Impossible with ordinary $\pm 1$ scalars, it opens a $4 \times 4$ real integer orthogonal matrix solution where $J = -I_4 \neq I_4$. Slofstra's landmark theorem shows that deciding whether an arbitrary binary LCS admits *any* finite-dimensional matrix solution with $\rho(J) \neq I_d$ is undecidable.

Notice what the Mermin–Peres magic square actually is: a **binary Linear Constraint System (LCS)** $\mathcal{L}$, i.e., a finite list of equations over $\mathbb{F}_2$ (written multiplicatively with variables $x_j^2 = 1$ and a central sign generator $J$ with $J^2 = 1$, where variables in the same equation commute). Its *solution group* $\Gamma(\mathcal{L})$ is the group generated by those symbols subject to the equations. Asking whether $\mathcal{L}$ has a finite-dimensional quantum/matrix solution is literally asking: *Does there exist a finite-dimensional representation $\rho: \Gamma(\mathcal{L}) \to \mathrm{GL}_d(\mathbb{C})$ with $\rho(J) \neq I_d$?*

In his landmark 2019 paper (Corollary 1.4; see also 2020), William Slofstra proved a bombshell theorem connecting quantum information and geometric group theory: **deciding whether a finite binary LCS $\mathcal{L}$ has a finite-dimensional matrix solution with $\rho(J) \neq I_d$ is undecidable** (and its complement—"does every finite-dimensional representation force $\rho(J) = I_d$?"—lies in **$\Pi_1^0$**, co-recursively enumerable yet undecidable!).

Now you can see the dream of **Goal 2B**: if we can build a computable compiler that turns *any* binary LCS $\mathcal{L}$ into a partial-scope tensor network $G(\mathcal{L})$ (and thus, by Goal 2A, into a finite semi-Markovian causal diagram!) such that $G(\mathcal{L})$ entails *if and only if* every finite-dimensional representation of $\Gamma(\mathcal{L})$ forces $\rho(J) = I_d$, then partial-scope causal identifiability immediately inherits Slofstra's undecidability!

### The Planar Treewidth-2 3-Cycle Compiler $G(\mathcal{L})$

For months, every natural way of compiling $\mathcal{L}$ into a tensor network crashed into a brick wall. The instinctive idea was to put a "subgroup indicator tensor" on each hub vertex. Module #153 and Rounds 20c–21a proved that *every* subgroup-invariant multi-hub compiler—parallel arms, series hubs, star scopes, GHZ-parity hubs, copy-spider hyperedges, even 2D Kitaev plaquettes—is mathematically doomed to fail soundness!

The breakthrough in **Module #154** (`Causality.TCGoal2BUndecidability` `[Lean]`) came from throwing away subgroup-invariant hubs completely and building an astonishingly minimal graph: **a single triangle of three hubs $H_0, H_1, H_2$, each wearing a fan of degree-$1$ selector leaves!**

> *[Tufte SVG Diagram in HTML edition: The Planar Treewidth-2 3-Cycle Boolean-Cube Compiler G(L) with three hubs H0, H1, H2 and disjoint left and right leaf fans.]*
>
> **Figure 7.** The Planar Treewidth-2 3-Cycle Boolean-Cube Compiler $G(\mathcal{L})$ (Module #154). Just three hubs in a triangle—no hyperedges of arity $\ge 3$, planar, unicyclic, treewidth $2$—decorated with $m = 2(n-1)$ degree-$1$ selector leaves per hub. Flipping subsets of leaves inside connected tree premises directly enforces arbitrary matrix equations $A_a B_b = A_c B_d$ of a Slofstra LCS!

Look how wonderfully simple Figure 7 is. Each leaf $\ell$ attached to hub $H_i$ acts like a single light switch: in World $0$ it plugs in vector $v_\ell^{(0)}$; in World $1$ it plugs in vector $v_\ell^{(1)}$. Switching on any subset $w$ of leaves at hub $H_i$ collapses that hub down to a matrix $M^{(i)}(w)$ connecting its two cycle wires!

Given a binary LCS $\mathcal{L}$ on symbols $\Sigma = \{E, J, x_1, \dots, x_k\}$ (padded to size $n \ge 4$), we attach $m = 2(n - 1)$ leaves to each hub, split into two completely disjoint halves $L^{(i)}$ and $R^{(i)}$. Every symbol $s \in \Sigma$ gets two codewords: a **low codeword** $w_i^-(s) \subseteq L^{(i)}$ (at most $1$ leaf switched on, with $w_i^-(E) = \emptyset$) and a **high codeword** $w_i^+(s)$ (all leaves on except at most $1$ in $R^{(i)}$, rigged so that all-leaves-on selects $J$ at $H_0$ and $E$ at $H_1$ and $H_2$). Because $L^{(i)}$ and $R^{(i)}$ are disjoint, $w_i^-(a) \subseteq w_i^+(c)$ for *every* pair of symbols $(a, c)$! Flipping the difference set of leaves inside a connected two-hub tree premise directly enforces the exact matrix equations

$$A_a B_b \;=\; A_c B_d \quad\text{on }(H_0, H_1), \qquad B_E C_s \;=\; B_s C_E \quad\text{on }(H_1, H_2), \qquad C_E A_s \;=\; C_s A_E \quad\text{on }(H_2, H_0),$$

while all-World-$0$ evaluates to $Z(T^{(0)}) = \operatorname{tr}(A_E B_E C_E)$ and all-World-$1$ evaluates to $Z(T^{(1)}) = \operatorname{tr}(A_J B_E C_E)$!

Now watch why **both halves** of the reduction work so cleanly—and why we needed *three* hubs instead of two:

1. **Half 1 — Soundness over EVERY field and ARBITRARY singular/rectangular matrices (`threeCycle_soundness` `[Lean]`):** Normally, singular or rectangular matrices ruin group encodings because you cannot divide by $A_E$ when $A_E$ is not invertible! In fact, Module #154 explicitly proves that a 2-hub design fails: a $2 \times 2$ singular bypass (`twoHub_singular_bypass`) and a $4 \times 4$ nilpotent bypass (`externalM_nilpotent_bypass`) both slip past two hubs! Adding the **third hub $H_2$** annihilates every singular and nilpotent ghost in *six lines of pure linear algebra*:
  - Form the square endomorphisms $\Phi_s:= A_s B_E C_E$ around the triangle, and set $\mathcal{E}:= \Phi_E = A_E B_E C_E$.
  - Use the $(H_2, H_0)$ and $(H_1, H_2)$ transport rules to slide symbols around the triangle:

    $$\Phi_a \Phi_b \;=\; A_a B_E (C_E A_b) B_E C_E \;=\; A_a (B_E C_b) A_E B_E C_E \;=\; (A_a B_b) C_E \mathcal{E}.$$

    Every relation $A_a B_b = A_c B_d$ immediately turns into $\Phi_a \Phi_b = \Phi_c \Phi_d$, with $[\mathcal{E}, \Phi_s] = 0$ and $\Phi_s^2 = \mathcal{E}^2$!
  - Apply **Fitting's Lemma**—a classic undergraduate linear-algebra fact stating that for any linear operator $\mathcal{E}$ on a finite-dimensional vector space $K^N$, the space splits cleanly into two $\mathcal{E}$-invariant blocks $K^N = V_0 \oplus V_{\mathrm{inv}}$, where $\mathcal{E}$ is *nilpotent* ($\mathcal{E}^N = 0$) on $V_0$ and *invertible* on $V_{\mathrm{inv}}$! Both blocks are preserved by every $\Phi_s$:
    - On the **nilpotent block $V_0$**: since $\mathcal{E}^N|_{V_0} = 0$ and $\Phi_J^2 = \mathcal{E}^2$, we get $\Phi_J^{2N}|_{V_0} = 0$—so *both* $\Phi_J$ and $\mathcal{E}$ are nilpotent and have **trace $0$** over every field $K$!
    - On the **invertible core $V_{\mathrm{inv}}$**: dividing by the invertible operator $\mathcal{E}|_{V_{\mathrm{inv}}}$ defines a genuine finite-dimensional **invertible** representation $\rho(s):= (\mathcal{E}|_{V_{\mathrm{inv}}})^{-1} (\Phi_s|_{V_{\mathrm{inv}}})$ of $\Gamma(\mathcal{L})$! If $\Gamma(\mathcal{L})$ has no finite-dimensional rep with $\rho(J) \neq I$, then $\rho(J) = I \implies \Phi_J|_{V_{\mathrm{inv}}} = \mathcal{E}|_{V_{\mathrm{inv}}}$.
  - Summing the traces across both blocks forces $Z(T^{(1)}) = \operatorname{tr}(\Phi_J) = \operatorname{tr}(\mathcal{E}) = Z(T^{(0)})$ unconditionally!
2. **Half 2 — Completeness via the 6-Weight-Class Sparse Hub Table (`threeCycle_completeness` `[Lean]`):** Conversely, suppose $\Gamma(\mathcal{L})$ *does* have a finite-dimensional representation $\rho: \Gamma(\mathcal{L}) \to \mathrm{GL}_d(K)$ ($\mathrm{char}(K) = 0$) with $\rho(J) \neq I_d$ (hence $\operatorname{tr}(\rho(J)) \neq d$ since $\rho(J)^2 = I_d$ has eigenvalues $\pm 1$, at least one equal to $-1$!). How do we populate the $2^m$ entries of hub tensor $H_i(w)$ without premises colliding? We leave almost the entire cube equal to $0$, populating $H_i(w)$ **only** at the six Hamming weights $|w| \in \{0, 1, 2, m-2, m-1, m\}$! Because $n \ge 4 \implies m = 2(n - 1) \ge 6$, those six cardinalities satisfy

  $$0 \; < \; 1 \; < \; 2 \; < \; m - 2 \; < \; m - 1 \; < \; m,$$

  so they are **strictly pairwise distinct**—zero collisions! Every homogeneous LCS relation $(a, b, c, d)$ obeys $[a, c] = [b, d] = 1$, making the left and right gauge factors cancel identically on every single open leaf tuple across every premise, while $Z(T^{(0)}) = \operatorname{tr}(I_d) = d \neq \operatorname{tr}(\rho(J)) = Z(T^{(1)})$!

Before trusting any formal undecidability proof, a skeptical mathematician should always ask: *"Wait—how do I know your encoding `slofstraToPGCode` isn't accidentally vacuous, mapping everything to TRUE or everything to FALSE?"* To answer that head-on, we wrote an end-to-end machine-checked **Anti-Vacuity Audit** inside Lean 4!

> **Worked Example 6 (Lean Anti-Vacuity Audit: 42-Vertex TRUE vs. 126-Vertex FALSE).** In `Causality/R21/Goal2BAntiVacuityAudit.lean` `[Lean]` (Unified Paper II, Example 13.7), our primitive-recursive compiler `slofstraToPGCode` compiles two concrete binary linear constraint systems all the way down to explicit finite semi-Markovian causal ADMGs (via Module #140's owned-district ADMG bridge) and proves both opposite verdicts inside Lean's kernel:
>
> - **Positive instance (`u2Code` $\implies$ 42-vertex planar ADMG, `PGIdentifiable` = TRUE):** Take the 1-variable ($k = 1$) inconsistent 2-constraint LCS with $x_0 E = E \cdot E$ and $x_0 E = E \cdot J$ (forcing $x_0 = 1$ and $x_0 = J$, hence $J = 1$ in every representation). Padding gives $n = \max(4, 1+2) = 4$, $m = 6$ leaves per hub, and $N = 3 + 18 = 21$ sites/wires, compiling to a **42-vertex, 21-latent** planar ADMG whose causal identifiability predicate is machine-checked **TRUE** (`u2_pgIdentifiableCode_true`).
> - **Negative instance (`merminPeresCode` $\implies$ 126-vertex planar ADMG, `PGIdentifiable` = FALSE):** Take the 9-variable ($k = 9$), 6-equation Mermin–Peres magic square from Figure 6. Here $n = 11$, $m = 20$ leaves per hub, and $N = 3 + 60 = 63$ sites/wires ($109$ connected tree premises), compiling to a **126-vertex, 63-latent** planar ADMG. Plugging the explicit $4 \times 4$ real integer orthogonal Pauli matrices of Figure 6 (`mpMat`, entries in $\{-1, 0, +1\}$) into the 6-weight-class sparse hub table matches every open-leaf tuple across all $109$ premises identically, while separating the global scalar as
>
>   $$Z(T^{(0)}) \;=\; \operatorname{tr}(I_4^3) \;=\; 4 \;\neq\; -4 \;=\; \operatorname{tr}(-I_4) \;=\; Z(T^{(1)}),$$
>
>   certifying `PGIdentifiableCode (slofstraToPGCode merminPeresCode)` is **FALSE** (`merminPeres_pgIdentifiableCode_false`)! And adding just a single 110th premise $[x_0, x_4] = 1$ collapses the magic square to $J = 1$ and flips the entire 126-vertex causal diagram sharply back to **TRUE** `[Paper + Exact-Comp]`!

---

## 8. What Undecidability Means: Gödel Incompleteness, No Cutoffs, and Decidable Islands

Composing Module #154's machine-checked primitive-recursive compiler (`slofstraToPGCode_primrec`, `slofstra_manyOneReducible_pgIdentifiableCode`) with Module #140's owned-district ADMG realization (`owned_PG_iff_hyperTNEntails`), Module #105's computability bridge (`TCUndecidabilityReduction`), Slofstra's undecidability theorem (2019, Cor. 1.4, via the four-step bridge in Unified Paper II), and Tarski–Seidenberg settles **Goal 2B**—knocking down three major foundational questions in a single stroke `[Lean] + [Cited]`:

> **Landmark Theorem (Undecidability in $\Pi_1^0$, No Cutoff, and Gödel Incompleteness — Goal 2B Resolved).** All-finite-domain partial-scope tensor-network entailment `HyperTNEntails` over $\mathbb{C}$, $\mathbb{R}$, and $\mathbb{Q}$—and therefore all-finite-domain partial-scope causal identifiability `PGIdentifiable` on finite semi-Markovian ADMGs—satisfy all three of the following already on **simple planar unicyclic 2-ary graphs of treewidth 2** with connected tree premises:
>
> 1. **No `ID`/`GID`-Style Algorithm Exists (Undecidable in $\Pi_1^0$, `goal2B_of_slofstra`):** There is *no* general algorithm that takes a finite causal diagram $G$, partial-scope studies $\mathcal{D}$, and a target $P(X \mid \mathrm{do}(Y))$ and always halts with the right yes/no answer. (You *can* semi-decide "NO" by enumerating finite-dimensional separating models, so identifiability lies in $\Pi_1^0$, but you can never decide it!)
> 2. **Gödel Incompleteness of Every Sound Proof Calculus (`godel_incompleteness_of_slofstra`):** Every sound, recursively enumerable ($\Sigma_1^0$) proof system—whether Pearl's `do`-calculus, Tian–Shpitser fixing, our zero-subtraction `GenInvTNEq`, `EqGeneralTNGenInvIdentifies`, or even arbitrary polynomial/Gröbner-basis/subtraction-enabled algebraic rules—can only generate a $\Sigma_1^0$ set of theorems. By Post's theorem ($\Sigma_1^0 \cap \Pi_1^0 = \Delta_1^0$), a $\Sigma_1^0$ theorem set can *never* equal an undecidable $\Pi_1^0$ truth set! Thus **every sound r.e. causal calculus is strictly incomplete**: there will always exist true, identifiable partial-scope queries that it can never prove!
> 3. **No Computable Domain-Size Cutoff (`no_computable_cutoff_of_slofstra`):** Relative to Tarski–Seidenberg (`TSOracle`), there is *no* computable function $D(G, \mathcal{D})$ that upper-bounds the smallest alphabet size (or matrix bond dimension) needed to exhibit a counterexample to a non-identifiable partial-scope query. Indeed, if such a computable cutoff $D$ existed, you could decide identifiability simply by checking fixed domains up to $D$ via Tarski–Seidenberg! The smallest separating domain size grows faster than every computable function (like Busy Beaver numbers!).

Does this mean partial-scope causal inference is hopeless in practice? **Not at all!** One of the nicest outcomes of our work is that *both* sides of the cliff are now mapped with surgical precision. Just one step inside the cliff, broad and practically important families remain **completely decidable**—often in polynomial time!

- **All single c-component targets $Q[S]$** `[Lean]`: Purely graphical and polynomial-time over all finite domains (Unified Paper I).
- **All fixed-domain queries `PGIdentifiableOn`** `[Lean]`: Decidable in principle via Carathéodory's latent-alphabet bound plus Tarski–Seidenberg real quantifier elimination.
- **Forests, cycles, all $2^{32}$ separate-hub 4-arm $\Theta$, and 1-long-arm singular $\Theta$** `[Lean]`: Sharp uniform cutoffs ($d \le 2$) and complete pure `GenInvTNEq` compilations.
- **Universal One-Sided ($V = \{1\}$) Invertible 3-Arm $\Theta$ Complex Scalar Collapse (P-time!)** `[Lean]` (Module #155, `universal_oneSided_threeArm_scalar_collapse_complex`, `universal_oneSided_inv_decidable`): Whenever all left-hub relations are trivial ($V = \{1\}$), *every* separate-hub invertible 3-arm $\Theta$—with **zero** connectivity hypotheses, even over infinite groups!—collapses unconditionally to complex width $d = 1$ and is decided in polynomial time by Hermite Normal Form! (And 4-arm one-sided $\Theta$ likewise collapses whenever the 4th arm's quotient is abelian, while still exhibiting a sharp $\mathbb{R}$-vs.-$\mathbb{C}$ gap already on $C_4^3$.)

> *[Tufte SVG Diagram in HTML edition: Decidability phase map contrasting decidable Delta-0-1 islands, the planar treewidth-2 Pi-0-1 undecidability cliff, and the remaining open frontier.]*
>
> **Figure 8.** The global landscape after resolving both Goal 2A and Goal 2B: broad decidable islands on the left, the razor-sharp planar treewidth-2 $\Pi_1^0$ undecidability cliff on the right, and the four genuinely unresolved post-Goal-2B questions below.

Look at the bottom panel of Figure 8: even after both Goal 2A and Goal 2B are closed, four crisp, honest `[Open]` questions remain for future researchers—starting with whether undecidability persists when every vertex has bounded degree $\Delta(G) \le O(1)$, whether the reverse characteristic-$p$ separation ($\mathsf{HyperTNEntails}(\mathbb{R}) \land \neg\mathsf{HyperTNEntails}(\mathbb{F}_p)$) occurs on a connected exact-boundary graph, and what the smallest explicit witness is separating pure `GenInvTNEq` from `HyperTNEntails`!

---

## 9. Inside 44,435 Machine-Checked Lean 4 Theorems & Reading Guide

Writing a 114-page companion monograph series spanning causal graphs, Fourier analysis, matrix pencils, projective planes, Boolean semigroups, and computability theory carries an obvious human hazard: a single dropped sign, an unstated invertibility assumption, or a subtle edge case in a reduction can silently invalidate an entire theorem.

To guarantee that our core architecture has zero silent gaps, we formalized the entire backbone of this theory in **Lean 4 (`v4.36.0` + Mathlib)**: **155 top-level modules** (+ 40 modular subfiles in Rounds 17–21, `7,354` build jobs), containing **44,435 theorems** and **16,424 definitions**. What does our whole-library audit (`ProofAudit.lean`) actually guarantee?

- **`--trust=0`, zero `sorry`, zero `native_decide`, standard axioms only:** Every single theorem—including the $14{,}391$-node orbit cover tree classifying all $4.29$ billion 4-arm $\Theta$ suites and the entire Slofstra-to-`PGCode` undecidability compiler—is checked directly by Lean's small, trusted kernel using *only* the three standard mathematical axioms (`propext`, `Classical.choice`, `Quot.sound`). We banned `native_decide` completely so that no external compiler trust is ever smuggled into a proof.
- **Formalization caught real bugs and actively *strengthened* our theorems!** Verification was not mere bookkeeping—it directly improved the mathematics:
  1. *Repairing Kivva et al. (2022):* While formalizing classical `GID` completeness, Lean caught a genuine counterexample to Appendix B Lemma 2 of Kivva et al. (missing the restriction $Z \notin W$ on a deleted edge $e = (X_1, Z)$—a load-bearing gap used in Proposition 3's necessity proof!). We formalized the 4-node counterexample (`counterexample_kivva_lemma2`) and proved a clean repaired proof of Proposition 3 that needs no edge deletion at all `[Lean]`.
  2. *Upgrading the $k = 5$ Kronecker Theorem to ALL fields:* While formalizing the $k = 5$ Disjoint-Union Kronecker Theorem in Module #152 (`K5DisjointUnionKronecker.lean`), avoiding heavy Jordan-form imports forced us to find a cleaner zero-subtraction proof that unexpectedly upgraded the theorem from algebraically closed fields to **every field `[Field K]` of every characteristic** (`disjointUnion_field_allDim` `[Lean]`)!
  3. *Zero hidden assumptions in Goal 2B:* Proving `threeCycle_soundness` directly over an arbitrary `[Field K]` and arbitrary rectangular matrix dimensions in Lean guaranteed with 100% certainty that no invertibility, squareness, or characteristic-$0$ assumption snuck into our soundness proof!

### Reading Guide: Where to Go Next

Everything in this essay has been organized into two self-contained companion monographs (together with our whole-library Lean 4 specification audit):

| Document | Contents & Headline Results | Verification |
| --- | --- | --- |
| **Unified Paper I** (59 pp) — [`unified_paper_I_identifiability_and_completeness.pdf`](unified_paper_I_identifiability_and_completeness.pdf) | Formalized `ID` & `GID` (+ Kivva Appendix B Lemma 2 counterexample & repair); binary-vs.-ternary phase transition on $G_{\text{phase}}$ & pure DAG $G_{\text{markov}}$; all-domain c-factor completeness (settling GID-PO for $Q[S]$); fixed-domain Carathéodory bound & minimum-cost design; Walsh–Hadamard lift; fixed-domain Cauchy–Schwarz, CHSH ($2 < 3$), & singleton obstructions; and the **Unconditional Semantic Tensor-Network Characterization of Goal 2A** (Module #133, 4-vertex witness $257/1024 \neq 129/512$), with 8 worked examples. | `[Lean]` Modules #1–#135 |
| **Unified Paper II** (55 pp) — [`unified_paper_II_calculi_cutoffs_undecidability.pdf`](unified_paper_II_calculi_cutoffs_undecidability.pdf) | Fixed-leg zero-subtraction `GenInvTNEq` calculus, 12-level hierarchy, & pure compilation atlas (all $512{,}530$ $\Theta(2,2,2)$, $2^{32}$ 4-arm $\Theta$, $24{,}770$ $C_3 \vee C_4$, 340-step $K_6$ $\mathbb{R}P^2$, $K_7$ Fano, & Non-Fano $F_7^-$ rigidity); $4 \times 4$ Boolean obstruction, Finite Regular No-Go, & infinite regular semigroup $\mathcal{S} \subseteq \mathcal{B}(\mathbb{N})$; sharp dimension jumps ($2 \to 3 \to 4 \to 8$, No-Width-3 Spectral Gap, Borromean $Q_8$ & $\Theta(10,10,3)$ $2^{m-1}$, Baer collapse, $2^{\Omega(\sqrt{n/\log n})}$); $\mathbb{R}/\mathbb{C}/\mathbb{Q}(i)$ & char-$2$ Frobenius $\Theta$-graph separator `(1025, 44068)`; universal one-sided invertible 3-arm $\Theta$ P-time collapse; and the **Planar Treewidth-2 3-Cycle Slofstra LCS Reduction closing Goal 2B** (Module #154, undecidability in $\Pi_1^0$, no computable cutoff, Gödel incompleteness, & standalone anti-vacuity audit), with 8 worked examples. | `[Lean]` (#56–#155) + `[Paper + Exact-Comp]` |
| **Specification Audit** — [`DEFINITIONS_AUDIT.md`](https://github.com/Appeon-a-Lew/partial-scope-causality/blob/main/DEFINITIONS_AUDIT.md) | Line-by-line transparency audit of every Lean 4 definition (`Graph`, `SEM`, `PGIdentifiable`, `HyperTNEntails`, `GenInvTNEq`, `SlofstraLCS`, `PGIdentifiableCode`), confirming faithful mathematical semantics and zero vacuous encodings. | `[Lean]` `--trust=0` |

A practical question about combining incomplete clinical registries led us straight through causal graphs, a five-line binary-vs.-ternary rank trap, Fourier coin flips that dissolve positivity, an unconditional semantic tensor-network characterization for every causal diagram (Goal 2A), four-billion-case kernel proofs, Borromean quaternions, characteristic-2 Frobenius bridges, and infinite Boolean semigroups—ending at a single planar triangle of leaf switches whose Lean-checked reduction proves partial-scope causal identifiability undecidable in $\Pi_1^0$ and Gödel-incomplete (Goal 2B), backed by 44,435 Lean 4 theorems.
