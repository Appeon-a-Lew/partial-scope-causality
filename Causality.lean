import Causality.Graph
import Causality.SEM
import Causality.QFunction
import Causality.SpanningTree
import Causality.Positivity
import Causality.KivvaCase1
import Causality.KivvaGID
import Causality.HuangValtorta
import Causality.GeneralizedQ
import Causality.PartialScopeCompleteness
import Causality.MarkovianPartialScope
import Causality.SingleInputLatProj
import Causality.PGIDHorizon
import Causality.MultiInputCase4
import Causality.MultiInputSingleCComp
import Causality.TransferCalculus
import Causality.GenericIdentifiability
import Causality.GenericIdentifiabilityCounterexamples
import Causality.TransferCounterexamples
import Causality.GenericCriterion
import Causality.MinCostInput
import Causality.Realisability
import Causality.ColliderLaw
import Causality.RealisabilityR4
import Causality.RealisabilityCerts
import Causality.MultiCComp
import Causality.TCCompleteness
import Causality.FixedDomainDecidable
import Causality.FixedDomainQS
import Causality.TCSupport
import Causality.TCHorn
import Causality.TCHornCerts
import Causality.TCIdentity
import Causality.TCAncestralInputs
import Causality.FixedDomainGeneral
import Causality.TCAmbiguity
import Causality.TCRowSpan
import Causality.TCSigmaOne
import Causality.TCCrossing
import Causality.TCCrossingCore
import Causality.TCGauge
import Causality.TCSigmaOneInduction
import Causality.TCStrata
import Causality.TCSigmaOneDisjunction
import Causality.TCSigmaTwoImpossible
import Causality.TCSingleInputSigmaOne
import Causality.TCBoundaryTheorem
import Causality.TCPolyEvalSpan
import Causality.TCTreeClamping
import Causality.TCADMGDisjunction
import Causality.TCWalkEngine
import Causality.TCSigmaOneCompleteAllDAGs
import Causality.TCBiEdgeDeletion
import Causality.TCLeibnizObstruction
import Causality.TCWalshMultiChar
import Causality.TCADMGExplicitization
import Causality.TCADMGCCompSpan
import Causality.TCADMGSigmaOneComplete
import Causality.TCWalshHyperTrek
import Causality.TCWalshVandermonde
import Causality.TCMCTIncompleteness
import Causality.TCGenMCT
import Causality.TCPlus
import Causality.TCT3MCT
import Causality.TCSwapProj
import Causality.TCFourierObstruction
import Causality.TCFactorSwapProj
import Causality.TCADMGSigmaTwo
import Causality.TCGroupGaugeObstruction
import Causality.TCMultiSplitSwap
import Causality.TCCyclicLRProj
import Causality.TCDiamondFrontier
import Causality.TCCyclic5Separation
import Causality.TCUniversalWalshLift
import Causality.TCDecidabilityFrontier
import Causality.TCTNGenInv
import Causality.TCLevel7Cycle6
import Causality.TCDecidabilityCausalLift
import Causality.TCQuiverComplete
import Causality.TCBranchingBarriers
import Causality.TCDiamondComplete
import Causality.TCMixedQuiverComplete
import Causality.TCTNGenInvL8
import Causality.TCDiamondGeneral
import Causality.TCOpSwapCollapse
import Causality.TCTNGenInvL9
import Causality.TCTNGenInvL10
import Causality.TCBoxShiftGeneral
import Causality.TCTNGenInvL11
import Causality.TCGeneralTNGenInv
import Causality.TCInfiniteHierarchy
import Causality.TCK10Frontier
import Causality.TCGeneralObstructions
import Causality.TCL12Separation
import Causality.TCUniformDomainAndRealAlg
import Causality.TCGrandSynthesis
import Causality.TCDichotomyAndLinearGenInv
import Causality.TCK10K12Resolution
import Causality.TCOverlapBlockE1
import Causality.TCPureCoreCollapse
import Causality.TCSyntacticCoreFieldSound
import Causality.TCSyntacticGraphSeparation
import Causality.TCDupBlockOpSwap
import Causality.TCDiamondDecideExt
import Causality.TCUndecidabilityReduction
import Causality.TCCodeCoverage
import Causality.TCComputabilityRestored
import Causality.TCHorizonComputable
import Causality.TCDiamondCodeCalculus
import Causality.TCDiamondCompleteClasses
import Causality.TCDiamondK4Complete
import Causality.TCHorizonCompleteClasses
import Causality.TCCycleCodeComplete
import Causality.TCDegree2Realification
import Causality.TCGoal2AObstructions
import Causality.TCRealificationAndAffRel
import Causality.TCRankFreeReductions
import Causality.TCAffRelLiftAndDiamondSpan
import Causality.TCForestDecidabilityAndBlockTransfer
import Causality.TCCycleDichotomyAndNestedMarkov
import Causality.TCFeedbackCutAndInterpolation
import Causality.TCGluingAndDepolarizingLift
import Causality.TCPartialDepolAndDoubleTriangle
import Causality.TCSwitchObstructionAndProtectedTriangle
import Causality.TCGoal2AClosureAndSingletonSep
import Causality.TCDoubleTriangleCutoffAndWalshObstruction
import Causality.TCChannelTransferAndProtectedPairs
import Causality.TCGenInvOrbitAndInForestGapB
import Causality.TCTwoPortNoGoAndAbelianCompiler
import Causality.TCErasureGapAClosures
import Causality.TCDAGObsAndOneForkGapB
import Causality.TCMultiPortNoGoAndTheta122
import Causality.TCAllDomainGoal2AComplete
import Causality.TCRationalTransportAndFieldAffRelNoGo
import Causality.TCTheta222AndFigure8ClosedLobes
import Causality.TCPureSyntaxAndCharPCycles
import Causality.TCSeparateTheta222AndMixedWedge
import Causality.TCFieldEquivPointJoinAndSaturatedNoGo
import Causality.TCSharpDimJumpAndFieldSqrtNegOne
import Causality.TCAllCyclesPureSyntaxAndGuardRealization
import Causality.TCOneLongArmCutoffAndPrefixBarriers
import Causality.TCPureTheta222AndIntegralNoGo
import Causality.TCFourArmCutoffAndTheta322Ranks
import Causality.TCTwoLongArmDecidableAndNonabelian
import Causality.TCPureOneSourceAndCharFrontier
import Causality.TCFourArmSharpCutoffAndWedges
import Causality.TCThreeArmA5AndDumbbellBridge
import Causality.TCPureFourArmAndRP2Wheel
import Causality.TCTheta322AndWedgeCutoffs
import Causality.TCMixedWidthJumpsAndCoupledDumbbells
import Causality.TCPureWedgeNilAndRP2Chord
import Causality.TCMixedTheta3AndSingular332Bridge
import Causality.TCDecidabilityBorromeanAndFreeBridge
import Causality.TCGoal2BUndecidability
import Causality.TCOneSidedCollapseCharTwoAndNonFano

/-!
# Causality: Formal Verification of Causal Identifiability & Generalized Q(X, Y) Completeness

Root module importing all 155 top-level modules (plus 10 modular Round 17 subfiles under `Causality.R17.*`, 13 modular Round 18 subfiles under `Causality.R18.*`, 12 modular Round 19 subfiles under `Causality.R19.*`, and 5 modular Round 21 subfiles under `Causality.R21.*`):
- `Causality.Graph`: Semi-Markovian DAGs, ancestors, c-components, topological order, c-forests.
- `Causality.SEM`: Structural causal models, positivity `𝕄⁺(G)`, `Q[S]`, `Q(X, Y) = P_Y(X)`,
  and formal definitions of `Identifiable`, `GIdentifiable`, `PGIdentifiable`, `PGIdentifiableOn`.
- `Causality.QFunction`: Tian's Theorems 1 & 2 (Q-marginalization, c-component factorization,
  telescoping inverse formula under positivity).
- `Causality.SpanningTree`: Spanning trees, bipartite 2-coloring, parity-boundary edge sets.
- `Causality.Positivity`: Kivva et al. (2022) Section 3 counterexample (`2/9 ≠ 5/18`) showing
  unsoundness of ID / do-calculus without positivity.
- `Causality.KivvaCase1`: Kivva et al. (2022) Theorem 1, Case 1 (c-forest construction in `ZMod 4`).
- `Causality.KivvaGID`: Kivva et al. (2022) Theorem 1 (Case 2 Walsh-Hadamard + full Theorem 1),
  bug-free Proposition 3, Proposition 4, and Theorem 2 (soundness & completeness of `GID`).
- `Causality.HuangValtorta`: Huang & Valtorta (2008) soundness, completeness, edge monotonicity,
  c-forest characterization, plus formal counterexample to Lemma 2 of Kivva et al. (2022).
- `Causality.GeneralizedQ`: Research investigation of `Q(X, Y) = P_Y(X)` with `X ∪ Y ⊆ V`:
  algebraic laws, projected c-component factorization, failure of ancestral reduction,
  domain-size phase transition (`Bool` identifiable vs `|W|=2, |T|=3` unidentifiable!),
  and partial-scope completeness lifting.
- `Causality.PartialScopeCompleteness`: Resolution of Cases 3 & 4 for partial-scope `Q(X, Y)`:
  exact domain-cardinality dichotomy (`|W|=1 ∨ |T|≤2 ∨ |S|=1`), uniform binary-vs-ternary
  phase transition (`k ≤ 2`), formal refutation of purely graphical criteria on fixed domains,
  strict separation between everywhere-`𝕄⁺` and generic full-rank identifiability on `Fin 3`,
  universal parent-visibility necessary condition (even on binary domains), latent-projected
  c-component factorization, multi-source horizon `PGID` & quotient soundness, and the 4-level
  strict hierarchy.
- `Causality.MarkovianPartialScope`: Purely Markovian 4-node DAG (`U = Empty`, zero hidden
  confounders) refutation proving the exact domain-cardinality dichotomy, uniform binary-vs-ternary
  transition, refutation of graphical completeness on fixed domains, and everywhere-vs-generic
  ternary separation even without any bidirected edges.
- `Causality.SingleInputLatProj`: Full soundness & completeness for single-input Case 4
  (`PGIdentifiable_single_iff_latProj_ID`), proved via latent-projected Tian telescoping,
  strictly positive Walsh-Hadamard c-forest counterexamples, and depolarizing noisy-channel
  tensor lifting.
- `Causality.PGIDHorizon`: Computable multi-source horizon identifiability test
  `PGID_Horizon : Bool`, full soundness theorem (`PGID_Horizon_sound`), subsumption of `GID`
  (`PGID_Horizon_subsumes_GID`), and executable verified examples (`decide`).
- `Causality.MultiInputCase4`: Definitive refutation of general-target horizon completeness in
  Case 4 (`horizon_incompleteness_case4`) via two minimal 3-node purely Markovian DAG
  counterexamples (`chain3_bridge_identifiable`, `collider3_bilinear_identifiable`) exhibiting
  all-finite-domains linear-operator / bilinear associativity transfer.
- `Causality.MultiInputSingleCComp`: Multi-input single c-component completeness in Case 4
  (formerly Conjecture 6.4, `PGIdentifiable_multi_iff`, for disjoint inputs) via a product of a
  Walsh-Hadamard parent-parity block and one routed hedge block per failing input.
- `Causality.TransferCalculus`: Soundness of the 3-block associativity rule (`r3_PGIdentifiable`)
  and the general hybrid-flip rule (`hg_PGIdentifiable`), incl. a 4-node 5-flip instance.
- `Causality.GenericIdentifiability`: Generic identifiability on fixed finite domains:
  linear-section / left-inverse transfer, bottleneck obstruction, the phase-graph dichotomy
  (`phase_generic_dichotomy`) and the `(|W|,|T|)=(2,3)` joint-linear-system result.
- `Causality.GenericIdentifiabilityCounterexamples`: Exact witnesses on `G_phase`: class-2
  local-but-not-global non-ID at `(2,2,2)`, class-3 non-ID at `(2,≥4)` and `(3,4)`, and the exact
  `|W| = 2` boundary `phase_plusWS_W2_boundary` (pinned ↔ `|T| ≤ 3`).
- `Causality.TransferCounterexamples`: Exact rational 4-node non-identifiability witnesses
  (`g14_not_PGIdentifiable`, collider drop-one / torus / sign-flip families, a rationalised K7 pair).
- `Causality.GenericCriterion`: General fixed-domain criteria: multiplicative perturbation engine,
  general kernel-direction non-ID, linear-fibre / row-space iff, block-linear c-factor form, and the
  collider pencil criterion (`collider_235_pencil_witness`, `collider_223_not_PGIdOn`).
- `Causality.MinCostInput`: Minimum-cost partial-scope input design for `Q[S]`: families reduce to a
  single input (`minCost_family_eq_minCost_single`), role monotonicity, cost lower bounds, polynomial
  special cases, and a verified brute-force optimizer (`goodB_iff`, `optCost_spec`).
- `Causality.Realisability`: District surgery (`surgery_Q`) and realisability for singleton blocks
  (every vertex of every Markovian DAG), root and one-sided bidirected edges, giving hypothesis-free
  linear-fibre iffs (`pinned_iff_kernel_markov`, `pinned_iff_pair`, `pinned_iff_edge`), plus
  counterexamples where realisability fails (`roots_fibre_iff_fails`, `biPath_fibre_iff_fails`).
- `Causality.ColliderLaw`: Collider `W → S ← T` from `{P(S), P_{W,T}(S)}`: almost-everywhere pinning for
  `d_S ≥ d_W + d_T` (`collider_generic_pinned`), rigid non-pinned square-cell witnesses, boundary
  correction at `min(d_W, d_T) = 1`, packaged as `collider_law` / `collider_law_boundary`.
- `Causality.RealisabilityR4`: Precise realisability (`linT`, `LinRealisable`, `pinned_iff_linT`):
  sufficiency for singletons, one-sided edges and the bidirected triangle (`triangle_R4`); necessity via
  root pairs (`not_linRealisable_of_not_clique`, `biPath_linT_iff_false`); CHSH bound (`chsh_bound`);
  split and Verma necessity (`not_linRealisable_of_ancSplitE`, `not_linRealisable_of_verma`).
- `Causality.RealisabilityCerts`: Inverse-function reduction (`ball_of_fderiv_onto`, `linRealisable_near`)
  plus 47 exact kernel-checked realisability certificates (path, triangle, K4, R4 counterexample, phase,
  IV, Bell, and 40 small districts).
- `Causality.MultiCComp`: `Q[S]` for `S` spanning several c-components: identifiable iff every c-component
  has its own good input (`PGIdentifiable_multi_comp_iff`, computable `multiGoodB_iff`); min-cost covering
  with at most k inputs and a verified optimizer (`optCostMulti_spec`).
- `Causality.TCCompleteness`: The transfer calculus as an inductive closure (`TCDerivable`), its soundness
  (`TCIdentifies.sound`), and completeness for every c-factor and every ancestral target
  (`tc_complete_cfactor`, `tc_complete_ancestral_target`).
- `Causality.FixedDomainDecidable`: Carathéodory latent-size bound (`exists_bounded_latent_equiv`) and the
  reduction of fixed-domain identifiability to a universal polynomial sentence over ℝ
  (`PGIdentifiableOn_iff_polySentence_pgBound`); decidability then follows from Tarski–Seidenberg.
- `Causality.FixedDomainQS`: Fixed-domain `Q[S]`: anti-monotonicity in the domain (`PGIdentifiableOn_anti`),
  single-input fixed-domain iff without hidden mediators (`single_PGIdOn_iff_of_no_mediator`), phase-graph
  exact class-3 boundary and minimal families (`phase_plusWS_PGIdOn_iff`, `phase_sub_PGIdOn_iff`).
- `Causality.TCSupport`: Support theory for transfer-calculus completeness: unique minimal support
  (`admissible_iff_Miss_subset`), separation changes every missing table (`separation_changes_Miss`),
  c-factor bridge non-identifiability (`not_PGIdentifiable_of_cfactor_bridge`), and the σ = 1 span criterion.
- `Causality.TCHorn`: Verified, computable derivation checker for the transfer calculus (`run_sound`,
  `checkTCID_sound`, `checkBridge_sound`) and σ = 1 completeness for open-parent targets
  (`sigma_one_complete_openParents`).
- `Causality.TCHornCerts`: 377 + 120 kernel-checked (`decide`) bridge non-identifiability certificates and
  241 TC-identifiability certificates for 3- and 4-node graphs.
- `Causality.TCIdentity`: Identity completeness for the σ = 1 step, its equivalence with σ = 1 completeness
  (`identityComplete_iff_sigma_one_complete`), free-model density (`eq_of_multiAffine_on_grid`), proved base cases.
- `Causality.TCAncestralInputs`: TC is complete for every target when all inputs are ancestral
  (`tc_complete_of_ancestral_inputs`), and TC-identifiability then coincides with Kivva's GID.
- `Causality.FixedDomainGeneral`: Fixed-domain general targets: domain antitonicity (`PGIdentifiableOn_antitone`),
  lifted refutations, the small-domain-only fork identity (`fork_PGIdentifiableOn_iff`), strict certificate rules.
- `Causality.TCAmbiguity`: Constant-rank theorem (`exists_move_of_constRank`), softmax positive parametrisation,
  rank-gap and group-invariance non-identifiability (`not_PGIdentifiable_of_softmax_rank_gt`, `not_PGIdentifiable_of_group`).
- `Causality.TCRowSpan`: Finite-point witnesses for span non-membership, inside boxes of positive models
  (`exists_box_points_not_mem_span`).
- `Causality.TCSigmaOne`, `Causality.TCCrossing`: Span block decomposition, monotonicity of separation, and
  vector-valued finite separation (`exists_finset_not_mem_span_vec`) for the σ = 1 crossing theorem.
- `Causality.TCCrossingCore`: Linear-algebra core of the σ = 1 crossing theorem (`crossing_core`).
- `Causality.TCGauge`: Gauge lemma for vertices summed with at most one live child (`gauge_QXY_eq`), slice,
  root-reweighting and kernel-shift lemmas, and gauge/perturbation non-identifiability (`not_PGIdentifiable_of_gauge`).
- `Causality.TCSigmaOneInduction`: Opening lemma (`PGIdentifiable_insert_of_opening`) and σ = 1 completeness for
  targets whose summed parents are all openable (`sigma_one_complete_openable`).
- `Causality.TCStrata`: Reduction of TC completeness to edge-critical triples (`complete_of_edgeCritical_all`),
  local-independence strata (deletion, eq-slice, product), and stratum-witness non-identifiability.
- `Causality.TCSigmaOneDisjunction`, `Causality.TCSigmaTwoImpossible`, `Causality.TCSingleInputSigmaOne`:
  Single-input σ = 1 disjunction, R4 redundancy (`r4_redundant`), and σ = 2 impossibility on all Markovian DAGs
  (`sigma_two_impossible_DAG`).
- `Causality.TCBoundaryTheorem`, `Causality.TCPolyEvalSpan`, `Causality.TCTreeClamping`, `Causality.TCWalkEngine`:
  Step-1 boundary obstruction dichotomy `(O1)–(O4)` (`boundary_obstruction_dichotomy_orig`), polynomial span
  vanishing, zero-barrier positivity, and universal clamping walk + multi-entry walk engine.
- `Causality.TCSigmaOneCompleteAllDAGs`: **Full σ = 1 completeness (`sigma_one_complete_all_DAGs`) and identity
  completeness (`identityComplete_all_DAGs`) of TC on ALL finite Markovian DAGs of arbitrary size.**
- `Causality.TCADMGDisjunction`: Exact semantic & syntactic σ_c = 1 single-input disjunction on ALL
  semi-Markovian ADMGs (`admg_sigma_one_disjunction_semantic`, `admg_sigma_one_disjunction_TC`).
- `Causality.TCBiEdgeDeletion`: Bidirected-edge deletion monotonicity (`PGIdentifiable_of_delBiEdge`) and
  `(dir + bi)`-critical reduction on ALL semi-Markovian ADMGs (`complete_of_dirBiCritical_all`).
- `Causality.TCLeibnizObstruction`: General-n first-order Leibniz tangent vanishing theorem
  (`leibniz_compat_sum_zero`, `leibniz_tangent_vanishing`).
- `Causality.TCWalshMultiChar`: General-n multi-character `Z_2^r` Walsh-Fourier non-identifiability engine
  (`walshModel_QXY_expand`, `not_PGIdentifiable_of_walsh_torus`, `not_PGIdentifiable_of_walsh_z2`).
- `Causality.TCADMGExplicitization`, `Causality.TCADMGCCompSpan`, `Causality.TCADMGSigmaOneComplete`:
  **Full σ_c = 1 completeness (`admg_sigma_one_complete_all`) of TC on ALL finite semi-Markovian ADMGs**
  of arbitrary size and arbitrary bidirected c-component cardinality `|S| ≥ 1`.
- `Causality.TCWalshHyperTrek`: General-n Telescoping XOR Hyper-Trek Walsh-Fourier non-identifiability engine
  (`telescoping_xor_annihilates`, `telescoping_xor_survives`, `hypertrekModel_QXY_expand`,
  `not_PGIdentifiable_of_hypertrek_z2`, `not_PGIdentifiable_of_hypertrek_torus`).
- `Causality.TCWalshVandermonde`: General-`K ≥ 3` Vandermonde Leibniz-breaking theorem
  (`exists_vandermonde_solution`, `exists_vandermonde_leibniz_break`) and audited non-identifiability proofs
  of both 4-node Leibniz-obstructed σ = 4 triples (`g18_sigma4_not_PGIdentifiable`, `g19_sigma4_not_PGIdentifiable`).
- `Causality.TCMCTIncompleteness`: **Definitive refutation of general completeness of TC (`tc_incomplete_general`)**
  at `n = 5` on a purely Markovian DAG via the new Matrix-Chain Trace Rule (`mct_trace_eq`, `mct_PGIdentifiable`,
  `g5_target_PGIdentifiable`) paired with an exact 9-element syntactic closure proof (`g5_target_not_TCDerivable`,
  `g5_target_not_TCIdentifies`).
- `Causality.TCGenMCT`: General-n Block Matrix-Chain Trace Rule (`genMCT_PGIdentifiable`) with zero rank or
  positivity assumptions, plus the second 5-node all-models witness (`g18_5_target_PGIdentifiable`) at `σ = 5, Known = ∅`.
- `Causality.TCPlus`: Semi-Markovian ADMG Block Matrix-Chain Trace Rule (`admgGenMCT_PGIdentifiable`),
  the strictly stronger inductive calculus `TCPlus := TC + ADMG Gen-MCT` with full soundness
  (`TCPlusDerivable.sound`, `TCPlusIdentifies.sound`), strict separation (`tcPlus_strictly_stronger_than_tc`),
  and a confounded 5-node semi-Markovian ADMG witness (`G5_conf` with `A ↔ E`, `g5_conf_target_PGIdentifiable`).
- `Causality.TCT3MCT`: **3-Tensor Trace Rule (`T3MCT`) & Strict Incompleteness of `TCPlus` at `n = 5`**:
  pure multilinear 5-premise 3-tensor trace theorem (`t3mct_trace_eq`, `t3mct_X123_eq`, zero rank or
  positivity assumptions), two new 5-node all-models witnesses (`g9_target_PGIdentifiable` on the
  3-parallel-bridge diamond `G9` and `g37_target_PGIdentifiable` on its dual `G37`), and formal disproof
  of completeness of `TCPlus := TC + ADMG Gen-MCT` (`g9_target_not_TCPlusIdentifies`,
  `tcPlus_incomplete_general`), establishing the strict 3-level hierarchy `TC ⊊ TCPlus ⊊ TCPlus + T3MCT`.
- `Causality.TCSwapProj`: **Universal Arbitrary-Arity Swap-and-Projection Rule (`TensorSwapProj`),
  Infinite Coprime Hierarchy, & Strict 4-Level Separation `TC ⊊ TCPlus ⊊ TCPlus2 ⊊ TCUniversal`**:
  pure multilinear hypergraph alternating-swap + projection theorem (`tensorSwapProj_eq`, zero rank or
  positivity assumptions), constructive `SwapStep` paths for every coprime diamond `k = 2p + 1, p ≥ 2`
  (`coprimeSwapPath`, `coprime_diamond_trace_eq`), full semi-Markovian ADMG lifting (`admgSwapProj_PGIdentifiable`,
  `admgBlockT3MCT_PGIdentifiable`), sound extended calculi `TCPlus2 := TC + ADMG Gen-MCT + ADMG Block T3MCT`
  and `TCUniversal := TC + ADMG Gen-MCT + ADMG SwapProj` (`TCPlus2Derivable.sound`, `TCUniversalDerivable.sound`),
  confounded 6-node ADMG witness `G9_confB` (`g9_confB_target_PGIdentifiable`), and strict incompleteness of
  `TCPlus2` at `n = 9` on the 7-branch diamond `G_diamond7` (`g_diamond7_target_TCUniversalIdentifies`,
  `g_diamond7_target_not_TCPlus2Identifies`, `tcPlus2_incomplete_general`, `tcUniversal_strictly_stronger_than_tcPlus2`).
- `Causality.TCFourierObstruction`: **Unconditional `ℤ_d` Root-of-Unity Fourier-Phase Non-ID Obstruction Theorem**:
  for EVERY `d ≥ 2` and EVERY `k ≥ 1` (no `d ∣ k` restriction!), the `k`-branch diamond `A → B₁, ..., B_k → E`
  with premises `K` and EVERY branch subset `X_S` satisfying `|S| ≡ 1 (mod d)` is strictly non-identifiable over
  strictly positive finite models (`zd_fourier_diamond_not_PGIdentifiable`,
  `all_diamond_odd_subsets_not_PGIdentifiable`, `even_diamond_odd_subsets_not_PGIdentifiable`,
  `diamond_not_PGIdentifiable_of_mod_dvd`).
- `Causality.TCFactorSwapProj`: **Grand Unification (`TCUnified`) & Exact Sharp Diamond Dichotomy**:
  - Split-anchor multilinear Swap-and-Projection theorem (`tensorSplitSwapProj_eq`, `FullSwapStep`),
    recovering `MCT` (`TCMCTIncompleteness.mct_trace_eq`) as its `K = Fin 2` specialization (`mctSwapPath`,
    `mct_trace_eq_of_splitSwapProj`).
  - Decoupled factor-variable semi-Markovian ADMG rules (`admgFactorSwapProj_PGIdentifiable`,
    `admgSplitFactorSwapProj_PGIdentifiable`) unifying `G37` dual (`g37_target_of_factorSwapProj`),
    `G18_5` (`g18_5_target_of_splitFactorSwapProj`), and confounded `G5_conf` (`g5_conf_target_of_splitFactorSwapProj`)
    into one sound calculus `TCUnified := TC + ADMG FactorSwapProj + ADMG SplitFactorSwapProj`
    (`TCUnifiedDerivable.sound`, `TCUnifiedIdentifies.sound`, `TCDerivable.toTCUnified`,
    `g37_target_TCUnifiedIdentifies`).
  - General disjoint-coprime Euclidean walk (`disjointCoprimeSwapPath`, `diamond_PGIdentifiable_of_disjoint_coprime`)
    and **Exact Sharp Diamond Dichotomy (`diamond_dichotomy_disjoint_pair`)**: for ALL `k ≥ 3` and ALL disjoint
    nonempty `S₁, S₂ ⊆ Fin k` with `3 ≤ |S₁| + |S₂|`, `P(E)` is `PGIdentifiable` from `{K, X₁..X_k, X_{S₁}, X_{S₂}}`
    if and only if `Nat.Coprime (|S₁| - 1) (|S₂| - 1)`.
- `Causality.TCADMGSigmaTwo`: **Full `σ_c = 2` Completeness of `TC` on ALL Finite Semi-Markovian ADMGs**:
  pure single-input ADMG `σ_c = 1` normal form (`admg_singleInput_sigmaOne_extract`, eliminating `R4`),
  full `σ_c = 2` completeness (`admg_sigma_two_complete_all`, `admg_sigma_two_complete_fullCComps`,
  `dag_sigma_two_complete_all`), and syntactic `σ_c = 2` impossibility (`admg_sigma_two_impossible`),
  establishing `σ_c = 2` vs `σ_c = 3` as the exact sharp completeness threshold of `TC` on ALL ADMGs.
- `Causality.TCGroupGaugeObstruction`: **Exact Signed-to-Positive Walsh Carrier Lift & Universal Group-Gauge
  Intertwiner Obstruction Engine**: proves `PGIdentifiable ↔ SignedDiamondIdentifiable` for EVERY `k ≥ 1` and
  EVERY hypergraph `ℱ` (`signed_twin_to_positive_diamond`, `diamond_PGIdentifiable_iff_signedTensorID`, zero
  positivity/stochasticity gap!), plus general linear/group/monomial gauge obstructions
  (`not_PGIdentifiable_of_linear_gauge`, `not_PGIdentifiable_of_group_gauge`,
  `not_PGIdentifiable_of_monomial_gauge`, `odd_subsets_not_PGIdentifiable_of_monomial_gauge`).
- `Causality.TCMultiSplitSwap`: **Subspace Intersection Tensor Identity, Hypergraph-Dependency Multi-Split
  Swap-and-Projection, & Strict Level-5 Separation `TCUnified ⊊ TCMultiSplit` at `n = 7` (`G7_MS`)**:
  `boxSubmodule_inf`, `boxSubmodule_mixed`, `MultiSplitSwapStep`, `tensorMultiSplitSwapProj_eq`,
  `admgMultiSplitFactorSwapProj_PGIdentifiable`, `TCMultiSplitDerivable.sound`,
  `g7_ms_target_TCMultiSplitIdentifies`, `g7_ms_target_not_TCUnifiedIdentifies`,
  `tcUnified_incomplete_general`, `tcMultiSplit_strictly_stronger_than_tcUnified`.
- `Causality.TCCyclicLRProj`: **Level-6 Cyclic Left-Right Generalized-Inverse Projection Rule (`CyclicLRProj`)**:
  `exists_generalized_inverse` (zero SVD/rank/positivity), 10-line `cyclic_lr_proj_trace_eq`,
  `cyclic5_trace_eq`, general semi-Markovian ADMG 5-block rule `admgCyclic5_PGIdentifiable`, and 6-node
  witnesses `G6_Cycle5` (`g6_cycle5_target_PGIdentifiable`) and confounded `G6_Cycle5_conf` (`0 ↔ 5`,
  `g6_cycle5_conf_target_PGIdentifiable`).
- `Causality.TCDiamondFrontier`: **Universal Truncated-`ℤ` `BoxShift[-1, 1]` Negative Engine & Level-6
  Linear-Factorization Swap-and-Projection (`LFS`) on Arbitrary Diamond Hypergraphs**:
  `boxShift_not_PGIdentifiable`, `diamond2_full_not_PGIdentifiable` (proving `3 ≤ |S₁| + |S₂|` sharpness),
  `diamond_singletons_univ_not_PGIdentifiable`, `diamond_large_m_univ_not_PGIdentifiable` (all `2k + 2 ≤ 3m`,
  incl. `diamond5_145_not_PGIdentifiable` & `diamond8_168_not_PGIdentifiable`),
  `diamond_mod_univ_not_PGIdentifiable`; plus Level-6 `linearFactor_exists`, `tensorFactorSwapProj_eq`,
  `diamond_PGIdentifiable_of_LFS`, `diamond4_134_PGIdentifiable`, `diamond4_134_not_SwapStep`,
  and `diamond5_overlap_cover_PGIdentifiable`.
- `Causality.TCCyclic5Separation`: **Strict 6-Level Hierarchy (`TCMultiSplit ⊊ TCLevel6` at `n = 6` via `G6_Cycle5`)
  & Level-7 Infinite-`k` Nilpotent-Quotient Spectral Trace Theorem**:
  `TCMultiSplitDerivable_preserves_Inv6`, `TCLevel6Derivable.sound`, `g6_cycle5_target_TCLevel6Identifies`,
  `g6_cycle5_target_not_TCMultiSplitIdentifies`, `tcMultiSplit_incomplete_general`,
  `tcLevel6_strictly_stronger_than_tcMultiSplit`; plus `matrix_trace_eq_zero_of_pow_eq_zero`,
  `nilpotent_quotient_trace_eq` (`Tr(AB) = Tr((AB)^{k+1} A · G)` for all `k : ℕ`, zero positivity/rank),
  `nilpotent_quotient_trace_id`, `three_factor_nilpotent_trace_eq`, and `cyclic6_nilpotent_trace_eq`.
- `Causality.TCUniversalWalshLift`: **Universal Edge-Bit Walsh Carrier Lift (`PGIdentifiable ↔ SignedDAGIdentifiable`)**:
  proves `dag_PGIdentifiable_iff_signedDAGIdentifiable` on EVERY carrier-clean Markovian DAG (zero positivity or
  stochasticity gap!), `signed_dag_twin_to_positive_general`, `cycleDAG`, and `cycle_signed_twin_to_not_PGIdentifiable`.
- `Causality.TCDecidabilityFrontier`: **Exact Spectral-Torus `2^{k-1}` Dimension Lower Bound & Algebraic Barriers**:
  `coprime_power_matrix_trace_dim_lower_bound`, `coprime_power_real_matrix_trace_dim_lower_bound`,
  `general_coprime_real_counterexample` ($SO(2^{m+1})$ twins, sharp $d_{\min}^{\mathbb{R}}=2$ at $L=7$),
  Stallings–Baumslag `GL` barrier (`gl_quiver_trace_id_of_conj_mem_subgroup`), `invertible_vs_singular_gap`,
  `nonabelian_d2_vs_d1_separation`, and `jordan_nilpotent_exact_dmin`.
- `Causality.TCTNGenInv`: **Grand Unified Levels 1–7 Calculus (`TNGenInvDerivable`)**:
  invariant-subspace spectral trace (`tngeninv_invariant_subspace_trace_id`), `QuiverTNGenInvDerivable.sound`,
  general ADMG `MultiSplitLFS` (`admgMultiSplitLFS_PGIdentifiable`) + `CyclicTNGenInv` (`admgCyclicTNGenInv_PGIdentifiable`),
  `TNGenInvDerivable.sound`, and full subsumption of Levels 1–7 (`TC`, `TCPlus`, `TCPlus2`, `TCUnified`, `TCMultiSplit`,
  `TCLevel6`, `LFS`, `W`-split `MCT`, `NilpotentQuotientTrace`, all `L`-cycles).
- `Causality.TCLevel7Cycle6`: **Strict 7-Level Separation (`TCLevel6 ⊊ TCLevel7` at `n = 7` via `G7_Cycle6`)**:
  general 6-block `admgCyclic6Nilp_PGIdentifiable`, 7-node witnesses `G7_Cycle6` & confounded `G7_Cycle6_conf` (`0 ↔ 6`),
  `TCLevel7Derivable.sound`, `g7_cycle6_target_not_TCLevel6Identifies`, `tcLevel6_incomplete_general`, and
  `tcLevel7_strictly_stronger_than_tcLevel6`.
- `Causality.TCDecidabilityCausalLift`: **Direct Causal Super-Polynomial Dimension Cutoff & Structural Barriers**:
  direct `PGIdentifiable` lower bound $d_{\min}(n) \ge 2^{\Omega(\sqrt{n/\log n})}$ on strictly positive Markovian
  `cycleDAG L` (`coprime_cycle_PGIdentifiableOn_below_exp` + `coprime_cycle_not_PGIdentifiable`), Theorem A
  (`mixed_quiver_trace_counterexample`), and Theorem B (`signedDAG_zeroKilling_barrier`, `pgIdentifiable_zeroKilling_barrier`,
  `signedDAG_linearUnknown_decoupling`, blocking Freese/Herrmann 4-subspace modular lattices).
- `Causality.TCQuiverComplete`: **100% Complete, Poly-Time Decidable Dichotomy for All Quiver & Markovian Cycle Traces**:
  `quiverTraceID_iff_hasUnitWindingCycle`, `quiverTraceID_iff_tngeninv`, `quiverTraceID_iff_bool`,
  `cycleDAG_PGIdentifiable_iff_hasUnitWindingCycle`, and `cycleDAG_PGIdentifiable_iff_bool` for ALL `L ≥ 2`.
- `Causality.TCBranchingBarriers`: **Branching-DAG Obstruction Engines & Real-vs-Complex Separation**:
  Theorem D (`signedDAG_torus_scaling_barrier`, `pgIdentifiable_torus_scaling_barrier`), Theorem C
  (`signedDAG_abelian_cohomology_obstruction`, `pgIdentifiable_abelian_cohomology_obstruction`), Complete Simplex
  Hypergraphs `K_{q+1}^{(q)}` (`simplexHypergraph_all_proper_not_identifiable`, `simplexHypergraph_d1_real_identifiable`),
  and Theorem E (`signedDAG_odd_root_real_identifiable` + `signedDAG_odd_root_complex_non_identifiable`).
- `Causality.TCDiamondComplete`: **Level-8 `OpSwap`, Exact All-`(k, m)` `{1, m, k}` Dichotomy, & 100% `k = 4` Resolution**:
  `diamond_PGIdentifiable_of_OpSwap`, complete `{1, m, k}` arithmetic iff (`diamond_1mk_PGIdentifiable_iff`:
  `PGIdentifiable ↔ (m - 1) ∣ k ∨ ((m - 1) ∣ (2k - 1) ∧ 3m < 2k + 2)`), settling `(k=8, m=4)` unconditionally
  (`diamond8_148_single_PGIdentifiable`), and 100% (`1,992 / 1,992`) resolution of ALL `k = 4` diamond hypergraphs
  (`M1..M3, O1..O3_not_PGIdentifiable`).
- `Causality.TCMixedQuiverComplete`: **100% Complete Poly-Time Dichotomy for Mixed/Linear Quiver Traces & Confounded Cycles**:
  simultaneous multi-component + multi-trace `SO(2^(k+s))` engine (`exists_real_cycle_twin_of_gauge_and_traces`),
  `mixedQuiverTraceID_iff_bool`, arbitrary linear combinations of closed-walk traces (`linearMixedQuiverTraceID_iff_span`,
  `sumOfTraces_identifiable_iff_each`), confounded `cycleDAG_conf L` (`0 ↔ L`, `cycleDAG_conf_PGIdentifiable_iff_bool`),
  and sharp cross-block bow obstruction (`cycleDAG_crossBlock_bow_not_PGIdentifiable`).
- `Causality.TCTNGenInvL8`: **Grand Unified Level-8 Calculus (`TNGenInvL8`) & Strict 8-Level Separation (`TNGenInv ⊊ TNGenInvL8`)**:
  general disjoint-block ADMG `OpSwap` (`tensorBlockOpSwap_eq`, `admgBlockOpSwap_PGIdentifiable`), `TNGenInvL8Derivable.sound`,
  3 headline Level-8 witnesses (`diamond8_148`, zero-singleton `diamond16_2816`, confounded 11-node `diamond8_148_conf`),
  and formal 8th strict separation (`TNGenInvDerivable_preserves_Inv8`, `diamond8_148_not_TNGenInvIdentifies`,
  `tngeninv_incomplete_general`, `tngeninvL8_strictly_stronger_than_tngeninv`).
- `Causality.TCDiamondGeneral`: **Arbitrary-Depth `OpSwap` Parity Collapse & All-`k` No-Small-Sets Dichotomy**:
  `iterOpSwap_iff_opSwap` (unbounded alternating generalized-inverse words collapse 100% to Depth-1 `OpSwap`),
  `vectorBoxShift_not_PGIdentifiable`, exact all-`k` `s_min` dichotomy (`diamond_minSize_PGIdentifiable_iff`:
  `PGIdentifiable ↔ 3 * s_min ≤ k`), branch-erasure lifting (`diamond_not_PGIdentifiable_of_erase_branch`),
  infinite `MultiSplitLFS ⊊ OpSwap` separation, and first no-`univ` Level-8 witness (`diamond9_168_min_PGIdentifiable`).
- `Causality.TCOpSwapCollapse`: **Halmos Wire-Stack Collapse, Finite-State Decidability, & Unbounded Round Complexity**:
  `opWord_reachable_iff_opSwap_reachable`, finite-state decidability (`opSwap_reachable_iff_reachN`,
  `opWord_reachable_iff_reachN`), global `gcd` obstruction (`opSwap_gcd_dvd_one`), unbounded round-complexity lower bound
  (`opSwap_round_lower_bound`: `≥ 3t - 1` `swapK` rounds on `k = 5t + 1, {1, 3t+2, 4t+2}`), and No Constant-Round Cutoff
  Theorem (`opSwap_family_PGIdentifiable`, `opSwap_no_constant_round_cutoff`).
- `Causality.TCTNGenInvL9`: **Grand Unified Level-9 Dynamic Block Operator-Swap Calculus (`TNGenInvL9`) &
  Strict 9-Level Separation (`TNGenInvL8 ⊊ TNGenInvL9`)**:
  dynamic block formation/dissolution ADMG operator-swap (`DynBlockOpState`, `DynBlockOpSwapStep`,
  `tensorDynBlockOpSwap_eq`, `blockOpSwap_to_dynBlockOpSwap`, `admgDynBlockOpSwap_PGIdentifiable`),
  `TNGenInvL9Derivable.sound`, `TNGenInvL8Derivable.toTNGenInvL9`, minimal 10-node Level-9 witness
  `F8_L9` (`dynBlockOpSwapPath_8_L9`, `diamond8_L9_TNGenInvL9Identifies`, `diamond8_L9_PGIdentifiable`)
  and confounded 11-node ADMG witness `G11_Dia8_L9_conf` (`diamond8_L9_conf_TNGenInvL9Identifies`),
  pure-algebra + bit-parallel static-partition impossibility across all 4,139 partitions of `Fin 8`
  (`not_blockOpSwap_of_zmod_weight`, `not_blockOpSwap_of_int_weight_two`, `not_blockOpSwap_F8_L9_general`),
  and formal 9th strict separation across all 14 `TNGenInvL8Derivable` constructors
  (`TNGenInvL8Derivable_preserves_Inv9`, `diamond8_L9_not_TNGenInvL8Identifies`,
  `tngeninvL8_incomplete_general`, `tngeninvL9_strictly_stronger_than_tngeninvL8`).
- `Causality.TCTNGenInvL10`: **Grand Unified Level-10 Two-Sided Wire Operator-Swap Calculus (`TNGenInvL10`) &
  Strict 10-Level Separation (`TNGenInvL9 ⊊ TNGenInvL10`)**:
  double-anchor two-sided wire operator swap (`TwoSidedOpKind` with double-sided cross-model states
  `op101 = B₂ G₁ B₂` / `op010 = B₁ G₂ B₁`, `TwoSidedOpState`, `TwoSidedOpSwapStep`, `tensorTwoSidedOpSwap_eq`,
  `admgTwoSidedOpSwap_PGIdentifiable`), `TNGenInvL10Derivable.sound`, `TNGenInvL9Derivable.toTNGenInvL10`,
  minimal 7-node 4-premise witnesses `G7_L10_conf` & purely Markovian `G7_L10_markov` (`twoSidedOpSwapPath_L10`
  in 6 steps, `g7_l10_conf_TNGenInvL10Identifies`, `g7_l10_conf_PGIdentifiable`, `g7_l10_markov_PGIdentifiable`),
  universal obstructions (`not_dynBlockOpSwap_of_common_mem`, `not_multiSplitLFS_of_common_mem`,
  `not_quiverTNGenInv_of_int_weight`), and formal 10th strict separation across all 13 `TNGenInvL9Derivable`
  constructors (`TNGenInvL9Derivable_preserves_Inv10`, `g7_l10_conf_not_TNGenInvL9Identifies`,
  `tngeninvL9_incomplete_general`, `tngeninvL10_strictly_stronger_than_tngeninvL9`).
- `Causality.TCBoxShiftGeneral`: **Generalized Parametric `BoxShift_{a,b,s₀}`, Universal `Π₁⁰` Complexity Reduction, &
  Level-10 Decidability**: `boxShiftGen_not_PGIdentifiable`, `diamond_mod_s1_univ_not_PGIdentifiable`, killing 8 open
  missing-singleton diamonds (`k=6 {2,5,6}`, `k=8 {2,5,8}`, `k=9 {2,6,9}/{2,7,9}`, `k=10 {3,7,10}`, `k=11 {2,7,11}`,
  `k=12 {2,9,12}/{3,8,12}`), `PGIdentifiable_iff_forall_fin_polySentence`, and `twoSidedOpSwap_reachable_iff_reachN`.
- `Causality.TCTNGenInvL11`: **Grand Unified Level-11 Bipartite Fork Two-Sided Operator-Swap Calculus (`TNGenInvL11`),
  Arbitrary-Depth Two-Sided Wire-Stack Collapse, & Strict 11-Level Separation (`TNGenInvL10 ⊊ TNGenInvL11`)**:
  `twoSidedWord_reachable_iff_twoSidedOpSwap_reachable`, universal `GF(2)` parity obstruction
  (`not_twoSidedOpSwap_of_parity`, `not_twoSidedOpSwap_of_common_mem`), universal 1D `ℤ`-weight obstructions
  (`not_dynBlockOpSwap_of_weight`, `not_multiSplitLFS_of_weight`, `not_twoSidedOpSwap_of_int_weight`),
  bipartite fork two-sided operator swap (`tensorTwoSidedForkOpSwap_eq`, `twoSidedForkOpSwap_reachable_iff_reachN`,
  `admgTwoSidedForkOpSwap_PGIdentifiable`), `TNGenInvL11Derivable.sound`, `TNGenInvL10Derivable.toTNGenInvL11`,
  8-node 5-premise witnesses `G8_L11_conf` & purely Markovian `G8_L11_markov` (`twoSidedForkOpSwapPath_L11`,
  `g8_l11_conf_TNGenInvL11Identifies`, `g8_l11_conf_PGIdentifiable`, `g8_l11_markov_PGIdentifiable`), and
  formal 11th strict separation across all 14 `TNGenInvL10Derivable` constructors
  (`TNGenInvL10Derivable_preserves_Inv11`, `g8_l11_conf_not_TNGenInvL10Identifies`,
  `tngeninvL10_incomplete_general`, `tngeninvL11_strictly_stronger_than_tngeninvL10`).
- `Causality.TCGeneralTNGenInv`: **Grand Unified Arbitrary-Topology Hypergraph Tensor-Network
  Generalized-Inverse Calculus (`GeneralTNGenInv`)**:
  pure 3-axiom arbitrary-topology equational calculus (`GenInvTNEq.sound`), Axiom 3 invariant-subspace
  nilpotent-quotient spectral trace (`GenInvTNTraceEq.sound`), unified `GenInvTNProof.sound`, full
  semi-Markovian ADMG lifting (`admgHyperTN_PGIdentifiable`, `admgGeneralTNGenInv_PGIdentifiable`,
  `GeneralTNGenInvDerivable.sound`, `GeneralTNGenInvIdentifies.sound`), complete subsumption of ALL
  11 prior levels (`TNGenInvDerivable.toGeneralTNGenInv`, `TNGenInvL8..L11Derivable.toGeneralTNGenInv`),
  and pure 3-axiom 10-step Level-12 3-anchor 2-layer double-generalized-inverse cascade witnesses
  `G11_L12_3Anchor` & confounded `G11_L12_3Anchor_conf` (`l12_3anchor_genInvTNEq`,
  `g11_l12_3anchor_GeneralTNGenInvIdentifies`, `g11_l12_3anchor_PGIdentifiable`,
  `g11_l12_3anchor_conf_GeneralTNGenInvIdentifies`, `g11_l12_3anchor_conf_PGIdentifiable`).
- `Causality.TCInfiniteHierarchy`: **Infinite Strict Bounded-Arity Hierarchy, No-Finite-Template-Completeness,
  & Exact `Π₁⁰`/`Σ₁⁰`/`Δ₁⁰` Decidability–Gödel Dichotomy**:
  `BoundedArityDerivable.sound`, `infinite_strict_hierarchy` & `infinite_strict_width_hierarchy`
  (`∀ r ≥ 1`, `BoundedArityIdentifies r ⊊ BoundedArityIdentifies (r + 1)` on purely Markovian DAGs),
  `boundedArity_incomplete_markovian`, `no_finite_arity_basis_complete`, computable dovetailing
  `post_theorem_delta01`, universal `Π₁⁰` characterization `PGIdentifiableCode_isPi01`,
  `complete_soundRECalculus_implies_decidable`, `undecidable_implies_godel_incompleteness`,
  `PGIdentifiableInst_decidable_iff_exists_complete_soundRECalculus`, `horizonCheck_sound`,
  `emptyXCalculus`. CORRECTION 2026-12-05: the notions `IsSigma01`/`IsPi01`/`IsDelta01`,
  `SoundRECalculus` and `TSOracle` were classically vacuous (no computability required). They are now
  Mathlib-based (`Computable`, `Primcodable`) on the code type `PGCode`; see `isDelta01_iff_computablePred`
  and `not_isDelta01_halting`. All `TSOracle` results are relative to a computable Tarski–Seidenberg procedure.
- `Causality.TCK10Frontier`: **Complete Resolution of `k = 5, F'` & Exact Symmetric Diamond Frontier
  (`k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}`)**:
  `diamond_not_PGIdentifiable_of_equiv`, `k5_Fprime_not_PGIdentifiable`, universal 2D `BoxShift`
  impossibility (`diamond10_2710_twoDimBoxShift_eq`, `diamond10_2710_no_boxShiftGen`,
  `diamond12_3712_twoDimBoxShift_eq`, `diamond12_3712_no_boxShiftGen`), and exact algebraic
  Level-9 `DynBlockOpSwap` unreachability (`diamond10_2710_not_DynBlockOpSwap`,
  `diamond12_3712_not_DynBlockOpSwap`).
- `Causality.TCGeneralObstructions`: **Universal Semi-Markovian ADMG Obstruction Engine & Arbitrary-`r`-Layer
  Serial Wire-Stack Collapse**:
  Markovian submodel lifts (`admg_not_PGIdentifiable_of_markovian`, `admg_pgIdentifiable_torus_scaling_barrier`,
  `admg_pgIdentifiable_abelian_cohomology_obstruction`), universal ADMG Walsh carrier (`admgWalshModel`,
  `admg_not_PGIdentifiable_of_walsh_scaling`, `admg_not_PGIdentifiable_of_walsh_gf2`,
  `admg_not_PGIdentifiable_of_ccomp_scaling`, `admg_not_PGIdentifiable_of_ccomp_gf2`), and exact
  arbitrary-`r`-layer serial wire-stack collapse (`card_multiLayerOpState`,
  `multiLayerWord_reachable_iff_multiLayerOpSwap_reachable`, `multiLayerOpSwap_reachable_iff_reachN`,
  `tensorMultiLayerOpSwap_eq`, `tensorMultiLayerWord_eq`).
- `Causality.TCL12Separation`: **Strict 12th Level Separation (`¬ TNGenInvL11Identifies`) on BOTH Purely
  Markovian `G11_L12_3Anchor` & Confounded `G11_L12_3Anchor_conf`**:
  parametric 37-pair + 8-branch `GF(2)` parity + circle-arc invariant `Inv12` preserved across all 14
  constructors (`TNGenInvL11Derivable_preserves_Inv12`, `g11_l12_3anchor_not_TNGenInvL11Identifies`,
  `g11_l12_3anchor_conf_not_TNGenInvL11Identifies`).
- `Causality.TCUniformDomainAndRealAlg`: **State-Splitting Uniform-Domain Equivalence, Oracle-Free Computable
  Rational Refuter, & Krivine–Stengle Real Positivstellensatz Certificate Soundness**:
  `splitModel_QXY`, `PGIdentifiableFixed_anti`, `PGIdentifiable_iff_forall_uniform_card`,
  `PGIdentifiableInst_iff_forall_uniform_checker`, `PGIdentifiable_decidable_of_uniform_cutoff`,
  `checkRatCounterexample_not_PGIdentifiable`, `chain2_ratCounterexample_verified`,
  `PositivstellensatzCert.sound`, `PositivstellensatzCert.sound_all_domains`.
- `Causality.TCGrandSynthesis`: **Grand Capstone Synthesis**:
  strict 12th level separation `TNGenInvL11 ⊊ GeneralTNGenInv` on BOTH purely Markovian DAGs
  (`TNGenInvL11_strictly_weaker_than_GeneralTNGenInv_markovian`) AND confounded ADMGs
  (`TNGenInvL11_strictly_weaker_than_GeneralTNGenInv_admg`), plus transcendence of `GeneralTNGenInv`
  over EVERY finite-arity calculus and EVERY finite bounded-arity rule basis
  (`diamond_GeneralTNGenInv_of_disjoint_coprime`, `GeneralTNGenInv_transcends_all_boundedArity`,
  `GeneralTNGenInv_transcends_any_finite_arity_basis`).
- `Causality.TCDichotomyAndLinearGenInv`: **Completeness–Decidability Dichotomy, Computable `Δ₁⁰`
  Dovetailing on `{1, m, k}` Diamonds, & Level-13 `LinearGenInvTN` Calculus**:
  `GeneralTNGenInv_complete_carrierClean_markovian`, `GeneralTNGenInv_complete_all_diamonds`,
  `GeneralTNGenInv_complete_all_cycles`, `restricted_complete_implies_delta01`, `diamond1mk_isDelta01`,
  `diamond1mk_computable_decider` (Mathlib-`Computable`, unconditional), `LinearGenInvTNEq.sound`, `LinearGenInvTNProof.sound`,
  `LinearGenInvTNDerivable.sound`, `LinearGenInvTNIdentifies.sound`,
  `PureGeneralTNGenInvDerivable.toLinearGenInvTN`, `LinearGenInvTNDerivable.toGeneralTNGenInv`.
- `Causality.TCK10K12Resolution`: **Exact `DynBlockOpSwap`-plus-`Q₂` Remainder Identities on
  `k = 10, {2, 7, 10}` & `k = 12, {3, 7, 12}` and Universal `SplitBox` Completeness**:
  `diamond10_2710_dynQ2_paths`, `diamond12_3712_dynQ2_paths`,
  `diamond10_2710_eq_of_block_subspace`, `diamond12_3712_eq_of_block_subspace`,
  `diamond10_2710_eq_of_passive_pair`, `diamond12_3712_eq_of_passive_triple`,
  `diamond10_2710_eq_of_surjective_block`, `diamond12_3712_eq_of_surjective_block`,
  `diamond10_2710_eq_of_complement_dual`, `diamond12_3712_eq_of_complement_dual`,
  and `not_PGIdentifiable_diamond_iff_splitBox`.
- `Causality.TCOverlapBlockE1`: **Rule E1 (overlapping / nested / partial-block generalized-inverse
  layers) extending Level-9 `DynBlockOpSwap`**: `evalE1State_step`, `tensorE1_eq`,
  `diamond_PGIdentifiable_of_E1Path`, `dynBlockOpSwap_to_E1` (Level 9 ⊆ E1), and the worked example
  `diamond10_1610_PGIdentifiable_viaE1` (a new one-layer-at-a-time derivation of the already-known
  `k = 10, {1, 6, 10}`; NOT a new result and NOT a strict separation).
- `Causality.TCPureCoreCollapse`: **correction of Module #97's "pure syntactic core"**: the nilpotent-trace
  axiom `GenInvTNTraceEq` is equivalent to the semantic oracle `HyperTNEntails` (`1 × 1` matrices), so
  `PureGeneralTNGenInv ↔ LinearGenInvTN ↔ GeneralTNGenInv` on every semi-Markovian graph
  (`pureGeneralTNGenInvDerivable_iff_general`, `pureGeneralTNGenInvDerivable_iff_linear`) and no
  `Pure ⊊ Linear` separation exists; `PureGeneralTNGenInv_complete_all_diamonds`. Only `GenInvTNEq`
  (`ofEq`) is a genuinely syntactic fragment.
- `Causality.TCSyntacticCoreFieldSound`: **field-generic soundness and incompleteness of the syntactic
  core**: `GenInvTNEq.soundK` (every field, any `{1}`-inverse choice), `LinearGenInvTNEq.soundK`
  (every `ℝ`-algebra field), twin criteria `not_genInvTNEq_of_twinK`, and the leg-less scalar witness
  `cube_syntactic_incompleteness` (4 scalar factors, premises = all 3-fold products): `HyperTNEntails`
  over `ℝ` holds, a `ℂ`-twin (`ζ³ = 1`) exists, so neither `GenInvTNEq` nor `LinearGenInvTNEq` derives
  `full(T₁) = full(T₂)`. Stated at the `(inc, Prem)` level only; NOT lifted to a graph-level
  `PGIdentifiable` separation.
- `Causality.TCSyntacticGraphSeparation`: the r.e. graph-level calculus `EqGeneralTNGenInvDerivable`
  (TC + `tnHyperGenInv` restricted to `GenInvTNEq`), its soundness, the field-parametric envelope
  `FieldTNGeneralDerivable` (`not_eqGeneral_of_not_fieldTN`), and a NULL result for complex twins on
  diamonds: `diamond_PGIdentifiable_iff_complexTensorID` (ℤ₃-Fourier lift: real and complex diamond
  tensor identifiability coincide), so no `ℂ`-twin can separate the r.e. calculus on a PGIdentifiable
  diamond. Graph-level Goal 2A remains OPEN.
- `Causality.TCDupBlockOpSwap` (Module #103, 2026-12-05): K-duplication calculus `DupBlockOpSwapStep`
  (Level-9 moves + DUP/UNDUP/RK-copy: `K = K·G_K^U·K`, copy-indexed RX and projector moves), sound for
  all signed tensor twins (`evalDupState_step`, `tensorDupBlockOpSwap_eq`). Script-generated concrete
  paths (39 / 35 Lean steps, from the computational certificates in research/goal1_grammar4) give
  `diamond10_2710_PGIdentifiable` and `diamond12_3712_PGIdentifiable`: Goal 1 SETTLED POSITIVELY in Lean.
  Strict separation from `DynBlockOpSwap`: `dupBlockOpSwap_strictly_stronger_10_2710` / `_12_3712`.
- `Causality.TCDiamondDecideExt` (Module #104, 2026-12-05, Goal 2C on diamonds): exact constructive
  deciders on the AP class `DiamondAPSpec` (strictly containing `{1,m,k}`) and the
  certificate-covered class `DiamondCovSpec` (`diamond_AP_PGIdentifiable_iff`, `diamondAPDecide_iff`,
  `diamond_covered_PGIdentifiable_iff`, `posCert_sound`), with Mathlib `Primrec` proofs of the
  numeric deciders (`critB_primrec`, `apNum_primrec`, `symDecide_primrec`). Not covered: families
  with several non-progression middle sizes (e.g. k=5 {1,3,4,5}).
- `Causality.TCUndecidabilityReduction` (Module #105, 2026-12-05, Goal 2B infrastructure): generic
  reduction-transfer and Gödel lemmas over Mathlib `ComputablePred`, the corrected open target
  `Goal2B := ¬ ComputablePred PGIdentifiableCode`, and `godel_incompleteness_of_goal2B` (relative to
  a computable Tarski–Seidenberg procedure). Undecidability itself is OPEN (no reduction known).
- `Causality.TCCodeCoverage` (Module #106, 2026-12-05): every `PGInstance` is isomorphic to a coded
  one (`exists_code_iso`, via general graph-isomorphism invariance `PGIdentifiable_iff_of_iso` and a
  linear extension of every DAG), so the code-level Π₁⁰ / Δ₁⁰ / dichotomy results speak about all
  instances (`pi01_all_instances_iso`, `isDelta01_decides_all_instances_iso`,
  `complete_calculus_decides_all_instances_iso`). The map instance ↦ code is classical (not computable).
- `Causality.TCComputabilityRestored` (Module #107, 2026-12-05): genuine replacements for the statements
  changed by the computability correction: `restricted_complete_partrec` (promise-problem decider, no
  decidability of the class), `computablePred_necessary_for_total_restricted`,
  `uniform_cutoff_hypothesis_vacuous_without_computability`, `PGIdentifiable_decidable_of_uniform_cutoff_le`,
  `horizonCalculusOf` (stated with the computability of `horizonCheck` as hypothesis; discharged by Module #108), `certListCalculus` (lookup table),
  `diamondCodeDecide_primrec` / `diamondCodeDecide_iff` (unconditional code-level `{1,m,k}` decider).
- `Causality.TCHorizonComputable` (Module #108, 2026-12-05): UNCONDITIONAL Mathlib computability of the
  horizon checker on codes (`horizonCheck_code_primrec : Primrec (fun c : PGCode => horizonCheck
  c.toInstance)`, via list-level reimplementations of every `PGIDHorizon` function with agreement
  proofs), hence the genuine sound r.e. calculus `horizonCalculus` with `horizonCalculus_provable_chain3`
  (restoring the removed `horizonSoundRECalculus`; discharges the hypothesis of `horizonCalculusOf`).
- `Causality.TCDiamondCodeCalculus` (Module #109, 2026-12-05, Goal 2C infrastructure on ALL diamonds):
  primitive-recursive diamond-code recognizer (`isDiamondCode_computablePred`, `isDiamondCode_iff`),
  primitive-recursive reading of ℱ (`diamondCode_iff`, `diamondCode_covers`), a genuine sound r.e.
  calculus of DupBlockOpSwap path certificates covering all 20 step kinds (`stepOK_sound`,
  `pathOK_sound`, `dupPathCalculus`, `diamondCodeCalculus`), and a primitive-recursive three-valued
  checker sound both ways (`diamondCheck3_sound`). NO completeness claim: whether the calculus is
  complete on diamond codes is OPEN (census: 400 unknown k=5 classes, 3 maximal reps).
- `Causality.TCDiamondCompleteClasses` (Module #110, 2026-12-06, Goal 2C unbounded-arity diamonds):
  complete `Primrec` implementation of all 4 `PosCert` clauses (`coprimeB`, `allSubsetsL`, `posCertL_iff`),
  `Primrec` recognizers for `IsDiamondAPCode` and `IsDiamondCovCode` (all `k ≥ 1`), full sound r.e.
  calculus `diamondFullCalculus`, unbounded-arity `CompleteOn` (`diamondFullCalculus_completeOn_cov`,
  `diamondFullCalculus_completeOn_ap`), unconditional `Δ₁⁰` decidability (`diamondCov_isDelta01`,
  `diamondAP_isDelta01`), complete three-valued checker `diamondCheck3Full`, and general `Primrec₂`
  Vector-Box-Shift refuter `vbsRefuteCheck` (`vbsRefuteCheck_sound`) for every `k ≥ 1`.
- `Causality.TCDiamondK4Complete` (Module #111, 2026-12-06, Goal 2C complete `k ≤ 4` diamonds):
  structural `pathOK_mono`, `pathOK_perm`, and `pathOK_of_empty_mem` for all `k`; kernel-verified
  154-leaf decision tree `tree4` + 5 minimal Level-9 `CertC` paths + 6 `vBS` 162-bit tables +
  `F4_M1/M2/M3` resolving all `65,536` labeled `k = 4` families and all `k = 1, 2, 3` diamonds:
  `diamond_le4_PGIdentifiable_iff_dupPath`, `dupPathCalculus_completeOn_le4`,
  `diamondFullCalculus_completeOn_le4`, and unconditional `diamondLe4_isDelta01`.
- `Causality.TCHorizonCompleteClasses` (Module #112, 2026-12-06, Goal 2C arbitrary-topology ADMGs):
  semantic completeness of `PGID_Horizon` on ALL ancestral-input ADMGs (`PGID_Horizon_complete_ancestralInputs`,
  subsuming all classical `GID` instances) and ALL ancestral-target / c-factor ADMGs with arbitrary
  non-ancestral disjoint partial-scope inputs (`PGID_Horizon_complete_ancestralTarget`); genuine
  `CompleteOn horizonCalculus` + unconditional `horizonCompleteClass_isDelta01`; and unified
  `masterPGCalculus : SoundRECalculus` simultaneously complete (`masterPGCalculus_completeOn_master`)
  and unconditionally `Δ₁⁰`-decidable (`masterComplete_isDelta01`) on the union `IsMasterCompleteCode`
  of all four classes (`IsAncestralInputsCode ∪ IsAncestralTargetCode ∪ IsDiamondCovCode ∪ IsDiamondLe4Code`).
- `Causality.TCCycleCodeComplete` (Module #113, 2026-12-06, Goal 2C Markovian & confounded `L`-cycles):
  `Primrec₂` `ℕ`-shifted winding-number decider `hasUnitWindingL`, exact `Primrec` recognizers for
  `IsCycleDAGCode` and `IsCycleConfDAGCode`, genuine `cycleCalculus` + grand unified `grandPGCalculus`
  complete and unconditionally `Δ₁⁰`-decidable on `IsGrandCompleteCode` (all 6 classes).
- `Causality.TCDegree2Realification` (Module #114, 2026-12-06, Universal Degree-2 Realification & `K₄` Lift):
  universal Degree-2 Connected-Premise Realification Theorem (`evalSubTN_realifyT`,
  `degree2_hyperTNEntails_iff_complex`: `HyperTNEntails ↔ HyperTNEntailsK ℂ`), 10-vertex `CarrierClean`
  `K₄` Markovian DAG `d = 1 → 2` phase transition (`k4_not_hyperTNEntails`, `gK4_PGIdentifiableOn_edgeCardOne`,
  `gK4_not_PGIdentifiable`), and explicit `2 × 2` real orthogonal reflection–rotation counterexample
  (`serial_gauge_conjugation_counterexample`) formalizing Barrier 2 against naive Slofstra serial-gauge encodings.
- `Causality.TCGoal2AObstructions` (Module #115, 2026-12-06, Goal 2A Structural Obstructions & Binary Collider Twin):
  `r2` c-component preservation (`noCrossLatent_not_split_bidirConn`, `r2_preserves_bidirConn`,
  `r2_singleDistrict_trivial`), graph coboundary saturation & characteristic-`p` torsion-freeness over `ℤ`
  (`mem_graphCoboundarySpan_iff_comp_sum_zero`, `graphCoboundarySpan_torsionFree`, `zmod2_pow_injective`),
  and exact binary real positive twin refuting the 4-parent collider `G_col4` at `d = 2`
  (`gCol4_not_PGIdentifiableOn_binary`).
- `Causality.TCRealificationAndAffRel` (Module #116, 2026-12-06, Arbitrary-Degree Realification, Coordinate-Zariski Density, Affine Relations, & `C₆` Recoloring Separation):
  arbitrary-degree boundary-closed connected-premise realification (`evalSubTN_realifyAny`,
  `anyDeg_hyperTNEntails_iff_complex`: `HyperTNEntails ↔ HyperTNEntailsK ℂ` for every degree `d(l) ≥ 2`);
  3-factor path coordinate-Zariski density & projection non-invariance obstruction against naive
  inverse-limit `GL_∞`/`O_∞` closure decidability (`path3_inst1_entails`, `path3_inst2_not_entails`,
  `path3_inst1_realizes_every_finite_block`, `path3_inst1_not_projection_closed`);
  unconditional soundness of `GenInvTNEq` in affine / Mal'cev relations over arbitrary additive abelian groups
  (`evalAffRel_isMalcev`, `GenInvTNEq.sound_affRel`, `not_genInvTNEq_of_affRel_twin`);
  and the pure connected degree-2 6-cycle `C₆` witness separating `HyperTNEntails` from Brauer monochromatic
  recoloring (`trace_eq_of_sq_cube`, `c6_hyperTNEntails`, `c6_recoloring_disconnected`).
- `Causality.TCRankFreeReductions` (Module #117, 2026-12-06, Rank-Free Reductions & Structural Obstructions):
  commutative von Neumann regular ring reduction for inverse-free tensor entailment
  (`vnr_hyperTNEntails_of_forall_field`); exact singleton-wire ghost compression on arbitrary `SplitBoxTwin`s
  (`compressSingleton`, `compressSingleton_compressed`, `exists_allSingletons_compressed`);
  exact wire-uniformity and `S_k`-sink-symmetry WLOG reduction for all symmetric diamond hypergraphs
  (`symmetric_diamond_uniform_sym_iff`, `symmetric_diamond_PGIdentifiable_iff_uniform_sym`);
  and pure collider star field-to-positive-real lifting on arbitrary arities and arbitrary partial scopes
  (`colliderStar_no_field_separation`, `colliderStar_not_PGIdentifiable_of_field_twin`).
- `Causality.TCAffRelLiftAndDiamondSpan` (Module #118, 2026-12-06, `AffRel_{𝔽_p} → 𝔽_q` Lift, Diamond Overlap & Core-Frame Span Closure, & Scalar-Premise Decidability):
  arbitrary-prime $(q-1)$-slice indicator tensor-twin lift from `AffRel_{𝔽_p}` to `𝔽_q` (`evalSubTNK_liftAffTensor`,
  `affRel_twin_lifts_to_prime_field`, `no_affRel_twin_of_prime_field_entails`); rank-free 3-step overlap closure
  on `SplitBoxTwin` (`splitBox_overlap_hX₁`, `splitBox_overlap_hX₂`, `splitBox_k11_3710_implies_univ`);
  exact 7-step / 9-step singleton-only core-span transfer closure across all three residual $k = 5$ maximal classes
  (`splitBox_transfer7_of_span`, `a89ae8c6_no_nested_wire1`, `e9acca86_no_nested_wire0_or_1`, `f99aacc86_no_both_nested_01`);
  and exact P-time connected-component characterization of scalar-premise `HyperTNEntails`
  (`scalar_block_realizes_any`, `scalar_hyperTNEntails_iff`).
- `Causality.TCForestDecidabilityAndBlockTransfer` (Module #119, 2026-12-06, Degree-2 Forest Uniform Cutoff, `C₄` Cyclic Contrast, Multi-Block $k=5$ Obstructions, & `k=11 {3,7,10}` Rank-2 Closure):
  generalized multi-wire single-block 7-step transfer closure (`splitBox_transfer7_block`,
  `f99aacc86_no_nested_34`, `a89ae8c6_no_nested_24`, `e9acca86_no_nested_34`);
  exact 9-step cubic-span transfer on `k = 11 {3,7,10}` (`k11_3710_per_anchor_eq`, `k11_3710_cubic_transfer`),
  elementary rank-1 symmetric-power linear independence (`fin2_symPow_linIndep`), and **UNCONDITIONAL**
  rank-2 wire-uniform closure of `k = 11 {3,7,10}` (`k11_3710_no_rank2_uniform_twin`);
  explicit uniform dimension cutoff $(2(q+1))^n$ for ALL finite degree-2 rooted forests with connected
  exact-boundary premises via purely algebraic dual-basis bridge compression (`degree2_forest_uniform_cutoff`);
  and sharp cyclic contrast on the 4-cycle `C₄` (`c4_entails_dim1` vs `c4_not_entails_dim2`).
- `Causality.TCCycleDichotomyAndNestedMarkov` (Module #120, 2026-12-07, Complete Single-Cycle Open-Arc Dichotomy, Cross-Scope Nested-Markov Equivalence & Fixing Simulation, Binary Triangle Non-Density, & Diamond Buffer / Off-Cubic Collinearity):
  exact single-cycle open-arc `HyperTNEntails` dichotomy `cycle_openArc_hyperTNEntails_iff` for arbitrary
  singular real site matrices (`cycle_openArc_entails_of_unitWinding` via Fitting decomposition + nilpotency-depth
  telescope, `cycle_openArc_not_entails_of_noUnitWinding` via pure `{0,1}` real permutation matrices, and
  disconnected `{2,3}` witness `cycle7_disconn_2_3_not_entails`);
  universal Evans–Richardson fixing equality for cross-scope intact-district kernels (`crossScope_fixing_eq`),
  full-kernel fixing simulation directly inside `GeneralTNGenInvDerivable` (`generalTNGenInv_simulates_fixing`),
  and binary bidirected triangle Loomis–Whitney Cauchy–Schwarz bound & Euclidean non-density
  (`triangle_sem_cauchy_schwarz_bound`, `triangle_crossScope_not_in_sem_closure`);
  rank-free `99aacc86` anchor-specific 34-buffer closure (`f99aacc86_one_ghost_residual`,
  `f99aacc86_anchor_specific_34_buffer`); and any-rank complete-multipartite hyperplane separation
  (`anyRank_symPow8_linIndep_no10collinear`), `k = 11 {3,7,10}` off-cubic collinearity
  (`k11_3710_offCubic_le17_collinear`), and sharp 12-point two-line common-root verification
  (`k11_sharp_twoLine_commonRoot`).
- `Causality.TCFeedbackCutAndInterpolation` (Module #121, 2026-12-07, Feedback-Edge Cut Uniform Cutoff, `99aacc86` Outside-34-Buffer Non-Necessity, Multilinear Interpolation Counterexample, & Triangle Marginal Non-Separation):
  general degree-2 feedback-edge cut uniform dimension cutoff (`degree2_feedbackCut_uniform_cutoff`,
  compressing every premise-unsummed feedback edge to dimension `1` and all remaining forest edges to
  `≤ (2(q+1))^n`) with concrete instantiations on the degree-2 figure-eight (`figure8_feedbackCut_cutoff`)
  and `Θ`-graph (`theta_feedbackCut_cutoff`); exact 3-point `(3,-3,1)` witness on `99aacc86` proving
  common root `x^{⊗ 5}` (`f99_ex_hK`), zero anchor-specific 34-buffer intersections in BOTH directions
  (`f99_ex_zero_34buffer_21`, `f99_ex_zero_34buffer_12`), yet forced endpoint equality for every sink
  (`f99aacc86_outside_34buffer_still_entails`); exact 2-node binary `A → B` multilinear kernel-interpolation
  counterexample with `Δ P_t(B=1) = t(1-t)/16 ≠ 0` for every `t ∈ (0, 1)` (`twoNode_multilinear_interp_breaks_input`)
  contrasted with jointly-affine interpolation (`jointly_affine_interp_preserves`); and exact rational
  `ε = 1/64` spanning-tree SEM perturbation proving ordinary-marginal identifiability on the binary
  bidirected triangle coincides with superset containment and `CrossScopeDistrictModel`-identifiability
  (`triangle_marginal_PGIdentifiable_iff_contains`, `triangle_marginal_no_crossScope_separation`).
- `Causality.TCGluingAndDepolarizingLift` (Module #122, 2026-12-07, Observed-Vertex Gluing Decomposition, Non-Simultaneous Nilpotent Algebra, Depolarizing Cross-Scope Contraction, & `99aacc86` Four-Test Evader):
  general observed-vertex gluing equivalence (`hyperTNEntails_gluing_iff`) decomposing ANY finite hypergraph
  across observed shared vertices into independent pieces, yielding the exact unbounded observed-hub
  figure-eight dichotomy (`figure8_observedHub_hyperTNEntails_iff`, with ZERO eligible feedback cuts!);
  non-simultaneous Fitting obstruction showing two individually nilpotent shift matrices generate the
  entire matrix algebra `Matrix (Fin n) (Fin n) ℝ` via single monomial units `E_{i,j}`
  (`nilpotent_shifts_nilpotent`, `nilpotent_shifts_monomial_unit`, `nilpotent_shifts_generate_matrix_alg`);
  exact depolarizing-channel contraction endomorphism on `CrossScopeDistrictModel G D` for arbitrary finite
  ADMGs and domains (`depolModel`), preserving exact agreement on every downward-closed scope family
  (`depolModel_eq_of_downward_eq`) and maintaining target separation arbitrarily close to uniform
  (`depolModel_exists_small_sep`, zero `Analysis`); and exact 5-point Lagrange `99aacc86` frame geometry
  realizing `⨂ x_i` (`f99_fourTest_hK`) while simultaneously escaping all four span/buffer obstructions
  (`f99_fourTest_escapes_all`).
- `Causality.TCPartialDepolAndDoubleTriangle` (Module #123, 2026-12-07, Universal `≤ 3`-Premise Scalar Cutoff, Sharp Double-Triangle `d = 1 → 2` Phase Transition, Selective Partial-Sink Depolarization, & Rank-Free Diamond Residual Reductions):
  universal `≤ 3`-premise scalar cutoff (`le3_premises_hyperTNEntails_iff_dim1`) proving that on ANY
  finite hypergraph (arbitrary degree, arbitrary cycles, even disconnected boundary-closed premises),
  `≤ 3` premises ALWAYS have sharp dimension cutoff `d = 1`; sharp coupled-lobe double-triangle `d = 1 → 2`
  phase transition on `{h,x}, {x,y}, {h,x,y}, {h,y,u,v}` (unobserved hub, cross-lobe coupling, zero
  feedback cuts: `dt_3_6_7_29_properties`, `dt_3_6_7_29_entails_dim1`, `dt_three_reps_not_entails_dim2`
  simultaneously refuting all three 4-premise symmetry representatives via a single rational diagonal
  dim-2 witness `2 ≠ 8`); selective partial-sink depolarization endomorphism `partialDepolModel` on
  arbitrary finite ADMGs/domains preserving arbitrary non-upward-closed partial-scope premises whenever
  `L` contains no strict directed ancestor of `X` in `G[V \ Y]`
  (`partialDepolModel_preserves_query_of_noStrictAnc`, `partialDepolModel_exists_small_sep_query`),
  plus the explicit 4-node binary triangle + edge (`A ↔ C ↔ D ↔ A, A → B`) witness where full `depolModel`
  breaks `P(B)` agreement by `3 λ (λ - 1) / 64` while selective sink-only `partialDepolModel` (`L = {B}`)
  preserves both premises and target separation (`5 λ / 64`), and an independent-triangle positive SEM twin
  refutes `PGIdentifiableOn` (`triEdge_fullDepol_breaks_but_partialDepol_and_SEM_separate`); and rank-free
  diamond residual reductions (`f99aacc86_wire2_residual_eq` reducing `T₁ - T₂` to the single wire-2
  ghost residual whose core replacement vanishes identically, and `k11_twoCubicRow_ghostCancel` proving
  exact rank-free 4-ghost cancellation between disjoint model-A cubic rows on `k = 11 {3,7,10}`).
- `Causality.TCSwitchObstructionAndProtectedTriangle` (Module #124, 2026-12-07, Universal Switch-Closure Dichotomy, Unsummed-Leg Slicing, 5-Premise Double-Triangle Transition, Protected-Triangle Non-Separation, & Spectral Support Lower Bound):
  universal one-switch shared-tensor compiler no-go (`oneSwitch_hyperTNEntails_iff`), exact graph
  dichotomy for arbitrarily many boundary-closed premises each hitting `≤ 2` changing factors
  (`le2_switchesPerPremise_hyperTNEntails_iff`), and universal `≤ 3`-changing-factor `d = 1` cutoff
  (`le3_changingFactors_hyperTNEntails_iff_dim1`); simultaneous dimension-1 slicing of permanently
  open unsummed legs on arbitrary finite hypergraphs (`hyperTNEntails_slice_unsummed_legs`),
  nonsingular dim-1 refutation of the candidate `⟨g | g = 1⟩`, `w = g^2` relator-arc gadget
  (`relatorArc_g_eq_1_not_entails_dim1`), and sharp 5-premise double-triangle unobserved-hub
  transition `{h,x}, {h,x,y,u}, {h,x,y,v}, {h,u,v}, {h,y,u,v}` (`dt_5prem_unobsHub_properties`,
  `dt_5prem_unobsHub_entails_dim1`, `dt_5prem_unobsHub_not_entails_dim2` via coupled rational dim-2
  witness `4 ≠ 1`); protected-triangle non-separation on Graph A (`graphA_target_PGIdentifiableOn_iff`,
  exact `↔` characterization over any finite domain via centered-contrast perturbation) and Graph B
  (`graphB_invChanModel`, `graphB_invChanModel_preserves_premises`,
  `graphB_invChanModel_exists_small_sep` via exact inverse-channel compensation `M_λ · M_λ⁻¹ = I`);
  and the `2^m` / `2^{m-1}` prime-power spectral-support lower bound
  (`prod_zmod_zeroLineSums_card_ge_two_pow`, `two_spectra_dim_ge_two_pow_pred`).
- `Causality.TCGoal2AClosureAndSingletonSep` (Module #125, 2026-12-07, All-Domain Goal 2A Closures: Observational-Target & Valid-Carrier Gap A Closure, Single-Input Arbitrary-Target Completeness, Connected-Target Dichotomy, & Fixed-Domain Singleton-Alphabet Separation):
  exact bow-free 4-node fixed-domain separation `singletonSepGraph` (`0 ↔ 1 ↔ 2, 0 → 2, 0,1,2 → 3`)
  with singleton `Dom 0 = PUnit`, proving `PGIdentifiableOn` via SEM `P_0(1,2) = P(1,2)` while
  `CrossScopeIdentifiableOn` fails (`1/8 ≠ 3/8`: `singletonSep_bowFree`,
  `singletonSep_SEM_PGIdentifiableOn`, `singletonSep_crossScope_separates`); exact connected-target
  characterization when `S = ancIn(V \ Y_T, X_T)` is a single c-component and every external parent
  of `S` shares a bidirected edge with `S` (`connectedTarget_GeneralTNGenInv_of_covered`,
  `connectedTarget_not_PGIdentifiableOn_of_not_covered`, `connectedTarget_PGIdentifiableOn_iff`,
  `connectedTarget_allDomain_equiv` over all domains with `|D_v| ≥ 2` and all-domain 4-way
  equivalence `GeneralTNGenInv ↔ CrossScope ↔ PGIdentifiable ↔ ConnectedTargetCovered`); complete
  closure of BOTH Goal 2A gaps for ANY single partial-scope premise `(X₁, Y₁)` and ANY arbitrary
  target `(X_T, Y_T)` (`crossScope_r2_eq`, `singleInput_sufficient_of_good`,
  `lift_strictPos_latProj_generalTarget`, `singleInput_necessary_of_PGIdentifiable`,
  `singleInput_all_equiv` establishing the full 5-way equivalence `TC ↔ GeneralTNGenInv ↔
  CrossScope ↔ PGIdentifiable ↔ SingleInputTargetGood`); and full all-domain Gap A closure
  (`PGIdentifiable ↔ CrossScopeIdentifiable`) for EVERY valid-carrier target and EVERY observational
  target `(X_T, ∅)` with arbitrary partial interventional premises (`crossScope_to_rowNorm_signedDAG`
  exact Walsh-Fourier row-normalized realization on `expandedDAG G` without `CarrierClean`,
  `carrierValid_premise_eq` topological prefix-ratio invariance,
  `validCarrier_PGIdentifiable_iff_crossScope`, and `obsTarget_PGIdentifiable_iff_crossScope` via
  ancestral pruning to `S = ancIn(V, X_T)` and uniform-Bool restoration of `V \ S`).
- `Causality.TCDoubleTriangleCutoffAndWalshObstruction` (Module #126, 2026-12-07, Sharp Double-Triangle `d = 2` Closure, Common-Mask Walsh Fourier-Projection Obstruction, Fully-Reported DAG Gap B Closure, & Regular-at-Zero Polynomial Involution-Decoder No-Go):
  universal square-zero trace vanishing over arbitrary fields (`matrix_trace_eq_zero_of_sq_eq_zero`)
  and 6-line square-zero nilpotency closure of the final two 6-premise double-triangle orbits
  `{3,6,13,23,27,29}` and `{3,6,13,23,24,29}` (`dt_orbit2_properties`, `dt_orbit1_properties`,
  `dt_orbit2_entails_allDimK`, `dt_orbit2_hyperTNEntails`, `dt_orbit1_entails_allDimK`,
  `dt_orbit1_hyperTNEntails`), completing the sharp all-family double-triangle cutoff `d = 2`;
  common-mask Walsh character orthogonality and exact Fourier-projection reconstruction of every
  interventional query from observational agreement (`walsh_characters_distinct`,
  `commonMask_fourier_reconstruction`, `commonMask_obs_eq_implies_interventional_eq`, subsuming
  `#76` via `universalEdgeBitLiftSpec`), concrete 4-node proper partial-premise witness
  `walshObsGraph` (`B → A, Y → A, A → L; B ↔ Y ↔ A`, premises `{P(B,Y,A), P(A | do(B))}`, target
  `P(A | do(Y))`) with strictly positive binary SEM twins (`3/8 ≠ 5/8`, `walshObs_not_PGIdentifiableOn`,
  `walshObs_not_PGIdentifiable`) where every common-mask lift forces target equality from `P(B,Y,A)`
  alone (`walshObs_commonMask_forces_target_eq`), and 3-node Markovian pruning qualification
  (`pruneQual_not_carrierValid`); complete Goal 2A Gap B closure for all fully-reported
  interventional targets `X_T = univ \ Y_T` on all finite Markovian DAGs (`DAGFullyReportedCovered`,
  `dag_fullyReported_PGIdentifiableOn_iff` for `∀ v, 2 ≤ |D.Dom v|`, and all-domain 5-way
  equivalence `dag_fullyReported_allDomain_equiv`); and zero-`Analysis` scale-invariance &
  regular-at-zero polynomial involution-decoder no-go (`hyperTN_scale_preserves_twin`,
  `real_idempotent_trace_eq_finrank`, `real_idempotent_eq_zero_iff_trace_eq_zero`,
  `poly_involution_trace_const`, `poly_involution_ne_one_at_zero_iff`).
- `Causality.TCChannelTransferAndProtectedPairs` (Module #127, 2026-12-07, Non-Character-Exposing Channel-`A` SEM Transport, Universal SEM Consistency Bound, Leaf Obstruction, & Protected-Pair Characterization):
  exact algebraic core (`categorical_three_moment`, `gate1_residual_solve`, `channel_gap`);
  non-character-exposing 3-state latent channel-`A` transport on `walshObsGraph` preserving the
  original observed alphabets without `CarrierValid` (`gate1_realize_channelA`,
  `gate1_crossScope_twin_to_SEM`) plus sharpness of 3 states on ternary `A` (`gate1_three_state_sharp`);
  2-state fair-sign channel-`A` transport on the projected bow `Y ↔ A, Y → A` (`bow_realize_channelA`,
  `bow_crossScope_twin_to_SEM`); universal SEM consistency inequality `P(B=b, A=a) ≤ P(A=a | do(B=b))`
  for all finite ADMGs (`sem_do_ge_obs`), concrete bow violation (`bow_consistency_obstruction`,
  `2/5 > 1/8`), and leaf-premise channel break (`bow_leaf_channel_breaks`, `(1-t)(1/2 - 3/5)/4 ≠ 0`);
  and exact protected-pair characterization (`nested_parent_pair_realizes`,
  `nested_parent_pair_causalModel`, `chsh_sem_bound`, `exclusive_parent_chsh_obstruction` achieving `3 > 2`).
- `Causality.TCGenInvOrbitAndInForestGapB` (Module #128, 2026-12-07, Pure Syntactic `GenInvTNEq` Double-Triangle Closure & Multi-Input Non-Ancestral Gap B Completeness on Directed In-Forests & Multi-Root Stars):
  integer sitewise patching (`dt_orbit2_affRel_patch_weights`: `χ₃₁ = χ₃ + χ₆ - χ₁₃ - χ₂₃ + 2 χ₂₉`)
  ruling out `AffRel` twins (`dt_orbit2_no_affRel_twin`, `dt_orbit1_no_affRel_twin`); pure syntactic
  `GenInvTNEq` derivations of BOTH double-triangle 6-premise orbits using ONE inner inverse
  (`dt_orbit2_genInvTNEq`, `dt_orbit1_genInvTNEq`, `dt_orbit2_open_sandwich`,
  `dt_close_sandwich_of_innerInv`, `dt_orbit2_entails_via_innerInv`, `dt_orbit1_entails_via_innerInv`);
  complete multi-input non-ancestral Gap B closure on ALL out-degree-`≤ 1` Markovian DAGs with zero
  `CarrierClean` (`inForest_multiInput_allDomain_equiv` via rooted hidden-ancestor block extraction,
  binary-coloring reachability, and quotient-term positive rational SEM twins); and binary-cube
  dichotomy on multi-root common-sink stars (`star_PGIdentifiableOn_binary_iff`,
  `star_multiInput_allDomain_equiv`) plus 4-node fixed-child witness (`star4Fixed_not_PGIdentifiable`,
  `13/24 ≠ 7/12`; `star4Fixed_with_joint_GeneralTNGenInvIdentifies`).
- `Causality.TCTwoPortNoGoAndAbelianCompiler` (Module #129, 2026-12-07, Local Two-Port Matrix-Pair Dichotomy, Full-Image Ratio-Decoder No-Go, & Common-Frame Abelian Compiler Obstruction):
  single-incidence two-port operations (`localize_zero_outside`, `filter_open_port`,
  `connected_contract_blockSum`, `twoPort_null_pair_universal`) and full dichotomy over arbitrary
  fields `K` (`twoPort_matrixPair_dichotomy`); full-image automorphism and `PGL` involution
  ratio-decoder no-go (`no_nontrivial_fullImage_ratio`, `no_projective_involution_ratio`); and
  exact multiplicative-character characterization of the common-frame two-leg word compiler
  (`twoPort_word_twin_iff_character`), passing Gates 1–3 (`commonFrame_gate1_entails`,
  `commonFrame_gate2_entails`, `commonFrame_gate3_entails`), admitting the 7-factor `Z₂` twin and
  `d = 3` ratio failure (`commonFrame_z2_positive_twin`), yet failing completeness on `S₃`
  (`commonFrame_S3_completeness_failure`: `⟨g, h | g² = h² = (gh)³ = 1⟩, w = [g, h]`).
- `Causality.TCErasureGapAClosures` (Module #130, 2026-12-08, Erasure-Channel Gap A Closures & Protected-Set Joint SEM Transport):
  joint SEM realization on original alphabets for the protected bow + leaf (`protectedBowLeaf_crossScope_twin_to_SEM`),
  protected triangle + sink (`protectedTriangle_crossScope_twin_to_SEM`, `triangleSink_gapA`), and
  protected CHSH pair + sink (`chshSink_gapA`); plus two broad all-domain Gap A erasure-transport
  theorems allowing an arbitrary upstream Markovian DAG feeding a residual ADMG of directed height `≤ 1`
  (`upstreamHeightOne_crossScope_twin_to_SEM`, `upstreamHeightOne_gapA`) or with every residual directed
  arrow paralleled by a bidirected edge (`residualArrowsParalleled_crossScope_twin_to_SEM`,
  `residualArrowsParalleled_gapA`, `completeBidir_gapA`).
- `Causality.TCDAGObsAndOneForkGapB` (Module #131, 2026-12-08, Hidden-Fork Gap B Closures, Pure Syntactic `C₆` `GenInvTNEq`, & `ofEq`-Only Cover Compilation):
  unconditional Markovian DAG equivalence `dag_PGIdentifiable_iff_crossScope` (`dag_PGIdentifiableOn_iff_crossScopeOn`);
  hidden-exit / guard-hypergraph Gap B closure (`generalTNGenInv_of_guardHyperTNEntails`, `guardTwin_not_PG`,
  `dag_noHiddenExit_gapB`), closing Gap B for ALL observational targets on ALL Markovian DAGs
  (`dag_obs_gapB`, `dag_obs_allDomain_equiv`), ALL targets on Markovian DAGs with at most one fork
  (`dag_one_fork_gapB`, `dag_one_fork_allDomain_equiv`), and ALL targets on EVERY Markovian DAG with
  `≤ 5` vertices (`dag_card_le_five_gapB`, `dag_card_le_five_allDomain_equiv`); explicit pure syntactic
  `GenInvTNEq` derivation of the 6-cycle `C₆` (`c6_genInvTNEq`, `c6_no_affRel_twin`,
  `c6_hyperTNEntailsK_allFields`); and `ofEq`-only compilation of fully-reported factor covers into
  `EqGeneralTNGenInvDerivable` (`ofEq_of_fullyReportedCover`, `tc_of_fullyReportedCover`,
  `openPorts_factor_covered`).
- `Causality.TCMultiPortNoGoAndTheta122` (Module #132, 2026-12-08, Multi-Port Ratio-Decoder No-Go, Sharp `Θ(1,2,2)` `d = 2` Cutoff, Unobserved-Hub `C₃ ∨ C₄` Unit Grid-Walk, & Synchronized Parallel-Path `Θ`-to-Cycle Reduction):
  multi-incidence two-port matrix-pair dichotomy over arbitrary fields `K` for internally connected
  two-port scopes (`multiPort_null_pair_universal`, `multiPort_matrixPair_dichotomy`,
  `multiPort_no_nontrivial_fullImage_ratio`, `multiPort_no_projective_involution_ratio`) with
  exact sharpness witnesses (`sharpness_drop_S_conn`, `sharpness_drop_prem_conn`); complete sharp
  cutoff `d = 2` across all `2¹³ = 8,192` connected exact-boundary families on `Θ(1,2,2)` over `ℝ`
  and `ℂ` (`theta122_checkSubtree_true`, `theta122_census_complete`, `allSepCerts_fullValid`,
  `theta122_cutoff_real`, `theta122_cutoff_complex`, `theta122_sharp`); unobserved-hub zero-cut
  `C₃ ∨ C₄` unit-grid-walk entailment (`anchoredGrid_trace_eq_of_unitWalk`,
  `c3c4_unobservedHub_hyperTNEntailsK`, `c3c4_unobservedHub_hyperTNEntails`); and synchronized
  parallel-path `Θ`-to-cycle zipping (`evalSubTNK_zipNet`, `theta_parallelPath_entailsK_iff`,
  `theta_parallelPath_entails_iff`).
- `Causality.TCAllDomainGoal2AComplete` (Module #133, 2026-12-08, **LANDMARK UNCONDITIONAL CLOSURE OF GOAL 2A / OPEN PROBLEM 1 ON ALL FINITE SEMI-MARKOVIAN ADMGs**):
  for **EVERY** finite semi-Markovian ADMG `G` and **EVERY** disjoint partial interventional query
  `(𝒟, X_T, Y_T)`, proves unconditionally over all finite observed domains (both unrestricted and
  non-singleton `∀ v, 2 ≤ Fintype.card (D.Dom v)`) the complete three-way equivalence
  `PGIdentifiable G 𝒟 X_T Y_T ↔ CrossScopeIdentifiable G 𝒟 X_T Y_T ↔ GeneralTNGenInvIdentifies G 𝒟 X_T Y_T`
  (`allDomain_gapA_of_districtGuard`, `allDomain_gapB_of_districtGuard`,
  `allDomain_goal2A_complete`, `allDomain_goal2A_nonSingleton`), via finite district-guard
  stabilization (`stabilize_reports_eq_inter`, `stabilize_retained_sequent`, `stabilize_stationary`,
  `districtGuard_entails_implies_generalTNGenInv`), bidirected spanning-tree sign factors
  (`treeLabel_expect_eq_fullFactor`), latent-anchor existence (`projected_component_has_vertex_or_latent_anchor`),
  routed noisy-channel rejection gadgets (`xorRoute_zero_at_each_report`, `gadFactor_zero_self`,
  `gadFactor_target_pos`, `districtGuard_topCoeff_eq_pos_mul`), and positive SEM extraction
  (`not_hyperTNEntails_districtGuard_implies_not_PG_nonSingleton`,
  `not_hyperTNEntails_districtGuard_implies_not_PG`), plus the concrete Section 5 mixed-graph
  latent-anchor witness (`witness5_isPositive`, `witness5_obs_agree`, `witness5_split_agree`,
  `witness5_target_vals`: `257/1024 ≠ 129/512`, gap `1/1024`).
- `Causality.TCRationalTransportAndFieldAffRelNoGo` (Module #134, 2026-12-08, Finite-Group `AffRel` Doubled-Network No-Go, Separable Trace-Dual Descent, & Characteristic-Zero Field-SEM Rational Transport):
  proves that ANY finite-abelian-group `AffRel` twin lifts via doubled-network `{0, 1}` indicator
  tensors to refute `HyperTNEntailsK K` over every char-0 field `K` (`affCoset_projectedFiberCard`,
  `affFiber_card_eq_homKer`, `evalSubTNK_doubledAffTensor`, `finiteAffRelTwin_not_hyperTNEntailsK`,
  `finiteAffRelTwin_not_hyperTNEntails`, `z2AffReg_target_counts`); proves trace-dual basis descent
  along finite separable field extensions for arbitrary leg multiplicities and cyclic virtual
  incidence graphs (`trace_dual_merge`, `trace_dual_sum_one`, `traceTransfer_of_dualBasis`,
  `traceTransfer_componentTwin`, `complexComponentTwin_real`, `quadTriangle_delta2_verified`,
  `quadTriangle_deltaNeg1_verified`); proves soundness of all 10 `EqGeneralTNGenInvDerivable`
  constructors on all-marginal-nonzero char-0 field SEMs (`fieldCausalModel_poly_transfer`,
  `EqGeneralTNGenInvDerivable.sound_fieldSEM`, `extraction_component_r2`) and Zariski maximal-ideal
  + trace descent to `ℚ` (`charZeroComponentTwin_to_rat`, `realComponentTwin_rat`,
  `complexComponentTwin_rat`), ruling out all regular char-0 / `ℂ` field-SEM and finite-group
  `AffRel` witnesses as separators of pure syntactic `EqGeneralTNGenInvIdentifies`.
- `Causality.TCTheta222AndFigure8ClosedLobes` (Module #135, 2026-12-08, Closed-Lobe `C_m ∨ C_n` Cutoff, Paired/Fused/Separate-Hub `Θ(2,2,2)` Decidability, Tag-Code Dichotomy, & Gauge-Weight Target-Visible Ratio-Decoder No-Go):
  complete reduction and sharp cutoff `d = 2` over `ℝ` and `ℂ` for all closed-lobe `C_m ∨ C_n`
  families (`figure8_closedHub_entails_iff`, `cycle_real_iff_complex`,
  `figure8_closedHub_34_real_cutoff`, `figure8_closedHub_34_complex_cutoff`,
  `figure8_closedHub_34_sharp`); exact 16-state decidability & sharp `d = 2` cutoff for all `2,048`
  paired-hub `Θ(2,2,2)` families (`theta_pairedHub_iff`, `theta_pairedHub_cutoff_two`) and exact
  `TwinLE` reduction of all `48,349` fused-hub `Θ(2,2,2)` families to `Θ(1,2,2)` at `d = 2`
  (`theta_fusedHub_twinLE_iff`, `theta_fusedHub_anyPair_twinLE_iff`); exact pairwise-intersection
  dichotomy for universal tag codes on `Θ(2,...,2)` (`no_disjoint_contraction_code`,
  `exists_shareCode_of_pairwiseIntersecting`, `exists_ternaryThresholdCode`, `thetaMArm_tagCode_lift`,
  `thetaMArm_shareCode_lift`, `theta_thresholdCode_lift`); reversible-move / signed-count / binary
  shift-twin / DFA row-span (`2^s`) decidability core for ALL separate-hub `Θ(2,...,2)` families
  with singular rectangular arms (`shiftTerm_eq_of_reversible_move`,
  `separateHub_target_eq_of_zeroSignedCount`, `exists_modulus_separating_subgroup`,
  `finiteCosetIndicator_signedCount`, `separateHub_exists_binaryShiftTwin`,
  `binaryFiberCount_rowSpanZero`, `binaryFiberCount_diff_bound`); and gauge-weight two-mode null
  injection killing target-visible projective-torsion ratio decoders even under port disconnection
  (`annihilator_append_two_modes`, `singleton_gauge_twin`, `two_mode_full_target_zero`,
  `visibleRatio_not_projectiveTorsion_of_weight`, `portDisconn_gaugeWeight_and_disconnects`,
  `portDisconn_hankel_dets`).
- `Causality.TCPureSyntaxAndCharPCycles` (Module #136, 2026-12-09, Characteristic-`p` Cycle Dichotomy, Pure Syntactic `GenInvTNEq` Completeness on `Θ(1,2,2)` & Closed-Lobe `C₃ ∨ C₄`, & All-Characteristic Regular Field-SEM Soundness):
  complete positive-characteristic open-arc cycle classification via Frobenius trace `tr(T^{p^a}) = tr(T)^{p^a}`
  (`trace_frobenius_pow`, `cycle_openArc_entailsK_iff_pPowerWinding`, `c3_winding2_entails_char2`,
  `c3_winding2_not_entails_charNe2`); pure syntactic `GenInvTNEq` compilation of all entailing `Θ(1,2,2)`
  families (`genInvTNEq_switch_step`, `fourFactor_chord_genInvTNEq`, `theta122_sliced_genInvTNEq`,
  `genInvTNEq_of_isSwitchEntailing`, `theta122_genInvTNEq_iff_entails`), short cycles `C₃, C₄`
  (`shortCycle_genInvTNEq_iff_entails`), and all closed-lobe `C₃ ∨ C₄` families
  (`closedLobe34_genInvTNEq_iff_entails`), lifting to `ofEq`-only graph derivations (`eqOnly_of_guardGenInvTNEq`,
  `eqOnly_of_guardTheta122`, `eqOnly_of_guardClosedLobe34`); and all-characteristic regular field-SEM soundness
  of `EqGeneralTNGenInvDerivable` (`fieldCausalModel_intPoly_transfer`,
  `EqGeneralTNGenInvDerivable.sound_fieldSEM_allChar`, `regular_F2_cannot_separate`,
  `regular_F3_binary_cannot_separate`, `cyclicAnchor_rejection_char2`, `f16Bow_regular_separating_twin`,
  `separateHub_charP_lifts_to_rat`).
- `Causality.TCSeparateTheta222AndMixedWedge` (Module #137, 2026-12-09, Complete Classification of All `2¹⁹ = 524,288` Separate-Hub `Θ(2,2,2)` Families, Kronecker Pencil Decomposition, & Mixed-Wedge `C₃ ∨ C₄` Cutoffs):
  complete integer-lattice characterization and sharp uniform cutoffs `d = 1` over `ℂ` and `d = 2` over `ℝ`
  (allowing arbitrary singular rectangular arm matrices) across all `524,288` separate-hub `Θ(2,2,2)` families
  via finite-orbit verification (`oneSource_128_check`, `twoSource_150_check`, `verifyClosure_all255`,
  `exactCert_allOrbits`, `totalNonemptyTally_val`, `theta222_separateHub_exact_counts`: `512,530` entailing,
  `11,742` real dim-1, `16` real dim-2, all `11,758` complex dim-1), Kronecker pencil normal form
  (`nilpotent_jordan_decomp`, `pencil_kronecker_decomp`, `theta222_extract_kronecker_triple`), unit-character
  and singular-arm elimination (`weightedC4_small`, `separateHub_midNonempty_small`, `unitCharacter_small`,
  `theta222_oneUnitDetecting_small`, `oneSource_tallPencil_complete`, `threeSingular_antichain_bound`,
  `threeSquare_layer_dichotomy`, `adjacentSource_slices_to_C4`, `twoSource_150_complete`,
  `threeSingular_complete`, `theta222_separateHub_entailsK_iff_intLattice`,
  `theta222_separateHub_cutoff_complex`, `theta222_separateHub_cutoff_real`,
  `theta222_singletonArm_separate_cutoff`, `theta222_separateHub_sharp_real_witness`,
  `mixedThetaFive_real1_entails_real2_twin`); plus `Θ(2,...,2)` complement dichotomy
  (`theta_twoByTwo_entails_iff_complement`), rectangular mixed-wedge `C_m ∨ C_n` reduction & sharp `d = 2`
  cutoff on `C₃ ∨ C₄` (`wedgeRect_twinLE_iff`, `wedgeRect_entails_iff`, `wedgeCellClosure_sound`,
  `wedgeRect34_cutoff_two`), and 6-premise mixed-wedge witness (`mixedWedgeSix_entailsLE_one`,
  `mixedWedgeSix_twinLE_two`: `2 ≠ 8`).
- `Causality.TCFieldEquivPointJoinAndSaturatedNoGo` (Module #138, 2026-12-09, Real-vs-Complex Field Separation at 7 Sites, Point-Join Composition, Saturated-Span 4-Mode Decoder No-Go, & Double-Coset Invertible `Θ` Criterion):
  characteristic-zero field equivalence for internally connected / degree-2 / `≤ 3`-premise / `≤ 3`-factor
  networks (`internallyConnected_charZero_entails_equiv`, `degreeTwo_charZero_entails_equiv`,
  `le3_premises_real_complex_iff`, `fewFactors_real_complex_iff`) and 4-site classification
  (`fourSite_deg3_minimal_gap`, `hadamard_det_sq_le`, `fourSite_singleLeg_real_complex_classification`);
  point-join composition theorems (`pointJoin_entails_of_left`, `pointJoin_entailsLE_of_right`,
  `pointJoin_twinLE_of_matching_targets`) producing the 7-site real-entailing / complex-dim-2-separating
  network (`sevenSite_entails_real`, `sevenSite_entails_complex_dim1`, `sevenSite_twin_complex_dim2`,
  `sevenSite_counts`); integral-span-saturated 4-mode matrix block injection killing target-visible
  projective-torsion ratio decoders (`satReadout_closed`, `satBlock_properties`, `saturatedMatrixBlock`,
  `annihilator_append_four_modes`, `saturated_append_four_modes_not_projectiveTorsion`,
  `saturated4_portDisconn_witness`); free-edge width bound & 3-edge path Kronecker obstruction
  (`freeEdge_twin_iff`, `freeEdge_width_le`, `path3_kronecker_obstruction`); and finite double-coset
  criterion for invertible separate-hub `Θ` networks (`finite_quotient_of_adjoin_int`,
  `separateTheta_inv_twin_iff_finiteDoubleCoset`, `free_times_freeAbelian_doubleCoset_separated_of_RZ`).
- `Causality.TCSharpDimJumpAndFieldSqrtNegOne` (Module #139, 2026-12-09, First Sharp `d = 2 → 3` Phase Transition on 5-Arm `Θ`, 4-Arm Lattice Failure, Five-Site `√(-1)` Field Gap, & Scalar/Rank-One Mixed `Θ(2,2,2)` & `C₃ ∨ C₄` Cutoffs):
  **FIRST SHARP `d = 2 → 3` PHASE TRANSITION (`theta5Jump_insideLattice`, `theta5Jump_dim_le_two`,
  `theta5Jump_not_twinLE_two`, `theta5Jump_twin_three`, `theta5Jump_sharp`):** 7 connected exact-boundary
  premises on 5-arm separate-hub `Θ(2,2,2,2,2)` force target agreement whenever the distinguished arm has
  dimension `≤ 2` (even with arbitrary singular rectangular maps on all other arms) and separate at `d = 3`
  (61 premise cells agree, targets `1 ≠ 0`), with sharp uniform cutoff `3` for all one-source `m`-arm `Θ`
  (`oneSource_tallGrid_entails_iff`, `oneSource_thetaM_cutoff_three`, `oneSource_thetaM_sharp_ge_five`);
  4-arm integer-lattice counterexample (`theta4_insideLattice`, `theta4_not_twinLE_one`, `theta4_twin_two`,
  `theta4_lattice_failure_sharp`); five-site `√(-1)` real-vs-`ℚ(i)`-vs-`ℂ` field separator
  (`commonLeg_entails_iff_chars`, `gauss5_entailsK_iff_no_sqrt_neg_one`, `gauss5_entails_real`,
  `gauss5_twin_complex_dim1`, `gauss5_not_entails_complex`, `gauss5_twin_gaussianRat_dim1`,
  `gauss5_not_entails_gaussianRat`, `gaussianRat_odd_pow_injective`: odd-power maps remain injective over
  `ℚ(i)`!, plus `2^r`-root hierarchy `powTwoCommonLeg_entails_iff_exactOrder`); and weighted-cycle /
  scalar-arm / proportional-rank-1 / dim-1-block `d = 2` cutoffs & non-rectangular witnesses on mixed
  `Θ(2,2,2)` and `C₃ ∨ C₄` (`weightedCycle_zeroWinding_weight_one`, `weightedCycle_unitWinding_traceRatio`,
  `mixedTheta_scalarArm_cutoff_two`, `mixedTheta_propRankOneArm_cutoff_two`, `mixedThetaSharp_insideLattice`,
  `mixedThetaSharp_not_twinLE_one`, `mixedThetaSharp_twin_two`, `figure8_scalarLobe1_cutoff_two`,
  `figure8_scalarLobe2_cutoff_two`, `figure8_openLobe_tagSlice`, `figure8_openLobe_dim1Blocks_cutoff_two`,
  `c3c4Nonrect_not_closedLobe`, `c3c4Nonrect_insideLattice`, `c3c4Nonrect_not_twinLE_one`,
  `c3c4Nonrect_twin_two`).
- `Causality.TCAllCyclesPureSyntaxAndGuardRealization` (Module #140, 2026-12-09, Pure Syntactic Fixed-Leg `GenInvTNEq` Completeness on ALL Unit-Winding Cycles & Closed-Lobe Figure-Eights, Unobserved-Hub `C₃ ∨ C₄` Grid Compilation, & Explicit Owned-District Causal ADMG Guard Realization):
  complete fixed-leg pure syntactic `GenInvTNEq` compilation for ALL unit-winding open-arc cycles `C_n`
  (`n ≥ 3`, handling arbitrary backward excursions `D ≥ n` via finite-step telescoping) and ALL closed-lobe
  figure-eights `C_m ∨ C_n` (`m, n ≥ 3`) (`cycle_openArc_genInvTNEq_of_unitWinding`,
  `cycle_genInvTNEq_iff_entails`, `cycle_openArc_genInvTNEq_iff_entails`,
  `closedLobe_genInvTNEq_iff_entails`, `eqOnly_of_guardCycle`, `eqOnly_of_guardClosedLobe`); pure syntactic
  `GenInvTNEq` compilation of Module #132's unobserved-hub zero-cut `C₃ ∨ C₄` anchored grid
  (`c3c4_unobservedHub_genInvTNEq`, `c3c4_unobservedHub_noCut_genInvTNEq`); and explicit causal ADMG
  owned-district guard realization of **EVERY** internally-connected boundary-closed hypergraph
  (`ownedTarget_dgT_eq_univ`, `owned_ccompOf_inl`, `owned_dgInc_eq_inc`, `owned_survives_iff_full_input`,
  `owned_shrink_fixed`, `owned_districtGuardPrem_eq`, `owned_PG_iff_hyperTNEntails`,
  `owned_eqOnly_of_genInvTNEq`, `owned_not_eqOnly_of_not_hyperTNEntailsK`,
  `charP_separator_implies_eqOnly_incomplete`: ANY char-0-entailing / char-`p`-failing internally-connected
  hypergraph immediately refutes graph-level `EqGeneralTNGenInvIdentifies` completeness!).
- `Causality.TCOneLongArmCutoffAndPrefixBarriers` (Module #141, 2026-12-09, One-Long-Arm Separate-Hub `Θ(k, 2, ..., 2)` Computable Cutoff, Prefix-Word & Profinite Group Barriers, Two-Cap Unipotent No-Go, & Dumbbell Bridge Width-3 Compression):
  complete computable cutoff for separate-hub `Θ(k, 2, ..., 2)` with one arbitrarily long arm allowing
  arbitrary singular rectangular maps, rational `0/1` witness construction, and char-0→char-`p` transfer
  (`evalWordState_eq_of_move`, `oneLong_fullSum_eq_of_zeroSignedCount`, `longPrefix_wordTest_iff`,
  `longPrefix_construct_ratTwin`, `longPrefix_ratZeroOne_of_charZero_failure`,
  `longPrefix_charZero_entails_implies_allChar`, `oneLongSeparateTheta_effective_cutoff_of_linRep`,
  `oneLongSeparateTheta_unrestricted_cutoff`) plus the sharp 6-premise `Θ(3,2,2)` invertible-vs-singular
  witness (`theta322_sixPrem_invertible_entails`, `theta322_sixPrem_entails_dim1`,
  `theta322_sixPrem_singular_twin_two`: targets `1 ≠ 2`); prefix-word & profinite hardness barriers blocking
  plain 2-arm fiber products, pair-surjective nilpotent quotients, and 3-arm multiplication tables
  (`thetaPrefix_target_cancel`, `twoArm_prefix_fiberProduct`, `pairSurjective_lowerCentralSeries_le`,
  `pairSurjective_nilpotent_reduction`, `threeArm_pairSurjective_abelian_reduction`,
  `threeArm_mulTable_abelianization`, `mulTable_S3_commutator_trivial`); two-cap parity-breaking unipotent
  block injection no-go (`chainUnip_pow_entry00`, `chainUnip_det`, `annihilator_choose_rootMult_ge`,
  `annihilator_append_choose_rootMult_ge`, `twoCap_unipotent_block_injection`,
  `twoCap_fails_all_singleCap_parity`); and exact rank-3 bridge compression on arbitrary-lobe dumbbells
  `C_m — C_n` (`bridge_rank3_compression`, `bridge_completion_sharp_three`, `dumbbell_bridge_width_three`,
  `dumbbell_twoSidedOpen_unbounded_rank`).
- `Causality.TCPureTheta222AndIntegralNoGo` (Module #142, 2026-12-09, Complete Pure `GenInvTNEq` Compilation of All 512,530 Entailing Separate-Hub `Θ(2,2,2)` Families, Ordered Joint-Cut `C_m ∨ C_n` & Multi-Long-Arm Prefix Compilers, Integral Premise-Ideal Obstruction, Affine `p`-Group Lifting, `ℝP²` Face Test, & Fano Width-3 Twin):
  complete fixed-leg pure syntactic `GenInvTNEq` compilation for **ALL 512,530** entailing separate-hub
  `Θ(2,2,2)` families (with optional midpoint observations, closing the final two symmetry orbits of sizes
  26,760 and 34,440 via adjacent-source conditional axis switches, all-characteristic transfer, and owned-district
  ADMG guard lift) (`axisDecor_leftPull`, `axisDecor_rightPull`, `sourceRecolor_decorated`, `sinkRecolor_decorated`,
  `middleProjector_of_commonSource`, `tallEdge_oneSinkSwap`, `theta_oneSource_genInvTNEq_of_tallPath`,
  `theta_oneSource_entails_iff_genInvTNEq`, `theta_oneSink_genInvTNEq_of_tallPath`,
  `adjacentSource_conditionalAxisSwitch`, `theta_adjacentSource_genInvTNEq_of_projTallPath`,
  `observedAxis_lift_endpointSwap`, `theta_observedMid_oneSource_genInvTNEq`, `theta3_residual_26760_genInvTNEq`,
  `theta3_residual_34440_genInvTNEq`, `theta3_separate_entails_iff_genInvTNEq`,
  `theta3_separate_entails_allChar`, `theta3_separate_pureCount_512530`, `eqOnly_of_guardSepTheta222`,
  `owned_eqOnly_of_sepTheta222`); pure `GenInvTNEq` compilation of ordered joint cuts on `C_m ∨ C_n` and singular
  non-switch `C₄ ∨ C₅` witness (`pairLegSubstitution_preserves_disjoint`, `arcPhysicalRegroup`,
  `wedge_jointCuts_genInvTNEq`, `c4c5_orderedCut_genInvTNEq`, `c4c5_orderedCut_not_switch_reachable`,
  `c4c5_singular_witness_168`); source-anchored multi-long-arm prefix pure `GenInvTNEq` compiler
  (`properSuffix_pull_right`, `sourceMinPrefix_swap_decorated`, `oneAxisPrefixSwap_decorated`,
  `fullSuffixBatch_exactSinkSwap`, `prefixAnchored_genInvTNEq_of_wordPath`); integral premise-ideal obstruction
  ruling out prime division of ordinary ideal identities (`int_smul_fullDelta_mem_iff_switch`,
  `fullDelta_pow_not_mem`), constant-weight affine `p`-group char-`p`→char-0 lifting
  (`affinePGroupFibers_commonPower`, `affinePGroup_charP_lifts_to_charZero`), `ℝP²` face scalar-vs-ideal
  separation (`rp2_face_scalar_entails`, `rp2_face_not_switch`, `rp2_face_not_in_ideal_and_pow`,
  `rp2_face_charge_bijection`), and Fano line width-3 rational witness (`fano_line_twin_width3`).
- `Causality.TCFourArmCutoffAndTheta322Ranks` (Module #143, 2026-12-09, Four-Arm `Θ(2,2,2,2)` Sharp One-Source Cutoff `2`, Hinge-Cover `4,260,934,695 / 4,294,967,296` Multi-Source Bound, Anchored `Θ(3,2,2)` Sharp Cutoff `2`, Length-Independent `Θ(k,2,2)` Observed-Short Cutoff `1`, & Mixed-Theta / Wedge Reductions):
  complete classification of all `16,777,216` labeled 4-arm one-source `Θ(2,2,2,2)` families (`16,543,368`
  entail, sharp uniform cutoff `2` over both `ℝ` and `ℂ`, proving `m = 5` is the first one-source `d = 2 → 3`
  arm count!) (`fixedMidpoint_delete_axis_twinLE`, `fixedMidpoint_delete_axis`,
  `normalizedBooleanWalk_implies_tallConnected`, `normalizedBooleanWalk_entails`, `thetaMArm_real_dim1_iff`,
  `theta4_normalized_counts`, `theta4_oneSource_cutoff_two_real`, `theta4_oneSource_cutoff_two_complex`,
  `theta4_oneSource_complex_dim1_iff`, `five_is_first_oneSource_dimThree_armCount`,
  `theta4_oneSource_labelledCounts`); multi-source 4-arm Kronecker-quad & hinge-cover criteria bounding
  `4,260,934,695 / 4,294,967,296` (99.21%) separate-hub 4-arm families at width `2`
  (`independentVaryingArms_entails`, `theta4_extract_kronecker_quad`, `theta4_hingedUnit_not_inIntSiteSpan`,
  `theta4_hingeCover_criterion1_cutoff_two`, `theta4_fullCover_entails`,
  `theta4_hingeCover_criterion2_cutoff_two`, `theta4_hingeCover_exact_count`); sharp cutoff `2` on anchored
  `Θ(3,2,2)` (`theta322_anchored_checkSubtree_true`, `anchored322_cutoff_two`, `anchored322_cutoff_two_sharp`)
  and length-independent sharp cutoff `1` on `Θ(k,2,2)` with either short midpoint observed
  (`seamArcs_oddWinding_implies_unitWinding`, `oneLong_observedShort_entails_iff_unitWinding`,
  `oneLong_observedShort_cutoff_one`); plus common-midpoint mixed `Θ(2,2,2)` → `Θ(1,2,2)` & common-complementary-path
  `C_m ∨ C_n` → `C_n` reductions and explicit rank-2 witnesses (`mixedTheta_commonMidpoint_reduces_theta122`,
  `mixedTheta_commonMidpoint_cutoff_two_real`, `mixedTheta_commonMidpoint_cutoff_two_complex`,
  `wedge_commonCompPath_reduces_cycle`, `mixedTheta_rank2_threeArms_witness`,
  `wedge_rank2_hubFlattening_witness`).
- `Causality.TCTwoLongArmDecidableAndNonabelian` (Module #144, 2026-12-09, Two-Long-Arm Invertible Separate-Hub `Θ(k₁, k₂, 2, ..., 2)` Decidability via Weighted Bipartite Elimination, First Non-Abelian `D₄`/`S₃` Width-2 Witnesses, Coordinatewise-Anchored Singular Multi-Long-Arm Decidability, & Left-Observable Two-Sided-Open Dumbbell Reduction):
  terminating weighted bipartite prefix elimination & Smith-form finite-quotient obstruction proving
  **decidability and computable uniform cutoff** for invertible separate-hub two-long-arm `Θ(k₁, k₂, 2, ..., 2)`
  with arbitrarily many short arms, plus structured short-arm singular pencil extensions
  (`intSpanDecideWithCert_spec`, `weightedPrefixFiber`, `weightedPrefixElim_words`,
  `weightedPrefixElim_finiteQuotient_forward`, `alphabet_sum_strict_unless_matching`,
  `cyclicCount_not_periodic`, `cyclicCount_powerConjugacy`, `weightedMatching_finiteObstruction`,
  `weightedMatching_iff_smithTest`, `weightedElim_spec`, `weightedPrefixElim`,
  `twoLong_separate_invertible_decidable_and_cutoff`, `twoLong_separate_invertible_decidable`,
  `twoLong_separate_invertible_cutoff`, `twoLong_topology_uniform_cutoff`, `shortNonunit_width_le_four`,
  `shortPencil_mixedMixed_decidable`, `shortPencil_uniformUniform_decidable`); **FIRST GENUINE NON-ABELIAN
  BREACHES** escaping every abelian prefix test: rational width-2 `D₄` witness on `Θ(3,3,2)` (24 open entries
  agree, targets `2 ≠ -2`) and width-2 `S₃` commutator-order-3 witness on `Θ(6,6,2)` (targets `3 ≠ -3`)
  (`theta332_abelian_meets`, `theta332_entails_dim1`, `theta332_nonabelian_twin_width2`, `theta662_abelian_meets`,
  `theta662_S3_commutator_order3`, `theta662_S3_twin_width2`); singular multi-long-arm coordinatewise-anchored
  decidability with `0/1` `2^{j+1}` witnesses and invertible-vs-singular `Θ(3,3,2)` separation
  (`sourceTensor_mem_product_of_stackedKernels`, `axisAnchoredTheta_separates_iff_wordComponents`,
  `axisAnchoredTheta_zeroOne_cutoff`, `theta332_partialSuffixes_invertible_entails`,
  `theta332_inv_entails_singular_twin`); and left-observable two-sided-open dumbbell reduction + 7-input
  no-feedback-cut witness (54 open entries agree, targets `2 ≠ -1`) (`dumbbell_completeLeft_at_cap_iff`,
  `dumbbell7_zero_feedback_cuts`, `dumbbell7_noFeedbackCut_twin`, `dumbbell_C3_bridge_C4_example`).
- `Causality.TCPureOneSourceAndCharFrontier` (Module #145, Round 17a, re-exporting `Causality.R17.OneSourcePureCompiler`,
  `Causality.R17.DoubledPathWedge`, `Causality.R17.CharTransferAndRP2`): Pure fixed-leg `GenInvTNEq` completeness
  for all one-source `m`-arm separate-hub theta suites (including all 16,543,368 4-arm one-source suites and sharp
  `m ≤ 3` vs `m = 4` connectivity), doubled-path anchored wedge compiler compiling the interleaved `C₄ ∨ C₄` witness
  (beyond single-copy physical-flip reachability) and all its positive-length subdivisions into pure `GenInvTNEq`,
  and the characteristic-`p` frontier (single-summand `char p → ℂ` lift, unambiguous finite-field lift, degree-2
  `char 0 → ℚ` transport, quadratic syndrome vanishing on `K₆`, and the 10-edge `ℝP²` minimal-support barrier).
- `Causality.TCFourArmSharpCutoffAndWedges` (Module #146, Round 17b, re-exporting `Causality.R17.FourArmWordsAndWitnesses`,
  `Causality.R17.FourArmBorderData`, `Causality.R17.FourArmBorderCert`, `Causality.R17.MixedThetaAndSwallowableWedge`,
  `Causality.R17.LongArmCompression`): **COMPLETE KERNEL-CHECKED SHARP CUTOFF 2 OVER `ℝ` AND `ℂ` ACROSS ALL
  `4,294,967,296` (`2^32`) FOUR-ARM SEPARATE-HUB SUITES** + arbitrary arm-midpoint extensions (pure `by decide`
  over 840 minimal positive orbits, 51 maximal negative orbits, and a 14,391-node orbit-splitting cover tree with zero
  `native_decide`); locked-hub mixed-only `Θ(2,2,2)` sharp cutoff 1 (all 256 menus + anchored-source extension +
  non-parity `1 ≠ 4` witness); swallowable-subdivision coarsening on `C₃ ∨ C₄` + sharp non-rectangular 6-premise
  `C₃ ∨ C₄` witness (`2 ≠ 8` at dim 2, no dim-1 separation); conditional long-arm compression (`≤ 4 D²` no-interior,
  `≤ 2^k D²` with interior), layered word-module realization, reversible-Petri counter lifting, and computable cutoff
  from one-long-arm decidability.
- `Causality.TCThreeArmA5AndDumbbellBridge` (Module #147, Round 17c, re-exporting `Causality.R17.ThreeArmCosetsAndA5`,
  `Causality.R17.DumbbellBridgeAndSingular332`): Three-arm invertible coset disjointness & regular-module realization,
  Goursat 3-factor simple-group subdirect blocks, affine holonomy obstruction, finite `Hol(A₅)` affine-orbit dichotomy
  (`fullProjectionA5_implies_cyclic_perm_twin`), concrete `Θ(4,4,4)` width-5 `A₅` twin (`1 ≠ 5`), width-2 swap
  replacement (`0 ≠ 2`), and exact 4-of-126 compatible mixed scopes; intrinsic pullback characterization of diagonal
  bilinear tensors, exact dumbbell bridge elimination & pullback-dimension width bound, and simultaneous unanchored
  singular `Θ(3,3,2)` rank-bottleneck compression (`4r` long / `2r` short).
- `Causality.TCPureFourArmAndRP2Wheel` (Module #148, Round 18a, re-exporting `Causality.R18.FourArmAndLockedPureCompiler`,
  `Causality.R18.RP2TenWireWheelAndGauge`, `Causality.R18.CharMultisumAndHyperwireDescent`): **PURE FIXED-LEG
  `GenInvTNEq` COMPLETENESS ACROSS ALL `4,294,967,296` (`2^32`) FOUR-ARM SEPARATE-HUB SUITES** (+ arbitrary arm-midpoint
  extensions + owned-district ADMG lift), all 191 locked-hub mixed-only `Θ(2,2,2)` menus (888 physical suites) +
  anchored-source extension, and the 6-premise unanchored non-rectangular `C₃ ∨ C₄` hub-cut witness (strictly beyond
  single-copy reachability, inclusion-minimal via 6 scalar witnesses); **complete all-field closure of the 10-wire `ℝP²`
  problem** (`rp2_live_edges_ge_eleven`) via 5-spoke wheel minimal realization + local triangular gauge gluing
  (`localTriangularGauge_entails`); multi-summand char-`p` → char-`0` lifts (one-long-arm, linear pivot, prime-root
  phase, constant-weight `p`-group coset), fixed-shape exceptional-prime quotient characteristic test
  (`exceptionalPrimes_iff_dvd_char`), and hyperwire trace-dual descent to prime fields `𝔽_p`.
- `Causality.TCTheta322AndWedgeCutoffs` (Module #149, Round 18b, re-exporting `Causality.R18.Theta322BorderData`,
  `Causality.R18.Theta322Semantics`, `Causality.R18.Theta322WordsAndWitnesses`, `Causality.R18.Theta322UnanchoredCutoff`,
  `Causality.R18.WedgeCensusData`, `Causality.R18.WedgeCensusAndMixedTheta`, `Causality.R18.OneLongArmTwoSidedAndGenFun`):
  **UNANCHORED SEPARATE-HUB `Θ(3,2,2)` SHARP UNIFORM CUTOFF `2`** over `ℝ` & `ℂ` across all rectangular and singular
  maps (complete `2¹² × 2¹² × 2` border census, rational Hankel witnesses incl. sharp `(1, 713)` with targets `4 ≠ 2`,
  and observed-singleton reductions); complete 15-scope crossing `C₃ ∨ C₄` census (`32,768` menus: `24,770` entail,
  `7,986` dim `1`, `12` dim `2` over `ℝ, ℂ`) + 9-scope unanchored census (`93` dim `2`); mixed `Θ(2,2,2)` with any
  midpoint singleton sharp rational cutoff `2` + explicit width-4 witness on `15,19,20,27,29,30` + pairwise-intersecting
  tag hub-sum realization; cutwise two-sided Hankel long-arm compression, rational generating-function least-monomial
  witness extraction, and conditional reversible-Petri decidability bridge (`oneLong_decidable_of_revPetriDecidable`).
- `Causality.TCMixedWidthJumpsAndCoupledDumbbells` (Module #150, Round 18c, re-exporting
  `Causality.R18.MixedScopeWidthJumps`, `Causality.R18.ThreeArmProperProjAndLattice`,
  `Causality.R18.CoupledDumbbellAndSingular332Diff`): **SHARP MIXED-SCOPE WIDTH JUMPS `2 → 4` ON `Θ(10,10,10)` AND
  `4 → 8` ON `Θ(17,17,17)`** over both `ℝ` and `ℂ` (spectral multiplicity balance over arbitrary `[CharZero K]` with
  arbitrary rectangular/singular third arm); proper-projection width-2 collapse over `ℂ` for `SL(2,3)` and
  non-tetrahedral `A₅`, and pairwise-connected three-arm invertible integral lattice decidability (`ℂ`-dim `1`); growing
  two-sided-open coupled dumbbells forcing cycle-edge width `≥ 2^{m-1}` attained at bridge width `1`; fixed-vs-free
  surrounding two-triangle bridge rank distinction; singular `Θ(3,3,2)` observed-singleton and paired-cut sharp cutoff
  `2`, and singular `Θ(3,3,2)` rank-difference `max(1, 12r)` compression (`singular332_rankDiff_compress`).
- `Causality.TCPureWedgeNilAndRP2Chord` (Module #151, Round 19a, re-exporting `Causality.R19.WedgePureCertData`,
  `Causality.R19.WedgePureGenInvCompiler`, `Causality.R19.BooleanSoundnessAndZeroSubTrace`,
  `Causality.R19.RP2ChordWheelEngine`, `Causality.R19.RP2ChordWheelAndFourSiteUniv`): **100% PURE FIXED-LEG
  `GenInvTNEq` COMPILATION OF ALL `24,770 / 24,770` ENTAILING CROSSING `C₃ ∨ C₄` MENUS** (exact `24,770 + 7,986 + 12 = 32,768`
  census, zero `ofEq`, zero extra sites/wires, zero `native_decide`, plus owned-district ADMG lift); Plemmons Boolean
  `{1}`-inverse dichotomy (`min ≤ 2` vs `3 × 3` `J₃ - I₃`), unconditional Boolean soundness of `GenInvTNEq` for
  `∏ d_l ≤ 8`, fixed-dimension zero-subtraction `{1}`-inverse trace proof for `X² = Y X ∧ Y² = X Y → Tr(X) = Tr(Y)`
  over every `[Field K]`, explicit `4 × 4` & `5 × 5` Boolean obstructions, and minimal `C₄` 1-block `GenInvTNEq`
  compilation; `ℝP²` chord-bundled wheel all-field rigidity across all `66` masks (`0x1f7a`, `0x1f7b`, `0x1ffe`),
  exact `10..15`-wire `A₅`-orbit census `(1, 3, 6, 3, 1, 1)` + spoke-injective `0xfdf` orbit rigidity (30 masks), and
  complete `16,384`-menu `≤ 4`-site exact-boundary characteristic-independent universality across all 6 connected
  4-site topologies.
- `Causality.TCMixedTheta3AndSingular332Bridge` (Module #152, Round 19b, re-exporting
  `Causality.R19.MixedThetaWidth3AndFitting`, `Causality.R19.Singular332NilpotentBridge`,
  `Causality.R19.K5DisjointUnionKronecker`): Exotic mixed `Θ(2,2,2)` orbit `{15, 19, 20, 27, 29, 30}` exact `{-1, 0, +1}`
  width-3 witness (`Z₀ = 3 ≠ -3 = Z₁`, gap `6`) + characteristic-free algebraic `d ≥ 3` invertible lower bound; Fitting
  core reduction `K_core ≅ K_reg`, Kronecker `L_ε`/`L_η^T` vanishing, Jacobian-3 Hensel ideal lemma, and all-dimension
  entailment for `{9/12, 15, 23, 26, 27, 29}` with invertible `(X, Y)` and arbitrary rectangular singular `B`;
  dimension-free, characteristic-free, arbitrary-singular `D² = 0` Nilpotent Bridge Theorem for `Θ(3,3,2)` + all 12 new
  width-2 `eq=10` `{-1, 0, +1}` integer witnesses (`|Z₀ - Z₁| = 2`) and strict cutoff-2 sharpness; complete closure of
  all three residual `k = 5` diamonds (`0x99aacc86`, `0xa89ae8c6`, `0xe9acca86`) across Settings 1 (1-step partition),
  2 (zero-subtraction all-field Disjoint-Union Kronecker Theorem for arbitrary rectangular singular arms), and 3
  (Universal Marginal-Span Inclusion Law).
- `Causality.TCDecidabilityBorromeanAndFreeBridge` (Module #153, Round 19c, re-exporting
  `Causality.R19.DecidabilityCollapseAndLCS`, `Causality.R19.PSL27Dichotomy`,
  `Causality.R19.BorromeanDoubleCoverAndPSL27`, `Causality.R19.DoubleStarFreeBridgeCompression`): Profinite Mihailova,
  Universal Simple-Quotient Factor-Collapse (`r ≥ 2`), Two-Pair-Graph Scalar Collapse (`V = {1}` on 3-arm `Θ`),
  24-hub Mermin–Peres Pauli-32 LCS completeness witness (`Z_A = 0 ≠ 1 = Z_B`), and parallel `C₂` + series `S₄`
  `[[g, a], b] = 1` LCS soundness obstructions; centerless `A₄`, `S₄`, `PSL(2,7)` holomorph affine-orbit dichotomies,
  `SL(2,3)`/`SL(2,5)` double-cover central-involution breakdown, and the first 5-cut Borromean `Θ(5,5,5)` sharp
  `d = 1 → 2` theorem (every 2-arm projection entails, zero `d = 1` twins even singular, exact `Q₈` witness at shape
  `(1, 2, 2)` over `ℤ[i]`/`ℚ(i)`/`ℂ` with gap `4i`, pulling back to 24-cut `SL(2,3)` and 120-cut `SL(2,5)`);
  Connected-Component Scalar-Ratio Theorem (`d_e = 1`), Double-Star Bridge-Width-1 Compression Theorem (`L₁ = R₁ = ∅`,
  arbitrary lobes & singular tensors over every field), 6-step diameter-5 commuting polynomial identity + arbitrary-bridge-width
  two-triangle entailment, and odd-prime `(3, 5)` cyclotomic `Φ₁₅` bridge-width-1 witness.
- `Causality.TCGoal2BUndecidability` (Module #154, Round 21a — **LANDMARK GOAL 2B CLOSURE**, re-exporting
  `Causality.R21.SlofstraLCSAndThreeCycle`, `Causality.R21.ThreeCycleSoundnessAndCompleteness`,
  `Causality.R21.Goal2BPGCodeReduction`): **COMPLETE MACHINE-CHECKED REDUCTION SETTLING GOAL 2B ($\Pi_1^0$-COMPLETENESS /
  UNDECIDABILITY OF `HyperTNEntails` AND `PGIdentifiable`)**: 3-Cycle Boolean-Cube Slofstra LCS compiler on simple planar
  unicyclic 2-ary graphs of treewidth `2` with connected tree premises; unconditional arbitrary-singular soundness over EVERY
  `[Field K]` (`threeCycle_soundness`), completeness over EVERY `[Field K] [CharZero K]` (`threeCycle_completeness`), exact
  equivalences (`threeCycle_hyperTNEntailsK_iff`, `threeCycle_ownedPG_iff_slofstra`), 2-hub sharpness counterexamples, purely
  `Primrec`/`Computable` `PGCode` compiler (`slofstraToPGCode_primrec`, `slofstra_manyOneReducible_pgIdentifiableCode`), and
  direct proofs of **`goal2B_of_slofstra`**, **`godel_incompleteness_of_slofstra`** (ruling out any sound complete r.e.
  proof system, incl. `EqGeneralTNGenInvIdentifies`), and **`no_computable_cutoff_of_slofstra`**.
- `Causality.TCOneSidedCollapseCharTwoAndNonFano` (Module #155, Round 21b/21c, re-exporting
  `Causality.R21.OneSidedThreeArmCollapseAndSpectralGap`, `Causality.R21.CharTwoFrobeniusAndNonFano`): Universal one-sided
  (`V = {1}`) 3-arm $\Theta$ complex scalar collapse with ZERO connectivity hypotheses across arbitrary finite or infinite
  groups (`universal_oneSided_threeArm_scalar_collapse_complex`, `universal_oneSided_inv_decidable`), 3-arm character
  splitting & 4-arm abelian-4th-arm collapse, sharp `C₄³` `ℝ`-vs-`ℂ` contrast, Unconditional No-Width-3 Spectral Gap Theorem
  (`no_width3_spectral_gap_complex`, sharp `d = 4` `P1_sharp_d4_witness_complex`), Characteristic-$p$ Frobenius Trace Bridge
  (`frobenius_trace_eq_of_pow_p_eq`), **FIRST genuine characteristic-2 vs. characteristic-$\ne 2$ connected exact-boundary
  separator** `(1025, 44068)` on $\Theta(3,3,2)$ (`char2_vs_charZero_connected_separator`), and unconditional all-field
  rigidity of Non-Fano $F_7^- \cup \{0123\}$ (`nonFano_0123_entails_allFields`, `nonFano_0123_hyp_entails_allFields`).
-/
