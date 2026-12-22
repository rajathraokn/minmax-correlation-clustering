# Min-max correlation clustering on general graphs

**For every fixed ε > 0, a deterministic polynomial-time algorithm achieves an
O<sub>ε</sub>((log(2n))<sup>3+ε</sup>) approximation on feasible weighted graphs.**
The [Lean theorem](polylog/Polylog/BinaryAlgorithm.lean#L11) gives one binary
program and one polynomial clock for all inputs at that ε. It compares the
output with every feasible partition, including those of cost zero.

[Theorem and scope](polylog/README.md) · [Proof outline](polylog/ALGORITHM.md) · [Reproduce the check](polylog/README.md#verification) · [Kernel replay](polylog/audits/kernel-replay.txt)

| Formalization | Approximation | Time guarantee | Build directory |
|---|---|---|---|
| [Weighted graphs](polylog/README.md) | O<sub>ε</sub>((log(2n))<sup>3+ε</sup>) | Polynomial in the input bit length for each fixed ε > 0 | `polylog/` with Lean 4.37.0 |
| [Unweighted graphs](MinMaxCorrelationClustering.lean) | O<sub>ε</sub>(n<sup>ε</sup>) | n<sup>O(1/ε)</sup> for 0 < ε ≤ 1 | Repository root with Lean 4.20.1 |

These are separate Lake projects. Run the commands for the weighted result
from [polylog/](polylog/). The rest of this page documents the earlier
unweighted result and its explicit dependence on ε in the runtime exponent.

## Earlier unweighted approximation

The repository contains a Lean 4 proof that, for every fixed ε > 0, vertex-wise min-max correlation clustering on general unweighted signed graphs has a deterministic algorithm with approximation factor O_ε(n^ε) and running time n^{O(1/min(ε,1))}, that is, n^{O(1/ε)} for 0 < ε ≤ 1. For each ε the algorithm is a single Turing machine in Mathlib's multi-stack `TM2` model, and its running time is counted in machine steps. The constant in the exponent of the running time does not depend on ε. The running time and the output of the machine are proved for graphs with n ≥ 2 vertices; graphs with at most one vertex have no edges, and the theorem says nothing about the machine on them.

*Astra* is the name used during development for this formalization and for its automated proof pipeline, coordinated by OpenAI's Codex. The name survives in declarations such as `astra_minmax` and `astraMachine` and in the namespace `CorrelationClustering.Astra`.

- Lean `v4.20.1` and Mathlib [`5c0c94b`](https://github.com/leanprover-community/mathlib4/commit/5c0c94b3f563ed756b48b9439788c53b0d56a897).
- Main theorem: `astra_minmax`, in the namespace `CorrelationClustering.Astra.Exec.Bits.Radial.Device`. It is in [MinMaxCorrelationClustering.lean](MinMaxCorrelationClustering.lean#L29), together with the definitions `optimalLoad` and `outputBits` and the lemma `outputBits_injective`. It rests on the machine bound `astra_runtime` in [machine/PSky.lean](machine/PSky.lean#L22).
- Corollary: `astra_eventual` (approximation factor at most n^ε, with no constant, for all large n), in [MinMaxCorrelationClustering/Eventual.lean](MinMaxCorrelationClustering/Eventual.lean#L8).
- Axioms: only `propext`, `Classical.choice` and `Quot.sound`. The sources contain no `sorry`, `admit`, `native_decide` or added axiom.

## Theorem

Fix ε > 0. There is a deterministic algorithm, given as one Turing machine, with the following guarantee. Its input is a signed graph G on n vertices: a simple undirected graph whose edges are labelled positive or negative, written as binary adjacency lists.

For n ≥ 2 the machine halts within B_ε · n^{d·⌈1/min(ε,1)⌉} steps and outputs a clustering g of the vertices with

  maxcost(g) ≤ C_ε · n^ε · OPT(G),

and with maxcost(g) = 0 if OPT(G) = 0. The integer d is the same for every ε. For 0 < ε ≤ 1 the exponent is at most 2d/ε. (For n ≤ 1 there are no edges and every clustering has cost 0; the theorem makes no claim about the machine on such inputs.)

Here a vertex disagrees with each positive neighbour in another cluster and with each negative neighbour in its own cluster. maxcost(g) is the largest number of disagreements at any vertex, and OPT(G) is the minimum of maxcost over all clusterings. Pairs of vertices without an edge cost nothing.

The Lean proof was completed on 17 December 2026.

## Context

**The problem.** Puleo and Milenkovic introduced correlation-clustering objectives that bound the number of disagreements at each vertex [PM16]. The vertex-wise min-max objective (the local ℓ∞ objective) minimizes the largest number of disagreements at any vertex. On general graphs, unlabelled pairs cost nothing. The cluster-wise min-max objective of Ahmadi, Khuller and Saha [AKS19] is a different problem and is not treated here.

**Lower bounds.** On general weighted graphs, approximating within a factor below 2 is NP-hard [KMZ19, Appendix C]. We derived the same bound for unweighted graphs from that construction; the derivation is unpublished and has had no external review. The natural LP and SDP relaxations have integrality gap n/2 [CGS17]. On unweighted graphs, even the lower bound max{1, LP} has gap Ω(√n), via the thick-path instance of [KMZ19, Appendix B]. Rounding these relaxations therefore cannot give a factor of n^ε for ε < 1/2. The proof here uses stronger linear relaxations whose depth grows like 4/ε.

**Polynomial-time upper bounds** for vertex-wise min-max correlation clustering on general graphs:

| Ratio | Reference |
|---|---|
| O(√n) | Charikar, Gupta and Schwartz [CGS17] (weighted graphs, deterministic) |
| O(√(n log n)) | Kalhan, Makarychev and Zhou [KMZ19] (a paper on all ℓ_q vertex objectives) |
| O_ε(n^ε), time n^{O(1/ε)} for 0 < ε ≤ 1 | Root project (unweighted graphs, deterministic, formally verified) |
| O_ε((log(2n))^{3+ε}) | [Polylog project](polylog/README.md) (weighted graphs, deterministic, formally verified) |

Apart from this repository, our literature search found no polynomial-time bound for general graphs better than O(√n) [CGS17]. The search was not exhaustive, so we do not claim that no better bound has been published.

**Related results.** On complete graphs, where every pair of vertices is either positive or negative, constant factors are known: a combinatorial constant-factor algorithm [DMN23], factor 4 [HIA24] and factor 3 + ε [CRS25]. The best hardness bound for complete graphs that our search found is 4/3, in the arXiv preprint [CGL20]. These complete-graph results do not apply when missing pairs cost nothing.

**Status.** The result has had no external review. Lean's kernel checks the proof. No one independent of this work has checked that the formal statement below says what it is meant to say, and the informal argument behind the proof is unpublished and has not been independently reviewed.

**References**

- [PM16] G. J. Puleo, O. Milenkovic. Correlation clustering and biclustering with locally bounded errors. *ICML 2016*, PMLR 48:869–877. [proceedings.mlr.press/v48/puleo16.html](https://proceedings.mlr.press/v48/puleo16.html)
- [CGS17] M. Charikar, N. Gupta, R. Schwartz. Local guarantees in graph cuts and clustering. *IPCO 2017*, LNCS 10328:136–147. [doi:10.1007/978-3-319-59250-3_12](https://doi.org/10.1007/978-3-319-59250-3_12), [arXiv:1704.00355](https://arxiv.org/abs/1704.00355)
- [KMZ19] S. Kalhan, K. Makarychev, T. Zhou. Correlation clustering with local objectives. *NeurIPS 2019* (vol. 32). [papers.neurips.cc](https://papers.neurips.cc/paper_files/paper/2019/hash/785ca71d2c85e3f3774baaf438c5c6eb-Abstract.html). The arXiv version, [arXiv:1902.10829](https://arxiv.org/abs/1902.10829), is titled "Improved algorithms for Correlation Clustering with local objectives".
- [AKS19] S. Ahmadi, S. Khuller, B. Saha. Min-max correlation clustering via multicut. *IPCO 2019*, LNCS 11480:13–26. [doi:10.1007/978-3-030-17953-3_2](https://doi.org/10.1007/978-3-030-17953-3_2)
- [CGL20] V. Chatziafratis, N. Gupta, E. Lee. Inapproximability for local correlation clustering and dissimilarity hierarchical clustering. arXiv preprint, 2020. [arXiv:2010.01459](https://arxiv.org/abs/2010.01459)
- [DMN23] S. Davies, B. Moseley, H. Newman. Fast combinatorial algorithms for min max correlation clustering. *ICML 2023*, PMLR 202:7205–7230. [proceedings.mlr.press/v202/davies23a.html](https://proceedings.mlr.press/v202/davies23a.html)
- [HIA24] H. S. G. Heidrich, J. Irmai, B. Andres. A 4-approximation algorithm for min max correlation clustering. *AISTATS 2024*, PMLR 238:1945–1953. [proceedings.mlr.press/v238/heidrich24a.html](https://proceedings.mlr.press/v238/heidrich24a.html)
- [CRS25] N. Cao, S. Roche, H.-H. Su. Min-max correlation clustering via neighborhood similarity. *ESA 2025*, LIPIcs 351, 41:1–41:18. [doi:10.4230/LIPIcs.ESA.2025.41](https://doi.org/10.4230/LIPIcs.ESA.2025.41)
- [Mathlib20] The mathlib Community. The Lean mathematical library. *CPP 2020*, 367–381. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824)
- [OAI26] OpenAI. Single-exponential recovery and bounded-price strictness for metric k-median. OpenAI Math Release preprint, 24 September 2026. [Manuscript](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026) and its Lean library [lean/OAI/Combinatorics/KMedianRecovery](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery), both at commit `231fff3`.

## The formal statement

The theorem is in [MinMaxCorrelationClustering.lean](MinMaxCorrelationClustering.lean), in the namespace `CorrelationClustering.Astra.Exec.Bits.Radial.Device`:

```lean
noncomputable def optimalLoad (G : SignedGraph (Fin n)) : ℕ :=
  Finset.univ.inf' (⟨id,Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n → Fin n)).Nonempty)
    G.maxCost

def outputBits (g : Fin n → Fin n) := twigIds (barkVec g)

theorem astra_minmax :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ (r : ℕ) (C : ℝ) (B : ℕ),
      ∀ {n : ℕ} (G : SignedGraph (Fin n)), ∃ g : Fin n → Fin n,
        (G.maxCost g : ℝ) ≤ C * (n : ℝ)^ε * optimalLoad G ∧
        (optimalLoad G = 0 → G.maxCost g = 0) ∧
        (2 ≤ n → ∃ t ≤ B * n^(d*⌈1/min ε 1⌉₊),
          Nonempty (Turing.TM2OutputsInTime (astraMachine r)
            (flareInput G) (some (outputBits g)) t))
```

The graph and the cost are defined in [CorrelationClustering/Base.lean](CorrelationClustering/Base.lean#L8) and [CorrelationClustering/Objective.lean](CorrelationClustering/Objective.lean#L10):

```lean
structure SignedGraph (V : Type*) [DecidableEq V] where
  pos : V → Finset V
  neg : V → Finset V
  pos_irrefl : ∀ v, v ∉ pos v
  neg_irrefl : ∀ v, v ∉ neg v
  pos_symm : ∀ u v, u ∈ pos v ↔ v ∈ pos u
  neg_symm : ∀ u v, u ∈ neg v ↔ v ∈ neg u
  signs_disjoint : ∀ v, Disjoint (pos v) (neg v)

def posErr {L : Type*} [DecidableEq L] (f : V → L) (v : V) : Finset V :=
  (G.pos v).filter (fun w => f w ≠ f v)

def negErr {L : Type*} [DecidableEq L] (f : V → L) (v : V) : Finset V :=
  (G.neg v).filter (fun w => f w = f v)

def cost {L : Type*} [DecidableEq L] (f : V → L) (v : V) : ℕ :=
  (G.posErr f v).card + (G.negErr f v).card

def maxCost {L : Type*} [DecidableEq L] (f : V → L) : ℕ :=
  Finset.univ.sup (G.cost f)
```

The corollary in [MinMaxCorrelationClustering/Eventual.lean](MinMaxCorrelationClustering/Eventual.lean) drops the constant for large n:

```lean
theorem astra_eventual :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ r B N : ℕ,
      ∀ {n : ℕ}, N ≤ n → ∀ G : SignedGraph (Fin n), ∃ g : Fin n → Fin n,
        (G.maxCost g : ℝ) ≤ (n : ℝ)^ε * optimalLoad G ∧
        ∃ t ≤ B * n^(d*⌈1/min ε 1⌉₊), Nonempty (Turing.TM2OutputsInTime
          (astraMachine r) (flareInput G) (some (outputBits g)) t)
```

In words:

- **Graph.** `SignedGraph (Fin n)` has vertices 0, …, n − 1. `pos v` and `neg v` are the positive and negative neighbours of v. Both relations are symmetric and have no loops, and no pair is both positive and negative. Pairs in neither set are missing edges. There are no weights.
- **Clustering.** A clustering is a labelling g : Fin n → Fin n; its clusters are the sets of vertices with equal labels. Every partition of the n vertices arises this way, since it has at most n parts.
- **Cost.** `cost g v` counts the positive neighbours of v with a different label plus the negative neighbours of v with the same label. `maxCost g` is the maximum over all vertices (0 when n = 0).
- **Optimum.** `optimalLoad G` is the minimum of `maxCost` over all n^n labellings, so it is OPT(G).
- **Input.** `flareInput G` ([machine/PFlare.lean](machine/PFlare.lean#L215)) is one binary word: the self-delimiting encoding, by `WordList.encode` ([machine/PArith.lean](machine/PArith.lean#L2110)), of n words, one per vertex in the order 0, …, n − 1. The word for x pairs the increasing list of positive neighbours of x with the increasing list of its negative neighbours, using `pairBits` ([machine/PBase.lean](machine/PBase.lean#L35)); each list of neighbour indices is again encoded with `WordList.encode`. Each neighbour index is written in binary with Mathlib's `Nat.bits` (least significant bit first). The intermediate definitions are `facetBook` ([machine/PFacet.lean](machine/PFacet.lean#L193)), `addrWords` ([machine/PScore.lean](machine/PScore.lean#L455)) and `frontGraph` ([CorrelationClustering/AstraBoxFrontGraph.lean](CorrelationClustering/AstraBoxFrontGraph.lean#L32)).
- **Output.** `outputBits g` is the list of the n words `true :: Nat.bits (g i)` for i = 0, …, n − 1, combined with `WordList.encode` (`twigIds` in [machine/PTwig.lean](machine/PTwig.lean#L14), `barkVec` in [CorrelationClustering/AstraDeviceBarkRoot.lean](CorrelationClustering/AstraDeviceBarkRoot.lean#L8)). By `outputBits_injective`, the output word determines g.
- **Machine.** `astraMachine r` ([machine/PSky.lean](machine/PSky.lean#L12)) is a `Turing.FinTM2`: finitely many stacks, labels and internal states. All its stacks use the alphabet `Bool`. It depends only on r, not on n or G. Some of its components are chosen with `Classical.choice` (see [The constants](#the-constants)).
- **Running time.** `TM2OutputsInTime M x (some y) t` is Mathlib's predicate ([Mathlib/Computability/TMComputable.lean](https://github.com/leanprover-community/mathlib4/blob/5c0c94b3f563ed756b48b9439788c53b0d56a897/Mathlib/Computability/TMComputable.lean)). Started in the initial configuration, with x on the input stack and all other stacks empty, M reaches the halting configuration, with y on the output stack, all other stacks empty and the internal state back at its initial value, in at most t steps.
- **Order of quantifiers.** d is chosen before ε. The depth r and the constants C and B depend only on ε; then the statement holds for every n and every graph G. In `astra_minmax` the proof takes r = ⌈4/min(ε,1)⌉, so ε > 1 uses the machine for ε = 1. `astra_eventual` uses other witnesses (see [Scope](#scope)).

### The constants

The proof of `astra_minmax` takes δ = min(ε, 1), r = ⌈4/δ⌉ and these witnesses:

- C_ε = 4 · (2097152 · (8r/δ + 1)²)^r + 2, the function `multiplier δ r` in [CorrelationClustering/AstraRun.lean](CorrelationClustering/AstraRun.lean#L26). For ε = 1 this is about 1.1 · 10^38, for ε = 1/2 about 8.8 · 10^84, and for ε = 1/10 about 10^534.
- B_ε = (clockStages r + 3) · astraTime(678), with clockStages r = 4445r + 22238 ([CorrelationClustering/AstraDeviceClockRoot.lean](CorrelationClustering/AstraDeviceClockRoot.lean#L8)). Here `astraTime` ([machine/PSky.lean](machine/PSky.lean#L16)) is a polynomial with natural coefficients, assembled from the time bounds of the component machines.
- d = 800360 · 14 · deg(astraTime) = 11,205,040 · deg(astraTime).

r and C_ε are explicit numbers; B_ε and d are not. `astraMachine` and `astraTime`, and hence B_ε and d, are defined partly through `Classical.choice`. `PolynomialCounter.choose` ([machine/PArith.lean](machine/PArith.lean#L2071)) picks, for a polynomial P with natural coefficients, a function that maps each input word x to a word of length P(|x|), together with a program that computes it and a polynomial bound on its running time. It makes the pick with `Classical.choice` from a proof that such a counter exists, and the definitions of both `astraMachine` and `astraTime` depend on it (for example through `BoundedIteration.polynomialRun_computes`, which repeats a step a polynomial number of times). Different counters can have different programs and time polynomials, so the definitions do not fix them. The theorem is therefore an existence statement: Lean proves that such a machine exists and gives its bounds, but the release does not pin down the machine's transition table or the numerical values of B_ε and d.

## How the proof works

1. **Relaxation.** For a budget B and a depth r, a linear relaxation assigns to each history h (a list of at most r vertex pairs) an array S_h(a, b, c, d), read as the weight of the event "h holds, a and b are separated, c and d are separated". The constraints are nonnegativity, symmetry, triangle inequalities, consistency between a history and its one-step extensions, and per-vertex budgets. At every history, the separated positive neighbours of a vertex weigh at most B times the weight of the conditioning event. At the root, the unseparated negative neighbours weigh at most B. Every clustering of maximum cost at most B gives a 0/1 solution (`integral_feasible`), so the least feasible integer budget is at most OPT. Definitions: `JointSep` in [AstraTree.lean](CorrelationClustering/AstraTree.lean#L39), `Valid` in [AstraMoments.lean](CorrelationClustering/AstraMoments.lean#L14), `Relaxation` in [AstraSigned.lean](CorrelationClustering/AstraSigned.lean#L10).
2. **Rounding.** At depth ⌈4/ε⌉, any feasible solution with budget B can be rounded deterministically to labels of maximum cost at most a constant (`factor ε`, which is at most C_ε) times n^ε B (`round_relaxation` in [AstraApprox.lean](CorrelationClustering/AstraApprox.lean#L39)). The rounding works in the pseudometric of separation weights. It pads balls using radius averaging and an ordering of centers, rounds light vertices locally, packs heavy vertices around greedily chosen roots, and recurses at depth r − 1 on a mixture conditioned along a Kruskal spanning tree.
3. **Exact LP solution.** The algorithm tries B = 0, 1, …, n and stops at the first feasible budget. It decides feasibility with a rounded ellipsoid method and an exact feasibility gap. It recovers an exact rational solution by making constraints tight one at a time and solving the normal equations of the selected rows by Cramer's rule. Determinants are computed with Bird's division-free algorithm. A common-denominator argument bounds the bit lengths.
4. **Machine.** The whole procedure is one TM2 machine per depth with Boolean stacks. `astra_runtime` proves that on input `flareInput G` it halts within the stated number of steps with the encoded labels. It also proves that their cost is at most C_ε n^ε times the cost of any comparison labelling. `astra_minmax` takes an optimal labelling for the comparison.

## Scope

- **Unweighted graphs.** Edges have unit weight. The weighted case, where [CGS17] applies, is not covered.
- **ε is fixed.** In `astra_minmax`, for each ε there is one machine, `astraMachine r` with r = ⌈4/min(ε,1)⌉. The machine and the constants depend on ε; d does not.
- **The constants are enormous.** C_ε = 4 · (2097152 · (8r/δ + 1)²)^r + 2 is about 10^38 already for ε = 1 and grows like (1/ε)^{Θ(1/ε)} as ε → 0. The exponent constant d contains the factor 11,205,040. The bounds are asymptotic statements and say nothing useful about graphs of practical size. Every clustering has maxcost(g) ≤ n − 1 ([`maxCost_le_card_sub_one`](CorrelationClustering/Objective.lean#L44)). When OPT ≥ 1, the bound C_ε · n^ε · OPT is below n − 1 only if n > C_ε^{1/(1−ε)}: about 10^170 for ε = 1/2, 10^251 for ε = 1/4 and 10^593 for ε = 1/10. For ε ≥ 1 it is never below n − 1.
- **The factor n^ε holds literally only for large n.** `astra_eventual` gives maxCost(g) ≤ n^ε · OPT for all n ≥ N_ε. Its proof applies `astra_minmax` with ε/2, so its witnesses for ε differ from those of `astra_minmax`: the machine is `astraMachine r` with r = ⌈4/min(ε/2,1)⌉ (depth 8 instead of 4 for ε = 1), the constant is B_{ε/2}, and the exponent constant is 2d, where d is the one of `astra_minmax`. The threshold N_ε is existential: the proof obtains it from a limit argument (`Filter.eventually_atTop`) and does not compute it. The proof needs C_{ε/2} ≤ n^{ε/2}; for ε = 1 this holds once n ≥ C_{1/2}² ≈ 10^170, an estimate made outside Lean. `astra_minmax` itself gives the factor C_ε · n^ε for every n ≥ 2.
- **The machine statement covers n ≥ 2 only.** For n ≤ 1 the graph has no edges and every clustering has cost 0; the theorem then asserts only that such a clustering exists and makes no claim about the machine.
- **The zero-optimum case is stated separately.** If OPT = 0, the output has cost 0. This clause also follows from the first clause.
- **Time is counted in TM2 steps** of Mathlib's multi-stack model, as a function of the number of vertices n. The input word has length between 2n and O(n² log n), so the bound is also polynomial in the input length for fixed ε. Relating TM2 time to single-tape Turing machine time is the standard simulation, which is not proved here.
- **The machine is shown to exist, not written out.** The proof is classical, and so are the definitions of `astraMachine` and `astraTime`: some of their components are chosen with `Classical.choice` (see [The constants](#the-constants)). Lean marks them `noncomputable`, so the release contains no executable program. The theorem proves that a finite TM2 machine with the stated output and step bound exists, namely `astraMachine r`, but the release does not determine that machine's transition table or the values of B_ε and d.

## Building

Requirements: git, [elan](https://github.com/leanprover/elan), about 8 GB of free disk space (about 6 GB for Mathlib and the build in `.lake/`, and 1.6 GB for the Lean toolchain, which elan installs from `lean-toolchain` on first use), and 16 GB of RAM recommended; `scripts/Replay.lean` peaks near 9 GB.

```sh
git clone https://github.com/rajathraokn/minmax-correlation-clustering.git
cd minmax-correlation-clustering
lake exe cache get        # downloads Mathlib's prebuilt objects
lake --wfail build
```

`lake --wfail build` compiles the 1,054 library modules, the 68 machine modules and the two theorem modules, and fails if any module produces a warning. Mathlib itself is not rebuilt. The build is mostly sequential, because the modules form a long import chain: a full build of the 1,124 modules takes about 1.5 to 2 hours on a recent laptop, whatever the number of cores. If `lake exe cache get` fails, for example because the cache server no longer serves this Mathlib version, `lake build` first compiles Mathlib `5c0c94b` from source, which takes several extra hours; the other steps are unchanged.

The machine modules and the theorem modules are compiled with `-DwarningAsError=true` and with `maxHeartbeats = 800000` as their default (see [lakefile.toml](lakefile.toml)); the library modules use Lean's default options, as in the development repository. Some files in `machine/` (31 of 68) and in `CorrelationClustering/` (75) raise the limit with `set_option maxHeartbeats`, up to 9,000,000; the two theorem modules do not. None sets 0, which would disable the limit. The build prints `#print axioms` reports from many modules; they are informational.

Then check the result:

```sh
lake env lean scripts/CheckAxioms.lean          # prints the types and the axioms of the final theorems
lake env lean --run scripts/Replay.lean         # re-checks the final theorems' dependencies in the kernel
lake env lean --run scripts/Replay.lean --all   # re-checks every module above Mathlib in the kernel
```

`#print axioms`, which [scripts/CheckAxioms.lean](scripts/CheckAxioms.lean) uses, only lists the axioms that the stored declarations refer to; it does not re-check any proof. [scripts/Replay.lean](scripts/Replay.lean) does. It collects every constant that `astra_runtime`, `astra_minmax`, `astra_eventual` and `outputBits_injective` depend on. It rejects unsafe or partial constants and any axiom other than the three above, then replays every collected constant that is declared above Mathlib through Lean's kernel, on top of Mathlib's environment: 10,240 constants from 523 modules. Whether a constant is Mathlib's is decided by the module that declares it, not by its name, so a constant of this release cannot pass as Mathlib's by borrowing a Mathlib name. With `--all` it replays every safe declaration of every module above Mathlib: 27,033 declarations from 1,124 modules. It skips 68,503 declarations marked unsafe or partial, after checking that each is an auxiliary definition generated by Lean's compiler (a name component `_cstage1`, `_cstage2`, `_unsafe_rec`, `_elambda_<i>` or `_spec_<i>`). These are code-generation artefacts and are not part of any proof; the sources contain no `unsafe` or `partial` definitions. Mathlib itself is not re-checked.

The toolchain `leanprover/lean4:v4.20.1` reports itself as `4.20.0` (commit `b02228b03f65`) in `lean --version`.

On 17 December 2026 a separate re-check, independent of Astra's own run, regenerated from their sources the 70 modules that the porting script generates: the 68 machine modules and the two theorem modules. The regenerated files were byte-identical to the digests logged when the proof was first compiled. The check recompiled them with the pinned Lean, with warnings as errors, and replayed the dependency cone of the three final theorems in Lean's kernel. That cone reaches no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The 68 files in `machine/` are the regenerated files, except that 20 of them now begin with a licence header comment; without it they match the logged digests (see [machine/README.md](machine/README.md)). The two theorem modules are released under new names: `MinMaxCorrelationClustering.lean` is identical to its source `AstraMinMax.lean`, and `MinMaxCorrelationClustering/Eventual.lean` differs from its source `AstraEventual.lean` only in its import line (see `machine/PROVENANCE.json`).

## Layout

| Path | Contents |
|---|---|
| `MinMaxCorrelationClustering.lean` | `astra_minmax`, `optimalLoad`, `outputBits`, `outputBits_injective` |
| `MinMaxCorrelationClustering/Eventual.lean` | `astra_eventual` |
| `machine/` | 68 generated modules `PBase` … `PSky`: the TM2 machine and its running-time proof, ending in `astra_runtime` (`PSky.lean`). Provenance in [machine/README.md](machine/README.md) and `machine/PROVENANCE.json` |
| `CorrelationClustering/` | 1,054 library modules: the definitions of signed graphs and costs, the relaxation, the rounding, and machine components. These are exactly the modules imported, directly or indirectly, by the machine modules. They are copied unchanged from the development repository; a few comments refer to development files that are not part of this release |
| `scripts/` | `CheckAxioms.lean` (types and axioms of the final theorems), `Replay.lean` (kernel replay) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Build configuration, pinned to Lean v4.20.1 and Mathlib `5c0c94b` |

GitHub's file browser lists only the first 1,000 files of `CorrelationClustering/`. The files it hides include the two that define the objects in the statement: [CorrelationClustering/Base.lean](CorrelationClustering/Base.lean) (`SignedGraph`, `cost`) and [CorrelationClustering/Objective.lean](CorrelationClustering/Objective.lean) (`maxCost`). Direct links and GitHub's file finder still reach every file.

The machine modules sit at the top level of the module namespace under short generic names (`PBase` … `PSky`), so the release is meant to be built and checked on its own and is not suitable as a Lake dependency of another project: its module names could clash with that project's.

## How the machine modules were produced

The 68 modules in `machine/` were generated by an automated porting script from three kinds of sources:

- Astra's Lean fragments for this project, including machine components written against OpenAI's library.
- Files of OpenAI's Lean library [lean/OAI/Combinatorics/KMedianRecovery](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery) in [github.com/openai/math](https://github.com/openai/math), the formalization accompanying the manuscript [OAI26] (Apache-2.0). That library targets Lean 4.34.1 and a newer Mathlib. The script ported the files to Lean 4.20.1 by mechanical rewriting. For example, the library uses the newer Mathlib's `TM2ComputableInPolyTime`, which takes encoding functions, whereas Mathlib `5c0c94b`'s version takes `FinEncoding` arguments. The script replaces it with `TapePoly`, defined in `PBase` and adapted from the newer Mathlib's `TM2ComputableInPolyTime`. Each of the 20 modules that contain code from this library starts with a comment saying so and stating that the code was changed. The final theorems do not mention `TapePoly`; they use only Mathlib's `FinTM2` and `TM2OutputsInTime`.
- Mathlib's formalization of Bird's determinant algorithm, backported from a newer Mathlib.

The generated modules are included as plain Lean source, so the release builds without the script or its inputs. [machine/README.md](machine/README.md) lists the upstream sources and the changes. `machine/PROVENANCE.json` gives each module's SHA-256 (for the 20 modules with a licence header, also the SHA-256 of the file without it, as logged by the script) and the upstream files it contains.

## Credits

The proof was developed with AI systems:

- ChatGPT and Codex Astra (OpenAI)
- Claude Opus 5.5 and Claude Fable 5.2, through Claude Code (Anthropic)
- Open-weight models, run locally through Ollama: gpt-oss 20B, Qwen3.5 9B, Qwen3 14B, Qwen2.5-Coder 7B and 3B, Qwen2.5-Math 7B, BFS-Prover-V1 7B, Kimina-Prover-Preview-Distill 1.5B and 7B, DeepSeek-Prover-V2 7B and Goedel-Prover-V2 8B

Every Lean proof, whatever its source, is checked by the Lean kernel. Trust in the result does not depend on who or what wrote a proof.

The proof builds on [Mathlib](https://github.com/leanprover-community/mathlib4) [Mathlib20], at commit `5c0c94b`, with two pieces taken from the later Mathlib commit `d13f23b`: Bird's determinant algorithm (in `machine/PBird.lean`) and `TM2ComputableInPolyTime` (adapted as `TapePoly` in `machine/PBase.lean`). It also builds on OpenAI's Lean library for the manuscript *Single-exponential recovery and bounded-price strictness for metric k-median* [OAI26], the directory [lean/OAI/Combinatorics/KMedianRecovery](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery) of [github.com/openai/math](https://github.com/openai/math) at commit `231fff3`. It uses that library's bit-machine framework (programs, composition, binary arithmetic and word encodings) and its ellipsoid-based exact LP feasibility procedure.

## Licence

This repository is licensed under the [Apache License 2.0](LICENSE). The code in `machine/` that comes from OpenAI's library is also under Apache-2.0 (see [machine/LICENSE-OpenAI-Math](machine/LICENSE-OpenAI-Math)). The code taken from Mathlib in [machine/PBird.lean](machine/PBird.lean) keeps Mathlib's Apache-2.0 copyright notice. The structure `TapePoly` in [machine/PBase.lean](machine/PBase.lean#L24), which the porting script defines, is adapted from Mathlib's `Turing.TM2ComputableInPolyTime` (file `Mathlib/Computability/TuringMachine/Computable.lean` at commit `d13f23b`, Apache-2.0, copyright 2020 Pim Spelier and Daan van Gent). The replay code in [scripts/Replay.lean](scripts/Replay.lean) is adapted from Lean 4 core's `Lean/Replay.lean` (Apache-2.0) and keeps its copyright notice. The upstream files used in `machine/` and `scripts/` were modified. Each modified file says so in a comment near its top, and [machine/README.md](machine/README.md) describes the changes to the files in `machine/`.
