# A polynomial-time approximation for weighted min-max correlation clustering

**For every fixed $\varepsilon>0$, one deterministic algorithm achieves
$O_\varepsilon((\log(2n))^{3+\varepsilon})$ in polynomial time on feasible
weighted general graphs.** The main Lean theorem is
[Polylog.Exact.Output.binary_algorithm](Polylog/BinaryAlgorithm.lean).
It proves both a [comparison with OPT](Polylog/DecodedRun.lean) and
a [comparison with every feasible partition](Polylog/GeneralRun.lean).

[Reproduce the check](#verification) · [Algorithm](ALGORITHM.md) ·
[Proof map](#proof-map) · [Binary machine](MACHINE.md) · [Sources](REFERENCE.md#sources-and-modifications)

Each listed vertex pays its positive weights to vertices outside its
cluster and its negative weights to vertices inside. The objective is
the largest payment. The [input](Polylog/Load.lean) permits two
nonnegative rational weights per ordered pair. Setting both to zero
models a missing edge. Symmetric weights give the undirected case.
Hard pairs must be separated. [Feasibility](Polylog/RivalRun.lean)
is equivalent to having no hard self-pair at a listed vertex.

The [binary program](Polylog/TapeProgram.lean), its polynomial clock
and the approximation constant are
chosen **before** the input. The polynomial may depend on $\varepsilon$.
On the [binary encoding](Polylog/GraphInput.lean), its time is polynomial
in the input length and bounded by $C(n+q+1)^d$, where $q$ is the largest
bit length of a numerator magnitude or denominator in either matrix.
The [implementation proof](MACHINE.md) counts machine transitions.
It gives no practical speed estimate for running Lean code.

Start with [the algorithm](ALGORITHM.md) for the argument, then see
[LP simplifications](SIMPLIFICATIONS.md), [extraction](ACCOUNTING.md),
[event histories](EVENTS.md) and [discarded work](WORK.md).

## Approximation guarantee

For every real ε > 0 Lean proves there is a positive integer $b$,
chosen before the vertex type and input. For every finite ordered vertex
type and every feasible instance with nonnegative rational weights and
decidable hard separations, [Fund.solve and its correctness proof](Polylog/Executable.lean)
returns a feasible labeling with maximum vertex load at most

$$2^{98}\lceil\log_2(2n)\rceil^{3+\varepsilon}\,\mathrm{OPT}.$$

Here $n$ counts vertices in the input. [The budget driver](Polylog/Trial.lean)
handles $n=0$ separately with zero cost. [Units](Polylog/Units.lean) and
[Optimum](Polylog/Optimum.lean) prove the exact cost grid and attainment
of the optimum. The comparison uses no division by OPT, so it includes
the zero-optimum case.

[Induced.arbitrary_vertices](Polylog/FocusRun.lean) extends the same
bound to finite vertex sets in any linearly ordered type. The solver
runs on the subtype of listed vertices and assigns zero outside it.
This preserves feasibility, the optimum and the input word when
vertices use their ranks within the list.

[Induced.natural_approximation](Polylog/LogCostRun.lean) gives
the bound as $C_\varepsilon\log(2n)^{3+\varepsilon}\,\mathrm{OPT}$
with $C_\varepsilon=2^{98}(2/\log 2)^{3+\varepsilon}$. The logarithm
here is natural. [DecodedRun](Polylog/DecodedRun.lean) also proves
that a successful encoded answer recovers the solver's labeling.
For $n\ge 2$, [conventional_bound](Polylog/GeneralRun.lean) gives
the usual $(\log n)^{3+\varepsilon}$ form with an extra factor
$2^{3+\varepsilon}$ in the constant.

## How the polynomial time proof fits together

**The cache proof is complete.** The [event log](EVENTS.md) records
one replacement per failure. When the same route is revisited, its
reconstructed history extends the previous history by the elapsed
number of events. [Semantic](Polylog/Semantic.lean) proves this for
both child rules, discharging the lookup hypothesis for every budget.

**The pass count is polynomial for fixed $b$.** [reference_passes](Polylog/Uniform.lean)
bounds the number of passes at a budget by
$(16n^2)^{28(2^b+150)+5}$ for $n,b>0$. The polynomial cost of a single
traversal is proved separately below.
[The executable traversal](TRAVERSAL.md) follows the actual
ticket path, using the journal and shelf only in proofs. It agrees with
the classical [reference selection](Polylog/Picking.lean) on all reached
requests. [The sweep bound](Polylog/SweepEdges.lean) covers the full
traversal tree, even siblings skipped after a failure. [The forest
bound](EVENTS.md) controls every snapshot in the log and both LP
dimensions. [Stored snapshots](Polylog/SavedPath.lean) agree with
the original visits at every time index. [A batch count](Polylog/SweepSlots.lean)
bounds the number of answer positions allowed across all read sites.

[BeamModel](Polylog/BeamModel.lean) now solves both clustering LPs
exactly using [rational ellipsoids](REFERENCE.md) with no oracle
hypothesis. [BirdSolve](Polylog/BirdSolve.lean) computes the minimizing
point from tight equations. For a dense LP with given dimensions and
coefficient height, Lean bounds the [query sizes](Polylog/BoxCalls.lean),
[iteration count](Polylog/BeamBudget.lean) and [stored state bits](Polylog/BeamState.lean).
[Model.run](Polylog/Reference.lean) uses this solver throughout the clustering proof.
[BeamTrace](Polylog/BeamTrace.lean) bounds the sum of step budgets across
all the questions for one LP, including rejected queries.
[SavedBits](Polylog/SavedBits.lean) bounds the binary lengths of
stored tapes and answer batches when the vertex type enumerates the
input and the trial budget lies in the search interval.
[Polynomial-time Turing machines](MACHINE.md) now cover arithmetic,
array and history access, sums, dot products and evaluation of the
clock given its list of active values. One [uniform polynomial-time LP machine](Polylog/SparseSolver.lean)
reads the original sparse constraint list and price with any injective
variable encoding. It constructs the [dense rational LP](Polylog/DenseSolver.lean),
clears denominators, computes all template data and returns either
infeasibility or every coordinate of the chosen minimizing solution.
The proof includes the adaptive feasibility calls and determinant
calculation. [DenseSize](Polylog/DenseSize.lean) also gives the bound
for a dense input. [ObserveModel](Polylog/ObserveModel.lean) reads
any requested list of point and slack coordinates when supplied with
the affine forms. [GridSolver](Polylog/GridSolver.lean) also builds
the tangents, objective and output requests, even for repeated indices.

[GraphFirstSpec](Polylog/GraphFirstSpec.lean) verifies a polynomial-time
machine for the first root relaxation on the weighted graph alone.
For fixed positive accuracy parameter, it constructs the upper budget
endpoint, the unary grid and the LP and returns that endpoint along with
the encoded root LP answer. The vertex type must enumerate the input.
[GraphTrial](Polylog/GraphTrial.lean) handles later root LP calls given
the budget ticks and flattened history.

[JointHistorySpec](Polylog/JointHistorySpec.lean) gives one polynomial-time
machine per positive accuracy parameter. On a joint input it saves the
exact point and slack arrays or a failure flag. [FlatAttempt](Polylog/FlatAttempt.lean)
also updates the supplier after failure. [JointSeriesSpec](Polylog/JointSeriesSpec.lean)
computes a full batch from the sequence of domains and retained lists.
[EpochWord](Polylog/EpochWord.lean) recovers the first index of the
current epoch from a sequence of domain lists and clocks.
[TrackRun](Polylog/TrackRun.lean) computes the joint clocks and returns
the cutoff, trimmed records and trimmed batch in polynomial time.
[MovementCompact](Polylog/MovementCompact.lean) computes the compacted
path using the first strict threshold crossing of each row. [SupplyRun](Polylog/SupplyRun.lean)
now derives the historical inputs from a captured supplier tape and
a single journal at every reached live level. [ProbeScene](Polylog/ProbeScene.lean)
constructs the ordered centers. [QueryRun](Polylog/QueryRun.lean)
then generates all fixed queries. The machine is chosen before the
input graph and uses a reachable visit, a valid journal and the
specified scalar settings. [OldRun](Polylog/OldRun.lean) constructs
the old child's tape from the same inputs. Its encoding is no longer
than its parent's. [WindowRun](Polylog/WindowRun.lean) constructs
a window child's tape given its ordered pair and padding. [FrontTrace](Polylog/FrontTrace.lean)
handles retry traversal with an address stack and a semantic reader.
[BareExtract](Polylog/BareExtract.lean) removes the rational score
matrix from extraction while preserving every output label.
[VisitRun](Polylog/VisitRun.lean) computes the queries and ordered
tickets from a tracked visit with a good journal and a successful page.
[NextRun](Polylog/NextRun.lean) computes the complete child descriptor
from the visit and a legal ticket. [HandleRun](Polylog/HandleRun.lean)
implements a single stack expansion given a good journal and a root
answer. [ExtentRun](Polylog/ExtentRun.lean) bounds the pending words
after each step. These results use the full finite vertex set.
[BeginRun](Polylog/BeginRun.lean) builds the initial stack from
the graph, budget and journal. [SweepRun](Polylog/SweepRun.lean)
executes a full sweep with supplied unary bounds on time and space.
[RoomRun](Polylog/RoomRun.lean) bounds the step count, stack
space, retry count and journal size by one polynomial in the graph
word length. [PassRun](Polylog/PassRun.lean) generates both unary
limits and executes one traversal at an admissible budget with
a valid journal. [PatchRun](Polylog/PatchRun.lean) updates the
journal at an active failure location.
[RetryRun](Polylog/RetryRun.lean) and [HaltRun](Polylog/HaltRun.lean)
run all retries at the chosen budget and recover the event log just
before the terminal transition. [VerdictRun](Polylog/VerdictRun.lean)
evaluates the acceptance bit. [BisectRun](Polylog/BisectRun.lean)
proves that a polynomial machine selects a budget, or rejects, on a
nonempty graph with the full vertex set. Running the reference test at
that choice gives exactly the answer of the reference budget search.
[VolumeRun](Polylog/VolumeRun.lean) bounds the total number of
vertex visits during label extraction from a successful trace by
8n²(2n+1). [GrowRun](Polylog/GrowRun.lean) bounds labels and proves
that the counters never decrease.

[FinishRun](Polylog/FinishRun.lean) handles the empty input and
reduces the full solver to a local interpreter for a single job.
[ReplyTableRun](Polylog/ReplyTableRun.lean) recovers the first matching
child label vector and the final ledger from a batch of replies.
[FillRun](Polylog/FillRun.lean) bounds the buffers used by the adaptive
rounds, while [PriorRun](Polylog/PriorRun.lean) reuses the same old
partition throughout those rounds.

[RankingRun](Polylog/RankingRun.lean) gives a polynomial-time
procedure for rank selection from row profiles. It scores a partial
choice by multiplying one-dimensional sums, so it avoids enumerating
joint completions. [AllocateRun](Polylog/AllocateRun.lean) computes
the coefficients from the ledger. [GaugeRun](Polylog/GaugeRun.lean)
reads the required thresholds from a correctly encoded row.

[ReadBits.uniform_turn](Polylog/EngineRun.lean) implements the
[selected window split](MACHINE.md#the-selected-window-split). It supplies
the interpreter required by [SwitchRun](Polylog/SwitchRun.lean).
[Output.approximation](Polylog/GuaranteeRun.lean) combines the resulting
program with decoding and the approximation proof. All three steps use
the same scale parameter.

The [archived kernel replay](audits/kernel-replay.txt) checked 15,603
local constants in 653 modules using Lean 4.37.0. All 2,382 declaration axiom
reports and 1,033 executable tests passed. The [verification instructions](#verification)
explain how to compare a clean build with the archived result.

## What got simpler

* Each radius has just one capacity. This reduces the number of tables
  from quadratic to linear in the depth and the old-call reserve from
  $4^J$ to $2^J$. The selector searches for the first valid triple.
* A monotone matrix covers all separated pairs. Two inequalities per
  vertex replace the separate execution trace and block count.
* Twice the optimum value of a piecewise linear LP objective is a
  monotone clock. A single integer at a level identifies the epoch.
  Root, old and window observations use the same motion estimate.
* Recompute the shared metric by the entrywise maximum of the scaled
  query metrics and zero. Its triangle constraints and tracking can be
  dropped. The successful LP uses one shared test on nearby pairs. A row is
  marked once for excess in the shared matrix, independent of how many
  auxiliary metrics use it.
* The anchor is an entire ball. Each pivot needs one representative
  lookup per exceptional piece. The same exceptional set is used in
  every window domain. One row of the joint LP includes all its query
  coordinates, so the marking threshold can equal the minimum anchor size.
* A failed LP contributes local constraints to its parent. At any point
  in the same epoch the parent metric would itself witness feasibility.
  This contradiction replaces a dual certificate and the rounding of
  its coefficients.
* Every recursive child reduces the product of capacity and reference
  capacity. One induction handles both old and new children, including
  discarded work, subject to the per-class multiplicity estimate.

## Proof map

| Argument | Starting point | Status |
| --- | --- | --- |
| All input sizes | [Total](Polylog/Total.lean), [Attempt](Polylog/Attempt.lean) | Empty case without a solver. A conditional bound given locally certified passes for nonempty graphs |
| Retained LP | [Net](Polylog/Net.lean), [Flatten](Polylog/Flatten.lean) | Head replacement, exact block layout and witness equivalence |
| Root feasibility | [Sparse](Polylog/Sparse.lean), [Encode](Polylog/Encode.lean), [MatrixLP](Polylog/MatrixLP.lean) | Sparse affine inequalities and a finite matrix with the same feasibility condition |
| Finite optimization | [Instance](Polylog/Instance.lean), [Unified](Polylog/Unified.lean), [Tangents](Polylog/Tangents.lean), [Recover](Polylog/Recover.lean) | Root and joint generators, feasibility equivalence and recovery of a grid optimizer given a matrix minimum |
| Exact LP decisions | [Endpoint](Polylog/Endpoint.lean), [Enumerate](Polylog/Enumerate.lean), [Reference](Polylog/Reference.lean) | Finite reference solver via affine substitution. Exponential candidate count |
| Matrix size | [Count](Polylog/Count.lean), [Size](Polylog/Size.lean), [Columns](Polylog/Columns.lean) | Row and column bounds in forest sizes, domain sizes, query count and grid parameter |
| Encoding | [Height](Polylog/Height.lean), [BudgetBits](Polylog/BudgetBits.lean) | Bisection grid and dense coefficients given sparse heights |
| Histories | [Last](Polylog/Last.lean), [JointHistory](Polylog/JointHistory.lean), [Repair](Polylog/Repair.lean) | Adjacent forest updates and one final success imply valid histories. A failed joint solve triggers a concrete transfer |
| Storing observations | [Jumps](Polylog/Jumps.lean), [Flags](Polylog/Flags.lean), [Compact](Polylog/Compact.lean) | Retain endpoints and one observation per simultaneous set of new flags |
| Frozen observations | [Blueprint](Polylog/Blueprint.lean), [Concrete](Polylog/Concrete.lean) | Tasks and budget decisions from supplied forest and compatible pages |
| Conditional comparison with OPT | [Frozen](Polylog/Frozen.lean), [Optimum](Polylog/Optimum.lean) | Exact rational grid and achieved optimum, conditional on the preparation oracle |
| Preparing a round from observations | [Joint](Polylog/Joint.lean), [Assemble](Polylog/Assemble.lean) | Shared table, exceptions, padded domains and complete opponent list |
| Choice on any remainder | [Diagonal](Polylog/Diagonal.lean), [Picker](Polylog/Picker.lean) | One level per radius, with a deterministic finite search for a level, pivot and anchor |
| Compiling frozen tables | [Machine](Polylog/Machine.lean), [Compile](Polylog/Compile.lean) | Builds a program from valid tables and child programs for every local subset |
| Budget bisection | [Search](Polylog/Search.lean) | Executable search, safe lower bounds and comparison on a rational grid |
| Conditional root bound | [Settlement](Polylog/Settlement.lean) | From the root LP and a finite extraction program |
| Composition of recursive calls | [Program](Polylog/Program.lean), [Dispatch](Polylog/Dispatch.lean) | Induction over local rules for the old and new children |
| Visit and payment bounds | [Fund](Polylog/Fund.lean), [Reserve](Polylog/Reserve.lean), [Book](Polylog/Book.lean) | Each old slot is reserved once. Exact window multiplicities fund the new jobs |
| Charging crossings | [Price](Polylog/Price.lean), [Source](Polylog/Source.lean), [Deal](Polylog/Deal.lean) | Both endpoints covered at the stated price |
| Absorb the depth factors for arbitrary positive ε | [Rate](Polylog/Rate.lean) | Proved with explicit ceiling logs |
| Deterministic threshold selection | [Windows](Polylog/Windows.lean) | Executable selector with a credit invariant |
| Partitioning a window | [Peel](Polylog/Peel.lean) | Free-vertex crossing lemma and prefix rule |
| Pivot and exceptional pieces | [Pivot](Polylog/Pivot.lean), [Local](Polylog/Local.lean) | A single representative determines each mode. New descents certify both child memberships |
| Assignment and far witnesses | [Assign](Polylog/Assign.lean), [Register](Polylog/Register.lean), [Signals](Polylog/Signals.lean) | Full anchors, registration and normalized signals follow from the metric and movement hypotheses |
| Executing a prepared pivot | [Execute](Polylog/Execute.lean) | Fixes the windows, credit and subdomains before the new child representatives are returned |
| Whole partition | [Play](Polylog/Play.lean), [Loop](Polylog/Loop.lean), [Record](Polylog/Record.lean) | Old jobs, scoring, repeated pivots and window jobs preserve the caller’s reserves |
| Overlap and recursive costs | [Credit](Polylog/Credit.lean), [Old](Polylog/Old.lean) | Per-entry and finite block bounds |
| Rational LP grid | [Grid](Polylog/Grid.lean), [Value](Polylog/Value.lean) | Monotone optimum clock and movement on growing domains, allowing ties |
| Compressing an epoch | [Marked](Polylog/Marked.lean), [Stamp](Polylog/Stamp.lean), [Period](Polylog/Period.lean) | One integer bounds arrivals and clock change, with a bound on distinct epochs |
| Joint LP | [Envelope](Polylog/Envelope.lean), [Form](Polylog/Form.lean), [Optimize](Polylog/Optimize.lean) | Recomputed shared metric, projected feasible set, valid table from optimizer history |
| Child observations | [Stream](Polylog/Stream.lean), [Feed](Polylog/Feed.lean) | Old and window domains inherit motion from the supplying search |
| Failed searches | [Transfer](Polylog/Transfer.lean), [Enroll](Polylog/Enroll.lean), [Advance](Polylog/Advance.lean) | Ordered block transfer, retention and strict advance of the old epoch after a failed joint search |
| Joint movement and capacity | [Rows](Polylog/Rows.lean), [Quota](Polylog/Quota.lean), [History](Polylog/History.lean) | A bound on the joint row covers every query. The four counts give both capacity inequalities. A clock segment and two feasible observations supply the old scene |
| Integer radius selection | [Radius](Polylog/Radius.lean), [Dyadic](Polylog/Dyadic.lean) | Bounded scan, exact scale ratios and depth for positive capacities |
| Greedy anchors and stability | [Pack](Polylog/Pack.lean), [Dense](Polylog/Dense.lean) | Eligibility, separation and coverage under the stated motion bounds |
| Padded windows | [Available](Polylog/Available.lean) | Ordered usable windows, layout, domain size and coverage under the exception quota |
| Credit through subsets | [Ledger](Polylog/Ledger.lean) | Individual updates preserve a global total, with a call bound from the block certificates |
| Anchor estimates | [Average](Polylog/Average.lean), [Mask](Polylog/Mask.lean) | Squared motion, retention margin and mask coverage |
| One test for all queries | [Shared](Polylog/Shared.lean) | Shared row mark count, old eligibility and normalized mean bound |
| Retaining a failed search | [Extend](Polylog/Extend.lean) | Homogeneity, integral validity and progress by reusing the parent metric |
| Nested metric systems | [Systems](Polylog/Systems.lean), [Convex](Polylog/Convex.lean) | Concrete positive budgets, midpoint closure and safe rejection of a root budget |
| Integral partitions | [Labels](Polylog/Labels.lean) | Two independent pairs prove both distinguished-set bounds |
| Growing domains | [Growing](Polylog/Growing.lean) | Old and window domain inclusion on extended histories |
| Integer settings | [Scale](Polylog/Scale.lean), [Frame](Polylog/Frame.lean) | Root and both transitions. One inequality on three exponents controls remaining depth |
| Population and clock ranges | [Population](Polylog/Population.lean), [Measure](Polylog/Measure.lean) | Anchor and query counts, radii, joint optimizer and query enumeration bounds |
| Grid and local counts | [Precision](Polylog/Precision.lean), [Multiplicity](Polylog/Multiplicity.lean) | Resolution, stamp range and epoch bounds given numeric parameter inequalities |
| All discarded preparation work | [Cache](Polylog/Cache.lean), [Work](Polylog/Work.lean) | Direct sum over all addresses and separate tree argument given per-level multiplicities |
| Concrete addresses | [Indexing](Polylog/Indexing.lean), [Route](Polylog/Route.lean), [Journal](Polylog/Journal.lean) | Derives global multiplicities and archive bounds from local insertions without an assumed tree |
| Numerical sweep limit | [Fuel](Polylog/Fuel.lean) | For positive input size the computed fuel is bounded by $(16n^2)^{28(\nu+150)+5}$ |
| Repeated sweeps | [Address](Polylog/Address.lean), [Pass](Polylog/Pass.lean) | Fuel bound and conditional ratio assuming a pass preserves the cache invariant, consumes a fresh key on each interruption and certifies its verdict |
| Recursive requests | [Tickets](Polylog/Tickets.lean), [Descent](Polylog/Descent.lean), [Traversal](Polylog/Traversal.lean) | Both kinds of child use at most half the parent capacity. The traversal builds a valid blueprint or reports a reached failure |
| Preparing a page | [Schedule](Polylog/Schedule.lean), [Recipe](Polylog/Recipe.lean), [Samples](Polylog/Samples.lean), [Prepare](Polylog/Prepare.lean) | Enumerate active levels, run joint LPs and compact successful histories. A failed level identifies an infeasible joint system |
| Committing a path | [Notice](Polylog/Notice.lean), [CachePass](Polylog/CachePass.lean), [Trial](Polylog/Trial.lean), [Provider](Polylog/Provider.lean), [Upper](Polylog/Upper.lean) | Conditional approximation from local history and update guarantees |
| Epoch recovery | [Recent](Polylog/Recent.lean), [Tuned](Polylog/Tuned.lean), [Tapes](Polylog/Tapes.lean), [Trim](Polylog/Trim.lean), [Sheet](Polylog/Sheet.lean), [Levels](Polylog/Levels.lean) | One grid and one supplier tape. Compute the current old and joint epochs from stamps |
| Local update | [Barrier](Polylog/Barrier.lean), [Barred](Polylog/Barred.lean), [Seal](Polylog/Seal.lean), [Visit](Polylog/Visit.lean) | A timestamp and a permanent exclusion imply strict progress. The failed LP produces the new forest and exclusion |
| Supplier histories | [Origin](Polylog/Origin.lean), [Inherit](Polylog/Inherit.lean), [Branches](Polylog/Branches.lean), [Registry](Polylog/Registry.lean) | Root initialization, clock inheritance, address digits and conditional guarantee from lookup and persistence |
| Domain growth | [DomainGrowth](Polylog/DomainGrowth.lean) | The size filter accepts every window in a valid table. Child domains grow on fixed nested epochs |
| Reconstruction | [Timeline](Polylog/Timeline.lean) | Align the old and joint histories and certify the compact table |
| Persistent state | [Notebook](Polylog/Notebook.lean), [EventLog](Polylog/EventLog.lean) | One comparison per route and level suffices. The last window on a path determines which forest changes |
| Reading a log | [Reload](Polylog/Reload.lean), [Retrieval](Polylog/Retrieval.lean) | Reconstruct the net for a query rank and reduce the conditional theorem to lookup on generated histories |
| Skipped visits | [Past](Polylog/Past.lean), [Saved](Polylog/Saved.lean) | For generated logs, matching the times and domains of writes suffices to prove the entire query path |
| Reconstructing children | [OldChild](Polylog/OldChild.lean), [WindowChild](Polylog/WindowChild.lean), [Children](Polylog/Children.lean) | Both kinds of child agree with the actual requests of a successfully prepared page |
| Traversal coverage | [Steps](Polylog/Steps.lean), [Picking](Polylog/Picking.lean) | Every nonterminal ticket has a child. Visits use the parent or a query as supplier |
| From prefixes to the ratio | [Aligned](Polylog/Aligned.lean), [Consistency](Polylog/Consistency.lean) | Derive the LP paths, persistence of each failure and the approximation guarantee assuming stable routes |
| Identical routes | [Branching](Polylog/Branching.lean), [Baseline](Polylog/Baseline.lean), [CommonLevel](Polylog/CommonLevel.lean) | Root prefix, lookup by rank, equality of all earlier LP inputs and answers |
| Epoch stability | [Phase](Polylog/Phase.lean), [FreezeAt](Polylog/FreezeAt.lean), [CompareChildren](Polylog/CompareChildren.lean) | Identical routes fix both start times. Old and window children preserve the earlier observations |
| Reference result | [Semantic](Polylog/Semantic.lean), [Uniform](Polylog/Uniform.lean) | Proved lookup completeness, uniform ratio and polynomial pass count |
| Executable algorithm | [DecodeChild](Polylog/DecodeChild.lean), [DecodePath](Polylog/DecodePath.lean), [WalkAt](Polylog/WalkAt.lean), [LogDriver](Polylog/LogDriver.lean), [Executable](Polylog/Executable.lean) | Unique visits, direct computation from a log, agreement with the reference result |
| LP coefficient bounds | [MatrixHeight](Polylog/MatrixHeight.lean), [MeshBits](Polylog/MeshBits.lean), [JointInput](Polylog/JointInput.lean) | Dense root and joint LP data and a polynomial bound on the grid resolution |
| Budget search | [Trials](Polylog/Trials.lean) | A trace of actual budget indices, the same answer and a polynomial total pass allowance |
| Exact LP reduction | [Rigid](Polylog/Rigid.lean), [Gram](Polylog/Gram.lean), [BoxOptimization](Polylog/BoxOptimization.lean) | Signed rational solutions, exact objective cutoff, query and coefficient bounds |
| Clustering LP reduction | [ClearProgram](Polylog/ClearProgram.lean), [BoxModel](Polylog/BoxModel.lean), [RealBox](Polylog/RealBox.lean) | Clear rational denominators and prove the projected decision specification under a cube oracle |
| Query bits and recovery | [BoxCalls](Polylog/BoxCalls.lean), [BirdSolve](Polylog/BirdSolve.lean), [BirdInputs](Polylog/BirdInputs.lean), [SlackGap](Polylog/SlackGap.lean) | Total query length, executable determinant recovery and a rational feasibility gap |
| Exact feasibility | [BeamCache](Polylog/BeamCache.lean), [BeamModel](Polylog/BeamModel.lean), [BeamState](Polylog/BeamState.lean) | Materialized rational ellipsoids, exact projected optima and bounds on every iterate |
| Forests and LP sizes | [ForestMass](Polylog/ForestMass.lean), [ForestSplice](Polylog/ForestSplice.lean), [ForestLog](Polylog/ForestLog.lean), [ForestRows](Polylog/ForestRows.lean) | Sum of all stored query nodes, including superseded snapshots, and dimensions at each tracked input |
| Sweep size | [RoutedTickets](Polylog/RoutedTickets.lean), [ReachCount](Polylog/ReachCount.lean), [SweepReads](Polylog/SweepReads.lean), [SweepEdges](Polylog/SweepEdges.lean) | Inject addresses into legal routes and bound all page reads and child calls in the full traversal tree |
| Finite histories | [TailTrack](Polylog/TailTrack.lean), [SavedVisit](Polylog/SavedVisit.lean), [SavedPath](Polylog/SavedPath.lean) | Clamp all times to the last row, recover the current request and restore the exact visit |
| Batch sizes | [BatchLevel](Polylog/BatchLevel.lean), [BatchChild](Polylog/BatchChild.lean), [PathSlots](Polylog/PathSlots.lean), [SweepSlots](Polylog/SweepSlots.lean) | Reuse raw answers for both epochs and bound the positions in the batches along a path and across a sweep |
| Returned rational values | [OutputBits](Polylog/OutputBits.lean), [DecodedBits](Polylog/DecodedBits.lean), [HistoryBits](Polylog/HistoryBits.lean) | Bound both parts of each recovered coordinate even for unused columns and zero defaults |
| Binary histories | [TapeBits](Polylog/TapeBits.lean), [RationalWord](Polylog/RationalWord.lean), [BufferWord](Polylog/BufferWord.lean), [SavedBits](Polylog/SavedBits.lean) | Bound the lengths of encoded buffers and joint batches uniformly over all tracked visits |
| Bit machines | [WordArith](Polylog/WordArith.lean), [WordLookup](Polylog/WordLookup.lean), [ReadBatch](Polylog/ReadBatch.lean), [ReadBuffer](Polylog/ReadBuffer.lean) | Exact rational arithmetic, coordinate access by position and lookup at arbitrary binary times |
| Array computation | [WordSum](Polylog/WordSum.lean), [WordDot](Polylog/WordDot.lean), [WordClock](Polylog/WordClock.lean) | A linear bound on prefix accumulator bits, polynomial-time dot products and objective evaluation |
| LP feasibility | [MachineBox](Polylog/MachineBox.lean), [MachineTrace](Polylog/MachineTrace.lean) | A single bit machine for all dimensions agrees with the executable ellipsoid check |
| Adaptive decisions | [Discount](Polylog/Discount.lean), [StaticScale](Polylog/StaticScale.lean), [SlotModel](Polylog/SlotModel.lean), [JobSize](Polylog/JobSize.lean) | A list of proposed decreases and equalities replaces the two searches and uses a common scale |
| Recovery | [MachineDet](Polylog/MachineDet.lean), [MachineRecover](Polylog/MachineRecover.lean) | Form the normal equations from columns and compute the Cramer expression over the rationals |
| Prepared optimizer | [PreparedLP](Polylog/PreparedLP.lean), [OptimizerSize](Polylog/OptimizerSize.lean), [ScaleModel](Polylog/ScaleModel.lean) | One machine computes all minimizing coordinates or indicates infeasibility from ordered templates |
| Root LP | [GraphFirstSpec](Polylog/GraphFirstSpec.lean), [GraphDecision](Polylog/GraphDecision.lean) | Construct the root LP from graph weights, hard neighbors and retained clauses, including its initial call without a history |
| Joint LP | [JointProgram](Polylog/JointProgram.lean), [JointHistorySpec](Polylog/JointHistorySpec.lean) | Compile the LP and observe all four vertex indices with one optimizer call |
| Retained systems | [FlatClock](Polylog/FlatClock.lean), [FlatAttempt](Polylog/FlatAttempt.lean) | Replace one head domain, transfer a list of systems and implement a failed attempt with a bounded fold |
| Saved batches | [JointSeriesSpec](Polylog/JointSeriesSpec.lean), [JointShared](Polylog/JointShared.lean) | Map the optimizer over the supplied history and recover the shared matrix from component values |
| Per-page work | [TicketCount](Polylog/TicketCount.lean) | Duplicate-free tickets and a bound per active level |
| Queries from one tape | [ProbeScene](Polylog/ProbeScene.lean), [QueryRun](Polylog/QueryRun.lean) | Construct centers and the ordered query templates from one supplier and journal |
| Child tapes | [FeeChild](Polylog/FeeChild.lean), [OldRun](Polylog/OldRun.lean), [WindowRun](Polylog/WindowRun.lean) | Compute the old tape and the window tape given its pair and padding |
| Padding and child sizes | [SizeRun](Polylog/SizeRun.lean), [PadsRun](Polylog/PadsRun.lean), [IssueRun](Polylog/IssueRun.lean), [StripRun](Polylog/StripRun.lean) | Bound both buffers and compute the ordered padding rows. Recover a tag by two local ranks |
| Ticket dispatch | [SlotsRun](Polylog/SlotsRun.lean), [OppRun](Polylog/OppRun.lean), [EmitRun](Polylog/EmitRun.lean), [BindRun](Polylog/BindRun.lean) | Emit each level's tickets and compute either child buffer from the parent query and ticket |
| Page from a visit | [PageRun](Polylog/PageRun.lean), [RouteRun](Polylog/RouteRun.lean), [ActiveRun](Polylog/ActiveRun.lean), [VisitRun](Polylog/VisitRun.lean) | Recover the active levels in order, construct their queries and emit all tickets of a successful page |
| Child descriptors | [TinyRun](Polylog/TinyRun.lean), [FirstRun](Polylog/FirstRun.lean), [DigitRun](Polylog/DigitRun.lean), [NextRun](Polylog/NextRun.lean) | Test smallness, identify failed levels and compute the route, radius and tape of a legal child |
| Traversal stack | [StackRun](Polylog/StackRun.lean), [TaskRun](Polylog/TaskRun.lean), [HandleRun](Polylog/HandleRun.lean), [ExtentRun](Polylog/ExtentRun.lean) | Simulate one expansion and bound the pending stack at every step |
| Ambient vertex type | [FocusRun](Polylog/FocusRun.lean) | Restrict to listed vertices, solve and extend by zero |
| Starting a sweep | [SplitRun](Polylog/SplitRun.lean), [SeedRun](Polylog/SeedRun.lean), [BeginRun](Polylog/BeginRun.lean), [SweepRun](Polylog/SweepRun.lean) | Reconstruct the root history and run a complete sweep with supplied unary bounds |
| One pass | [RoomRun](Polylog/RoomRun.lean), [PassRun](Polylog/PassRun.lean), [OwnerRun](Polylog/OwnerRun.lean), [PatchRun](Polylog/PatchRun.lean) | Derive the sweep bounds from graph length, execute the sweep and compute the repair for a tracked active level |
| Budget search | [RetryRun](Polylog/RetryRun.lean), [HaltRun](Polylog/HaltRun.lean), [VerdictRun](Polylog/VerdictRun.lean), [BisectRun](Polylog/BisectRun.lean) | Run all retries at a budget and select an optional budget using only acceptance bits |
| Retry traversal | [FrontTrace](Polylog/FrontTrace.lean) | Recover the exact first failure from an address stack with a semantic reader |
| Extraction | [BareExtract](Polylog/BareExtract.lean) | Preserve the labels with only the natural counters, a cached batch and first-hit colors |

## Final proof steps

| Step | Lean source | Conclusion |
|---|---|---|
| Replay | [VolumeRun](Polylog/VolumeRun.lean), [RecoverRun](Polylog/RecoverRun.lean) | A bound on the number of job requests and replies |
| Rank selection | [RankingRun](Polylog/RankingRun.lean), [GaugeRun](Polylog/GaugeRun.lean) | Choose the ranks by multiplying sums over individual coordinates |
| Window split | [PickedRun](Polylog/PickedRun.lean), [EngineRun](Polylog/EngineRun.lean) | Implement the split from the chosen level, pivot and anchor |
| Decoding | [DecodedRun](Polylog/DecodedRun.lean), [GuaranteeRun](Polylog/GuaranteeRun.lean) | Connect the machine to the semantic solver and its comparison with OPT |
| Bit cost | [BitCostRun](Polylog/BitCostRun.lean) | Bound the same clock in terms of vertex count and weight size |
| Comparison | [RivalRun](Polylog/RivalRun.lean), [GeneralRun](Polylog/GeneralRun.lean) | Compare with every feasible equivalence relation, including those of cost zero |
| Whole algorithm | [BinaryAlgorithm](Polylog/BinaryAlgorithm.lean) | One program, with bits on every stack and a single polynomial clock for every input word |

## Which route to follow

The active proof uses **retained constraints**. Each failed joint search
passes a block to its parent. The parent can supply the shared matrix
itself. There is no separate dual problem, repeated projection loop or
coefficient rounding in this route.

[Graph.certified](Polylog/Guarantee.lean) and
[Budget.compete](Polylog/Budget.lean) preserve the earlier argument
using an explicit decreasing trace. See [the new accounting proof](ACCOUNTING.md)
for the shorter hypotheses in Fund.compete.

[Project](Polylog/Project.lean), [Learn](Polylog/Learn.lean),
[Cut](Polylog/Cut.lean) and [Hinge](Polylog/Hinge.lean) preserve an
alternative separation proof developed before the shorter argument.
They are audited separately and are outside the dependency chain of
the retained-system theorems.

## Verification

Use [elan](https://github.com/leanprover/elan) and Python 3.11 or newer
on Linux or macOS. From the repository root, enter the new Lake project
before invoking Lean. Its [toolchain](lean-toolchain) selects Lean 4.37.0.
The [manifest](lake-manifest.json) pins Mathlib at
[b19a33d](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a)
and fixes all transitive package revisions.

```sh
cd polylog
lake exe cache get
python3 -u check.py > .lake/clean.log &&
  python3 compare.py --same-source --allow-refresh audits/kernel-replay.txt .lake/clean.log
```

[check.py](check.py) builds the project serially in a fresh directory
using the pinned dependencies. It runs [Audit.lean](Audit.lean) with
warnings as errors and [replays the project declarations](Replay.lean)
in Lean's kernel. It rejects unreferenced local modules and unexpected
axioms. The allowed axioms are propositional extensionality, classical
choice and quotient soundness.

The [archived log](audits/kernel-replay.txt) comes from an incremental
build followed by a full kernel replay. The comparison accepts that log
with `--allow-refresh`. The new build above is clean. The
`--same-source` check requires matching source digests, replayed module
sets, audited declaration names and axiom lists. Look for
`PASS with kernel replay (653 modules, 2382 audited theorems)` at the
end of the new log.

Use `lake build Polylog` for ordinary development. The optional commands
`python3 stress.py` and `python3 box_stress.py` exercise small examples
independently of Lean. [Source checks](REFERENCE.md#rechecking-the-machine-ports)
verify the earlier machine modules and upstream files.

## Credits and scope

The proof was developed with OpenAI's ChatGPT and Codex, with Claude Code
from Anthropic contributing independent lemma drafts. Lean checks the
integrated statements. See [the earlier Astra formalization](../README.md),
[the port notes](REFERENCE.md#sources-and-modifications) and
[OpenAI's KMedianRecovery library](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery)
for the origins of the arithmetic, optimization and machine proofs.
The project uses the repository's [Apache 2.0 license](../LICENSE).
The [upstream license](LICENSE-Box) is included.

The guarantee concerns transitions of a binary machine at each fixed ε.
The exponent may depend on ε. Kernel replay checks the formal proof.
The interpretation of the formal statement and its relationship to the
informal argument remain open to independent review.
