# Polynomial time on binary inputs

For each fixed positive accuracy parameter,
[binary_algorithm](Polylog/BinaryAlgorithm.lean) gives one program and
one polynomial in the input bit length, chosen before the graph.
Every stack uses bits. The program halts within this clock on every
word. Its approximation guarantee applies to encoded feasible graphs.

## What Lean checks

[TapeProgram](Polylog/TapeProgram.lean) describes machines with
finite control, a finite set of stacks and a binary alphabet.
A proof of [TM2ComputableInPolyTime](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/Computable.html#Turing.TM2ComputableInPolyTime)
gives an actual machine and a polynomial bounding its transitions on
the specified encoding. These proof objects may be noncomputable
Lean definitions. The executable solver and its correctness theorem
remain separate. No claim concerns wall-clock time in the Lean runtime.

[WordArith](Polylog/WordArith.lean) identifies our rational encoding
with that of the verified arithmetic machines. Decoding after encoding
recovers the exact rational, so encodings distinguish distinct values.
The checked operations are addition, subtraction, multiplication,
division and comparison. Division by zero returns zero as in Lean.
[WordLookup](Polylog/WordLookup.lean) reads an array of rationals
from a binary index and the encoded array. It agrees with the point
and vector readers given the coordinate's position. Finding a position
in a sorted list is a separate task.

### Reading late times

A legal tape or batch has at least one row. The encoding of a row is
always nonempty. A failed optimizer answer is represented by one false
bit. In particular a failed answer is distinguishable from the empty
word produced by an out-of-range lookup.

[TimeRead](Polylog/TimeRead.lean) first looks up the binary time.
If it misses, it reads row zero of the reversed list. This implements
the same clamped access for every time, without looping up to a possibly
huge time index. [ReadBuffer](Polylog/ReadBuffer.lean) first removes
the tape's error field. [ReadBatch](Polylog/ReadBatch.lean) uses one
machine for every horizon and proves that unpacking the returned row
recovers the original batch read. These results concern encoded rows.
The algorithms do not construct the time history from the graph.

### Sums and dot products

[WordSum](Polylog/WordSum.lean) specializes the fold from the earlier
[PLumen argument](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PLumen.lean).
A short proof gives a linear bound on the rational accumulator size.
The height of one number is at most the length of its encoding. Adding
numbers of heights $a$ and $b$ requires at most $a+b+1$. The row format
already pays more than this extra bit per number. Induction therefore
bounds the height of every prefix sum by the length of the input word
$L$. Its rational encoding takes at most $3L+6$ bits. The fold uses
the polynomial $6X+8$ to bound the encoded state as a function of its
initial size. This is a space estimate for the fold state. The proof
of polynomial time uses the iteration theorem and the addition machine.

[WordDot](Polylog/WordDot.lean) zips two rational arrays, multiplies
and sums. Unequal inputs use their common prefix length.
[WordClock](Polylog/WordClock.lean) proves that the double-sum machine
computes the actual objective clock when given a duplicate-free
enumeration of the active slacks. [GridSolver](Polylog/GridSolver.lean)
handles repeated coordinate names when constructing the price.

## Uniform feasibility machine

[MachineBox](Polylog/MachineBox.lean) equates the output of one fixed
machine on each integer feasibility question with the executable
ellipsoid answer. It works for all input dimensions, including zero.
The machine pads the column count by two before the ellipsoid loop.
[MachineFinite](Polylog/MachineFinite.lean) also exposes the underlying
transposition and multiplication machines uniformly over matrix sizes.

[MachineTrace](Polylog/MachineTrace.lean) bounds the sum of step
allowances over the adaptive questions of a dense LP. It multiplies
the bound on the number of questions by the decision polynomial at the
largest possible encoding length. This calculation accounts for
running the machine on each question once the bits have been supplied.

## From all the questions to one machine

The usual binary search recalculates both endpoints. Here an ordered
list suffices. For example, cap 13 gives discounts 7, 3, 2 and 1.
For each discount, lower the current price if the cheaper question
is feasible. After the prices, try each equality in order. Keep
each one that maintains feasibility. One extra bit records whether
the original cap was feasible. The machine may still scan every
proposal if that first bit is false. The final result then ignores
the history and indicates failure.

[Discount](Polylog/Discount.lean) and [GreedyFlags](Polylog/GreedyFlags.lean)
prove that the accepted equalities match the binary search. Scaling
at the maximum price keeps the left side of the price inequality
fixed. Each trial only changes the final right side and the enabled
rows. Both signs of an equality refer to the same history bit. An
unvisited position defaults to false. Proposing means temporarily
appending true to the prior answers.

[SlotModel](Polylog/SlotModel.lean) verifies that a single machine
reads this template and returns the initial bit and every subsequent
answer. Passing these to the original recovery and decoding routines
produces the same exact LP output. [JobSize](Polylog/JobSize.lean)
bounds the template size and machine time for a dense LP, including
the cost of creating each trial query and the adaptive control flow.
For the size proof, [ChoiceSize](Polylog/ChoiceSize.lean) uses two
extreme histories to bound the lengths of both choices in every row.
Neither of these histories needs to be feasible.

## Recovery from the accepted equations

The [recovery template](Polylog/ColumnPlan.lean) lists the columns of
the equality system and its right side. A rejected row contributes a
zero in every column. For a matrix $T$ of these rows and right side
$c$, pairwise column dot products give $T^\top T$. Dotting each column
with $c$ gives $T^\top c$. This works even when either axis is empty.

[MachineRecover](Polylog/MachineRecover.lean) uses Bird's determinant
and Cramer's rule. The machine agrees with the total rational expression
even if the determinant vanishes. [ColumnModel](Polylog/ColumnModel.lean)
combines it with the decision machine. A tag distinguishes infeasibility
from a feasible solution with zero coordinates.
[PreparedLP](Polylog/PreparedLP.lean) gives a single polynomial-time
machine on these inputs and proves the primal solution correct.
[OptimizerSize](Polylog/OptimizerSize.lean) bounds the input size in
terms of the dense row count, column count and coefficient bit bound.

[ScaleModel](Polylog/ScaleModel.lean) computes the determinant limit,
initial price cap and common scaling factor from the two unary
dimensions and the binary peak. The factorial and power machines
iterate over the unary columns.

[SeedModel](Polylog/SeedModel.lean) removes the discount table and
scan length from the prepared input. The number of discounts is the
bit length of the cap. [DebitRun](Polylog/DebitRun.lean) creates
one binary address and one pair of rational choices per bit. A
[fold bound](Polylog/DebitSize.lean) controls every prefix, including
the empty list when the cap is zero. [SeedSize](Polylog/SeedSize.lean)
bounds the remaining input. It contains the two dimensions, peak,
fixed rows, toggle choices, price coefficients and recovery table.

## From the dense rational program

[DenseProgram](Polylog/DenseProgram.lean) pairs the list of rows with
the objective vector. Each row pairs its coefficient vector with its
right side. The two list lengths recover both dimensions even for
empty lists. Clear each row and the price separately. Take the maximum
of one and all absolute integer entries to recover the peak.

The key simplification is a single list of equations, ordinary rows
followed by coordinate rows. [FlagData](Polylog/FlagData.lean) gives
each equation one bit position. The two inequality choices for an
equality share this position. [ColumnBuild](Polylog/ColumnBuild.lean)
reads the same list by column to build the unscaled recovery system.
[SeedBuild](Polylog/SeedBuild.lean) builds the complete input of the
adaptive optimizer, with no supplied scales or templates.
[DenseSize](Polylog/DenseSize.lean) bounds the time polynomial by
substituting a bound in the row count, column count and rational height.

## From unaggregated sparse rows

[SparseSolver](Polylog/SparseSolver.lean) starts with the actual
constraint list and price as affine expressions. Each term pairs a
variable identifier with a rational coefficient. The theorem quantifies
over all injective variable encodings. The machine only compares words.

[SparseCode](Polylog/SparseCode.lean) adds the redundant price row to
preserve variables occurring only in the objective. [KeepLast](Polylog/KeepLast.lean)
visits the occurrences backwards, prepending a key only the first
time it sees it. This matches the column order in MatrixSolve.
[WordAgree](Polylog/WordAgree.lean) appends a high bit before comparing
two words as binary numbers, preserving trailing zeros.
[SparseCoeff](Polylog/SparseCoeff.lean) sums every matching term,
including repetitions and cancellation. [SparseTable](Polylog/SparseTable.lean)
proves that the resulting rational input is exactly the one used by
the dense machine, including the sign of each right side.

## Reading the answer

An affine query can use variables outside the LP. [Observe](Polylog/Observe.lean)
proves that their contributions vanish under the solver's decoding.
The machine expands the query in the original column order and
computes one dot product plus the constant. This avoids building an
explicit dictionary of all variable names and recovered values.

[ObserveModel](Polylog/ObserveModel.lean) proves that a list of
queries for the chosen point and slacks yields exactly the requested
values from `Model.run`, in order, even with repeated or inactive
indices. The LP and the requested affine forms are inputs. An empty
successful answer has a tag bit, so it remains distinct from failure.

## From a graph to its first LP answer

[GraphFirstSpec](Polylog/GraphFirstSpec.lean) fixes a positive accuracy
parameter before choosing a machine and its polynomial. Its only input is
a [weighted graph](Polylog/GraphInput.lean), with the whole ordered vertex
type as the vertex set. Each row gives the vertex name, the two weights
per target in order and the list of hard neighbors. The canonical name
is the binary rank. [GraphBitSize](Polylog/GraphBitSize.lean) bounds the
input word by the number of vertices and the height of the weights.

The machine forms the [common denominator](Polylog/GraphDen.lean) and
[upper search endpoint](Polylog/GraphHigh.lean) in binary. The grid
requires an explicit list of slopes. [FillMesh](Polylog/FillMesh.lean)
constructs it in unary using the polynomial bound on the resolution
for fixed accuracy. A [bounded loop](Polylog/FillUnary.lean) also
evaluates both ceiling logarithms by testing an integer inequality
at consecutive exponents, starting at zero.

[GraphTrial](Polylog/GraphTrial.lean) handles later root LP calls
given their binary trial ticks and a flat list of retained clauses.
[GraphClauses](Polylog/GraphClauses.lean) builds the constraints for the
metric blocks and their links, and [GraphRoot](Polylog/GraphRoot.lean)
adds the costs and hard separations.

[GridSolver](Polylog/GridSolver.lean) constructs the optimization and
output queries from a list of affine constraints, named coordinates
and the unary resolution. Names may repeat. The [tag proof](Polylog/GridTags.lean)
lets the machine use an active coordinate's name as the identifier
of its slack variable. It avoids finding the index of the first
occurrence. Only the price needs deduplication. The extension to
unused variable names is a mathematical witness. No machine needs to
compute that extension.

The first answer solves a relaxation. The rest of the proof combines
the traversal, joint histories, budget search and extraction.

## Preparing the joint coordinates

[IndexKey](Polylog/IndexKey.lean) pairs identifiers with their binary
positions. The first matching pair gives exactly the index in the
query list. [SlotAddress](Polylog/SlotAddress.lean) evaluates the
block address by integer comparison, multiplication and addition.
[SlotMove](Polylog/SlotMove.lean) changes all term addresses for a
component. [JointOrder](Polylog/JointOrder.lean) generates the actual
projection order even if a query identifier repeats.

## Joint optimization and repair

[JointProgram](Polylog/JointProgram.lean) constructs the LP from
the graph, budget, current domain, old domain and metric, two rational
parameters and a list of query identifiers, sets and retained clauses.
[JointSolver](Polylog/JointSolver.lean) computes the active coordinates
in order. A query may occur more than once. Its block is always the
first occurrence.

The stored answer has a different order. It includes all four vertex
indices, even outside the current domain. The [point](Polylog/JointPoint.lean)
needs a query membership test alone. The [slack](Polylog/JointSpare.lean)
uses membership in the coordinate list. Absent coordinates refer to
the slot just past that list. [JointObserve](Polylog/JointObserve.lean)
obtains both arrays from one primal, with failure distinct from two
empty arrays. [JointHistorySpec](Polylog/JointHistorySpec.lean) also
proves the decision guarantee for legal retained systems and an
exhaustive order.

A flat network of size $s$ has $2s+1$ clauses. [FlatJoin](Polylog/FlatJoin.lean)
drops the low binary digit of the length to recover $s$, then adds
one to obtain the first free address. Every address in an attached
subtree increases by that same amount. [FlatHead](Polylog/FlatHead.lean)
proves that changing the head domain preserves a common suffix.
[FlatClock](Polylog/FlatClock.lean) gives a cubic bound on the space
used by the reverse fold over query records. [FlatAttempt](Polylog/FlatAttempt.lean)
returns the updated parent on failure and the original parent on success.

[JointSeriesSpec](Polylog/JointSeriesSpec.lean) makes one pass over
the supplied history, retaining the graph and old matrix as common
inputs. Its result is exactly the batch used by the semantic algorithm.
[JointShared](Polylog/JointShared.lean) then computes the shared matrix
by maximizing the scaled observations together with zero, even when
the query family is empty.

## Finding the start of an epoch

[EpochWord](Polylog/EpochWord.lean) accepts the price and the ordered
domain for each observation along with three scalar parameters. The
machine computes the rational allowance once and converts each stamp
to a binary natural. [EpochRecent](Polylog/EpochRecent.lean) locates
the first occurrence of the last stamp. This works even if the list
is a singleton or the stamp sequence is nonmonotone.

[BufferStart](Polylog/BufferStart.lean) reads a supplier tape directly.
A bounded fold recovers the ordered domain from the vertex mask. The
joint optimizer needs a different clock. [TrackClock](Polylog/TrackClock.lean)
sums only the slack entries indexed by the current domain on both sides
and an active anchor pair in the middle. Since anchor pairs already
occur once, no second deduplication pass is needed. Failure gives clock
zero and keeps its position in the sequence.

[TrackRun](Polylog/TrackRun.lean) solves each supplied observation once.
The machine computes the cutoff from these answers and keeps both lists
from the cutoff onward. [TrackQuota](Polylog/TrackQuota.lean) replaces
two rounds of integer rounding by adding fifteen, dropping four low
bits and enforcing a minimum of one.

## Compacting a history

[CrossingTimes](Polylog/CrossingTimes.lean) proves that a jump occurs
exactly when at least one row first crosses its threshold. The machine
looks for the first strict crossing once per row. Filtering the time
indices against those hits gives sorted, distinct jumps even if several
rows cross together. [MovementRun](Polylog/MovementRun.lean) samples the
path at those indices and both endpoints, preserving repeated endpoints.
[MovementCompact](Polylog/MovementCompact.lean) specializes the result
to joint tables. [MovementFlags](Polylog/MovementFlags.lean) uses the
same hits to answer every prefix query.

## Running a reached level

[LevelReached](Polylog/LevelReached.lean) composes trimming, endpoint
projection and path compaction for every reached live level. Given
the actual history, one fixed machine returns the saved record. The
reachability proof supplies the path hypotheses. A failed last solver
answer suppresses the compact body and retains the data for repair.
[LevelCopy](Polylog/LevelCopy.lean) bounds the encoded compact path
by three times the raw path size, including a one-point history.

## Reading the journal

[EventStore](Polylog/EventStore.lean) removes the head clause of each
saved tree. The domain at read time supplies that clause. An absent key
and the empty tree both have an empty suffix. For a history of $n+1$
observations, [EventRead](Polylog/EventRead.lean) skips exactly $n-i$
newest entries to read observation $i$, with truncated subtraction.
[EventRank](Polylog/EventRank.lean) labels the duplicate-free list of
queries by position using
[Lean's List.Nodup.idxOf_getElem](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Nat/Pairwise.html#List.Nodup.idxOf_getElem).
No per-query rank search is needed.

[EventReached](Polylog/EventReached.lean) gets the historical read
equations from the actual visit. [EventDepth](Polylog/EventDepth.lean)
bounds route depth by four times the level parameter and bounds each
digit by the binary length of its largest legal value. [EventLimit](Polylog/EventLimit.lean)
also counts overwritten records, using the existing stored-tree bound.

## Reading the supplier tape

[SupplyView](Polylog/SupplyView.lean) computes the outer epoch number
from the original endpoints and the cut from the observation stream.
The initial stamp uses cardinality zero, even for a nonempty first
domain. The first retained row supplies the frozen metric. The baseline
and current domain can differ. [SupplyBuild](Polylog/SupplyBuild.lean)
derives both rational scales and reconstructs the journal input.
[SupplyRun](Polylog/SupplyRun.lean) proves a uniform polynomial-time
machine for the reached level given the graph, scalar fields, address,
tape, journal and fixed templates.

## Constructing the centers

[ProbeScene](Polylog/ProbeScene.lean) finds the centers directly from
the first domain and metric. It scans the sorted vertices once, testing
the ball size and asking whether any previously chosen vertex conflicts
with the candidate. Both endpoints lie in the initial domain, so padding
the metric is unnecessary. The reverse accumulator is a subsequence
of the input after reversal. This gives canonical order without a sort.
The linear accumulator bound holds at every prefix of the scan.

## Generating the query templates

[QueryRun](Polylog/QueryRun.lean) attaches the ball of each center
once. It scans the ordered square, checking the population of just the
first center and the separation of the two balls. Equality passes both
thresholds. Two successive rational averages handle even empty sets.
The centers are already in canonical order, so filtering the product
gives exactly the query order expected by the journal. This removes
both dependent query identifiers and the duplicate removal pass.

For each positive parameter, `QueryBits.uniform_queries` produces one
machine before quantifying over graphs, histories and visits. Its input
still contains the graph, rational budget, route, level, scalar settings,
one captured tape and the journal. The equality requires a full vertex
enumeration, a valid history and a reached active level.

## Constructing the old child

[FeeChild](Polylog/FeeChild.lean) reads the initial shared metric
before compacting the joint history. Each domain comes from filtering
the current vertex set for arrivals, prior movement, initial excess
charges or joint movement. Overlapping causes do not duplicate a row.
The supplier and joint times differ by the exact offset.

[OldRun](Polylog/OldRun.lean) takes the same inputs as the query
machine and returns the old child's captured tape. It keeps a suffix,
replaces only the membership masks and preserves the remaining fields.
Each membership mask has one bit per vertex. Thus `OldBits.child_size`
bounds the child's length by the parent's length without any growth
at deeper levels. This uses the earlier paired induction from
[AstraDeviceSprigNode](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/CorrelationClustering/AstraDeviceSprigNode.lean)
via `TrackBits.zip_same`.

## Constructing a window child

[WindowRun](Polylog/WindowRun.lean) takes a pair and its fixed
padding as an additional input. A window's coordinate order is a
subsequence of the full joint order. Projecting one row cannot
increase its encoded length. For every time step, combine the old
mask and the padding before reading the metric. The clock comes from
the saved joint observations. The error is that of the full joint
stream and is computed from the grid and the original dimensions.
[SizeRun](Polylog/SizeRun.lean) bounds the query, tag and both
candidate child buffers by the same graph parameters and current
journal length. It uses a unit-fraction bound on the radius and the
existing bound on every saved observation.

[StripRun](Polylog/StripRun.lean) builds the ordered list of light
padding sets. Multiply the membership inequalities by 48 times the
positive slot count. This gives two rational comparisons with no
division by the strip width. Both endpoints are included. Empty sets
and repeated sets keep their places in the list. [PadsRun](Polylog/PadsRun.lean)
selects the opponent by its local index and the padding by its rank
among light strips. [IssueRun](Polylog/IssueRun.lean) proves that
the query pair order gives the correct sequence of ticket blocks.

## From a ticket to the child buffer

[SlotsRun](Polylog/SlotsRun.lean) bounds the unary slot list by a
quadratic polynomial. [OppRun](Polylog/OppRun.lean) filters the
ordered query pairs to recover a local opponent index.
[EmitRun](Polylog/EmitRun.lean) emits tickets in the required order.
For every fixed positive parameter, [BindRun](Polylog/BindRun.lean)
constructs one polynomial machine accepting the parent query and a
ticket. It computes the old or window child buffer, including the
tag lookup in the window case. Correctness requires a valid child
edge from a reached parent, a good journal and a graph covering its
finite vertex type. The next step supplies the scalar fields.

## From a visit to a page

A visit stores the graph, rational budget, route, radius, saved tape
and journal. [RouteRun](Polylog/RouteRun.lean) folds over route digits
in chronological order to recover a frame. The binary frame length
is at most 9L+2 throughout. [ActiveRun](Polylog/ActiveRun.lean)
enumerates the active levels. Its bounded exponentiation uses one
extra step for the quota at the successor of the final level.

[PageRun](Polylog/PageRun.lean) relates a successful page to its
query templates. [VisitRun](Polylog/VisitRun.lean) reconstructs the
query at a given active level. The page machine concatenates the
ticket blocks in that order. On any reached visit with a good
journal and a successful page, the resulting list agrees with the
reference page. The child tape machine now needs only a visit word
and an issued ticket for a legal child edge.

[FirstRun](Polylog/FirstRun.lean) scans level results for failure.
[TinyRun](Polylog/TinyRun.lean) tests strict smallness before a
recursive call. Equality at the threshold requires continuing.
[DigitRun](Polylog/DigitRun.lean) reconstructs the route digit using
the successful row and, for windows, the original pair index.
[NextRun](Polylog/NextRun.lean) changes just the route, radius and
tape. Its machine works for both kinds of legal child and depends
only on the positive parameter b.

[StackRun](Polylog/StackRun.lean) preserves every step by encoding a
skipped call as an empty word inside the list. [TaskRun](Polylog/TaskRun.lean)
computes all the jobs and [HandleRun](Polylog/HandleRun.lean) chooses
between these and a failure location. [ExtentRun](Polylog/ExtentRun.lean)
bounds the pending words after i steps using the number of calls
minus i. This includes failed sweeps. [SweepRun](Polylog/SweepRun.lean)
bounds the first failure word by the output polynomial of one step
on a live stack. Subsequent steps preserve the failure. Two unary
bounds suffice to run the sweep and return its exact result.

[SplitRun](Polylog/SplitRun.lean) splits the root answer into a
point and a clock, using zeros when an answer is absent.
[SeedRun](Polylog/SeedRun.lean) reconstructs the root buffer at all
time indices and retains the final feasibility bit.
[BeginRun](Polylog/BeginRun.lean) uses that bit to initialize the
stack. A missing root answer returns the empty word. A small root
produces a stack with one empty entry.

[RoomRun](Polylog/RoomRun.lean) uses one polynomial in the graph
word length for the sweep duration, stack size, retry count and
journal size. [PassRun](Polylog/PassRun.lean) computes the two unary
bounds internally. The machine returns an empty word for an absent
root answer, a success bit on completion or a failure location.
[OwnerRun](Polylog/OwnerRun.lean) drops leading old edges from
the route to recover the supplier. [PatchRun](Polylog/PatchRun.lean)
uses the last joint input and the supplier to compute the new
journal on a tracked visit at an active level.

## Budget search

[RetryRun](Polylog/RetryRun.lean) makes each failure into a journal
update. [HaltRun](Polylog/HaltRun.lean) returns the last input whose
step produces the reference package. It keeps only the graph, budget
and journal. The polynomial counter bounds every intermediate journal
as well as the number of retries.

[VerdictRun](Polylog/VerdictRun.lean) reads just the acceptance bit
of a completed trial. [BisectRun](Polylog/BisectRun.lean) keeps two
budget endpoints and iterates for the bit length of the initial
upper endpoint. This agrees with the reference search even for
nonmonotone tests. A rejected upper endpoint yields no choice.
A chosen budget can be run once more to recover its final journal.

## Simplifying successful extraction

[BareExtract](Polylog/BareExtract.lean) proves that a rational score
matrix is unnecessary while computing the labels. Only the two natural
counters per vertex influence scheduling. The equality holds for all
blueprints and starting states. It preserves answers outside the
current domain as well.

Two additional identities support the machine implementation. Batch
answers can be stored newest first and folded in that order. This
returns the first answer even if an index occurs twice. During the
remaining-set loop each vertex remembers its first hit. A counter
supplies the label for a vertex missed by every round. These identities
are independent of the bit-cost analysis.

## Replaying a successful call

[VolumeRun](Polylog/VolumeRun.lean) bounds the sum of the sizes
of the visited vertex sets by $8n^2(2n+1)$ for a successful trace
on a nonempty graph. [RecoverRun](Polylog/RecoverRun.lean) allows
twice this many transitions plus one for the reply protocol.
This counts requests and returns. The implementation below gives
polynomial bit costs for their individual transitions.

[WidthRun](Polylog/WidthRun.lean) bounds the sizes of legal jobs
and answers by a polynomial in the input length for each fixed
parameter $b>0$. [StackBudgetRun](Polylog/StackBudgetRun.lean)
bounds the length of the whole stack at every reachable prefix.
Together these bounds let [LaunchRun](Polylog/LaunchRun.lean)
run a local interpreter for a known number of transitions. The
interpreter must answer correctly on every legal history, including
one with only some of the requested answers available.

[AssemblyRun](Polylog/AssemblyRun.lean) separates the old child
requests from the rounds on the remaining vertices.
[PriorRun](Polylog/PriorRun.lean) obtains the old labels once.
[ReplyTableRun](Polylog/ReplyTableRun.lean) looks up each vector
by its key and recovers the last ledger. [FillRun](Polylog/FillRun.lean)
handles the adaptive rounds. When no triple is selected,
[SwitchRun](Polylog/SwitchRun.lean) returns the all-true side
and leaves the ledger unchanged.

## The selected window split

The premise `TurnReady` covers a selected level, pivot and anchor.
The machine receives the original input set $U$, the previous
answers, the current set $Z$, the current ledger and a tape of
replies. It must either ask for the next child or return the side
and updated ledger. Its correctness statement allows $Z$ to be any
nonempty subset of the graph satisfying the selection and ledger
hypotheses. In particular it cannot assume $Z\subseteq U$.

Three distinctions matter for the implementation.

* The old child used $U\cap E$, where $E$ is the level's exception
  set. Membership in $E$ determines whether to test an old
  representative, even for a query outside $U$.
* [Scheduled](Polylog/Scheduled.lean) sets forced-inside coordinates
  to zero for accounting. Only free vertices enter window children.
  A point must pass every strict upper bound before any child can
  contain it. Each child then tests its own closed lower bound.
* [ThroughRun](Polylog/ThroughRun.lean) shows that the midpoint
  test needs a cached representative only on the corresponding
  child. Outside $Z$ it uses the point itself. A reply is required
  to give the correct side on every vertex.

[CompassRun](Polylog/CompassRun.lean) recovers the pivot.
[CabinetRun](Polylog/CabinetRun.lean) fetches the requested rows.
[RankingRun](Polylog/RankingRun.lean) factors the score of a partial
choice into a product of sums. This allows a scan of single-coordinate
choices without enumerating all joint completions. [PickedRun](Polylog/PickedRun.lean)
combines the resulting windows, child requests, counter updates and
reply decoding. [EngineRun](Polylog/EngineRun.lean) supplies the
exact order of the opponents and requests, then proves `uniform_turn`.

## One program for all inputs

[uniform_with_turn](Polylog/SwitchRun.lean) now returns exactly the
encoded labels of the reference solver. [FinishRun](Polylog/FinishRun.lean)
includes the empty graph. [FocusRun](Polylog/FocusRun.lean) transfers
the result to the listed vertices of any linearly ordered type.
[DecodedRun](Polylog/DecodedRun.lean) reads each label by the same rank
used at input. A leading bit distinguishes success with no labels from
failure.

[GuaranteeRun](Polylog/GuaranteeRun.lean) obtains a fixed polynomial
clock on the input word. [BitCostRun](Polylog/BitCostRun.lean) proves
that a graph with n vertices and maximum rational field size q has
word length plus one at most 64(n+q+1)³. The same polynomial therefore
has a bound of the form C(n+q+1)ᵈ. The proof allows C and d to depend
on the fixed accuracy parameter.

[GeneralRun](Polylog/GeneralRun.lean) states the guarantee using Mathlib's
[TM2OutputsInTime](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/Computable.html#Turing.TM2OutputsInTime).
[BinaryAlgorithm](Polylog/BinaryAlgorithm.lean) additionally exposes
the underlying [Program](Polylog/TapeProgram.lean). Its code uses Bool
for every stack alphabet, including all work stacks. The same time
polynomial bounds all words, including malformed ones. The statement
places no correctness requirement on malformed words.

The proof uses the earlier Astra upper bound and the original OpenAI
sources listed in [the source notes](REFERENCE.md). In particular
[the earlier PWord](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PWord.lean)
supplies the arithmetic composition pattern.
