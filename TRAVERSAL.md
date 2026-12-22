# Preparing a budget by a read-only traversal

The [proof map](README.md#proof-map) connects this traversal to the
verified solver.

## Why a failed sweep can discard its successful siblings

During a sweep, read a fixed cache. Each local call is determined by
the request, its address and the cache at the beginning of the sweep.
An old child reads the metric of its parent on a subset. A new child
reads one component of the parent's joint solution. Neither requires
the extracted labels of any sibling. Labels enter only during the later
extraction phase.

When a joint LP fails, return its local level and the path back to the
root. Commit only this path and the failed packet. In particular a
successful sibling visited earlier in the sweep did not change any
retained constraint. Its temporary observations can be discarded. At
the next visit, the old and window feeds may skip those times since
their movement bounds compare any two observations. This reasoning
requires preserving the observations used by the failing branch and
all of its ancestors, including any earlier transfers. It must still be
verified for a concrete cache update policy.

The proof journal stores the route of a failure and every parent of
that route. A parent is a tail of the reversed list. Its inclusion is
proved by induction on the list. An unsuccessful read therefore uses
one journal update. This also separates ephemeral visits from the
persistent history whose size controls the sweep budget.

## One number bounds recursion depth

At a page with capacity $k$ use a ticket for each active old request
below the last level and each admissible anchor, opponent and window.
The ticket contains the numeric position of an opponent in a
duplicate-free list. Child requests are generated on the full domains
before any use of the eventual partition.

For a live level with size $s\le k$, padding $H\ge 2$ and next
capacity $K$, the old child has capacity $K$ with $HK\le s$. The
window child has capacity $\lfloor s/H\rfloor$. The old exceptional
set has size at most $K$ and the window eligibility test requires
$H|Y'|\le s$. Both child types satisfy

$$|Y'|\le k',\qquad 2k'\le k.$$

A caller that is not already a small-diameter leaf has a nonempty
domain, hence $k>0$. Giving the recursion $k$ units of fuel therefore
suffices. Empty subdomains require no recursive read. The separate
product $kM$ is still used to count visits across many passes.

## Retrieving visits

[Steps](Polylog/Steps.lean) proves that each requested nonterminal child
can be reconstructed from its parent. [Picking](Polylog/Picking.lean)
selects one such reconstruction along the given address. The
[event log](EVENTS.md) fixes the supplying forest. [Semantic](Polylog/Semantic.lean)
proves that this selection satisfies every obligation of the state
provider. The proof includes the cases where earlier traversals failed
before reaching this address.

## Executable traversal

An address is a list of tickets with the most recent step first.
[DecodeChild](Polylog/DecodeChild.lean) reads an old level or a tuple
of level, center, opponent rank and window index. The rank determines
the opponent. Eligibility and bounds are propositions. There is only
one child with those fields.

[DecodePath](Polylog/DecodePath.lean) first follows the tail to compute
the parent. Its uniqueness theorem compares the *pair* of a request
and its visit, since the type of the second depends on the first.
The decoder agrees with the reference choice on every valid path.
[WalkAt](Polylog/WalkAt.lean) handles only reached inputs. Each recursive
read gets its reachability proof from the preceding successful page
and membership of the ticket. A finite scan only sees its own tickets,
so behavior on malformed addresses need never be decided.

[LogDriver](Polylog/LogDriver.lean) saves only the replacement forest
and its owner upon failure. The journal and shelf occur in the proof
that a log is valid. For every choice of those two records the projected
reference step agrees with the computed step. Induction on the fuel
then gives equality of the returned packages.
[Executable](Polylog/Executable.lean) transports this equality through
the budget search. For the underlying Lean mechanisms see the
[Lean subtype reference](https://lean-lang.org/doc/reference/latest/Basic-Types/Subtypes/)
and [Mathlib on dependent pairs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Sigma/Basic.html).

The executable path saves histories in finite arrays. The [machine
proof](MACHINE.md) relates the work estimates to a costed implementation.

## Work at one page

[TicketCount](Polylog/TicketCount.lean) proves that a page's ticket list
has no duplicates, even before imposing page validity. At an active
level let $a$ be the number of frozen anchors and $p$ the number of
slots. A center is an anchor, and the opponent list is a deduplicated
subset of the anchors. Thus the page tries at most $1+a^2p$ tickets
at that level, including the old child. This count includes empty
children. It does not account for the per-ticket computation or
reconstruction of supplier histories.

## A bound for an entire sweep

Fix a log and a root answer. Two nontrivial reads with the same route
have the same ticket address. To prove this, remove the first digit
and use induction on the parent. The parent visit is unique. An old
child is determined by its level. For a window, recover the rank and
slot by division and remainder. The rank determines the ordered pair.
Since each opponent occurs just once, the pair recovers both the
center and the opponent index. See [RoutedTickets](Polylog/RoutedTickets.lean)
and Mathlib’s [lookup uniqueness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/List/Nodup.html#List.Nodup.get_inj_iff).

[ReachCount](Polylog/ReachCount.lean) registers any finite set of these
routes in a proof journal, completing missing ancestor paths. The
existing [cache estimate](WORK.md) bounds their number by
$R=2D_{\rm root}^{c+2}$. The algorithm need never enumerate this set.

[SweepReads](Polylog/SweepReads.lean) counts every read that would be
attempted if a failed child did not prevent later siblings from running.
The list has no duplicates. Each branch extends its parent's address,
and different first tickets give disjoint sets of extensions. No read
is needed for a small request or a depth-zero leaf.

[SweepEdges](Polylog/SweepEdges.lean) includes the leaves. With $H$
levels, $P$ slots and $n$ elements of the vertex type, the full
expansion has at most $1+R H(1+n^2P)$ recursive calls. This estimate
covers the traversal tree of the mathematical reader. [VisitRun](Polylog/VisitRun.lean)
and [PageRun](Polylog/PageRun.lean) treat reconstruction and evaluation.

## Why a finite array suffices

Let $N$ be the final time in a tape. The key invariant is
$f(i)=f(\min(i,N))$ for every natural $i$. It holds for a log by
truncated subtraction. A suffix ending at $N$ inherits it with its own
shorter horizon. The nontrivial case is the set of vertices marked
at *some* earlier observation. A witness beyond the horizon can be
moved to the final observation without changing the inequality.
[The proof](Polylog/TailConstant.lean) works in both the outer and
inner histories, with their own horizons. [TailSamples](Polylog/TailSamples.lean)
and [TailTrack](Polylog/TailTrack.lean) propagate the invariant to
every reached visit. This also covers infeasible raw LPs. Repeating
the inputs repeats the decision, including a failed decision.

A [snapshot](Polylog/SavedVisit.lean) stores a route, domain,
request parameters and [a finite tape](Polylog/SavedTape.lean).
The last row supplies the current metric and set. The shared log
supplies the forests. Each step on the [path](Polylog/SavedPath.lean)
replaces the parent's snapshot. The restored visit equals the original
dependent pair, so existing proofs that compare whole functions still
apply. There is no recursive fallback on out-of-range indices.

At a level, [a single batch](Polylog/BatchLevel.lean) tabulates the
untrimmed answers. These supply the offset, the decision and the
trimmed history. [Descent](Polylog/BatchChild.lean) needs only the
level named by the ticket. [Page preparation](Polylog/BatchPage.lean)
scans the active levels in order and reports the same first failure.

Write $n$ for the size of the vertex type, $l$ for the log length and
$d$ for the number of tickets on the path. Each snapshot tape stores
at most $(l+1)(n^2+n+1)$ entries counting domain memberships, point
coordinates and clocks. Each joint batch stores at most $2(l+1)n^4$
rational coordinates counting both primal values and slacks. The
[path log](Polylog/PathSlots.lean) and a full page scan use an allowance
of $(d+1+H)(l+1)$ LP answer positions. [SweepSlots](Polylog/SweepSlots.lean)
sums these allowances over all read sites in a sweep. A position is a
place in a batch. The [implementation](MACHINE.md) accounts separately
for evaluation and lookup.

The sorted-coordinate lookup adapts the earlier local
[AstraLabelWords](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/CorrelationClustering/AstraLabelWords.lean)
and AstraMemoGrid
arguments. The library facts are Lean's
[tabulated array access](https://leanprover-community.github.io/mathlib4_docs/Init/Data/Array/Lemmas.html#Array.getElem_ofFn)
and [list index lookup](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Find.html#List.getElem_idxOf)
and Mathlib's [finite set sorting](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Sort.html#Finset.mem_sort).

## Why deeper paths do not increase the bit bound

[OutputBits](Polylog/OutputBits.lean) applies the Gram determinant
bounds before imposing any rank condition. A recovered coordinate
is the quotient of two integers. If each integer has magnitude at
most $2^h$, the existing rational division lemma bounds both the
reduced numerator's magnitude and the denominator by $2^{2h}$.
[DecodedBits](Polylog/DecodedBits.lean) uses the fact that a coordinate
is a single memory entry or zero. This argument also bounds all
inactive coordinates and the default vectors of a failed solve.

The coefficient estimates for a joint LP depend on the input,
the level parameters and the forest sizes. They never use the
numerators or denominators of the previous metric. An old child
copies a suffix and a window child projects a new bounded solution.
Thus [TapeBits](Polylog/TapeBits.lean) proves a common bit bound
for every reached tape. For $d$ terms of height $k$, the clock
uses at most the height parameter $1+d(k+1)$, including its factor
of two. The error term is bounded directly from the grid.

[SavedBits](Polylog/SavedBits.lean) applies this to fixed binary
formats for a tape and for an entire batch. Each rational stores a
sign, the binary magnitude, and the denominator. The tape includes a
domain mask per observation. These bounds use Mathlib's
[binary size lemmas](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Size.html#Nat.size_eq_bits_len)
and the pair and field format of the previous
[upper-bound implementation](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PArith.lean).
They count bits in a chosen encoding. They do not establish the cost
of constructing, parsing or traversing it.

## First failure using an address stack

[FrontTrace](Polylog/FrontTrace.lean) replaces a recursive sweep on
retries with a pending list of addresses. Reconstruct the head request
from the root and its tickets. Prepend the children in ticket order or
return the first fault. The remaining call count decreases on each
nonterminal transition. Every pending address stays reachable.
`Front.trace_result` gives exact agreement with the recursive trace.
`Front.trace_prefix` bounds stack length and the sum of address depths
for every prefix.

[StackRun](Polylog/StackRun.lean) and [HandleRun](Polylog/HandleRun.lean)
simulate the semantic reader on reached jobs. The list stores each
visit descriptor with its remaining fuel. A skipped job uses one
empty list entry. [ExtentRun](Polylog/ExtentRun.lean) bounds the
size of all pending entries. [SweepRun](Polylog/SweepRun.lean)
also bounds the failure word and iterates the machine.
[RoomRun](Polylog/RoomRun.lean) prices the sweep against the original
graph word length. [PassRun](Polylog/PassRun.lean) generates the
limits and runs one pass at a budget in range with a good journal.
[HaltRun](Polylog/HaltRun.lean) iterates these passes through all
retries. [BisectRun](Polylog/BisectRun.lean) recovers the budget
choice from acceptance bits. Successful label extraction is the
remaining traversal to implement.
