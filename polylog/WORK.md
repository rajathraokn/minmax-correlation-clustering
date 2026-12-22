# Counting preparation work

The count below combines checked inequalities with the executable traversal.
[Work](Polylog/Work.lean) gives the finite tree induction and child
decrease, [Stamp](Polylog/Stamp.lean) counts epochs, and
[Advance](Polylog/Advance.lean) proves local progress after a failed
search. [Route](Polylog/Route.lean) establishes global multiplicities from
bounds at each address insertion. [Uniform](Polylog/Uniform.lean)
checks these rules for the reference sweep. [Executable](Polylog/Executable.lean)
proves that the log-based computation agrees with it.

## Clock and grid

Use the active root distances or all active query distances. The
shared matrix is recomputed by entrywise maximum and does not enter
the objective. For a grid with $m$ intervals, set $\eta=4d/m^2$ where
$d\le n^4$ bounds the number of active coordinates for $n\ge1$.
At observation $i$, let $c_i$ be twice the optimum LP grid value.
For $i\le j$ with earlier coordinate set $S_i$, the later solution
restricts to an earlier feasible one. Thus

$$c_i\le c_j,\qquad
\|x_j-x_i\|_{S_i}^2\le c_j-c_i+\eta.$$

[Value](Polylog/Value.lean) proves this directly by midpoint comparison.
[Feed](Polylog/Feed.lean) carries the inequality to child domains even
when parent observations are skipped. Only root and joint searches
need to optimize.

For an epoch at scale $z$, use $\Delta=b^2z^2/(10^{10} L^2)$.
Put $Z=4 C^{J+1}/w$, so every scale has $zZ\ge1$.
Let $U=10^5 L Z$. We have $\Delta\ge b^2/U^2\ge 1/U^2$.
Use the same integer $m=2U\cdot 2^L(n^4+1)$ in every search.
Then $2^L\eta=4d\,2^L/m^2\le 1/U^2$. [Precision](Polylog/Precision.lean) checks the grid and stamp bounds given
the scale inequality. The grid size is polynomial
since $2^L<4n$ for $n>0$ and $C^J$ and $1/w$ are polynomial in $L$.
The rule is defined even for zero active coordinates.

The epoch stamp is $\lfloor c/\Delta+100|Y|/b\rfloor$.
On a record with capacity $k$ and clock span $T$, fewer than
$2+100k/b+T/\Delta$ stamps occur. Equal endpoint stamps guarantee
both the growth and motion bounds for every intermediate observation.
A root record sees span at most $2M^2$. A window record of reference
size $s$ lives in a single joint epoch, so sees span below
$\Delta\le s^2$, even if created late. Old descendants inherit this
bound. Hence $T\le 2M^2$ for every record with reference size $M$.

## Local multiplicities

For a fixed level use $Q=HM/s\ge H\ge 2$ and
$K=HM/Q^\nu$. Use real $K$ in this estimate, including $0<K<1$.
For the executable capacity scan the latter is represented by zero.
Positive integer counts $h,b$ then all equal one.

Set $X=Q^{\nu+150}$. All local bounds can use this same number.

* Since $L\le Q$ and $2^J\le 4L\le Q^3$, we get $C^J\le Q^{72}$,
  $w^{-1}=4800LR\le Q^{17}$, and $P\le Q^{17}$.
  Hence $U=10^5 L\cdot 4C^{J+1}/w\le Q^{133}\le X$.
* Since $b\ge K/16$, we have $M/b\le 16 Q^\nu\le X$.
  For the formal bound, directly use at most $X$ anchors since the disjoint balls each contain at least $b$ points and $k\le M\le bX$.
* An old clock has span at most $2M^2$. A joint clock has span
  at most $2X^2 k^2$ from the query coordinates. Use $2X^2M^2$
  for both. Then $T/\Delta\le 2X^2(M/b)^2 U^2\le 2X^6$.
  This bounds **either** epoch count by $2+100X+2X^6\le X^8$.
* One joint search per old epoch and $1+PX^2\le X^4$ children per
  joint epoch give a total of $X^{20}=Q^c$ children for that level,
  where $c=20(\nu+150)$. This includes all discarded descendants
  immediately below that parent. Skip zero-capacity and empty jobs.

## Fixed address fields

Measure a clock $c$ with birth value $c_0$ by subtracting
$\lfloor c_0/\Delta\rfloor$ from its stamp. Old records use their
actual birth clock. A joint clock starts at zero for this calculation.
Only the within-record span matters, so both results lie in $[0,X^8)$
by [Indexing](Polylog/Indexing.lean). The translated stamp still strictly
increases when an old observation is forced out of its epoch.

A child extends a reversed list by one tuple with four fields.
They are the level, the two translated stamps, and a branch number
below $1+PX^2$. This gives the cardinality bound by a direct injection
at each level, even on a prefix that contains stale records. The query
number comes from the fixed pair order at the start of the old epoch.
[Measure](Polylog/Measure.lean) checks its bound, the joint clock
range and the scale lower bounds used by the grid.

## Global work

For the direct count, give each partition address weight
$D^{c+2}$, where $D=kM$. Both child types satisfy $QD'\le D$.
At one level the child weights sum to at most
$Q^c(D/Q)^{c+2}=D^{c+2}/Q^2$. At most $H$ levels and $Q\ge H$
give a total of at most $D^{c+2}/H\le D^{c+2}/2$ over all immediate
children. Sum over the entire finite cache, including old entries.
Every non-root address appears exactly once as a child. Thus the
total weight is at most twice the root weight, and each actual record
has weight at least one. This argument only needs parent pointers
and a bound on each group. It avoids building a separate tree or
enumerating all possible paths.

[Cache](Polylog/Cache.lean) proves this direct count, and
[Multiplicity](Polylog/Multiplicity.lean) proves the numerical epoch
bounds given the estimates on the parameters.
The older [tree proof](Polylog/Work.lean) gives $2D_{\rm root}^{c+3}$
for up to $H^2$ groups. Both bounds suffice. The local insertion rules in [Journal](Polylog/Journal.lean) imply the direct count with the more economical exponent.

## Whole sweeps instead of suspended retries

Use append-only histories keyed by the address in
[the short algorithm](ALGORITHM.md). A sweep starts at the root and
visits every required address once in fixed order until its first
failure. Transfer the failed packet and start a fresh sweep. The
supplier may be several levels above the failed joint search.
In that case all intervening old children observe the same supplying
metric on subdomains. The new constraint must be kept in the supplier
even if an intervening record disappears.

At any later visit with the same partition address and level, the
old stamp must have advanced. Indeed a feasible supplying solution
still carries the packet, so the endpoint movement bound at an unchanged
stamp would solve the failed joint system. See
[Table.advance](Polylog/Advance.lean). If a supplier changes, the
address already differs. If two visits are separated by an interrupted
sweep, only the observed subsequence enters this reasoning.

Consequently each failed sweep owns a distinct triple of partition
address, level and old stamp. Write $W=2^{2L}$. At any live level $Q\le W$. Every
translated stamp is therefore smaller than
$T=(W^{\nu+150})^8$. The total fuel, counting the last sweep, is
$2D_{\rm root}^{c+2}HT+1$. Since $D_{\rm root}\le W$, $H\le W$
and $W\le16n^2$ for $n>0$, this is at most

$$(16n^2)^{28(\nu+150)+5}.$$

[Fuel](Polylog/Fuel.lean) proves this numerical bound. It counts
sweeps and does not bound the cost of each optimization or of a full
traversal.
One final sweep either rejects the budget or supplies all instructions.
[Address](Polylog/Address.lean) implements a bounded loop around a
single pass and proves it never runs out of fuel under the stated
cache and progress conditions. [Pass](Polylog/Pass.lean) uses it to
derive the budget oracle given valid individual passes.
[Semantic](Polylog/Semantic.lean) proves lookup completeness on generated
histories. [LogDriver](Polylog/LogDriver.lean) uses it to justify every
read and update in the executable loop.

A block owns its local variables. On transfer the enclosing system
adds one absolute mass per query. It keeps existing descendant
variables and their constraints once. Earlier witnesses are never
substituted into a later linear form. Each new comparison uses only
the input weights, the guessed budget, the integer parameters,
the anchor lists, the near-pair mask, and coefficients from the fixed
grid. Earlier optimum points never become LP coefficients. The
[forest proof](EVENTS.md) makes the node count precise. The
[LP solver](REFERENCE.md) computes the exact optimum. The
[machine proof](MACHINE.md) covers the bit cost of preparing and
solving the LP.

## All budget calls

[Trials](Polylog/Trials.lean) records each actual budget test once.
Its output agrees with [solve](Polylog/Executable.lean) even if the
upper endpoint is rejected. All indices are at most the initial upper
endpoint. If the weight height is $k$, put
$e=n+k+2n^2k+1$ as in [BudgetBits](Polylog/BudgetBits.lean).
The upper index is at most $2^e$. Including the initial test, the
search uses at most $e+2$ tests. The total pass allowance is at most

$$(e+2)(16n^2)^{28(2^b+150)+5}.$$

An empty graph makes no calls. This bound counts fuel for the
outer loop. It does not charge the work within one pass.
