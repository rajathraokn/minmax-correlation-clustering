# The upper bound in one pass through the argument

The [proof map](README.md) connects this simplified argument with
the [formal theorem](Polylog/BinaryAlgorithm.lean).
[Technical details](SIMPLIFICATIONS.md) give the LP and accounting proofs.

The graph has nonnegative positive and negative weights on pairs.
A vertex pays for its positive edges going outside its cluster and its
negative edges staying inside. We minimize the largest payment. Missing
edges have weight zero. Hard pairs must be separated.

## 1. Try a budget

Use the product $D$ of the denominators of both weights on every
ordered pair. All vertex loads are multiples of $1/D$. Use the maximum
over vertices of the sum of both weights in that row as the upper
endpoint. This bounds every clustering, including graphs with nonzero
diagonal entries. The empty graph has upper endpoint zero. Try a budget $B$ by solving a pseudometric LP in the unit
box. Enforce distance one on every hard pair and
$\sum_v[w^+_{uv}d_{uv}+w^-_{uv}(1-d_{uv})]\le B$ for each vertex $u$.
Later constraints preserve every feasible integral clustering. Thus
rejection implies $\mathrm{OPT}>B$. Bisection only needs this implication.
Keep the clustering at the current successful upper endpoint.

Use two stages for a trial. Prepare all instructions on growing domains,
retrying when an auxiliary search fails. Once preparation succeeds,
freeze the metrics and use the instructions to extract a partition.
A record has a current domain $Y$ of size at most $k$, reference size
$M\ge k$, metric $d$ with positive loads at most $B$, and target diameter
$\tau$. Its instructions must work on every requested subset of $Y$.
At the root, $k=M$ is the next power of two above or equal to $n$ and
$\tau=1/2$.

## 2. Choose scales without nested floor logarithms

Use base-two logs. For $\xi>0$, fix $\nu=2^c$ with $c\xi\ge32$.
Set $L=\lceil\log(2n)\rceil$, $J=\lceil\log_\nu(2L)\rceil$,
$R=2^J$. Since $2L\le 2^L$, we have $J\le L$.
For implementation use $H=2^{\lceil\log_2(L+1)\rceil}$, which
lies between $L+1$ and $2L$. Take $C=2^{24}$, $\theta=2^{-16}$, $P=400LR$ and $w=1/(12P)$.

Write $HM/k=2^a$. At level $j$ use exactly one capacity and one
radius given by

$s_j=HM/2^{a\nu^j},\qquad r_j=\tau/C^j.$

Stop storing levels when $s_j<1$. Write $K=s_{j+1}$ and store a value
below one as zero. A nonempty transition to an old child of size $K$
multiplies $a$ by $\nu^{j+1}$. Always $1\le a\le\log(HM)\le2L$.
Thus the sum of $j+1$ across consecutive old transitions, plus the
last chosen level, is at most $J$. A new window restarts this count.

**Integer implementation.** Write $H=2^h$. Each record stores
$(U,a,m)$, with $HM=2^U$, $k=2^{U-a}$ and $m$ the remaining depth.
Start at $(h+L-1,h,J)$ for $n>0$. Keep
$h\le a\le U\le2L$ and $U\le a\nu^m$. At level $j$ put $x=a\nu^j$.
The level is live when $x\le U$ and $s=2^{U-x}$. An old child has
$(U,\nu x,m-j-1)$. A nonempty window child has $(h+U-x,2h,J)$.
The tests for nonempty children imply that these exponents are valid.
In particular $U\le a\nu^m$ forces the next capacity to be zero at
the last level. [Frame](Polylog/Frame.lean) checks both transitions.

**Why one capacity per radius suffices.** In a nonempty remainder
$Z$, level zero is always a candidate. At a positive level $j$ require
a vertex $x\in Z$ whose $r_j$-ball in $Y$ has at most $s_j/8$ points.
Choose the largest candidate level just for the proof. Every vertex
in $Z$ now has at least $h=\max(1,\lceil K/8\rceil)$ neighbors at radius
$r_{j+1}$. Otherwise the violating vertex would witness candidacy of
level $j+1$. When $K=0$, every ball contains its center.

It follows that the pivot and anchor in §3 exist. The executable
selector simply takes the first admissible triple of level, vertex
and anchor in a fixed order. Its tests are density throughout $Z$,
proximity of the vertex to the anchor and registration of the anchor.
It never needs a minimum ball, a search over two scales or a tie rule
for assignments. See [Diagonal](Polylog/Diagonal.lean) and
[Picker](Polylog/Picker.lean).

## 3. Prepare one level

Write $r=r_j$, $\rho=r/C$, $E=r/4096$, $b=\lceil h/2\rceil$ and
$N=\lceil k/b\rceil$. When the next capacity is stored as zero, use
$h=b=1$. The same $b$ serves as anchor threshold and marking scale.
The epoch clock and marked-row estimate are in §4 of the technical
details. For the old metric use scale $\rho$. A vertex is exceptional
if it arrived in the epoch or its row moved.

At the start of the epoch greedily pack centers with disjoint
$3\rho$-balls by keeping eligible centers at pairwise distance above
$6\rho$. Eligibility means at least $b$ neighbors in this ball.
Keep the entire ball as a fixed anchor. Sizes can differ. Every eligible point
has an assigned anchor at mean distance at most $9\rho$. At most $N$
anchors are needed.

At the selected level each point of $Z$ has at least $h$ neighbors
within $\rho$. A stable point, or a stable neighbor within $\rho$, had
at least $b$ points within $3\rho$ originally. This follows by removing
at most $b/100$ arrivals and at most $b/10^4$ entries changed by more
than $\rho$, using integer counts. An exceptional point may borrow a
stable neighbor's assignment. The current assigned mean is at most
$11\rho$.

Register a possible pivot anchor $A$ when its old mean ball $I_A$ of
radius $r/2$ has size at most $s_j$.
For a sparse witness at the largest candidate level, its assigned
anchor qualifies. The stable part of $I_A$ lies in its current
$r$-ball. At level zero the entire domain already fits. For any selected pivot the $r/4$-ball inside $Z$ lies in $I_A$ up to exceptions. For each registered $A$ use all anchors
$D$ with old cross-mean at least $r/10$. More distant opponents
are harmless since the shared test is independent of the query list.

Solve **one** joint LP for all these queries. Each query has its own
normalized pseudometric, each satisfies its inherited constraints,
and all use one shared near-pair test. The LP needs only entrywise
upper bounds for $128E e_i$ with the shared budget and mask inequalities.
At output recompute $t$ by taking the maximum over these scaled query
distances and zero. This is a pseudometric, even for an empty family.
Symmetry and triangle inequalities on the shared slack can be omitted.
On failure move each query's constraint block into the parent LP and
retry. The proof of validity, the reason the epoch must change and
the explicit linear constraints appear in §§1–3 of the technical details.

## 4. Prepare recursive domains

Use joint epochs at scale $w$. Group all query columns for a vertex
into one row. The shared maximum needs no tracking. Mark the row
as soon as its total squared change exceeds $bw^2/10^4$. Each query
of an unmarked row then satisfies the same bound. The witness argument
counts at most $b/100$ moved rows across all queries together.

Use one exceptional set per level. It is the union of
old arrivals, old moved rows, shared expensive rows at the joint
baseline and joint moved rows. Each set has size at most $b/100$.
The union fits in half of $K$ since its size is an integer and
$b=\lceil K/16\rceil$ for $K>0$. If $K<1$ all four sets are empty.
Give the union to a single old child. This child uses the old metric and target $\theta r$.

For a query use the mean to $A$ in its metric as scalar coordinate.
Divide $[1/8,3/8)$ into $P$ windows of width $3w$. At the joint
baseline discard windows whose $w/4$ padding contains more than
$s_j/(4H)$ points of $I_A$. At most $8H$ windows disappear, since every
point belongs to at most two padded windows. Each remaining window
gets a new record of reference size $s_j$, capacity $s_j/H$ and target
$w/4$. Its domain is the padded set plus the same exceptional set.
The padding covers a stable row's change in mean. The exceptional
set fits because $K\le s_j/H$. Domains only grow
during the epoch.

**Preparing by sweeps.** Use twice the minimum grid objective as
clock $c$. For a domain $Y$ the entire epoch identifier is

$$\left\lfloor c/\Delta +100|Y|/b\right\rfloor,
\qquad \Delta=b^2z^2/(10^{10}L^2).$$

Use $z=\rho$ on an old record and $z=w$ for a joint search. The root
optimizes its distances, and the joint search optimizes only the query
distances. Both clocks are nondecreasing. Keep the same baseline whenever
the identifier is unchanged. An old child observes its supplying clock.
A window child observes the joint clock.

**Storing a history.** A marked row stays marked even if it later
returns to its starting value. Update a set of flags by comparing the
current row to the first observation. Save a snapshot if that set
grew, saving just one snapshot for simultaneous changes. Also keep
both endpoints. The restricted clock inequalities still hold since
the retained times are in order. Every flagged row retains its first
witness. A joint table can thus be represented with at most
$2+\lfloor b/100\rfloor$ snapshots, independent of how many searches
occurred in the epoch.

**Checking successful histories.** Growing the domain and adding
retained blocks both shrink feasibility. Every later feasible vector
is feasible at an earlier observation. A successful final solve thus
certifies that the earlier calls all succeed. The earlier optima can
be different. Only adjacent transitions need to preserve the constraints.

Traverse from the root in fixed order. At each level give the joint
search an address consisting of the partition record, level and old
epoch identifier. Extend this address by the joint epoch identifier
and a child index for an old child or a particular query and window.
When storing stamps, subtract the value at the birth clock and domain
size zero. The result is a nonnegative integer. Use zero for the old
branch and $1+qP+w'$ for window number $w'$ of query number $q$.
Use the joint search's zero origin for its own stamps.
Cache baselines, row marks and retained constraints by address.

On a failed joint search, transfer its packet to the search supplying
the metric and restart the entire sweep. No suspended search stack
needs to be resumed. The failure address cannot recur. Returning to
its old epoch would contradict [the progress theorem](Polylog/Advance.lean).
A successful sweep supplies all frozen instructions. Root infeasibility
rejects the budget. The [sweep proof](Polylog/Uniform.lean) derives
the global address count from the local insertion rules.

## 5. Extract and charge

Extract each old child partition once per call. Choose one representative
per piece. Charge the root metric of this call and its shared matrices
once on the call domain, using [the two reserve inequalities](ACCOUNTING.md).
In a round, finish a small-diameter remainder directly or
select the scale and pivot above. Work inside the open $r/4$-ball.
Force an exceptional piece inside if its representative has radius at
most $E/4$, and outside if its representative has radius at least
$r/5-\theta r$. Otherwise leave it free. Every exceptional point is
within $\theta r$ of its representative. A free exception therefore
has radius below $r/5$. A point within $\theta r$ of a forced-out
exception has radius at least $r/5-3\theta r>r/6$.

Choose one available window per pivot query by the deterministic sweep.
For accounting exclude forced-out points and give forced-in points
zero coordinates. Reserve the credit before calling any window child.
An outside suffix in any coordinate keeps a free vertex outside.
Partition the live vertices within each selected window using its new
child. Each such child piece passes when its representative is below
the window midpoint. Coordinates below a window pass automatically.
Peel the points passing all tests, including the forced-inside points.

A stable point within $E/2$ has every pivot coordinate at most $1/16$.
At radii from $r/6$ through $r/4$ its assigned anchor gives a query
with coordinate at least $0.9-1/16$. These follow from the shared test
and the triangle inequality. Hence the pivot is inside and every
inside vertex has radius below $r/5$. The peeled part is final.

At distance below $\theta r$ a crossing has both endpoints in the
ball. A forced endpoint implies that two distinct old pieces were
separated. A free crossing separates two new pieces or has scalar gap
at least $w$, which implies $t_{uv}\ge rw/32$. All old and new
separations are already covered by the accumulated matrix. The two
direct charges are covered by this call's matrices. Symmetry gives
the bound in either direction.

A vertex can use at most $R(L+1)$ units of matrix charges. Each
unit contributes at most $(1+(J+1))B$ to its weighted positive row.
The old transitions give $1/r\le4C^J/w$. A kept negative pair has
root distance below $1/2$ and costs at most twice its root contribution.
Hard pairs cannot be kept. The final bound is a constant times
$L^3 2^{27J}(J+1) B$, at most $2^{98}L^{3+\xi}B$ with these parameters.

To count discarded work, group children by level. Use $kM$
as the common decreasing size for both kinds of transition. Lean now verifies the
[reference traversal and pass bound](Polylog/Uniform.lean). The
[history proof](EVENTS.md) uses the same event log for every level.
The [executable traversal](TRAVERSAL.md) reconstructs each visit from
the log and its address. The [machine proof](MACHINE.md) counts the
work within each pass, including the rational arithmetic and extraction.
