# A shorter route to the general-graph upper bound

The algorithm gives a deterministic
$O_\xi(\log(2n)^{3+\xi})$ approximation for each fixed $\xi>0$. Positive
and negative edge weights are nonnegative rationals. A hard separation
requires different clusters. The objective is the maximum incident
disagreement weight. See [the proof map](README.md#proof-map) for
the corresponding Lean statements.

## 1. One trial for a whole joint search

Use the dense anchors and old epochs of [the algorithm](ALGORITHM.md). Let $r$ be the
radius, $E=r/4096$, $\rho=r/2^{24}$, and $b\ge1$ the minimum anchor
size and marking scale. Write $q_{uA}(d)$ for the mean distance from
$u$ to the anchor $A$. At the start of the old epoch freeze the mask

$$F=\{(u,v)\in Y^0\times Y^0:d^0_{uv}\le 2E\}.$$

Use a shared array in the unit box with positive loads at most $B$.
The parent witness uses $t=d$. For each query $i=(A,D)$ solve for a normalized pseudometric
$e_i$ with the same positive budgets and its previously retained
constraints. Require $q_{AD}(e_i)\ge 9/10$ and
$q_{AA}(e_i)+q_{DD}(e_i)\le 1/100$. Impose

$$128E e_i \le t,\qquad
\sum_{(u,v)\in F}(t_{uv}-3E)_+\le b^2 E/100.$$

The multiplier $128E$ equals $r/32$. The last inequality uses a
nonnegative LP slack per masked pair with one additional lower bound.
It is shared by every query. No ranking, per-query vertex lists, dummy
entries or quantile variables are needed. The mask consists of bits,
so no prior LP optimum is copied as a coefficient.

**Discard the shared array after solving.** Recompute it as

$$t_{uv}=\max(\{0\}\cup\{128E e_i(u,v): i\text{ is a query}\}).$$

This only decreases entries, preserving the budget and trial. Every
scaled metric has zero diagonal, is symmetric, and is bounded on each
side of a triangle by the sum of the two corresponding maxima. The
maximum therefore satisfies the same properties. Either endpoint can
pay for a crossing. [Envelope](Polylog/Envelope.lean) proves this also
for zero queries. [Form](Polylog/Form.lean) proves feasibility equivalence
with the joint search and midpoint closure of the query coordinates.

**At success**, mark a row at the start of the joint epoch if its
masked excess exceeds $bE$. At most $b/100$ rows are marked in total.
For any other row $u$ and any anchor $A$ with $\{u\}\times A\subseteq F$,

$$\sum_{v\in A} t_{uv}\le 3E|A|+bE\le 4E|A|,
\qquad q_{uA}(e_i)\le 1/32.$$

The same estimate holds for every query. Use one joint movement mark per row as in §4. For a stable row the mean then stays below $1/16$.
To see that the mask covers the required pairs, use the baseline diameter
of an anchor, at most $6\rho$. Every entry is at most the anchor mean
plus $6\rho$. In the near case the baseline mean is at most
$E/2+11\rho+\rho/50$ and in the far case the assigned anchor has
baseline mean at most $9\rho$. Both give entries below $2E$.

**Throughout the old epoch**, $t=d$ would pass the shared test. Indeed
$E(d_{uv}-3E)_+\le (d_{uv}-d^0_{uv})^2$ on the mask, and the total squared
motion is at most $b^2 E^2/100$ by the old clock allowance below.
This uses full matrix motion, with no row-stability restriction.

## 2. Two independent pairs suffice for the integral lift

Let $p$ be the fraction of differently labelled pairs in $A\times D$.
Use two independent pairs $(x,y),(x',y')$. If the first labels differ
and the second labels agree, then $x,x'$ or $y,y'$ have different labels.
Thus $p(1-p)\le q_{AA}+q_{DD}=h$. If $S=p-100h>0$, then
$h<1/100$ and $p>99/100$. This proves both distinguished-set bounds
without choosing a largest cluster or resolving ties.

## 3. Keep the failed constraints

In a failed joint search let $K_i(m,X)$ denote the homogeneous
pseudometric and positive budget constraints for query $i$ and all
its already retained subproblems. The distinguished-set inequalities
are written separately. Use the linear form

$$S_i(d)=q_{AD}(d)-100(q_{AA}(d)+q_{DD}(d)).$$

Give the parent search a block of additional variables and constraints
for each query. With parent mass $h$ and matrix $d$, the block is

$$\begin{gathered}
0\le m_i\le h,\quad S_i(d)\le m_i,\quad X_i\le d,\quad K_i(m_i,X_i),\\
q_{AD}(X_i)\ge 0.9m_i,\qquad
q_{AA}(X_i)+q_{DD}(X_i)\le 0.01m_i.
\end{gathered}$$

The new variables are the mass $m_i$ and matrix $X_i$. Each query's
subtree has its own existing witness variables. The shared test, the
shared $t$ and the optimization objective are dropped. Even nested
blocks are linear. Each child has its own **absolute** mass bounded by
the parent's mass. Homogeneous constraints use that variable directly.
The products with a chosen mass in the following proofs only describe
witnesses.

* **Validity.** At mass one let $x$ be an integral metric of the required
  positive budgets. Choose $m_i=\max(S_i(x),0)$ and $X_i=m_i x$.
  Section 2 gives the distinguished-set inequalities, including zero
  mass. Restrict $x$ to the tagged domain of each inherited constraint,
  use its validity and scale all its witnesses by $m_i$.
* **Progress.** If the parent could satisfy these blocks in the same
  old epoch, the cross-mean estimates give
  $m_i\ge S_i(d)>0.09r>128E$. Use $e_i=X_i/m_i$ and $t=d$ in the
  failed system. Then $128E e_i\le d$, and the shared test holds by
  §1. This contradicts infeasibility. A later parent solution on a
  larger domain is restricted to the domain at failure first.
* **Space.** Move a failed search's retained constraints exactly once
  into the parent. Each transferred query adds one local block. Its
  descendants already exist and keep their own variables. There is
  no expansion into a disjunction, substitution or duplication into
  sibling blocks. Thus a system contains at most one local block per
  previously created query, plus its current local constraints. Keep
  a domain tag for every block. The number of created queries still
  needs the epoch and recursion bounds in §6.

This replaces the entire dual or primal separation algorithm. A solver
has to support feasibility and optimization of explicit rational LPs.
The previous projected-ascent approach remains a separately checked
alternative and is unnecessary for this route.

## 4. Compress observations to witnesses

Choose a stable feasible point by a rational LP. For each active
coordinate $x\in[0,1]$ introduce $q\ge 2(i/m)x-(i/m)^2$ for
$i=0,\ldots,m$. The maximum tangent differs from $x^2$ by at most
$1/m^2$. Minimize $\sum q$ on the active root distances or all active query
distances. Discard the shared array, the lifts and the other auxiliary
witnesses from the objective. Set $c_i=2\sum q_i$. The objective is
monotone because a later solution restricts to an earlier one and every
epigraph entry is nonnegative. At observations $i\le j$ write $S\subseteq T$
for the two active coordinate sets. For their optimizers $x,y$,

$$2c_i\le 4\|(x+y)/2\|_S^2
=2\|x\|_S^2+2\|y\|_S^2-\|x-y\|_S^2.$$

Upper bounding the first two squared norms by the respective optimal
objective plus $|T|/m^2$ gives $\|x-y\|_S^2\le c_j-c_i+\eta$ with
$\eta=4d/m^2$ and $d$ any common dimension bound. No assumption on
which minimizing point wins a tie is needed. See [Value](Polylog/Value.lean).

Choose $\Delta=b^2z^2/(10^{10}L^2)$ and $2^L\eta\le\Delta$.
Stamp each observation with $\lfloor c/\Delta+100|Y|/b\rfloor$.
Both summands increase weakly. Equal endpoint stamps bound both the
clock increment by $\Delta$ and the number of arrivals by $b/100$
throughout the interval. This removes the running comparison with a
saved clock baseline and a separate test for arrival counts.
[Period](Polylog/Period.lean) uses just the endpoint equality, including
for records that skipped observations.

Keep one witness time per moved row, and time zero for unmarked rows.
Sort just these distinct times, padding to $2^L$ steps. Add $\eta$ per
step to the clock. Splitting the time index at its midpoint and using
the squared triangle inequality with weights gives a bound
$(L+1)^2(\Delta+2^L\eta)$ on the sum of the witnessed squared changes.
Divide by $bz^2/10^4$ to obtain fewer than $b/100$ moved rows.
For a joint system use a single column set indexing the matrix and
the vertex together. Sum squared changes over this whole row. One
witness time per row suffices, even if different queries move on
different dates. Each slice of a stable row satisfies the same bound
by nonnegativity. The number of queries no longer enters the choice
of $b$. The proof is independent of the number of failed trials.

## 5. Deterministic windows

Use $R=2^J$, $P=400LR$ and $w=1/(12P)$. After discarding at most
$8H$ crowded windows, at least $384LR$ remain since $H\le2L$.
A scalar is represented by the number of remaining starts below or equal
to it. This handles gaps between windows. Use $32RL$ sweep positions
and $128L$ offsets of weight $2^{\lfloor z/8\rfloor}$. At each choice
minimize a signed difference of two products. One product counts all
prefixes. The other weights possible window hits by four and gives zero
to definite suffixes. The second product overestimates the cost in gaps.
The same first-minimizer function handles the sweep and each offset.
See [Sweep](Polylog/Sweep.lean) and [Windows](Polylog/Windows.lean).

A child piece inside a selected window passes if its representative lies
below the midpoint. This replaces the test of whether any vertex touches
the first strip. The only required property is that each member's
coordinate is within $w/2$ of its representative's coordinate.
The child diameter guarantee $w/4$ is more than sufficient.

## 6. One size measure for all discarded work

For a partition record of capacity $k$ and reference capacity $M$ use
$D=kM$. For a level $j$ of capacity $s$ set $Q=HM/s$. Every child
created for this level, including discarded children, has $QD'\le D$.

* For an old child $D'=\kappa(s)M$ and $Q\kappa(s)\le s\le k$.
* For a window child $D'=(s/H)s$ and $QD'=Ms\le Mk$.

If the level creates at most $Q^c$ children and there are at most $H$
levels, hence at most $H^2$ groups, the sum of $(D')^{c+3}$ is at most $D^{c+3}/H$.
For $H\ge2$ the whole finite tree has at most $2D^{c+3}$ nodes by
induction. A constant factor in the number of levels can be absorbed by
increasing the exponent, or choose $H\ge J+1$. This removes separate
counts for paths of old and new records. See [the work bound](WORK.md) for the
per-level estimates and [the implementation](MACHINE.md) for bit costs.

## 7. Final factor

[The extraction proof](ACCOUNTING.md) uses one copy of each shared row
per vertex and call. At most $R(L+1)$ units of matrix charges and $1+(J+1)$ rows per call suffice. Use the
common multiplier $128 C^J(4800LR)^2$ where $C=2^{24}$. This bounds
both direct charges using $r^{-1}\le(4/w)C^J$. The factor is at most
a constant times $L^3 2^{27J}(J+1)$. For the checked comparison
we use the looser $L^3 2^{30J}(J+1)^2$ estimate from the earlier proof. Since $J+1\le 2^J$, choosing
$\nu=2^b$ with $b\xi\ge32$ absorbs the entire remaining factor.
Here $b$ denotes the choice of exponent for $\nu$, independent of the
marking parameter in §§1–4.
