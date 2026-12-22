# Paying for a whole extraction without tracing individual edges

The principal Lean statement here is [Program.sound](Polylog/Program.lean).
It applies to any finite extraction program satisfying the local preparation
rules. [Success.bound](Polylog/Settlement.lean) then charges the positive
and negative edges at the root. [Blueprint](Polylog/Blueprint.lean) and
[Concrete](Polylog/Concrete.lean) connect this program to the output of
a successful LP search.

## One matrix and two inequalities

Write $e_u$ for the number of window entries and $p_u$ for the number
of prefix payments at vertex $u$. Put $R=2^J$ and $q=(1+(J+1))B$.
Maintain a nonnegative matrix $M$ which starts at zero and can only
increase. On entering a call on $U$, add

$$\mathbf1_{u,v\in U}\left(d_{uv}+\sum_i t^i_{uv}\right)$$

to $M_{uv}$. The index $i$ ranges over the stored levels. The matrix $t^i$ is shared by all pivot queries and all rounds
for that pair. Each summand has positive weighted row sum at most $B$.
Thus the increase in $W_u=\sum_v w^+_{uv}M_{uv}$ is at most $q$
when $u\in U$ and zero otherwise.

The induction in [Fund](Polylog/Fund.lean) uses two natural numbers
$a_u,b_u$ reserved by the caller. Alongside the selector's total credit
bound, maintain

$$p_u+a_u\le R(e_u+1),\qquad W_u+b_u q\le R(e_u+1)q.$$

These reservations exist only in the proof. Neither affects a choice
by the algorithm. The two inequalities handle different times of use.
A call books all its matrices once, while a vertex may make a prefix
payment much later. The formulation also works at budget zero.

## What one call promises

A call of remaining old depth $m$ on $U$ asks for $2^m$ extra units
of each reserve at each vertex in $U$. It returns the caller's original
reserves. Its score dominates the initial one, its parts have the
required diameter, and each separated pair in $U$ satisfies

$$1\le \pi M_{uv},\qquad 1\le \pi M_{vu},
\qquad \pi=128 C^J(4800LR)^2.$$

1. An old child at level $j<m$ requests $2^{m-j-1}$ units.
   Each level occurs at most once. The entire batch plus a unit
   for the current call fits exactly in the worst case because
   $1+\sum_{j<m}2^{m-j-1}=2^m$.
   [Reserve](Polylog/Reserve.lean) proves this directly for the list of
   old jobs. Their separation guarantees survive through subsequent jobs.
2. Add the bundled matrix once using the cost unit. The payment unit
   stays available at each vertex of the remainder.
3. Compute the windows. The selector preserves the global credit sum.
   When there are $h$ actual window entries at a vertex, the right sides
   of the two inequalities gain $Rh$ and $Rhq$. These are exactly the
   reserves for those $h$ child jobs at fresh depth $J$. Duplicate entries
   are counted separately. Deposit the reserves before running the jobs.
4. Only prefix vertices spend a payment. They leave the remainder
   regardless of the answers returned by the children. The next round
   retains a payment unit at every remaining vertex. A nonempty peeled
   part makes the loop terminate.

[Book](Polylog/Book.lean) proves the deposit and release rules.
[Play](Polylog/Play.lean) implements the step on the prepared windows.
[Record](Polylog/Record.lean) composes the old jobs, matrix addition
and the loop. In the formal order the old jobs run just before the
matrix addition. Both occur before the first pivot.

## Why this covers crossings

At a pivot, either an old partition or a selected window already
separates the pair, or a matrix charged in this call is large enough.
In the first case the child's guarantee and monotonicity finish the proof.
In the second case the two entry thresholds are $r/65536$ and $rw/32$.
The bound $1\le (4C^J/w)r$ and $1/w=4800LR\ge2048$ ensure the reciprocal
of either threshold is at most $\pi$. The matrices are symmetric on the
call domain, so both orientations are covered. This argument uses no
assumption of symmetry on the edge weights.

[Price](Polylog/Price.lean) propagates the radius lower bound, including
the reset when a new child starts. [Source](Polylog/Source.lean) handles
direct charges and old children. [Deal](Polylog/Deal.lean) handles new
children and proves the crossing property of one round.

## Settlement

At the root, $R$ initial units are available since $e_u=p_u=W_u=0$.
At completion, $p_u\le R(e_u+1)$ and the total credit bound imply
$e_u\le L$. Thus $W_u\le R(L+1)q$. For a separated pair, charge its
positive weight to $\pi w^+_{uv}M_{uv}$. A kept pair has root distance
below $1/2$, so its negative weight costs at most twice its root LP
contribution. The resulting bound is $2B+\pi R(L+1)q$.

The original rank and edge descent certificate remains independently
audited. The current [search theorem](Polylog/Search.lean) makes no
reference to it. Its accepted outcomes instead require a root metric
and a finite program assembled from [local rules](Polylog/Dispatch.lean).
