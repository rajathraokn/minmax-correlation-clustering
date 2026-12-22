# From retained forests to a prepared page

The old and joint epochs can both be recovered from timestamps. A
failure leaves an exclusion on the supplying forest. This is the proof
design for the registry interface. The [verification instructions](README.md#verification)
cover the complete argument.

## One grid

Let $L=\lceil\log_2(2n)\rceil$ for $n>0$. Use $D=(2^L)^4$ uniformly.
There are at most $y^2$ ordered pairs of anchors on a domain of size
$y$. A joint objective then has at most $y^4$ entries. The root
objective has $n^2$. Both are at most $D$, including the case of an
empty query family. These counts concern the coordinates in the
objective. They do not bound all retained LP variables.

Let $Z$ be the reciprocal lower bound for scale widths fixed by the
algorithm. Set

$$m=2(10^5 L Z)\,2^L(D+1).$$

At every active width $z$, with marking threshold $b\ge1$, the
discretization error $\eta=4d/m^2$ in dimension $d\le D$ obeys

$$2^L\eta\le\Delta(b,z)=\frac{b^2z^2}{10^{10} L^2}.$$

This follows by substituting $zZ\ge1$. The same mesh works for
inherited clocks because taking a subdomain or skipping observations
preserves the error term. There is no need to change $m$ when a new
query becomes active.

## Recover both epochs with one operation

A supplier records domains $Y_i$, matrices $d_i$ and clock readings
$c_i$. For parameters $b,z$ define

$$f(i)=\left\lfloor c_i/\Delta(b,z)+100|Y_i|/b\right\rfloor,\qquad
a=\min\{i\le N:f(i)=f(N)\}.$$

The candidate set contains $N$. The clock and domain size are
monotone, so the times $a,\ldots,N$ form the last epoch. On an
extension with the same final stamp, its start is unchanged. An
increase on the next observation resets the start to that observation.
Large jumps and a history with a single observation need no extra case.

1. For each old level, restrict **one supplier history** to that
   level's last epoch. Its first domain and matrix define the anchor
   system. Use the same time offset to index the retained query forests.
2. Run the joint optimizer over this old epoch. Recover the last
   joint epoch with the same operation on the joint clock. The last
   forest, current domain and output of the last LP are unchanged.
   If the last LP failed, the chosen suffix is irrelevant to its
   rejection. If it succeeded, monotonicity of the feasible sets
   certifies the earlier solves.
3. Restrict a window child to the projected coordinates of that joint
   epoch. The whole epoch's span is less than $\Delta(b,z)$, which is
   at most $2s^2$ because $b\le s$ and $0<z\le1$. This gives the local
   child clock bound without multiplying it by the number of queries.

## What to remember after failure

Use a key consisting of a route, a level and an integer. The integer
is the observed stamp less the record's birth stamp at zero domain size.
The start $a$ of a failed old epoch has the same stamp as the time of
failure. It therefore supplies a witness for that same integer.

Splicing the actual failed packet into the supplying forest enforces

$$\sum_{u,v\in Y_a} (x_{uv}-d_a(u,v))^2 > b^2z^2/10000$$

on every future feasible supplier matrix $x$. This property survives
further enlargement and splicing because every new feasible matrix
satisfies the old constraints. The retained forest and a stable history
position suffice to reestablish the exclusion. There is no need to
recheck the failed LP or its past optimizer sequence.

At a later visit, if the stamp still equalled the old stamp, the
clock increase would be less than $\Delta(b,z)$. The motion bound
then gives a squared distance at most $\Delta(b,z)+\eta$, strictly
less than the displayed exclusion bound. Thus the current stamp has
strictly increased. The journal counts each failed key only once.

## Repeated visits

[The event log proof](EVENTS.md) now connects these local exclusions
to every reachable nonterminal request. The two epoch boundaries are
stable on repeated routes. A window reads the query named by the
most recent window digit even if several old calls follow it.
[Lookup completeness](Polylog/Semantic.lean) covers intervening failures
on other branches. The [path decoder](Polylog/DecodePath.lean) agrees
with the reference selector on these requests. The [exact LP
implementation](REFERENCE.md) uses the polynomial-time ellipsoid solver.
