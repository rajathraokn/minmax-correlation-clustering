# Compiling the retained constraints

[Instance](Polylog/Instance.lean) generates the two LPs directly from
retained forests. The [executable solver](Polylog/Executable.lean)
constructs the required data for every budget it tests.

## Replace the head domain

A live search needs a head domain and a finite forest of previously
transferred queries. Each edge stores the query, the domain at transfer
and its own child forest. Growing the head from $Y$ to $Z$ changes only
one field. Indeed, the pseudometric and positive budget constraints on
$Z$ imply their restrictions to $Y$. The budget implication uses
nonnegative weights and distances. Every old edge keeps its original
domain and its own witnesses. Consequently, the conjunction of all
earlier head constraints can be discarded. This removes any dependence
of the block count on the number of domain updates.

## Number the blocks

Block $0$ contains the parent mass and matrix. Each transferred edge
gets one fresh block for the absolute query mass and matrix. Given the
current head index $i$ and a free interval starting at $s>i$, emit

1. the previous forest on the same head, consuming $a$ fresh indices,
2. a link from $i$ to $j=s+a$ for the new query,
3. the child forest with head $j$ and free interval starting at $j+1$.

The empty forest emits exactly one basic metric clause on its head.
Thus a forest with $k$ edges uses $k+1$ blocks and emits $2k+1$
clauses. The witness extension only writes to the free interval.
It cannot alter earlier equations. Conversely, reading a satisfying
assignment at the fresh index recovers the mass and matrix in each
existential block.

## Expand each clause

On a finite linearly ordered vertex type of cardinality $n$, use
two inequalities per equality. Enumerate the relevant vertex sets
in sorted order. For the graph itself one can use the labels
$0,\ldots,n-1$. The hard-pair predicate must be decidable.

| Clause | Maximum number of inequalities |
| --- | ---: |
| Basic metric on a domain of size $y$ | $1+2n^2+2y+2y^2+y^3+y$ |
| One link | $5+n^2$ |
| Parent mass, signed budgets and hard separations | $2+n+2n^2$ |

A basic clause checks the scalar sign, the global box, the diagonal,
symmetry, triangle inequalities and positive budgets. A link checks
the mass sign and upper bound, the score, all entrywise inequalities
and both distinguished-set bounds. The root also requires mass one.
A sparse affine inequality is a rational constant plus a list of
coefficient-variable pairs bounded above by zero. The same variable
may occur several times. To obtain a dense matrix, enumerate just the
variables appearing in those lists and add coefficients for equal
variables. Missing variables may be set to zero.

## A single joint header

Keep one shared array and one masked excess array. Number each query's
blocks separately. Assign local block $k$ of query $i$ to the address
$2+\mathrm{pair}(\mathrm{rank}(i),k)$, reserving 0 and 1 for the arrays.
A query enumeration needs only to cover the query set. Duplicates
produce redundant inequalities, and the first occurrence determines
the address. Use a duplicate-free enumeration for the size bound.

For each query, force its head mass to one, impose the two distinguished
mean bounds and require $128 E x_i(u,v)\le t(u,v)$. The shared array
is boxed between zero and one and obeys the positive budgets. For
each ordered pair in the baseline square, add a nonnegative slack. On
the mask $d_0(u,v)\le 2E$ it dominates $t(u,v)-3E$. Off the mask, the
second inequality simply repeats nonnegativity. The sum has upper
bound $b^2 E/100$.

The shared array has **no triangle inequalities**. Given a solution,
take the entrywise maximum of zero and the scaled query matrices.
It is a pseudometric on the active domain. It only decreases shared
entries and hence the positive costs and the masked excesses.
Conversely a shared metric gives the two arrays by taking the actual
excess at each pair. The proof covers $E=0$ and zero queries.

For $r$ query occurrences and baseline size $t_0$, the additional
row count is $2n^2+y+2t_0^2+1+r(4+n^2)$ on top of the forests.

## Use the same grid on both projections

Only the root square or the active query triples enter the objective.
For each such coordinate $x$ use a single scalar $q$, with

$q\ge 2(j/m)x-(j/m)^2,\qquad 0\le j\le m.$

Minimize the sum of those scalars. The shared array, masked excess
variables and all retained child blocks have zero objective weight.
An enumeration of length $a$ adds $a(m+1)$ rows. The price counts
each distinct coordinate once. The dense compiler appends one tautology
to include every variable in the price among the matrix columns.

The essential simplification in [Projects](Polylog/Component.lean) is
that a lifted candidate need only agree on **active** coordinates.
Every decoded solution must be feasible. This suffices to compare the
objective against every feasible point, including a point with arbitrary
values on unused indices. [Recover](Polylog/Recover.lean) proves
feasibility equivalence and recovers a grid optimizer from a matrix
minimum. [Count](Polylog/Count.lean) checks the clause sizes and
[Size](Polylog/Size.lean) bounds the generated matrices. For a common
bound $k$ on the number of transfers in a single forest, use
$(2k+1)(6+4n^2+3n+n^3)$ as a bound on that forest's rows. Here $k$
counts individual query edges, including each descendant. The
[reference optimizer](REFERENCE.md) gives exact decisions. [Columns](Polylog/Columns.lean) bounds the number of columns by
counting occurrences. Each ordinary row has at most $6+2n+3n^2$
terms, and retaining the price adds at most $2a$ terms to the width
bound. Multiply this bound by the row count. The bound is valid with
zero coefficients, cancellations and repeated variables.

[Height](Polylog/Height.lean) controls a rational by bounding its absolute
value and denominator by $2^k$. Its numerator then has absolute value
at most $2^{2k}$. Gathering at most $w$ terms of this height into a
dense coefficient gives the exponent $w(k+1)$.
[BudgetBits](Polylog/BudgetBits.lean) bounds the common denominator
and the entire bisection grid from the weight heights.
## From the weights to the dense matrix

[AffineHeight](Polylog/AffineHeight.lean) bounds the constant and
every listed scalar of an affine expression. Addition concatenates
term lists. Only the two constants are added arithmetically.
Renaming a variable preserves the bound. This uses the pinned
[Mathlib rational lemmas](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Rat/Lemmas.html).
[BlockHeight](Polylog/BlockHeight.lean) handles retained clauses,
mask rows, mean denominators and the copies of the shared array.
The mask depends on earlier optimizers only through its Boolean
decisions. Neither the old metric nor the previous optimal point
appears as a numerical coefficient.

[ModelHeight](Polylog/ModelHeight.lean) treats the grid tangents and
the extra row retaining the objective. For a resolution $m\le 2^d$,
a row bound $h$ becomes $h+8d+5$. Then
[MatrixHeight](Polylog/MatrixHeight.lean) covers the right hand side,
the dense matrix and the objective, including repeated variables.
With $a$ entries in the objective enumeration the final bound is

$$(6+2n+3n^2+2a+1)(h+8d+6).$$

The proof uses $n$ for the cardinality of the **ambient** type.
For bounds stated in terms of just the graph weights we take
$G.\mathrm{verts}=\mathrm{univ}$, for instance on $\mathrm{Fin}\ n$.
The approximation theorem itself has no such restriction.

[MeshBits](Polylog/MeshBits.lean) bounds the numerical resolution by
$(4n)^{2^b+157}$ when $n,b>0$. This matters since each point spawns
a separate tangent. Its bit exponent can be taken to be $L(2^b+157)$.

## Bounding a joint radius without a recursive bit estimate

[JointInput](Polylog/JointInput.lean) proves that each tracked request
has a radius of the form $1/t$ for a natural number $t$. The root
starts with $1/2$. Level $j$ divides the radius by $C^j$ with
$C=2^{24}$. An old child divides again by $65536$, whereas a window
starts at $1/(48\,\mathrm{slots})$ by the table identity.
The joint LP uses the level radius divided by $4096$. This number
$E$ is again a unit fraction. The existing scale proof gives
$1\le E Z$, so its denominator is at most $Z$ regardless of depth.

The root and joint bounds apply to every budget index up to the
initial upper endpoint. They control LP **inputs**. [The machine proof](MACHINE.md)
now covers the sparse optimizer, its intermediate arithmetic and
encoded outputs. [GraphFirstSpec](Polylog/GraphFirstSpec.lean)
also constructs the first root call from the weighted graph.
[BinaryAlgorithm](Polylog/BinaryAlgorithm.lean) includes joint assembly,
all repeated calls and label extraction in the same polynomial bound.
