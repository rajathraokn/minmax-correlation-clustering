# Exact rational LP optimization

[BeamModel](Polylog/BeamModel.lean) supplies an exact optimizer for
the root and joint programs. It uses integer cube feasibility, a search
on the objective value, a scan of tight equations and determinant
recovery. Every cube decision uses the rational ellipsoid implementation
described below. [Model.run](Polylog/Reference.lean) uses this optimizer
in every clustering pass. The proof of correctness requires no bound on input
height. The quantitative size bounds use the height of the dense LP.

## Reference enumerator

[MatrixSolve](Polylog/MatrixSolve.lean) supplies an independent existence
proof and small examples. [Concrete](Polylog/Concrete.lean) counts its
candidate points before filtering.

Let each inequality have form $f(x)\le 0$ for an affine function $f$.
The price $p$ is affine and is nonnegative on feasible points. For a
grid objective, the tangent at zero proves this for each summand.
Append the redundant inequality $-p(x)\le 0$.

## One elimination step

Freeze all coordinates except coordinate $i$. Write a row as $a+bt$
and the price as $u+vt$ where $t=x_i$.

* For a nonzero price slope, move downhill. The appended row ensures
  that this direction meets a boundary.
* For zero price slope, move toward zero. Stop at a boundary if one
  is met. If no boundary is met, choose zero.

In either case, a feasible point can be replaced at no larger price
by one with $t=0$ or $t=-a/b$ for some row with $b\ne 0$. The finite
choice of the first boundary is only used in the proof. A solver may
try every row. In Lean, division by zero gives zero, so a row with
zero slope simply repeats the zero branch.

For a fixed choice of row, its slope is constant and $a$ depends
affinely on the other coordinates. Substitution therefore preserves
affinity and the extra price row. Repeat on the remaining coordinates
and lift each candidate by undoing the substitutions in reverse order.
For every original feasible point, induction gives a feasible candidate
whose price is at most that of the point. Filter the list by the
original inequalities and take a minimum using
[Mathlib's list argmin](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/List/MinMax.html#List.argmin).
An empty filtered list certifies infeasibility.

The starting rows may be degenerate, the objective constant, or the
feasible region unbounded. Only the known price lower bound matters.
For $r$ original rows and $d$ variables the unpruned search produces
$(r+2)^d$ candidates including duplicates. Use this implementation
for small tests and for existence of optimizers. The kernel checks the
correctness proof for arbitrary finite input sizes. The full runtime
argument requires a polynomial solver and polynomial input size.

[stress.py](stress.py) checks 3,660 feasible scalar cases and compares
the substitutions with exact pairwise line intersections on 250 bounded
planar systems. These include 90 infeasible systems.

## Exact optimization by bounded feasibility queries

[Program.optimize_box](Polylog/BoxOptimization.lean) reduces minimization
with integer data, rational variables of either sign and a linear
objective nonnegative on feasible points to Boolean feasibility tests
in a rational unit cube. It also detects infeasibility. The proof
requires an oracle correct on all such questions and an order covering
all original rows and coordinates. [BeamModel](Polylog/BeamModel.lean)
supplies the oracle from the rational ellipsoid implementation.

1. Permit two kinds of equations. An inequality may become tight, or
   a coordinate may equal zero. These extra choices handle unbounded
   systems without imposing bounds on the retained variables. On a
   nonempty restriction, the reference solver proves attainment. At a
   minimum with a maximal set of equations, suppose a nonzero direction
   preserves them. Among the changing expressions, choose the nearest
   zero along the line in either direction. Some coordinate changes, so
   the distance exists. Both opposite steps of that length preserve
   all inequalities and the old equations. Their average cost is the
   minimum. Both are minimizers and one adds an equation, a contradiction.
   See [Rigid](Polylog/Rigid.lean) and [FaceGrow](Polylog/FaceGrow.lean).
2. The selected equations $Tx=c$ therefore have full column rank.
   [Gram](Polylog/Gram.lean) and [Equations](Polylog/Equations.lean)
   recover the point via the normal equations. With $n$ columns, $m$
   possible equations and absolute input entries bounded by $M\ge1$,
   take $D=n!(mM^2)^n$. The determinant and all replaced-column
   determinants have absolute value at most $D$. Every feasible
   restriction has a minimizing cost with denominator at most $D$
   and value at most $nMD$.
3. For minimum value $x$ use [bisection](Polylog/CostSearch.lean) to find
   $t=\lceil D^2 x\rceil$. Distinct restricted minima differ by at least
   $1/D^2$. A restriction admits cost at most $t/D^2$ precisely when it
   preserves the optimum. The [gap proof](Polylog/ObjectiveGap.lean)
   applies to minima. An arbitrary witness at the cutoff can be worse.
   Greedily test each equation at that fixed threshold and recover the
   solution from the accepted equations.
4. [CallRows](Polylog/CallRows.lean) applies the determinant bound again
   to each feasibility instance with objective zero. Scaling the
   columns by one more than that bound reduces the question to rational
   coordinates in $[-1,1]$. [CallTrace](Polylog/CallTrace.lean) logs
   the queries. The theorems `query_count` and `question_bits`
   give polynomial bounds on the number of calls and bits per
   coefficient when each equation is tried once.

[ClearProgram](Polylog/ClearProgram.lean) clears denominators separately
for each row, including its right hand side. It also scales the price
by its own positive factor. With $n$ columns and input height $h$
the new integer magnitudes are at most $2^{(n+2)h}$. This works for
an empty set of columns. [BoxModel](Polylog/BoxModel.lean) applies
the reduction to the same retained matrix as the reference solver.
The objective constant vanishes for every tangent model.
`Model.byBox_spec` proves the same decision specification under the
model projection, dense height and oracle assumptions. For $r$ rows
and $n$ columns, `Model.calls_bound` counts the calls with a scan of
length $r+n$ and gives an explicit polynomial exponent for the
coefficient bound in every logged question. These two resource
bounds hold for arbitrary oracle replies.

[RealBox](Polylog/RealBox.lean) connects these tests to real feasibility.
Given a real solution, collect all the nonnegative slacks including
both bounds on each coordinate. A rational linear functional on the
reals can fix one and preserve nonnegativity on this finite list.
Start with [a dual functional fixing one](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Dual/Lemmas.html#Module.Projective.exists_dual_eq_one).
If a slack becomes negative, move toward the projected slacks until
the first one hits zero. This linear transformation still fixes one,
preserves all former zeros and creates at least one new zero.
Induction on the number of nonzero slacks finishes the argument.
Applying the resulting functional to the coordinates preserves every
integer linear inequality. This proves `Model.byRealBox_spec` for a
correct Boolean real feasibility oracle, with no numerical tolerance.

The greedy scan adapts [AstraTightRows](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/CorrelationClustering/AstraTightRows.lean).
The determinant estimate comes from [AstraProject](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/CorrelationClustering/AstraProject.lean).
The rational version uses Mathlib's [matrix rank](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Rank.html),
[adjugate](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Adjugate.html),
[determinant criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/ToLinearEquiv.html)
and [ceiling API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Semiring.html).
The determinant proof uses a noncomputable Cramer specification.
The executable recovery below implements it.
The earlier [bit analysis](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/CorrelationClustering/AstraCramerSolve.lean)
has hypotheses on intermediate sizes. The [machine proof](MACHINE.md)
provides the bounds for the present implementation.

## Executable recovery and query size

[BoxIndex](Polylog/BoxIndex.lean) gives each column a unique position
by reusing the deduplicated order in the sparse LP decoder. A row list
only needs to cover the rows. The packed question has $r+2(r+n)+1$
rows and $n$ columns for $r$ original rows and $n$ variables. Its real
feasibility is equivalent to the original rational cube test.

[Peak](Polylog/Peak.lean) computes the least integer bound on the data
that is at least one. This removes the height parameter from execution.
[BoxWord](Polylog/BoxWord.lean) encodes the dimensions in unary and the
signed coefficients in binary. [BoxCalls](Polylog/BoxCalls.lean) bounds
the actual total length of requests, including all rejected requests,
for **any** sequence produced by the decision procedure. The bound is
polynomial in the dimensions and coefficient height of the dense LP.
It measures input to the oracle. The cost of the oracle and the work of
building these words require separate bounds.

[SavedBird](Polylog/SavedBird.lean) uses
[Mathlib’s division-free determinant recurrence](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Defs.html).
Each layer is a [row-major array](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Array.html).
Without storing it, a single entry could trigger many repeated evaluations
of the previous layer. The proof compares each saved entry with the
recurrence and applies [det_eq_birdDet](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Correctness.html#BirdDet.det_eq_birdDet).
The empty determinant is one. [BirdSolve](Polylog/BirdSolve.lean)
proves equality with the previous Cramer specification for every
selected set. The oracle interface therefore works without passing an
optimizer or a height bound to the algorithm.

[BirdHeight](Polylog/BirdHeight.lean) bounds the magnitude of an entry
after $k$ updates by $(2nB)^kB$ for input bound $B$. Each suffix sum
uses at most $n$ terms. [BirdInputs](Polylog/BirdInputs.lean) applies
these estimates to the Gram determinant and every replaced column.
These size bounds alone do not measure the cost of the full LP solver.

The finite interface and bit conventions are adapted from the previous
[Astra release](https://github.com/rajathraokn/minmax-correlation-clustering/tree/15bf72c12d35413a3a0120a550469e27dc597cb9)
in AstraUnitBox, AstraBoxRows, PBase, PArith, PWord and PPrism, including
the conventions of OpenAI's [bounded decision input](https://raw.githubusercontent.com/openai/math/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Recovery/BoundedDecision.lean).
The implementation here specializes all fields to integer data and
the radius to one. See the [license](LICENSE-Box). The original machine
and its running-time proof have not been replayed on this toolchain.

[box_stress.py](box_stress.py) independently checks 360 encoding
round trips, 580 determinants against rational Gaussian elimination
and 219 nonsingular normal systems. The Python checks and the Lean
kernel replay are separate.

## A feasibility gap from one extra variable

[SlackGap](Polylog/SlackGap.lean) appends a variable $t$ with $t\ge 0$
and minimizes $t$ subject to $Ax\le b+t$. A rational solution with tiny
error $\delta$ is feasible for this augmented LP with $t=\delta$.
The denominator estimate for the augmented minimum gives $D$. When
$\delta D<1$, any positive minimum would have numerator below one,
so the original inequalities admit an exact rational solution.
No bound on $x$ is needed.

## Exact decisions by rational ellipsoids

Two zero columns ensure dimension at least two even for an empty
program. Add the cube bounds, relax each inequality by half the
reciprocal of the augmented denominator bound and start with a ball
containing the enlarged cube. If an exact solution exists, a small ball
around it lies in the relaxation. After each violated inequality,
a central cut retains this ball. The determinant decreases sufficiently
over a block of steps to contradict containment if all blocks fail.
A violated constant row immediately proves infeasibility.
The rational slack argument above turns success on the relaxation into
exact feasibility. This also handles lower-dimensional feasible sets.

[BeamCache](Polylog/BeamCache.lean) stores the shape matrix and center
in arrays after each cut. The tail-recursive loop can terminate at a
fixed point. Its answer agrees with the full iteration by induction.
[BeamBudget](Polylog/BeamBudget.lean) bounds the iteration count and
the grid precision by polynomials in the dimensions and coefficient
bits. [BeamState](Polylog/BeamState.lean) bounds every stored numerator
and denominator along the run, including failed queries. The
[machine proof](MACHINE.md) handles operations inside a step and
the construction of the queries.

[BeamTrace](Polylog/BeamTrace.lean) gives one bound for all the
queries generated by a model with a dense height certificate. Each
question has the same dimensions, and each state obeys the corresponding
shape and center bit bounds. The sum of the iteration budgets is at most
the number of allowed queries times the uniform bound per query.

### Sources and modifications

The ellipsoid analysis adapts OpenAI’s
[KMedianRecovery](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery)
under the [Apache 2.0 license](LICENSE-Box). [BoxSources.json](BoxSources.json)
lists the 20 source paths and original Git blob identifiers.
The files here select and combine portions of that development, narrow
imports and port them to Lean 4.37 and the pinned Mathlib. Source comments
inside each module locate the original sections.

| Local module | Adapted argument |
|---|---|
| [BeamCut](Polylog/BeamCut.lean) | Row semantics, central cut containment and determinant |
| [BeamShape](Polylog/BeamShape.lean) | Shape comparison, rounding and rational square roots |
| [BeamRound](Polylog/BeamRound.lean) | Inflation, center update and shape rounding |
| [BeamLoop](Polylog/BeamLoop.lean) | Preservation and volume decrease over blocks |
| [BeamWeak](Polylog/BeamWeak.lean) | Initialization, relaxed feasibility and termination |
| [BeamExact](Polylog/BeamExact.lean) | Bounds, padding and data height, with the local slack argument |
| [BeamState](Polylog/BeamState.lean) | Rational heights, grid and vector estimates |

The application to finite questions also adapts the previous
[Astra PSpan proof](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PSpan.lean).
The cached loop, its equivalence proof, the polynomial caps and the
connection to the two clustering programs are local developments.

A separate route is the public
[OpenAI Lean optimization development](https://raw.githubusercontent.com/openai/math/main/lean/OAI/Optimization/LinearProgramming/Optimization.lean).
Its [toolchain](https://raw.githubusercontent.com/openai/math/main/lean/lean-toolchain)
differs from this project. The upstream theorem has not been imported
or replayed in this project. Before adopting it check both the problem
encoding and the cost model.

## Bit machines

[TapeSources.json](TapeSources.json) records the 33 original Git blobs
under the same OpenAI commit and [license](LICENSE-Box). The selection
follows PBase and PArith from the earlier
[Astra machine release](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PROVENANCE.json).
Each original file was checked against both its Git blob identifier
and the SHA-256 digest recorded by that release. Only the pair encoder
was selected from Model.lean. The remaining files supply machine
definitions, composition, iteration and binary arithmetic. Each local
section identifies its original source. See the upstream
[machine definition](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Machines/Program.lean).

The port combines sections, narrows imports and uses Mathlib's native
[TM2ComputableInPolyTime](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/TuringMachine/Computable.html#Turing.TM2ComputableInPolyTime).
The changes for 4.37 also use the sublist bound on dropWhile, remove
a redundant tactic in signed addition and update the lemmas for
rational negation. The previous workaround for the older version of
Mathlib is unnecessary. The local interfaces and their use in the algorithm
are described in [MACHINE.md](MACHINE.md).

## Decision machine

[BitSources.json](BitSources.json) records the source blobs for the
next set of ports. The same two checks used for TapeSources were run
against the earlier local machine release. In particular, see
[bounded decision](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Recovery/BoundedDecision.lean)
and [ellipsoid iteration](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Recovery/Pack7.lean).
The port groups sections by function and reuses the local proofs of
subtraction, division and the dot product. OpenAI's original files
were written for an earlier Lean version. The local selection follows
the Astra release, keeps the original namespaces and omits unrelated
sections. [MachineBox](Polylog/MachineBox.lean) connects this code to
the integer questions used by the executable solver.

## Determinant and coordinate recovery

[FlightSources.json](FlightSources.json) records the seven upstream
files used here. The selected code follows PWing, PFlight and PCramer
from the local Astra release. The Git blob and SHA-256 checks used
the same process as the decision port. See the upstream
[determinant loop](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Machines/LoopInput2.lean)
and [Cramer computation](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Recovery/Pack4.lean).
The port uses the public Mathlib theorem
[BirdDet.det_eq_birdDet](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Correctness.html#BirdDet.det_eq_birdDet)
through the array proof in FlightInteger. It uses our existing sum
machine for the diagonal. [MachineDet](Polylog/MachineDet.lean)
links the two determinant implementations by integer casting.
[MachineNormal](Polylog/MachineNormal.lean) handles rectangular
inputs by taking dot products of columns, with no square padding.

### Rechecking the machine ports

This optional provenance check takes a checkout of
[openai/math at 231fff3](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68).
Run `python3 check_ports.py /path/to/math/lean` from the repository root.
The default check reads the earlier machine files at commit
[`15bf72c`](https://github.com/rajathraokn/minmax-correlation-clustering/commit/15bf72c12d35413a3a0120a550469e27dc597cb9)
from the local Git history. With a shallow clone or a source archive,
add `--machine /path/to/earlier/machine` to use a checkout of that revision.
The script compares 57 distinct upstream machine files against their
Git blob identifiers and SHA-256 digests in the [earlier release](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PROVENANCE.json).
It also checks nine earlier Lean modules and the Git blob identifiers
of the 20 ellipsoid sources in [BoxSources.json](BoxSources.json).
The Lean build checks the adapted code and requires no separate
checkout of the upstream repository.

## Uniform preparation

[BuildClear](Polylog/BuildClear.lean) follows the rowwise denominator
product in the earlier [Astra PLensFace](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PLensFace.lean)
and OpenAI's [BinaryClearRow](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery/Recovery/BoundedDecision.lean).
It uses the already ported integer product and rational multiplication
machines. The new [composition lemmas](Polylog/Builds.lean) make the
input family explicit. A single machine works for every finite
enumeration in the family, without specializing its running time to
an enumeration or an LP dimension.

The sparse conversion uses the Mathlib [deduplication lemmas](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/List/Dedup.html)
to transport the column order across injective encodings. In particular
`List.dedup_map_of_injective` preserves the order of the last occurrences.
The new folds reuse the local word-list machines. Claude Code independently
suggested the same reverse pass in an isolated public list problem.
The accumulator bound here follows directly from the cost of one
insertion. It requires no sublist lemma.

## Building graph constraints

The new passes use the existing ports of OpenAI's word-list routines
and the earlier Astra [PWord](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/machine/PWord.lean)
counting and mapping patterns. The older [dyadic argument](https://github.com/rajathraokn/minmax-correlation-clustering/blob/15bf72c12d35413a3a0120a550469e27dc597cb9/CorrelationClustering/AstraDyadic.lean)
uses a different rounding convention. For this resolution we use
[Mathlib's ceiling logarithm characterization](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.clog_le_iff_le_pow)
to include the equality case at exact powers. For the other reductions
we use [Nat.unpair_pair](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Pairing.html#Nat.unpair_pair)
to distinguish slots and [Finset.prod_product](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Sigma.html#Finset.prod_product)
to compute the denominator one row at a time. Claude Code reviewed the
abstract identifier and finite list arguments in isolated text-only
questions. The proofs use the local definitions.

## Joint solver and flat networks

The joint compiler reuses the graph row machines and the OpenAI
binary arithmetic and list passes described above. For missing
coordinates we use the [Lean list indexing lemmas](https://lean-lang.org/doc/api/Init/Data/List/Find.html#List.idxOf_eq_length).
For a network with $2s+1$ clauses, [Nat.bit1_bits](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Bits.html#Nat.bit1_bits)
recovers the stored size by one binary digit shift. Both statements
were checked against the local toolchain. Independent text-only Claude
Code assignments suggested the flat address shift, shared suffix,
separate lookup of inactive coordinates, indexed array conversion
and maximum by upper bounds. Every integrated proof went through the
same [Lean audit and kernel replay](README.md#verification).

The epoch machine uses [Mathlib's Int.floor_toNat](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Order/Floor/Defs.html#Int.floor_toNat)
and the existing signed floor implementation. The first-match
argument was adapted from a standalone Claude Code list problem.
[EpochRecent](Polylog/EpochRecent.lean) proves its own first-index
bound directly by induction under the pinned compiler.

## Greedy centers and canonical order

[ProbeScene](Polylog/ProbeScene.lean) uses the upstream Lean
[first-hit characterization](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Find.html#List.find?_eq_none)
to implement a universal separation test. Reversing the accumulator
gives a [sublist](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Sublist.html)
of the original order. Lean's
[Pairwise.sublist](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Pairwise.html#List.Pairwise.sublist)
and [Mathlib's sorted finite sets](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Sort.html)
identify it with the sorted set of centers. Five standalone Claude
Code drafts informed the ball, separation, padding, fold and reversal
arguments. The queue links them to the audited local statements.

The product pass in [QueryRun](Polylog/QueryRun.lean) uses
[Mathlib list products](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/List/ProdSigma.html)
and the [Lean filter lemmas](https://leanprover-community.github.io/mathlib4_docs/Init/Data/List/Lemmas.html#List.filter_filter).
Standalone Claude proofs informed the successive averages and two
ordering lemmas. [FeeChild](Polylog/FeeChild.lean) adapts separate
arguments about charges, overlapping exceptions and timed domains.
The public library checks and local adaptations are tracked separately.
