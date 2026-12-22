# Reconstructing a visit from the event log

One interrupted sweep produces **one forest replacement**. It is
enough to log that replacement and the identity of the supplier. A
parent's retained LP constraints already contain the packet transferred
on failure. There is no need to log a separate copy of the failed LP
or to record visits to successful siblings.

[LogDriver](Polylog/LogDriver.lean) proves that a single event log
suffices for execution. The [proof map](README.md#proof-map)
connects this result to the polynomial-time algorithm.

## Which forest changes?

Addresses are stored in reverse order. Strip the leading old calls.
If no window remains, use the root. Otherwise the first window has
parent route $p$, level $j$, old epoch index $e$, pair rank $q$ and
window slot $w$. Use the supplier key

$$ (p,j,e,q). $$

The digit stores $1+qP+w$, where $0\le w<P$. Subtract one and divide
by $P$ to recover $q$. All slots of the same pair share one forest.
A change of the joint epoch changes which child record is active,
while the parent query retains its forest. A change of the old epoch
starts a new family of queries. These two cases require different keys.

Number events from one. At time $i$ use the last replacement for the
supplier among the first $i$ events. If it has never changed, return
the empty forest. With newest events first and $m$ events in total,
this takes a search in the suffix obtained by dropping $m-i$ entries.
Prepending a replacement leaves the entire timeline through $m$
unchanged. Only its supplier changes at time $m+1$.

## Reconstructing a child before its first actual visit

Fix a level, its current old epoch and its current joint epoch. Write
$a$ for the beginning of the old epoch on the parent's tape and $b$
for the beginning of the joint epoch relative to $a$. To reconstruct
child time $i$, use the old marks through $b+i$ and the joint marks
through $i$. Old row movements in the interval before $b$ still count.
The current old time is $a+b+i$ on the parent tape.

The anchor sets, their order, the original distances, the baseline
shared matrix, the padded sets and the costly rows are fixed on these
two epochs. The arrival set and both movement flags only grow.
Consequently the child domains grow, even if the child has never been
visited before or if several sibling failures intervened. For a window,
the padded set uses the joint baseline. Each window domain is contained
in the current supplier domain, and the light-window and exception
bounds imply the size test for every slot of a valid table.

An old child restricts the old metric feed. A window projects the
relevant coordinates of the joint feed. Both start their timeline at
the joint epoch boundary. The last reconstructed domain and metric
agree with the request used by the traversal. Earlier joint optimizer
values exist on a successful branch by nested feasibility. There is no
need to execute earlier recursive traversals to recover them.

## Why one saved comparison suffices

For each route and level keep a proof record for the most recent
failure. It contains the tape, target radius and strengthened supplier
at that time. A later visit needs just one comparison for that key.
The route and radius must agree, the tape must extend the earlier
one, and the supplier must have evolved by legal strengthening and
growth. All previous exclusions then persist, including those saved
before the most recent failure. The [exclusion proof](HISTORIES.md)
turns these facts into strict progress for the complete journal.

## Which changes need checking?

[Past](Polylog/Past.lean) proves that every prefix of a generated log
is generated. At any time either the queried forest stays unchanged or
a reached failure at that prefix supplies its legal replacement.
Truncating twice is the same as truncating to the earlier time.

Suppose a query begins at absolute time $s$. For every write to its
key at time $i$ (recorded by event $i+1$), prove $s \le i$ and that
the writing visit used domain $D(i-s)$. This is `Lookup.Aligned`.
It implies that the initial forest is empty. At a write, apply the
repair on the current domain and then enlarge it. At other times
only enlargement is needed. Thus `Sheet.reload_paths` derives the path
condition from alignment. `Generated.receipt` compares a saved repair
directly to the latest forest, even after skipped visits.

[Saved](Polylog/Saved.lean) proves that each receipt still on file
corresponds to a write on the actual log, with the recorded domain
and the recorded replacement forest.

The times have to be relative to the **old** epoch for a retained
query. A later joint reset does not clear that query's forest.

## Why repeated visits agree

The proof works backwards through the encoded route. The empty
route reads the root metric at each time from the corresponding log
prefix. Every other route fixes its parent, level, two epoch numbers
and child type. [Branching](Polylog/Branching.lean) reduces the
comparison to a single descent from two matching parents.

[CommonLevel](Polylog/CommonLevel.lean) shows that the outer stamp
fixes the first time of the old epoch. Hence the baseline vertex order,
distances, queries and ranks agree. At each earlier time the LP sees
the same domain and logged constraints. [Baseline](Polylog/Baseline.lean)
compares its output at that time, even if the two histories have
different lengths. This only uses determinism of the same LP call.
Uniqueness of the minimizing point is unnecessary.

[Phase](Polylog/Phase.lean) then recovers the first time of the joint
epoch. For an old child the exceptional sets and inherited metric
agree through the earlier endpoint. For a window, integer division
recovers the pair rank and remainder recovers the slot. The rank fixes
the actual ordered pair of vertices. Padding uses the first row and
the movement flags only inspect earlier rows. Consequently the two
[child histories](Polylog/CompareChildren.lean) agree at every earlier
position and their lengths differ by the elapsed event count.

[Semantic](Polylog/Semantic.lean) proves the resulting stability and
lookup completeness. [Consistency](Polylog/Consistency.lean) connects
this to all saved repairs, including those separated by skipped visits.

## A bound for retained forests

Let $n$ count elements of the vertex type and $t$ count replacements.
A transferred forest can still occur in the log after a copy has been
added to its supplier. Simply adding all the latest sizes at every
replacement would charge that copy twice.

An owner is the root, of depth zero, or a route together with a level,
an outer epoch and a pair rank. Its depth is the route length plus
one. Its failure key omits the pair rank. Call the owner *live* if
that key has yet to occur in the failure journal.

Fix any depth $d$. Take a finite set of owners at depths at least $d$,
requiring liveness strictly below that level, where depth exceeds $d$.
[ForestMass](Polylog/ForestMass.lean) bounds the sum of their latest
forest sizes by $tn^2$. The set can be chosen **after** the update.

* If the updated owner is absent, apply the old bound to the same set.
* Otherwise, adjoin all transferred owners to the set when applying
  the old bound. Their common key was fresh. They are deeper than the
  updated owner and have just lost liveness, so none was in the chosen
  set. Their forests pay for all the copied descendants. Only the new
  query roots remain, one per distinct ordered pair, at most $n^2$.

This argument permits later writes to a transferred owner. To bound any
single forest, choose its own depth and the singleton set.
[ForestSplice](Polylog/ForestSplice.lean) uses the rank lookup to show
the transferred owners are distinct. [ForestLog](Polylog/ForestLog.lean)
constructs the proof journal along each generated log. An interrupted
pass supplies exactly one fresh key. The argument uses Mathlib’s
[sum over a disjoint union](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html#Finset.sum_union)
and [sum after removing one index](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/BigOperators/Group/Finset/Basic.html#Finset.sum_erase_add).

For a pass allowance $f$, the generated log has length below $f$.
[ForestRows](Polylog/ForestRows.lean) bounds the sum of all snapshot
sizes by $f^2 n^2$ and every forest presented to the two LP constructors
by $fn^2$. This gives explicit row and column bounds. A size counts
query nodes. The [input bounds](LP.md) cover the numerical data inside them.

## From events to running time

The event count bounds how often the algorithm retries. The
[machine proof](MACHINE.md) also bounds reconstruction and the cost
of each call to the [exact solver](REFERENCE.md), which uses rational
ellipsoids and determinant recovery.
