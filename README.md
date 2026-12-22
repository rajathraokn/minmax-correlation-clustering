# A polynomial-time approximation for weighted min-max correlation clustering

**For every fixed $\varepsilon>0$, one deterministic algorithm achieves
$O_\varepsilon((\log(2n))^{3+\varepsilon})$ in polynomial time on feasible
weighted general graphs.** The main Lean theorem is
[Polylog.Exact.Output.binary_algorithm](Polylog/BinaryAlgorithm.lean#L11).
It proves both a [comparison with OPT](Polylog/DecodedRun.lean) and
a [comparison with every feasible partition](Polylog/GeneralRun.lean).

[Reproduce the check](#verification) · [Algorithm](ALGORITHM.md) ·
[Proof guide](PROOF.md) · [Binary machine](MACHINE.md) · [Sources](REFERENCE.md#sources-and-modifications)

Each listed vertex pays its positive weights to vertices outside its
cluster and its negative weights to vertices inside. The objective is
the largest payment. The [input](Polylog/Load.lean) permits two
nonnegative rational weights per ordered pair. Setting both to zero
models a missing edge. Symmetric weights give the undirected case.
Hard pairs must be separated. [Feasibility](Polylog/RivalRun.lean)
is equivalent to having no hard self-pair at a listed vertex.

The [binary program](Polylog/TapeProgram.lean), its polynomial clock
and the approximation constant are
chosen **before** the input. The polynomial may depend on $\varepsilon$.
On the [binary encoding](Polylog/GraphInput.lean), its time is polynomial
in the input length and bounded by $C(n+q+1)^d$, where $q$ is the largest
bit length of a numerator magnitude or denominator in either matrix.
The [implementation proof](MACHINE.md) counts machine transitions.
It gives no practical speed estimate for running Lean code.

Start with [the algorithm](ALGORITHM.md) for the argument, then see
[LP simplifications](SIMPLIFICATIONS.md), [extraction](ACCOUNTING.md),
[event histories](EVENTS.md) and [discarded work](WORK.md).

## Approximation guarantee

For every real ε > 0 Lean proves there is a positive integer $b$,
chosen before the vertex type and input. For every finite ordered vertex
type and every feasible instance with nonnegative rational weights and
decidable hard separations, [Fund.solve and its correctness proof](Polylog/Executable.lean)
returns a feasible labeling with maximum vertex load at most

$$2^{98}\lceil\log_2(2n)\rceil^{3+\varepsilon}\,\mathrm{OPT}.$$

Here $n$ counts vertices in the input. [The budget driver](Polylog/Trial.lean)
handles $n=0$ separately with zero cost. [Units](Polylog/Units.lean) and
[Optimum](Polylog/Optimum.lean) prove the exact cost grid and attainment
of the optimum. The comparison uses no division by OPT, so it includes
the zero-optimum case.

[Induced.arbitrary_vertices](Polylog/FocusRun.lean) extends the same
bound to finite vertex sets in any linearly ordered type. The solver
runs on the subtype of listed vertices and assigns zero outside it.
This preserves feasibility, the optimum and the input word when
vertices use their ranks within the list.

[Induced.natural_approximation](Polylog/LogCostRun.lean) gives
the bound as $C_\varepsilon\log(2n)^{3+\varepsilon}\,\mathrm{OPT}$
with $C_\varepsilon=2^{98}(2/\log 2)^{3+\varepsilon}$. The logarithm
here is natural. [DecodedRun](Polylog/DecodedRun.lean) also proves
that a successful encoded answer recovers the solver's labeling.
For $n\ge 2$, [conventional_bound](Polylog/GeneralRun.lean) gives
the usual $(\log n)^{3+\varepsilon}$ form with an extra factor
$2^{3+\varepsilon}$ in the constant.

## Proof map

The [proof guide](PROOF.md) traces the argument from the budget search
and the retained LP constraints to a single binary program. For the
formal statement, start with [binary_algorithm](Polylog/BinaryAlgorithm.lean#L11)
and follow the two output guarantees in [DecodedRun](Polylog/DecodedRun.lean)
and [GeneralRun](Polylog/GeneralRun.lean).

| Step | Lean source | Conclusion |
|---|---|---|
| Replay | [VolumeRun](Polylog/VolumeRun.lean), [RecoverRun](Polylog/RecoverRun.lean) | A bound on the number of job requests and replies |
| Rank selection | [RankingRun](Polylog/RankingRun.lean), [GaugeRun](Polylog/GaugeRun.lean) | Choose the ranks by multiplying sums over individual coordinates |
| Window split | [PickedRun](Polylog/PickedRun.lean), [EngineRun](Polylog/EngineRun.lean) | Implement the split from the chosen level, pivot and anchor |
| Decoding | [DecodedRun](Polylog/DecodedRun.lean), [GuaranteeRun](Polylog/GuaranteeRun.lean) | Connect the machine to the semantic solver and its comparison with OPT |
| Bit cost | [BitCostRun](Polylog/BitCostRun.lean) | Bound the same clock in terms of vertex count and weight size |
| Comparison | [RivalRun](Polylog/RivalRun.lean), [GeneralRun](Polylog/GeneralRun.lean) | Compare with every feasible equivalence relation, including those of cost zero |
| Whole algorithm | [BinaryAlgorithm](Polylog/BinaryAlgorithm.lean) | One program, with bits on every stack and a single polynomial clock for every input word |

## Verification

The [archived kernel replay](audits/kernel-replay.txt) checked 15,603
local constants in 653 modules. All 2,382 declaration axiom reports
and 1,033 executable tests passed.

Use [elan](https://github.com/leanprover/elan) and Python 3.11 or newer
on Linux or macOS. Run the commands below from the repository root.
The [toolchain](lean-toolchain) selects Lean 4.37.0.
The [manifest](lake-manifest.json) pins Mathlib at
[b19a33d](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a)
and fixes all transitive package revisions.

```sh
lake exe cache get
python3 -u check.py > .lake/clean.log &&
  python3 compare.py --same-source --allow-refresh audits/kernel-replay.txt .lake/clean.log
```

[check.py](check.py) builds the project serially in a fresh directory
using the pinned dependencies. It runs [Audit.lean](Audit.lean) with
warnings as errors and [replays the project declarations](Replay.lean)
in Lean's kernel. It rejects unreferenced local modules and unexpected
axioms. The allowed axioms are propositional extensionality, classical
choice and quotient soundness.

The [archived log](audits/kernel-replay.txt) comes from an incremental
build followed by a full kernel replay. The comparison accepts that log
with `--allow-refresh`. The new build above is clean. The
`--same-source` check requires matching source digests, replayed module
sets, audited declaration names and axiom lists. Look for
`PASS with kernel replay (653 modules, 2382 audited theorems)` at the
end of the new log.

Use `lake build Polylog` for ordinary development. The optional commands
`python3 stress.py` and `python3 box_stress.py` exercise small examples
independently of Lean. [Source checks](REFERENCE.md#rechecking-the-machine-ports)
verify the earlier machine modules and upstream files.

## Earlier unweighted result

The [unweighted proof](https://github.com/rajathraokn/minmax-correlation-clustering/tree/codex/unweighted-upper-bound) is preserved on
`codex/unweighted-upper-bound`. It gives an $O_\varepsilon(n^\varepsilon)$
approximation in $n^{O(1/\varepsilon)}$ time for $0 < \varepsilon \le 1$
and uses Lean 4.20.1. The weighted result on `main` gives a polylogarithmic
approximation for every fixed positive $\varepsilon$.

## Credits and scope

The proof was developed with OpenAI's ChatGPT and Codex, with Claude Code
from Anthropic contributing independent lemma drafts. Lean checks the
integrated statements. See [the earlier Astra formalization](https://github.com/rajathraokn/minmax-correlation-clustering/tree/codex/unweighted-upper-bound),
[the port notes](REFERENCE.md#sources-and-modifications) and
[OpenAI's KMedianRecovery library](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery)
for the origins of the arithmetic, optimization and machine proofs.
The project uses the repository's [Apache 2.0 license](LICENSE).
The [upstream license](LICENSE-Box) is included.

The guarantee concerns transitions of a binary machine at each fixed ε.
The exponent may depend on ε. Kernel replay checks the formal proof.
The interpretation of the formal statement and its relationship to the
informal argument remain open to independent review.
