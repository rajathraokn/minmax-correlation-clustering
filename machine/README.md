# Generated machine modules

This folder holds 68 generated Lean modules, `PBase.lean` … `PSky.lean`. Together they define the Turing machine `astraMachine r` in Mathlib's multi-stack `TM2` model and prove what it outputs and how many steps it takes. The last module, [PSky.lean](PSky.lean), ends with `astra_runtime`, which the main theorem in [../MinMaxCorrelationClustering.lean](../MinMaxCorrelationClustering.lean) uses.

The modules form a chain from `PBase` to `PSky` with one branch: `PPeriphery` and `PSpool` both import `PSweep`, and `PSprout` imports both of them. Some modules also import modules of [../CorrelationClustering](../CorrelationClustering). `PBase` imports only Mathlib.

They are generated files and are not meant to be edited by hand. An adapter script in the development repository, which is not part of this release, assembled each module and compiled it with Lean v4.20.1, `-DmaxHeartbeats=800000` and `-DwarningAsError=true`. The heartbeat option sets the default limit; 31 of the 68 modules raise it with `set_option maxHeartbeats` (from 250,000 to 9,000,000). Each file here is byte-identical to the source whose SHA-256 the adapter logged at that compile on 17 December 2026, except for one addition: the 20 modules that contain code from OpenAI's library (listed below) begin with a 10-line comment, added for this release, that names the library and its licence and states that the code was changed. Removing those 10 lines (`tail -n +11 PBase.lean`, for example) gives back exactly the logged file. [PROVENANCE.json](PROVENANCE.json) records both digests. [../lakefile.toml](../lakefile.toml) builds this folder as the library `AstraMachine` with the same two options.

## Sources

The modules are built from three kinds of input.

- **Lean fragments written by Codex Astra** for this project. They are kept in the development repository and are not published separately. 47 modules are built from such fragments alone. 44 of them consist of a single fragment: 42 are byte-identical to it, and `PGem` and `PSky` add only `#print axioms` lines at the end. The other three, `PScore`, `PJoint` and `PPrism`, are each assembled from two fragments, with the adaptations described below.
- **OpenAI's k-median library**, [github.com/openai/math](https://github.com/openai/math) at commit `231fff3d84657fd4e36282e32c099d048bbe6b68`, directory `lean/`. Its directory `lean/OAI/Combinatorics/KMedianRecovery/` is the formalization accompanying OpenAI's manuscript *Single-exponential recovery and bounded-price strictness for metric k-median* (24 September 2026; [manuscript](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Single-Exponential-Recovery-and-Bounded-Price-Strictness-for-Metric-k-Median-September-24-2026), [Lean directory](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Combinatorics/KMedianRecovery)). 20 modules contain parts of 90 of its files, all under `lean/OAI/Combinatorics/KMedianRecovery/`. The files are under the Apache License 2.0; see [LICENSE-OpenAI-Math](LICENSE-OpenAI-Math). Each of the 20 modules starts with a comment stating that it contains modified code from this library. Upstream they are written for Lean 4.34.1 and Mathlib `d13f23b`.
- **Mathlib**, [github.com/leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. [PBird.lean](PBird.lean) contains parts of `Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Defs.lean` and `Mathlib/LinearAlgebra/Matrix/Determinant/Bird/Correctness.lean`, Mathlib's formalization of Bird's division-free determinant algorithm. These files do not exist in the pinned Mathlib `5c0c94b`. They are under Apache-2.0, and `PBird.lean` keeps their copyright notice. In addition, the structure `TapePoly` that the adapter defines in [PBase.lean](PBase.lean#L24) is adapted from `Turing.TM2ComputableInPolyTime` in `Mathlib/Computability/TuringMachine/Computable.lean` at the same commit (Apache-2.0, copyright 2020 Pim Spelier and Daan van Gent); see item 3 below.

Before using an upstream file, the adapter compared its SHA-256 with a pinned manifest. For the 90 OpenAI files, the git blob ids also match the blob ids recorded for these paths at the commit above. That check used a recorded list of upstream blob ids; it did not fetch the repository.

The modules that contain upstream code are listed below. OpenAI paths are relative to `lean/OAI/Combinatorics/KMedianRecovery/` in [openai/math](https://github.com/openai/math), without the `.lean` suffix. The last column counts the distinct non-trivial lines of the module that occur verbatim in one of the listed sources, over all non-trivial lines of the module without its licence header (see [PROVENANCE.json](PROVENANCE.json) for the definition). The remaining lines were written or rewritten by the adapter.

| Module | OpenAI library files | Mathlib files | Astra fragments | Lines found verbatim |
|---|---|---|---|---|
| `PBase` | Model (only `def pairBits`), Machines/Program, Recovery/Stack, Recovery/StackLength, Recovery/StepThen, Sampling/ExtractPrefix, Encoding/Reencode, Recovery/FrameStacks, Recovery/EvalTrans, Recovery/Store, Recovery/Value, Recovery/Normalize, Recovery/BorrowBit, Machines/SubProgram, Encoding/PushWord, Recovery/Store2, Recovery/Computes, Recovery/Stack2 | | | 1479/1529 |
| `PArith` | Machines/Program2, Recovery/Pack, Recovery/DigitBit, Recovery/Pack2, Recovery/Mul, Recovery/ProcessOutputs, Recovery/MulComputes, Recovery/LeftNum, Recovery/Pack3, Recovery/Step, Recovery/Copies, Recovery/LengthPolynomial, Recovery/Step2, Encoding/Encode, Recovery/Op | | | 1829/1875 |
| `PWord` | Encoding/Encode2, Encoding/DivNatWords, Recovery/NumAbs, Encoding/Words, Recovery/Basic, Machines/LoopInput, Encoding/OptionEncode, Branching/CopyComputes, Recovery/BoundedDecision, Recovery/Op2, Recovery/RowInput, Recovery/FilterItem, Encoding/WordExtras, Recovery/RawSlices, Recovery/RawUnary | | | 390/395 |
| `PControl` | Recovery/Basic | | AstraFlagsMachine, AstraPivotMachine, AstraCenterMachine, AstraQueryMachine, AstraControllerMachine | 837/857 |
| `PSlate` | Encoding/WordExtras | | AstraBoxMachine, AstraSlate | 389/407 |
| `PRegion` | Recovery/Row, Recovery/Region, Recovery/BoundedMinimizingExtreme | | | 452/474 |
| `PGap` | Recovery/BoundRow, Recovery/InitialState, Recovery/DataHeight | | | 160/167 |
| `PIris` | Recovery/KindRows, Encoding/CutMatrix, Recovery/QuadSmulVec, Recovery/SqNorm, Strictness/NormalizedDual, Recovery/GridFloor, Recovery/RealVector | | | 471/518 |
| `PLens` | Recovery/InflationPos, Recovery/CenterUpdate, Encoding/RationalInflatedShape, Recovery/FormTrans, Recovery/State, Recovery/IterationBlocks | | | 509/534 |
| `PBeam` | Recovery/InitialState, Recovery/BoundRow | | AstraBeam | 216/236 |
| `PSpan` | Recovery/Height, Recovery/Grid, Recovery/VectorHeight | | AstraSpan | 276/284 |
| `PLumen` | Recovery/Iterate, Encoding/RowEncode, Encoding/Encode2, Machines/LoopInput2, Encoding/OptionEncode | | | 194/196 |
| `PRay` | Recovery/GetRow2, Encoding/DivNatWords, Recovery/Next, Recovery/NumAbs, Encoding/Words, Recovery/Pack5, Recovery/Pack6, Encoding/OptionEncode | | | 639/648 |
| `PGlow` | Recovery/Pack7, Recovery/Pack8, Encoding/Encode3, Recovery/Pack9, Recovery/BoundOp, Recovery/DataHeight, Recovery/BoundedDecision | | | 713/716 |
| `PLamp` | Recovery/ReverseRow, Recovery/Op2, Recovery/FaceSelection | | AstraBoxMachine, AstraLamp | 220/230 |
| `PLensFace` | Recovery/DataHeight, Recovery/ReverseRow, Recovery/CoordinateRow, Recovery/FacePoint, Recovery/BoundedDecision, Recovery/FaceSelection, Encoding/Encode2, Recovery/Rectangular | | | 579/584 |
| `PJewel` | Recovery/Op2 | | AstraBoxMachine, AstraJewel | 180/182 |
| `PCramer` | Recovery/Pack4, Encoding/Encode2 | | AstraCramer | 158/160 |
| `PBird` | | Bird/Defs, Bird/Correctness | AstraBird, AstraSort | 219/240 |
| `PWing` | Recovery/Freeze, Recovery/CommonDen, Recovery/Iterate | | | 131/142 |
| `PFlight` | Recovery/GetRow2, Encoding/Encode2, Machines/LoopInput2 | | | 260/274 |

Many modules use only excerpts of a file (line ranges or declaration ranges); `PROVENANCE.json` records which part is used.

## Mechanical changes

The OpenAI and Mathlib files are written for Lean 4.34.1. The adapter ported them to Lean 4.20.1 and Mathlib `5c0c94b` by fixed textual rewriting. Every rewrite is an exact string or regular-expression substitution written in the adapter; none was made by hand in the output.

1. **Assembly.** Import lines are removed, and the files (or excerpts of them) are concatenated in a fixed order into one module. That module imports the previous module of the chain.
2. **Prelude in `PBase`.** `PBase.lean` begins with three declarations the upstream files need: `List.twoStepInduction`, which the newer Mathlib provides but `5c0c94b` lacks; the structure `Turing.TapePoly` (item 3); and `pairBits`, copied from the upstream `Model.lean`.
3. **`TapePoly`.** Every occurrence of `TM2ComputableInPolyTime` is replaced by `TapePoly`. In the newer Mathlib, `Turing.TM2ComputableInPolyTime` takes encoding functions. In Mathlib `5c0c94b` it takes `FinEncoding` structures. `TapePoly` is the encoding-function version, adapted from `Turing.TM2ComputableInPolyTime` of Mathlib `d13f23b` (`Mathlib/Computability/TuringMachine/Computable.lean`, Apache-2.0): it is the same structure, renamed and without its doc comments. It extends Mathlib's `TM2ComputableAux` with a polynomial `time` and a proof, stated with Mathlib's `TM2OutputsInTime`, that for every input `a` the machine outputs the encoding of `f a` within `time.eval m` steps, where m is the length of the encoded input. The final theorems do not mention `TapePoly`. They state the running time directly with `Turing.TM2OutputsInTime`.
4. **Namespace.** The newer Mathlib defines `EvalsTo` and related definitions in the namespace `StateTransition` (`Mathlib/Computability/StateTransition.lean`); Mathlib `5c0c94b` has them in `Turing`. The adapter deletes the qualifier `StateTransition`.
5. **Renamed lemmas.** A fixed list of names is replaced by their `5c0c94b` equivalents: `dite_eq_left` → `dif_pos`, `dite_eq_right` → `dif_neg`, `ite_eq_left` → `if_pos`, `ite_eq_right` → `if_neg`, `Finset.sum_eq_add_sum_sdiff_singleton_of_mem` → `Finset.sum_eq_add_sum_diff_singleton`.
6. **Surplus `rfl`.** At listed line numbers, a trailing `rfl` is removed, because on Lean 4.20 the preceding `simp` already closes the goal. The adapter asserts that each listed line ends in `rfl` before removing it.
7. **Proof-step edits.** Where a proof step fails on Lean 4.20 or Mathlib `5c0c94b`, the adapter replaces that exact text with a working step. Examples: `field_simp` followed by `ring`; the definition of an extreme subset, which in `5c0c94b` requires both endpoints of a segment; changed lemmas about `Rat`, `Nat.bits` and positive definite matrices. Some edits call helper lemmas named `iris_*`, which are in [../CorrelationClustering/AstraBoxIris.lean](../CorrelationClustering/AstraBoxIris.lean).
8. **Astra's machine files.** Astra's machine fragments were also written against OpenAI's library on Lean 4.34.1 and get the same rewrites. In addition, declarations that the imported `CorrelationClustering.AstraDevice*` modules already provide are removed, and the identifiers `array_prefix`, `idStream` and `query_gate` are renamed with the prefix `adapter_` to avoid clashes.
9. **Axiom reports.** 65 of the 68 modules contain `#print axioms` commands, 2,876 in total, which the adapter used to check the axioms of the declarations. `lake build` prints their results as information messages. Each report lists no axioms or some of `propext`, `Classical.choice` and `Quot.sound`.

**The Bird port.** `PBird.lean` starts with lines 1–5 of `Defs.lean` (the Mathlib copyright notice) and the comment `-- Spec extracted and adapted for Lean 4.20.1`. It then combines Astra's fragments `AstraBird` and `AstraSort` with lines 148–177 of `Defs.lean` and lines 43–46, 82–169 and 185–297 of `Correctness.lean`. The upstream `module` and `public import` header is not used. Lemmas that exist only in the newer Mathlib are replaced by local lemmas from `AstraBird` (for example, `Fin.cons_removeNth_eq_comp_cycleRange_symm` by `bird_cycle` and `Fin.strictMono_cons` by `bird_cons`). One call of the `grind` tactic is replaced by an explicit proof.

**Licence headers.** After the adapter run, and only for this release, the same 10-line comment was put before the first `import` line of each of the 20 modules with OpenAI code. It names the upstream repository, commit, directory and licence, states that the code was changed, and points to this file and to `PROVENANCE.json`. Nothing else in the modules was changed. All 68 machine modules and the two theorem modules were then rebuilt with these headers, with warnings as errors, and the kernel replay was rerun; the library modules do not import the machine modules and were unaffected.

The adapter also rejected any module whose text contains `sorry`, `sorryAx`, `admit`, `axiom` or `native_decide` as a word. After compiling each module it checked that every axiom report listed only the three axioms above.

## PROVENANCE.json

For each module, [PROVENANCE.json](PROVENANCE.json) lists:

- its SHA-256, line count and imports; for the 20 modules with a licence header also `sha256_as_logged_by_adapter`, the SHA-256 of the file without the header, and `licence_header_lines`;
- the upstream files it contains: path relative to the upstream repository, SHA-256, git blob id, the manifest entry that pinned the file, and which part of the file is used;
- the Astra fragments it contains, by name and SHA-256;
- two verbatim-line counts as a cross-check: how many lines of each listed source occur in the module, and how many lines of the module occur in some listed source.

It also records the SHA-256 of the two theorem modules and their relation to Astra's sources: `MinMaxCorrelationClustering.lean` is identical to Astra's `AstraMinMax.lean`, and `MinMaxCorrelationClustering/Eventual.lean` is Astra's `AstraEventual.lean` with `import PMinMax` replaced by `import MinMaxCorrelationClustering`.
