import Polylog.GeneralRun

/-! The same program and clock work on all input words. Every stack, including
the internal ones, stores bits. The two guarantees below apply to its output
on each feasible graph, with a bound on the same clock in graph parameters. -/

namespace Polylog.Exact.Output
open Compile OAI.MetricKMedianRecovery.BitMachine Turing Polynomial
open UnitBox (Word)

theorem binary_algorithm (ε : ℝ) (he : 0 < ε) :
    ∃ (p : Program) (run : Word → Word) (P : Polynomial ℕ) (C d : ℕ), 0 < C ∧
      (∀ w : Word, Nonempty (TM2OutputsInTime p.machine w (some (run w)) (P.eval w.length))) ∧
      ∀ (V : Type) [LinearOrder V] (G : Graph V) [DecidableRel G.hard],
        (∀ u ∈ G.verts, ¬ G.hard u u) →
        let w := graph (Induced.name G) G
        P.eval w.length ≤ C * (G.verts.card + weightBits G + 1)^d ∧
        Correct G ε (run w) ∧ Competitive G ε (run w) := by
  obtain ⟨run,⟨machine⟩,ok⟩ := approximation ε he
  let P := machine.time
  refine ⟨machine.program,run,P,(P.eval 1 + 1) * 64^P.natDegree,3*P.natDegree,
    by positivity,fun w => ⟨machine.outputs w⟩,?_⟩
  intro V ord G rel apart
  have correct := ok V G ((feasible_iff_no_loops G).mpr apart)
  exact ⟨graph_clock G P,correct,competitive_of_correct correct⟩

end Polylog.Exact.Output
