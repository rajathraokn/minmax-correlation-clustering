import PFlight

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic UnitBox
open LP Mix Words History

theorem flight_exact : DetSolver RationalMatrix.determinantWords :=
  fun A => RationalMatrix.determinantWords_encode A

noncomputable def astraMachine (r : ℕ) :=
  (Composition.program (gemFront (jewelProgram RationalMatrix.determinantWords_computes) r)
    (relayMachine r)).machine

noncomputable def astraTime :=
  (gemTime (jewelProgram RationalMatrix.determinantWords_computes) + relayTime) +
    (handoffPrefixTime + clockTime)

/-- A single deterministic bit machine for each depth. The degree of astraTime
is independent of the graph and the approximation parameter. -/
theorem astra_runtime {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ∃ t ≤ ((clockStages r+3)*astraTime.eval 678) *
        n^(800360*⌈1/δ⌉₊*(14*astraTime.natDegree)),
      Nonempty (Turing.TM2OutputsInTime (astraMachine r)
        (flareInput G) (some (twigIds (barkVec (vectorLabels a.1)))) t)) :=
  jewel_pipeline RationalMatrix.determinantWords_computes flight_exact G ε he q

end CorrelationClustering.Astra.Exec.Bits.Radial.Device

#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.flight_exact
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.astraMachine
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.astraTime
#print axioms CorrelationClustering.Astra.Exec.Bits.Radial.Device.astra_runtime
