import CorrelationClustering.AstraBuildIndex
import CorrelationClustering.AstraMemoryRun
import CorrelationClustering.AstraRipple

namespace CorrelationClustering.Astra.Exec
open Bits.Counter
variable {n : ℕ}

def phaseWork (G : SignedGraph (Fin n)) (r : ℕ) :=
  (vertexRun G r).2 + pivotTransfers G r + (transferIndices G r).2 + allStates G r

theorem phaseWork_eq (G : SignedGraph (Fin n)) (r : ℕ) :
    phaseWork G r = memoryWork G r + (buildIndices G r).2 := by
  simp only [phaseWork,transferIndices_spec,memoryWork,storeWork]
  omega

theorem phaseWork_le (G : SignedGraph (Fin n)) (r : ℕ) :
    phaseWork G r ≤ (n+524288)^(4445*r+22235) := by
  have two : 2 ≤ n+524288 := by omega
  rw [phaseWork_eq,memoryWork]
  have sum := Rate.plus two (Rate.plus two (storeWork_le G r) (allStates_le G r))
    (buildIndices_spec G r).2
  exact sum.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- Reserve the original events, the counter positions touched while
incrementing, and a final pass over the binary output. -/
def controlWork (G : SignedGraph (Fin n)) (r : ℕ) := phaseWork G r * 4

theorem controlWork_le (G : SignedGraph (Fin n)) (r : ℕ) :
    controlWork G r ≤ (n+524288)^(4445*r+22236) := by
  rw [show 4445*r+22236 = 4445*r+22235+1 by omega,pow_succ]
  exact Nat.mul_le_mul (phaseWork_le G r) (by omega)

theorem counted_run (G : SignedGraph (Fin n)) (r : ℕ) {k : ℕ} (h : k ≤ phaseWork G r) :
    let z := count k []
    value z.1 = k ∧ k+z.2+z.1.length ≤ controlWork G r := by
  obtain ⟨eq,le⟩ := count_bound k
  unfold controlWork
  exact ⟨eq,by omega⟩

theorem control_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := vertexRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → controlWork G r ≤ n^(800320*⌈1/ε⌉₊)) := by
  intro r z
  exact ⟨(vertexRun_fin G ε he q).1,fun hn =>
    (controlWork_le G r).trans (remove_offset hn ε he 4445 22236)⟩

#print axioms counted_run
#print axioms control_fin
end CorrelationClustering.Astra.Exec
