import CorrelationClustering.AstraDeviceJobCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem job_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    (sourceJobs xs grid.1.2 grid.2).1.length ≤ n := by
  intro xs grid
  have all : ∀ i, i ∈ xs := fun i => List.mem_finRange i
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n) get S m u L k M
  exact (congrArg List.length eq).le.trans (jl.trans List.length_finRange.le)

#print axioms job_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def jobInput (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (raw : List (Finset (Fin n))) (w : Tape) :=
  (maskJobs raw (unary n),false::protect (maskRemainder U w) (scaleTape Z),wordBits (n := n) none,
    protect (blocksFeed (passBlocks ps) [false]).reverse (matrixInput read))

theorem job_input (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (raw : List (Finset (Fin n))) (w : Tape) (len : raw.length ≤ n) :
    Stops jobMachine (.start,jobInput read Z ps U raw w)
      (.done,maskStart read Z ps U (packedDistinct raw).1 w) (jobTime raw) := by
  exact job_packed raw len _ _ _ _

#print axioms job_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
