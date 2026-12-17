import CorrelationClustering.AstraDeviceJobDedup

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem job_cost (ps : List (Finset (Fin n))) (h : ps.length ≤ n) :
    jobTime ps ≤ ps.length*(8*n+6+n*(9*n+5))+1 := by
  induction ps with
  | nil => simp [jobTime]
  | cons P ps ih =>
    rw [List.length_cons] at h
    have le : ps.length ≤ n := by omega
    have r := ih le
    have b := Nat.mul_le_mul_right (9*n+5) le
    have e : jobEnd n (decide (P ∈ ps)) ≤ 2*n+2 := by unfold jobEnd; split <;> omega
    rw [jobTime,jobStepTime,List.length_cons,Nat.succ_mul ps.length]
    omega

#print axioms job_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem job_budget (hn : 0 < n) (ps : List (Finset (Fin n))) (h : ps.length ≤ n) :
    jobTime ps + 1 ≤ passBudget n := by
  have cap := (job_cost ps h).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right (8*n+6+n*(9*n+5)) h) 1)
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms job_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem job_packed (ps : List (Finset (Fin n))) (h : ps.length ≤ n) (a t z v : Tape) :
    Stops jobMachine (.start,maskJobs ps a,false::t,z,v)
      (.done,a,maskJobs (packedDistinct ps).1.reverse t,z,v) (jobTime ps) := by
  have all : ∀ i, i ∈ List.finRange n := fun i => List.mem_finRange i
  have len : ps.length ≤ (List.finRange n).length := by simpa using h
  have r := job_dedup ps [] a t z v
  rw [List.append_nil] at r
  rw [(packedDistinct_spec all ps len).1,(distinct_spec ps).1]
  exact r

#print axioms job_packed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
