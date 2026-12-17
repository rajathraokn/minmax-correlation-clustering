import CorrelationClustering.AstraDeviceJobScan

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def jobEnd (n : ℕ) (h : Bool) := if h then 2*n+2 else 1

theorem job_decide (h : Bool) (P : Finset (Fin n)) (a t z v : Tape) :
    drive jobMachine (jobEnd n h) (.back h,a,protect (packedMask P) t,z,false::v) =
      some (.start,a,(if h then t else true::protect (packedMask P) t),z,v) := by
  cases h with
  | false => rfl
  | true =>
    have r := job_drop (packedMask P) a t z v
    rw [show (packedMask P).length = n by simp [packedMask]] at r
    exact r

#print axioms job_decide
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def jobStepTime (P : Finset (Fin n)) (ps : List (Finset (Fin n))) :=
  6*n+3+(ps.length*(9*n+5)+1+jobEnd n (decide (P ∈ ps)))

theorem job_step (P : Finset (Fin n)) (ps acc : List (Finset (Fin n))) (a t z v : Tape) :
    drive jobMachine (jobStepTime P ps) (.start,maskJobs (P::ps) a,maskJobs acc t,z,v) =
      some (.start,maskJobs ps a,maskJobs (if P ∈ ps then acc else P::acc) t,z,v) := by
  have r := job_load (packedMask P) (maskJobs ps a) (maskJobs acc t) z v
  rw [show (packedMask P).length = n by simp [packedMask]] at r
  have g := job_scan false P ps a (maskJobs acc t) z (false::v)
  rw [Bool.false_or] at g
  rw [jobStepTime,maskJobs,drive_join _ r,drive_join _ g,job_decide]
  by_cases h : P ∈ ps <;> simp [h,maskJobs]

#print axioms job_step
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def jobTime : List (Finset (Fin n)) → ℕ
  | [] => 1
  | P::ps => jobStepTime P ps + jobTime ps

/-- Only the last occurrence survives. The output order is exactly
the one consumed by childMasks, including when a job is empty. -/
theorem job_dedup (ps acc : List (Finset (Fin n))) (a t z v : Tape) :
    Stops jobMachine (.start,maskJobs ps a,maskJobs acc t,z,v)
      (.done,a,maskJobs (ps.dedup.reverse ++ acc) t,z,v) (jobTime ps) := by
  induction ps generalizing acc with
  | nil => simp only [List.dedup_nil,List.reverse_nil,List.nil_append,jobTime]; exact ⟨rfl,rfl⟩
  | cons P ps ih =>
    rw [jobTime]
    apply stops_after (job_step P ps acc a t z v)
    by_cases h : P ∈ ps
    · rw [if_pos h,List.dedup_cons_of_mem h]; exact ih acc
    · rw [if_neg h,List.dedup_cons_of_notMem h,List.reverse_cons,List.append_assoc]
      exact ih (P::acc)

#print axioms job_dedup
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
