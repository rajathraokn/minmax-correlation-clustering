import CorrelationClustering.AstraDeviceResumeGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def decisionOut (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z v : Tape) : Four Tape :=
  ((packedMask Q).reverse,gridTape f,protect (packedMask H) (splitFlags U f b ++ heavyWidth n z),v)

theorem resume_start (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z v : Tape) :
    Stops resumeGrid (.start,decisionOut Q H U f b z v)
      (.done,[false],gridTape f,heavyWidth n z,packedMask Q ++ v) (6*n+3) := by
  have r := resume_mask (packedMask Q).reverse (gridTape f)
    (protect (packedMask H) (splitFlags U f b ++ heavyWidth n z)) v
  have g := resume_skip [false] (gridTape f) (packedMask H)
    (splitFlags U f b ++ heavyWidth n z) (packedMask Q ++ v)
  have h := resume_flags (List.finRange n) (fun c => decide (f c = b)) (maskBit U)
    [false] (gridTape f) (heavyWidth n z) (packedMask Q ++ v)
  rw [List.reverse_reverse,List.length_reverse,show (packedMask Q).length = n by simp [packedMask]] at r
  rw [show (packedMask H).length = n by simp [packedMask]] at g
  rw [List.length_finRange] at h
  rw [show 6*n+3 = n+1+(2*n+1+(3*n+1)) by omega]
  exact stops_after r (stops_after g h)

#print axioms resume_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def takeGrid := seqTable resumeGrid gridIntake (fun _ => HeavyPC.next)

theorem resume_run (Q H U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (z v : Tape) :
    Stops takeGrid (.inl .start,decisionOut Q H U f b z v)
      (.inr .undo,recordsBack f Q (List.finRange n) [false],[false],false::heavyWidth n z,v)
      (6*n+3+1+(intakeCost f (List.finRange n)+1)) := by
  have h := cut_list f Q (List.finRange n) [false] [] z v
  rw [List.append_nil] at h
  exact seq_stops (q := gridIntake) (fun _ => HeavyPC.next) (resume_start Q H U f b z v) h

#print axioms resume_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
