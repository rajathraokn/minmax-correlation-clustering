import CorrelationClustering.AstraDeviceReclaimRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem reclaim_state (a t z v : Tape) :
    drive reclaim (z.length+1) (.state,a,t,z,v) = some (.back,a,z.reverse ++ t,[],v) := by
  induction z generalizing t with
  | nil => rfl
  | cons b z ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact ih (b::t)

#print axioms reclaim_state
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem reclaim_back (a t v : Tape) :
    Stops reclaim (.back,a,t,[],v) (.done,[],t,[],a.reverse ++ v) (a.length+1) := by
  induction a generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b a ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::v)).1,rfl⟩

#print axioms reclaim_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def reclaimTime (rows : BitRows n) (ids : List (Fin n)) (z : Tape) :=
  (keyIndex rows []).length+(writtenIds ids []).length+
    (1+(z.length+1)+((writtenIds ids []).length+1))

theorem reclaim_run (rows : BitRows n) (ids : List (Fin n)) (z : Tape)
    (len : rows.length = ids.length) :
    Stops reclaim (.next,[],keyIndex rows [],writtenIds ids z.reverse,[])
      (.done,[],z,[],writtenIds ids []) (reclaimTime rows ids z) := by
  have h := reclaim_rows rows ids.reverse [] z.reverse [] (by simpa using len)
  rw [reclaim_written,reclaim_written,List.append_nil] at h
  have g := reclaim_state (writtenIds ids []).reverse [] z.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  have f := reclaim_back (writtenIds ids []).reverse z []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at f
  refine ⟨?_,rfl⟩
  rw [reclaimTime,drive_join _ h,Nat.add_assoc 1,Nat.add_comm 1]
  change drive reclaim (z.length+1+((writtenIds ids []).length+1))
    (.state,(writtenIds ids []).reverse,[],z.reverse,[]) = _
  rw [drive_join _ g]
  exact f.1

#print axioms reclaim_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem reclaim_time (rows : BitRows n) (ids : List (Fin n)) (z : Tape) :
    reclaimTime rows ids z ≤
      2*tapeSize ((),[],keyIndex rows [],writtenIds ids z.reverse,[])+3 := by
  simp only [reclaimTime,tapeSize,written_length,List.length_reverse,List.length_nil]
  omega

#print axioms reclaim_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
