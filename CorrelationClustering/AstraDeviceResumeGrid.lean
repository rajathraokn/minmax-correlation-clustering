import CorrelationClustering.AstraDeviceReadGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ResumePC where
  | start | mask | bit | flags | skip | skipTwo | done
  deriving Fintype

/-- After the continuation, replay the grid to recover the blank flags.
The saved masks and flags can now be consumed. -/
def resumeGrid : Table ResumePC
  | .start, (some b,_,_,_) => some (.start,.pop,.stay,.stay,.push b)
  | .start, _ => some (.mask,.push false,.stay,.stay,.stay)
  | .mask, (_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit, _ => some (.mask,.stay,.stay,.pop,.stay)
  | .mask, _ => some (.flags,.stay,.stay,.pop,.stay)
  | .flags, (_,_,some true,_) => some (.skip,.stay,.stay,.pop,.stay)
  | .skip, _ => some (.skipTwo,.stay,.stay,.pop,.stay)
  | .skipTwo, _ => some (.flags,.stay,.stay,.pop,.stay)
  | .flags, _ => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem resume_mask (a t z v : Tape) :
    drive resumeGrid (a.length+1) (.start,a,t,z,v) = some (.mask,[false],t,z,a.reverse ++ v) := by
  induction a generalizing v with
  | nil => rfl
  | cons c a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (c::v)

#print axioms resume_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem resume_skip (a t x z v : Tape) :
    drive resumeGrid (2*x.length+1) (.mask,a,t,protect x z,v) = some (.flags,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih

#print axioms resume_skip
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem resume_flags (xs : List (Fin n)) (b u : Fin n → Bool) (a t z v : Tape) :
    Stops resumeGrid (.flags,a,t,framed (fun c => [b c,u c]) xs ++ z,v)
      (.done,a,t,z,v) (3*xs.length+1) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1 = 3*xs.length+1+3 by omega]
    exact ⟨ih.1,rfl⟩

#print axioms resume_flags
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
