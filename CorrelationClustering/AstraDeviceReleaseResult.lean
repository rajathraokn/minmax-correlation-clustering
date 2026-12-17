import CorrelationClustering.AstraDeviceChildFromSingle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Direct halt after the last pop adapted from Claude Code Opus 5.5 xhigh. -/

inductive ReleasePC where
  | scan | bit | back
  deriving Fintype, DecidableEq

def releaseResult : Table ReleasePC
  | .scan,(_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit,(_,_,some b,_) => some (.scan,.push b,.stay,.pop,.stay)
  | .scan,(_,_,some false,_) => some (.back,.stay,.stay,.pop,.stay)
  | .back,(some b,_,_,_) => some (.back,.pop,.push b,.stay,.stay)
  | _,_ => none

theorem release_scan (x a t z v : Tape) :
    drive releaseResult (2*x.length+1) (.scan,a,t,protect x z,v) =
      some (.back,x.reverse ++ a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih (b::a)

theorem release_back (x t z v : Tape) :
    drive releaseResult x.length (.back,x,t,z,v) =
      some (.back,[],x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ih (b::t)

theorem release_result (x t z v : Tape) :
    Stops releaseResult (.scan,[],t,protect x z,v)
      (.back,[],x ++ t,z,v) (3*x.length+1) := by
  have h := release_scan x [] t z v
  have g := release_back x.reverse t z v
  rw [List.append_nil] at h
  rw [List.length_reverse,List.reverse_reverse] at g
  rw [show 3*x.length+1 = (2*x.length+1)+x.length by omega]
  exact ⟨(drive_join releaseResult h _).trans g,rfl⟩

#print axioms release_scan
#print axioms release_back
#print axioms release_result
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
