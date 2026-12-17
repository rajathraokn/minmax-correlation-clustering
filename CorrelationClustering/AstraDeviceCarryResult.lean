import CorrelationClustering.AstraDeviceChildFromSingle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- Final simultaneous pops adapted from Claude Code Fable 5.2 xhigh. -/

inductive CarryPC where
  | start | copy | tag | back | bit | flag | done
  deriving Fintype, DecidableEq

def carryResult : Table CarryPC
  | .start,(_,some true,_,_) => some (.copy,.stay,.pop,.stay,.stay)
  | .copy,(_,some b,_,_) => some (.tag,.push b,.pop,.stay,.stay)
  | .tag,_ => some (.start,.push true,.stay,.stay,.stay)
  | .start,(_,some false,_,_) => some (.back,.stay,.pop,.stay,.stay)
  | .back,(some true,_,_,_) => some (.bit,.pop,.stay,.stay,.stay)
  | .bit,(some b,_,_,_) => some (.flag,.pop,.stay,.push b,.stay)
  | .flag,_ => some (.back,.stay,.stay,.push true,.stay)
  | .back,(some false,_,_,_) => some (.done,.pop,.stay,.stay,.pop)
  | _,_ => none

theorem carry_scan (x y a t z v : Tape) :
    drive carryResult (3*x.length+1) (.start,protect y a,protect x t,z,v) =
      some (.back,protect (x.reverse ++ y) a,t,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem carry_back (x y a t z v : Tape) :
    drive carryResult (3*x.length+1) (.back,protect x a,t,protect y z,false::v) =
      some (.done,a,t,protect (x.reverse ++ y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(x.length+1)+1 = 3*x.length+1+1+1+1 by omega]
    exact ih (b::y)

theorem carry_result (x a t z v : Tape) :
    Stops carryResult (.start,false::a,protect x t,false::z,false::v)
      (.done,a,t,protect x z,v) (6*x.length+2) := by
  have h := carry_scan x [] a t (false::z) (false::v)
  have g := carry_back x.reverse [] a t z v
  rw [List.append_nil] at h
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  rw [show 6*x.length+2 = (3*x.length+1)+(3*x.length+1) by omega]
  exact ⟨(drive_join carryResult h _).trans g,rfl⟩

#print axioms carry_scan
#print axioms carry_back
#print axioms carry_result
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
