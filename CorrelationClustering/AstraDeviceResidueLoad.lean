import CorrelationClustering.AstraDeviceResidueRecord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive LoadLimitPC where
  | start | read | digit | done
  deriving Fintype

def loadLimit : Table LoadLimitPC
  | .start,_ => some (.read,.stay,.stay,.stay,.push false)
  | .read,(_,_,some true,_) => some (.digit,.stay,.stay,.pop,.stay)
  | .digit,(_,_,some b,_) => some (.read,.push b,.stay,.pop,.stay)
  | .read,(_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _,_ => none

theorem limit_load (x a t z v : Tape) :
    drive loadLimit (2*x.length+1) (.read,a,t,protect x z,v) =
      some (.done,x.reverse ++ a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 2*x.length+1+1+1 by omega]
    exact ih (b::a)

def limitFeed (q : RadiusQuery) (z : Tape) :=
  protect (columnTape (radiusBase q) []).reverse z

def limitControl (q : RadiusQuery) (t : Tape) :=
  unary q.2.natAbs ++ false::productTail q t

theorem limit_stage (q : RadiusQuery) (a t z v : Tape) :
    Stops loadLimit (.start,a,limitControl q t,limitFeed q z,v)
      (.done,productInput q a t z v) (2*(3*radiusWidth q+1)+2) := by
  have eq (xs : Columns) : columnTape xs [] ++ a = columnTape xs a := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨x,y⟩ := p
      simp only [columnTape,List.cons_append,ih]
  have h := limit_load (columnTape (radiusBase q) []).reverse a (limitControl q t) z (false::v)
  rw [List.reverse_reverse,eq,List.length_reverse,column_length,(radius_base q).1,List.length_nil,
    Nat.add_zero] at h
  exact ⟨h,rfl⟩

def limitCycle := seqTable loadLimit buildLimit (fun _ => .inl (.loop (false,false)))

def limitFee (q : RadiusQuery) := 2*(3*radiusWidth q+1)+2+1+productTime q

theorem limit_cycle (q : RadiusQuery) (a t z v : Tape) :
    Stops limitCycle (.inl .start,a,limitControl q t,limitFeed q z,v)
      (.inr (.inr .done),radiusRecord q a,t,z,v) (limitFee q) := by
  exact seq_stops (q := buildLimit) (fun _ => .inl (.loop (false,false)))
    (limit_stage q a t z v) (build_limit q a t z v)

#print axioms limit_load
#print axioms limit_stage
#print axioms limit_cycle
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
