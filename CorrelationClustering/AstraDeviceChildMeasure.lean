import CorrelationClustering.AstraDeviceBottomLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive MeasurePC where
  | count | bit | restore | width | copy | back | done
  deriving Fintype

/-- Count the protected labels, move them to the caller's stack and
measure one label. No dimension or width field is needed. -/
def measureIds : Table MeasurePC
  | .count, (_,_,_,some true) => some (.bit,.stay,.stay,.push true,.pop)
  | .bit, (_,_,_,some b) => some (.count,.stay,.stay,.push b,.pop)
  | .count, (_,_,_,some false) => some (.count,.push true,.stay,.push false,.pop)
  | .count, (_,_,_,none) => some (.restore,.stay,.stay,.stay,.stay)
  | .restore, (_,_,some b,_) => some (.restore,.stay,.push b,.pop,.stay)
  | .restore, (_,_,none,_) => some (.width,.stay,.stay,.stay,.stay)
  | .width, (_,some true,_,_) => some (.copy,.stay,.pop,.push false,.push true)
  | .copy, (_,some b,_,_) => some (.width,.stay,.pop,.stay,.push b)
  | .width, (_,some false,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,_,some b) => some (.back,.stay,.push b,.stay,.pop)
  | .back, (_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem child_measure (x a t z v : Tape) :
    drive measureIds (2*x.length+1) (.count,a,t,z,protect x v) =
      some (.count,true::a,t,(protect x []).reverse ++ z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    change _ = some (_,_,_,(true::b::protect x []).reverse ++ z,_)
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ih (b::true::z)

#print axioms child_measure
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_count (xs : List (Fin n)) (a t z : Tape) :
    drive measureIds (xs.length*(2*labelWidth n+1)+1) (.count,a,t,z,idStream xs []) =
      some (.restore,unary xs.length ++ a,t,(idStream xs []).reverse ++ z,[]) := by
  induction xs generalizing a z with
  | nil => rw [List.length_nil,zero_mul]; rfl
  | cons i xs ih =>
    let x := wordBits (some i)
    have g := child_measure x a t z (idStream xs [])
    rw [show x.length = labelWidth n from field_length _ _] at g
    have e : protect x (idStream xs []) = protect x [] ++ idStream xs [] := by
      simp only [protect,List.append_nil]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _),Nat.add_assoc,idStream,e,
      List.reverse_append,List.append_assoc,show unary (xs.length+1) ++ a =
        unary xs.length ++ (true::a) by simp [unary,List.replicate_add,List.append_assoc]]
    rw [← e]
    exact (drive_join _ g _).trans (ih _ _)

#print axioms child_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_restore (a t z : Tape) :
    drive measureIds (z.length+1) (.restore,a,t,z,[]) =
      some (.width,a,z.reverse ++ t,[],[]) := by
  induction z generalizing t with
  | nil => rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::t)

#print axioms child_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
