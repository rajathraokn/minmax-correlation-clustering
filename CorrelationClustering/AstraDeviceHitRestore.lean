import CorrelationClustering.AstraDeviceHitScale

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive HitRestorePC where
  | labels | matrix | entry | scale | digit | tail | digits | rows | done
  deriving Fintype

/-- Recover the two inputs consumed by the first matrix pass. The
suffix and returned labels stay on stack three in reverse order. -/
def hitRestore : Table HitRestorePC
  | .labels, (_,_,_,some b) => some (.labels,.stay,.stay,.push b,.pop)
  | .labels, (_,_,_,none) => some (.matrix,.stay,.stay,.stay,.stay)
  | .matrix, (_,some true,_,_) => some (.entry,.stay,.pop,.stay,.stay)
  | .entry, (_,some b,_,_) => some (.matrix,.push b,.pop,.stay,.stay)
  | .matrix, (_,some false,_,_) => some (.scale,.stay,.pop,.stay,.stay)
  | .scale, (_,some true,_,_) => some (.digit,.stay,.pop,.stay,.stay)
  | .digit, (_,some b,_,_) => some (.scale,.stay,.pop,.stay,.push b)
  | .scale, (_,some false,_,_) => some (.tail,.stay,.pop,.stay,.stay)
  | .tail, (_,some b,_,_) => some (.tail,.stay,.pop,.push b,.stay)
  | .tail, (_,none,_,_) => some (.digits,.stay,.stay,.stay,.stay)
  | .digits, (_,_,_,some b) => some (.digits,.stay,.push b,.stay,.pop)
  | .digits, (_,_,_,none) => some (.rows,.stay,.stay,.stay,.stay)
  | .rows, (some b,_,_,_) => some (.rows,.pop,.stay,.stay,.push b)
  | .rows, (none,_,_,_) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem hit_labels (a t z v : Tape) :
    drive hitRestore (v.length+1) (.labels,a,t,z,v) =
      some (.matrix,a,t,v.reverse ++ z,[]) := by
  induction v generalizing z with
  | nil => rfl
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::z)

#print axioms hit_labels
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_matrix_in (x a t z v : Tape) :
    drive hitRestore (2*x.length+1) (.matrix,a,protect x t,z,v) =
      some (.scale,x.reverse ++ a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      List.reverse_cons,List.append_assoc]
    exact ih (b::a)

#print axioms hit_matrix_in
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_digits_in (x a t z v : Tape) :
    drive hitRestore (2*x.length+1) (.scale,a,protect x t,z,v) =
      some (.tail,a,t,z,x.reverse ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      List.reverse_cons,List.append_assoc]
    exact ih (b::v)

#print axioms hit_digits_in
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
