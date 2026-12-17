import CorrelationClustering.AstraDevicePackedClass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive CopyPC where
  | loop | copy | mark | back | emit | clear
  deriving Fintype

/-- Stack three holds the reversed centre code. A unary count on
stack four controls the number of copies. Stack two is temporary
storage above the preserved row table. -/
def copier : Table CopyPC
  | .loop, (_,_,_,some true) => some (.copy,.push false,.push false,.stay,.pop)
  | .loop, _ => some (.clear,.stay,.stay,.stay,.pop)
  | .copy, (_,_,some b,_) => some (.mark,.push b,.push b,.pop,.stay)
  | .copy, _ => some (.back,.stay,.stay,.stay,.stay)
  | .mark, _ => some (.copy,.push true,.push true,.stay,.stay)
  | .back, (_,some true,_,_) => some (.emit,.stay,.pop,.stay,.stay)
  | .back, _ => some (.loop,.push true,.pop,.stay,.stay)
  | .emit, (_,some b,_,_) => some (.back,.stay,.pop,.push b,.stay)
  | .clear, (_,_,some _,_) => some (.clear,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem copy_bits (x y a t v : Tape) :
    drive copier (2*x.length+1) (.copy,protect y a,protect y t,x,v) =
      some (.back,protect (x.reverse ++ y) a,protect (x.reverse ++ y) t,[],v) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms copy_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem copy_back (x a t z v : Tape) :
    drive copier (2*x.length+1) (.back,a,protect x t,z,v) =
      some (.loop,true::a,t,x.reverse ++ z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::z)

#print axioms copy_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem copy_one (x a t v : Tape) :
    drive copier (4*x.length+3) (.loop,a,t,x.reverse,true::v) =
      some (.loop,true::protect x a,t,x.reverse,v) := by
  have h := copy_bits x.reverse [] a t v
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  have g := copy_back x (protect x a) t [] v
  rw [List.append_nil] at g
  rw [show 4*x.length+3 = (2*x.length+1+(2*x.length+1))+1 by omega]
  change drive copier (2*x.length+1+(2*x.length+1)) (.copy,protect [] a,protect [] t,x.reverse,v) = _
  rw [drive_join _ h]
  exact g

#print axioms copy_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
