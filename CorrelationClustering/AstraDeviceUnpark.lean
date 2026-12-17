import CorrelationClustering.AstraDeviceParkRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive UnparkPC where
  | mask | bit | data | readBit | done
  deriving Fintype

def unparkLeaf : Table UnparkPC
  | .mask, (_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit, (_,some b,_,_) => some (.mask,.push b,.pop,.stay,.stay)
  | .mask, (_,some false,_,_) => some (.data,.stay,.pop,.stay,.stay)
  | .data, (_,some true,_,_) => some (.readBit,.stay,.pop,.stay,.stay)
  | .readBit, (_,some b,_,_) => some (.data,.stay,.pop,.push b,.stay)
  | .data, (_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

theorem unpark_mask (x a t z v : Tape) :
    drive unparkLeaf (2*x.length+1) (.mask,a,protect x t,z,v) =
      some (.data,x.reverse ++ a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      List.reverse_cons,List.append_assoc]
    exact ih (b::a)

#print axioms unpark_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem unpark_data (x a t z v : Tape) :
    Stops unparkLeaf (.data,a,protect x t,z,v)
      (.done,a,t,x.reverse ++ z,v) (2*x.length+1) := by
  induction x generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::z)).1,rfl⟩

#print axioms unpark_data
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def unparkTime (a z : Tape) := 2*a.length+1+(2*z.length+1)

theorem unpark_run (a t z v : Tape) :
    Stops unparkLeaf (.mask,[],parked a t z,[],v)
      (.done,a,t,z,v) (unparkTime a z) := by
  have p := unpark_mask a.reverse [] (protect z.reverse t) [] v
  have q := unpark_data z.reverse a t [] v
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at p q
  exact stops_after p q

#print axioms unpark_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
