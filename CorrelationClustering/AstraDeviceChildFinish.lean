import CorrelationClustering.AstraDeviceChildRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive EndPC where
  | erase | child | emit | label | save | back | done
  deriving Fintype

/-- Release the unused table. Restore both fields to their low-bit-first
order on the first two stacks and leave both scratch stacks empty. -/
def endEntry : Table EndPC
  | .erase, (_,some _,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, _ => some (.child,.stay,.stay,.pop,.pop)
  | .child, (some true,_,_,_) => some (.emit,.pop,.stay,.stay,.stay)
  | .emit, (some b,_,_,_) => some (.child,.pop,.push b,.stay,.stay)
  | .child, _ => some (.label,.pop,.stay,.stay,.stay)
  | .label, (_,_,some true,_) => some (.save,.stay,.stay,.pop,.stay)
  | .save, (_,_,some b,_) => some (.label,.stay,.stay,.pop,.push b)
  | .label, _ => some (.back,.stay,.stay,.pop,.stay)
  | .back, (_,_,_,some b) => some (.back,.push b,.stay,.stay,.pop)
  | .back, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem child_erase (x t z : Tape) :
    drive endEntry (t.length+1) (.erase,x,t,false::z,[false]) = some (.child,x,[],z,[]) := by
  induction t with
  | nil => rfl
  | cons _ t ih => exact ih

#print axioms child_erase
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_emit (x y z : Tape) :
    drive endEntry (2*x.length+1) (.child,protect x [],y,z,[]) =
      some (.label,[],x.reverse ++ y,z,[]) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms child_emit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_save (y z v : Tape) :
    drive endEntry (2*z.length+1) (.label,[],y,protect z [],v) =
      some (.back,[],y,[],z.reverse ++ v) := by
  induction z generalizing v with
  | nil => rfl
  | cons b z ih =>
    rw [List.length_cons,show 2*(z.length+1)+1 = (2*z.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

#print axioms child_save
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_return (x y v : Tape) :
    Stops endEntry (.back,x,y,[],v) (.done,v.reverse ++ x,y,[],[]) (v.length+1) := by
  induction v generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (b::x)).1,rfl⟩

#print axioms child_return
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem end_entry (x y t : Tape) :
    Stops endEntry (.erase,protect y.reverse [],t,false::protect x [],[false])
      (.done,x,y,[],[]) (t.length+2*y.length+3*x.length+4) := by
  have a := child_erase (protect y.reverse []) t (protect x [])
  have b := child_emit y.reverse [] (protect x [])
  have c := child_save y x []
  have d := child_return [] y x.reverse
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at b c d
  rw [show t.length+2*y.length+3*x.length+4 =
    t.length+1+(2*y.length+1+(2*x.length+1+(x.length+1))) by omega]
  exact stops_after a (stops_after b (stops_after c d))

#print axioms end_entry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
