import CorrelationClustering.AstraDeviceHeavyBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive HeaderPC where
  | start | width | bit | mask | take | rest | send | mark | done
  deriving Fintype

/-- Preserve the record stream for gridCall. Its header alone supplies
both the mark width and U, which the caller needs after gridCall. -/
def heavyHeader : Table HeaderPC
  | .start, _ => some (.width,.stay,.stay,.push false,.stay)
  | .width, (some true,_,_,_) => some (.bit,.pop,.push true,.push true,.stay)
  | .bit, (some b,_,_,_) => some (.width,.pop,.push b,.push true,.stay)
  | .width, _ => some (.mask,.pop,.push false,.stay,.stay)
  | .mask, (some true,_,_,_) => some (.take,.pop,.push true,.stay,.stay)
  | .take, (some b,_,_,_) => some (.mask,.pop,.push b,.stay,.push b)
  | .mask, _ => some (.rest,.pop,.push false,.stay,.stay)
  | .rest, (some b,_,_,_) => some (.rest,.pop,.push b,.stay,.stay)
  | .rest, _ => some (.send,.push false,.stay,.stay,.stay)
  | .send, (_,some b,_,_) => some (.mark,.push b,.pop,.stay,.stay)
  | .mark, _ => some (.send,.push true,.stay,.stay,.stay)
  | .send, _ => some (.done,.stay,.push false,.push false,.push false)
  | _, _ => none

theorem header_width (x a t z v : Tape) :
    drive heavyHeader (2*x.length+1) (.width,protect x a,t,z,v) =
      some (.mask,a,(protect x []).reverse ++ t,unary (2*x.length) ++ z,v) := by
  induction x generalizing t z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1) = 2*x.length+2 by omega,
      show protect (b::x) [] = true::b::protect x [] by rfl,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      unary,List.replicate_add,List.append_assoc (List.replicate _ _)]
    exact ih (b::true::t) (true::true::z)

#print axioms header_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem header_mask (x a t z v : Tape) :
    drive heavyHeader (2*x.length+1) (.mask,protect x a,t,z,v) =
      some (.rest,a,(protect x []).reverse ++ t,z,x.reverse ++ v) := by
  induction x generalizing t v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,
      show protect (b::x) [] = true::b::protect x [] by rfl,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.reverse_cons,List.append_assoc x.reverse,List.singleton_append]
    exact ih (b::true::t) (b::v)

#print axioms header_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem header_rest (x y z v : Tape) :
    drive heavyHeader (x.length+1) (.rest,x,y,z,v) =
      some (.send,[false],x.reverse ++ y,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms header_rest
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem header_send (x y z v : Tape) :
    Stops heavyHeader (.send,protect y [],x,z,v)
      (.done,protect (x.reverse ++ y) [],[false],false::z,false::v) (2*x.length+1) := by
  induction x generalizing y with
  | nil => exact ⟨rfl,rfl⟩
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (d::y)).1,rfl⟩

#print axioms header_send
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
