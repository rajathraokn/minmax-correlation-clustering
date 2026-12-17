import CorrelationClustering.AstraDeviceCraftSource

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive AddressPC where
  | start | next | mark | copy | bit | tag | first | read | flag | second | take | push | done
  deriving Fintype

/-- Turn each counter address into an identity row. The same address
serves as key and value, so both copies are made during one read. -/
def addressTable : Table AddressPC
  | .start, (_,_,_,some true) => some (.start,.push true,.stay,.stay,.pop)
  | .start, _ => some (.next,.stay,.push false,.stay,.pop)
  | .next, (some true,_,_,_) => some (.mark,.pop,.push true,.stay,.stay)
  | .mark, _ => some (.copy,.push false,.push true,.push false,.stay)
  | .copy, (_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit, (_,_,_,some b) => some (.tag,.push b,.stay,.push b,.pop)
  | .tag, _ => some (.copy,.push true,.stay,.push true,.stay)
  | .copy, _ => some (.first,.stay,.stay,.stay,.pop)
  | .first, (some true,_,_,_) => some (.read,.pop,.stay,.stay,.stay)
  | .read, (some b,_,_,_) => some (.flag,.pop,.push b,.stay,.stay)
  | .flag, _ => some (.first,.stay,.push true,.stay,.stay)
  | .first, _ => some (.second,.pop,.stay,.stay,.stay)
  | .second, (_,_,some true,_) => some (.take,.stay,.stay,.pop,.stay)
  | .take, (_,_,some b,_) => some (.push,.stay,.push b,.pop,.stay)
  | .push, _ => some (.second,.stay,.push true,.stay,.stay)
  | .second, _ => some (.next,.stay,.stay,.pop,.stay)
  | .next, _ => some (.done,.pop,.stay,.stay,.stay)
  | _, _ => none

theorem address_count (k : ℕ) (a t z v : Tape) :
    drive addressTable (k+1) (.start,a,t,z,unary k ++ (false::v)) =
      some (.next,unary k ++ a,false::t,z,v) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ a = unary k ++ (true::a) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::a)

#print axioms address_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem address_copy (x a t z v : Tape) :
    drive addressTable (3*x.length+1) (.copy,a,t,z,protect x v) =
      some (.first,tagged x.reverse ++ a,t,tagged x.reverse ++ z,v) := by
  induction x generalizing a z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc,List.append_assoc]
    exact ih (true::b::a) (true::b::z)

#print axioms address_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem address_first (x a t z v : Tape) :
    drive addressTable (3*x.length+1) (.first,protect x a,t,z,v) =
      some (.second,a,tagged x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::t)

#print axioms address_first
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem address_second (x a t z v : Tape) :
    drive addressTable (3*x.length+1) (.second,a,t,protect x z,v) =
      some (.next,a,tagged x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::t)

#print axioms address_second
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
