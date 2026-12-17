import CorrelationClustering.AstraDeviceScaleRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive UnpackPC where
  | start | next | key | skip | sign | num (s : Bool) | bit (s : Bool)
  | den (s : Bool) | high (s : Bool) | low (s : Bool) | tag (s : Bool) | mark | done
  deriving Fintype

/-- Each keyed record contains separate binary fields. The numerator is
read low bit first and the denominator high bit first. Stack two holds
the reversed numerator temporarily above the caller's scale field. -/
def unpackTable : Table UnpackPC
  | .start, _ => some (.next,.push false,.stay,.stay,.stay)
  | .next, (_,_,_,some true) => some (.key,.stay,.stay,.stay,.pop)
  | .key, (_,_,_,some true) => some (.skip,.stay,.stay,.stay,.pop)
  | .skip, _ => some (.key,.stay,.stay,.stay,.pop)
  | .key, _ => some (.sign,.stay,.stay,.stay,.pop)
  | .sign, (_,_,_,some s) => some (.num s,.push false,.stay,.stay,.pop)
  | .num s, (_,_,_,some true) => some (.bit s,.stay,.stay,.stay,.pop)
  | .bit s, (_,_,_,some b) => some (.num s,.stay,.push b,.stay,.pop)
  | .num s, _ => some (.den s,.stay,.stay,.stay,.pop)
  | .den s, (_,_,_,some true) => some (.high s,.stay,.stay,.stay,.pop)
  | .high s, (_,_,_,some b) => some (.low s,.push b,.stay,.stay,.pop)
  | .low s, (_,some b,_,_) => some (.tag s,.push b,.pop,.stay,.stay)
  | .tag s, _ => some (.den s,.push true,.stay,.stay,.stay)
  | .den s, _ => some (.mark,.push s,.stay,.stay,.pop)
  | .mark, _ => some (.next,.push true,.stay,.stay,.stay)
  | .next, _ => some (.done,.stay,.stay,.stay,.pop)
  | _, _ => none

theorem unpack_key (x a t z v : Tape) :
    drive unpackTable (2*x.length+1) (.key,a,t,z,protect x v) =
      some (.sign,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega]
    exact ih

#print axioms unpack_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem unpack_num (s : Bool) (x a t z v : Tape) :
    drive unpackTable (2*x.length+1) (.num s,a,t,z,protect x v) =
      some (.den s,a,x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::t)

#print axioms unpack_num
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def tagged (x : Tape) := x.flatMap fun b => [true,b]

theorem tagged_protect (x v : Tape) : protect x v = tagged x ++ (false::v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change true::b::protect x v = true::b::(tagged x ++ (false::v))
    rw [ih]

#print axioms tagged_protect
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem unpack_columns (s : Bool) (w x y : ℕ) (a t z v : Tape) :
    drive unpackTable (4*w)
      (.den s,false::a,(Bits.field w x).reverse ++ t,z,tagged (Bits.field w y).reverse ++ v) =
      some (.den s,columnTape (pairColumns w x y) a,t,z,v) := by
  induction w generalizing x y t v with
  | zero => rfl
  | succ w ih =>
    let b := decide (x%2=1)
    let d := decide (y%2=1)
    have app (xs : Tape) : tagged (xs ++ [d]) ++ v = tagged xs ++ (true::d::v) := by
      rw [tagged,List.flatMap_append,List.append_assoc]
      rfl
    rw [Bits.field,Bits.field,List.reverse_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,app,Nat.mul_succ,drive_join _ (ih (x/2) (y/2) (b::t) (true::d::v))]
    rfl

#print axioms unpack_columns
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
