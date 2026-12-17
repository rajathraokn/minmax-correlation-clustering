import CorrelationClustering.AstraDeviceChooseList

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive KeySetup where
  | count | width | half | store | tag | zeros | back | bit | done
  deriving Fintype

/-- Convert the double mark width to one zero register. Store the
entire caller suffix below the counter output on the fourth stack. -/
def keySetup : Table KeySetup
  | .count, (_,_,some true,_) => some (.count,.push true,.stay,.pop,.stay)
  | .count, _ => some (.width,.push false,.stay,.pop,.stay)
  | .width, (_,_,some true,_) => some (.half,.stay,.stay,.pop,.push false)
  | .half, _ => some (.width,.stay,.stay,.pop,.stay)
  | .width, _ => some (.store,.stay,.stay,.pop,.stay)
  | .store, (_,_,some b,_) => some (.tag,.push b,.stay,.pop,.stay)
  | .tag, _ => some (.store,.push true,.stay,.stay,.stay)
  | .store, _ => some (.zeros,.stay,.stay,.stay,.stay)
  | .zeros, (_,_,_,some _) => some (.zeros,.stay,.stay,.push false,.pop)
  | .zeros, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (some true,_,_,_) => some (.bit,.pop,.stay,.stay,.stay)
  | .bit, (some b,_,_,_) => some (.back,.pop,.stay,.stay,.push b)
  | .back, _ => some (.done,.pop,.stay,.stay,.stay)
  | _, _ => none

theorem setup_count (n : ℕ) (a t z v : Tape) :
    drive keySetup (n+1) (.count,a,t,unary n ++ (false::z),v) =
      some (.width,false::(unary n ++ a),t,z,v) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) ++ a = unary n ++ (true::a) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::a)

#print axioms setup_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem setup_width (w : ℕ) (a t z v : Tape) :
    drive keySetup (2*w+1) (.width,a,t,unary (2*w) ++ (false::z),v) =
      some (.store,a,t,z,blanks w ++ v) := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    rw [Nat.mul_succ,show blanks (w+1) ++ v = blanks w ++ (false::v) by
      rw [blanks,blanks,List.replicate_add,List.append_assoc]; rfl]
    exact ih (false::v)

#print axioms setup_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem setup_store (x a t v : Tape) :
    drive keySetup (2*x.length+1) (.store,a,t,x,v) = some (.zeros,passBits x a,t,[],v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,Nat.mul_succ]
    exact ih (true::b::a)

#print axioms setup_store
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem setup_zeros (w : ℕ) (a t z : Tape) :
    drive keySetup (w+1) (.zeros,a,t,z,blanks w) = some (.back,a,t,blanks w ++ z,[]) := by
  induction w generalizing z with
  | zero => rfl
  | succ w ih =>
    rw [show blanks (w+1) ++ z = blanks w ++ (false::z) by
      rw [blanks,blanks,List.replicate_add,List.append_assoc]; rfl]
    exact ih (false::z)

#print axioms setup_zeros
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem setup_back (x a t z v : Tape) :
    Stops keySetup (.back,protect x a,t,z,v) (.done,a,t,z,x.reverse ++ v) (2*x.length+1) := by
  induction x generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,Nat.mul_succ,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (b::v)).1,rfl⟩

#print axioms setup_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
