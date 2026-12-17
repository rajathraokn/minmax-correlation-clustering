import CorrelationClustering.AstraDeviceResidueLimit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive DecodeLimitPC where
  | start | polarity | read (c : Bool) | left (c : Bool) | digit (c : Bool)
  | tag (c : Bool) | back | low | high | mark | clear | header | done
  deriving Fintype

def decodeLimit : Table DecodeLimitPC
  | .start,_ => some (.polarity,.stay,.pop,.push false,.stay)
  | .polarity,(_,some s,_,_) => some (.read (!s),.stay,.pop,.stay,.stay)
  | .read c,(some true,_,_,_) => some (.left c,.pop,.stay,.stay,.stay)
  | .left c,(_,some b,_,_) => some (.digit c,.pop,.pop,.push b,.stay)
  | .digit c,(some y,_,_,_) => some (.tag (c && !y),.pop,.stay,.push ((!y) ^^ c),.stay)
  | .tag c,_ => some (.read c,.stay,.stay,.push true,.stay)
  | .read _,(some false,_,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back,(_,_,some true,_) => some (.low,.stay,.stay,.pop,.stay)
  | .low,(_,_,some y,_) => some (.high,.push y,.stay,.pop,.stay)
  | .high,(_,_,some x,_) => some (.mark,.push x,.stay,.pop,.stay)
  | .mark,_ => some (.back,.push true,.stay,.stay,.stay)
  | .back,(_,_,some false,_) => some (.clear,.stay,.stay,.pop,.stay)
  | .clear,(_,_,_,some true) => some (.clear,.stay,.stay,.stay,.pop)
  | .clear,(_,some b,_,some false) => some (.header,.push b,.pop,.stay,.pop)
  | .header,_ => some (.done,.push true,.stay,.stay,.stay)
  | _,_ => none

theorem limit_read (xs : Columns) (u : Tape) (len : u.length = xs.length)
    (c : Bool) (a t z v : Tape) :
    drive decodeLimit (4*xs.length+1) (.read c,columnTape xs a,u ++ t,z,v) =
      some (.back,false::a,t,reverseColumns (fromResidue c xs u) z,v) := by
  induction xs generalizing c z u with
  | nil =>
    have : u = [] := List.eq_nil_of_length_eq_zero len
    subst u
    rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    cases u with
    | nil => simp at len
    | cons b u =>
      rw [List.length_cons,show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega]
      exact ih u (by simpa using len) (c && !y) (true::((!y) ^^ c)::b::z)

theorem limit_back (xs : Columns) (a t z v : Tape) :
    drive decodeLimit (4*xs.length) (.back,false::a,t,reverseColumns xs z,v) =
      some (.back,columnTape xs a,t,z,v) := by
  induction xs generalizing z with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    rw [List.length_cons,show 4*(xs.length+1) = 4*xs.length+4 by omega,
      reverseColumns,drive_join _ (ih _)]
    rfl

theorem limit_clear (k : ℕ) (b : Bool) (a t z v : Tape) :
    drive decodeLimit (k+2) (.clear,a,b::t,z,unary k ++ false::v) =
      some (.done,true::b::a,t,z,v) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

#print axioms limit_read
#print axioms limit_back
#print axioms limit_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
