import CorrelationClustering.AstraDevicePassBits

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive MarshalPC where
  | start | next | tag | raw | mark
  | read (m : Bool) | a (m : Bool) | b (m : Bool) | c (m : Bool)
  | d (m : Bool) | e (m : Bool) | bit (m : Bool) | tip (m : Bool)
  | close (m : Bool) | stop (m : Bool) | endField (m : Bool)
  | finish | again | size | move | done
  deriving Fintype

/-- Each pass contains a bare n-bit mask and a framed row block.
Reverse the mask on top of the child pool, restoring n as it is read. -/
def marshal : Table MarshalPC
  | .start, _ => some (.next,.stay,.stay,.stay,.push false)
  | .next, (some true,_,_,_) => some (.tag,.pop,.push false,.stay,.push true)
  | .tag, _ => some (.raw,.stay,.stay,.stay,.push true)
  | .raw, (some b,_,some true,_) => some (.mark,.pop,.push b,.pop,.stay)
  | .mark, _ => some (.raw,.stay,.push true,.stay,.stay)
  | .raw, _ => some (.read true,.stay,.stay,.stay,.stay)
  | .read true, (_,some true,_,_) => some (.a true,.stay,.pop,.push true,.push true)
  | .read false, (some true,_,_,_) => some (.a false,.pop,.stay,.stay,.push true)
  | .a m, _ => some (.b m,.stay,.stay,.stay,.push true)
  | .b m, _ => some (.c m,.stay,.stay,.stay,.push true)
  | .c m, _ => some (.d m,.stay,.stay,.stay,.push true)
  | .d m, _ => some (.e m,.stay,.stay,.stay,.push true)
  | .e m, _ => some (.bit m,.stay,.stay,.stay,.push true)
  | .bit true, (_,some b,_,_) => some (.tip true,.stay,.pop,.stay,.push b)
  | .bit false, (some b,_,_,_) => some (.tip false,.pop,.stay,.stay,.push b)
  | .tip m, _ => some (.read m,.stay,.stay,.stay,.push true)
  | .read true, _ => some (.close true,.stay,.pop,.stay,.push true)
  | .read false, _ => some (.close false,.pop,.stay,.stay,.push true)
  | .close m, _ => some (.stop m,.stay,.stay,.stay,.push true)
  | .stop m, _ => some (.endField m,.stay,.stay,.stay,.push false)
  | .endField true, _ => some (.read false,.stay,.stay,.stay,.push true)
  | .endField false, _ => some (.finish,.stay,.stay,.stay,.push true)
  | .finish, _ => some (.again,.stay,.stay,.stay,.push false)
  | .again, _ => some (.next,.stay,.stay,.stay,.push true)
  | .next, _ => some (.size,.pop,.stay,.stay,.push false)
  | .size, _ => some (.move,.stay,.stay,.stay,.push true)
  | .move, (_,_,some true,_) => some (.move,.push true,.stay,.pop,.stay)
  | .move, _ => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem marshal_raw (x y a t z v : Tape) :
    drive marshal (2*x.length+1)
      (.raw,x ++ a,protect y t,unary x.length ++ (false::z),v) =
      some (.read true,a,protect (x.reverse ++ y) t,false::z,v) := by
  induction x generalizing y with
  | nil => cases a <;> rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms marshal_raw
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem marshal_mask (x a t z v : Tape) :
    drive marshal (8*x.length+4) (.read true,a,protect x t,z,v) =
      some (.read false,a,t,unary x.length ++ z,passField x v) := by
  induction x generalizing z v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 8*(x.length+1)+4 = (8*x.length+4)+8 by omega,
      show unary (x.length+1) ++ z = unary x.length ++ (true::z) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::z) (true::b::true::true::true::true::true::true::v)

#print axioms marshal_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem marshal_rows (x a t z v : Tape) :
    drive marshal (8*x.length+6) (.read false,protect x a,t,z,v) =
      some (.next,a,t,z,true::false::passField x v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 8*(x.length+1)+6 = (8*x.length+6)+8 by omega]
    exact ih (true::b::true::true::true::true::true::true::v)

#print axioms marshal_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem marshal_one (x y a t z v : Tape) :
    let s := unary x.length ++ (false::z)
    drive marshal (10*x.length+8*y.length+13)
      (.next,true::(x ++ protect y a),t,s,v) =
      some (.next,a,t,s,passChunk x.reverse y v) := by
  intro s
  have start : drive marshal 2 (.next,true::(x ++ protect y a),t,s,v) =
      some (.raw,x ++ protect y a,protect [] t,s,true::true::v) := rfl
  have h := marshal_raw x [] (protect y a) t z (true::true::v)
  rw [List.append_nil] at h
  have g := marshal_mask x.reverse (protect y a) t (false::z) (true::true::v)
  rw [List.length_reverse] at g
  rw [show 10*x.length+8*y.length+13 = 2+((2*x.length+1)+((8*x.length+4)+(8*y.length+6)))
    by omega,drive_join _ start]
  unfold s
  rw [drive_join _ h,drive_join _ g]
  exact marshal_rows _ _ _ _ _

#print axioms marshal_one
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
