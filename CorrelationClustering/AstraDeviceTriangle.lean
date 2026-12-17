import CorrelationClustering.AstraDeviceRatioRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive TrianglePC where
  | load | row | skip | back | pad | copy | tag | restore | put | clear | done
  deriving Fintype

/-- Turn all n² comparisons back to row order. The first and third
stacks count the discarded prefix and the remaining rows. -/
def selectTriangle : Table TrianglePC
  | .load, (_,_,_,some b) => some (.load,.stay,.push b,.stay,.pop)
  | .load, _ => some (.row,.push false,.stay,.stay,.stay)
  | .row, (_,_,some true,_) => some (.skip,.stay,.stay,.pop,.push false)
  | .skip, (some true,_,_,_) => some (.skip,.pop,.pop,.stay,.push true)
  | .skip, _ => some (.back,.stay,.pop,.stay,.stay)
  | .back, (_,_,_,some true) => some (.back,.push true,.stay,.stay,.pop)
  | .back, _ => some (.pad,.push true,.stay,.stay,.pop)
  | .pad, _ => some (.copy,.push false,.stay,.stay,.stay)
  | .copy, (_,some b,some true,_) => some (.tag,.push b,.pop,.pop,.stay)
  | .tag, _ => some (.copy,.push true,.stay,.stay,.stay)
  | .copy, _ => some (.restore,.stay,.stay,.stay,.stay)
  | .restore, (some true,_,_,_) => some (.put,.pop,.stay,.push true,.stay)
  | .put, (some b,_,_,_) => some (.restore,.pop,.stay,.stay,.push b)
  | .restore, _ => some (.row,.pop,.stay,.stay,.stay)
  | .row, _ => some (.clear,.stay,.stay,.pop,.stay)
  | .clear, (some true,_,_,_) => some (.clear,.pop,.stay,.stay,.stay)
  | .clear, _ => some (.done,.pop,.stay,.stay,.stay)
  | _, _ => none

theorem triangle_skip (x a t z v : Tape) (d : Bool) :
    drive selectTriangle (x.length+1) (.skip,unary x.length ++ (false::a),x ++ (d::t),z,v) =
      some (.back,false::a,t,z,unary x.length ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show unary (x.length+1) ++ v = unary x.length ++ (true::v) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::v)

#print axioms triangle_skip
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem triangle_back (k : ℕ) (a t z v : Tape) :
    drive selectTriangle (k+2) (.back,a,t,z,unary k ++ (false::v)) =
      some (.copy,false::true::(unary k ++ a),t,z,v) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ a = unary k ++ (true::a) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::a)

#print axioms triangle_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem triangle_copy (x y a t z v : Tape) :
    drive selectTriangle (2*x.length+1)
      (.copy,protect y a,x ++ t,unary x.length ++ (false::z),v) =
      some (.restore,protect (x.reverse ++ y) a,t,false::z,v) := by
  induction x generalizing y with
  | nil => cases t <;> rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms triangle_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem triangle_restore (x a t z v : Tape) :
    drive selectTriangle (2*x.length+1) (.restore,protect x a,t,z,v) =
      some (.row,a,t,unary x.length ++ z,x.reverse ++ v) := by
  induction x generalizing z v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,
      show unary (x.length+1) ++ z = unary x.length ++ (true::z) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::z) (b::v)

#print axioms triangle_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem triangle_row (x y a t z v : Tape) (d : Bool) :
    drive selectTriangle (2*x.length+4*y.length+6)
      (.row,unary x.length ++ (false::a),x ++ (d::(y ++ t)),unary (y.length+1) ++ (false::z),v) =
      some (.row,unary (x.length+1) ++ (false::a),t,unary y.length ++ (false::z),y ++ v) := by
  let s := unary y.length ++ (false::z)
  let r := unary (x.length+1) ++ (false::a)
  have st : drive selectTriangle 1
      (.row,unary x.length ++ (false::a),x ++ (d::(y ++ t)),unary (y.length+1) ++ (false::z),v) =
      some (.skip,unary x.length ++ (false::a),x ++ (d::(y ++ t)),s,false::v) := rfl
  have h := triangle_skip x a (y ++ t) s (false::v) d
  have g : drive selectTriangle (x.length+2)
      (.back,false::a,y ++ t,s,unary x.length ++ (false::v)) =
      some (.copy,protect [] r,y ++ t,s,v) := triangle_back _ _ _ _ _
  have b := triangle_copy y [] r t z v
  have c := triangle_restore y.reverse r t (false::z) v
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at b c
  rw [show 2*x.length+4*y.length+6 = 1+((x.length+1)+((x.length+2)+
    ((2*y.length+1)+(2*y.length+1)))) by omega,drive_join _ st,drive_join _ h,
    drive_join _ g,drive_join _ b]
  exact c

#print axioms triangle_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
