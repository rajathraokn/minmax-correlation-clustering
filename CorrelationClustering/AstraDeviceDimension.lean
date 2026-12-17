import CorrelationClustering.AstraDeviceTriangleRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive DimPC where
  | start | skip | bit | count | move | back | done
  deriving Fintype

/-- Count the mask in the record header. No dimension is supplied to
the triangle selector and the header is restored verbatim. -/
def dimensionTable : Table DimPC
  | .start, _ => some (.skip,.stay,.stay,.push false,.stay)
  | .skip, (some true,_,_,_) => some (.bit,.pop,.push true,.stay,.stay)
  | .bit, (some b,_,_,_) => some (.skip,.pop,.push b,.stay,.stay)
  | .skip, _ => some (.count,.pop,.push false,.stay,.stay)
  | .count, (some true,_,_,_) => some (.move,.pop,.push true,.push true,.stay)
  | .move, (some b,_,_,_) => some (.count,.pop,.push b,.stay,.stay)
  | .count, _ => some (.back,.pop,.push false,.stay,.stay)
  | .back, (_,some b,_,_) => some (.back,.push b,.pop,.stay,.stay)
  | .back, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem dimension_skip (x a t z v : Tape) :
    drive dimensionTable (2*x.length+1) (.skip,protect x a,t,z,v) =
      some (.count,a,(protect x []).reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      show protect (b::x) [] = true::b::protect x [] by rfl,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ih (b::true::t)

#print axioms dimension_skip
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem dimension_count (x a t z v : Tape) :
    drive dimensionTable (2*x.length+1) (.count,protect x a,t,z,v) =
      some (.back,a,(protect x []).reverse ++ t,unary x.length ++ z,v) := by
  induction x generalizing t z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,
      show protect (b::x) [] = true::b::protect x [] by rfl,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      unary,List.replicate_add,List.append_assoc (List.replicate _ _)]
    exact ih (b::true::t) (true::z)

#print axioms dimension_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem dimension_back (x a z v : Tape) :
    Stops dimensionTable (.back,a,x,z,v) (.done,x.reverse ++ a,[],z,v) (x.length+1) := by
  induction x generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons d x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (d::a)).1,rfl⟩

#print axioms dimension_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem dimension_run (x y a z v : Tape) :
    let r := protect x (protect y a)
    Stops dimensionTable (.start,r,[],z,v) (.done,r,[],unary y.length ++ (false::z),v)
      (4*x.length+4*y.length+6) := by
  intro r
  have st : drive dimensionTable 1 (.start,r,[],z,v) = some (.skip,r,[],false::z,v) := rfl
  have h := dimension_skip x (protect y a) [] (false::z) v
  rw [List.append_nil] at h
  have g := dimension_count y a (protect x []).reverse (false::z) v
  have b := dimension_back ((protect y []).reverse ++ (protect x []).reverse)
    a (unary y.length ++ (false::z)) v
  have eq : ((protect y []).reverse ++ (protect x []).reverse).reverse ++ a = r := by
    simp [r,protect,List.append_assoc]
  rw [eq,List.length_append,List.length_reverse,List.length_reverse,protect_length,protect_length,
    List.length_nil] at b
  rw [show 4*x.length+4*y.length+6 = 1+((2*x.length+1)+((2*y.length+1)+
    ((2*y.length+1+0+(2*x.length+1+0))+1))) by omega]
  exact stops_after st (stops_after h (stops_after g b))

#print axioms dimension_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
