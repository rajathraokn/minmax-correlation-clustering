import CorrelationClustering.AstraDeviceGridCall

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive HeavyPC where
  | start | next | row (b : Bool) | tag (b : Bool) | seal (b : Bool) | label (b d : Bool)
  | field | mark | back | close (b : Bool) | save (b : Bool) | mask | more
  | undo | membership | flag (u : Bool) | restore | unframe | bit | done
  deriving Fintype

/-- A present mark contains two fixed-width fields. A row is blank
exactly when no such mark occurs. Keep the unfiltered flag for splitting. -/
def heavyTable : Table HeavyPC
  | .start, _ => some (.next,.push false,.stay,.stay,.stay)
  | .next, (_,some true,_,_) => some (.row true,.push false,.pop,.stay,.push false)
  | .row b, (_,some true,_,_) => some (.tag b,.push true,.pop,.stay,.stay)
  | .tag b, _ => some (.seal b,.push true,.stay,.stay,.stay)
  | .seal b, (_,some d,_,_) => some (.label b d,.push d,.pop,.stay,.stay)
  | .label b false, _ => some (.row b,.push true,.stay,.stay,.stay)
  | .label _ true, _ => some (.field,.push true,.stay,.stay,.stay)
  | .field, (_,some d,some true,_) => some (.mark,.push d,.pop,.pop,.push true)
  | .mark, _ => some (.field,.push true,.stay,.stay,.stay)
  | .field, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,_,some true) => some (.back,.stay,.stay,.push true,.pop)
  | .back, _ => some (.row false,.stay,.stay,.stay,.stay)
  | .row b, _ => some (.close b,.push false,.pop,.stay,.pop)
  | .close b, _ => some (.save b,.push true,.stay,.stay,.stay)
  | .save b, _ => some (.mask,.push b,.stay,.stay,.stay)
  | .mask, (_,_,_,some u) => some (.more,.push u,.stay,.stay,.pop)
  | .more, _ => some (.next,.push true,.stay,.stay,.stay)
  | .next, _ => some (.undo,.stay,.stay,.push false,.stay)
  | .undo, (some true,_,_,_) => some (.membership,.pop,.stay,.stay,.stay)
  | .membership, (some u,_,_,_) => some (.flag u,.pop,.stay,.push u,.stay)
  | .flag u, (some b,_,_,_) => some (.restore,.pop,.stay,.push b,.push (u && b))
  | .restore, _ => some (.unframe,.stay,.stay,.push true,.stay)
  | .unframe, (some true,_,_,_) => some (.bit,.pop,.stay,.stay,.stay)
  | .bit, (some d,_,_,_) => some (.unframe,.pop,.push d,.stay,.stay)
  | .unframe, _ => some (.undo,.pop,.push true,.stay,.stay)
  | .undo, _ => some (.done,.pop,.stay,.stay,.stay)
  | _, _ => none

theorem heavy_field (x a t z v : Tape) :
    drive heavyTable (2*x.length+1)
      (.field,a,x ++ t,unary x.length ++ (false::z),v) =
      some (.back,passBits x a,t,false::z,unary x.length ++ v) := by
  induction x generalizing a v with
  | nil => cases t <;> rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,
      show unary (x.length+1) ++ v = unary x.length ++ (true::v) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::d::a) (true::v)

#print axioms heavy_field
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem heavy_back (k : ℕ) (a t z v : Tape) :
    drive heavyTable (k+1) (.back,a,t,z,unary k ++ (false::v)) =
      some (.row false,a,t,unary k ++ z,false::v) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ z = unary k ++ (true::z) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::z)

#print axioms heavy_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem heavy_payload (x a t z v : Tape) :
    let s := unary x.length ++ (false::z)
    drive heavyTable (3*x.length+2) (.field,a,x ++ t,s,false::v) =
      some (.row false,passBits x a,t,s,false::v) := by
  intro s
  unfold s
  rw [show 3*x.length+2 = 2*x.length+1+(x.length+1) by omega,
    drive_join _ (heavy_field x a t z _)]
  exact heavy_back _ _ _ _ _

#print axioms heavy_payload
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem heavy_unframe (x y a z v : Tape) :
    drive heavyTable (2*x.length+1) (.unframe,protect x a,y,z,v) =
      some (.undo,a,true::(x.reverse ++ y),z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms heavy_unframe
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
