import CorrelationClustering.AstraDeviceTouchFill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ReadyPC where
  | clear | rows | header | done
  deriving Fintype

def touchReady : Table ReadyPC
  | .clear, (_,some _,_,_) => some (.clear,.stay,.pop,.stay,.stay)
  | .clear, (_,none,_,_) => some (.rows,.stay,.stay,.stay,.stay)
  | .rows, (_,_,some b,_) => some (.rows,.stay,.push b,.pop,.stay)
  | .rows, (_,_,none,_) => some (.header,.stay,.stay,.stay,.stay)
  | .header, (_,_,_,some b) => some (.header,.stay,.stay,.push b,.pop)
  | .header, (_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem touch_clear (t z v : Tape) :
    drive touchReady (t.length+1) (.clear,[],t,z,v) = some (.rows,[],[],z,v) := by
  induction t with
  | nil => rfl
  | cons _ _ ih => exact ih

#print axioms touch_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_rows (t z v : Tape) :
    drive touchReady (z.length+1) (.rows,[],t,z,v) =
      some (.header,[],z.reverse ++ t,[],v) := by
  induction z generalizing t with
  | nil => rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::t)

#print axioms touch_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem touch_header (t z v : Tape) :
    Stops touchReady (.header,[],t,z,v) (.done,[],t,v.reverse ++ z,[]) (v.length+1) := by
  induction v generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ⟨(ih (b::z)).1,rfl⟩

#print axioms touch_header
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def readyCost (t y v : Tape) := t.length+1+(y.length+1+(v.length+1))

theorem touch_ready (t y v : Tape) :
    Stops touchReady (.clear,[],t,y.reverse,v.reverse)
      (.done,[],y,v,[]) (readyCost t y v) := by
  have a := touch_clear t y.reverse v.reverse
  have b := touch_rows [] y.reverse v.reverse
  have c := touch_header y [] v.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at b c
  exact stops_after a (stops_after b c)

#print axioms touch_ready
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
