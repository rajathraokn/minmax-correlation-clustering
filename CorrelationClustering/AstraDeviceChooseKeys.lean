import CorrelationClustering.AstraDeviceResumeRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ChoosePC where
  | next | mask | flag | label (h : Bool) | bit (h : Bool) | tag (h : Bool)
  | back (h : Bool) | put (h : Bool) | push (h : Bool)
  | code (h : Bool) | copy (h : Bool) | mark (h : Bool) | prefix | row | done
  deriving Fintype

/-- Process the saved records and returned labels together, last vertex
first. Every row adds one to the unary count on stack three. -/
def chooseKeys (r : Bool) : Table ChoosePC
  | .next, (some true,_,_,_) => some (.mask,.pop,.push false,.stay,.stay)
  | .next, _ => some (.done,.pop,.stay,.stay,.stay)
  | .mask, _ => some (.flag,.pop,.stay,.push false,.stay)
  | .flag, (some b,_,_,_) => some (if r then .label b else .back false,.pop,.stay,.stay,.stay)
  | .label h, (_,_,_,some true) => some (.bit h,.stay,.stay,.stay,.pop)
  | .bit h, (_,_,_,some b) => some (.tag h,.stay,.stay,.push b,.pop)
  | .tag h, _ => some (.label h,.stay,.stay,.push true,.stay)
  | .label h, _ => some (.back h,.stay,.stay,.stay,.pop)
  | .back h, (_,_,some true,_) => some (.put h,.stay,.stay,.pop,.stay)
  | .put h, (_,_,some b,_) => some (.push h,.stay,ifHit h b,.pop,.stay)
  | .push h, _ => some (.back h,.stay,ifHit h true,.stay,.stay)
  | .back h, _ => some (.code h,.stay,.stay,.pop,.stay)
  | .code h, (some true,_,_,_) => some (.copy h,.pop,.stay,.stay,.stay)
  | .copy h, (some b,_,_,_) => some (.mark h,.pop,ifMiss h b,.stay,.stay)
  | .mark h, _ => some (.code h,.stay,ifMiss h true,.stay,.stay)
  | .code h, _ => some (.prefix,.pop,.push h,.stay,.stay)
  | .prefix, _ => some (.row,.stay,.push true,.stay,.stay)
  | .row, _ => some (.next,.stay,.push true,.push true,.stay)
  | _, _ => none

theorem choose_label (h : Bool) (x a t z v : Tape) :
    drive (chooseKeys true) (3*x.length+1) (.label h,a,t,z,protect x v) =
      some (.back h,a,t,tagged x.reverse ++ z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::z)

#print axioms choose_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem choose_back (r h : Bool) (x a t z v : Tape) :
    drive (chooseKeys r) (3*x.length+1) (.back h,a,t,protect x z,v) =
      some (.code h,a,(if h then tagged x.reverse ++ t else t),z,v) := by
  induction x generalizing t with
  | nil => cases h <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    cases h
    · exact ih t
    · exact ih (true::b::t)

#print axioms choose_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem choose_code (r h : Bool) (x a t z v : Tape) :
    drive (chooseKeys r) (3*x.length+3) (.code h,protect x a,t,z,v) =
      some (.next,a,true::true::h::(if h then t else tagged x.reverse ++ t),true::z,v) := by
  induction x generalizing t with
  | nil => cases h <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+3 = 3*x.length+3+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    cases h
    · exact ih (true::b::t)
    · exact ih t

#print axioms choose_code
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
