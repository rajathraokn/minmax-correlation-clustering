import CorrelationClustering.AstraDeviceEntrySpace

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive TwinPC where
  | start | sweep | mark | plain | read | frame | copy | flag | done
  deriving Fintype

/-- Select the middle stack to duplicate. The opposite stack stays fixed. -/
def lanes {α : Type} (right : Bool) (a t x v : α) : Four α :=
  if right then (a,x,t,v) else (a,t,x,v)

def twin (r : Bool) : Table TwinPC
  | .start, _ => some (.sweep,.push false,.stay,.stay,.push false)
  | .sweep, h =>
    match (if r then h.2.2.1 else h.2.1) with
    | some b => some (.mark,lanes r (.push b) .pop .stay (.push b))
    | none => some (.plain,.stay,.stay,.stay,.stay)
  | .mark, _ => some (.sweep,.push true,.stay,.stay,.push true)
  | .plain, (some true,_,_,_) => some (.read,.pop,.stay,.stay,.stay)
  | .read, (some b,_,_,_) => some (.plain,lanes r .pop (.push b) .stay .stay)
  | .plain, _ => some (.frame,lanes r .pop (.push false) .stay .stay)
  | .frame, (_,_,_,some true) => some (.copy,.stay,.stay,.stay,.pop)
  | .copy, (_,_,_,some b) => some (.flag,lanes r .stay (.push b) .stay .pop)
  | .flag, _ => some (.frame,lanes r .stay (.push true) .stay .stay)
  | .frame, _ => some (.done,.stay,.stay,.stay,.pop)
  | _, _ => none

theorem twin_stage (r : Bool) (a t x v y : Tape) :
    drive (twin r) (2*t.length+1) (.sweep,lanes r (protect y a) t x (protect y v)) =
      some (.plain,lanes r (protect (t.reverse ++ y) a) [] x (protect (t.reverse ++ y) v)) := by
  induction t generalizing y with
  | nil => cases r <;> rfl
  | cons b t ih =>
    rw [List.length_cons,show 2*(t.length+1)+1 = (2*t.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases r <;> exact ih (b::y)

#print axioms twin_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem twin_plain (r : Bool) (a t x v y : Tape) :
    drive (twin r) (2*a.length+1) (.plain,lanes r (protect a y) t x v) =
      some (.frame,lanes r y (protect [] (a.reverse ++ t)) x v) := by
  induction a generalizing t with
  | nil => cases r <;> rfl
  | cons b a ih =>
    rw [List.length_cons,show 2*(a.length+1)+1 = (2*a.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases r <;> exact ih (b::t)

#print axioms twin_plain
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem twin_frame (r : Bool) (a t x v y z : Tape) :
    drive (twin r) (3*v.length+1) (.frame,lanes r a (protect t z) x (protect v y)) =
      some (.done,lanes r a (protect (v.reverse ++ t) z) x y) := by
  induction v generalizing t with
  | nil => cases r <;> rfl
  | cons b v ih =>
    rw [List.length_cons,show 3*(v.length+1)+1 = (3*v.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    cases r <;> exact ih (b::t)

#print axioms twin_frame
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem twin_run (r : Bool) (a t x v : Tape) :
    Stops (twin r) (.start,lanes r a t x v) (.done,lanes r a (protect t t) x v)
      (7*t.length+4) := by
  have h := twin_stage r a t x v []
  have g := twin_plain r t.reverse [] x (protect t.reverse v) a
  have f := twin_frame r a [] x t.reverse v t
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at h g f
  refine ⟨?_,by cases r <;> rfl⟩
  rw [show 7*t.length+4 = (2*t.length+1+((2*t.length+1)+(3*t.length+1)))+1 by omega]
  have first : step (twin r) (.start,lanes r a t x v) =
      some (.sweep,lanes r (protect [] a) t x (protect [] v)) := by cases r <;> rfl
  rw [drive,first,Option.some_bind,drive_join _ h,drive_join _ g]
  exact f

#print axioms twin_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
