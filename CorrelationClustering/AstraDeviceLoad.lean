import CorrelationClustering.AstraDeviceBudget

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive Slot where
  | rows | centre | mask
  deriving Fintype

inductive LoadPC where
  | start | save (s : Slot) | mark (s : Slot)
  | centre | mask | pull (last : Bool) | put (last : Bool)
  | restore | read | flag | done
  deriving Fintype

def saved : Slot → LoadPC
  | .rows => .centre
  | .centre => .pull false
  | .mask => .pull true

/-- Temporarily park the table above the unary size. Stack two is then
free to reverse the centre and mask before the table is restored. -/
def loader : Table LoadPC
  | .start, _ => some (.save .rows,.push false,.stay,.stay,.stay)
  | .save s, (_,some b,_,_) => some (.mark s,.push b,.pop,.stay,.stay)
  | .save s, _ => some (saved s,.stay,.stay,.stay,.stay)
  | .mark s, _ => some (.save s,.push true,.stay,.stay,.stay)
  | .centre, (_,_,some b,_) => some (.centre,.stay,.push b,.pop,.stay)
  | .centre, _ => some (.save .centre,.push false,.stay,.stay,.stay)
  | .mask, (_,_,_,some b) => some (.mask,.stay,.push b,.stay,.pop)
  | .mask, _ => some (.save .mask,.push false,.stay,.stay,.stay)
  | .pull k, (some true,_,_,_) => some (.put k,.pop,.stay,.stay,.stay)
  | .pull false, _ => some (.mask,.pop,.stay,.stay,.stay)
  | .pull true, _ => some (.restore,.pop,.push false,.stay,.stay)
  | .put false, (some b,_,_,_) => some (.pull false,.pop,.stay,.push b,.stay)
  | .put true, (some b,_,_,_) => some (.pull true,.pop,.stay,.stay,.push b)
  | .restore, (some true,_,_,_) => some (.read,.pop,.stay,.stay,.stay)
  | .restore, _ => some (.done,.pop,.stay,.stay,.stay)
  | .read, (some b,_,_,_) => some (.flag,.pop,.push b,.stay,.stay)
  | .flag, _ => some (.restore,.stay,.push true,.stay,.stay)
  | _, _ => none

theorem load_save (s : Slot) (a t x v y : Tape) :
    drive loader (2*t.length+1) (.save s,protect y a,t,x,v) =
      some (saved s,protect (t.reverse ++ y) a,[],x,v) := by
  induction t generalizing y with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons,show 2*(t.length+1)+1 = (2*t.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms load_save
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem load_restore (a t x v y : Tape) :
    drive loader (3*t.length+1) (.restore,protect t a,protect y [],x,v) =
      some (.done,a,protect (t.reverse ++ y) [],x,v) := by
  induction t generalizing y with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons,show 3*(t.length+1)+1 = (3*t.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms load_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem load_centre (a t v y : Tape) :
    drive loader (t.length+1) (.centre,a,y,t,v) =
      some (.save .centre,protect [] a,t.reverse ++ y,[],v) := by
  induction t generalizing y with
  | nil => rfl
  | cons b t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms load_centre
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pull_centre (a t v y : Tape) :
    drive loader (2*t.length+1) (.pull false,protect t a,[],y,v) =
      some (.mask,a,[],t.reverse ++ y,v) := by
  induction t generalizing y with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons,show 2*(t.length+1)+1 = (2*t.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms pull_centre
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem load_mask (a t x y : Tape) :
    drive loader (t.length+1) (.mask,a,y,x,t) =
      some (.save .mask,protect [] a,t.reverse ++ y,x,[]) := by
  induction t generalizing y with
  | nil => rfl
  | cons b t ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms load_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pull_mask (a t x y : Tape) :
    drive loader (2*t.length+1) (.pull true,protect t a,[],x,y) =
      some (.restore,a,protect [] [],x,t.reverse ++ y) := by
  induction t generalizing y with
  | nil => rfl
  | cons b t ih =>
    rw [List.length_cons,show 2*(t.length+1)+1 = (2*t.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y)

#print axioms pull_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
