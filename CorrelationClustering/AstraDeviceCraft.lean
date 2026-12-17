import CorrelationClustering.AstraDeviceSplitRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive CraftPC where
  | start | next | copy | bit | tag | back | put | restore | rows | word | read | flag | finish
  | mask | push | clear | erase | done
  deriving Fintype

/-- Write a batch backwards onto stack one. Stack two holds a single
shared suffix, stack three supplies rows and masks, and stack four
temporarily stores the suffix while it is being copied. -/
def craft : Table CraftPC
  | .start, _ => some (.next,.push false,.stay,.stay,.stay)
  | .next, (_,_,some true,_) => some (.copy,.push false,.stay,.pop,.push false)
  | .copy, (_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit, (_,some b,_,_) => some (.tag,.push b,.pop,.stay,.push b)
  | .tag, _ => some (.copy,.push true,.stay,.stay,.push true)
  | .copy, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,_,some true) => some (.put,.stay,.stay,.stay,.pop)
  | .put, (_,_,_,some b) => some (.restore,.stay,.push b,.stay,.pop)
  | .restore, _ => some (.back,.stay,.push true,.stay,.stay)
  | .back, _ => some (.rows,.stay,.stay,.stay,.pop)
  | .rows, (_,_,some true,_) => some (.word,.stay,.stay,.pop,.stay)
  | .word, (_,_,some true,_) => some (.read,.stay,.stay,.pop,.stay)
  | .read, (_,_,some b,_) => some (.flag,.push b,.stay,.pop,.stay)
  | .flag, _ => some (.word,.push true,.stay,.stay,.stay)
  | .word, _ => some (.finish,.push true,.stay,.pop,.stay)
  | .finish, _ => some (.rows,.push true,.stay,.stay,.stay)
  | .rows, _ => some (.mask,.stay,.stay,.pop,.stay)
  | .mask, (_,_,some true,_) => some (.push,.stay,.stay,.pop,.stay)
  | .push, (_,_,some b,_) => some (.mask,.push b,.stay,.pop,.stay)
  | .mask, _ => some (.next,.push true,.stay,.pop,.stay)
  | .next, _ => some (.clear,.stay,.stay,.pop,.stay)
  | .clear, (_,some true,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, _ => some (.clear,.stay,.pop,.stay,.stay)
  | .clear, _ => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

theorem craft_copy (x a t z v : Tape) :
    drive craft (3*x.length+1) (.copy,a,protect x t,z,v) =
      some (.back,tagged x.reverse ++ a,false::t,z,tagged x.reverse ++ v) := by
  induction x generalizing a v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc,List.append_assoc]
    exact ih (true::b::a) (true::b::v)

#print axioms craft_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_back (x a t z v : Tape) :
    drive craft (3*x.length+1) (.back,a,t,z,protect x v) =
      some (.rows,a,tagged x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::t)

#print axioms craft_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_tail (x a t z v : Tape) :
    drive craft (6*x.length+3) (.next,a,protect x.reverse t,true::z,v) =
      some (.rows,protect x a,protect x.reverse t,z,v) := by
  have g := craft_copy x.reverse (false::a) t z (false::v)
  rw [List.reverse_reverse,List.length_reverse,← tagged_protect x a,← tagged_protect x v] at g
  have r := craft_back x (protect x a) (false::t) z v
  rw [← tagged_protect] at r
  rw [show 6*x.length+3 = (3*x.length+1+(3*x.length+1))+1 by omega]
  exact (drive_join _ g _).trans r

#print axioms craft_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_clear (x a t z v : Tape) :
    Stops craft (.clear,a,protect x t,z,v) (.done,a,t,z,v) (2*x.length+1) := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ⟨ih.1,rfl⟩

#print axioms craft_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
