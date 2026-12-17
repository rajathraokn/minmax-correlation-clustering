import CorrelationClustering.AstraDeviceChildFromCounts

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Reuse the block writer, tagging mask bits as well as row bits.
Enter at next with a list terminator already on stack one. The old
start state now writes the extra tag after each mask bit. -/
def passCraft : Table CraftPC
  | .rows, (_,_,some false,_) => some (.mask,.push false,.stay,.pop,.stay)
  | .push, (_,_,some b,_) => some (.start,.push b,.stay,.pop,.stay)
  | .start, _ => some (.mask,.push true,.stay,.stay,.stay)
  | q, h => craft q h

theorem pass_craft_copy (x a t z v : Tape) :
    drive passCraft (3*x.length+1) (.copy,a,protect x t,z,v) =
      some (.back,tagged x.reverse ++ a,false::t,z,tagged x.reverse ++ v) := by
  induction x generalizing a v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc,List.append_assoc]
    exact ih (true::b::a) (true::b::v)

#print axioms pass_craft_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_back (x a t z v : Tape) :
    drive passCraft (3*x.length+1) (.back,a,t,z,protect x v) =
      some (.rows,a,tagged x.reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::t)

#print axioms pass_craft_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_tail (x a t z v : Tape) :
    drive passCraft (6*x.length+3) (.next,a,protect x.reverse t,true::z,v) =
      some (.rows,protect x a,protect x.reverse t,z,v) := by
  have g := pass_craft_copy x.reverse (false::a) t z (false::v)
  rw [List.reverse_reverse,List.length_reverse,← tagged_protect x a,← tagged_protect x v] at g
  have r := pass_craft_back x (protect x a) (false::t) z v
  rw [← tagged_protect] at r
  rw [show 6*x.length+3 = (3*x.length+1+(3*x.length+1))+1 by omega]
  exact (drive_join _ g _).trans r

#print axioms pass_craft_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_clear (x a t z v : Tape) :
    Stops passCraft (.clear,a,protect x t,z,v) (.done,a,t,z,v) (2*x.length+1) := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ⟨ih.1,rfl⟩

#print axioms pass_craft_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
