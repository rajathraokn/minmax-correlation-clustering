import CorrelationClustering.AstraDeviceCraft

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_word (x a t z v : Tape) :
    drive craft (3*x.length+2) (.word,a,t,protect x z,v) =
      some (.rows,true::true::(tagged x.reverse ++ a),t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+2 = 3*x.length+2+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::a)

#print axioms craft_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_row (x y a t z v : Tape) :
    drive craft (3*x.length+3) (.rows,protect y a,t,true::protect x.reverse z,v) =
      some (.rows,protect (true::(x ++ y)) a,t,z,v) := by
  have h := craft_word x.reverse (protect y a) t z v
  rw [List.reverse_reverse,List.length_reverse,tagged_protect y a] at h
  have e : protect (true::(x ++ y)) a = true::true::(tagged x ++ (tagged y ++ (false::a))) := by
    change true::true::protect (x ++ y) a = _
    rw [tagged_protect,tagged,List.flatMap_append,List.append_assoc]
    rfl
  rw [e,tagged_protect y a]
  exact h

#print axioms craft_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def rawRows : List Tape → Tape → Tape
  | [], z => z
  | x::xs, z => rawRows xs (true::protect x.reverse z)

def closeWords : List Tape → Tape → Tape
  | [], y => y
  | x::xs, y => true::(x ++ closeWords xs y)

def wordTime (xs : List Tape) := (xs.map fun x => 3*x.length+3).sum

theorem craft_rows (xs : List Tape) (y a t z v : Tape) :
    drive craft (wordTime xs) (.rows,protect y a,t,rawRows xs z,v) =
      some (.rows,protect (closeWords xs y) a,t,z,v) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [show wordTime (x::xs) = wordTime xs+(3*x.length+3) by
      simp only [wordTime,List.map_cons,List.sum_cons,add_comm],rawRows,
      drive_join _ (ih (true::protect x.reverse z))]
    exact craft_row x _ _ _ _ _

#print axioms craft_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem craft_mask (x a t z v : Tape) :
    drive craft (2*x.length+1) (.mask,a,t,protect x z,v) =
      some (.next,true::(x.reverse ++ a),t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::a)

#print axioms craft_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
