import CorrelationClustering.AstraDevicePassCraft

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_word (x a t z v : Tape) :
    drive passCraft (3*x.length+2) (.word,a,t,protect x z,v) =
      some (.rows,true::true::(tagged x.reverse ++ a),t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+2 = 3*x.length+2+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::a)

#print axioms pass_craft_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_row (x y a t z v : Tape) :
    drive passCraft (3*x.length+3) (.rows,protect y a,t,true::protect x.reverse z,v) =
      some (.rows,protect (true::(x ++ y)) a,t,z,v) := by
  have h := pass_craft_word x.reverse (protect y a) t z v
  rw [List.reverse_reverse,List.length_reverse,tagged_protect y a] at h
  have e : protect (true::(x ++ y)) a = true::true::(tagged x ++ (tagged y ++ (false::a))) := by
    change true::true::protect (x ++ y) a = _
    rw [tagged_protect,tagged,List.flatMap_append,List.append_assoc]
    rfl
  rw [e,tagged_protect y a]
  exact h

#print axioms pass_craft_row
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_rows (xs : List Tape) (y a t z v : Tape) :
    drive passCraft (wordTime xs) (.rows,protect y a,t,rawRows xs z,v) =
      some (.rows,protect (closeWords xs y) a,t,z,v) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [show wordTime (x::xs) = wordTime xs+(3*x.length+3) by
      simp only [wordTime,List.map_cons,List.sum_cons,add_comm],rawRows,
      drive_join _ (ih (true::protect x.reverse z))]
    exact pass_craft_row x _ _ _ _ _

#print axioms pass_craft_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem pass_craft_mask (x a t z v : Tape) :
    drive passCraft (3*x.length+1) (.mask,a,t,protect x z,v) =
      some (.next,true::pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::a)

#print axioms pass_craft_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
