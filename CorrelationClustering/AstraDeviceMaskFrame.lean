import CorrelationClustering.AstraDeviceWidthCount

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive MaskFramePC where
  | start | rows | sTag | s | uTag | u | next | finish | tail | bit | tag | done
  deriving Fintype

/-- Save the common mask on one while writing the complete reversed
pair stream on two. The protected option data follows from three. -/
def maskFrame : Table MaskFramePC
  | .start, _ => some (.rows,.push false,.push false,.stay,.stay)
  | .rows, (_,_,_,some true) => some (.sTag,.stay,.push true,.stay,.pop)
  | .sTag, _ => some (.s,.stay,.push true,.stay,.stay)
  | .s, (_,_,_,some b) => some (.uTag,.stay,.push b,.stay,.pop)
  | .uTag, _ => some (.u,.stay,.push true,.stay,.stay)
  | .u, (_,_,_,some b) => some (.next,.push b,.push b,.stay,.pop)
  | .next, _ => some (.rows,.push true,.push true,.stay,.stay)
  | .rows, (_,_,_,some false) => some (.finish,.stay,.push false,.stay,.pop)
  | .finish, _ => some (.tail,.stay,.push true,.stay,.stay)
  | .tail, (_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit, (_,_,some b,_) => some (.tag,.stay,.push b,.pop,.stay)
  | .tag, _ => some (.tail,.stay,.push true,.stay,.stay)
  | .tail, (_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem mask_frame_tail (w r a t z v : Tape) :
    Stops maskFrame (.tail,a,protect r t,protect w z,v)
      (.done,a,protect (w.reverse ++ r) t,z,v) (3*w.length+1) := by
  induction w generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(w.length+1)+1 = 3*w.length+1+3 by omega]
    exact ⟨(ih (b::r)).1,rfl⟩

#print axioms mask_frame_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem mask_frame_rows (s u : Fin n → Bool) (xs : List (Fin n)) (y r a t z v : Tape) :
    drive maskFrame (6*xs.length+2)
      (.rows,protect y a,protect r t,z,bitPairs s u xs ++ v) =
    some (.tail,protect ((xs.reverse.map u) ++ y) a,
      protect ((bitPairs s u xs).reverse ++ r) t,z,v) := by
  induction xs generalizing y r with
  | nil => rfl
  | cons i xs ih =>
    rw [show bitPairs s u (i::xs) = true::s i::u i::bitPairs s u xs from rfl,
      List.length_cons,show 6*(xs.length+1)+2 = 6*xs.length+2+6 by omega]
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append]
    exact ih (u i :: y) (u i :: s i :: true :: r)

#print axioms mask_frame_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
