import CorrelationClustering.AstraDeviceSeekBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ZipKeyPC where
  | start | count | next | key | bit | idMark | idBit | indexBack | queryBack | done
  deriving Fintype

/-- Pair the keys with counter addresses. Retain the query stream
and restore both streams to forward order before searching. -/
def zipKeys : Table ZipKeyPC
  | .start, (_,_,some _,_) => some (.start,.stay,.stay,.pop,.stay)
  | .start, _ => some (.count,.pop,.stay,.stay,.stay)
  | .count, (_,_,_,some true) => some (.count,.stay,.stay,.stay,.pop)
  | .count, _ => some (.next,.stay,.stay,.stay,.pop)
  | .next, (_,some true,_,_) => some (.key,.stay,.pop,.push true,.stay)
  | .key, (_,some true,_,_) => some (.bit,.push true,.pop,.push true,.stay)
  | .bit, (_,some x,_,_) => some (.key,.push x,.pop,.push x,.stay)
  | .key, _ => some (.idMark,.push false,.pop,.push false,.stay)
  | .idMark, (_,_,_,some true) => some (.idBit,.push true,.stay,.stay,.pop)
  | .idBit, (_,_,_,some x) => some (.idMark,.push x,.stay,.stay,.pop)
  | .idMark, _ => some (.next,.push false,.stay,.stay,.pop)
  | .next, _ => some (.indexBack,.stay,.pop,.push false,.stay)
  | .indexBack, (some b,_,_,_) => some (.indexBack,.pop,.push b,.stay,.stay)
  | .indexBack, _ => some (.queryBack,.stay,.stay,.stay,.stay)
  | .queryBack, (_,_,some b,_) => some (.queryBack,.push b,.stay,.pop,.stay)
  | .queryBack, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem zip_clear (x t v : Tape) :
    drive zipKeys (x.length+1) (.start,[false],t,x,v) = some (.count,[],t,[],v) := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

#print axioms zip_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem zip_count (n : ℕ) (t v : Tape) :
    drive zipKeys (n+1) (.count,[],t,[],unary n ++ (false::v)) = some (.next,[],t,[],v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

#print axioms zip_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem zip_key (x a t z v : Tape) :
    drive zipKeys (2*x.length+1) (.key,a,protect x t,z,v) =
      some (.idMark,logged x a,t,logged x z,v) := by
  induction x generalizing a z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,seek_move,seek_move,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih (b::true::a) (b::true::z)

#print axioms zip_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem zip_id (x a t z v : Tape) :
    drive zipKeys (2*x.length+1) (.idMark,a,t,z,protect x v) =
      some (.next,logged x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,seek_move,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih (b::true::a)

#print axioms zip_id
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
