import CorrelationClustering.AstraDeviceNodeRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Each row accounts for one label on the third stack. The end of
the index is the boundary between the labels and the saved caller. -/
inductive ReclaimPC where
  | next | key | idMark | idBit | label | bit | state | back | done
  deriving Fintype

def reclaim : Table ReclaimPC
  | .next, (_,some true,_,_) => some (.key,.stay,.pop,.stay,.stay)
  | .key, _ => some (.next,.stay,.pop,.stay,.stay)
  | .next, (_,some false,_,_) => some (.idMark,.stay,.pop,.stay,.stay)
  | .idMark, (_,some true,_,_) => some (.idBit,.stay,.pop,.stay,.stay)
  | .idBit, _ => some (.idMark,.stay,.pop,.stay,.stay)
  | .idMark, (_,some false,_,_) => some (.label,.stay,.pop,.stay,.stay)
  | .label, (_,_,some true,_) => some (.bit,.push true,.stay,.pop,.stay)
  | .bit, (_,_,some b,_) => some (.label,.push b,.stay,.pop,.stay)
  | .label, (_,_,some false,_) => some (.next,.push false,.stay,.pop,.stay)
  | .next, (_,none,_,_) => some (.state,.stay,.stay,.stay,.stay)
  | .state, (_,_,some b,_) => some (.state,.stay,.push b,.pop,.stay)
  | .state, (_,_,none,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back, (some b,_,_,_) => some (.back,.pop,.stay,.stay,.push b)
  | .back, (none,_,_,_) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem reclaim_key (x a t z v : Tape) :
    drive reclaim (2*x.length+1) (.next,a,protect x t,z,v) = some (.idMark,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih

#print axioms reclaim_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem reclaim_id (x a t z v : Tape) :
    drive reclaim (2*x.length+1) (.idMark,a,protect x t,z,v) = some (.label,a,t,z,v) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ih

#print axioms reclaim_id
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem reclaim_label (x a t z v : Tape) :
    drive reclaim (2*x.length+1) (.label,a,t,protect x z,v) = some (.next,logged x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,seek_move]
    exact ih (b::true::a)

#print axioms reclaim_label
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
