import CorrelationClustering.AstraDeviceCentreBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive SiftPC where
  | start | scan | flag | dropT | dropB | moveT | moveB | moveP
  | emit | backT | backB | backP | done
  deriving Fintype

/-- Select the candidate words flagged by a mask. Reverse the selected
words onto stack three, then restore their order on stack four. -/
def sift : Table SiftPC
  | .start, _ => some (.scan,.stay,.stay,.push false,.stay)
  | .scan, (some true,some true,_,_) => some (.flag,.pop,.pop,.stay,.stay)
  | .scan, (some false,some false,_,_) => some (.emit,.pop,.pop,.stay,.push false)
  | .flag, (_,some true,_,_) => some (.moveT,.stay,.pop,.push false,.stay)
  | .flag, (_,some false,_,_) => some (.dropT,.stay,.pop,.stay,.stay)
  | .dropT, (_, _, _, some true) => some (.dropB, .stay, .stay, .stay, .pop)
  | .dropT, (_, _, _, some false) => some (.scan, .stay, .stay, .stay, .pop)
  | .dropB, (_, _, _, some _) => some (.dropT, .stay, .stay, .stay, .pop)
  | .moveT, (_, _, _, some true) => some (.moveB, .stay, .stay, .stay, .pop)
  | .moveT, (_, _, _, some false) => some (.scan, .stay, .stay, .push true, .pop)
  | .moveB, (_, _, _, some b) => some (.moveP, .stay, .stay, .push b, .pop)
  | .moveP, _ => some (.moveT, .stay, .stay, .push true, .stay)
  | .emit, (_, _, some true, _) => some (.backT, .stay, .stay, .pop, .push false)
  | .emit, (_, _, some false, _) => some (.done, .stay, .stay, .pop, .stay)
  | .backT, (_, _, some true, _) => some (.backB, .stay, .stay, .pop, .stay)
  | .backT, (_, _, some false, _) => some (.emit, .stay, .stay, .pop, .push true)
  | .backB, (_, _, some b, _) => some (.backP, .stay, .stay, .pop, .push b)
  | .backP, _ => some (.backT, .stay, .stay, .stay, .push true)
  | _, _ => none

def siftWords {α : Type*} (key : α → Tape) : List α → Tape → Tape
  | [], v => v
  | x :: xs, v => protect (key x).reverse (siftWords key xs v)

def siftSelected {α : Type*} (key : α → Tape) : List α → Tape → Tape
  | [], v => false :: v
  | x :: xs, v => true :: protect (key x).reverse (siftSelected key xs v)

def siftPile {α : Type*} (key : α → Tape) : List α → Tape → Tape
  | [], s => s
  | y :: ys, s => siftPile key ys (true :: protect (key y) s)

theorem sift_drop (w s1 s2 s3 s4 : Tape) :
    drive sift (2 * w.length + 1) (SiftPC.dropT, s1, s2, s3, protect w s4) =
      some (SiftPC.scan, s1, s2, s3, s4) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,show 2*(w.length+1)+1 = 2*w.length+1+2 by omega]
    exact ih

#print axioms sift_drop
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_move (w r s1 s2 s3 s4 : Tape) :
    drive sift (3 * w.length + 1) (SiftPC.moveT, s1, s2, protect r s3, protect w s4) =
      some (SiftPC.scan, s1, s2, true :: protect (w.reverse ++ r) s3, s4) := by
  induction w generalizing r with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(w.length+1)+1 = 3*w.length+1+3 by omega]
    exact ih (b::r)

#print axioms sift_move
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem sift_back (w r s1 s2 s3 s4 : Tape) :
    drive sift (3 * w.length + 1) (SiftPC.backT, s1, s2, protect w s3, protect r s4) =
      some (SiftPC.emit, s1, s2, s3, true :: protect (w.reverse ++ r) s4) := by
  induction w generalizing r with
  | nil => rfl
  | cons b w ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(w.length+1)+1 = 3*w.length+1+3 by omega]
    exact ih (b::r)

#print axioms sift_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
