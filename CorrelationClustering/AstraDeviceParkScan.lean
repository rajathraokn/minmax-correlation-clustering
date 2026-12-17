import CorrelationClustering.AstraDeviceLeafBound

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- The mask and flags delimit the doubled unary width. Record all
bits, including delimiters, so the caller state can be restored. -/
inductive ParkField where
  | mask | bit | flags | skip | skipTwo | width | half | rest
  deriving Fintype

def parkNext : ParkField → Bool → ParkField
  | .mask, true => .bit
  | .mask, false => .flags
  | .bit, _ => .mask
  | .flags, true => .skip
  | .flags, false => .width
  | .skip, _ => .skipTwo
  | .skipTwo, _ => .flags
  | .width, true => .half
  | .width, false => .rest
  | .half, _ => .width
  | .rest, _ => .rest

inductive ParkPC where
  | start | scan (p : ParkField) | tag (p : ParkField)
  | zeros | count | mark | size | done
  deriving Fintype

def parkLeaf : Table ParkPC
  | .start, _ => some (.scan .mask,.stay,.push false,.stay,.stay)
  | .scan p, (_,_,some b,_) =>
    some (.tag (parkNext p b),.stay,.push b,.pop,match p with
      | .half => .push false
      | _ => .stay)
  | .tag p, _ => some (.scan p,.stay,.push true,.stay,.stay)
  | .scan .rest, (_,_,none,_) => some (.zeros,.stay,.stay,.stay,.stay)
  | .zeros, (_,_,_,some b) => some (.zeros,.stay,.stay,.push b,.pop)
  | .zeros, (_,_,_,none) => some (.count,.stay,.push false,.stay,.stay)
  | .count, (some b,_,_,_) => some (.mark,.pop,.push b,.stay,.push true)
  | .mark, _ => some (.count,.stay,.push true,.stay,.stay)
  | .count, (none,_,_,_) => some (.size,.stay,.stay,.stay,.stay)
  | .size, (_,_,_,some b) => some (.size,.push b,.stay,.stay,.pop)
  | .size, (_,_,_,none) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem park_cons (b : Bool) (x t : Tape) :
    pushChunk (b::x) t = pushChunk x (true::b::t) := by
  exact push_chunk [b] x t

#print axioms park_cons
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem park_mask (x a t z v : Tape) :
    drive parkLeaf (4*x.length+2) (.scan .mask,a,t,protect x z,v) =
      some (.scan .flags,a,pushChunk (protect x []) t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 4*(x.length+1)+2 = 4*x.length+2+4 by omega]
    change _ = some (_,a,pushChunk (true::b::protect x []) t,z,v)
    rw [park_cons,park_cons]
    exact ih (true::b::true::true::t)

#print axioms park_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem park_flags (xs : List (Fin n)) (b u : Fin n → Bool) (a t z v : Tape) :
    let flags := framed (fun c => [b c,u c]) xs
    drive parkLeaf (6*xs.length+2) (.scan .flags,a,t,flags ++ z,v) =
      some (.scan .width,a,pushChunk flags t,z,v) := by
  induction xs generalizing t with
  | nil => rfl
  | cons c xs ih =>
    intro flags
    rw [List.length_cons,show 6*(xs.length+1)+2 = 6*xs.length+2+6 by omega]
    change _ = some (_,a,pushChunk (true::b c::u c::framed (fun i => [b i,u i]) xs) t,z,v)
    rw [park_cons,park_cons,park_cons]
    exact ih (true::u c::true::b c::true::true::t)

#print axioms park_flags
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
