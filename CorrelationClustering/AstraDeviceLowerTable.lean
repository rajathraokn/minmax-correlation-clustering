import CorrelationClustering.AstraDeviceStrictColumns

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive LowerPC where
  | start | next | sign
  | read (s nz c : Bool) | left (s nz c : Bool)
  | right (s nz c : Bool) | tag (s nz c : Bool)
  | back (b : Bool) | low (b : Bool) | high (b : Bool)
  | mark (b : Bool) | emit | done
  deriving Fintype

/-- Decrement the denominator and distinguish a negative numerator
from zero. Each completed record is pushed onto the fourth stack. -/
def lowerTable : Table LowerPC
  | .start, _ => some (.next,.stay,.stay,.stay,.push false)
  | .next, (some true,_,_,_) => some (.sign,.pop,.stay,.push false,.push false)
  | .next, (some false,_,_,_) => some (.done,.pop,.stay,.stay,.stay)
  | .sign, (some b,_,_,_) => some (.read b false true,.pop,.stay,.stay,.stay)
  | .read s nz c, (some true,_,_,_) => some (.left s nz c,.pop,.stay,.stay,.stay)
  | .left s nz c, (some x,_,_,_) => some (.right s (nz || x) c,.pop,.stay,.push x,.stay)
  | .right s nz c, (some y,_,_,_) =>
    some (.tag s nz (c && !y),.pop,.stay,.push (y != c),.stay)
  | .tag s nz c, _ => some (.read s nz c,.stay,.stay,.push true,.stay)
  | .read s nz _, (some false,_,_,_) => some (.back (s && nz),.pop,.stay,.stay,.stay)
  | .back b, (_,_,some true,_) => some (.low b,.stay,.stay,.pop,.stay)
  | .low b, (_,_,some y,_) => some (.high b,.stay,.stay,.pop,.push y)
  | .high b, (_,_,some x,_) => some (.mark b,.stay,.stay,.pop,.push x)
  | .mark b, _ => some (.back b,.stay,.stay,.stay,.push true)
  | .back b, (_,_,some false,_) => some (.emit,.stay,.stay,.pop,.push b)
  | .emit, _ => some (.next,.stay,.stay,.stay,.push true)
  | _, _ => none

def seenNumerator (nz : Bool) (xs : Columns) :=
  nz || decide (0 < columnValue Prod.fst xs)

theorem lower_seen (nz x y : Bool) (xs : Columns) :
    seenNumerator nz ((x,y)::xs) = seenNumerator (nz || x) xs := by
  cases nz <;> cases x <;> simp [seenNumerator,columnValue]

#print axioms lower_seen
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lower_read (xs : Columns) (s nz c : Bool) (a t z v : Tape) :
    drive lowerTable (4*xs.length+1) (.read s nz c,columnTape xs a,t,z,v) =
      some (.back (s && seenNumerator nz xs),a,t,reverseColumns (lowerColumns c xs) z,v) := by
  induction xs generalizing nz c z with
  | nil => simp only [seenNumerator,columnValue,lt_self_iff_false,decide_false,Bool.or_false]; rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    rw [List.length_cons,show 4*(xs.length+1)+1 = 4*xs.length+1+4 by omega,lower_seen]
    exact ih (nz || x) (c && !y) (true::(y != c)::x::z)

#print axioms lower_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem lower_back (xs : Columns) (b : Bool) (a t z v : Tape) :
    drive lowerTable (4*xs.length) (.back b,a,t,reverseColumns xs z,false::v) =
      some (.back b,a,t,z,columnTape xs v) := by
  induction xs generalizing z with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    rw [List.length_cons,show 4*(xs.length+1) = 4*xs.length+4 by omega,
      reverseColumns,drive_join _ (ih _)]
    rfl

#print axioms lower_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
