import CorrelationClustering.AstraDeviceReturnRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive LeafPC where
  | start | count | next | mark | bit | tag | drain | out | done
  deriving Fintype

/-- Turn the counter stream into the same representation as a
completed recursive call, leaving both saved tapes untouched. -/
def leafTable : Table LeafPC
  | .start, (_,_,some _,_) => some (.start,.stay,.stay,.pop,.stay)
  | .start, (_,_,none,_) => some (.count,.stay,.stay,.stay,.stay)
  | .count, (_,_,_,some true) => some (.count,.push true,.stay,.stay,.pop)
  | .count, (_,_,_,some false) => some (.next,.stay,.stay,.stay,.pop)
  | .next, (some true,_,_,_) => some (.mark,.pop,.stay,.push false,.stay)
  | .mark, (_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit, (_,_,_,some b) => some (.tag,.stay,.stay,.push b,.pop)
  | .tag, _ => some (.mark,.stay,.stay,.push true,.stay)
  | .mark, (_,_,_,some false) => some (.next,.stay,.stay,.stay,.pop)
  | .next, (some false,_,_,_) => some (.drain,.pop,.stay,.stay,.stay)
  | .drain, (_,_,some b,_) => some (.drain,.push b,.stay,.pop,.stay)
  | .drain, (_,_,none,_) => some (.out,.stay,.stay,.stay,.stay)
  | .out, (some b,_,_,_) => some (.out,.pop,.stay,.stay,.push b)
  | .out, (none,_,_,_) => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem leaf_clear (x t v : Tape) :
    drive leafTable (x.length+1) (.start,[false],t,x,v) = some (.count,[false],t,[],v) := by
  induction x with
  | nil => rfl
  | cons _ _ ih => exact ih

#print axioms leaf_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem leaf_count (n : ℕ) (a t v : Tape) :
    drive leafTable (n+1) (.count,a,t,[],unary n ++ (false::v)) =
      some (.next,unary n ++ a,t,[],v) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) ++ a = unary n ++ (true::a) by
      rw [show unary (n+1) = unary n ++ [true] from List.replicate_add ..]
      simp]
    exact ih (true::a)

#print axioms leaf_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem leaf_mark (x a t z v : Tape) :
    drive leafTable (3*x.length+1) (.mark,a,t,z,protect x v) =
      some (.next,a,t,tagged x.reverse ++ z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      List.reverse_cons,tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::z)

#print axioms leaf_mark
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
