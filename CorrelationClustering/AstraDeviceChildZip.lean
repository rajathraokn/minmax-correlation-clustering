import CorrelationClustering.AstraDeviceChildKeys

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ZipRowPC where
  | next | key | bit | tag | value | read | put | drain | out | done
  deriving Fintype

/-- Pair the last key with the last result, then reverse each
individual record onto the accumulator. The keys delimit the batch. -/
def zipRows : Table ZipRowPC
  | .next, (_,_,_,some _) => some (.key,.stay,.stay,.push false,.stay)
  | .key, (_,_,_,some true) => some (.bit,.stay,.stay,.stay,.pop)
  | .bit, (_,_,_,some b) => some (.tag,.stay,.stay,.push b,.pop)
  | .tag, _ => some (.key,.stay,.stay,.push true,.stay)
  | .key, (_,_,_,some false) => some (.value,.stay,.stay,.stay,.pop)
  | .value, (_,some true,_,_) => some (.read,.stay,.pop,.stay,.stay)
  | .read, (_,some b,_,_) => some (.put,.stay,.pop,.push b,.stay)
  | .put, _ => some (.value,.stay,.stay,.push true,.stay)
  | .value, (_,some false,_,_) => some (.drain,.stay,.pop,.push true,.stay)
  | .drain, (_,_,some b,_) => some (.drain,.push b,.stay,.pop,.stay)
  | .drain, (_,_,none,_) => some (.next,.stay,.stay,.stay,.stay)
  | .next, (_,_,_,none) => some (.out,.stay,.push false,.stay,.stay)
  | .out, (some b,_,_,_) => some (.out,.pop,.push b,.stay,.stay)
  | .out, (none,_,_,_) => some (.done,.stay,.push true,.stay,.stay)
  | _, _ => none

theorem child_zip_key (x a t z v : Tape) :
    drive zipRows (3*x.length+1) (.key,a,t,z,protect x v) =
      some (.value,a,t,pushChunk x z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::z)

#print axioms child_zip_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_zip_value (x a t z v : Tape) :
    drive zipRows (3*x.length+1) (.value,a,protect x t,z,v) =
      some (.drain,a,t,true::pushChunk x z,v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::z)

#print axioms child_zip_value
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_zip_drain (a t z v : Tape) :
    drive zipRows (z.length+1) (.drain,a,t,z,v) =
      some (.next,z.reverse ++ a,t,[],v) := by
  induction z generalizing a with
  | nil => rfl
  | cons b z ih =>
    rw [List.reverse_cons,List.append_assoc]
    exact ih (b::a)

#print axioms child_zip_drain
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
