import CorrelationClustering.AstraDeviceSharedDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive IngestPC where
  | width | skip | mask | take | next | key | mark (b : Bool) | restore | data | copy | done
  deriving Fintype

/-- Count a label word and the set U. Read each child's bare mask
using the resulting counter, then copy the framed closed rows. -/
def ingest : Table IngestPC
  | .width, (some true,_,_,_) => some (.skip,.pop,.stay,.push true,.stay)
  | .skip, _ => some (.width,.pop,.stay,.stay,.stay)
  | .width, _ => some (.mask,.pop,.stay,.push false,.stay)
  | .mask, (some true,_,_,_) => some (.take,.pop,.stay,.push true,.stay)
  | .take, (some b,_,_,_) => some (.mask,.pop,.stay,.stay,.push b)
  | .mask, _ => some (.next,.pop,.stay,.stay,.stay)
  | .next, (some true,_,_,_) => some (.key,.pop,.push true,.stay,.push false)
  | .next, _ => some (.done,.pop,.stay,.stay,.stay)
  | .key, (some b,_,some true,_) => some (.mark b,.pop,.push true,.pop,.push true)
  | .mark b, _ => some (.key,.stay,.push b,.stay,.stay)
  | .key, _ => some (.restore,.stay,.push false,.stay,.stay)
  | .restore, (_,_,_,some true) => some (.restore,.stay,.stay,.push true,.pop)
  | .restore, _ => some (.data,.stay,.stay,.stay,.pop)
  | .data, (some true,_,_,_) => some (.copy,.pop,.push true,.stay,.stay)
  | .copy, (some b,_,_,_) => some (.data,.pop,.push b,.stay,.stay)
  | .data, _ => some (.next,.pop,.push false,.stay,.stay)
  | _, _ => none

theorem ingest_width (x a z v : Tape) :
    drive ingest (2*x.length+1) (.width,protect x a,[],z,v) =
      some (.mask,a,[],false::(unary x.length ++ z),v) := by
  induction x generalizing z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      unary,List.replicate_add,List.append_assoc]
    exact ih (true::z)

#print axioms ingest_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ingest_mask (x a z v : Tape) :
    drive ingest (2*x.length+1) (.mask,protect x a,[],z,v) =
      some (.next,a,[],unary x.length ++ z,x.reverse ++ v) := by
  induction x generalizing z v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      unary,List.replicate_add,List.append_assoc,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    exact ih (true::z) (b::v)

#print axioms ingest_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ingest_key (x a t z v : Tape) :
    drive ingest (2*x.length+1) (.key,x ++ a,t,unary x.length ++ (false::z),v) =
      some (.restore,a,(protect x []).reverse ++ t,false::z,unary x.length ++ v) := by
  induction x generalizing t v with
  | nil => cases a <;> rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      show protect (b::x) [] = true::b::protect x [] by rfl,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      show unary (x.length+1) ++ v = unary x.length ++ (true::v) by
        rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (b::true::t) (true::v)

#print axioms ingest_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ingest_restore (k : ℕ) (a t z v : Tape) :
    drive ingest (k+1) (.restore,a,t,z,unary k ++ (false::v)) =
      some (.data,a,t,unary k ++ z,v) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) ++ z = unary k ++ (true::z) by
      rw [unary,unary,List.replicate_add,List.append_assoc]; rfl]
    exact ih (true::z)

#print axioms ingest_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ingest_data (x a t z v : Tape) :
    drive ingest (2*x.length+1) (.data,protect x a,t,z,v) =
      some (.next,a,(protect x []).reverse ++ t,z,v) := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega,
      show protect (b::x) [] = true::b::protect x [] by rfl,
      List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc]
    exact ih (b::true::t)

#print axioms ingest_data
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
