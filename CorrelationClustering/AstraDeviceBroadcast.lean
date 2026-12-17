import CorrelationClustering.AstraDeviceRowDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive BroadcastPC where
  | erase | load | next | base | pool | mark | back | put | flag | read | take | tip
  | key | bit | mid | tag | clear | done
  deriving Fintype

/-- Duplicate the child pool while restoring it on stack two. Frame
each generated vertex word twice to form the first stack of gridFeed. -/
def broadcast : Table BroadcastPC
  | .erase, (_,_,some _,_) => some (.erase,.stay,.stay,.pop,.stay)
  | .erase, _ => some (.load,.pop,.stay,.push false,.stay)
  | .load, (_,_,_,some true) => some (.load,.stay,.stay,.push true,.pop)
  | .load, _ => some (.next,.stay,.stay,.stay,.pop)
  | .next, (_,_,some true,_) => some (.base,.push false,.stay,.pop,.stay)
  | .base, _ => some (.pool,.stay,.stay,.push false,.stay)
  | .next, _ => some (.clear,.stay,.stay,.pop,.stay)
  | .pool, (_,some b,_,_) => some (.mark,.push b,.pop,.push b,.stay)
  | .mark, _ => some (.pool,.push true,.stay,.push true,.stay)
  | .pool, _ => some (.back,.push false,.stay,.stay,.stay)
  | .back, (_,_,some true,_) => some (.put,.stay,.stay,.pop,.stay)
  | .put, (_,_,some b,_) => some (.back,.stay,.push b,.pop,.stay)
  | .back, _ => some (.read,.push true,.stay,.stay,.stay)
  | .read, (_,_,_,some true) => some (.take,.stay,.stay,.stay,.pop)
  | .take, (_,_,_,some b) => some (.tip,.stay,.stay,.push b,.pop)
  | .tip, _ => some (.read,.stay,.stay,.push true,.stay)
  | .read, _ => some (.key,.stay,.stay,.stay,.pop)
  | .key, (_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit, (_,_,some b,_) => some (.mid,.push b,.stay,.pop,.stay)
  | .mid, _ => some (.tag,.push true,.stay,.stay,.stay)
  | .tag, _ => some (.flag,.push true,.stay,.stay,.stay)
  | .flag, _ => some (.key,.push true,.stay,.stay,.stay)
  | .key, _ => some (.next,.push true,.stay,.pop,.stay)
  | .clear, (_,some _,_,_) => some (.clear,.stay,.pop,.stay,.stay)
  | .clear, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem broadcast_pool (x y a z v : Tape) :
    drive broadcast (2*x.length+1) (.pool,protect y a,x,protect y z,v) =
      some (.back,false::protect (x.reverse ++ y) a,[],protect (x.reverse ++ y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms broadcast_pool
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem broadcast_back (x y a z v : Tape) :
    drive broadcast (2*x.length+1) (.back,a,y,protect x z,v) =
      some (.read,true::a,x.reverse ++ y,false::z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms broadcast_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem broadcast_read (x y a t z v : Tape) :
    drive broadcast (3*x.length+1) (.read,a,t,protect y z,protect x v) =
      some (.key,a,t,protect (x.reverse ++ y) z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms broadcast_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem broadcast_key (x y a t s z v : Tape) :
    drive broadcast (5*x.length+1) (.key,protect (protect y t) a,s,protect x z,v) =
      some (.next,true::protect (protect (x.reverse ++ y) t) a,s,z,v) := by
  induction x generalizing y with
  | nil => rfl
  | cons d x ih =>
    rw [List.length_cons,show 5*(x.length+1)+1 = (5*x.length+1)+1+1+1+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (d::y)

#print axioms broadcast_key
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
