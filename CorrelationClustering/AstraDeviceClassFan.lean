import CorrelationClustering.AstraDeviceChildFromClasses

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ClassFanPC where
  | again | base | read | bit | tag | emit | copy | mark | clear | skip | done
  deriving Fintype

/-- One mask and a unary call count suffice. Count the bits while
copying the mask, producing the size field of each class call. -/
def classFan : Table ClassFanPC
  | .again, (some true,_,_,_) => some (.base,.pop,.push false,.stay,.push false)
  | .base, _ => some (.read,.push false,.stay,.stay,.stay)
  | .read, (_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit, (_,_,some b,_) => some (.tag,.push b,.stay,.pop,.stay)
  | .tag, _ => some (.read,.push true,.stay,.stay,.stay)
  | .read, (_,_,some false,_) => some (.emit,.stay,.stay,.stay,.stay)
  | .emit, (some true,_,_,_) => some (.copy,.pop,.stay,.stay,.stay)
  | .copy, (some b,_,_,_) => some (.mark,.pop,.push true,.push b,.push b)
  | .mark, _ => some (.emit,.stay,.push true,.push true,.push true)
  | .emit, (some false,_,_,_) => some (.again,.pop,.push true,.stay,.stay)
  | .again, (some false,_,_,_) => some (.clear,.pop,.stay,.stay,.stay)
  | .clear, (_,_,some true,_) => some (.skip,.push true,.stay,.pop,.stay)
  | .skip, _ => some (.clear,.stay,.stay,.pop,.stay)
  | .clear, (_,_,some false,_) => some (.done,.push false,.stay,.pop,.stay)
  | _, _ => none

theorem class_fan_read (x a t z v : Tape) :
    drive classFan (3*x.length+1) (.read,a,t,protect x z,v) =
      some (.emit,pushChunk x a,t,false::z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::a)

#print axioms class_fan_read
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_fan_emit (x a t z v : Tape) :
    drive classFan (3*x.length+1) (.emit,protect x a,t,z,v) =
      some (.again,a,true::pushChunk (unary x.length) t,pushChunk x z,pushChunk x v) := by
  induction x generalizing t z v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,
      show unary (x.length+1) = true::unary x.length by rfl,park_cons,park_cons,park_cons]
    exact ih (true::true::t) (true::b::z) (true::b::v)

#print axioms class_fan_emit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_fan_clear (x a t z v : Tape) :
    Stops classFan (.clear,a,t,protect x z,v)
      (.done,false::(unary x.length ++ a),t,z,v) (2*x.length+1) := by
  induction x generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega,
      show unary (x.length+1) = unary x.length ++ [true] by
        unfold unary; rw [List.replicate_add]; rfl,
      List.append_assoc,List.singleton_append]
    exact ⟨(ih (true::a)).1,rfl⟩

#print axioms class_fan_clear
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
