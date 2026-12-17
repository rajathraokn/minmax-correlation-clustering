import CorrelationClustering.AstraDeviceChildBottom

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive ChildMaskPC where
  | next | head | gap | flag | mask | bit | tag
  | emit | one | take | mark | stop | tail | copy | put | done
  deriving Fintype

/-- Turn each forward mask into the exact protected block of a
depth-zero child. Stack one is restored between blocks. -/
def childMasks : Table ChildMaskPC
  | .next, (_,some true,_,_) => some (.head,.push false,.pop,.stay,.push true)
  | .head, _ => some (.gap,.stay,.stay,.stay,.push true)
  | .gap, _ => some (.flag,.stay,.stay,.stay,.push false)
  | .flag, _ => some (.mask,.stay,.stay,.stay,.push true)
  | .mask, (_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit, (_,some b,_,_) => some (.tag,.push b,.pop,.stay,.stay)
  | .tag, _ => some (.mask,.push true,.stay,.stay,.stay)
  | .mask, (_,some false,_,_) => some (.emit,.stay,.pop,.stay,.stay)
  | .emit, (some true,_,_,_) => some (.one,.pop,.stay,.stay,.push true)
  | .one, _ => some (.take,.stay,.stay,.stay,.push true)
  | .take, (some b,_,_,_) => some (.mark,.pop,.stay,.stay,.push b)
  | .mark, _ => some (.emit,.stay,.stay,.stay,.push true)
  | .emit, (some false,_,_,_) => some (.stop,.pop,.stay,.stay,.push false)
  | .stop, _ => some (.next,.stay,.stay,.stay,.push true)
  | .next, (_,some false,_,_) => some (.tail,.stay,.pop,.stay,.stay)
  | .tail, (_,some true,_,_) => some (.copy,.stay,.pop,.stay,.stay)
  | .copy, (_,some b,_,_) => some (.put,.stay,.pop,.stay,.push b)
  | .put, _ => some (.tail,.stay,.stay,.stay,.push true)
  | .tail, (_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

theorem child_mask_reverse (x a t z v : Tape) :
    drive childMasks (3*x.length+1) (.mask,a,protect x t,z,v) =
      some (.emit,pushChunk x a,t,z,v) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ih (true::b::a)

#print axioms child_mask_reverse
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_mask_emit (x a t z v : Tape) :
    drive childMasks (4*x.length+2) (.emit,protect x a,t,z,v) =
      some (.next,a,t,z,pushChunk (protect x []) v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 4*(x.length+1)+2 = 4*x.length+2+4 by omega]
    change _ = some (_,a,t,z,pushChunk (true::b::protect x []) v)
    rw [park_cons,park_cons]
    exact ih (true::b::true::true::v)

#print axioms child_mask_emit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem child_mask_tail (x a t z v : Tape) :
    Stops childMasks (.tail,a,protect x t,z,v)
      (.done,a,t,z,pushChunk x v) (3*x.length+1) := by
  induction x generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ⟨(ih (true::b::v)).1,rfl⟩

#print axioms child_mask_tail
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
