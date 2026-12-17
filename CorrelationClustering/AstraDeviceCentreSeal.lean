import CorrelationClustering.AstraDeviceCentrePass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive CentreSealPC where
  | start | read | bit | tag | done
  deriving Fintype

/-- After the last pass, move the shared mask to the head of the
class call stream, preserving the centre count on stack one. -/
def centreSeal : Table CentreSealPC
  | .start, _ => some (.read,.stay,.stay,.push false,.stay)
  | .read, (_,some true,_,_) => some (.bit,.stay,.pop,.stay,.stay)
  | .bit, (_,some b,_,_) => some (.tag,.stay,.pop,.push b,.stay)
  | .tag, _ => some (.read,.stay,.stay,.push true,.stay)
  | .read, (_,some false,_,_) => some (.done,.stay,.pop,.stay,.stay)
  | _, _ => none

theorem centre_seal_bits (x a t z v : Tape) :
    Stops centreSeal (.read,a,protect x t,z,v) (.done,a,t,pushChunk x z,v) (3*x.length+1) := by
  induction x generalizing z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ⟨(ih (true::b::z)).1,rfl⟩

#print axioms centre_seal_bits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem centre_seal (x a t z v : Tape) :
    Stops centreSeal (.start,a,protect x.reverse t,z,v)
      (.done,a,t,protect x z,v) (3*x.length+2) := by
  have h := centre_seal_bits x.reverse a t (false::z) v
  rw [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at h
  exact ⟨h.1,rfl⟩

#print axioms centre_seal
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
