import CorrelationClustering.AstraDeviceCentreFinish

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive CentreSizePC where
  | start | read | bit | tag | back | take | mark | done
  deriving Fintype

/-- Count a pass mask without disturbing its bits or the accumulated
count of earlier centres. The new unary prefix is consumed by selection. -/
def centreSize : Table CentreSizePC
  | .start, _ => some (.read,.push false,.stay,.push false,.stay)
  | .read, (_,some true,_,_) => some (.bit,.push true,.pop,.stay,.stay)
  | .bit, (_,some b,_,_) => some (.tag,.stay,.pop,.push b,.stay)
  | .tag, _ => some (.read,.stay,.stay,.push true,.stay)
  | .read, (_,some false,_,_) => some (.back,.stay,.stay,.stay,.stay)
  | .back, (_,_,some true,_) => some (.take,.stay,.stay,.pop,.stay)
  | .take, (_,_,some b,_) => some (.mark,.stay,.push b,.pop,.stay)
  | .mark, _ => some (.back,.stay,.push true,.stay,.stay)
  | .back, (_,_,some false,_) => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem centre_count (x a t z v : Tape) :
    drive centreSize (3*x.length+1) (.read,a,protect x t,z,v) =
      some (.back,unary x.length ++ a,false::t,pushChunk x z,v) := by
  induction x generalizing a z with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons,
      show unary (x.length+1) = unary x.length ++ [true] by
        unfold unary; rw [List.replicate_add]; rfl,
      List.append_assoc,List.singleton_append]
    exact ih (true::a) (true::b::z)

#print axioms centre_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem centre_restore (x a t z v : Tape) :
    Stops centreSize (.back,a,t,protect x z,v) (.done,a,pushChunk x t,z,v) (3*x.length+1) := by
  induction x generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = 3*x.length+1+3 by omega,park_cons]
    exact ⟨(ih (true::b::t)).1,rfl⟩

#print axioms centre_restore
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem centre_size (x a t z v : Tape) :
    Stops centreSize (.start,a,protect x t,z,v)
      (.done,unary x.length ++ (false::a),protect x t,z,v) (6*x.length+3) := by
  have g := centre_count x (false::a) t (false::z) v
  have h := centre_restore x.reverse (unary x.length ++ (false::a)) (false::t) z v
  rw [pushChunk,← tagged_protect] at g
  rw [List.length_reverse,pushChunk,List.reverse_reverse,← tagged_protect] at h
  rw [show 6*x.length+3 = (3*x.length+1+(3*x.length+1))+1 by omega]
  exact ⟨(stops_after g h).1,rfl⟩

#print axioms centre_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
