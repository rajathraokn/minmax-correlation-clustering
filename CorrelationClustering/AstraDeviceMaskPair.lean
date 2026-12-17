import CorrelationClustering.AstraDeviceEntrySpace

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive MaskPC where
  | start | sweep | mark | send | take | seal | again | bit | tag | done
  deriving Fintype

/-- Count the first mask while moving it above the second mask. The two
middle stacks supply temporary space without losing their original data. -/
def maskPair : Table MaskPC
  | .start, _ => some (.sweep,.stay,.push false,.push false,.stay)
  | .sweep, (some b,_,_,_) => some (.mark,.pop,.push b,.push true,.stay)
  | .mark, _ => some (.sweep,.stay,.push true,.push true,.stay)
  | .sweep, _ => some (.send,.stay,.stay,.stay,.push false)
  | .send, (_,some true,_,_) => some (.take,.stay,.pop,.stay,.stay)
  | .take, (_,some b,_,_) => some (.seal,.push true,.pop,.stay,.push b)
  | .seal, _ => some (.send,.stay,.stay,.stay,.push true)
  | .send, _ => some (.again,.push false,.pop,.stay,.stay)
  | .again, (_,_,some true,_) => some (.bit,.stay,.stay,.pop,.stay)
  | .bit, _ => some (.tag,.push true,.stay,.pop,.stay)
  | .tag, _ => some (.again,.push true,.stay,.stay,.stay)
  | .again, _ => some (.done,.stay,.stay,.pop,.stay)
  | _, _ => none

theorem mask_stage (p t x u y z : Tape) :
    drive maskPair (2*p.length+1) (.sweep,p,protect y t,protect z x,u) =
      some (.send,[],protect (p.reverse ++ y) t,protect (unary p.length ++ z) x,protect [] u) := by
  induction p generalizing y z with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,show 2*(p.length+1)+1 = (2*p.length+1)+1+1 by omega,
      show unary (p.length+1) = unary p.length ++ [true] from List.replicate_add ..]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::y) (true::z)

#print axioms mask_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_send (p a t x u y : Tape) :
    drive maskPair (3*p.length+1) (.send,a,protect p t,x,protect y u) =
      some (.again,protect [] (unary p.length ++ a),t,x,protect (p.reverse ++ y) u) := by
  induction p generalizing a y with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,show 3*(p.length+1)+1 = (3*p.length+1)+1+1+1 by omega,
      show unary (p.length+1) = unary p.length ++ [true] from List.replicate_add ..]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (true::a) (b::y)

#print axioms mask_send
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_unary (p a t x v y : Tape) :
    drive maskPair (3*p.length+1) (.again,protect y a,t,protect p x,v) =
      some (.done,protect (unary p.length ++ y) a,t,x,v) := by
  induction p generalizing y with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,show 3*(p.length+1)+1 = (3*p.length+1)+1+1+1 by omega,
      show unary (p.length+1) = unary p.length ++ [true] from List.replicate_add ..]
    simp only [List.append_assoc,List.singleton_append]
    exact ih (true::y)

#print axioms mask_unary
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem mask_pair (p t x u : Tape) :
    let a := unary p.length
    Stops maskPair (.start,p,t,x,u) (.done,protect a a,t,x,protect p u) (8*p.length+4) := by
  intro a
  have h := mask_stage p t x u [] []
  have g := mask_send p.reverse [] t (protect a x) u []
  have f := mask_unary a a t x (protect p u) []
  have len : a.length = p.length := List.length_replicate ..
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse,len] at h g f
  refine ⟨?_,rfl⟩
  rw [show 8*p.length+4 = (2*p.length+1+((3*p.length+1)+(3*p.length+1)))+1 by omega]
  change drive maskPair (2*p.length+1+((3*p.length+1)+(3*p.length+1)))
    (.sweep,p,protect [] t,protect [] x,u) = _
  rw [drive_join _ h]
  change drive maskPair _ (.send,[],protect p.reverse t,protect a x,protect [] u) = _
  rw [drive_join _ g]
  exact f

#print axioms mask_pair
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
