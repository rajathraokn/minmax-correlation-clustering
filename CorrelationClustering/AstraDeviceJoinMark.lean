import CorrelationClustering.AstraDeviceRecordGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive GluePC where
  | start | right | save | left | push | back | done
  deriving Fintype

/-- Concatenate the two entry words, exposing the active table
which was preserved beneath the second output frame. -/
def glue : Table GluePC
  | .start, _ => some (.left,.stay,.stay,.pop,.pop)
  | .right, (_,some true,_,_) => some (.save,.stay,.pop,.stay,.stay)
  | .save, (_,some b,_,_) => some (.right,.stay,.pop,.stay,.push b)
  | .right, _ => some (.back,.stay,.pop,.stay,.stay)
  | .left, (some true,_,_,_) => some (.push,.pop,.stay,.stay,.stay)
  | .push, (some b,_,_,_) => some (.left,.pop,.stay,.stay,.push b)
  | .left, _ => some (.right,.pop,.stay,.stay,.stay)
  | .back, (_,_,_,some b) => some (.back,.push b,.stay,.stay,.pop)
  | .back, _ => some (.done,.stay,.stay,.stay,.stay)
  | _, _ => none

theorem join_right (x y t v : Tape) :
    drive glue (2*y.length+1) (.right,x,protect y t,[],v) =
      some (.back,x,t,[],y.reverse ++ v) := by
  induction y generalizing v with
  | nil => rfl
  | cons b y ih =>
    rw [List.length_cons,show 2*(y.length+1)+1 = (2*y.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

#print axioms join_right
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem join_left (x t v : Tape) :
    drive glue (2*x.length+1) (.left,protect x [],t,[],v) =
      some (.right,[],t,[],x.reverse ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+1+1 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::v)

#print axioms join_left
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem join_back (x t v : Tape) :
    Stops glue (.back,x,t,[],v) (.done,v.reverse ++ x,t,[],[]) (v.length+1) := by
  induction v generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨(ih (b::x)).1,rfl⟩

#print axioms join_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem join_mark (x y t : Tape) :
    Stops glue (.start,protect x [],protect y t,[false],[false]) (.done,x ++ y,t,[],[])
      (3*(x.length+y.length)+4) := by
  have a := join_left x (protect y t) []
  have b := join_right [] y t x.reverse
  have g := join_back [] t (y.reverse ++ x.reverse)
  simp only [List.append_nil,List.length_append,List.length_reverse,List.reverse_append,
    List.reverse_reverse] at a g
  have start : drive glue 1 (.start,protect x [],protect y t,[false],[false]) =
      some (.left,protect x [],protect y t,[],[]) := rfl
  rw [show 3*(x.length+y.length)+4 =
    1+((2*x.length+1)+((2*y.length+1)+(y.length+x.length+1))) by omega]
  exact stops_after start (stops_after a (stops_after b g))

#print axioms join_mark
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
