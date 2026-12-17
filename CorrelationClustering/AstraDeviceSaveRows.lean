import CorrelationClustering.AstraDeviceStoredRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive SavePC where
  | start | take | mark | back | give | tag | done
  deriving Fintype

/-- Duplicate the fourth stack on top of stack three as a framed word.
The first stack supplies temporary storage above a fresh delimiter. -/
def saveTable : Table SavePC
  | .start, _ => some (.take,.push false,.stay,.push false,.stay)
  | .take, (_,_,_,some b) => some (.mark,.push b,.stay,.stay,.pop)
  | .mark, _ => some (.take,.push true,.stay,.stay,.stay)
  | .take, _ => some (.back,.stay,.stay,.stay,.stay)
  | .back, (some true,_,_,_) => some (.give,.pop,.stay,.stay,.stay)
  | .give, (some b,_,_,_) => some (.tag,.pop,.stay,.push b,.push b)
  | .tag, _ => some (.back,.stay,.stay,.push true,.stay)
  | .back, _ => some (.done,.pop,.stay,.stay,.stay)
  | _, _ => none

theorem save_rows_out (x a t z : Tape) :
    drive saveTable (2*x.length+1) (.take,a,t,z,x) =
      some (.back,tagged x.reverse ++ a,t,z,[]) := by
  induction x generalizing a with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = (2*x.length+1)+2 by omega,List.reverse_cons,
      tagged,List.flatMap_append,List.append_assoc]
    exact ih (true::b::a)

#print axioms save_rows_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem save_rows_back (x a t z v : Tape) :
    Stops saveTable (.back,tagged x ++ (false::a),t,z,v)
      (.done,a,t,tagged x.reverse ++ z,x.reverse ++ v) (3*x.length+1) := by
  induction x generalizing z v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 3*(x.length+1)+1 = (3*x.length+1)+3 by omega,List.reverse_cons,
      tagged,tagged,List.flatMap_append,List.append_assoc,List.append_assoc]
    exact ⟨(ih (true::b::z) (b::v)).1,rfl⟩

#print axioms save_rows_back
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem save_rows (a t z v : Tape) :
    Stops saveTable (.start,a,t,z,v) (.done,a,t,protect v z,v) (5*v.length+3) := by
  have g := save_rows_back v.reverse a t (false::z) []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,← tagged_protect v z] at g
  refine ⟨?_,rfl⟩
  rw [show 5*v.length+3 = (2*v.length+1+(3*v.length+1))+1 by omega]
  exact (drive_join _ (save_rows_out v (false::a) t (false::z)) (3*v.length+1)).trans g.1

#print axioms save_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
