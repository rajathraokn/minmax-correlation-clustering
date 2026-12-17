import CorrelationClustering.AstraDeviceCentreSource

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

inductive CentreEnd where
  | erase | item | done
  deriving Fintype

/-- Drop a single shared table and its centre-list terminator.
Keep the accumulated count, calls and next pass intact. -/
def centreFinish : Table CentreEnd
  | .erase, (_,some true,_,_) => some (.item,.stay,.pop,.stay,.stay)
  | .item, (_,some _,_,_) => some (.erase,.stay,.pop,.stay,.stay)
  | .erase, (_,some false,_,some false) => some (.done,.stay,.pop,.stay,.pop)
  | _, _ => none

theorem centre_erase (x a t z v : Tape) :
    Stops centreFinish (.erase,a,protect x t,z,false::v) (.done,a,t,z,v) (2*x.length+1) := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b x ih =>
    rw [List.length_cons,show 2*(x.length+1)+1 = 2*x.length+1+2 by omega]
    exact ⟨ih.1,rfl⟩

#print axioms centre_erase
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_rows_append (ds es : List (ClassTask n)) (z : Tape) :
    classRows (ds ++ es) z = classRows es (classRows ds z) := by
  induction ds generalizing z with
  | nil => rfl
  | cons d ds ih => rw [List.cons_append,classRows,classRows,ih]

#print axioms centre_rows_append
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
