import CorrelationClustering.AstraDeviceParcelMany

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_parcel_out (p : GridPass n) (cs : List (Fin n)) (z : Tape) :
    parcelOut (centreRow p) (cs.map centreWord) z =
      classRows (cs.map fun c => (p,c)) z := by
  induction cs generalizing z with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons,List.map_cons,parcelOut,classRows,ih]; rfl

#print axioms centre_parcel_out
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreParcel := seqTable parcel centreFinish (fun _ => CentreEnd.erase)
def centreItems (p : GridPass n) :=
  (enumerate (List.finRange n) p.2).map centreWord

def centreParcelCost (p : GridPass n) :=
  let m := centreCount p
  let r := (centreRow p).length
  3*(m*labelWidth n) + (6*r+6)*m + 1 + (2*r+1)

theorem centre_parcel (p : GridPass n) (a t z v : Tape) :
    Stops centreParcel (.inl .next,a,protect (centreRow p) t,z,parcelIn (centreItems p) v)
      (.inr .done,unary (centreCount p) ++ a,t,centreOut p z,v) (centreParcelCost p) := by
  let cs := enumerate (List.finRange n) p.2
  have g := parcel_closed (centreRow p) t v (cs.map centreWord) a z
  rw [centre_width,List.length_map,centre_parcel_out] at g
  have stop : Stops parcel _ _ _ := ⟨g,rfl⟩
  have e : centreCount p = cs.length := by simp only [centreCount,centreBatch,cs,List.length_map]
  unfold centreParcelCost
  rw [e]
  exact seq_stops (q := centreFinish) (fun _ => .erase) stop (centre_erase _ _ _ _ _)

#print axioms centre_parcel
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
