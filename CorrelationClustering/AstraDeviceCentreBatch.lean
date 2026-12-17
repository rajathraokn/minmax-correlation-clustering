import CorrelationClustering.AstraDeviceCentreSize

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreBatch (p : GridPass n) :=
  (enumerate (List.finRange n) p.2).map fun c => (p,c)

def centreCount (p : GridPass n) := (centreBatch p).length
def centreOut (p : GridPass n) (z : Tape) := classRows (centreBatch p) z

theorem centre_batch (ps : List (GridPass n)) :
    (ps.map centreCount).sum = (classTasks ps).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [classTasks,List.flatMap_cons,List.length_append,centreCount,centreBatch]

#print axioms centre_batch
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_fold (ps : List (GridPass n)) (z : Tape) :
    ps.foldl (fun w p => centreOut p w) z = classRows (classTasks ps) z := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    change _ = classRows (centreBatch p ++ classTasks ps) z
    rw [centre_rows_append]; rfl

#print axioms centre_fold
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem centre_bound (p : GridPass n) : centreCount p ≤ n := by
  unfold centreCount centreBatch enumerate
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

#print axioms centre_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
