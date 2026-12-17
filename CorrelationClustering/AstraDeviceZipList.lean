import CorrelationClustering.AstraDeviceZipReverse

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem zip_log (x z t : Tape) :
    (logged x (true::z)).reverse ++ t = z.reverse ++ (true::protect x t) := by
  simp [logged,protect]

#print axioms zip_log
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def zipBill (rows : BitRows n) :=
  (rows.map fun p => 6*p.2.length+4*labelWidth n+7).sum+4

theorem zip_bill (j : Fin n) (x a z : Tape) (ys : BitRows n) :
    zipBill ((j,x)::ys)+a.length+z.length = zipCost n x+
      (zipBill ys+(keyLog j x a).length+(logged x (true::z)).length) := by
  simp only [zipCost,zipBill,List.map_cons,List.sum_cons,keyLog,logged,List.length_append,
    List.length_reverse,protect_length,List.length_nil,List.length_cons,idField,wordBits,field_length]
  omega

#print axioms zip_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem zip_list (rows : BitRows n) (a t z v : Tape) :
    Stops zipKeys (.next,a,keyQueries rows t,z,candidates (rows.map Prod.fst) v)
      (.done,z.reverse ++ keyQueries rows [],a.reverse ++ keyIndex rows t,[],v)
      (zipBill rows+a.length+z.length) := by
  induction rows generalizing a z with
  | nil =>
    have q := zip_query [] (a.reverse ++ t) (false::z) v
    rw [List.reverse_cons,List.append_nil,List.length_cons] at q
    rw [show zipBill ([] : BitRows n)+a.length+z.length = (a.length+1+(z.length+1+1))+1 by
      simp only [zipBill,List.map_nil,List.sum_nil]; omega]
    exact ⟨(drive_join _ (zip_index a t (false::z) v) _).trans q.1,rfl⟩
  | cons p ys ih =>
    obtain ⟨j,x⟩ := p
    have r := ih (keyLog j x a) (logged x (true::z))
    rw [seek_log,zip_log] at r
    rw [zip_bill]
    exact stops_after (zip_one j x a (keyQueries ys t) z (candidates (ys.map Prod.fst) v)) r

#print axioms zip_list
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
