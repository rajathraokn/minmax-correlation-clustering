import CorrelationClustering.AstraDeviceHeavyRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem heavy_cost (xs : List (Mark (Fin n))) : heavyCost xs ≤ 3*(codeTape xs).length+2 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    cases x with
    | none =>
      rw [heavyCost,show codeTape (none::xs) = true::false::codeTape xs by rfl,
        List.length_cons,List.length_cons]
      omega
    | some p =>
      have len : (markBits p).length = 2*labelWidth n := by
        simp only [markBits,List.length_append,wordBits,field_length]; omega
      rw [heavyCost,show codeTape (some p::xs) = true::true::(markBits p ++ codeTape xs) by rfl,
        List.length_cons,List.length_cons,List.length_append,len]
      omega

#print axioms heavy_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem heavy_time (f : Fin n → List (Mark (Fin n))) :
    heavyTime f ≤ 8*(gridTape f).length := by
  unfold heavyTime gridTape
  generalize List.finRange n = cs
  induction cs with
  | nil => simp [framed]
  | cons c cs ih =>
    have h := heavy_cost (f c)
    rw [List.map_cons,List.sum_cons,heavyItem,List.map_cons,framed,List.length_cons,List.length_append]
    omega

#print axioms heavy_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem heavy_bill (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (hn : 0 < n) (pos : 0 < ps.length) :
    let f := (retainCodes (List.nodup_finRange n) U ps tab).1
    heavyTime f + 1 ≤ 2*(passBudget n * ps.length) := by
  intro f
  have g : 5*(gridTape f).length+6 ≤ passBudget n * ps.length :=
    grid_output_bill ps U tab hn pos
  have h := heavy_time f
  omega

#print axioms heavy_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
