import CorrelationClustering.AstraDeviceUnpackRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def savedRows (read : Query (Fin n)) :=
  let xs := List.finRange n
  (assembleRows read xs xs).1.1.reverse

/-- The measured lookup and the stored row-major entry agree, including
the orientation of an asymmetric query. -/
theorem stored_values (read : Query (Fin n)) :
    let cs := List.finRange n
    let get := (meterMatrix cs read).1
    ((savedRows read).map fun p => p.2.1) = (matrixValues get cs).reverse := by
  intro cs get
  have eq : (fun i j => (get i j).1) = distance (values read) :=
    (congrArg Prod.fst (meterMatrix_spec cs read).1).trans (readMatrix_eq List.mem_finRange read)
  simp only [savedRows,matrixValues,assembleRows_spec,List.map_reverse,List.map_map]
  apply congrArg List.reverse
  apply List.map_congr_left
  intro p _
  exact (congrFun (congrFun eq p.1) p.2).symm

#print axioms stored_values
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def matrixInput (read : Query (Fin n)) := storedRows (savedRows read)
def inputTime (read : Query (Fin n)) := rowsTime (savedRows read)+2

theorem stored_run (read : Query (Fin n)) (a t z : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    Stops unpackTable (.start,a,t,z,matrixInput read)
      (.done,matrixData get a,t,z,[]) (inputTime read) := by
  intro get
  have h := unpack_run (savedRows read) a t z
  rw [stored_values] at h
  exact h

#print axioms stored_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem stored_size (ps : MatrixEntries n) :
    (storedRows ps).length ≤ rowsTime ps + 1 := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [show rowsTime (p::ps) = cellReadTime (cellKey p) p.2.1 + rowsTime ps by
      simp only [rowsTime,List.map_cons,List.sum_cons],storedRows]
    simp only [cellTape,cellReadTime,List.length_cons,protect_length,List.length_reverse,field_length]
    omega

#print axioms stored_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem stored_bill (ps : MatrixEntries n) (H : ℕ) (large : 16*(n+1) ≤ H)
    (width : ∀ p ∈ ps, digits p.2.1 ≤ H) :
    rowsTime ps ≤ ps.length*(7*H) := by
  induction ps with
  | nil => simp [rowsTime]
  | cons p ps ih =>
    have key : (cellKey p).length = labelWidth n+labelWidth n := by
      simp only [cellKey,List.length_append,wordBits,field_length]
    have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have d := width p (by simp)
    rw [show rowsTime (p::ps) = cellReadTime (cellKey p) p.2.1 + rowsTime ps by
      simp only [rowsTime,List.map_cons,List.sum_cons],List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun q h => width q (List.mem_cons_of_mem _ h)))
      (by unfold cellReadTime; omega)

#print axioms stored_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
