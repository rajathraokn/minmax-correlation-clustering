import CorrelationClustering.AstraDeviceShellJob

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem trunk_wire (xs ys : List ℚ) :
    (UnitBox.wireRow (xs ++ ys)).length =
      (UnitBox.wireRow xs).length + (UnitBox.wireRow ys).length := by
  induction xs with
  | nil => simp [UnitBox.wireRow]
  | cons x xs ih =>
    simp only [List.cons_append,UnitBox.wireRow,List.length_cons,reply_pair,protect_length,ih]
    omega

theorem trunk_rows (rows : MatrixEntries n) :
    (UnitBox.wireRow (rows.reverse.map fun p => p.2.1)).length ≤ 2*(storedRows rows).length := by
  induction rows with
  | nil => exact Nat.zero_le _
  | cons p rows ih =>
    simp only [List.reverse_cons,List.map_append,trunk_wire,List.map_cons,List.map_nil,
      UnitBox.wireRow,UnitBox.wireRat,reply_pair,protect_length,List.length_cons,List.length_nil,
      storedRows,cellTape,List.length_reverse,field_length,digits,← Nat.size_eq_bits_len]
    omega

theorem trunk_matrix (read : Query (Fin n)) :
    (UnitBox.wireRow (denseRows read)).length ≤ 2*(matrixInput read).length := by
  have e : (savedRows read).reverse.map (fun p => p.2.1) = denseRows read := by
    rw [List.map_reverse,stored_values,List.reverse_reverse]
    rfl
  rw [← e]
  exact trunk_rows (savedRows read)

#print axioms trunk_wire
#print axioms trunk_rows
#print axioms trunk_matrix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
