import CorrelationClustering.AstraDeviceFullMatrix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem column_length (xs : Columns) (a : Tape) :
    (columnTape xs a).length = 3*xs.length+1+a.length := by
  induction xs with
  | nil => simp [columnTape,Nat.add_comm]
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    rw [columnTape,List.length_cons,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

#print axioms column_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ratio_length (xs : List ℚ) (d : ℕ) (a : Tape) :
    (ratioRecords xs a).length ≤ ratioWork d xs + a.length := by
  induction xs generalizing a with
  | nil => simp [ratioRecords,ratioWork]
  | cons x xs ih =>
    have h := ih (ratioRecord x a)
    unfold ratioRecord at h
    rw [List.length_cons,List.length_cons,column_length,(ratio_digits x).1] at h
    rw [ratioRecords,show ratioWork d (x::xs) = subtractCost d (digits x)+ratioWork d xs by
      simp [ratioWork],ratioRecord]
    unfold subtractCost
    omega

#print axioms ratio_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

theorem matrix_length (a : Tape) :
    (matrixData get a).length + (unary (128*u) ++ [false]).length ≤ matrixCost get u + a.length := by
  have h := ratio_length (matrixValues get (List.finRange n)).reverse (128*u) (false::a)
  rw [List.length_cons] at h
  unfold matrixData matrixCost ratioCost unary
  rw [List.length_append,List.length_replicate,List.length_singleton]
  omega

#print axioms matrix_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem subtract_bill (H d w : ℕ) (big : 16 ≤ H) (hd : d ≤ H) (hw : w ≤ H) :
    subtractCost d w ≤ H^3 := by
  calc
    _ ≤ subtractCost H H := by unfold subtractCost; gcongr
    _ ≤ _ := by
      unfold subtractCost
      nlinarith [Nat.mul_le_mul_right (H^2) big]

#print axioms subtract_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ratio_bill (H d : ℕ) (xs : List ℚ) (big : 16 ≤ H) (hd : d ≤ H)
    (bound : ∀ x ∈ xs, digits x ≤ H) : ratioWork d xs ≤ xs.length * H^3 := by
  unfold ratioWork
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (subtract_bill _ _ _ big hd (bound x (by simp)))
      (ih (fun y hy => bound y (by simp [hy])))

#print axioms ratio_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

theorem matrix_bill (H : ℕ) (big : 16*(n+1) ≤ H) (hd : 128*u ≤ H)
    (width : ∀ i j, digits (get i j).1 ≤ H) :
    matrixTime get u + 1 ≤ H^6 := by
  let xs := (matrixValues get (List.finRange n)).reverse
  have b := ratio_bill H (128*u) xs (by omega) hd (by
    intro x h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact width _ _)
  have size : xs.length = n*n := by
    simp only [xs,List.length_reverse,matrixValues,List.length_map,show ((List.finRange n).product (List.finRange n)).length =
      (List.finRange n).length * (List.finRange n).length from List.length_product _ _,List.length_finRange]
  rw [size] at b
  have p : ratioWork (128*u) xs ≤ H^5 := by
    rw [show H^5 = H*H*H^3 by ring]
    exact b.trans (by gcongr <;> omega)
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have c : 4*n^2+8*n+4*labelWidth n+128*u+15 ≤ 2*H^2 := by nlinarith
  have l : H^2 ≤ H^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have f : 16*H^5 ≤ H^6 := by
    rw [pow_succ H 5,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold matrixTime matrixCost ratioCost
  unfold xs at p
  omega

#print axioms matrix_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
