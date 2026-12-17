import CorrelationClustering.AstraDeviceSpoolCap

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def peripheryRow (n x L : ℕ) (ps : List ℕ) (xs : List ℚ) :=
  ps.filter fun y => decide (xs[squareIndex n x y]?.getD 0 ≤ (1 : ℚ)/L)

theorem periphery_row (read : Query (Fin n)) (U : Finset (Fin n)) (x : Fin n) (L : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    let row := (meterSelect vs U (fun y => probeAt get 1 L y x)).1
    peripheryRow n x.val L (distancePoints U) (stretchRows (denseRows read)) =
      distancePoints row := by
  intro vs get row
  rw [peripheryRow,distancePoints,List.filter_map,distancePoints,enumerate,enumerate,
    List.filter_filter]
  congr 1
  apply List.filter_congr
  intro y _
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def,choice_distance,row,vs,get,hit_select,probeAt,test_eq,and_comm]

def peripheryMask (bs : Tape) (L M : ℕ) (xs : List ℚ) :=
  (List.range bs.length).map fun x => bs[x]?.getD false &&
    decide ((peripheryRow bs.length x L (flagPoints bs) xs).length ≤ M)

theorem periphery_mask (read : Query (Fin n)) (U : Finset (Fin n)) (L M : ℕ) :
    let vs := List.finRange n
    let get := (meterMatrix vs read).1
    peripheryMask (packedMask U) L M (stretchRows (denseRows read)) =
      packedMask (indexedLight vs get U L M).1 := by
  intro vs get
  have len : (packedMask U).length = n := by simp [packedMask]
  rw [peripheryMask,len,flag_points,← List.map_coe_finRange,List.map_map]
  conv => rhs; unfold packedMask
  apply List.map_congr_left
  intro i _
  have h : (packedMask U)[i.val]?.getD false = maskBit U i := by
    simp [packedMask,List.getElem?_map]
  dsimp only [Function.comp_def]
  rw [h,periphery_row,pivot_length]
  apply Bool.eq_iff_iff.mpr
  simp [indexedLight,vs,get,maskBit_iff,hit_select]

#print axioms periphery_row
#print axioms periphery_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
