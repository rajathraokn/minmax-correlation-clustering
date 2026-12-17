import CorrelationClustering.AstraDeviceOffsetResult

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def flagPoints (bs : List Bool) :=
  (List.range bs.length).filter fun i => bs[i]?.getD false

def flagResult (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) :=
  distanceOutput k (4*Z/K) (128*Z) (squareKeys bs.length (flagPoints bs)) xs

theorem flag_points (S : Finset (Fin n)) :
    flagPoints (packedMask S) = distancePoints S := by
  have h (i : Fin n) : (packedMask S)[i.val]?.getD false = decide (i ∈ S) := by
    rw [packedMask,List.getElem?_map,List.getElem?_eq_getElem (by simp)]
    apply Bool.eq_iff_iff.mpr
    simp [maskBit_iff]
  have len : (packedMask S).length = n := by simp [packedMask]
  rw [flagPoints,len,← List.map_coe_finRange,List.filter_map]
  simp only [Function.comp_def,h,distancePoints,enumerate]

theorem flag_result (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ) (z : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    flagResult k K Z (packedMask S) (List.ofFn v) ++ false::z =
      unfoldFeed ((scoreJobs get S m u k).map UnitBox.scoreFold) z := by
  have len : (packedMask S).length = n := by simp [packedMask]
  simp only [flagResult,len,flag_points,(count_spec K Z).1,scaleWord_eq]
  exact offset_result r v fee S _ _ k z

def flagCap (k K Z n L : ℕ) :=
  2*k.size+1+(2*K.size+1+(2*(2*Z)+1+(2*(4*n)+1+L)))

theorem flag_cap (read : Query (Fin n)) (k K Z L : ℕ) (hk : K ≤ n+Z) :
    flagCap k K Z n L ≤ radixSize read (count K Z).1 k Z + L := by
  let H := radixSize read (count K Z).1 k Z
  have hn : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at hn
  have hz : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have s : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  have t : K.size ≤ K := Nat.size_le.mpr Nat.lt_two_pow_self
  have h : 524288*(k+Z+1) ≤ H := by nlinarith
  unfold flagCap
  omega

theorem flag_charge (read : Query (Fin n)) (B k K Z L s : ℕ) (S : Finset (Fin n))
    (hk : K ≤ n+Z) :
    flagCap k K Z n L ≤ (Mix.execute (List.finRange n) B k (s+1) S K Z read).2 + L := by
  have root := radix_charge read B k K Z s S
  rw [indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k (s+1) S K Z read (by simpa using hk)] at root
  exact (flag_cap read k K Z L hk).trans
    (Nat.add_le_add_right ((Nat.le_self_pow (by decide : 6 ≠ 0) _).trans root) _)

#print axioms flag_points
#print axioms flag_result
#print axioms flag_cap
#print axioms flag_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
