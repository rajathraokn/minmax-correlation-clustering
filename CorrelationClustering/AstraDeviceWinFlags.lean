import CorrelationClustering.AstraDeviceWinRows

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def scoredRows (k m u n : ℕ) (pts : List ℕ) (xs : List ℚ) :=
  let rows := (squareKeys n pts).map fun row => row.map fun j => xs[j]?.getD 0
  ((distanceMasks m u rows).map (maskJob k m)).map UnitBox.scoreFold

def centerList (k m u n : ℕ) (pts : List ℕ) (xs : List ℚ) :=
  let j := winningTick (scoredRows k m u n pts xs)
  pivotOrder pts (activeRows n j u pts xs)

theorem win_scores (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    scoredRows k m u n (distancePoints S) (List.ofFn v) =
      (scoreJobs get S m u k).map UnitBox.scoreFold := by
  intro get
  have eq : ((squareKeys n (distancePoints S)).map fun row =>
      row.map fun j => (List.ofFn v)[j]?.getD 0) = distanceRows get S := by
    rw [offset_square r]
    simp only [distanceKeys,List.map_map,Function.comp_def,distance_read r v fee,distanceRows]
    rfl
  simp only [scoredRows,eq,distance_masks,mask_grid]

theorem win_centers (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    centerList k m u n (distancePoints S) (List.ofFn v) =
      (gridCenters get S m u k).map Fin.val := by
  intro get
  have h := pivot_grid get S m u k
  have e : (enumerate (List.finRange n) S).toFinset = S := enum_eq (fun i => List.mem_finRange i) _
  simp only [e] at h
  simp only [centerList,win_scores r v fee,win_tick,win_rows r v fee,chosenTick,e]
  exact h

def orderedIds (k K Z : ℕ) (bs : List Bool) (xs : List ℚ) :=
  centerList k (4*Z/K) (128*Z) bs.length (flagPoints bs) xs

theorem win_flags (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    orderedIds k K Z (packedMask S) (List.ofFn v) =
      (gridCenters get S (count K Z).1 (scaleWord k Z).1.1 k).map Fin.val := by
  have len : (packedMask S).length = n := by simp [packedMask]
  simp only [orderedIds,len,flag_points,(count_spec K Z).1,scaleWord_eq]
  exact win_centers r v fee S _ _ k

#print axioms win_scores
#print axioms win_centers
#print axioms win_flags
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
