import CorrelationClustering.AstraDeviceOffsetIndex

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def squareKeys (n : ℕ) (pts : List ℕ) :=
  pts.map fun x => pts.map fun y => squareIndex n y x

def distancePoints (S : Finset (Fin n)) :=
  (enumerate (List.finRange n) S).map Fin.val

theorem offset_square (r : ℕ) (S : Finset (Fin n)) :
    squareKeys n (distancePoints S) = distanceKeys r S := by
  simp only [squareKeys,distancePoints,distanceKeys,List.map_map,Function.comp_def,offset_index]

theorem offset_points (S : Finset (Fin n)) :
    (distancePoints S).length ≤ n ∧ ∀ i ∈ distancePoints S, i < n := by
  constructor
  · rw [distancePoints,List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  · intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt

theorem offset_result (r : ℕ) (v : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) (z : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r v fee)).1
    distanceOutput k m u (squareKeys n (distancePoints S)) (List.ofFn v) ++ false::z =
      unfoldFeed ((scoreJobs get S m u k).map UnitBox.scoreFold) z := by
  rw [offset_square r]
  exact distance_result r v fee S m u k z

#print axioms offset_square
#print axioms offset_points
#print axioms offset_result
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
