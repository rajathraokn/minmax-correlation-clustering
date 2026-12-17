import CorrelationClustering.AstraDevicePivotVote

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pivot_fixed (s : PivotState) (h : pivotMove s = s) (k : ℕ) : pivotCycle k s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pivotCycle,List.replicate_succ,List.foldl_cons,h]; exact ih

theorem pivot_order (bad outer : Fin n → Finset (Fin n)) (k : ℕ) (rest : List (Fin n))
    (h : rest.Nodup) (T : Finset (Fin n)) (done : List ℕ) :
    pivotFinish (pivotCycle k (done,rest.map Fin.val,pivotRows bad outer T)) =
      done ++ ((Ratio.order (List.finRange n) bad outer k rest T).1.1.map Fin.val) := by
  induction k generalizing rest T done with
  | zero => rfl
  | succ k ih =>
    let s := (done,rest.map Fin.val,pivotRows bad outer T)
    cases e : (Ratio.scan (Ratio.center (List.finRange n) bad outer T) rest).1.1 with
    | none =>
      have fix : pivotMove s = s := by simp only [s,pivotMove,pivot_find,e,Option.map_none]
      rw [pivot_fixed s fix]
      simp only [s,pivotFinish,Ratio.order,e]
    | some c =>
      have step : pivotMove s =
          (done ++ [c.val],(rest.erase c).map Fin.val,pivotRows bad outer (T.filter fun x => c ∉ outer x)) := by
        simp only [s,pivotMove,pivot_find,e,Option.map_some,pivot_filter,pivot_erase _ h]
      rw [pivotCycle,List.replicate_succ,List.foldl_cons,step]
      have g := ih (rest.erase c) (h.erase c) (T.filter fun x => c ∉ outer x) (done ++ [c.val])
      simp only [pivotCycle,List.append_assoc,List.singleton_append] at g
      simp only [g,Ratio.order,e,List.map_cons]

theorem pivot_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let xs := List.finRange n
    let pts := enumerate xs S
    let T := pts.toFinset
    let a := meterScan (indexedScore xs get T T u k m) (ticks m)
    let w := indexedWindow xs get T (a.1.1.1.getD 0) u
    pivotOrder (distancePoints S) (pivotRows w.1.1 w.1.2 T) =
      (gridCenters get S m u k).map Fin.val := by
  intro xs pts T a w
  rw [pivotOrder,distancePoints,List.length_map]
  have h : pts.Nodup := (List.nodup_finRange n).filter _
  exact pivot_order w.1.1 w.1.2 pts.length pts h T []

#print axioms pivot_fixed
#print axioms pivot_order
#print axioms pivot_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
