import CorrelationClustering.AstraDeviceRectScore

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rectRows (n j u : ℕ) (us ts : List ℕ) (xs : List ℚ) :=
  ts.map fun x =>
    let d := fun y => xs[squareIndex n y x]?.getD 0
    let outer := us.filter fun y => decide (d y ≤ ((j : ℚ)+1)/u)
    (outer.filter (fun y => !(decide (d y ≤ ((j : ℚ)-1)/u))),outer)

theorem rect_rows (read : Query (Fin n)) (U T : Finset (Fin n)) (j u : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let w := indexedWindow (List.finRange n) get U j u
    rectRows n j u (distancePoints U) (distancePoints T) (stretchRows (denseRows read)) =
      pivotRows w.1.1 w.1.2 T := by
  intro get w
  unfold w pivotRows pivotRow
  simp only [rectRows,distancePoints,List.map_map,Function.comp_def,List.filter_map,
    choice_distance,(win_window get U j u _).1,(win_window get U j u _).2,enum_filter,decide_not]
  rfl

def rectCenters (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :=
  let xs := List.finRange n
  let pts := enumerate xs U
  let w := indexedWindow xs get U (rectTick get U T m u p q) u
  (Ratio.order xs w.1.1 w.1.2 pts.length pts T).1.1

def rectOrder (n j u : ℕ) (us ts : List ℕ) (xs : List ℚ) :=
  pivotOrder us (rectRows n j u us ts xs)

theorem rect_order (read : Query (Fin n)) (U T : Finset (Fin n)) (m u p q : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let j := rectTick get U T m u p q
    rectOrder n j u (distancePoints U) (distancePoints T) (stretchRows (denseRows read)) =
      (rectCenters get U T m u p q).map Fin.val := by
  intro get j
  let xs := List.finRange n
  let pts := enumerate xs U
  let w := indexedWindow xs get U j u
  rw [rectOrder,rect_rows,pivotOrder,distancePoints,List.length_map]
  have nd : pts.Nodup := (List.nodup_finRange n).filter _
  exact pivot_order w.1.1 w.1.2 pts.length pts nd T []

theorem rect_set (get : Fin n → Fin n → ℚ × ℕ) (U T : Finset (Fin n)) (m u p q : ℕ) :
    (rectCenters get U T m u p q).toFinset = U := by
  let xs := List.finRange n
  let pts := enumerate xs U
  let w := indexedWindow xs get U (rectTick get U T m u p q) u
  have eq := (Ratio.order_spec (fun i => List.mem_finRange i) (List.nodup_finRange n)
    w.1.1 w.1.2 pts.length pts T (H := n+16) (by omega) (by simp)).1
  have perm : (rectCenters get U T m u p q).Perm pts := by
    unfold rectCenters
    dsimp only
    rw [eq,(centers_spec ..).1]
    exact orderLoop_perm _ _ _ _ _
  have ext : (rectCenters get U T m u p q).toFinset = pts.toFinset := by
    ext; simp [perm.mem_iff]
  exact ext.trans (enum_eq (fun i => List.mem_finRange i) U)

#print axioms rect_rows
#print axioms rect_order
#print axioms rect_set
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
