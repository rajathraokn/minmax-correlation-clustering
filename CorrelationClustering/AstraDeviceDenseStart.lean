import CorrelationClustering.AstraDeviceDepthFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def densePoint (read : Query (Fin n)) (i : Fin (boxCols (List.finRange n) 0).length) :=
  let c := ((boxCols (List.finRange n) 0).get i).1
  (read ([],c.2.1,c.2.2.1,c.2.1,c.2.2.1)).1

theorem dense_point (read : Query (Fin n)) :
    List.ofFn (densePoint read) = (columnBlock (List.finRange n) []).map
      (fun c => (read ([],c.2.1,c.2.2.1,c.2.1,c.2.2.1)).1) := by
  let xs := List.finRange n
  let f := fun c : Col (Fin n) => (read ([],c.2.1,c.2.2.1,c.2.1,c.2.2.1)).1
  have e := List.map_ofFn (boxCols xs 0).get (fun i => f i.1)
  rw [List.ofFn_get] at e
  have nd : xs.Nodup := List.nodup_finRange n
  have clean : (columnBlock xs []).Nodup :=
    (nd.product (nd.product (nd.product nd))).map (by intro a b eq; exact (Prod.mk.inj eq).2)
  have a : (boxCols xs 0).map Subtype.val = columnBlock xs [] := by
    rw [offset_map,offset_block]
    simp only [words,List.flatMap_cons,List.flatMap_nil,List.append_nil,clean.dedup]
  have b := congrArg (List.map f) a
  rw [List.map_map] at b
  exact e.symm.trans b

def denseQuery (read : Query (Fin n)) :=
  slotQuery 0 (densePoint read) (fun c => (read c).2)

theorem dense_read (read : Query (Fin n)) (y x : Fin n) :
    denseQuery read ([],y,x,y,x) = read ([],y,x,y,x) := by
  refine Prod.ext ?_ rfl
  change UnitBox.pointTable _ _ _ _ = _
  rw [← congrFun (UnitBox.point_address 0 (densePoint read)) ([],y,x,y,x)]
  change UnitBox.pointAt (densePoint read) (distanceIndex 0 y x) = _
  rw [offset_index,UnitBox.point_at,dense_point,List.getElem?_map,offset_key]
  rfl

theorem dense_meter (read : Query (Fin n)) :
    meterMatrix (List.finRange n) (denseQuery read) = meterMatrix (List.finRange n) read := by
  simp only [meterMatrix,dense_read]

def stretchRows (qs : List ℚ) := qs.flatMap (List.replicate qs.length)

def denseRows (read : Query (Fin n)) :=
  matrixValues (meterMatrix (List.finRange n) read).1 (List.finRange n)

theorem dense_rows (read : Query (Fin n)) :
    List.ofFn (densePoint read) = stretchRows (denseRows read) := by
  let xs := List.finRange n
  have eq := congrArg Prod.fst (meterMatrix_spec xs read).1
  rw [readMatrix_eq (fun j => List.mem_finRange j)] at eq
  have e (i j : Fin n) :
      ((meterMatrix (List.finRange n) read).1 i j).1 = (read ([],i,j,i,j)).1 :=
    congrFun (congrFun eq i) j
  have len : (xs.product xs).length = xs.length*xs.length := List.length_product _ _
  have cons {α : Type} (y : Fin n) (ys : List (Fin n)) (zs : List α) :
      (y::ys).product zs = zs.map (Prod.mk y) ++ ys.product zs := by rfl
  have pair (ys : List (Fin n)) (x : Fin n) :
      ((ys.product (xs.product xs)).map fun z => (read ([],x,z.1,x,z.1)).1) =
        ys.flatMap (fun y => List.replicate (xs.length*xs.length) (read ([],x,y,x,y)).1) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [cons,List.map_append,List.flatMap_cons,ih,List.map_map]
      simp only [Function.comp_def,List.map_const',len]
  rw [dense_point]
  change ((xs.product (xs.product (xs.product xs))).map (Prod.mk ([] : History (Fin n)))).map _ = _
  rw [List.map_map]
  unfold stretchRows denseRows matrixValues
  rw [List.length_map,List.flatMap_map]
  change ((xs.product (xs.product (xs.product xs))).map _) =
    (xs.product xs).flatMap (fun p => List.replicate (xs.product xs).length
      ((meterMatrix (List.finRange n) read).1 p.1 p.2).1)
  rw [len]
  have outer (ys : List (Fin n)) :
      ((ys.product (xs.product (xs.product xs))).map
        (fun c => (read ([],c.1,c.2.1,c.1,c.2.1)).1)) =
      (ys.product xs).flatMap (fun p => List.replicate (xs.length*xs.length)
        ((meterMatrix (List.finRange n) read).1 p.1 p.2).1) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [cons,List.map_append,cons,
        List.flatMap_append,ih,List.map_map,List.flatMap_map]
      simp only [Function.comp_def,e,pair]
  exact outer xs

theorem dense_start (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z : ℕ)
    (t z v : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let cs := gridCenters get S m u k
    let row := (gridQueries get S m u k).map Prod.fst
    let qs := stretchRows (denseRows read)
    Stops feedTable (.start,feedInput k K Z (packedMask S) qs t z v)
      (.done,unfoldInput cs row (scoreJobs get S m u k) Z t z v)
      (5*(headerResult k K Z (packedMask S) qs).length+3) := by
  intro get m u cs row qs
  let x := densePoint read
  let fee := fun c => (read c).2
  have h := (feed_start 0 x fee S k K Z t z v).1
  have eq : meterMatrix (List.finRange n) (slotQuery 0 x fee) =
      meterMatrix (List.finRange n) read := dense_meter read
  have a := (gather_grid 0 x fee S m u k).1
  simp only [flag_start 0 x fee,eq] at h
  simp only [eq] at a
  unfold qs
  rw [← dense_rows]
  rw [a] at h
  exact h

#print axioms dense_point
#print axioms dense_read
#print axioms dense_meter
#print axioms dense_rows
#print axioms dense_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
