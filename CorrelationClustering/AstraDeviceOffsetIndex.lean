import CorrelationClustering.AstraDeviceDistanceGraph

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem offset_product {α β : Type} {xs : List α} {ys : List β} {i j : ℕ} {a : α} {b : β}
    (hi : xs[i]? = some a) (hj : ys[j]? = some b) :
    (xs ×ˢ ys)[i*ys.length+j]? = some (a,b) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.product_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      have h := (List.getElem?_eq_some_iff.mp hj).choose
      rw [Nat.zero_mul,zero_add,List.getElem?_append_left (by simpa using h),
        List.getElem?_map,hj,hi]
      rfl
    | succ i =>
      rw [List.getElem?_append_right (by rw [List.length_map,Nat.succ_mul]; omega),
        List.length_map,Nat.succ_mul,show i*ys.length+ys.length+j-ys.length = i*ys.length+j by omega]
      exact ih hi

def columnBlock (xs : List (Fin n)) (h : History (Fin n)) :=
  (xs.product (xs.product (xs.product xs))).map (Prod.mk h)

theorem offset_block (xs : List (Fin n)) (r : ℕ) :
    columns xs r = (words xs r).flatMap (columnBlock xs) := by
  unfold columns
  apply congrArg (fun f => List.flatMap f (words xs r))
  funext h
  simp only [columnBlock,List.product,List.map_flatMap,List.map_map,Function.comp_def]

theorem offset_empty (xs : List (Fin n)) (r : ℕ) :
    ∃ tail, words xs r = []::tail ∧ [] ∉ tail := by
  cases r with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ r =>
    rw [words]
    refine ⟨_,rfl,?_⟩
    simp

theorem offset_prefix (r : ℕ) :
    let xs := List.finRange n
    ∃ tail, (columns xs r).dedup = columnBlock xs [] ++ tail := by
  intro xs
  obtain ⟨ts,h,ne⟩ := offset_empty xs r
  have nd : xs.Nodup := List.nodup_finRange n
  have clean : (columnBlock xs []).Nodup :=
    (nd.product (nd.product (nd.product nd))).map (by intro a b e; exact (Prod.mk.inj e).2)
  have dis : List.Disjoint (columnBlock xs []) (ts.flatMap (columnBlock xs)) := by
    intro c hc ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨t,mt,hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨w,_,e⟩ := List.mem_map.mp hm
    exact ne ((Prod.mk.inj e).1 ▸ mt)
  rw [offset_block,h,List.flatMap_cons,dis.dedup_append,clean.dedup]
  exact ⟨_,rfl⟩

theorem offset_map (xs : List (Fin n)) (r : ℕ) :
    (boxCols xs r).map Subtype.val = (columns xs r).dedup := by
  rw [boxCols,← List.dedup_map_of_injective Subtype.val_injective,List.map_map]
  have h := List.attach_map_val (l := columns xs r) (f := id)
  rw [List.map_id] at h
  exact congrArg List.dedup h

def squareIndex (n y x : ℕ) := y*(n*(n*n))+(x*(n*n)+(y*n+x))

theorem offset_key (y x : Fin n) :
    (columnBlock (List.finRange n) [])[squareIndex n y.val x.val]? =
      some ([],y,x,y,x) := by
  have h (z : Fin n) : (List.finRange n)[z.val]? = some z := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  have e := offset_product (h y) (offset_product (h x) (offset_product (h y) (h x)))
  simp only [List.length_product,List.length_finRange] at e
  rw [columnBlock,List.getElem?_map]
  exact congrArg (Option.map (Prod.mk ([] : History (Fin n)))) e

theorem offset_index (r : ℕ) (y x : Fin n) :
    distanceIndex r y x = squareIndex n y.val x.val := by
  let xs := List.finRange n
  let j := squareIndex n y.val x.val
  let c : Col (Fin n) := ([],y,x,y,x)
  have h : c ∈ (columns xs r).toFinset :=
    List.mem_toFinset.mpr ((columns_spec (fun t => List.mem_finRange t) r c).mpr (Nat.zero_le _))
  have g : ((boxCols xs r).map Subtype.val)[j]? = some c := by
    obtain ⟨tail,e⟩ := offset_prefix (n := n) r
    rw [offset_map,e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp (offset_key y x)).choose]
    exact offset_key y x
  obtain ⟨b,hb⟩ := List.getElem?_eq_some_iff.mp g
  rw [List.length_map] at b
  rw [List.getElem_map] at hb
  have eq : (boxCols xs r)[j] = (⟨c,h⟩ : Face.Vars xs r) := Subtype.ext hb
  change UnitBox.colAddress xs r c = j
  rw [UnitBox.colAddress,dif_pos h,← eq]
  exact List.idxOf_getElem (List.nodup_dedup _) _ _

#print axioms offset_product
#print axioms offset_block
#print axioms offset_empty
#print axioms offset_prefix
#print axioms offset_map
#print axioms offset_key
#print axioms offset_index
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
