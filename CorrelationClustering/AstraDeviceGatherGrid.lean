import CorrelationClustering.AstraBoxAddressGraph
import CorrelationClustering.AstraDeviceGatherSlots

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def gridSlots (addr : Fin n → Fin n → ℕ) (cs : List (Fin n)) :=
  let xs := List.finRange n
  pickSlots addr cs xs.reverse (flagSlots addr cs xs)

theorem grid_slots (addr : Fin n → Fin n → ℕ) (get : Fin n → Fin n → ℚ × ℕ)
    (f : ℕ → ℚ) (h0 : f 0 = 0) (h1 : f 1 = 1) (he : ∀ c i, f (addr c i) = (get c i).1)
    (S : Finset (Fin n)) (m u k : ℕ) :
    (gridSlots addr (gridCenters get S m u k)).map f =
      (gridQueries get S m u k).map Prod.fst := by
  unfold gridSlots gridQueries
  dsimp only
  apply pick_slots addr get f h0 h1 he
  exact flag_slots addr get f h0 h1 he _ _ _

def slotValue {d : ℕ} (x : Fin d → ℚ) (j : ℕ) :=
  ((0:ℚ)::1::List.ofFn x)[j]?.getD 0

theorem slot_shift {d : ℕ} (x : Fin d → ℚ) (j : ℕ) :
    slotValue x (j+2) = UnitBox.pointAt x j := by
  rw [UnitBox.point_at]
  rfl

def slotQuery (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) : Query (Fin n) :=
  fun c => (UnitBox.pointTable (List.finRange n) r x c,fee c)

def slotAddress (r : ℕ) (c i : Fin n) :=
  UnitBox.colAddress (List.finRange n) r ([],c,i,c,i)+2

theorem slot_distance (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (c i : Fin n) :
    slotValue x (slotAddress r c i) =
      ((meterMatrix (List.finRange n) (slotQuery r x fee)).1 c i).1 := by
  let read := slotQuery r x fee
  have E := congrArg Prod.fst (meterMatrix_spec (List.finRange n) read).1
  rw [readMatrix_eq (fun j => List.mem_finRange j)] at E
  rw [slotAddress,slot_shift]
  exact (congrFun (UnitBox.point_address r x) ([],c,i,c,i)).trans
    (congrFun (congrFun E c) i).symm

theorem gather_grid (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k : ℕ) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let js := gridSlots (slotAddress r) (gridCenters get S m u k)
    js.map (slotValue x) = (gridQueries get S m u k).map Prod.fst ∧
      js.length = n*(4*S.card+4)+2 := by
  intro get js
  have h := grid_slots (slotAddress r) get (slotValue x) rfl rfl (slot_distance r x fee) S m u k
  refine ⟨h,?_⟩
  simpa only [List.length_map,grid_query_count] using congrArg List.length h

#print axioms grid_slots
#print axioms slot_shift
#print axioms slot_distance
#print axioms gather_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
