import CorrelationClustering.AstraDeviceGatherGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem slot_bound (r : ℕ) (c i : Fin n) :
    slotAddress r c i < (boxCols (List.finRange n) r).length+2 := by
  let a : Col (Fin n) := ([],c,i,c,i)
  have h : a ∈ (columns (List.finRange n) r).toFinset :=
    List.mem_toFinset.mpr ((columns_spec (fun t => List.mem_finRange t) r a).mpr (Nat.zero_le _))
  apply Nat.add_lt_add_right
  unfold UnitBox.colAddress
  rw [dif_pos h]
  exact List.idxOf_lt_length_iff.mpr (box_cols_all _ _ _)

theorem gather_bound (r : ℕ) (cs : List (Fin n)) :
    ∀ j ∈ gridSlots (slotAddress r) cs, j < (boxCols (List.finRange n) r).length+2 := by
  let d := (boxCols (List.finRange n) r).length+2
  have z : 0 < d := by unfold d; omega
  have o : 1 < d := by unfold d; omega
  have gate (i : Fin n) (ys : List (Fin n)) (a : List ℕ) (h : ∀ j ∈ a, j < d) :
      ∀ j ∈ gateSlots (slotAddress r) i ys a, j < d := by
    induction ys with
    | nil => simpa only [gateSlots,List.forall_mem_cons] using And.intro o h
    | cons c ys ih =>
      simp only [gateSlots,List.forall_mem_cons]
      exact ⟨z,slot_bound r c i,slot_bound r c i,ih⟩
  have flag (xs : List (Fin n)) : ∀ j ∈ flagSlots (slotAddress r) cs xs, j < d := by
    induction xs with
    | nil => simpa [flagSlots] using o
    | cons i xs ih =>
      rw [flagSlots,List.forall_mem_cons]
      exact ⟨z,gate i cs _ ih⟩
  have pick (xs : List (Fin n)) (a : List ℕ) (h : ∀ j ∈ a, j < d) :
      ∀ j ∈ pickSlots (slotAddress r) cs xs a, j < d := by
    induction xs with
    | nil => simpa only [pickSlots,List.forall_mem_cons] using And.intro o h
    | cons i xs ih =>
      simp only [pickSlots,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
      exact ⟨z,fun c _ => slot_bound r c i,z,ih⟩
  exact pick _ _ (flag _)

def gatherInput (cs : List (Fin n)) (row : List ℚ) (qs : List RadiusQuery)
    (Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  ([false,false],UnitBox.wireRow row ++ false::u,
    false::false::false::z,replyThresholds qs (false::v))

theorem gather_input (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (m u k Z : ℕ) (t z v : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let cs := gridCenters get S m u k
    let js := gridSlots (slotAddress r) cs
    let qs := gridQueries get S m u k
    gatherInput cs (js.map (slotValue x)) qs Z t z v = replyInput cs qs Z t z v := by
  intro get cs js qs
  have h : js.map (slotValue x) = qs.map Prod.fst := (gather_grid r x fee S m u k).1
  rw [h]
  rfl

#print axioms slot_bound
#print axioms gather_bound
#print axioms gather_input
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
