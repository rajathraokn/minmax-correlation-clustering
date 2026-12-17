import CorrelationClustering.AstraDeviceResidueBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def withinMagnitude (H : ℕ) (qs : List RadiusQuery) := ∀ q ∈ qs, q.2.natAbs ≤ H

theorem limit_magnitude (get : Fin n → Fin n → ℚ × ℕ) (cs xs : List (Fin n)) (j H : ℕ)
    (hj : j+1 ≤ H) :
    withinMagnitude H (pickQueries get cs j xs.reverse (flagQueries get cs j xs)) := by
  have tag (b : Bool) : (radiusTag b).2.natAbs ≤ H := Nat.zero_le _
  have gate (i : Fin n) (ys : List (Fin n)) (a : List RadiusQuery) (ha : withinMagnitude H a) :
      withinMagnitude H (gateQueries get i j ys a) := by
    induction ys with
    | nil => simpa only [gateQueries,withinMagnitude,List.forall_mem_cons] using And.intro (tag false) ha
    | cons c ys ih =>
      simp only [gateQueries,withinMagnitude,List.forall_mem_cons,(neighbors_spec j).1]
      exact ⟨tag true,by omega,by omega,ih⟩
  have flags : withinMagnitude H (flagQueries get cs j xs) := by
    induction xs with
    | nil => simpa only [flagQueries,withinMagnitude,List.forall_mem_singleton] using tag false
    | cons i xs ih =>
      simp only [flagQueries,withinMagnitude,List.forall_mem_cons]
      exact ⟨tag true,gate i cs _ ih⟩
  generalize xs.reverse = ys
  induction ys with
  | nil =>
    simp only [pickQueries,withinMagnitude,List.forall_mem_cons]
    exact ⟨tag false,flags⟩
  | cons i ys ih =>
    simp only [pickQueries,withinMagnitude,List.forall_mem_cons,List.forall_mem_append]
    refine ⟨tag true,?_,tag true,ih⟩
    intro q hq
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
    dsimp only
    omega

theorem limit_charge (read : Query (Fin n)) (S : Finset (Fin n)) (m k Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let u := (scaleWord k Z).1.1
    limitWork (gridQueries get S m u k) + 2 ≤ radixSize read m k Z ^ 6 := by
  intro get u
  let xs := List.finRange n
  let d := (readMatrix xs read).1
  let H := room xs d m k Z
  have eq : radixSize read m k Z = H :=
    (measuredRoom_spec (xs := xs) (fun i => List.mem_finRange i) read m k Z).1
  rw [eq]
  have hi : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have big : 64 ≤ H := (show 64 ≤ 524288*(k+1) by omega).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos Z)).trans hi)
  obtain ⟨hn,hm,_,hZ,_,_⟩ := room_bounds xs d m k Z
  rw [show xs.length = n from List.length_finRange] at hn
  have count : (gridQueries get S m u k).length ≤ H*(4*H+4)+2 := by
    have hc : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
    rw [grid_query_count]
    unfold H
    gcongr <;> omega
  have cap : (H*(4*H+4)+2)*(64*H^2)+2 ≤ H^6 := by
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le big
    rw [hx]
    ring_nf
    omega
  apply le_trans _ cap
  apply Nat.add_le_add_right
  apply le_trans _ (Nat.mul_le_mul_right _ count)
  apply limit_work _ _ big
  case hj =>
    unfold gridQueries
    dsimp only
    apply limit_magnitude
    apply (Nat.add_le_add_right (radius_tick _ m) 1).trans
    unfold H
    omega
  have width : widest d (xs.product xs) ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have e : (fun i j => (get i j).1) = d := congrArg Prod.fst (meterMatrix_spec xs read).1
  unfold gridQueries
  dsimp only
  apply radius_fits
  · apply (Nat.add_le_add_right (radius_tick _ m) 1).trans
    unfold H
    omega
  · intro i c
    have h := (widest_le _ _ _).mp width (c,i) (by simp [xs])
    change digits (d c i) ≤ H at h
    rw [← e] at h
    exact h

#print axioms limit_magnitude
#print axioms limit_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
