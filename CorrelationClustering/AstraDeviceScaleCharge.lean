import CorrelationClustering.AstraDeviceScaleWidth

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem radius_work (qs : List RadiusQuery) (d H : ℕ) (hd : d ≤ H) (hw : radiusFits H qs) :
    radiusWork d qs ≤ qs.length*subtractCost H (2*H) := by
  induction qs with
  | nil => simp [radiusWork]
  | cons q qs ih =>
    rw [show radiusWork d (q::qs) = subtractCost d (radiusWidth q)+radiusWork d qs from rfl,
      List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)))
    have h := hw _ List.mem_cons_self
    unfold subtractCost
    gcongr

theorem radius_budget (qs : List RadiusQuery) (n c d H : ℕ) (hc : c ≤ n)
    (hn : n+1 ≤ H) (hd : d ≤ H) (hb : 64 ≤ H)
    (len : qs.length = n*(4*c+4)+2) (hw : radiusFits H qs) :
    thresholdTime n c qs d + 1 ≤ H^6 := by
  have w : labelWidth n ≤ H := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hn
  have cnt : qs.length ≤ H*(4*H+4)+2 := by rw [len]; gcongr <;> omega
  have work := (radius_work qs d H hd hw).trans (Nat.mul_le_mul_right _ cnt)
  apply le_trans (b := (H*(4*H+4)+2)*subtractCost H (2*H)+(H+2)+1+
    (2*(H*(4*H+4)+2)+1+(2*(H*(2*H+1)+1)+1))+1)
  · unfold thresholdTime radiiTime
    gcongr
    omega
  unfold subtractCost
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le hb
  rw [hx]
  ring_nf
  omega

theorem radius_charge (read : Query (Fin n)) (S : Finset (Fin n)) (m k Z : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let u := (scaleWord k Z).1.1
    thresholdTime n S.card (gridQueries get S m u k) u + 1 ≤ radixSize read m k Z ^ 6 := by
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
  apply radius_budget _ _ _ _ _ ((Finset.card_le_univ S).trans (by simp))
    (by unfold H; omega) (by unfold u H; rw [scaleWord_eq]; dsimp only; omega)
    big (grid_query_count get S m u k)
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

#print axioms radius_work
#print axioms radius_budget
#print axioms radius_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
