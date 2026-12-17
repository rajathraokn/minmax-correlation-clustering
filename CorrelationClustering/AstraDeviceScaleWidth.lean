import CorrelationClustering.AstraDeviceScaleInputs

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem radius_tick (p : ℕ → (Bool × ℕ) × ℕ) (m : ℕ) :
    (meterScan p (ticks m)).1.1.1.getD 0 ≤ 4*m := by
  have aux (js : List ℕ) (h : ∀ j ∈ js, j ≤ 4*m) :
      (meterScan p js).1.1.1.getD 0 ≤ 4*m := by
    induction js with
    | nil => exact Nat.zero_le _
    | cons j js ih =>
      simp only [meterScan]
      split_ifs
      · exact h _ List.mem_cons_self
      · exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
  apply aux
  intro j hj
  simp only [ticks,List.mem_map,List.mem_range] at hj
  obtain ⟨i,hi,rfl⟩ := hj
  simp only [midpoint_spec]
  omega

def radiusFits (H : ℕ) (qs : List RadiusQuery) := ∀ q ∈ qs, radiusWidth q ≤ 2*H

theorem radius_fits (get : Fin n → Fin n → ℚ × ℕ) (cs xs : List (Fin n)) (j H : ℕ)
    (hj : j+1 ≤ H) (hw : ∀ i c, digits (get c i).1 ≤ H) :
    radiusFits H (pickQueries get cs j xs.reverse (flagQueries get cs j xs)) := by
  have tag (b : Bool) : radiusWidth (radiusTag b) ≤ 2*H := by
    apply le_trans (b := 2)
    · cases b <;> norm_num [radiusWidth,radiusTag,digits,Nat.size_le]
    · omega
  have test (c i : Fin n) (k : ℤ) (hk : k.natAbs ≤ H) :
      radiusWidth ((get c i).1,k) ≤ 2*H := by
    have le : k.natAbs.size ≤ k.natAbs := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [radiusWidth]
    have := hw i c
    omega
  have gate (i : Fin n) (ys : List (Fin n)) (a : List RadiusQuery) (ha : radiusFits H a) :
      radiusFits H (gateQueries get i j ys a) := by
    induction ys with
    | nil => simpa only [gateQueries,radiusFits,List.forall_mem_cons] using And.intro (tag false) ha
    | cons c ys ih =>
      simp only [gateQueries,radiusFits,List.forall_mem_cons,(neighbors_spec j).1]
      exact ⟨tag true,test c i _ (by omega),test c i _ (by omega),ih⟩
  have flags : radiusFits H (flagQueries get cs j xs) := by
    induction xs with
    | nil => simpa only [flagQueries,radiusFits,List.forall_mem_singleton] using tag false
    | cons i xs ih =>
      simp only [flagQueries,radiusFits,List.forall_mem_cons]
      exact ⟨tag true,gate i cs _ ih⟩
  have picks (ys : List (Fin n)) :
      radiusFits H (pickQueries get cs j ys (flagQueries get cs j xs)) := by
    induction ys with
    | nil =>
      simp only [pickQueries,radiusFits,List.forall_mem_cons]
      exact ⟨tag false,flags⟩
    | cons i ys ih =>
      simp only [pickQueries,radiusFits,List.forall_mem_cons,List.forall_mem_append]
      refine ⟨tag true,?_,tag true,ih⟩
      intro q hq
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hq
      exact test c i _ (by omega)
  exact picks _

#print axioms radius_tick
#print axioms radius_fits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
