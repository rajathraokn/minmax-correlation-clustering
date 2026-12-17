import CorrelationClustering.AstraDeviceRowArgs

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prefix_size (p : GridPass n) (tab : RetainTable n) (c : Fin n)
    (len : tab.length ≤ n) :
    (passPrefix p).length + (commonPool tab).length ≤ 18*(n+2)^3 := by
  have h := prepare_size p ∅ c tab len
  dsimp only [tapeSize,prepArgs] at h
  rw [pass_prefix,List.length_append] at h
  omega

#print axioms prefix_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem row_items (ps : List (GridPass n)) (tab : RetainTable n) (c : Fin n)
    (len : tab.length ≤ n) :
    let xs := ps.map passPrefix
    let x := wordBits (some c)
    let t := commonPool tab
    3*(passStream xs).length + 5*(xs.map (packCost x t)).sum ≤
      3 + ps.length * (420*(n+2)^3) := by
  have w : (wordBits (some c)).length ≤ n+1 :=
    (field_length _ _).le.trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  induction ps with
  | nil => simp [passStream]
  | cons p ps ih =>
    have size := prefix_size p tab c len
    have slack : 30*(n+1)+46 ≤ 42*(n+2)^3 := by ring_nf; omega
    dsimp only at ih ⊢
    rw [List.map_cons,passStream,List.length_cons,protect_length,List.map_cons,List.sum_cons,
      List.length_cons,Nat.add_mul ps.length 1,one_mul]
    unfold packCost at ih ⊢
    omega

#print axioms row_items
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem row_bill (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (c : Fin n) (len : tab.length ≤ n) (pos : 0 < ps.length) :
    3*(rowArgs ps U tab c).2.1.length + 5*(rowCost ps tab c+1) ≤
      ps.length * (5*(126*(n+2)^3)) := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos pos)
  have size := prefix_size p tab c len
  have work := row_items ps tab c len
  have w : (wordBits (some c)).length ≤ n+1 :=
    (field_length _ _).le.trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  have room : 10*(n+1)+90*(n+2)^3+20*n+58 ≤ 150*(n+2)^3 := by ring_nf; omega
  have fan : 5*(4*n+5) ≤ 60*(n+2)^3 := by ring_nf; omega
  have a := Nat.le_mul_of_pos_left (150*(n+2)^3) pos
  have b := Nat.mul_le_mul_left ps.length fan
  dsimp only [rowArgs,rowCost,rowPackCost,fanCost] at work ⊢
  nlinarith

#print axioms row_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
