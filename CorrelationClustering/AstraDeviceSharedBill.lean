import CorrelationClustering.AstraDeviceSharedGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_stream (ps : List (GridPass n)) (tab : RetainTable n) (c : Fin n)
    (len : tab.length ≤ n) :
    (passStream (ps.map passPrefix)).length ≤ 1 + ps.length * (38*(n+2)^3) := by
  induction ps with
  | nil => simp [passStream]
  | cons p ps ih =>
    have h := prefix_size p tab c len
    have slack : 1 ≤ (n+2)^3 := by ring_nf; omega
    rw [List.map_cons,passStream,List.length_cons,protect_length,List.length_cons,
      Nat.add_mul ps.length 1,one_mul]
    omega

#print axioms shared_stream
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem share_bill (k w t s : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hw : w ≤ n+1) (ht : t ≤ 18*(n+2)^3) (hs : s ≤ 1+k*(38*(n+2)^3)) :
    shareCost n w t s + 1 ≤ 4 * (passBudget n * k) := by
  calc
    _ ≤ shareCost n (n+1) (18*(n+2)^3) (1+k*(38*(n+2)^3)) + 1 := by
      unfold shareCost broadcastCost countCost distributeCost
      gcongr
    _ ≤ _ := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      unfold shareCost broadcastCost countCost distributeCost passBudget
      simp only [Nat.succ_eq_add_one]
      ring_nf
      omega

#print axioms share_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_bill (ps : List (GridPass n)) (tab : RetainTable n)
    (hn : 0 < n) (len : tab.length ≤ n) (pos : 0 < ps.length) :
    sharedCost ps tab + 1 ≤ 4 * (passBudget n * ps.length) := by
  let c : Fin n := ⟨0,hn⟩
  obtain ⟨p,_⟩ := List.exists_mem_of_ne_nil ps (List.ne_nil_of_length_pos pos)
  have size := prefix_size p tab c len
  exact share_bill _ _ _ _ hn pos (Nat.size_le.mpr Nat.lt_two_pow_self)
    (by omega) (shared_stream ps tab c len)

#print axioms shared_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
