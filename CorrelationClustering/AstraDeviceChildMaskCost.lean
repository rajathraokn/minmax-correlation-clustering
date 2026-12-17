import CorrelationClustering.AstraDeviceChildSpace

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_mask_jobs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    (packedDistinct raw.1).1.length ≤ n := by
  intro xs grid raw
  have all : ∀ i, i ∈ xs := fun i => List.mem_finRange i
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n) get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  rw [(packedDistinct_spec all raw.1 len).1,(distinct_spec raw.1).1]
  exact (List.dedup_sublist _).length_le.trans (len.trans List.length_finRange.le)

#print axioms child_mask_jobs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem child_mask_cost (read : Query (Fin n)) (Z u K m : ℕ) (U : Finset (Fin n)) (w : Tape)
    (hn : 0 < n) (len : m ≤ n) (cap : passBudget n ≤ K) :
    maskJobTime n m (maskRemainder U w)+1+passBudget n ≤ nodeCost read Z u K w := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have l : m*(7*n+7)+1+(3*(2*n+1)+3)+1 ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_right (7*n+7) len,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have k : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  simp only [maskJobTime,maskRemainder,List.length_cons,protect_length,List.length_reverse,
    packedMask,List.length_map,List.length_finRange,nodeCost]
  omega

#print axioms child_mask_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
