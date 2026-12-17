import CorrelationClustering.AstraDeviceHitMachine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_overhead (hn : 0 < n) (ids : List (Fin n)) (len : ids.length = n) :
    (writtenIds ids []).length+hitTime n+3 ≤ passBudget n := by
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [written_length,len]
  unfold hitTime passBudget
  simp only [List.length_nil]
  nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^4)]

#print axioms hit_overhead
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_cost (read : Query (Fin n)) (Z u K : ℕ) (z : Tape) (ids : List (Fin n))
    (hn : 0 < n) (len : ids.length = n) (cap : passBudget n ≤ K) :
    let get := (meterMatrix (List.finRange n) read).1
    1+(stageTime read Z+z.length+(writtenIds ids []).length+1+4*matrixCost get u+1+hitTime n)
      ≤ 4*nodeCost read Z u K z := by
  intro get
  have b := (hit_overhead hn ids len).trans cap
  have m : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  dsimp only [nodeCost,get,matrixTime]
  omega

#print axioms hit_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem hit_suffix_length (S U : Finset (Fin n)) (w : Tape) :
    (hitSuffix S U w).length = 3*n+1+w.length := by
  simp only [hitSuffix,maskFeed,List.length_reverse,List.length_append,hit_size,List.length_finRange]

#print axioms hit_suffix_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
