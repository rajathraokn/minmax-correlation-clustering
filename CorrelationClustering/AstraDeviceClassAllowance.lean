import CorrelationClustering.AstraDeviceClassGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Leave room for preparing class arguments in addition to the scan
and deduplication. The term in z still belongs to the caller. -/
theorem class_allowance (read : Query (Fin n)) (S U : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (Z u K : ℕ) (prev : RetainTable n) (z : Tape) (len : prev.length ≤ n)
    (hn : 0 < n) (cap : passBudget n ≤ K) :
    1000000*((5*n+16)*K) + 280*nodeCost read Z u K (layerSuffix S U p (childTail S prev z)) ≤
      560*nodeCost read Z u K []+2240*z.length := by
  have h := child_tail_size S prev z len hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have l : 3*n+1+(n*(2*labelWidth n+1)+(n+(2*labelWidth n+2))) ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have k : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  simp only [nodeCost,layer_suffix,List.length_nil]
  omega

#print axioms class_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_room (n K : ℕ) (cap : passBudget n ≤ K) :
    5*passBudget n + 999995*((5*n+16)*K) ≤ 1000000*((5*n+16)*K) := by
  have k : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  omega

#print axioms class_room
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
