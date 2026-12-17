import CorrelationClustering.AstraFetch

namespace CorrelationClustering.Astra.Exec.Bits.History

theorem fetch_cost {H : ℕ} (big : 16 ≤ H) (ss : List Tape)
    (small : massBits ss + ss.length ≤ H) : (fetch ss).2 ≤ H^5 := by
  let d := massBits ss
  have sm : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have le : d ≤ H := by unfold d; omega
  have fee := bootFee_le (by omega : 8 ≤ H) small le
  refine (fetch_spec ss).2.trans ?_
  change bootFee ss.length d d.size d + (d+ss.length*(3*d.size+1)) + d*(4*d.size+6) ≤ _
  apply le_trans (b := H^4 + (H+H*(3*H+1)) + H*(4*H+6))
  · exact Nat.add_le_add (Nat.add_le_add fee (by gcongr <;> omega)) (by gcongr; omega)
  have p := Nat.mul_le_mul_right (H^4) big
  have t := Nat.mul_le_mul_right (H^3) big
  have q := Nat.mul_le_mul_right (H^2) big
  have r := Nat.mul_le_mul_right H big
  nlinarith

#print axioms fetch_cost
end CorrelationClustering.Astra.Exec.Bits.History
