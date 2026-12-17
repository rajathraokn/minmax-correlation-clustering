import CorrelationClustering.AstraMixRate

namespace CorrelationClustering.Astra.Exec.Mix
open LP Bits

theorem bit_mix (n r : ℕ) : bitBound n r ≤ mixBits n r := by
  have t : bitBound n r + 1 ≤ tableBits n r := Nat.le_mul_of_pos_left _ (by positivity)
  unfold mixBits
  omega

theorem access_mix (n r : ℕ) :
    accessCap n r ≤ mixBits n r * (5*mixBits n r+6)+3 := by
  by_cases z : n = 0
  · simp [accessCap,cellCap,z]
  have h : r ≤ mixBits n r := by
    have le : r ≤ tableBits n r := Nat.lt_two_pow_self.le.trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ n+1) r).trans (Nat.le_mul_of_pos_right _ (by omega)))
    unfold mixBits
    omega
  have a : cellCap n r ≤ bitBound n r := by
    unfold bitBound cellCap
    exact Nat.le_mul_of_pos_right _ (by positivity)
  unfold accessCap
  exact Nat.add_le_add_right (Nat.mul_le_mul (a.trans (bit_mix n r)) (by omega)) _

theorem raw_fee (n r : ℕ) :
    let b := mixBits n r
    accessCap n r + 2 + laneBits n r +
      (b+1+1+reduceFee (b+1)+(b+1)+(b+1)+1) ≤ allowance n r 0 := by
  intro b
  have le : n ≤ b := by unfold b mixBits; omega
  have u : laneBits n r ≤ (b+4)*(b+1)+b :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (bit_mix n r)
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (access_mix n r) _) u) _)
  simp only [allowance,pow_zero,one_mul,unitCost,scalarFee,reduceFee,passFee]
  unfold b
  nlinarith [Nat.zero_le ((mixBits n r)^3)]

#print axioms raw_fee
end CorrelationClustering.Astra.Exec.Mix
