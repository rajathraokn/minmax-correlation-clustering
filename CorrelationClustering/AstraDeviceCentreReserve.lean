import CorrelationClustering.AstraDeviceCentreSeal

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreCharge (n m : ℕ) := m*(100*(n+2)^3)+1+1+(3*n+2)

theorem centre_charge (hn : 0 < n) (ps : List (GridPass n)) (K : ℕ)
    (cap : K = passBudget n * ps.length) (pos : passBudget n ≤ K) :
    centreCharge n ps.length+1 ≤ 2*K := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have a : 100*(n+2)^3 ≤ passBudget n := by omega
  have l : ps.length*(100*(n+2)^3) ≤ K := by
    rw [cap,Nat.mul_comm (passBudget n)]
    exact Nat.mul_le_mul_left _ a
  have e : 3*n+5 ≤ passBudget n := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  unfold centreCharge
  omega

#print axioms centre_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem centre_reserve (n K i j T : ℕ) (prep : j+1 ≤ 2*K)
    (run : i+999994*((5*n+16)*K) ≤ T) :
    j+1+i+999992*((5*n+16)*K) ≤ T := by
  have h : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  omega

#print axioms centre_reserve
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
