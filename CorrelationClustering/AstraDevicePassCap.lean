import CorrelationClustering.AstraDeviceBudget

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Claude Code's direct arithmetic subgoal for the two-call budget. -/
theorem pass_cap (n : ℕ) : 126*n*(n+2)^3 ≤ (n+2)^12 := by
  have h1 : n ≤ n + 2 := by omega
  have h2 : 2 ≤ n + 2 := by omega
  have h3 : 126 ≤ (n + 2) ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 8)
  calc 126 * n * (n + 2) ^ 3
      ≤ 126 * (n + 2) * (n + 2) ^ 3 := by nlinarith [Nat.zero_le ((n + 2) ^ 3)]
    _ = 126 * (n + 2) ^ 4 := by ring
    _ ≤ (n + 2) ^ 8 * (n + 2) ^ 4 := Nat.mul_le_mul_right _ h3
    _ = (n + 2) ^ 12 := by ring

#print axioms pass_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History

theorem pass_seed {n r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) : passBudget n ≤ seedFee n r := by
  have a : passBudget n ≤ (n+2)^12 := by
    rw [show passBudget n = 126*n*(n+2)^3 by unfold passBudget; ring]
    exact pass_cap n
  apply a.trans
  apply le_trans _ (meterSeed (flagMeter n) hn hr)
  change _ ≤ flagLayerCap n
  unfold flagLayerCap flagWork
  dsimp only
  omega

#print axioms pass_seed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
