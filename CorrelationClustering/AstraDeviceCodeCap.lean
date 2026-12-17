import CorrelationClustering.AstraDeviceCodeRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem code_cap (n : ℕ) :
    (5*n+16)*passBudget n ≤ (n+2)^12 := by
  unfold passBudget
  ring_nf
  omega

#print axioms code_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
