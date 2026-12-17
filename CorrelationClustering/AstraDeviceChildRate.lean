import CorrelationClustering.AstraDeviceChildTailCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Include the child conversion and depth-zero preparation allowance.
The remaining input generation and outer suffix transfers are separate. -/
theorem child_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 560*(4*stageBudget G r + 6177628 * codeBudget G r) : ℕ) : ℝ) ≤
      3459478960 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨len,eq,bound,steps⟩ := node_rate G ε he q
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have h := steps hn
  change ((zTotal G r + 4*stageBudget G r + 6177628 * codeBudget G r : ℕ) : ℝ) ≤
    6177641 * ((n : ℝ)^(1600720/δ))^2 at h
  push_cast at h ⊢
  linarith [Nat.cast_nonneg (α := ℝ) (zTotal G r)]

#print axioms child_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
