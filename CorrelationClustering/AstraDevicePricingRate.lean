import CorrelationClustering.AstraDevicePricingWork

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pricing_rate (P : Polynomial ℕ) (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + taskCost P G r : ℕ) : ℝ) ≤
      (9 + (priceConstant P : ℝ)) * ((n : ℝ)^(1600720/δ))^(priceDegree P)) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then taskCost P G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ priceConstant P * (binaryWork G j)^priceDegree P := by
    unfold cost
    split
    · exact pricing_work P G hn ‹4 ≤ j›
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost (priceConstant P)
    (priceDegree P) (Nat.le_add_right _ _) cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  rw [← show cost r = taskCost P G r from if_pos hr]
  exact steps hn

#print axioms pricing_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
