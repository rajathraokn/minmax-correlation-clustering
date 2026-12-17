import CorrelationClustering.AstraDeviceQueryGrid
import CorrelationClustering.AstraDeviceEntryRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the label and conditional scan reservations. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem query_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 21 * runBudget G r : ℕ) : ℝ) ≤
      30 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 21 * runBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 21 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 21 (run_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 21 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 21 * runBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+21 = 30 by norm_num] at steps
  exact steps hn

#print axioms query_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
