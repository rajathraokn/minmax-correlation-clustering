import CorrelationClustering.AstraDevicePassRuns
import CorrelationClustering.AstraDeviceRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the class-call reservations. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem scan_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + runBudget G r : ℕ) : ℝ) ≤
      10 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then runBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 1 * (binaryWork G j)^2 := by
    simp only [cost,one_mul]
    split
    · exact run_budget G hn ‹4 ≤ j›
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 1 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = runBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_one,show (9:ℝ)+1 = 10 by norm_num] at steps
  exact steps hn

#print axioms scan_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
