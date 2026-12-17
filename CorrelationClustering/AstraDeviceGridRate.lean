import CorrelationClustering.AstraDeviceGridWrite

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem grid_driver (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    ∃ j ≤ 308881*((5*n+16)*layerBudget xs get S m u L k M),
      GridWritten (rowFeed grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
  intro k
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  exact grid_whole get S m u L k M pos f

#print axioms grid_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for one full four-stack execution per grid. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem grid_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 308881 * codeBudget G r : ℕ) : ℝ) ≤
      308890 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 308881 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 308881 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 308881 (code_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 308881 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 308881 * codeBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+308881 = 308890 by norm_num] at steps
  exact steps hn

#print axioms grid_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
