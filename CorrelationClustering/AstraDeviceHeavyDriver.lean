import CorrelationClustering.AstraDeviceHeavyGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Compute the retained layer's actual heavy set and preserve the codes for splitting. -/
theorem heavy_driver (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    HeavyBound (sourceRecords grid.2 grid.1.2 tab) grid.1.2
      (retainCache (List.nodup_finRange n) grid.1.2 grid.2 f).1 (blank (grid.2.map viewPass))
      ((5*n+16)*layerBudget xs get S m u L k M) := by
  intro k xs grid raw tab
  obtain ⟨eq,h⟩ := grid_return hn get S m u L r M f
  have short := (source_driver hn get S m u L r M f).2.1
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  refine ⟨eq,heavy_grid grid.2 grid.1.2 tab _
    (retainCache_length (List.nodup_finRange n) grid.1.2 grid.2 f) _ short h ?_⟩
  let y := (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1
  let a := layerBudget xs get S m u L k M
  have b : heavyTime y+1 ≤ 2*a := heavy_bill grid.2 grid.1.2 tab hn (gl.symm ▸ pos)
  change heavyTime y+5 ≤ 2*((5*n+16)*a)
  nlinarith [Nat.zero_le (n*a),show 1 ≤ a by omega]

#print axioms heavy_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for the grid through the heavy scan. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem heavy_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 6177616 * codeBudget G r : ℕ) : ℝ) ≤
      6177625 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 6177616 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 6177616 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 6177616 (code_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 6177616 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 6177616 * codeBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+6177616 = 6177625 by norm_num] at steps
  exact steps hn

#print axioms heavy_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
