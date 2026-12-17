import CorrelationClustering.AstraDeviceSharedBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shared_driver (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    ∃ j ≤ 1235522*((5*n+16)*layerBudget xs get S m u L k M),
      SharedTrace (sharedInput grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
  intro k
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  intro xs grid raw tab
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n) get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  have same := (packedDistinct_spec all raw.1 len).1.trans (distinct_spec raw.1).1
  have tl : tab.length ≤ n := by
    unfold tab
    rw [List.length_map]
    exact (congrArg List.length same).le.trans
      ((List.dedup_sublist _).length_le.trans (len.trans List.length_finRange.le))
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  obtain ⟨e,j,cost,run⟩ := row_driver get S m u L r M f
  refine ⟨e,_,?_,shared_grid grid.2 grid.1.2 tab _ j run⟩
  let a := layerBudget xs get S m u L k M
  have b : sharedCost grid.2 tab+1 ≤ 4*a := shared_bill grid.2 tab hn tl (gl.symm ▸ pos)
  change j ≤ 1235521*((5*n+16)*a) at cost
  change sharedCost grid.2 tab+1+j ≤ 1235522*((5*n+16)*a)
  nlinarith [Nat.zero_le (n*a),Nat.zero_le a]

#print axioms shared_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for the grid including shared input replication. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem shared_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 1235522 * codeBudget G r : ℕ) : ℝ) ≤
      1235531 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 1235522 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 1235522 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 1235522 (code_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 1235522 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 1235522 * codeBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+1235522 = 1235531 by norm_num] at steps
  exact steps hn

#print axioms shared_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
