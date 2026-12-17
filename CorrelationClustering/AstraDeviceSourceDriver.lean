import CorrelationClustering.AstraDeviceSourceGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem source_driver (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    SourceBound (sourceRecords grid.2 grid.1.2 tab)
      (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1
      ((5*n+16)*layerBudget xs get S m u L k M) := by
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
  let a := layerBudget xs get S m u L k M
  have b : sharedCost grid.2 tab+1 ≤ 4*a := shared_bill grid.2 tab hn tl (gl.symm ▸ pos)
  obtain ⟨sizeIn,bill⟩ := source_bill grid.2 grid.1.2 tab hn tl (gl.symm ▸ pos)
  change readerCost grid.2 tab + 1 ≤ a at bill
  change j ≤ 1235521*((5*n+16)*a) at cost
  refine ⟨e,source_space ?_ ?_ (source_grid grid.2 grid.1.2 tab _ j run)⟩
  · have le : a ≤ (5*n+16)*a := Nat.le_mul_of_pos_left _ (by omega)
    exact sizeIn.trans (le_trans (by omega : readerCost grid.2 tab ≤ a) le)
  · change readerCost grid.2 tab+1+(sharedCost grid.2 tab+1+j) ≤ 1235522*((5*n+16)*a)
    nlinarith [Nat.zero_le (n*a),Nat.zero_le a]

#print axioms source_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
