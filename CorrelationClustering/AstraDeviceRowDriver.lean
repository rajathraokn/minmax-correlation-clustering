import CorrelationClustering.AstraDeviceRowTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Restore each vertex's shared child pool after every pass. The
full output is also the code table of the projected children. -/
theorem row_whole (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) (hk : 0 < k)
    (f : Finset (Fin n) → Retained n) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    ∃ j ≤ 1235521*((5*n+16)*layerBudget xs get S m u L k M),
      RowGrid (rowArgs grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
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
  have tl' : tab.length ≤ xs.length := tl.trans List.length_finRange.symm.le
  refine ⟨(retainCodes_spec all (List.nodup_finRange n) grid.1.2 grid.2 tab tl').1,?_⟩
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  obtain ⟨i,r,b⟩ := prep_grid get S m u L k M f
  obtain ⟨j,cost,run⟩ := row_write grid.2 grid.1.2 tab tl (gl.symm ▸ hk) i r
  let a := layerBudget xs get S m u L k M
  refine ⟨j,cost.trans ?_,run⟩
  change 6*a + 5*(∑ c, i c) ≤ 1235521*((5*n+16)*a)
  change (∑ c, i c) ≤ 4*(5*n+16)*(61776*a) at b
  nlinarith [Nat.zero_le (n*a),Nat.zero_le a]

#print axioms row_whole
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem row_driver (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    ∃ j ≤ 1235521*((5*n+16)*layerBudget xs get S m u L k M),
      RowGrid (rowArgs grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
  intro k
  have pos : 0 < k := by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _
  exact row_whole get S m u L k M pos f

#print axioms row_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
