import CorrelationClustering.AstraDeviceCodeTable

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem grid_item (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (pos : 0 < ps.length) (c : Fin n) (i : ℕ) :
    gatherCost (rowFeed ps U tab c) i []
      (codeTape ((retainCodes (List.nodup_finRange n) U ps tab).1 c)) ≤
      ps.length * (126*(n+2)^3) + 5*i := by
  have base : (rowFeed ps U tab c).2.1 = [false] := feed_base _ _ _ _ _ _
  have wid := code_width ps U tab c
  have cap : 5*(2+2*(n+1))+18 ≤ 126*(n+2)^3 := by
    ring_nf
    omega
  have room := Nat.mul_le_mul_left ps.length cap
  simp only [gatherCost,base,List.length_cons,List.length_nil]
  nlinarith

#print axioms grid_item
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem grid_write (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (pos : 0 < ps.length) (i : Fin n → ℕ)
    (h : ∀ c, Written (rowFeed ps U tab c) ((retainCodes (List.nodup_finRange n) U ps tab).1 c) (i c)) :
    ∃ k ≤ passBudget n * ps.length + 5*(∑ c, i c),
      GridWritten (rowFeed ps U tab) (retainCodes (List.nodup_finRange n) U ps tab).1 k := by
  let s := rowFeed ps U tab
  let v := (retainCodes (List.nodup_finRange n) U ps tab).1
  let b := fun c => gatherCost (s c) (i c) [] (codeTape (v c))
  refine ⟨_,?_,code_table s v i h⟩
  apply (pass_sum i b (ps.length*(126*(n+2)^3)) 0 (fun c => by
    simpa only [zero_mul,add_zero] using grid_item ps U tab pos c (i c))).trans
  exact le_of_eq (by unfold passBudget; ring)

#print axioms grid_write
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The nonempty grid produced for the driver. Empty lists are also
covered by code_table, without charging them to a zero pass budget. -/
theorem grid_whole (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) (hk : 0 < k)
    (f : Finset (Fin n) → Retained n) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    ∃ j ≤ 308881*((5*n+16)*layerBudget xs get S m u L k M),
      GridWritten (rowFeed grid.2 grid.1.2 tab)
        (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 j := by
  intro xs grid raw tab
  have all : ∀ i, i ∈ xs := fun _ => List.mem_finRange _
  have size := (maskLength all (List.nodup_finRange n) get S m u L k M).2
  rw [← sourceGrid_spec] at size
  have gl : grid.2.length = k := by
    simpa only [viewWork,List.length_map,grid] using size
  obtain ⟨i,r,b⟩ := code_grid get S m u L k M f
  obtain ⟨j,cost,run⟩ := grid_write grid.2 grid.1.2 tab (gl.symm ▸ hk) i r
  let a := layerBudget xs get S m u L k M
  refine ⟨j,cost.trans ?_,run⟩
  change a + 5*(∑ c, i c) ≤ 308881*((5*n+16)*a)
  change (∑ c, i c) ≤ (5*n+16)*(61776*a) at b
  nlinarith [Nat.zero_le (n*a),Nat.zero_le a]

#print axioms grid_whole
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
