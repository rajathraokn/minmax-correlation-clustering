import CorrelationClustering.AstraDeviceClassCell

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classTasks (ps : List (GridPass n)) : List (ClassTask n) :=
  ps.flatMap fun p => (enumerate (List.finRange n) p.2).map fun c => (p,c)

theorem class_tasks (U : Finset (Fin n)) (ps : List (GridPass n)) :
    (classTasks ps).map (classValue U) = (sourceJobs (List.finRange n) U ps).1 := by
  simp only [classTasks,sourceJobs,List.map_flatMap,List.map_map,Function.comp_def,classValue]

#print axioms class_tasks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem class_length (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    (classTasks grid.2).length ≤ n := by
  intro grid
  have b := job_grid get S m u L k M
  change (sourceJobs (List.finRange n) grid.1.2 grid.2).1.length ≤ n at b
  rw [← class_tasks,List.length_map] at b
  exact b

#print axioms class_length
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classReady (U : Finset (Fin n)) (ds : List (ClassTask n)) :=
  ∀ d ∈ ds, ∃ i, classTrace U d i ∧ classFee U d i ≤ 400*(n+2)^3

theorem class_traces (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    classReady grid.1.2 (classTasks grid.2) := by
  intro xs grid d hd
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hd
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨cs,j,e⟩ := cover_rows xs get grid.1.2 L k k (indexedLight xs get grid.1.2 (256*u) M).1 p hp
  obtain ⟨src,P⟩ := p
  change src = _ at e
  subst src
  exact class_cell grid.1.2 get cs j L P c

#print axioms class_traces
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
