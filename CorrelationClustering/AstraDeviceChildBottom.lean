import CorrelationClustering.AstraDeviceChildLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- Execute a depth-one subproblem and add its actual rows to
the parent's block stream, preserving any earlier blocks. -/
theorem child_bottom (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let nd := List.nodup_finRange n
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let u := p.1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z 0).1
    let f := fun P => retainExecute nd B k 0 P L L read
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    let K := layerBudget xs get S m u L k M
    let out := retainExecute nd B k 1 S countIn Z read
    ChildBound callLeaf (.inl (.inl .start)) read Z grid.2 S grid.1.2 tab
      (sourceValue grid.1.1.val) out (fun w => 279*nodeCost read Z u K w+passBudget n) := by
  intro k xs nd get p u L m M f grid raw tab K out
  exact child_layer callLeaf (.inl (.inl .start)) read Z grid.2 S grid.1.2 tab
    (sourceValue grid.1.1.val) out (fun w => 279*nodeCost read Z u K w) hn
    (child_answers B k 0 countIn Z S read) (bottom_layer hn read S B r countIn Z)

#print axioms child_bottom
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
