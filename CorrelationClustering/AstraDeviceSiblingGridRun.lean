import CorrelationClustering.AstraDeviceLightRecords

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 2304 in
def siblingGridMachine := seqTable siblingRecords stagedGrid
  (fun _ => Sum.inl (Sum.inl (Sum.inl (Sum.inl SavePC.start))))

set_option synthInstance.maxSize 2304 in
set_option maxHeartbeats 6000000 in
/-- At depth two, run all depth-one light children before the parent's
heavy scan and packing decision. The child argument streams are supplied. -/
theorem sibling_grid_run (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let u := p.1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z 1).1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2
    let ds := (packedDistinct (sourceJobs xs U ps).1).1
    let f := fun P => retainExecute (List.nodup_finRange n) B k 1 P L L read
    let codes := (retainCache (List.nodup_finRange n) U ps f).1
    let b := blank (ps.map viewPass)
    let H := (heavyScan xs U codes b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let start := siblingStart read B r L L ds ps U (scaleTape Z) z (matrixInput read)
    let K := (5*n+16)*layerBudget xs get S m u L k M
    let T := siblingLimit read r L z+1+(stageTime read Z+1+(matrixTime get u+1)+6177617*K)
    ∃ i ≤ T, Stops siblingGridMachine (.inl (.inl (.inl (.start (.inl (.inr false))))),start)
      (.inr (.inr (.inr (.inr (.inr (.done (decide (1 < Q.card))))))),
        (packedMask Q).reverse,gridTape codes,
        protect (packedMask H) (splitFlags U codes b ++ heavyWidth n (savedTapes read Z z)),[]) i ∧
      ∀ j d, drive siblingGridMachine j (.inl (.inl (.inl (.start (.inl (.inr false))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ z.length+13*T := by
  intro k xs get p u L m M grid U ps ds f codes b H Q start K T
  obtain ⟨i,hi,h,_⟩ := light_records hn read S B r countIn Z (scaleTape Z) z (matrixInput read)
  obtain ⟨j,hj,g⟩ := (staged_driver hn read S m Z L r M f).2
  obtain ⟨run,space⟩ := g z
  have r₁ := seq_stops (q := stagedGrid)
    (fun _ => Sum.inl (Sum.inl (Sum.inl (Sum.inl SavePC.start)))) h run
  let A := stageTime read Z+1+(matrixTime get u+1)+6177617*K
  have le : i+1+j ≤ T := Nat.add_le_add (Nat.add_le_add_right hi 1) hj
  refine ⟨_,le,r₁,fun l d e => ?_⟩
  obtain ⟨ll,size⟩ := stops_space r₁ e
  have shrink := (drive_shrink r₁.1).trans
    (Nat.add_le_add_right (show tapeSize _ ≤ z.length+5*A from (space j _ run.1).2) _)
  have a : A ≤ T := Nat.le_add_left _ _
  exact ⟨ll,(size.trans (Nat.add_le_add_right shrink _)).trans (by omega)⟩

#print axioms sibling_grid_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
