import CorrelationClustering.AstraDeviceClassCompact

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def compactChild := seqTable classFan classChild (fun _ => .inl (.inl (.inl (.inr .next))))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Generate the class arguments from one shared scan mask and a
stream of centre words with their source rows, then run the child. -/
theorem child_from_compact (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let K := layerBudget xs get S m u L k M
    let out := retainExecute nd B k 1 S countIn Z read
    ∀ (prev : RetainTable n) (z : Tape), prev.length ≤ n →
      let w := layerSuffix S grid.1.2 (sourceValue grid.1.1.val) (childTail S prev z)
      let start := compactStart read Z grid.2 grid.1.2 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999994*((5*n+16)*K) ≤ T ∧ Stops compactChild (.inl .again,start)
        (.inr (.inr (.inr (.inr (.inr .done)))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive compactChild j (.inl .again,start) = some d →
          j ≤ i ∧ tapeSize d ≤ 41*T := by
  intro k xs nd get p u L m M grid K out prev z len w start T
  let j := classFanCost (classTasks grid.2).length n
  have prep := class_compact read Z grid.2 grid.1.2 w
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_classes hn read S B r countIn Z prev z len
  have room : j+1+i+999994*((5*n+16)*K) ≤ T :=
    class_reserve _ n K i T hn (class_length get S m u L k M) cap hi
  have total : j+1+i ≤ T := by omega
  have init := (space 0 _ rfl).2
  change tapeSize (ClassFanPC.done,classStart read Z grid.2 grid.1.2 w) ≤ 33*T at init
  refine ⟨_,room,seq_stops (q := classChild) (fun _ => .inl (.inl (.inl (.inr .next))))
    prep run,fun l d e => ?_⟩
  obtain ⟨le,peak⟩ := job_space (q := classChild) (fun _ => .inl (.inl (.inl (.inr .next))))
    prep run init total l d e
  exact ⟨le,peak.trans (by omega)⟩

#print axioms child_from_compact
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
