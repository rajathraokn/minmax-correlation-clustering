import CorrelationClustering.AstraDeviceJobAllowance

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def rawChild := seqTable jobMachine maskChild (fun _ => .inl .next)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Take the source jobs in their original order, including duplicates.
Compute the child records and return the depth-one result to the parent. -/
theorem child_from_raw (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let raw := sourceJobs xs grid.1.2 grid.2
    let K := layerBudget xs get S m u L k M
    let out := retainExecute nd B k 1 S countIn Z read
    ∀ (prev : RetainTable n) (z : Tape), prev.length ≤ n →
      let w := layerSuffix S grid.1.2 (sourceValue grid.1.1.val) (childTail S prev z)
      let start := jobInput read Z grid.2 grid.1.2 raw.1 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i ≤ T, Stops rawChild (.inl .start,start)
        (.inr (.inr (.inr (.inr .done))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive rawChild j (.inl .start,start) = some d →
          j ≤ i ∧ tapeSize d ≤ 33*T := by
  intro k xs nd get p u L m M grid raw K out prev z len w start T
  have jobs := job_grid get S m u L k M
  have prep := job_input read Z grid.2 grid.1.2 raw.1 w jobs
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  have bill := job_allowance read S grid.1.2 (sourceValue grid.1.1.val) Z u K prev z len hn cap
  have cost := job_budget hn raw.1 jobs
  obtain ⟨i,hi,run,space⟩ := child_from_masks hn read S B r countIn Z prev z
  let t := 280*nodeCost read Z u K w
  change i ≤ t at hi
  change passBudget n + t ≤ T at bill
  have total : jobTime raw.1+1+i ≤ T := by omega
  have init := (space 0 _ rfl).2
  change tapeSize (JobPC.done,maskStart read Z grid.2 grid.1.2 (packedDistinct raw.1).1 w) ≤
    25*t at init
  refine ⟨_,total,seq_stops (q := maskChild) (fun _ => .inl .next) prep run,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := job_space (q := maskChild) (fun _ => .inl .next) prep run init total j d e
  exact ⟨le,peak.trans (by omega)⟩

#print axioms child_from_raw
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
