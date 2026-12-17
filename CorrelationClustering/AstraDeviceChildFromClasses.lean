import CorrelationClustering.AstraDeviceClassAllowance

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def classChild := seqTable classPrep maskChild (fun _ => .inl .next)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- From the encoded per-centre calls, compute and deduplicate the jobs
and return the depth-one result as a keyed child block. -/
theorem child_from_classes (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := classStart read Z grid.2 grid.1.2 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999995*((5*n+16)*K) ≤ T ∧ Stops classChild (.inl (.inl (.inl (.inr .next))),start)
        (.inr (.inr (.inr (.inr .done))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive classChild j (.inl (.inl (.inl (.inr .next))),start) = some d →
          j ≤ i ∧ tapeSize d ≤ 33*T := by
  intro k xs nd get p u L m M grid K out prev z len w start T
  let raw := sourceJobs xs grid.1.2 grid.2
  obtain ⟨j,hj,prep⟩ := class_prepare hn read Z get S m u L k M w
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  have bill := class_allowance read S grid.1.2 (sourceValue grid.1.1.val) Z u K prev z len hn cap
  have cost := class_room n K cap
  obtain ⟨i,hi,run,space⟩ := child_from_masks hn read S B r countIn Z prev z
  let t := 280*nodeCost read Z u K w
  change i ≤ t at hi
  change 1000000*((5*n+16)*K) + t ≤ T at bill
  have room : j+1+i+999995*((5*n+16)*K) ≤ T := by omega
  have total : j+1+i ≤ T := by omega
  have init := (space 0 _ rfl).2
  change tapeSize (JobPC.done,maskStart read Z grid.2 grid.1.2 (packedDistinct raw.1).1 w) ≤
    25*t at init
  refine ⟨_,room,seq_stops (q := maskChild) (fun _ => .inl .next) prep run,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := job_space (q := maskChild) (fun _ => .inl .next) prep run init total j d e
  exact ⟨le,peak.trans (by omega)⟩

#print axioms child_from_classes
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
