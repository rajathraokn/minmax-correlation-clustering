import CorrelationClustering.AstraDeviceCentreStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def centreChild := seqTable centrePrepare compactChild (fun _ => .inl .again)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Filter the candidates by each pass mask and generate the calls
from one table per pass. The candidate streams remain input fields. -/
theorem child_from_centres (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := centreStart read Z grid.2 grid.1.2 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999992*((5*n+16)*K) ≤ T ∧ Stops centreChild (.inl (.inl (.inr false)),start)
        (.inr (.inr (.inr (.inr (.inr (.inr .done))))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive centreChild j (.inl (.inl (.inr false)),start) = some d →
          j ≤ i ∧ tapeSize d ≤ 49*T := by
  intro k xs nd get p u L m M grid K out prev z len w start T
  obtain ⟨j,hj,prep⟩ := centre_start read Z grid.2 grid.1.2 w
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_compact hn read S B r countIn Z prev z len
  have cost := centre_charge hn grid.2 K rfl cap
  have room : j+1+i+999992*((5*n+16)*K) ≤ T :=
    centre_reserve n K i j T ((Nat.add_le_add_right hj 1).trans cost) hi
  have total : j+1+i ≤ T := by omega
  have init := (space 0 _ rfl).2
  change tapeSize (CentreSealPC.done,compactStart read Z grid.2 grid.1.2 w) ≤ 41*T at init
  refine ⟨_,room,seq_stops (q := compactChild) (fun _ => .inl .again)
    prep run,fun l d e => ?_⟩
  obtain ⟨le,peak⟩ := job_space (q := compactChild) (fun _ => .inl .again)
    prep run init total l d e
  exact ⟨le,peak.trans (by omega)⟩

#print axioms child_from_centres
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
