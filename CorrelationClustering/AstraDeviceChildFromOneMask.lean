import CorrelationClustering.AstraDeviceMaskTwinStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def oneMaskChild := seqTable maskTwin stagedChild (fun _ => (.inl (.inl .wfst)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Create both common-mask encodings from one protected mask. -/
theorem child_from_one_mask (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := sizedMaskStart read Z grid.2 grid.1.2 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999974*((5*n+16)*K) ≤ T ∧ Stops oneMaskChild (.inl .start,start)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .done))))))))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive oneMaskChild j (.inl .start,start) = some d →
          j ≤ i ∧ tapeSize d ≤ 81*T := by
  intro k xs nd get p u L m M grid K out prev z len w start T
  have prep := mask_twin_start read Z grid.2 grid.1.2 w
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_stage hn read S B r countIn Z prev z len
  have cost := mask_twin_charge hn
  have kK : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  have bill : 14*n+12+1+999974*((5*n+16)*K) ≤ 999975*((5*n+16)*K) := by omega
  exact prefix_run (q := stagedChild) (k := 73) (fun _ => .inl (.inl .wfst)) prep bill run hi space

#print axioms child_from_one_mask
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
