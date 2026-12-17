import CorrelationClustering.AstraDevicePassSourceStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def sourcePassChild := seqTable passSource counterChild (fun _ => .inl (.inl (.inr false)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Use one copy of the pass blocks. Reconstruct the centre stream and
both counts, then execute the depth-one child and return its keyed rows. -/
theorem child_from_pass_blocks (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := passSourceStart read Z grid.2 grid.1.2 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999981*((5*n+16)*K) ≤ T ∧ Stops sourcePassChild (.inl (.inl (.inl .start)),start)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .done))))))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive sourcePassChild j (.inl (.inl (.inl .start)),start) = some d →
          j ≤ i ∧ tapeSize d ≤ 65*T := by
  intro k xs nd get p u L m M grid K out prev z len w start T
  have prep := pass_source_start read Z grid.2 grid.1.2 w
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_counts hn read S B r countIn Z prev z len
  have cost := pass_source_charge hn grid.2 K rfl cap
  have kK : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  have bill : passSourceTime grid.2+1+999981*((5*n+16)*K) ≤
      999990*((5*n+16)*K) := by omega
  exact prefix_run (q := counterChild) (k := 57) (fun _ => .inl (.inl (.inr false)))
    prep bill run hi space

#print axioms child_from_pass_blocks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
