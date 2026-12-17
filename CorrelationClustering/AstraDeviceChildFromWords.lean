import CorrelationClustering.AstraDeviceWordPrep

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def wordsChild := seqTable wordPrep oneMaskChild (fun _ => .inl .start)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 2200000 in
/-- Prepare the widths, two masks, option stream and suffix for one depth-one return. -/
theorem child_from_words (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := wordStart read Z grid.2 S grid.1.2 (sourceValue grid.1.1.val) (childTail S prev z)
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999964*((5*n+16)*K) ≤ T+6*z.length ∧ Stops wordsChild (.inl (.inl (.inl .s0)),start)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .done)))))))))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive wordsChild j (.inl (.inl (.inl .s0)),start) = some d →
          j ≤ i ∧ tapeSize d ≤ 89*(T+6*z.length) := by
  intro k xs nd get p u L m M grid K out prev z len start T
  obtain ⟨j,hj,prep⟩ := word_prep hn read Z grid.2 S grid.1.2 (sourceValue grid.1.1.val) prev z len
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_one_mask hn read S B r countIn Z prev z len
  have kK : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  have bill : j+1+999964*((5*n+16)*K) ≤ 999974*((5*n+16)*K)+6*z.length := by omega
  exact prefix_suffix (q := oneMaskChild) (k := 81) (extra := 6*z.length)
    (fun _ => .inl .start) prep bill run hi space

#print axioms child_from_words
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
