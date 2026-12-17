import CorrelationClustering.AstraDeviceMirrorFrame

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def singleChild := seqTable mirrorFrame arrayChild (fun _ => .inl (.inl (.inl .start)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 3200000 in
/-- Use a single parent mask, with only the earlier sibling blocks above the caller suffix. -/
theorem child_from_single (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := tableStart read Z grid.2 S grid.1.2 grid.1.1.val (blocksFeed (childBlocks prev) z)
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999960*((5*n+16)*K) ≤ T+6*z.length+2*z.length ∧ Stops singleChild (.inl .start,start)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .done)))))))))))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive singleChild j (.inl .start,start) = some d →
          j ≤ i ∧ tapeSize d ≤ 105*(T+6*z.length+2*z.length) := by
  intro k xs nd get p u L m M grid K out prev z len start T
  have prep := mirror_start read Z grid.2 S grid.1.2 grid.1.1.val prev z
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_array hn read S B r countIn Z prev z len
  have kK : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  have cost := mask_twin_charge hn
  have bill : 6*n+3+1+999960*((5*n+16)*K) ≤ 999961*((5*n+16)*K) := by omega
  exact prefix_run (q := arrayChild) (k := 97) (fun _ => .inl (.inl (.inl .start)))
    prep bill run hi space

#print axioms child_from_single
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
