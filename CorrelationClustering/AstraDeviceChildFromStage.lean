import CorrelationClustering.AstraDeviceStagePass

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def stagePassStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :=
  stageInput ps U (false::protect (maskRemainder U w) (scaleTape Z)) (matrixInput read)

theorem stage_pass_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :
    Stops stageBlocks (.inl .wfst,stagePassStart read Z ps U w)
      (.inr .halt,passSourceStart read Z ps U w) (stagePassTime ps) := by
  exact stage_pass ps U _ _

#print axioms stage_pass_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def stagedChild := seqTable stageBlocks sourcePassChild (fun _ => .inl (.inl (.inl .start)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Reconstruct the pass template from the width word, preserving the
protected block stream for count generation and the later child stage. -/
theorem child_from_stage (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
      let start := stagePassStart read Z grid.2 grid.1.2 w
      let T := 560*nodeCost read Z u K []+2240*z.length
      ∃ i, i+999975*((5*n+16)*K) ≤ T ∧ Stops stagedChild (.inl (.inl .wfst),start)
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr .done)))))))),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive stagedChild j (.inl (.inl .wfst),start) = some d →
          j ≤ i ∧ tapeSize d ≤ 73*T := by
  intro k xs nd get p u L m M grid K out prev z len w start T
  have prep := stage_pass_start read Z grid.2 grid.1.2 w
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,run,space⟩ := child_from_pass_blocks hn read S B r countIn Z prev z len
  have cost := stage_charge hn grid.2 K rfl cap
  have kK : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  have bill : stagePassTime grid.2+1+999975*((5*n+16)*K) ≤
      999981*((5*n+16)*K) := by omega
  exact prefix_run (q := sourcePassChild) (k := 65) (fun _ => .inl (.inl (.inl .start)))
    prep bill run hi space

#print axioms child_from_stage
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
