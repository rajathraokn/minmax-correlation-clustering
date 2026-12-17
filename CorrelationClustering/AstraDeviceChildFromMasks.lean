import CorrelationClustering.AstraDeviceChildMaskCost

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 512 in
def maskChild := seqTable childMasks (childLayer callLeaf (.inl (.inl .start)))
  (fun _ => (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))))))))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
/-- Build all depth-zero records, execute the positive-depth child,
and return its keyed wire rows in the parent's actual block stream. -/
theorem child_from_masks (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let jobs := (packedDistinct raw.1).1
    let K := layerBudget xs get S m u L k M
    let out := retainExecute nd B k 1 S countIn Z read
    ∀ (prev : RetainTable n) (z : Tape),
      let w := layerSuffix S grid.1.2 (sourceValue grid.1.1.val) (childTail S prev z)
      let start := maskStart read Z grid.2 grid.1.2 jobs w
      let T := 280*nodeCost read Z u K w
      ∃ i ≤ T, Stops maskChild (.inl .next,start)
        (.inr (.inr (.inr .done)),[],blocksFeed (childBlocks (prev ++ [(S,out)])) z,[],[]) i ∧
        ∀ j d, drive maskChild j (.inl .next,start) = some d →
          j ≤ i ∧ tapeSize d ≤ 25*T := by
  intro k xs nd get p u L m M grid raw jobs K out prev z w start T
  let f := fun P => retainExecute nd B k 0 P L L read
  have empty : emptyJobs jobs f := fun _ _ => rfl
  have prep := child_mask_start read Z grid.2 grid.1.2 jobs f w empty
  have cap : passBudget n ≤ K := by
    have pos : 0 < k := by
      unfold k
      rw [(startWord_spec n r).1]
      exact Nat.succ_pos _
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ pos
  have bill := child_mask_cost read Z u K jobs.length grid.1.2 w hn
    (child_mask_jobs get S m u L k M) cap
  obtain ⟨i,hi,run,space⟩ := child_bottom hn read S B r countIn Z prev z
  have join := seq_stops (q := childLayer callLeaf (.inl (.inl .start)))
    (fun _ => (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))))) prep run
  let j₀ := maskJobTime n jobs.length (maskRemainder grid.1.2 w)
  change i ≤ 279*nodeCost read Z u K w+passBudget n at hi
  change j₀+1+passBudget n ≤ nodeCost read Z u K w at bill
  have total : j₀+1+i ≤ T := by unfold T; omega
  refine ⟨_,total,join,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := stops_space join e
  have init := (space 0 _ rfl).2
  have delta := drive_shrink prep.1
  let mid := (unary n,scaleTape Z,wordBits (n := n) none,
    protect (recordStream grid.2 grid.1.2 (jobs.map fun P => (P,f P)) w).reverse (matrixInput read))
  change tapeSize (_,mid) ≤ 21*(279*nodeCost read Z u K w+passBudget n) at init
  change tapeSize (_,start) ≤ tapeSize (_,mid)+4*j₀ at delta
  change tapeSize d ≤ tapeSize (_,start)+4*(j₀+1+i) at peak
  simp only [tapeSize] at delta init peak
  refine ⟨le,peak.trans ?_⟩
  unfold T at *
  omega

#print axioms child_from_masks
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
