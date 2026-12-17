import CorrelationClustering.AstraDeviceDepthRate
import CorrelationClustering.AstraDeviceFinishScale
import CorrelationClustering.AstraDeviceRescale

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 16384 in
def depthScaled := seqTable (guardTable siblingGridMachine) (finishScale rescale rescaleStart)
  (fun q => match q with
    | .done (.inr (.inr (.inr (.inr (.inr (.done flag)))))) => .inl (if flag then some (.inl (.inl (.inl .beginLoad))) else none)
    | _ => .inl none)

set_option synthInstance.maxSize 16384 in
set_option maxHeartbeats 9000000 in
/-- The guarded heavy call receives the parent scale and computes its
own scale. Other argument streams are still prepared. -/
theorem depth_scaled (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) (hk : countIn ≤ n+Z) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let u := p.1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z 1).1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2
    let ds := (packedDistinct (sourceJobs xs U ps).1).1
    let f := fun P => retainExecute (List.nodup_finRange n) B k 1 P L L read
    let codes := (retainCache (List.nodup_finRange n) U ps f).1
    let b := blank (ps.map viewPass)
    let H := (heavyScan xs U codes b).1
    let Q := (indexedPack xs get u (enumerate xs H)).1.1
    let w := layerSuffix S U (sourceValue grid.1.1.val) z
    let arg := scaledArg read Q H B r Z
    let start := sealTapes (siblingStart read B r L L ds ps U (scaleTape Z) w (matrixInput read)) arg.1
    let out := Mix.execute xs B k 2 S countIn Z read
    let T := 2*depthBound n k out.2 z.length
    ∃ i ≤ T, Stops depthScaled (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start)
      (.inr (.inr (.done (.inr (.inr (.inr .done))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthScaled j (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro k xs get p u L m M grid U ps ds f codes b H Q w arg start out T
  let nd := List.nodup_finRange n
  let K := passBudget n*k
  let opt : Fitted n (Option (Fin n)) :=
    ⟨grid.1.1.val,grid.1.1.property.le.trans (retainSize nd)⟩
  let g := (retainBranch xs get H Q (parentNext read B r Z)).1
  let labels := (retainSplit nd codes b g).1
  have cap : passBudget n ≤ K := Nat.le_mul_of_pos_right _ (by
    unfold k
    rw [(startWord_spec n r).1]
    exact Nat.succ_pos _)
  have post := (return_bound hn read S B r 1 countIn Z).2
  obtain ⟨i,hi,h,_⟩ := sibling_grid_run hn read S B r countIn Z w
  simp only [layer_budget (xs := List.finRange n) (fun i => List.mem_finRange i) nd] at hi post
  obtain ⟨l,cost,patch⟩ := rescale_correct hn Z
  obtain ⟨j,hj,t⟩ := finish_scale hn read B r Z K Q H S U codes b opt labels z cap patch cost post
  have run := seq_stops (q := (finishScale rescale rescaleStart))
    (fun q => match q with
    | .done (.inr (.inr (.inr (.inr (.inr (.done flag)))))) => .inl (if flag then some (.inl (.inl (.inl .beginLoad))) else none)
    | _ => .inl none) (boxed_stops ([],[],[],arg.1) h) t
  have base : 5*i+2+1+j ≤ 5*parentLimit read r Z arg.2 w :=
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hi) 2) 1)
      hj).trans (depth_cost read r Z arg.2 w)
  have heavy := heavy_charge read S B r countIn Z
  dsimp only at heavy
  rw [packed_heavy read S B k] at heavy
  have lim := parent_rate hn read S U (sourceValue grid.1.1.val) B r countIn Z _ z heavy
  have charge : arg.2 ≤ 2*(branchArg read Q H B r Z).2 := scaled_charge read Q H B r Z
  have eq := indexedExecute_eq (fun i => List.mem_finRange i) nd B k 2 S countIn Z read
    (by simpa [k,(startWord_spec n r).1] using hk)
  have old : 5*parentLimit read r Z (branchArg read Q H B r Z).2 w ≤
      depthBound n k out.2 z.length := by
    unfold out
    rw [← eq]
    exact lim
  have time : 5*i+2+1+j ≤ T := by
    unfold T
    dsimp only [parentLimit] at old base
    omega
  have labels := (retainExecute_spec (fun i => List.mem_finRange i) nd B k 2 S countIn Z read).1
  rw [eq] at labels
  refine ⟨_,time,?_⟩
  have ok := sealed_space (xs.map (sourceValue (retainExecute nd B k 2 S countIn Z read).1.val))
    z hn (by simp [xs]) time run
  unfold out
  rw [← labels]
  exact ⟨run,ok⟩

#print axioms depth_scaled
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
