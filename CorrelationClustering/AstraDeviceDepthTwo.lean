import CorrelationClustering.AstraDeviceBranchFinish

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem depth_cost (read : Query (Fin n)) (r Z R : ℕ) (w : Tape) :
    let k := (startWord n r).1.1
    let p := (scaleWord k Z).1
    let get := (meterMatrix (List.finRange n) read).1
    let K := passBudget n*k
    let T := siblingLimit read r p.2.1 w+1+(stageTime read Z+1+(matrixTime get p.1+1)+
      6177617*((5*n+16)*K))
    let F := returnCost (4*K+6*(savedTapes read Z w).length)+235*nodeCost read Z p.1 K w
    5*T+2+1+(R+1+(5*F+2)) ≤ 5*parentLimit read r Z R w := by
  intro k p get K T F
  let G := returnCost (4*K+6*(savedTapes read Z w).length)
  let N := 235*nodeCost read Z p.1 K w
  have h : T+1+(R+2+G)+N ≤ parentLimit read r Z R w := parent_limit read r Z R w
  change 5*T+2+1+(R+1+(5*(G+N)+2)) ≤ _
  omega

theorem sealed_space {C : Type} [Fintype C] {q : Table C} {a : Config C} {c : C}
    {i T : ℕ} (ids : List (Fin n)) (z : Tape) (hn : 0 < n) (len : ids.length = n)
    (bound : i ≤ T)
    (h : Stops q a (c,sealTapes ([],z,[],writtenIds ids []) []) i) :
    ∀ j d, drive q j a = some d → j ≤ i ∧
      tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro j d e
  obtain ⟨le,size⟩ := stops_space h e
  have cap := hit_overhead hn ids len
  have init := drive_shrink h.1
  simp only [tapeSize,sealTapes,zip4,protect_length,List.length_nil] at init
  unfold tapeSize at size ⊢
  exact ⟨le,by omega⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 6144 in
def depthTwo := seqTable (guardTable siblingGridMachine) branchFinish
  (fun q => match q with
    | .done (.inr (.inr (.inr (.inr (.inr (.done flag)))))) => .inl (branchEntry flag)
    | _ => .inl none)

set_option synthInstance.maxSize 6144 in
set_option maxHeartbeats 6000000 in
/-- Both branches execute using one finite table. All job arguments
are prepared. The heavy answer is computed by the depth-one machine. -/
theorem depth_two (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) :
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
    let arg := branchArg read Q H B r Z
    let start := sealTapes (siblingStart read B r L L ds ps U (scaleTape Z) w (matrixInput read)) arg.1
    let out := (retainExecute (List.nodup_finRange n) B k 2 S countIn Z read).1
    let T := 5*parentLimit read r Z arg.2 w
    ∃ i ≤ T, Stops depthTwo (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start)
      (.inr (.inr (.done (.inr (.inr (.inr .done))))),
        sealTapes ([],z,[],writtenIds (xs.map (sourceValue out.val)) []) []) i ∧
      ∀ j d, drive depthTwo j (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start) = some d →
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
  obtain ⟨j,hj,t⟩ := branch_finish hn read B r Z K Q H S U codes b opt labels z cap post
  have run := seq_stops (q := branchFinish)
    (fun q => match q with
    | .done (.inr (.inr (.inr (.inr (.inr (.done flag)))))) => .inl (branchEntry flag)
    | _ => .inl none) (boxed_stops ([],[],[],arg.1) h) t
  have time : 5*i+2+1+j ≤ T :=
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hi) 2) 1)
      hj).trans (depth_cost read r Z arg.2 w)
  exact ⟨_,time,run,sealed_space (xs.map (sourceValue out.val)) z hn (by simp [xs]) time run⟩

#print axioms depth_cost
#print axioms sealed_space
#print axioms depth_two
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
