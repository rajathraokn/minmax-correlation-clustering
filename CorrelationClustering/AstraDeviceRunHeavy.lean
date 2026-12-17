import CorrelationClustering.AstraDeviceUnrollJob

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def heavyInput (read : Query (Fin n)) (S : Finset (Fin n)) (B r countIn Z : ℕ) :=
  let k := (startWord n r).1.1
  let xs := List.finRange n
  let nd := List.nodup_finRange n
  let get := (meterMatrix xs read).1
  let p := (scaleWord k Z).1
  let u := p.1
  let L := p.2.1
  let m := (count countIn Z).1
  let M := (thresholdWord B Z 0).1
  let f := fun P => retainExecute nd B k 0 P L L read
  let grid := (sourceGrid xs get S m u L k M).1.1.1
  let raw := sourceJobs xs grid.1.2 grid.2
  let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
  let w := layerSuffix S grid.1.2 (sourceValue grid.1.1.val) []
  (unary n,scaleTape Z,wordBits (n := n) none,
    protect (recordStream grid.2 grid.1.2 tab w).reverse (matrixInput read))

def heavyLimit (read : Query (Fin n)) (r Z : ℕ) :=
  let k := (startWord n r).1.1
  558*nodeCost read Z (scaleWord k Z).1.1 (passBudget n*k) []

set_option synthInstance.maxSize 1024 in
def runHeavy := seqTable unrollJob (guardTable (layerMachine callLeaf (.inl (.inl .start))))
  (fun _ => .start (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))))

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2600000 in
theorem run_heavy (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (a t z : Tape) :
    let k := (startWord n r).1.1
    let out := (retainExecute (List.nodup_finRange n) B k 1 S countIn Z read).1
    let d := heavyInput read S B r countIn Z
    let ids := (List.finRange n).map (sourceValue out.val)
    ∃ i ≤ 56*heavyLimit read r Z+7, Stops runHeavy (.inl .beginLoad,a,t,z,false::jobTape d)
      (.inr (.done (.inr (.inr .done))),false::a,false::t,false::z,protect (writtenIds ids []) []) i := by
  intro k out d ids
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
  let w := layerSuffix S grid.1.2 (sourceValue grid.1.1.val) []
  obtain ⟨i,hi,h,space⟩ := bottom_layer hn read S B r countIn Z []
  have cap : passBudget n ≤ K := by
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact Nat.le_mul_of_pos_right _ (by unfold k; rw [(startWord_spec n r).1]; exact Nat.succ_pos _)
  have bound : 279*nodeCost read Z u K w ≤ heavyLimit read r Z := by
    have e := bottom_allowance read S grid.1.2 (sourceValue grid.1.1.val) Z u K hn cap []
    rw [List.length_nil,Nat.mul_zero,Nat.add_zero] at e
    refine e.trans ?_
    unfold K
    rw [layer_budget (xs := xs) (fun i => List.mem_finRange i) nd]
    exact le_rfl
  have size : tapeSize ((),d) ≤ 17*heavyLimit read r Z :=
    (space 0 _ rfl).2.trans (Nat.mul_le_mul_left 17 bound)
  have time := hi.trans bound
  have bill : unrollTime d+1+(5*i+2) ≤ 56*heavyLimit read r Z+7 := by
    unfold unrollTime
    simp only [tapeSize] at size
    omega
  exact ⟨_,bill,seq_stops (q := guardTable (layerMachine callLeaf (.inl (.inl .start))))
    (fun _ => .start (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))))))
    (unroll_job d a t z) (boxed_stops (a,t,z,[]) h)⟩

#print axioms run_heavy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
