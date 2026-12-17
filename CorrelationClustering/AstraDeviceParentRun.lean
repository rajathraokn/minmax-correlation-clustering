import CorrelationClustering.AstraDeviceAttachParent

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 4096 in
def parentMachine {C : Type} [Fintype C] (q : Table C) (entry : C) :=
  seqTable (siblingSplit q entry) attachParent
    (fun _ => .inl (.inl (.inl (.inl (.inl .labels)))))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 6000000 in
/-- Run depth two through return of the final labels, given the light
arguments, parent frames and a continuation at the actual saved state. -/
theorem parent_run {C : Type} [Fintype C] (q : Table C) (entry : C)
    (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) (R : ℕ) :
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
    let next : RetainResume n := fun A qs tree =>
      let l := qs.toFinset.card
      retainExecute (List.nodup_finRange n) B k 1 A l p.2.2
        (Mix.prepare xs read (fun a b => (get a b).1) tree l).1
    let g := (retainBranch xs get H Q next).1
    let w := layerSuffix S U (sourceValue grid.1.1.val) z
    let start := siblingStart read B r L L ds ps U (scaleTape Z) w (matrixInput read)
    let out := (retainExecute (List.nodup_finRange n) B k 2 S countIn Z read).1
    let A := parentLimit read r Z R w
    FramedCall q entry Q H U codes b (sourceValue g.val) (savedTapes read Z w) R →
    ∃ i ≤ A, Stops (parentMachine q entry) (.inl (.inl (.inl (.inl (.inl (.start (.inl (.inr false))))))),start)
      (.inr (.inr (.inr .done)),[],z,[],writtenIds (xs.map (sourceValue out.val)) []) i ∧
      ∀ j d, drive (parentMachine q entry) j (.inl (.inl (.inl (.inl (.inl (.start (.inl (.inr false))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ w.length+21*A := by
  intro k xs get p u L m M grid U ps ds f codes b H Q next g w start out A call
  let nd := List.nodup_finRange n
  let opt : Fitted n (Option (Fin n)) :=
    ⟨grid.1.1.val,grid.1.1.property.le.trans (retainSize nd)⟩
  let labels := (retainSplit nd codes b g).1
  have pos : 0 < k := by unfold k; rw [(startWord_spec n r).1]; exact Nat.succ_pos _
  have cap : passBudget n ≤ passBudget n*k := Nat.le_mul_of_pos_right _ pos
  obtain ⟨i,hi,a,h,space⟩ := sibling_split q entry hn read S B r countIn Z w R call
  obtain ⟨j,hj,t⟩ := attach_parent hn read Z k (passBudget n*k) S U opt labels z cap
  have run := seq_stops (q := attachParent)
    (fun _ => .inl (.inl (.inl (.inl (.inl .labels))))) h t
  simp only [layer_budget (xs := List.finRange n) (fun i => List.mem_finRange i) nd] at hi space
  have budget := parent_limit read r Z R w
  have time : i+1+j ≤ A := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add hi hj).trans budget
  refine ⟨_,time,run,fun l d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space run e
  have init : tapeSize ((),start) ≤ w.length+17*A :=
    (space 0 _ rfl).2.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left 17 ((Nat.le_add_right _ _).trans budget)) _)
  exact ⟨le,size.trans ((Nat.add_le_add init (Nat.mul_le_mul_left 4 time)).trans
    (show w.length+17*A+4*A ≤ w.length+21*A from parent_space w.length A))⟩

#print axioms parent_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
