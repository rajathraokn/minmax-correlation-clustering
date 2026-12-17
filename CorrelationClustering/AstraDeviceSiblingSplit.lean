import CorrelationClustering.AstraDeviceFramedSplit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 3072 in
def siblingSplit {C : Type} [Fintype C] (q : Table C) (entry : C) :=
  seqTable siblingGridMachine (framedSplit q entry)
    (fun s => match s with
    | .inr (.inr (.inr (.inr (.inr (.done flag))))) => .inl (splitEntry flag)
    | _ => .inl none)

set_option synthInstance.maxSize 3072 in
set_option maxHeartbeats 6000000 in
/-- The large packing continuation only needs to work at the actual
saved matrix and scale. The small packing branch needs no child. -/
theorem sibling_split {C : Type} [Fintype C] (q : Table C) (entry : C)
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
    let start := siblingStart read B r L L ds ps U (scaleTape Z) z (matrixInput read)
    let K := (5*n+16)*layerBudget xs get S m u L k M
    let T := siblingLimit read r L z+1+(stageTime read Z+1+(matrixTime get u+1)+6177617*K)
    let next : RetainResume n := fun A qs tree =>
      let l := qs.toFinset.card
      retainExecute (List.nodup_finRange n) B k 1 A l p.2.2
        (Mix.prepare xs read (fun a b => (get a b).1) tree l).1
    let g := (retainBranch xs get H Q next).1
    let labels := (retainSplit (List.nodup_finRange n) codes b g).1
    let state := savedTapes read Z z
    let D := layerBudget xs get S m u L k M
    let E := T+1+(R+2+returnCost (4*D+6*state.length))
    FramedCall q entry Q H U codes b (sourceValue g.val) state R →
    ∃ i ≤ E, ∃ a, Stops (siblingSplit q entry) (.inl (.inl (.inl (.inl (.start (.inl (.inr false)))))),start)
      (a,[],state,[],writtenIds (xs.map (sourceValue labels.val)) []) i ∧
      ∀ j d, drive (siblingSplit q entry) j (.inl (.inl (.inl (.inl (.start (.inl (.inr false)))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ z.length+17*E := by
  intro k xs get p u L m M grid U ps ds f codes b H Q start K T next g labels state D E call
  obtain ⟨i,hi,h,space⟩ := sibling_grid_run hn read S B r countIn Z z
  have post := (return_bound hn read S B r 1 countIn Z).2
  obtain ⟨j,hj,a,w⟩ := framed_split q entry Q H U codes b (sourceValue g.val)
    (xs.map (sourceValue labels.val)) D state R call post
  have run := seq_stops (q := framedSplit q entry)
    (fun s => match s with
    | .inr (.inr (.inr (.inr (.inr (.done flag))))) => .inl (splitEntry flag)
    | _ => .inl none) h w
  have lim : i+1+j ≤ E := Nat.add_le_add (Nat.add_le_add_right hi 1) hj
  refine ⟨_,lim,.inr a,run,fun l d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space run e
  have init : tapeSize ((),start) ≤ z.length+13*T := (space 0 _ rfl).2
  refine ⟨le,size.trans ((Nat.add_le_add init (Nat.le_refl _)).trans ?_)⟩
  have hT : T ≤ E := (Nat.le_succ T).trans (Nat.le_add_right _ _)
  exact (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 13 hT) _)
    (Nat.mul_le_mul_left 4 lim)).trans (by omega)

#print axioms sibling_split
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
