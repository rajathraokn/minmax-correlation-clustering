import CorrelationClustering.AstraDeviceUnfoldRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
def depthUnfold := seqTable unfoldTable depthJudge (fun _ => .inl .start)

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem depth_unfold (hn : 0 < n) (rank : ℕ)
    (x : Fin (boxCols (List.finRange n) rank).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) (hk : countIn ≤ n+Z) :
    let read := slotQuery rank x fee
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
    let cs := gridCenters get S m u k
    let js := gridSlots (slotAddress rank) cs
    let start := unfoldInput cs (js.map (slotValue x)) (scoreJobs get S m u k) Z
      (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    let T := treeSlice xs B k 2 S countIn Z read + suffixFee n z.length
    js.length = n*(4*S.card+4)+2 ∧
    (∀ a ∈ js, a < (boxCols (List.finRange n) rank).length+2) ∧
    ∃ i ≤ T + 2*passBudget n + 89*out.2, Stops depthUnfold (.inl .next,start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done))))))))))))))))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthUnfold j (.inl .next,start) = some d →
        j ≤ i ∧ tapeSize d ≤ 1069929*D := by
  intro read k xs get p u L m M grid U ps ds f codes b H Q cs js start out D T
  obtain ⟨len,addr,i,hi,h,_⟩ := depth_judge hn rank x fee S B r countIn Z z hk
  refine ⟨len,addr,?_⟩
  have g := unfold_input get S m u k Z (js.map (slotValue x)) (suffixRest read B r Z L ds)
    z (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
  have run := seq_stops (q := depthJudge) (fun _ => .inl .start) g h
  have root := radix_charge read B k countIn Z 1 S
  have eq := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  rw [eq] at root
  have hj : radixSize read m k Z ^ 6 ≤ out.2 := root
  have cap : unfoldWork (scoreJobs get S m u k)+1+i ≤ T + 2*passBudget n + 89*out.2 := by
    change i ≤ T + 2*passBudget n + 81*out.2 at hi
    have e : unfoldWork (scoreJobs get S m u k)+1 ≤
        8*radixSize read m k Z ^ 6 := (unfold_charge read S m u k Z).2
    omega
  refine ⟨_,cap,run,?_⟩
  intro l d hd
  obtain ⟨hl,hs⟩ := sealed_space (xs.map out.1) z hn (by simp [xs]) cap run l d hd
  have time : T = 133651*D := slice_time read S B k countIn Z z.length hk
  have size : 2*(z.length+passBudget n) ≤ D := (suffix_rate read S B r countIn Z z.length hk).2
  have le : out.2 ≤ D := depth_covers ..
  exact ⟨hl,hs.trans (by omega)⟩

#print axioms depth_unfold
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
