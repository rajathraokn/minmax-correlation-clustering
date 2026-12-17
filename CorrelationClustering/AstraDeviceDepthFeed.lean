import CorrelationClustering.AstraDeviceFeedStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem feed_rate (h i D E P T : ℕ) (size : h ≤ 1069929*D)
    (time : i ≤ T + 2*P + 89*E) (slice : T = 133651*D)
    (budget : 2*P ≤ D) (charge : E ≤ D) (pos : 1 ≤ D) :
    5*h+3+1+i ≤ 5483390*D := by omega

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
def depthFeed := seqTable feedTable depthUnfold (fun _ => .inl .next)

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem depth_feed (hn : 0 < n) (rank : ℕ)
    (x : Fin (boxCols (List.finRange n) rank).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z w : Tape) (hk : countIn ≤ n+Z) :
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
    let start := feedInput k countIn Z (packedMask S) (List.ofFn x)
      (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    flagCap k countIn Z (packedMask S).length w.length ≤ out.2+w.length ∧
    js.length = n*(4*S.card+4)+2 ∧
    (∀ a ∈ js, a < (boxCols (List.finRange n) rank).length+2) ∧
    ∃ i ≤ 5483390*D, Stops depthFeed (.inl .start,start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done)))))))))))))))))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthFeed j (.inl .start,start) = some d →
        j ≤ i ∧ tapeSize d ≤ 43867121*D := by
  intro read k xs get p u L m M grid U ps ds f codes b H Q cs js start out D
  obtain ⟨len,card,addr,i,hi,h,space⟩ := depth_flags hn rank x fee S B r countIn Z z w hk
  refine ⟨len,card,addr,?_⟩
  let t := suffixRest read B r Z L ds
  let v := protect (passRaw ps).reverse (jobRecords read Q H B r Z)
  let a := flagsInput cs (js.map (slotValue x))
    (flagResult k countIn Z (packedMask S) (List.ofFn x)) Z t z v
  obtain ⟨g,bound⟩ := feed_start rank x fee S k countIn Z t z v
  have run := seq_stops (q := depthUnfold) (fun _ => .inl .next) g h
  have init : a.1.length+a.2.1.length+a.2.2.1.length+a.2.2.2.length ≤ 1069929*D :=
    (space 0 _ rfl).2
  change (headerResult k countIn Z (packedMask S) (List.ofFn x)).length ≤ a.2.1.length at bound
  have size := (suffix_rate read S B r countIn Z z.length hk).2
  change 2*(z.length+passBudget n) ≤ D at size
  have pos : 1 ≤ D := by unfold D depthBound; dsimp only; omega
  have cap := feed_rate (headerResult k countIn Z (packedMask S) (List.ofFn x)).length i D
    out.2 (passBudget n) _ (by omega) hi (slice_time read S B k countIn Z z.length hk)
    (by omega) (depth_covers ..) pos
  refine ⟨_,cap,run,?_⟩
  intro l d hd
  obtain ⟨hl,hs⟩ := sealed_space (xs.map out.1) z hn (by simp [xs]) cap run l d hd
  exact ⟨hl,hs.trans (by omega)⟩

#print axioms feed_rate
#print axioms depth_feed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
