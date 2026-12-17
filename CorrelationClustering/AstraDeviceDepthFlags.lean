import CorrelationClustering.AstraDeviceFlagRequest

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def flagsInput (cs : List (Fin n)) (row : List ℚ) (scores : Tape)
    (Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  ([false,false,false],tallyHeader n cs.length (UnitBox.wireRow row ++ false::u),
    scores ++ false::false::false::false::z,false::v)

theorem flag_start (r : ℕ) (x : Fin (boxCols (List.finRange n) r).length → ℚ)
    (fee : Col (Fin n) → ℕ) (S : Finset (Fin n)) (k K Z : ℕ)
    (cs : List (Fin n)) (row : List ℚ) (t z v : Tape) :
    let get := (meterMatrix (List.finRange n) (slotQuery r x fee)).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    flagsInput cs row (flagResult k K Z (packedMask S) (List.ofFn x)) Z t z v =
      unfoldInput cs row (scoreJobs get S m u k) Z t z v := by
  simp only [flagsInput,unfoldInput,flag_result r x fee]

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem depth_flags (hn : 0 < n) (rank : ℕ)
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
    let start := flagsInput cs (js.map (slotValue x)) (flagResult k countIn Z (packedMask S) (List.ofFn x)) Z
      (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    let T := treeSlice xs B k 2 S countIn Z read + suffixFee n z.length
    flagCap k countIn Z (packedMask S).length w.length ≤ out.2+w.length ∧
    js.length = n*(4*S.card+4)+2 ∧
    (∀ a ∈ js, a < (boxCols (List.finRange n) rank).length+2) ∧
    ∃ i ≤ T + 2*passBudget n + 89*out.2, Stops depthUnfold (.inl .next,start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done))))))))))))))))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthUnfold j (.inl .next,start) = some d →
        j ≤ i ∧ tapeSize d ≤ 1069929*D := by
  intro read k xs get p u L m M grid U ps ds f codes b H Q cs js start out D T
  constructor
  · have len : (packedMask S).length = n := by simp [packedMask]
    rw [len]
    exact flag_charge read B k countIn Z w.length 1 S hk
  · unfold start
    rw [flag_start rank x fee]
    exact depth_unfold hn rank x fee S B r countIn Z z hk

#print axioms flag_start
#print axioms depth_flags
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
