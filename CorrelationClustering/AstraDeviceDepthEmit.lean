import CorrelationClustering.AstraDeviceEmitRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def emitInput (cs : List (Fin n)) (row : List ℚ) (j Z : ℕ) (t z v : Tape) : Four Tape :=
  let y := false::protect (writtenIds cs [false]).reverse t
  let u := protect (countBlock n Z []).reverse y
  (emitWord cs.length j [false,false],UnitBox.wireRow row ++ false::u,
    stampCount n cs.length (false::false::false::z),false::v)

theorem emit_input (cs : List (Fin n)) (row : List ℚ) (j Z : ℕ) (t z v : Tape) :
    Stops emitTable (.inl (false,false),emitInput cs row j Z t z v)
      (.inr (.inr .done),stampInput cs row j Z t z v) (emitTime cs.length j) := by
  unfold emitInput stampInput
  dsimp only [stampCount,spreadCount]
  exact emit_start cs.length j _ _ _ _

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
def depthEmit := seqTable emitTable depthStamp (fun _ => .inl (.inl (.inl (.inl (.inl .start)))))

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem depth_emit (hn : 0 < n) (rank : ℕ)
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
    let start := emitInput cs (js.map (slotValue x)) (chosenTick get S m u k) Z
      (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    let T := treeSlice xs B k 2 S countIn Z read + suffixFee n z.length
    js.length = n*(4*S.card+4)+2 ∧
    (∀ a ∈ js, a < (boxCols (List.finRange n) rank).length+2) ∧
    ∃ i ≤ T + passBudget n + 79*out.2, Stops depthEmit (.inl (.inl (false,false)),start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done)))))))))))))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthEmit j (.inl (.inl (false,false)),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 1069845*D := by
  intro read k xs get p u L m M grid U ps ds f codes b H Q cs js start out D T
  obtain ⟨len,addr,i,hi,h,_⟩ := depth_stamp hn rank x fee S B r countIn Z z hk
  refine ⟨len,addr,?_⟩
  have g := emit_input cs (js.map (slotValue x)) (chosenTick get S m u k) Z (suffixRest read B r Z L ds)
    z (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
  have lenCs : cs.length = S.card := (grid_centers get S m u k).1
  rw [lenCs] at g
  have run := seq_stops (q := depthStamp) (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) g h
  have root := radix_charge read B k countIn Z 1 S
  have eq := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  rw [eq] at root
  have hj : limitWork (gridQueries get S m u k)+2 ≤ out.2 := (limit_charge read S m k Z).trans root
  have cap : emitTime S.card (chosenTick get S m u k)+1+i ≤ T + passBudget n + 79*out.2 := by
    change i ≤ T + passBudget n + 31*out.2 at hi
    have := emit_cap hn get S m u k
    omega
  refine ⟨_,cap,run,?_⟩
  intro l d hd
  obtain ⟨hl,hs⟩ := sealed_space (xs.map out.1) z hn (by simp [xs]) cap run l d hd
  have time : T = 133651*D := slice_time read S B k countIn Z z.length hk
  have size : 2*(z.length+passBudget n) ≤ D := (suffix_rate read S B r countIn Z z.length hk).2
  have le : out.2 ≤ D := depth_covers ..
  exact ⟨hl,hs.trans (by omega)⟩

#print axioms emit_input
#print axioms depth_emit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
