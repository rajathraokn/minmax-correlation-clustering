import CorrelationClustering.AstraDeviceSerialFlags

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def serialBundle (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (cs : List (Fin n)) (hits : List Tape) (rs : List (List (Bool × Bool))) (z v : Tape) :=
  echoInput cs (pickFeed hits (flagStream rs [])) (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse v)

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
def depthSerial := seqTable serialPrep depthSuffix
  (fun _ => .inl (.inl (.inl (.inl (.inl (.inl .start))))))

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
/-- The machine generates the row IDs from the vertex count and the order of the flag rows. -/
theorem depth_serial (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let start := serialBundle read B r Z L ds ps (gridCenters get S m u k) (gridPick get S m u k).2
      (gridFlags get S m u k)
      z (jobRecords read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    let T := treeSlice xs B k 2 S countIn Z read + suffixFee n z.length
    ∃ i ≤ T + passBudget n, Stops depthSerial (.inl (.inl .start),start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done))))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthSerial j (.inl (.inl .start),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 1069213*D := by
  intro k xs get p u L m M grid U ps ds f codes b H Q start out D T
  obtain ⟨i,hi,h,_⟩ := depth_suffix hn read S B r countIn Z z hk
  obtain ⟨j,hj,g⟩ := serial_prepare get S m u L k M (suffixRest read B r Z L ds) z
    (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
  rw [← grid_flags get S m u k] at g
  have run := seq_stops (q := depthSuffix)
    (fun _ => .inl (.inl (.inl (.inl (.inl (.inl .start)))))) g h
  have cap : j+1+i ≤ T + passBudget n := by
    rw [Nat.add_comm _ i]
    exact Nat.add_le_add hi ((Nat.succ_le_succ hj).trans (serial_rate hn S))
  refine ⟨_,cap,run,?_⟩
  intro l d hd
  obtain ⟨hl,hs⟩ := sealed_space (xs.map out.1) z hn (by simp [xs]) cap run l d hd
  have time : T = 133651*D := slice_time read S B k countIn Z z.length hk
  have size : 2*(z.length+passBudget n) ≤ D := (suffix_rate read S B r countIn Z z.length hk).2
  exact ⟨hl,hs.trans (by omega)⟩

#print axioms depth_serial
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
