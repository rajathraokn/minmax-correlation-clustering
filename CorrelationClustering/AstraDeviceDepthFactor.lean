import CorrelationClustering.AstraDeviceFactorBatch

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def factorBundle (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (cs : List (Fin n)) (qs : List RadiusQuery) (u : ℕ) (z v : Tape) :=
  factorInput cs qs u (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse v)

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
def depthFactor := seqTable factorTable depthSign (fun _ => .inl .next)

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
/-- Start the depth-two controller from binary threshold magnitudes.
    The two global counts, the center order and padded fields are still supplied. -/
theorem depth_factor (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let start := factorBundle read B r Z L ds ps (gridCenters get S m u k) (gridQueries get S m u k) u
      z (jobRecords read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    let T := treeSlice xs B k 2 S countIn Z read + suffixFee n z.length
    ∃ i ≤ T + passBudget n + 4*out.2, Stops depthFactor (.inl .start,start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done))))))))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthFactor j (.inl .start,start) = some d →
        j ≤ i ∧ tapeSize d ≤ 1069245*D := by
  intro k xs get p u L m M grid U ps ds f codes b H Q start out D T
  obtain ⟨i,hi,h,_⟩ := depth_sign hn read S B r countIn Z z hk
  let qs := gridQueries get S m u k
  have g := factor_batch (gridCenters get S m u k) qs u (suffixRest read B r Z L ds) z
    (protect (passRaw ps).reverse (jobRecords read Q H B r Z))
  have run := seq_stops (q := depthSign) (fun _ => .inl .next) g h
  have root := radix_charge read B k countIn Z 1 S
  have eq := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S countIn Z read (by simpa using hk)
  rw [eq] at root
  have hj : limitWork qs+2 ≤ out.2 := (limit_charge read S m k Z).trans root
  have cap : factorTime qs+1+1+i ≤ T + passBudget n + 4*out.2 := by
    have hs := factor_work qs
    change i ≤ T + passBudget n + 3*out.2 at hi
    omega
  refine ⟨_,cap,run,?_⟩
  intro l d hd
  obtain ⟨hl,hs⟩ := sealed_space (xs.map out.1) z hn (by simp [xs]) cap run l d hd
  have time : T = 133651*D := slice_time read S B k countIn Z z.length hk
  have size : 2*(z.length+passBudget n) ≤ D := (suffix_rate read S B r countIn Z z.length hk).2
  have le : out.2 ≤ D := depth_covers ..
  exact ⟨hl,hs.trans (by omega)⟩

#print axioms depth_factor
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
