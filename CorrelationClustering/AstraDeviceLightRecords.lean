import CorrelationClustering.AstraDeviceSiblingLimit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

set_option synthInstance.maxSize 1536 in
set_option maxHeartbeats 4800000 in
/-- The depth-two light-child schedule uses the exact keys and child
parameters in retainCache. The per-child argument frames are supplied. -/
theorem light_records (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (t z v : Tape) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let p := (scaleWord k Z).1
    let L := p.2.1
    let m := (count countIn Z).1
    let M := (thresholdWord B Z 1).1
    let grid := (sourceGrid xs get S m p.1 L k M).1.1.1
    let U := grid.1.2
    let ps := grid.2
    let ds := (packedDistinct (sourceJobs xs U ps).1).1
    let f := fun P => retainExecute (List.nodup_finRange n) B k 1 P L L read
    let out := sourceRecords ps U (ds.map fun P => (P,f P))
    let start := siblingStart read B r L L ds ps U t z v
    let T := siblingLimit read r L z
    ∃ i ≤ T, Stops siblingRecords (.inl (.inl (.start (.inl (.inr false)))),start)
      (.inr (.inr (.inr .done)),out,t,z,v) i ∧
      ∀ j d, drive siblingRecords j (.inl (.inl (.start (.inl (.inr false)))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ passBudget n*k+t.length+z.length+v.length+8*T := by
  intro k xs get p L m M grid U ps ds f out start T
  have len : ds.length ≤ n := child_mask_jobs get S m p.1 L k M
  have pl : ps.length = k := (retainJobs_spec (fun i => List.mem_finRange i)
    (List.nodup_finRange n) get S m p.1 L k M).2.2.2
  obtain ⟨i,hi,h,s⟩ := sibling_records hn read B r L L ds len ps U t z v
  obtain ⟨b,c⟩ := sibling_limit hn read B r L L ds len ps pl U z
  refine ⟨i,hi.trans b,h,fun j d hd => ?_⟩
  obtain ⟨jle,space⟩ := s j d hd
  refine ⟨jle,space.trans ?_⟩
  unfold T k
  omega

#print axioms light_records
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
