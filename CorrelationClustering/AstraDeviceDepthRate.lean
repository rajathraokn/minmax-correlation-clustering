import CorrelationClustering.AstraDeviceHeavyCharge
import CorrelationClustering.AstraDeviceParentRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def depthInput (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) :=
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
  let w := layerSuffix S U (sourceValue grid.1.1.val) z
  let arg := branchArg read Q H B r Z
  sealTapes (siblingStart read B r L L ds ps U (scaleTape Z) w (matrixInput read)) arg.1

set_option synthInstance.maxSize 6144 in
set_option maxHeartbeats 4200000 in
/-- The machine computes the indexed labels on prepared input. The
transition bound uses the indexed work counter and caller length. -/
theorem depth_rate (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let start := depthInput read S B r countIn Z z
    let out := indexedExecute xs B k 2 S countIn Z read
    let T := depthBound n k out.2 z.length
    ∃ i ≤ T, Stops depthTwo (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start)
      (.inr (.inr (.done (.inr (.inr (.inr .done))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthTwo j (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro k xs start out T
  have heavy := heavy_charge read S B r countIn Z
  dsimp only at heavy
  rw [packed_heavy read S B k] at heavy
  let get := (meterMatrix xs read).1
  let p := (scaleWord k Z).1
  let grid := (sourceGrid xs get S (count countIn Z).1 p.1 p.2.1 k (thresholdWord B Z 1).1).1.1.1
  have lim := parent_rate hn read S grid.1.2 (sourceValue grid.1.1.val) B r countIn Z _ z heavy
  obtain ⟨i,hi,run,space⟩ := depth_two hn read S B r countIn Z z
  have eq : sourceValue (retainExecute (List.nodup_finRange n) B k 2 S countIn Z read).1.val = out.1 :=
    (retainExecute_spec (fun i => List.mem_finRange i) (List.nodup_finRange n) B k 2 S countIn Z read).1
  refine ⟨i,hi.trans lim,?_,fun j d e => ?_⟩
  · rw [← eq]
    exact run
  · obtain ⟨le,size⟩ := space j d e
    exact ⟨le,size.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 lim) _)⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 6144 in
/-- The same table returns the labels of the original recursion at
depth two, with a bound linear in its counter for fixed n. -/
theorem depth_mix (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r countIn Z : ℕ) (z : Tape) (hk : countIn ≤ n+Z) :
    let k := rounds n
    let xs := List.finRange n
    let start := depthInput read S B r countIn Z z
    let out := Mix.execute xs B k 2 S countIn Z read
    let T := depthBound n k out.2 z.length
    ∃ i ≤ T, Stops depthTwo (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start)
      (.inr (.inr (.done (.inr (.inr (.inr .done))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthTwo j (.inl (.start (.inl (.inl (.inl (.start (.inl (.inr false))))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  have h := depth_rate hn read S B r countIn Z z
  have eq := indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B (rounds n) 2 S countIn Z read (by simpa using hk)
  simp only [(startWord_spec n r).1] at h
  rw [eq] at h
  exact h

#print axioms depth_rate
#print axioms depth_mix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
