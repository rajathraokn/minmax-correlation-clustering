import CorrelationClustering.AstraDeviceNodeExit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

structure NodeTask where
  k : ℕ
  K : ℕ
  Z : ℕ
  bs : Tape
  qs : List ℚ
  t : Tape
  v : Tape
  y : Tape
  D : ℕ

def nodeWord (a : NodeTask) :=
  bundleWord a.t a.v (controllerWord a.k a.K a.Z a.bs (stretchRows a.qs))

def nodeCap (a : NodeTask) :=
  bundleCap a.t a.v (denseCap a.k a.K a.Z a.bs.length a.qs)

def nodeValid {Q : Type} [Fintype Q] (p : Table Q) (q : Q) (a : NodeTask) :=
  nodeCap a ≤ 87734246*a.D ∧ BundleExit p q (nodeWord a) a.y (93217639*a.D)

def nodePrice (P : Polynomial ℕ) (a : NodeTask) :=
  93217639*a.D + P.eval (87734246*a.D)

def nodeTask (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ) : NodeTask :=
  let k := (startWord n r).1.1
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let p := (scaleWord k Z).1
  let u := p.1
  let L := p.2.1
  let m := (count K Z).1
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
  let t := suffixRest read B r Z L ds
  let v := protect (passRaw ps).reverse (jobRecords read Q H B r Z)
  let out := Mix.execute xs B k 2 S K Z read
  let D := depthBound n k out.2 0
  let bs := packedMask S
  let qs := denseRows read
  ⟨k,K,Z,bs,qs,t,v,protect (writtenIds (xs.map out.1) []) [],D⟩

theorem node_task (read : Query (Fin n)) (S : Finset (Fin n)) (B r K Z : ℕ)
    (hk : K ≤ n+Z) :
    let k := (startWord n r).1.1
    let E := (indexedExecute (List.finRange n) B k 2 S K Z read).2
    133651*(nodeTask read S B r K Z).D = 133651*depthBound n k E 0 := by
  intro k E
  unfold E
  rw [indexedExecute_eq (fun i => List.mem_finRange i) (List.nodup_finRange n)
    B k 2 S K Z read (by simpa using hk)]
  rfl

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem node_valid (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r K Z : ℕ) (hk : K ≤ n+Z) :
    nodeValid depthBundle (.inl (.inl .first)) (nodeTask read S B r K Z) := by
  let k := (startWord n r).1.1
  let xs := List.finRange n
  let out := Mix.execute xs B k 2 S K Z read
  let D := depthBound n k out.2 0
  have pos : 1 ≤ D := by unfold D depthBound; dsimp only; omega
  have size : 2*passBudget n ≤ D := by
    have g := (suffix_rate read S B r K Z 0 hk).2
    simpa only [zero_add] using g
  have a := node_exit hn read S k K Z B D hk
    (nodeTask read S B r K Z).t (nodeTask read S B r K Z).v
    (xs.map out.1) (by simp [xs]) pos size (depth_covers ..)
  apply a
  obtain ⟨i,hi,c,_⟩ := depth_reply hn read S B r K Z [] hk
  have b : treeSlice xs B k 2 S K Z read + suffixFee n ([] : Tape).length = 133651*D :=
    slice_time read S B k K Z 0 hk
  change i ≤ treeSlice xs B k 2 S K Z read + suffixFee n ([] : Tape).length +
    passBudget n + 11*out.2 at hi
  rw [b] at hi
  exact ⟨i,hi,_,c⟩

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
theorem node_tm (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
    (B r K Z : ℕ) (hk : K ≤ n+Z) :
    let a := nodeTask read S B r K Z
    let tm := tmTable depthBundle (.inl (.inl .first))
    nodeCap a ≤ 87734246*a.D ∧
      Nonempty (Turing.TM2OutputsInTime tm (nodeWord a) (some a.y) (93217639*a.D)) := by
  have g := node_valid hn read S B r K Z hk
  exact ⟨g.1,bundle_output g.2⟩

#print axioms node_task
#print axioms node_valid
#print axioms node_tm
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
