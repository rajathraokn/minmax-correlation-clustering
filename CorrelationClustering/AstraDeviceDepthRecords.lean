import CorrelationClustering.AstraDeviceZeroWidth

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def jobRecords (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :=
  let xs := List.finRange n
  let get := (meterMatrix xs read).1
  let l := (enumerate xs Q).toFinset.card
  let src := (Mix.prepare xs read (fun a b => (get a b).1) (tapeTree xs get Q).1 l).1
  let scale := (scaleWord (startWord n r).1.1 Z).1.2.2
  if 1 < Q.card then protect (heavyInput src H B r l scale).2.2.2 [] else []

theorem recover_body (read : Query (Fin n)) (Q H : Finset (Fin n)) (B r Z : ℕ) :
    extendJob (wordBits (n := n) none) (jobRecords read Q H B r Z) =
      scaledBody read Q H B r Z := by
  have pair (x y : Tape) : extendJob x (protect y []) = protect x.reverse (protect y []) := by
    cases y <;> rfl
  unfold jobRecords scaledBody
  dsimp only
  split
  · rw [pair]; rfl
  · rfl

theorem zero_width_bundle (read : Query (Fin n)) (Q H U : Finset (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (ps : List (GridPass n)) (w : Tape) :
    let build := lightBundle read B r Z L ds ps U w
    ∃ i ≤ 11*n+12, Stops zeroWidth (.start,build (jobRecords read Q H B r Z))
      (.done,build (scaledBody read Q H B r Z)) i := by
  intro build
  rw [← recover_body]
  exact zero_width_run n [] (build []).2.1 (build []).2.2.1 _

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
def depthRecords := seqTable zeroWidth depthFed (fun _ => .inl (.inl (.inl (.inl (.inl false)))))

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
/-- The heavy tape contains just a framed record and matrix stream, or is empty. -/
theorem depth_records (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let w := layerSuffix S U (sourceValue grid.1.1.val) z
    let start := lightBundle read B r Z L ds ps U w (jobRecords read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let T := 4050*depthBound n k out.2 z.length+356*(z.length+passBudget n)+58+11*n+13
    ∃ i ≤ T, Stops depthRecords (.inl .start,start)
      (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done)))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthRecords j (.inl .start,start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro k xs get p u L m M grid U ps ds f codes b H Q w start out T
  obtain ⟨i,hi,h,_⟩ := depth_fed hn read S B r countIn Z z hk
  obtain ⟨j,hj,t⟩ := zero_width_bundle read Q H U B r Z L ds ps w
  have run := seq_stops (q := depthFed) (fun _ => .inl (.inl (.inl (.inl (.inl false))))) t h
  change i ≤ 4050*depthBound n k out.2 z.length+356*(z.length+passBudget n)+58 at hi
  have bound : j+1+i ≤ T := by unfold T; omega
  exact ⟨_,bound,run,sealed_space (xs.map out.1) z hn (by simp [xs]) bound run⟩

#print axioms recover_body
#print axioms zero_width_bundle
#print axioms depth_records
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
