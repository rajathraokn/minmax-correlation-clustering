import CorrelationClustering.AstraDeviceStageMatrix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def matrixBundle (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (U : Finset (Fin n)) (w v : Tape) : Four Tape :=
  let rows := ds.map (childTableAt read B r L)
  let masks := ds.map (childMaskAt read B r L)
  let blocks := seriesAux (fun S => protect (siblingArgs read B r L L S).1) ds []
  let t := protect (scaleTape Z) (maskStream masks.reverse (protect (protect blocks []) []))
  startMatrix n rows (matrixInput read) (passRaw ps).reverse (protect (protect (childBuffer U w) []) []) t v

def makeMatrix := seqTable stageMatrix moveMatrix (fun _ => .start)

theorem matrix_bundle (read : Query (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (ps : List (GridPass n)) (U : Finset (Fin n)) (w v : Tape) :
    let target := lightBundle read B r Z L ds ps U w v
    ∃ i ≤ 14*n+34+4*tapeSize ((),target),
      Stops makeMatrix (.inl (.inl (.inl (.inl .start))),matrixBundle read B r Z L ds ps U w v)
        (.inr .done,target) i := by
  intro target
  let a := protect (unary n) []
  let M := matrixInput read
  let p := (passRaw ps).reverse
  let rows := ds.map (childTableAt read B r L)
  let g := siblingFeed (siblingArgs read B r L L) ds (childBuffer U w)
  let y := protect g.2.2.1 []
  let z := protect (y ++ wordBits (n := n) none) []
  let t := target.2.1
  let mid := (protect p []).reverse ++ (protect g.2.2.2 []).reverse
  have setup := stage_matrix n rows M p y t v
  dsimp only at setup
  rw [child_matrix_rows read B r L ds (childBuffer U w)] at setup
  obtain ⟨i,hi,h⟩ := setup
  have mv := move_matrix M.reverse mid a t z v
  rw [List.length_reverse] at mv
  have run := seq_stops (q := moveMatrix) (fun _ => .start) h mv
  have e : M.reverse ++ mid = (protect g.2.2.2 (protect p M)).reverse := by
    simp [mid,protect,List.reverse_append]
  have ez : z = protect (protect g.2.2.1 (wordBits (n := n) none)) [] := by
    simp [z,y,protect]
  rw [e,ez] at run
  refine ⟨_,?_,run⟩
  change _ ≤ 14*n+34+4*(a.length+t.length+
    (protect (protect g.2.2.2 (protect p M)).reverse
      (protect (protect g.2.2.1 (wordBits (n := n) none)) [])).length+v.length)
  change i ≤ 14*n+30+3*y.length+3*M.length+8*g.2.2.2.length+4*p.length at hi
  simp only [y,protect_length,List.length_reverse,List.length_nil] at hi ⊢
  omega

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
def depthMatrixFeed := seqTable makeMatrix depthRecords (fun _ => .inl .start)

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
/-- All light jobs and their parent share one input matrix. The heavy stream is separate. -/
theorem depth_matrix_feed (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let start := matrixBundle read B r Z L ds ps U w (jobRecords read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let T₀ := 4050*depthBound n k out.2 z.length+356*(z.length+passBudget n)+58+11*n+13
    let T := 14*n+35+4*(2*(z.length+passBudget n)+8*T₀)+T₀
    ∃ i ≤ T, Stops depthMatrixFeed (.inl (.inl (.inl (.inl (.inl .start)))),start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthMatrixFeed j (.inl (.inl (.inl (.inl (.inl .start)))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 2*(z.length+passBudget n)+8*T := by
  intro k xs get p u L m M grid U ps ds f codes b H Q w start out T₀ T
  obtain ⟨i,hi,h,s⟩ := depth_records hn read S B r countIn Z z hk
  obtain ⟨j,hj,t⟩ := matrix_bundle read B r Z L ds ps U w (jobRecords read Q H B r Z)
  have run := seq_stops (q := depthRecords) (fun _ => .inl .start) t h
  have charge : j ≤ 14*n+34+4*(2*(z.length+passBudget n)+8*T₀) :=
    hj.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (s 0 _ rfl).2) _)
  change i ≤ T₀ at hi
  have bound : j+1+i ≤ T := by unfold T; omega
  exact ⟨_,bound,run,sealed_space (xs.map out.1) z hn (by simp [xs]) bound run⟩

#print axioms matrix_bundle
#print axioms depth_matrix_feed
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
