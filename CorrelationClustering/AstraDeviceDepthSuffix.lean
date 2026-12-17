import CorrelationClustering.AstraDeviceSuffixSource
import CorrelationClustering.AstraDeviceBoard
import CorrelationClustering.AstraDeviceSuffixRate
import CorrelationClustering.AstraDeviceRunSlice
import CorrelationClustering.AstraDeviceNestWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def suffixRest (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n))) : Tape :=
  let rows := ds.map (childTableAt read B r L)
  let masks := ds.map (childMaskAt read B r L)
  let blocks := seriesAux (fun S => protect (siblingArgs read B r L L S).1) ds []
  let t := protect (scaleTape Z) (maskStream masks.reverse (protect (protect blocks []) []))
  protect (matrixInput read) (rawFeed rows.reverse t)

def flatBundle (read : Query (Fin n)) (B r Z L : ℕ) (ds : List (Finset (Fin n)))
    (ps : List (GridPass n)) (S U : Finset (Fin n)) (x z v : Tape) :=
  suffixInput S U x (suffixRest read B r Z L ds) z (protect (passRaw ps).reverse v)

def makeSuffix := seqTable suffixSource (seqTable board nestWord (fun _ => .start))
  (fun _ => .inl .start)

theorem flat_bundle (hn : 0 < n) (read : Query (Fin n)) (B r Z L : ℕ)
    (ds : List (Finset (Fin n))) (ps : List (GridPass n)) (S U : Finset (Fin n))
    (p : Fin n → Option (Fin n)) (z v : Tape) :
    let start := flatBundle read B r Z L ds ps S U (rawLabels p) z v
    let out := matrixBundle read B r Z L ds ps U (layerSuffix S U p z) v
    ∃ i, i+1 ≤ 2*passBudget n+24*z.length ∧
      Stops makeSuffix (.inl (.inl (.inl (.inl (.inl .start)))),start)
        (.inr (.inr .done),out) i := by
  intro start out
  let t := suffixRest read B r Z L ds
  let d := protect (passRaw ps).reverse v
  let w := layerSuffix S U p z
  obtain ⟨i,hi,h⟩ := suffix_source hn S U p t z d
  have g := board_run U w t d
  have r := nest_word (childBuffer U w) (protect (unary n) []) t [] d
  have tail := seq_stops (q := nestWord) (fun _ => .start) g r
  have run := seq_stops (q := seqTable board nestWord (fun _ => .start))
    (fun _ => .inl .start) h tail
  have le := suffix_charge hn S U p z
  refine ⟨_,?_,run⟩
  dsimp only at le
  unfold w at *
  omega

attribute [local instance] recordFinite

set_option synthInstance.maxSize 24576 in
def depthSuffix := seqTable makeSuffix depthMatrixFeed
  (fun _ => .inl (.inl (.inl (.inl (.inl .start)))))

set_option synthInstance.maxSize 24576 in
set_option maxHeartbeats 9000000 in
/-- The parent count and layer suffix are built from the two masks, flat row labels and raw tail. -/
theorem depth_suffix (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n))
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
    let start := flatBundle read B r Z L ds ps S U (rawTable grid.1.1.val) z (jobRecords read Q H B r Z)
    let out := Mix.execute xs B k 2 S countIn Z read
    let D := depthBound n k out.2 z.length
    let T := treeSlice xs B k 2 S countIn Z read + suffixFee n z.length
    ∃ i ≤ T, Stops depthSuffix (.inl (.inl (.inl (.inl (.inl (.inl .start))))),start)
      (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.done (.inr (.inr (.inr .done)))))))))),
        sealTapes ([],z,[],writtenIds (xs.map out.1) []) []) i ∧
      ∀ j d, drive depthSuffix j (.inl (.inl (.inl (.inl (.inl (.inl .start))))),start) = some d →
        j ≤ i ∧ tapeSize d ≤ 1069209*D := by
  intro k xs get p u L m M grid U ps ds f codes b H Q start out D T
  obtain ⟨i,hi,h,_⟩ := depth_matrix_feed hn read S B r countIn Z z hk
  obtain ⟨j,hj,t⟩ := flat_bundle hn read B r Z L ds ps S U (sourceValue grid.1.1.val) z
    (jobRecords read Q H B r Z)
  have run := seq_stops (q := depthMatrixFeed)
    (fun _ => .inl (.inl (.inl (.inl (.inl .start))))) t h
  have e : rawTable grid.1.1.val = rawLabels (sourceValue grid.1.1.val) :=
    raw_grid get S m u L k M
  unfold start
  rw [e]
  let T₀ := 4050*D+356*(z.length+passBudget n)+58+11*n+13
  let T₁ := 14*n+35+4*(2*(z.length+passBudget n)+8*T₀)+T₀
  have time : T = 133651*D := slice_time read S B k countIn Z z.length hk
  have le : 2*passBudget n+24*z.length+T₁ ≤ 133651*D ∧ 2*(z.length+passBudget n) ≤ D :=
    suffix_rate read S B r countIn Z z.length hk
  change i ≤ T₁ at hi
  have bound : j+1+i ≤ T := by omega
  refine ⟨_,bound,run,?_⟩
  intro l d hd
  obtain ⟨hl,hs⟩ := sealed_space (xs.map out.1) z hn (by simp [xs]) bound run l d hd
  exact ⟨hl,hs.trans (by omega)⟩

#print axioms flat_bundle
#print axioms depth_suffix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
