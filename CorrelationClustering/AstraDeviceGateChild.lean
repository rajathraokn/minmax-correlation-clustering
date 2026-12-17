import CorrelationClustering.AstraDeviceGateRing

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def localRemain (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :=
  let j := localTick k K Z bs xs
  let cs := orderedIds k K Z bs xs
  (List.range bs.length).map fun x =>
    bs[x]?.getD false && localGate bs.length x j (128*Z) xs cs

theorem gate_grid (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    localRemain k K Z (packedMask S) (stretchRows (denseRows read)) = packedMask grid.1.2 := by
  intro get m u grid
  let xs := List.finRange n
  let j := chosenTick get S m u k
  let cs := gridCenters get S m u k
  let T := (enumerate xs S).toFinset
  let w := indexedWindow xs get T j u
  have hc : cs.toFinset = S := (order_set w.1.1 w.1.2 S).1
  have ht : T = S := enum_eq (fun i => List.mem_finRange i) _
  have g : (gridTests get S m u k).map ringFlag = packedMask grid.1.2 :=
    (grid_masks get S m u L k M).2
  have e : gridTests get S m u k = ringRows S w.1.1 w.1.2 cs := rfl
  have len : (packedMask S).length = n := by simp [packedMask]
  have hu : 128*Z = u := by simp [u,scaleWord_eq]
  obtain ⟨eq,ids⟩ := choice_score read S k K Z
  rw [← g,e,localRemain,len,eq,ids,hu,← List.map_coe_finRange,ringRows,
    List.map_map,List.map_map]
  apply List.map_congr_left
  intro i _
  have h : (packedMask S)[i.val]?.getD false = maskBit S i := by
    simp [packedMask,List.getElem?_map]
  dsimp only [Function.comp_def,ringFlag]
  rw [h,gate_ring read S i j u cs hc]
  simp only [w,ht,xs,get]

theorem gate_child (read : Query (Fin n)) (S : Finset (Fin n)) (B r L : ℕ) :
    localRemain (startWord n r).1.1 L L (packedMask S) (stretchRows (denseRows read)) =
      packedMask (childMaskAt read B r L S) := by
  exact gate_grid read S (startWord n r).1.1 L L
    (scaleWord (startWord n r).1.1 L).1.2.1 (thresholdWord B L 0).1

#print axioms gate_grid
#print axioms gate_child
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
