import CorrelationClustering.AstraDeviceChoiceWord

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def localRaw (k K Z : ℕ) (bs : Tape) (xs : List ℚ) :=
  let q := (localTick k K Z bs xs : ℚ)/(128*Z : ℕ)
  let cs := orderedIds k K Z bs xs
  ((List.range bs.length).map fun i => choiceWord bs.length (localChoice bs.length i q xs cs)).flatten

theorem choice_raw (read : Query (Fin n)) (S : Finset (Fin n)) (k K Z L M : ℕ) :
    let get := (meterMatrix (List.finRange n) read).1
    let m := (count K Z).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    localRaw k K Z (packedMask S) (stretchRows (denseRows read)) = rawTable grid.1.1.val := by
  intro get m u grid
  have len : (packedMask S).length = n := by simp [packedMask]
  obtain ⟨e,g⟩ := choice_score read S k K Z
  have hu : 128*Z = u := by simp [u,scaleWord_eq]
  simp only [localRaw,len,e,g,hu,← List.map_coe_finRange,List.map_map,Function.comp_def,
    choice_first,choice_word]
  simp only [grid,sourceGrid,sourcePartition,sourceLabels,rawTable,sourceTab,List.map_map,Function.comp_def]
  rfl

theorem choice_child (read : Query (Fin n)) (S : Finset (Fin n)) (B r L : ℕ) :
    localRaw (startWord n r).1.1 L L (packedMask S) (stretchRows (denseRows read)) =
      childTableAt read B r L S := by
  exact choice_raw read S (startWord n r).1.1 L L
    (scaleWord (startWord n r).1.1 L).1.2.1 (thresholdWord B L 0).1

#print axioms choice_raw
#print axioms choice_child
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
