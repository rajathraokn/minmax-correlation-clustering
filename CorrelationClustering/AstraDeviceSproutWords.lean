import CorrelationClustering.AstraDevicePeripheryActual

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem sprout_clip (bs : Tape) (L M : ℕ) (xs : List ℚ) :
    peripheryMask bs L (min M bs.length) xs = peripheryMask bs L M xs := by
  unfold peripheryMask
  apply List.map_congr_left
  intro i _
  have h : (peripheryRow bs.length i L (flagPoints bs) xs).length ≤ bs.length := by
    apply le_trans (List.length_filter_le _ _)
    exact (List.length_filter_le _ _).trans (List.length_range).le
  simp [le_min_iff,h]

theorem sprout_bound (bs : Tape) (k K Z L M : ℕ) (xs : List ℚ) :
    peripheryTape k K Z L (min M bs.length) bs xs = peripheryTape k K Z L M bs xs := by
  have h : (localRemain k K Z bs xs).length = bs.length := by simp [localRemain]
  have e := sprout_clip (localRemain k K Z bs xs) (256*(128*Z)) M xs
  rw [h] at e
  simp only [peripheryTape,e]

theorem sprout_words (read : Query (Fin n)) (ds : List (Finset (Fin n))) (B r L : ℕ) :
    peripheryWords (startWord n r).1.1 L (min B n) (stretchRows (denseRows read)) (ds.map packedMask) =
      siblingWords read B r L ds := by
  rw [← periphery_words]
  simp only [peripheryWords,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro S _
  have e := sprout_bound (packedMask S) (startWord n r).1.1 L L
    (lightZ (startWord n r).1.1 L) B (stretchRows (denseRows read))
  rw [show (packedMask S).length = n by simp [packedMask]] at e
  rw [e]

#print axioms sprout_clip
#print axioms sprout_bound
#print axioms sprout_words
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
