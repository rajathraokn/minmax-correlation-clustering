import CorrelationClustering.AstraDeviceClassLayout

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def compactStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (w : Tape) :=
  classCompact U (classTasks ps) (false::protect (maskRemainder U w) (scaleTape Z))
    (wordBits (n := n) none) (protect (blocksFeed (passBlocks ps) [false]).reverse (matrixInput read))

theorem class_compact (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (w : Tape) :
    Stops classFan (.again,compactStart read Z ps U w) (.done,classStart read Z ps U w)
      (classFanCost (classTasks ps).length n) := by
  exact class_expand U (classTasks ps) _ _ _

#print axioms class_compact
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_reserve (m n K i T : ℕ) (hn : 0 < n) (len : m ≤ n) (cap : passBudget n ≤ K)
    (b : i+999995*((5*n+16)*K) ≤ T) :
    classFanCost m n+1+i+999994*((5*n+16)*K) ≤ T := by
  have h := class_fan_cost m n hn len
  have k : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  omega

#print axioms class_reserve
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
