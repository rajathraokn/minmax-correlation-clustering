import CorrelationClustering.AstraDeviceCentreLoop

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centreStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (w : Tape) :=
  centreInput ps U (false::protect (maskRemainder U w) (scaleTape Z))
    (wordBits (n := n) none) (protect (blocksFeed (passBlocks ps) [false]).reverse (matrixInput read))

theorem centre_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (w : Tape) :
    ∃ i ≤ centreCharge n ps.length, Stops centrePrepare
      (.inl (.inr false),centreStart read Z ps U w)
      (.inr .done,compactStart read Z ps U w) i := by
  exact centre_prepare ps U _ _ _

#print axioms centre_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
