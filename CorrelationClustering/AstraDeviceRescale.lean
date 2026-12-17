import CorrelationClustering.AstraDeviceTimesTable
import CorrelationClustering.AstraDeviceWriteBinary
import CorrelationClustering.AstraDeviceScaleEngine

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rescale := scaleEngine timesTable .outer writeBinary .outer

def initialPC {P : Type} [Fintype P] (_ : Table P) (u : P) := u

def rescaleStart := initialPC rescale (.inl (.inl (.inl (.inl .copy))))

theorem rescale_correct (hn : 0 < n) (Z : ℕ) :
    ∃ i ≤ 100*(n+heavyZ (rounds n) Z+1), Stops rescale
      (rescaleStart,unary n,scaleTape Z,[],[])
      (.inr (.inr true),unary n,scaleTape (heavyZ (rounds n) Z),[],[]) i := by
  exact scale_engine hn Z times_run binary_run

#print axioms rescale_correct
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
