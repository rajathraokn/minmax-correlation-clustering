import CorrelationClustering.AstraDeviceMaskTwinRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sizedMaskStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) : Four Tape :=
  (protect (passRaw ps).reverse [],protect (packedMask U).reverse (protect w (scaleTape Z)),
    wordBits (n := n) none,matrixInput read)

theorem mask_twin_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :
    Stops maskTwin (.start,sizedMaskStart read Z ps U w)
      (.halt,stagePassStart read Z ps U w) (14*n+12) := by
  have h := mask_twin_run (packedMask U) w (scaleTape Z) (protect (passRaw ps).reverse [])
    (wordBits (n := n) none) (matrixInput read)
  rw [show (packedMask U).length = n by simp [packedMask]] at h
  exact h

#print axioms mask_twin_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem mask_twin_charge (hn : 0 < n) :
    14*n+12+1 + (6*n+3+1+12*(n+2)+1) ≤ passBudget n := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]

#print axioms mask_twin_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
