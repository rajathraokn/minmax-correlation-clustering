import CorrelationClustering.AstraDevicePassSource

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def passSourceStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :=
  passSourceInput ps U (false::protect (maskRemainder U w) (scaleTape Z))
    (wordBits (n := n) none) (matrixInput read)

theorem pass_source_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :
    Stops passSource (.inl (.inl .start),passSourceStart read Z ps U w)
      (.inr .fin,counterStart read Z ps U w) (passSourceTime ps) := by
  exact pass_source ps U _ _ _

#print axioms pass_source_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem pass_source_charge (hn : 0 < n) (ps : List (GridPass n)) (K : ℕ)
    (cap : K = passBudget n * ps.length) (pos : passBudget n ≤ K) :
    passSourceTime ps+1 ≤ 9*K := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have c : 32*(n+2)^2 ≤ passBudget n := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have l := Nat.mul_le_mul_left ps.length c
  rw [Nat.mul_comm ps.length (passBudget n),← cap] at l
  have f := (census_bill ps).trans l
  have e : 6*n+14 ≤ passBudget n := by nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  obtain ⟨len,writer⟩ := pass_writer_charge hn ps K cap pos
  unfold passSourceTime relayWriterTime passRaw censusTime
  omega

#print axioms pass_source_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
