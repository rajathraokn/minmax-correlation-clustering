import CorrelationClustering.AstraDeviceChildFromStage

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem size_half (m : ℕ) (h : 0 < m) : m.size = (m/2).size+1 := by
  have e : Nat.bit (decide (m % 2 = 1)) (m/2) = m := by
    by_cases b : m % 2 = 1 <;> simp [b,Nat.bit] <;> omega
  have g : Nat.bit (decide (m % 2 = 1)) (m/2) ≠ 0 := by omega
  simpa only [e] using Nat.size_bit g

#print axioms size_half
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem width_count (U : Finset (Fin n)) (a t v : Tape) :
    Stops centreSize (.start,a,protect (packedMask U).reverse t,[],v)
      (.done,unary n ++ (false::a),protect (packedMask U).reverse t,[],v) (6*n+3) := by
  have h := centre_size (packedMask U).reverse a t [] v
  rw [List.length_reverse,show (packedMask U).length = n by simp [packedMask]] at h
  exact h

#print axioms width_count
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem width_word (n : ℕ) :
    List.replicate (n+1).size false = wordBits (n := n) none := by
  exact (default_zero (labelWidth n)).symm

#print axioms width_word
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
