import CorrelationClustering.AstraDeviceCountPair

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem count_rate (n Z : ℕ) : countWork n Z+1 ≤ 7*n+388*Z+50 := by
  have cost (w x : ℕ) : digitTime w x ≤ 3*(x+w) := by
    induction w generalizing x with
    | zero => simp [digitTime]
    | succ w ih =>
      rw [digitTime]
      have := ih (x/2)
      omega
  have h := cost (Z.size+7) (128*Z)
  have f := cost n.size n
  have l : Z.size ≤ Z := Nat.size_le.mpr Nat.lt_two_pow_self
  have u : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold countWork countTicks
  omega

theorem count_charge (read : Query (Fin n)) (m k Z : ℕ) :
    countWork n Z+1 ≤ radixSize read m k Z ^ 6 := by
  let H := radixSize read m k Z
  have hn : 16*((List.finRange n).length+1) ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  rw [List.length_finRange] at hn
  have hz : 524288*(k+1)*(Z+1) ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have low : 524288*(Z+1) ≤ H :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))).trans hz
  have e : H ≤ H^6 := Nat.le_self_pow (by decide) _
  apply (count_rate n Z).trans
  exact le_trans (by omega : 7*n+388*Z+50 ≤ H) e

#print axioms count_rate
#print axioms count_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
