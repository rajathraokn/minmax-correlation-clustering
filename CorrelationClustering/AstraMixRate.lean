import CorrelationClustering.AstraMixCell
import CorrelationClustering.AstraMixEdges

namespace CorrelationClustering.Astra.Exec.Mix
open Rate

def allowance (n r i : ℕ) := (6*n+2)^i * unitCost (mixBits n r)

theorem one_le (n r : ℕ) : 1 ≤ allowance n r 0 := by
  simp only [allowance,pow_zero,one_mul,unitCost,Bits.scalarFee]
  exact Nat.succ_le_of_lt (by positivity)

theorem grow (n r i : ℕ) : allowance n r i ≤ allowance n r (i+1) :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem query_step {n m : ℕ} (r i : ℕ) (hn : 0 < n) (le : m ≤ n) :
    let A := allowance n r i
    A+m*(A+3*unitCost (mixBits n r))+2*unitCost (mixBits n r) ≤ allowance n r (i+1) := by
  intro A
  have t : unitCost (mixBits n r) ≤ A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  change _ ≤ (6*n+2)^(i+1)*unitCost (mixBits n r)
  rw [pow_succ',Nat.mul_assoc]
  change _ ≤ (6*n+2)*A
  have a := Nat.mul_le_mul le (Nat.add_le_add (le_refl A) (Nat.mul_le_mul_left 3 t))
  nlinarith [Nat.mul_le_mul_right A hn]

theorem matrix_power (n r : ℕ) :
    n^2 * allowance n r r + listCap n ≤ thresholdCap n r := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have u : n ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have b : mixBits n r ≤ M^(7*r+18) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (numbers_power n r)
  have fee := times (small (show 512 ≤ M by unfold M; omega)) (raise (plus two (plus two b one) one) 3)
  have t := raise (plus two (times (small (show 6 ≤ M by unfold M; omega)) u) (small two)) r
  rw [show max (1+1 : ℕ) 1 + 1 = 3 by decide] at t
  have mat := times (raise u 2) (times t fee)
  have scan := times (times u u) (plus two (plus two one u) u)
  exact (plus two mat scan).trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms matrix_power
end CorrelationClustering.Astra.Exec.Mix
