import Polylog.BeamModel

namespace Polylog.Exact.UnitBox
open OAI.MetricKMedianRecovery.Ellipsoid

def heightBits (m n e : ℕ) := m + (n+1) + e + 2
def precisionBits (m n h : ℕ) :=
  1 + Gram.detBits (m+2*n+2*(n+1)) (n+1) h + h + 1
def rounds (q : Question) :=
  let n := q.cols+2
  let H := dataHeight (padMatrix q.coeff) q.rhs 1
  iterationBudget n (precisionLog q.rows n H) (radiusLog n 1)
def roundsCap (m k e : ℕ) :=
  let n := k+2
  iterationBudget n (precisionBits m n (heightBits m n e)) (n+1+1)

theorem padded_height {q : Question} {e : ℕ} (ht : Small q e) :
    dataHeight (padMatrix q.coeff) q.rhs 1 ≤ 2^heightBits q.rows (q.cols+2) e := by
  let m := q.rows
  let n := q.cols+2
  let A := padMatrix q.coeff
  have hp (i j) : (A i j).natAbs ≤ 2^e := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simpa only [A,padMatrix,Fin.append_left] using ht.1 i k
    · simp [A,padMatrix]
  have sum : (∑ i, ((q.rhs i).natAbs + ∑ j, (A i j).natAbs)) ≤ m*((n+1)*2^e) := by
    calc
      _ ≤ ∑ _i : Fin q.rows, (2^e + ∑ _j : Fin n, 2^e) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add (ht.2 i) (Finset.sum_le_sum fun j _ => hp i j)
      _ = _ := by simp [m,add_mul,add_comm]
  have mono : m*((n+1)*2^e) ≤ 2^(m+(n+1)+e) := by
    rw [pow_add,pow_add,mul_assoc]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
  have bound := sum.trans mono
  have pos : 0 < 2^(m+(n+1)+e) := by positivity
  change 1+1+(∑ i, ((q.rhs i).natAbs + ∑ j, (A i j).natAbs)) ≤ 2^(m+(n+1)+e+2)
  rw [pow_add _ _ 2]
  omega

theorem log_bits {x h : ℕ} (le : x ≤ 2^h) : x.log2 ≤ h := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_mono_right le).trans_eq (Nat.log_pow (by decide : 1 < 2) _)

theorem precision_cap (m n : ℕ) {H h : ℕ} (le : H ≤ 2^h) :
    precisionLog m n H ≤ precisionBits m n h := by
  have cap := Gram.limit_le (m+2*n+2*(n+1)) (n+1) h le
  apply Nat.succ_le_succ
  apply log_bits
  rw [pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 cap) le

theorem radius_cap (n : ℕ) : radiusLog n 1 ≤ n+1+1 := by
  apply Nat.succ_le_succ
  apply log_bits
  rw [pow_succ]
  exact Nat.mul_le_mul_right 2 Nat.lt_two_pow_self.le

theorem rounds_bound {q : Question} {e : ℕ} (ht : Small q e) :
    rounds q ≤ roundsCap q.rows q.cols e := by
  have p := precision_cap q.rows (q.cols+2) (padded_height ht)
  have r := radius_cap (q.cols+2)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add p r)) _) _)

theorem grid_bound {q : Question} {e : ℕ} (ht : Small q e) :
    gridDenominator (q.cols+2) (rounds q) ≤
      2^(4+3*(q.cols+2)+2*(roundsCap q.rows q.cols e+1)) := by
  apply (gridDenominator_size _ _).trans
  apply Nat.pow_le_pow_right (by decide)
  have := rounds_bound ht
  omega

end Polylog.Exact.UnitBox
