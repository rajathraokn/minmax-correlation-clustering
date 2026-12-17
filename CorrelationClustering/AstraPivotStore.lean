import CorrelationClustering.AstraSolveStore

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V}

def pivotStore (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  Bits.solveStore (keys xs r) (Bits.keyTest xs r) (dense xs r rs) (right rs)
    (height xs.length) (indices rs)

theorem pivotStore_le (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (pos neg : V → Finset V) (r B : ℕ) (hb : B ≤ xs.length) :
    let rs := rows xs pos neg B r
    pivotStore xs r rs ≤ 5 * (pivotCost xs r rs * Bits.fee ((xs.length+524288)^(720*r+3600))) := by
  have h := budget_width all nd pos neg r B hb
  exact Bits.solveStore_le (keys_all xs r) (Bits.keyTest_spec all r)
    _ _ _ _ _ (fun s => (h s).1) (fun s => (h s).2) (fun i => solverBits_power xs pos neg r B i)

def allPivotStore (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  ∑ B ∈ Finset.range (xs.length+1), pivotStore xs r (rows xs pos neg B r)

theorem allPivotStore_le (all : ∀ i, i ∈ xs) (nd : xs.Nodup)
    (pos neg : V → Finset V) (r : ℕ) :
    allPivotStore xs pos neg r ≤ (xs.length+524288)^(2200*r+10973) := by
  have sum := Finset.sum_le_sum (s := Finset.range (xs.length+1))
    (fun B h => pivotStore_le all nd pos neg r B (Nat.le_of_lt_succ (Finset.mem_range.mp h)))
  rw [← Finset.mul_sum,← Finset.sum_mul] at sum
  have total := Rate.times (Rate.small (show 5 ≤ xs.length+524288 by omega))
    (pivot_arithmetic xs pos neg r)
  exact sum.trans (total.trans (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms pivotStore_le
#print axioms allPivotStore_le
end CorrelationClustering.Astra.Exec
