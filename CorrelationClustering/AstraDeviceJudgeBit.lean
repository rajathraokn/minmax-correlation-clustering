import CorrelationClustering.AstraDeviceDepthTrial

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def judgePick (p x y : Bool) := if x = y then p else y

def judgeResult (p : Bool) (x y : ℕ) := decide (x < y ∨ x = y ∧ p)

theorem judge_bit (p x y : Bool) (a b : ℕ) :
    judgeResult p (x.toNat+2*a) (y.toNat+2*b) =
      judgeResult (judgePick p x y) a b := by
  unfold judgeResult
  apply decide_eq_decide.mpr
  cases p <;> cases x <;> cases y <;> simp [judgePick] <;> omega

theorem judge_left (p x : Bool) (a : ℕ) :
    judgeResult p (x.toNat+2*a) 0 = judgeResult (judgePick p x false) a 0 := by
  exact judge_bit p x false a 0

theorem judge_right (p y : Bool) (b : ℕ) :
    judgeResult p 0 (y.toNat+2*b) = judgeResult (judgePick p false y) 0 b := by
  exact judge_bit p false y 0 b

theorem judge_equal (a b : ℕ) : judgeResult true a b = decide (a ≤ b) := by
  simp [judgeResult,le_iff_lt_or_eq]

#print axioms judge_bit
#print axioms judge_left
#print axioms judge_right
#print axioms judge_equal
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
