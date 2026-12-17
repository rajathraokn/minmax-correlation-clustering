import CorrelationClustering.AstraDeviceDepthStamp

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

inductive TickMode where
  | keep | plus | minus
  deriving Fintype

def tickNext : TickMode → Bool → TickMode
  | .plus,true => .plus
  | .minus,false => .minus
  | _,_ => .keep

def tickBit : TickMode → Bool → Bool
  | .keep,b => b
  | _,b => !b

/-- Drop the last one if subtraction clears the most significant bit. -/
def tickDrop : TickMode → Bool → Bool → Bool
  | .minus,true,false => true
  | _,_,_ => false

def tickDigits : TickMode → Tape → Bool × Tape
  | .keep,[] => (false,[])
  | .plus,[] => (false,[true])
  | .minus,[] => (true,[true])
  | m,b::x =>
    let p := tickDigits (tickNext m b) x
    (p.1,if tickDrop m b (!x.isEmpty) then p.2 else tickBit m b::p.2)

theorem tick_same (x : Tape) : tickDigits .keep x = (false,x) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [tickDigits,tickNext,tickDrop,tickBit,ih]

theorem tick_succ (j : ℕ) : tickDigits .plus j.bits = (false,(j+1).bits) := by
  induction j using Nat.binaryRec'
  · simp [tickDigits]
  · rename_i b j h ih
    rw [Nat.bits_append_bit j b h,tickDigits]
    cases b
    · simp [Nat.bit,tickNext,tick_same,tickBit,tickDrop]
    · rw [show Nat.bit true j+1 = 2*(j+1) by simp [Nat.bit]; omega,Nat.bit0_bits _ (by omega)]
      simp [tickNext,tickBit,tickDrop,ih]

theorem tick_pred (j : ℕ) :
    tickDigits .minus j.bits = (decide (j = 0),(if j = 0 then 1 else j-1).bits) := by
  induction j using Nat.binaryRec'
  · simp [tickDigits]
  · rename_i b j h ih
    rw [Nat.bits_append_bit j b h,tickDigits]
    cases b
    · have hp : j ≠ 0 := by intro e; cases h e
      rw [show Nat.bit false j = 2*j by rfl]
      have hp' : 2*j ≠ 0 := by omega
      simp only [tickNext,tickDrop,tickBit,ih,if_neg hp,if_neg hp',
        show 2*j-1 = 2*(j-1)+1 by omega,Nat.bit1_bits,decide_eq_false hp,
        decide_eq_false hp']
      rfl
    · rw [show Nat.bit true j = 2*j+1 by rfl]
      by_cases hj : j = 0
      · subst j; simp [tickDigits,tickNext,tickDrop]
      · have nz : j.bits ≠ [] := by
          intro e
          have hx := UnitBox.wire_nat j
          rw [e] at hx
          exact hj hx.symm
        simp [tickNext,tick_same,tickDrop,tickBit,Nat.bit0_bits _ hj,nz]

def tickValue (j : ℕ) : TickMode → ℤ
  | .keep => j
  | .plus => (j:ℤ)+1
  | .minus => (j:ℤ)-1

theorem tick_value (m : TickMode) (j : ℕ) :
    tickDigits m j.bits = (decide (tickValue j m < 0),(tickValue j m).natAbs.bits) := by
  cases m with
  | keep => simp [tick_same,tickValue]
  | plus =>
    rw [tick_succ,tickValue,decide_eq_false (by omega : ¬ (j:ℤ)+1 < 0),
      show ((j:ℤ)+1).natAbs = j+1 by omega]
  | minus =>
    rw [tick_pred,tickValue]
    cases j with
    | zero => rfl
    | succ j => simp

#print axioms tick_same
#print axioms tick_succ
#print axioms tick_pred
#print axioms tick_value
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
