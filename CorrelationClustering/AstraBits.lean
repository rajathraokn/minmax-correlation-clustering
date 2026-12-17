import CorrelationClustering.AstraInteger

namespace CorrelationClustering.Astra.Exec.Bits

/-- Natural numbers represent binary strings. A step reads two low bits
and one carry bit, emits a bit and passes the new carry to the tail.
The counter measures bit positions visited, not machine instructions. -/
def adc : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, c => (c,0)
  | k+1, x, y, c =>
    let d := x%2 + y%2 + c
    let z := adc k (x/2) (y/2) (d/2)
    (2*z.1 + d%2, z.2+1)

theorem adc_spec (k x y c : ℕ) (hx : x < 2^k) (hy : y < 2^k) (hc : c ≤ 1) :
    adc k x y c = (x+y+c,k) := by
  induction k generalizing x y c with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [adc,show x = 0 by omega,show y = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx hy
    simp only [adc,ih (x/2) (y/2) ((x%2+y%2+c)/2) (by omega) (by omega) (by omega)]
    congr 1
    omega

/-- Unsigned multiplication by shifts and conditional additions.
A row reads one multiplier bit and uses one full pass over the result. -/
def mul (b y : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, x =>
    let v := mul b y k (x/2)
    let w := adc (k+1+b) (2*v.1) (if x%2 = 0 then 0 else y) 0
    (w.1,v.2+w.2+1)

theorem mul_spec (b y : ℕ) (hy : y < 2^b) (k x : ℕ) (hx : x < 2^k) :
    (mul b y k x).1 = x*y ∧ (mul b y k x).2 ≤ k*(k+b+1) := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [mul,show x = 0 by omega]
  | succ k ih =>
    have half : x/2 < 2^k := by rw [pow_succ] at hx; omega
    obtain ⟨eq,le⟩ := ih (x/2) half
    have big : 2*(x/2*y) < 2^(k+1+b) := by
      rw [pow_add,pow_succ,mul_comm (2^k),mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_le half hy.le
        (by positivity)) (by decide)
    have low : (if x%2 = 0 then 0 else y) < 2^(k+1+b) := by
      split
      · positivity
      exact hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp only [mul,eq,adc_spec _ _ _ 0 big low (by decide),add_zero]
    constructor
    · rw [← mul_assoc]
      split
      · rw [add_zero,show 2*(x/2) = x by omega]
      · rw [← Nat.succ_mul,Nat.succ_eq_add_one,show 2*(x/2)+1 = x by omega]
    · nlinarith

/-- Compare low bits first. The more significant suffix determines the order
unless the suffixes agree, in which case the low bit decides. -/
def compareLE : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, c => decide (c = 0)
  | k+1, x, y, c =>
    compareLE k (x/2) (y/2) (if x%2+c ≤ y%2 then 0 else 1)

theorem compare_spec (k x y c : ℕ) (hx : x < 2^k) (hy : y < 2^k) (hc : c ≤ 1) :
    compareLE k x y c = decide (x+c ≤ y) := by
  induction k generalizing x y c with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [compareLE,show x = 0 by omega,show y = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hx hy
    rw [compareLE,ih _ _ _ (by omega) (by omega) (by split <;> decide)]
    split <;> apply decide_eq_decide.mpr <;> omega

#print axioms adc_spec
#print axioms mul_spec
#print axioms compare_spec
end CorrelationClustering.Astra.Exec.Bits
