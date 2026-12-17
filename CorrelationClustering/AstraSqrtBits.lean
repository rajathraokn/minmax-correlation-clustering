import CorrelationClustering.AstraMeasuredRun

namespace CorrelationClustering.Astra.Exec.Bits

/-- After removing two low bits of x the answer loses one low bit.
Try appending one by a binary square and compare. -/
def rootBits : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | k+1, x =>
    let z := rootBits k (x/4)
    let w := k+1
    let y := 2*z.1+1
    let q := mul w y w y
    (if compareLE (w+w) q.1 x 0 then y else 2*z.1,z.2+(q.2+(w+w)+4))

def rootStep (w : ℕ) := w*(w+w+1)+(w+w)+4

theorem sqrt_step (x : ℕ) :
    let q := (x/4).sqrt
    (if (2*q+1)*(2*q+1) ≤ x then 2*q+1 else 2*q) = x.sqrt := by
  intro q
  have h : q*q ≤ x/4 := Nat.sqrt_le _
  have j : x/4 < (q+1)*(q+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have lower : 2*q ≤ x.sqrt := by
    apply Nat.le_sqrt.mpr
    rw [show 2*q*(2*q) = 4*(q*q) by ring]
    omega
  have upper : x.sqrt < 2*q+2 := by
    apply Nat.sqrt_lt.mpr
    rw [show (2*q+2)*(2*q+2) = 4*((q+1)*(q+1)) by ring]
    omega
  split
  next yes => have := Nat.le_sqrt.mpr yes; omega
  next no => have := Nat.sqrt_lt.mpr (lt_of_not_ge no); omega

theorem rootBits_spec (k x : ℕ) (h : x < 2^k) :
    (rootBits k x).1 = x.sqrt ∧ (rootBits k x).2 ≤ k*rootStep k := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at h
    simp [rootBits,show x = 0 by omega]
  | succ k ih =>
    have small : x/4 < 2^k := by rw [pow_succ] at h; omega
    obtain ⟨eq,le⟩ := ih _ small
    have low := (Nat.sqrt_le_self _).trans_lt small
    have y : 2*(x/4).sqrt+1 < 2^(k+1) := by rw [pow_succ]; omega
    obtain ⟨q,c⟩ := mul_spec _ _ y _ _ y
    have sq := Nat.mul_lt_mul'' y y
    rw [← pow_add] at sq
    have fit := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ (k+1)))
    have grow : rootStep k ≤ rootStep (k+1) := by unfold rootStep; gcongr <;> omega
    simp only [rootBits,eq,q,compare_spec _ _ _ 0 sq fit (by decide),add_zero,decide_eq_true_eq]
    refine ⟨sqrt_step x,?_⟩
    rw [Nat.succ_mul k]
    exact Nat.add_le_add (le.trans (Nat.mul_le_mul_left _ grow))
      (Nat.add_le_add_right (Nat.add_le_add_right c _) _)

def thresholdCode (B Z s : ℕ) := Code.power (.lit B) 2 * Code.power (.lit Z) s

def thresholdWord (B Z s : ℕ) :=
  let v := (thresholdCode B Z s).run
  let t := rootBits v.1.size v.1
  (t.1,v.2+v.1.size+t.2)

theorem thresholdWord_eq (B Z s : ℕ) : (thresholdWord B Z s).1 = threshold B Z s := by
  have step (x : ℕ) := (rootBits_spec x.size x (Nat.size_le.mp le_rfl)).1
  simp [thresholdWord,step,Code.run_val,thresholdCode,threshold]

#print axioms sqrt_step
#print axioms rootBits_spec
#print axioms thresholdWord_eq
end CorrelationClustering.Astra.Exec.Bits
