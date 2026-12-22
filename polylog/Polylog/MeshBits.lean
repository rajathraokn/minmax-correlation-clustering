import Polylog.Tuned
import Polylog.Measure

/-! The bit size and the numerical value of the common resolution.
The latter matters because the tangent list is explicit. -/
namespace Polylog.Work.Scale
open Motion
variable {A : Scale}

theorem Valid.mesh_power (h : A.Valid) : A.meshSize ≤ (2^A.L)^(A.ν+157) := by
  let W := 2^A.L
  have two : 2 ≤ W := Nat.pow_le_pow_right (by decide : 0 < 2) h.hl
  have high : A.H ≤ W := Nat.pow_le_pow_right (by decide) (pad_log A)
  have unitsBound := (h.large high).2.1
  have more : A.bound+1 ≤ W*W^4 := by
    have low : 1 ≤ W^4 := one_le_pow₀ (by omega)
    rw [show A.bound = W^4 by unfold bound W; ring]
    have := Nat.mul_le_mul_right (W^4) two
    omega
  calc
    _ ≤ W*W^(A.ν+150) * (W * (W*W^4)) :=
      Nat.mul_le_mul (Nat.mul_le_mul two unitsBound) (Nat.mul_le_mul_left W more)
    _ = W^(A.ν+157) := by rw [show A.ν+157 = A.ν+150+7 by omega,pow_add W (A.ν+150)]; ring

theorem Valid.mesh_digits (h : A.Valid) : A.meshSize ≤ 2^(A.L*(A.ν+157)) := by
  rw [pow_mul]
  exact h.mesh_power

theorem mesh_polynomial {n b : ℕ} (hn : 0 < n) (hb : 0 < b) :
    (chooseScale n b).meshSize ≤ (4*n)^(2^b+157) := by
  let A := chooseScale n b
  have h : A.Valid := choose_valid hn hb
  have last : 2^(A.L-1) < 2*n := Nat.pow_pred_clog_lt_self 2 (by omega)
  apply h.mesh_power.trans
  apply Nat.pow_le_pow_left
  rw [show 2^A.L = 2*2^(A.L-1) by rw [← pow_succ',Nat.sub_add_cancel h.hl]]
  omega

end Polylog.Work.Scale
