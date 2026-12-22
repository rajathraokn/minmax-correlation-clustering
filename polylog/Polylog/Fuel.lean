import Polylog.Journal

/-! A polynomial number of whole sweeps, assuming the local insertion
and fresh-failure rules. This does not price the work within a sweep. -/
namespace Polylog.Work.Scale
open Frame
variable {A : Scale}

def exponent (A : Scale) := 28*(A.ν+150)+5

theorem root_bound (A : Scale) : A.rootSize ≤ 2^(2*A.L) := by
  simp only [rootSize,Frame.D,Frame.first,Frame.k,Frame.M,Nat.add_sub_cancel_left]
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

theorem Valid.fuel_pow (p : A.Valid) : A.fuel ≤ (2^(2*A.L))^A.exponent := by
  let W := 2^(2*A.L)
  have hl := p.hl
  have two : 2 ≤ W := by
    have : 2*A.L < 2^(2*A.L) := Nat.lt_two_pow_self
    unfold W
    omega
  have high : A.H ≤ W := p.pad.2.trans (show 2*A.L < W from Nat.lt_two_pow_self).le
  have hroot := root_bound A
  have tag : A.tags = W^((A.ν+150)*8) := by rw [pow_mul W (A.ν+150) 8]; rfl
  let e := A.cost + 2 + 1 + (A.ν+150)*8
  have ep : A.exponent = e+2 := by unfold exponent e cost; omega
  have bigger : 2*W^e + 1 ≤ W^(e+2) := by
    rw [pow_add W e 2]
    have q : 4 ≤ W^2 := Nat.pow_le_pow_left two 2
    have g := Nat.mul_le_mul_left (W^e) q
    have nz : 0 < W^e := Nat.pow_pos (by omega : 0 < W)
    omega
  rw [ep]
  apply le_trans _ bigger
  apply Nat.add_le_add_right
  unfold limit
  rw [tag]
  have est := Nat.mul_le_mul (Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_left hroot (A.cost+2))) (Nat.mul_le_mul_right (W^((A.ν+150)*8)) high)
  apply est.trans_eq
  change 2*W^(A.cost+2)*(W*W^((A.ν+150)*8)) = 2*W^e
  unfold e
  rw [pow_add W (A.cost+2+1),pow_succ W (A.cost+2)]
  ring

theorem Valid.fuel_bound (p : A.Valid) {n : ℕ} (hn : 0 < n)
    (log : A.L = Nat.clog 2 (2*n)) :
    A.fuel ≤ (16*n^2)^A.exponent := by
  have low : 2^(A.L-1) < 2*n := by rw [log]; exact Nat.pow_pred_clog_lt_self 2 (by omega)
  have size : 2^A.L ≤ 4*n := by
    calc 2^A.L = 2*2^(A.L-1) := by rw [← pow_succ',Nat.sub_add_cancel p.hl]
         _ ≤ 4*n := by omega
  apply p.fuel_pow.trans
  apply Nat.pow_le_pow_left
  rw [mul_comm 2,pow_mul]
  exact (Nat.pow_le_pow_left size 2).trans_eq (by ring)

end Polylog.Work.Scale

