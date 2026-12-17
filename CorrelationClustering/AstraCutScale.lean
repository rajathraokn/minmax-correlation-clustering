import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CorrelationClustering.Astra.LP.Cut

/-- Dyadic normalization avoids computing a square root on each cut. -/
def factor (q : ℚ) : ℚ := 2^(Nat.log 4 q.den) / 2^(Nat.log 4 q.num.natAbs+1)

theorem factor_pos (q : ℚ) : 0 < factor q := by unfold factor; positivity

theorem digit (n : ℕ) (hn : n ≠ 0) :
    (4 : ℚ)^(Nat.log 4 n) ≤ n ∧ (n : ℚ) ≤ 4 * 4^(Nat.log 4 n) := by
  constructor
  · exact_mod_cast Nat.pow_log_le_self 4 hn
  · rw [← pow_succ']
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n).le

theorem normalized (q : ℚ) (hq : 0 < q) :
    1/16 ≤ factor q ^ 2 * q ∧ factor q ^ 2 * q ≤ 1 := by
  have hn : 0 < q.num := by exact Rat.num_pos.mpr hq
  have eq : q = (q.num.natAbs : ℚ) / q.den := by
    have e : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      rw [Int.cast_natAbs,Int.cast_abs,abs_of_pos (by exact_mod_cast hn)]
    rw [e,Rat.num_div_den]
  have sqr (j : ℕ) : ((2 : ℚ)^j)^2 = 4^j := by rw [pow_right_comm]; norm_num
  have scale : factor q ^ 2 * q =
      (4^(Nat.log 4 q.den) * (q.num.natAbs : ℚ)) /
      (4 * 4^(Nat.log 4 q.num.natAbs) * q.den) := by
    unfold factor
    rw [div_pow,sqr,sqr,pow_succ' _ (Nat.log 4 _),← div_mul_div_comm]
    exact congrArg ((4^(Nat.log 4 q.den) / (4 * 4^(Nat.log 4 q.num.natAbs)) : ℚ) * ·) eq
  rw [scale]
  obtain ⟨an,na⟩ := digit q.num.natAbs (Int.natAbs_pos.mpr hn.ne').ne'
  obtain ⟨bd,db⟩ := digit q.den q.den_pos.ne'
  have den : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left db (show 0 ≤ (4:ℚ)^(Nat.log 4 q.num.natAbs) by positivity),
      mul_le_mul_of_nonneg_left an (show 0 ≤ (4:ℚ)^(Nat.log 4 q.den) by positivity)]
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul bd na (Nat.cast_nonneg _) den.le]

def step (n : ℕ) : ℚ := 1 / (128 * (n+1 : ℚ))

theorem step_bounds (n : ℕ) :
    0 < step n ∧ step n ≤ 1/128 ∧ (n : ℚ) * step n ≤ 1/128 := by
  unfold step
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [(Nat.cast_nonneg (α := ℚ) n)]
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

theorem cut_scalar (e w q t : ℚ) (he : e ≤ 1) (hw : 0 ≤ w) (hs : w ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < t) (ht1 : t ≤ 1/128) :
    (1-2*t^2)*(e - 2*t*w + t^2*q + t*(w-t*q)^2) ≤ 1 := by
  have h : (w-t*q)^2 ≤ w+t^2 := by
    have m := mul_le_mul_of_nonneg_left hq1 ht.le
    nlinarith [mul_nonneg hw (mul_nonneg ht.le hq),mul_nonneg ht.le hq]
  have upper : e - 2*t*w + t^2*q + t*(w-t*q)^2 ≤ 1+2*t^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h ht.le,mul_nonneg ht.le hw,
      mul_le_mul_of_nonneg_left hq1 (sq_nonneg t),
      mul_le_mul_of_nonneg_left (show t ≤ 1 by linarith) (sq_nonneg t)]
  have pos : 0 ≤ 1-2*t^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left upper pos).trans (by nlinarith [sq_nonneg (t^2)])

theorem gain (n : ℕ) (q : ℚ) (hq : 1/16 ≤ q) :
    1 + step n / 32 ≤ (1-2*step n^2)^n * (1 + step n*q) := by
  obtain ⟨ht,ht1,hn⟩ := step_bounds n
  let t := step n
  have small : t ≤ 1 := by unfold t; linarith
  have h0 : 0 ≤ 1-2*t^2 := by unfold t; nlinarith
  have loss : (n : ℚ)*(2*t^2) ≤ t/64 := by
    unfold t; nlinarith [mul_le_mul_of_nonneg_right hn ht.le]
  have first : 1-t/64 ≤ (1-2*t^2)^n := by
    simp only [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (a := -(2*t^2)) (by linarith) n)
    linarith
  have last : 1+t/16 ≤ 1+t*q := by nlinarith [mul_le_mul_of_nonneg_left hq ht.le]
  refine le_trans ?_ (mul_le_mul first last (by linarith) (pow_nonneg h0 n))
  change 1 + t / 32 ≤ _
  nlinarith

#print axioms normalized
#print axioms cut_scalar
#print axioms gain
end CorrelationClustering.Astra.LP.Cut
