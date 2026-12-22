import Polylog.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-! A direct bound for arbitrary precision. No eventual estimates or
logarithm base changes are needed. -/
namespace Polylog

theorem clog_rpow_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ L : ℕ, 1 ≤ L →
      (2:ℝ) ^ (30 * Nat.clog (2 ^ b) (2 * L)) * ((Nat.clog (2 ^ b) (2 * L) : ℝ) + 1) ^ 2
        ≤ 2^64 * (L : ℝ) ^ ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = n + 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : (1:ℝ) / m ≤ ε := by
    rw [hm]; push_cast; exact hn.le
  have root : ∀ z : ℝ, 0 ≤ z → (z ^ m) ^ ((1:ℝ) / m) = z := by
    intro z hz
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, mul_one_div_cancel hm0, Real.rpow_one]
  have h2b : 2 ≤ 2 ^ (32 * m) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (32 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨32 * m, by omega, ?_⟩
  intro L hL
  obtain ⟨J, hJ⟩ : ∃ J, Nat.clog (2 ^ (32 * m)) (2 * L) = J := ⟨_, rfl⟩
  rw [hJ]
  have hlt : (2 ^ (32 * m)) ^ (J - 1) < 2 * L := by
    rw [← hJ]
    exact Nat.pow_pred_clog_lt_self _ (by omega)
  have e1 : 32 * m * J ≤ 32 * m * (J - 1) + 32 * m := by
    have : J ≤ J - 1 + 1 := by omega
    calc 32 * m * J ≤ 32 * m * (J - 1 + 1) := Nat.mul_le_mul le_rfl this
      _ = 32 * m * (J - 1) + 32 * m := by rw [mul_add, mul_one]
  have key : 2 ^ (32 * m * J) ≤ 2 ^ (64 * m) * L := by
    calc 2 ^ (32 * m * J) ≤ 2 ^ (32 * m * (J - 1) + 32 * m) :=
          Nat.pow_le_pow_right (by norm_num) e1
      _ = (2 ^ (32 * m)) ^ (J - 1) * 2 ^ (32 * m) := by rw [← pow_mul, ← pow_add]
      _ ≤ (2 * L) * 2 ^ (32 * m) := Nat.mul_le_mul hlt.le le_rfl
      _ ≤ (2 ^ (32 * m) * L) * 2 ^ (32 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2b le_rfl) le_rfl
      _ = 2 ^ (64 * m) * L := by
          rw [mul_right_comm, ← pow_add, show 32 * m + 32 * m = 64 * m by omega]
  -- real-valued part
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) ≤ L := by positivity
  have hJ2 : (J:ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast (show J + 1 ≤ 2 ^ J from Nat.lt_two_pow_self)
  have hsq : ((J:ℝ) + 1) ^ 2 ≤ ((2:ℝ) ^ J) ^ 2 := by
    rw [pow_two, pow_two]; exact mul_self_le_mul_self (by positivity) hJ2
  have hxm : ((2:ℝ) ^ (32 * J)) ^ m ≤ ((2:ℝ) ^ 64) ^ m * L := by
    rw [← pow_mul, ← pow_mul, show 32 * J * m = 32 * m * J by ring]
    exact_mod_cast key
  calc (2:ℝ) ^ (30 * J) * ((J:ℝ) + 1) ^ 2
      ≤ 2 ^ (30 * J) * ((2:ℝ) ^ J) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (2:ℝ) ^ (32 * J) := by
        rw [← pow_mul, ← pow_add, show 30 * J + J * 2 = 32 * J by ring]
    _ = (((2:ℝ) ^ (32 * J)) ^ m) ^ ((1:ℝ) / m) := (root _ (by positivity)).symm
    _ ≤ (((2:ℝ) ^ 64) ^ m * L) ^ ((1:ℝ) / m) :=
        Real.rpow_le_rpow (by positivity) hxm (by positivity)
    _ = (((2:ℝ) ^ 64) ^ m) ^ ((1:ℝ) / m) * (L:ℝ) ^ ((1:ℝ) / m) :=
        Real.mul_rpow (by positivity) hL0
    _ = 2 ^ 64 * (L:ℝ) ^ ((1:ℝ) / m) := by rw [root _ (by positivity)]
    _ ≤ 2 ^ 64 * (L:ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hexp) (by positivity)

end Polylog
