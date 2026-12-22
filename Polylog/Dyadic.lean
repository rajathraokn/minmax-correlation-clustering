import Polylog.Radius
import Mathlib.Data.Nat.Log

/-! Encode HM as 2^U and HM/k as 2^a. A capacity below one
is stored as 0. No floor of an iterated logarithm is needed. -/
namespace Polylog.Radius

def cap (U a ν l : ℕ) :=
  if a*ν^l ≤ U then 2^(U-a*ν^l) else 0

def ratio (a ν l : ℕ) := 2^(a*ν^l)

theorem exact_mul {U a ν l} (pos : 0 < cap U a ν l) :
    ratio a ν l * cap U a ν l = 2^U := by
  unfold cap at *
  split at pos
  next h => rw [ite_eq_left h,ratio,← pow_add,Nat.add_sub_of_le h]
  next => omega

theorem ends {U a ν J : ℕ} (ha : 1 ≤ a) (hn : 1 < ν) (budget : U ≤ ν^J) :
    cap U a ν (J+1) = 0 := by
  have large : ν^J < ν^(J+1) :=
    pow_lt_pow_right₀ hn (Nat.lt_succ_self _)
  have hi := Nat.mul_le_mul_right (ν^(J+1)) ha
  unfold cap
  rw [ite_eq_right (by omega)]

theorem consume {U a ν l k : ℕ} :
    cap U (a*ν^(l+1)) ν k = cap U a ν (l+1+k) := by
  simp only [cap,pow_add,mul_assoc]

theorem shrink {U a ν : ℕ} (hn : 2 ≤ ν) (l : ℕ) :
    ratio a ν l * cap U a ν (l+1) ≤ cap U a ν l := by
  have le : a*ν^l*2 ≤ a*ν^(l+1) := by
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul_left _ hn
  by_cases h : a*ν^(l+1) ≤ U
  · have c : a*ν^l ≤ U := by omega
    rw [cap,ite_eq_left h,cap,ite_eq_left c,ratio,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [cap,ite_eq_right h,mul_zero]
    exact Nat.zero_le _

theorem path {U a ν J l : ℕ} (ha : 1 ≤ a) (hn : 1 < ν)
    (budget : U ≤ ν^J) (ok : 0 < cap U a ν l) : l ≤ J := by
  unfold cap at ok
  split at ok
  next h =>
    have le : ν^l ≤ a*ν^l := by simpa using Nat.mul_le_mul_right (ν^l) ha
    exact (pow_le_pow_iff_right₀ hn).mp (le.trans (h.trans budget))
  next => omega

end Polylog.Radius
