import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace Polylog
open Finset

/-- The first minimizer among the first n indices. -/
def best (f : ℕ → ℚ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let a := best f n
    if f n < f a then n else a

theorem best_lt (f : ℕ → ℚ) {n : ℕ} (h : 0 < n) : best f n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [best]
    | succ k =>
      rw [best]
      dsimp only
      split
      · omega
      · exact Nat.lt_succ_of_lt (ih (Nat.succ_pos _))

theorem best_le (f : ℕ → ℚ) {n j : ℕ} (hj : j < n) : f (best f n) ≤ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [best]
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · split <;> first | exact le_rfl | exact le_of_not_gt (by assumption)
    · split
      next h => exact h.le.trans (ih lt)
      next => exact ih lt

theorem grow (x : ℚ) (hx : 0 ≤ x) (m : ℕ) :
    1 + m*x ≤ (1+x)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg x)]

/-- Use a lower bound on the reciprocal to avoid exponential estimates. -/
theorem suppress (x : ℚ) (hx : 0 ≤ x) (m : ℕ) :
    (1-(m : ℚ)*x)*(1+x)^m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Nat.cast_succ,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ih
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg x),sq_nonneg x]

theorem prod_bound {I : Type} (l : List I) (f g : I → ℚ)
    (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ g i) :
    (l.map f).prod ≤ (l.map g).prod := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_le_mul (hi i) ih (List.prod_nonneg (by simpa using fun a _ => lo a))
      ((lo i).trans (hi i))

end Polylog
