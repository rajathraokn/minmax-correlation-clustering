import Polylog.MatrixSolve
import Polylog.BudgetLog
import Mathlib.Algebra.Order.Floor.Semiring

/-! Recover the exact optimum by testing original faces. The final
cutoff can include nonoptimal mixtures. The argument below concerns
the best point on each original face, not every point below the cutoff. -/
namespace Polylog.Exact
variable {x y : ℚ} {D : ℕ}

theorem rational_gap (hx : x.den ≤ D) (hy : y.den ≤ D) (lt : x < y) :
    1 ≤ (y-x)*(D:ℚ)^2 := by
  let z := y-x
  have pos : 0 < z := sub_pos.mpr lt
  have pn : (0:ℚ) < z.num := by
    rw [← Rat.mul_den_eq_num]
    exact mul_pos pos (by exact_mod_cast z.den_pos)
  have pl : 1 ≤ z.num := by
    have : (0:ℤ) < z.num := by exact_mod_cast pn
    omega
  have den : z.den ≤ D^2 :=
    (Nat.le_of_dvd (Nat.mul_pos y.den_pos x.den_pos) (Rat.sub_den_dvd y x)).trans
      (by rw [pow_two]; exact Nat.mul_le_mul hy hx)
  calc
    (1:ℚ) ≤ z.num := by exact_mod_cast pl
    _ = z*z.den := (Rat.mul_den_eq_num z).symm
    _ ≤ z*(D:ℚ)^2 := mul_le_mul_of_nonneg_left (by exact_mod_cast den) pos.le

def threshold (D : ℕ) (x : ℚ) := ⌈x*(D:ℚ)^2⌉₊

theorem at_threshold (hx : x.den ≤ D) (hy : y.den ≤ D) (nn : 0 ≤ x) (le : x ≤ y) :
    y*(D:ℚ)^2 ≤ threshold D x ↔ y = x := by
  constructor
  · intro test
    by_contra ne
    have gap := rational_gap hx hy (lt_of_le_of_ne le (Ne.symm ne))
    have endpt : (threshold D x : ℚ) < x*(D:ℚ)^2+1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [gap,test,endpt]
  · rintro rfl
    exact Nat.le_ceil _

/-- On each original face, just one optimal value with small
denominator is needed. No denominator bound on arbitrary witnesses. -/
theorem face_test {X : Type} (face : X → Prop) (cost : X → ℚ)
    (hx : x.den ≤ D) (nn : 0 ≤ x) (lower : ∀ p, face p → x ≤ cost p)
    (attain : (∃ p, face p) → ∃ p, face p ∧ (cost p).den ≤ D ∧
      ∀ q, face q → cost p ≤ cost q) :
    (∃ p, face p ∧ cost p*(D:ℚ)^2 ≤ threshold D x) ↔
      ∃ p, face p ∧ cost p = x := by
  constructor
  · rintro ⟨p,hp,test⟩
    obtain ⟨q,hq,best,minimal⟩ := attain ⟨p,hp⟩
    exact ⟨q,hq,(at_threshold hx best nn (lower q hq)).mp
      ((mul_le_mul_of_nonneg_right (minimal p hp) (sq_nonneg _)).trans test)⟩
  · rintro ⟨p,hp,eq⟩
    exact ⟨p,hp,by rw [eq]; exact Nat.le_ceil _⟩

end Polylog.Exact
