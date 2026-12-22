import Polylog.Width
import Polylog.Units
import Mathlib.Data.Rat.Lemmas

/-! A convenient bound on rational encoding size. Control absolute
value and denominator separately, then multiply them once to recover
the numerator bound. No common denominator is required in a row. -/
namespace Polylog
open Finset
def Height (k : ℕ) (x : ℚ) : Prop := x.den ≤ 2^k ∧ |x| ≤ 2^k

namespace Height
variable {x y : ℚ} {a b k : ℕ}

theorem mono (h : Height a x) (le : a ≤ b) : Height b x :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) le),
    h.2.trans (pow_le_pow_right₀ (by norm_num) le)⟩

theorem numerator (h : Height a x) : |(x.num : ℚ)| ≤ 2^(a+a) := by
  rw [← Rat.mul_den_eq_num,abs_mul,abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den),pow_add]
  exact mul_le_mul h.2 (by exact_mod_cast h.1) (by positivity) (by positivity)

theorem zero (n : ℕ) : Height n 0 :=
  ⟨by rw [Rat.den_zero]; exact one_le_pow₀ (by decide),by rw [abs_zero]; positivity⟩

theorem neg (h : Height k x) : Height k (-x) := by
  simpa only [Height,Rat.neg_den,abs_neg] using h

theorem mul (hx : Height a x) (hy : Height b y) : Height (a+b) (x*y) := by
  constructor
  · rw [pow_add]
    exact (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.mul_den_dvd x y)).trans
      (Nat.mul_le_mul hx.1 hy.1)
  · rw [abs_mul,pow_add]
    exact mul_le_mul hx.2 hy.2 (abs_nonneg _) (by positivity)

theorem add (hx : Height a x) (hy : Height b y) : Height (a+b+1) (x+y) := by
  constructor
  · have le := (Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos) (Rat.add_den_dvd x y)).trans
      (Nat.mul_le_mul hx.1 hy.1)
    rw [← pow_add] at le
    exact le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  · have u := (hx.mono (Nat.le_add_right a b)).2
    have v := (hy.mono (Nat.le_add_left b a)).2
    rw [pow_succ]
    linarith only [u,v,abs_add_le x y]

theorem sum_list (l : List ℚ) (ok : ∀ t ∈ l, Height k t) :
    Height (l.length*(k+1)) l.sum := by
  induction l with
  | nil => exact zero _
  | cons t l ih =>
    have h := (ok _ (List.mem_cons_self ..)).add
      (ih fun _ ha => ok _ (List.mem_cons_of_mem _ ha))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    exact h.mono (by omega)

end Height

namespace Shared.LP
variable {V : Type} [DecidableEq V] {k n : ℕ}

theorem coalesce (v : Var V) (l : List (ℚ × Var V)) (size : l.length ≤ n)
    (ok : ∀ t ∈ l, Height k t.1) : Height (n*(k+1)) (coefficient v l) := by
  refine Height.mono (a := l.length*(k+1)) ?_ (Nat.mul_le_mul_right _ size)
  unfold coefficient
  conv => lhs; lhs; rw [← List.length_map (f := fun z : ℚ × Var V => if z.2 = v then z.1 else 0)]
  apply Height.sum_list
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  split
  · exact ok a ha
  · exact Height.zero _

theorem matrix_height {L : Rows V} (sz : Short n L)
    (ok : ∀ f ∈ L, Height k f.constant ∧ ∀ t ∈ f.terms, Height k t.1)
    (i : Fin L.length) :
    Height k (rhs L i) ∧ ∀ v, Height (n*(k+1)) (matrix L i v) :=
  ⟨(ok _ (L.get_mem i)).1.neg,
    fun v => coalesce v.val _ (sz _ (L.get_mem i)) (ok _ (L.get_mem i)).2⟩

end Shared.LP
end Polylog
