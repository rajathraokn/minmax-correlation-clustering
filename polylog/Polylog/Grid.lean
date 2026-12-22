import Polylog.Epoch
import Mathlib.Data.Rat.Floor

/-! A single rational LP objective suffices for motion and separation.
There is one extra variable per coordinate, with m+1 tangent inequalities.
The grid has polynomial size when the reciprocal tolerance is polynomial. -/
namespace Polylog.Grid
open Finset
def line (m i : ℕ) (x : ℚ) : ℚ := 2*(i/m:ℚ)*x - (i/m:ℚ)^2
def mesh (m : ℕ) : ℚ := (1/(m:ℚ))^2

theorem upper (m i : ℕ) (x : ℚ) : line m i x ≤ x^2 := by
  unfold line
  linarith only [sq_nonneg (x-i/m)]

theorem lower {m : ℕ} (hm : 0 < m) (x : ℚ) (hx : 0 ≤ x) (le : x ≤ 1) :
    ∃ i ≤ m, x^2 ≤ line m i x + mesh m := by
  let i := ⌊x*m⌋₊
  have pm : (0:ℚ) < m := by exact_mod_cast hm
  have floor : (i:ℚ) ≤ x*m := Nat.floor_le (by positivity)
  have near : x*m < i+1 := Nat.lt_floor_add_one _
  have small : (i:ℚ) ≤ m := floor.trans (mul_le_of_le_one_left pm.le le)
  refine ⟨i,by exact_mod_cast small,?_⟩
  have z : 0 ≤ x-i/m := sub_nonneg.mpr ((div_le_iff₀ pm).mpr floor)
  have r : x-i/m ≤ 1/m := by
    rw [le_div_iff₀ pm,sub_mul,div_mul_cancel₀ _ pm.ne']
    linarith
  unfold line mesh
  linarith only [pow_le_pow_left₀ z r 2]

variable {A : Type} (S : Finset A)
def sq (x : A → ℚ) := ∑ a ∈ S, (x a)^2
def dist (x y : A → ℚ) := ∑ a ∈ S, (x a-y a)^2
def dot (u x : A → ℚ) := ∑ a ∈ S, u a*x a

/-- Linear constraints on the epigraph variables q. -/
def Above (m : ℕ) (x q : A → ℚ) := ∀ a ∈ S, ∀ i ≤ m, line m i (x a) ≤ q a
def Box (x : A → ℚ) := ∀ a ∈ S, 0 ≤ x a ∧ x a ≤ 1

/-- The selected vertex and an arbitrary linear objective perturbation u.
The feasible polytope and all its vertices are independent of u. -/
structure Opt (m : ℕ) (K : Set (A → ℚ)) (u x q : A → ℚ) : Prop where
  mem : x ∈ K
  box : Box S x
  above : Above S m x q
  best : ∀ y ∈ K, ∀ r, Above S m y r →
    (∑ a ∈ S, q a) - 2*dot S u x ≤ (∑ a ∈ S, r a) - 2*dot S u y

variable {S} {m : ℕ} {K : Set (A → ℚ)} {u x q : A → ℚ}

theorem Opt.close (p : Opt S m K u x q) (hm : 0 < m) :
    sq S x ≤ (∑ a ∈ S, q a) + S.card * mesh m := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨i,hi,e⟩ := lower hm _ (p.box a ha).1 (p.box a ha).2
  exact e.trans (add_le_add_left (p.above a ha i hi) _)

theorem Opt.compare (p : Opt S m K u x q) (hm : 0 < m) (y) (hy : y ∈ K) :
    dist S x u ≤ dist S y u + S.card * mesh m := by
  have e (z) : dist S z u = sq S z - 2*dot S u z + sq S u := by
    simp only [dist,sq,dot,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    ring
  rw [e,e]
  have b := p.best y hy (fun a => (y a)^2) (fun _ _ _ _ => upper ..)
  have lo := p.close hm
  unfold sq at *
  linarith only [lo,b]

theorem midpoint (S : Finset A) (x y : A → ℚ) :
    4*sq S (fun a => (x a+y a)/2) + dist S y x = 2*sq S x + 2*sq S y := by
  simp only [sq,dist,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- Use twice the *true* squared norm as the clock. It may fall slightly.
The compressed witness argument only needs this one-sided comparison. -/
theorem movement (p : Opt S m K (fun _ => 0) x q) (hm : 0 < m) (y)
    (mid : (fun a => (x a+y a)/2) ∈ K) :
    dist S y x ≤ 2*sq S y - 2*sq S x + 4*(S.card * mesh m) := by
  have b := p.compare hm _ mid
  simp only [dist,sub_zero] at b
  change sq S x ≤ sq S (fun a => (x a+y a)/2) + _ at b
  linarith only [b,midpoint S x y]

end Polylog.Grid

