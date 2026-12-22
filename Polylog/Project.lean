import Polylog.Grid

/-! A primal-only alternative to constructing an LP dual mixture.
Approximate projection onto the system without the trial inequalities
produces a valid uniform list of trials whenever the full system fails. -/
namespace Polylog.Grid
open Finset
variable {A : Type}
def mix (t : ℚ) (x y : A → ℚ) := fun a => (1-t)*x a+t*y a
def shift (x g : A → ℚ) (η : ℚ) := fun a => x a + η*g a
variable (S : Finset A)

theorem mix_eq (x y u : A → ℚ) (t : ℚ) :
    dist S (mix t x y) u =
      (1-t)*dist S x u + t*dist S y u - t*(1-t)*dist S x y := by
  simp only [dist,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold mix
  ring

theorem shift_eq (x y g : A → ℚ) (η : ℚ) :
    dist S y (shift x g η) = dist S x y +
    2*η*(dot S g x - dot S g y) + η^2*sq S g := by
  simp only [dist,shift,sq,dot,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  ring

theorem diameter {x y : A → ℚ} (hx : Box S x) (hy : Box S y) :
    dist S x y ≤ S.card := by
  calc
    _ ≤ ∑ _a ∈ S, (1:ℚ) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨lx,ux⟩ := hx a ha
      obtain ⟨ly,uy⟩ := hy a ha
      nlinarith [mul_nonneg (show 0 ≤ 1 - (x a-y a) by linarith)
        (show 0 ≤ 1 + (x a-y a) by linarith)]
    _ = _ := by simp

variable {S} {m : ℕ} {K : Set (A → ℚ)} {x z u q : A → ℚ}

theorem projected (p : Opt S m K u z q) (hm : 0 < m)
    (y) (hy : Box S y) {t : ℚ} (pos : 0 < t) (fine : mesh m ≤ t^2)
    (mid : mix t z y ∈ K) :
    dist S z y ≤ dist S y u + 2*S.card*t := by
  have b := p.compare hm _ mid
  rw [mix_eq] at b
  have nn : 0 ≤ dist S z u := sum_nonneg fun _ _ => sq_nonneg _
  have small := mul_le_mul_of_nonneg_left fine (Nat.cast_nonneg (α := ℚ) S.card)
  have short := mul_le_mul_of_nonneg_left (diameter S p.box hy) (sq_nonneg t)
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [b,small,short,mul_nonneg pos.le nn]

/-- Every step uses one violated affine slack b + g · x.
The comparator y may be any point of the untested system. -/
theorem step {η G b : ℚ} {g y : A → ℚ}
    (p : Opt S m K (shift x g η) z q) (hm : 0 < m)
    (hy : Box S y) (pos : 0 < η) (fine : mesh m ≤ (η^2)^2)
    (mid : mix (η^2) z y ∈ K) (norm : sq S g ≤ G) (bad : b + dot S g x ≤ 0) :
    dist S z y + 2*η*(b + dot S g y) ≤ dist S x y + η^2*(G + 2*S.card) := by
  have bnd := projected p hm y hy (sq_pos_of_pos pos) fine mid
  rw [shift_eq] at bnd
  linarith only [bnd,mul_le_mul_of_nonneg_left bad pos.le,
    mul_le_mul_of_nonneg_left norm (sq_nonneg η)]

end Polylog.Grid
