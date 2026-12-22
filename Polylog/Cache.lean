import Polylog.Work

/-! Count any finite prefix by a direct sum over stored addresses.
No tree object, induction on trees, birth order or reachability
assumption is needed. The use of a single group per radius saves
one power in the size bound. -/
namespace Polylog.Work
open Finset
variable {R : Type} [DecidableEq R]

omit [DecidableEq R] in
/-- At one level the children together cost at most 1/Q² of the
parent weight, since their number is at most Q^b. -/
theorem level_sum (S : Finset R) (D : R → ℕ) {b Q s : ℕ} (pos : 0 < Q)
    (many : S.card ≤ Q^b) (small : ∀ r ∈ S, D r * Q ≤ s) :
    (∑ r ∈ S, D r ^ (b+2)) * Q^2 ≤ s^(b+2) := by
  apply le_of_mul_le_mul_left _ (pow_pos pos b)
  calc
    Q^b * ((∑ r ∈ S, D r ^ (b+2))*Q^2) =
        ∑ r ∈ S, (D r * Q) ^ (b+2) := by
      rw [sum_mul,mul_sum]
      exact sum_congr rfl fun r _ => by rw [mul_pow,pow_add Q]; ring
    _ ≤ ∑ _r ∈ S, s^(b+2) :=
      sum_le_sum fun r hr => Nat.pow_le_pow_left (small r hr) _
    _ ≤ Q^b*s^(b+2) := by
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ many

/-- Capacities D are positive. Each non-root address is charged to
one stored parent and one level of that parent. -/
structure Cache (R : Type) where
  seen : Finset R
  root : R
  parent : R → R
  level : R → ℕ
  D : R → ℕ
  ratio : R → ℕ → ℕ

namespace Cache
variable (C : Cache R)
def children (a : R) := (C.seen.erase C.root).filter fun r => C.parent r = a
def group (a : R) (j : ℕ) := (C.children a).filter fun r => C.level r = j

structure Valid (H b : ℕ) : Prop where
  two : 2 ≤ H
  top : C.root ∈ C.seen
  pos : ∀ a ∈ C.seen, 0 < C.D a
  stored : ∀ r ∈ C.seen.erase C.root, C.parent r ∈ C.seen
  index : ∀ a ∈ C.seen, ∀ r ∈ C.children a, C.level r < H
  ratio : ∀ a ∈ C.seen, ∀ j < H, H ≤ C.ratio a j
  many : ∀ a ∈ C.seen, ∀ j < H, (C.group a j).card ≤ (C.ratio a j)^b
  drop : ∀ a ∈ C.seen, ∀ j < H, ∀ r ∈ C.group a j, C.D r * C.ratio a j ≤ C.D a

variable {C} {H b : ℕ} (h : C.Valid H b)
include h

theorem Valid.local_sum {a : R} (ha : a ∈ C.seen) :
    2*(∑ r ∈ C.children a, C.D r ^ (b+2)) ≤ C.D a ^ (b+2) := by
  let w := fun r => C.D r ^ (b+2)
  have byLevel : ∑ j ∈ range H, ∑ r ∈ C.group a j, w r = ∑ r ∈ C.children a, w r :=
    sum_fiberwise_of_maps_to (g := C.level)
      (fun r hr => mem_range.mpr (h.index a ha r hr)) w
  have two := h.two
  have each (j) (hj : j ∈ range H) :
      (∑ r ∈ C.group a j, w r) * H^2 ≤ w a := by
    have jh := mem_range.mp hj
    have q := h.ratio a ha j jh
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q 2)).trans
    exact level_sum _ _ (by omega) (h.many a ha j jh) (h.drop a ha j jh)
  have total : (∑ r ∈ C.children a, w r) * H^2 ≤ H*w a := by
    rw [← byLevel,sum_mul]
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id] using sum_le_sum each
  have div : H*(∑ r ∈ C.children a, w r) ≤ w a := by
    apply le_of_mul_le_mul_left _ (show 0 < H by omega)
    exact le_trans (le_of_eq (by ring)) total
  exact (Nat.mul_le_mul_right _ two).trans div

theorem Valid.bound : C.seen.card ≤ 2*C.D C.root ^ (b+2) := by
  let w := fun r => C.D r ^ (b+2)
  have children : ∑ a ∈ C.seen, ∑ r ∈ C.children a, w r =
      ∑ r ∈ C.seen.erase C.root, w r := sum_fiberwise_of_maps_to h.stored w
  have inside : 2*(∑ r ∈ C.seen.erase C.root, w r) ≤ ∑ a ∈ C.seen, w a := by
    rw [← children,mul_sum]
    exact sum_le_sum fun a ha => h.local_sum ha
  have count : C.seen.card ≤ ∑ r ∈ C.seen, w r := by
    simpa using sum_le_sum (s := C.seen) (f := fun _ => 1) (g := w)
      (fun a ha => show 1 ≤ w a from pow_pos (h.pos a ha) _)
  have eq := add_sum_erase C.seen w h.top
  change _ ≤ 2*w C.root
  omega

end Cache
end Polylog.Work
