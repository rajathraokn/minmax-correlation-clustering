import Polylog.Frame
import Polylog.Joint

/-! No population estimate with a real-valued capacity. When the
stored next capacity is zero, the next ratio already dominates 2^U.
Use the same majorant for the number of anchors and the epoch bound. -/
namespace Polylog.Work.Frame
open Finset Quota Anchor
variable (A : Scale) (F : Frame)
def X (j : ℕ) := (F.Q A j)^(A.ν+150)
def b (j : ℕ) := threshold (F.s A (j+1))

variable {A F} {j : ℕ} (p : F.Valid A)

theorem next_product : 2^F.U ≤ (F.Q A j)^A.ν * max 1 (F.s A (j+1)) := by
  have eq : F.Q A (j+1) = (F.Q A j)^A.ν := by
    unfold Q x
    rw [pow_succ,← mul_assoc,pow_mul]
  rw [← eq]
  by_cases h : 0 < F.s A (j+1)
  · rw [max_eq_right h]
    exact (Radius.exact_mul h).symm.le
  · rw [Nat.eq_zero_of_not_pos h,max_eq_left (Nat.zero_le _),mul_one]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (le_of_not_ge (fun bad => h (pos_iff.mpr bad)))

include p

theorem Valid.major (j : ℕ) :
    100 ≤ F.X A j ∧ Motion.units A.L A.Z ≤ F.X A j ∧ A.P ≤ F.X A j :=
  p.params.large (p.q j)

theorem Valid.population (j : ℕ) : F.M A ≤ F.b A j * F.X A j := by
  have low := p.params.two.trans (p.q j)
  have bound : 16 ≤ (F.Q A j)^150 :=
    (show 16 ≤ 2^150 by decide).trans (Nat.pow_le_pow_left low _)
  have step : max 1 (F.s A (j+1)) ≤ 16 * F.b A j := by
    have := parameters (F.s A (j+1))
    unfold b
    omega
  calc
    F.M A ≤ A.H*F.M A := Nat.le_mul_of_pos_left _ (by have := p.params.two; omega)
    _ = 2^F.U := p.identity
    _ ≤ _ := next_product (j := j) (A := A)
    _ ≤ (F.Q A j)^A.ν * ((F.Q A j)^150 * F.b A j) :=
      Nat.mul_le_mul_left _ (step.trans (Nat.mul_le_mul_right _ bound))
    _ = _ := by unfold X; rw [pow_add]; ring

theorem Valid.decrease {z : ℕ} (pos : 0 < F.s A j) (window : A.H*z ≤ F.s A j) :
    F.s A (j+1)*F.M A*F.Q A j ≤ F.D A ∧ z*F.s A j*F.Q A j ≤ F.D A := by
  have eq : F.Q A j * F.s A j = A.H * F.M A := by
    rw [p.identity]
    exact Radius.exact_mul pos
  exact Work.child (p.small _) eq (Radius.shrink p.params.hn _) ((mul_comm ..).trans_le window)

variable {V : Type} [DecidableEq V] {G : Graph V} {B : ℚ} {S : Scene V}

theorem Valid.anchors (scene : S.Valid G B) (size : S.Y.card ≤ F.k)
    (level : S.h = density (F.s A (j+1))) : S.anchors.card ≤ F.X A j := by
  have cap := (card_le_card scene.grows).trans (size.trans (p.capacity.trans (p.population j)))
  have hb : 0 < F.b A j := (parameters _).1
  unfold Scene.anchors
  rw [level]
  apply (Anchor.count scene.old scene.ord _ hb).trans
  exact (Nat.div_le_div_right cap).trans (by rw [Nat.mul_div_cancel_left _ hb])

theorem Valid.pairs (scene : S.Valid G B) (size : S.Y.card ≤ F.k)
    (level : S.h = density (F.s A (j+1))) (T : Table V) :
    (T.pairs S).card ≤ (F.X A j)^2 := by
  have sub : T.pairs S ⊆ S.anchors ×ˢ S.anchors := filter_subset ..
  apply (card_le_card sub).trans
  rw [card_product,← sq]
  exact Nat.pow_le_pow_left (p.anchors scene size level) _

end Polylog.Work.Frame
