import Polylog.Prepare

namespace Polylog.Motion
open Work Grid Finset
variable {V : Type} {A : Scale} {D d b N : ℕ} {Y : ℕ → Finset V}
    {c : ℕ → ℚ} {w η : ℚ}

theorem tuned_period (v : A.Valid) (hb : 0 < b) (hw : 0 < w)
    (wide : 1 ≤ w*A.Z) (cap : d ≤ D)
    (eq : η = 4*((d:ℚ)*mesh (resolution A.L A.Z D)))
    (grow : ∀ i j, i ≤ j → j ≤ N → Y i ⊆ Y j)
    (size : (Y N).card ≤ 2^A.L)
    (same : tag c Y b w A.L 0 = tag c Y b w A.L N) :
    Period Y N b w A.L c η := by
  refine ⟨v.hl,hb,hw,grow,(card_le_card (grow 0 N (Nat.zero_le _) le_rfl)).trans size,?_,same⟩
  rw [eq]
  exact grid_small v.hl v.zpos hb wide cap

end Polylog.Motion

namespace Polylog.Work.Scale
open Motion Grid
variable (A : Scale)

/-- One global resolution for the root and every joint system. -/
def bound := ((2^A.L)^2 : ℕ)^2
def meshSize := resolution A.L A.Z A.bound
def Precise (η : ℚ) :=
  ∃ d ≤ A.bound, η = 4*((d:ℚ)*mesh A.meshSize)

variable {A} (v : A.Valid)
include v
theorem Valid.mesh_pos : 0 < A.meshSize := resolution_pos v.hl v.zpos _

theorem Valid.accurate {b : ℕ} {w η : ℚ} (err : A.Precise η) (hb : 0 < b)
    (wide : 1 ≤ w*A.Z) : 2^A.L * η ≤ allowance b w A.L := by
  obtain ⟨_,cap,rfl⟩ := err
  exact grid_small v.hl v.zpos hb wide cap

omit v in
theorem bound_root {n : ℕ} (size : n ≤ 2^A.L) : n*n ≤ A.bound := by
  have one : 0 < ((2:ℕ)^A.L)^2 := by positivity
  unfold bound
  exact (Nat.mul_le_mul size size).trans (by
    rw [← _root_.sq,_root_.sq (((2:ℕ)^A.L)^2)]
    exact Nat.le_mul_of_pos_right _ one)

omit v in
theorem bound_joint {n q : ℕ} (size : n ≤ 2^A.L) (queries : q ≤ n*n) :
    n*(q*n) ≤ A.bound := by
  have e := Nat.mul_le_mul size size
  apply (Nat.mul_le_mul size (Nat.mul_le_mul (queries.trans e) size)).trans
  unfold bound
  exact le_of_eq (by ring)

end Polylog.Work.Scale
