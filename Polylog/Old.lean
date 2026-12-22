import Polylog.Credit

/-! No summation of an infinite power series. A child indexed by
(l,j), j ≤ l, consumes at least l+1 units of remaining depth. -/
namespace Polylog.Old
open Finset

def reserve (m : ℕ) := ∑ i ∈ range m, (i+1)*4^(m-(i+1))

theorem reserve_succ (m : ℕ) : reserve (m+1) = 4*reserve m + (m+1) := by
  rw [reserve,sum_range_succ,reserve,mul_sum]
  simp only [Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show m+1-(i+1) = m-(i+1)+1 by omega,pow_succ]
  ring

theorem reserve_le (m : ℕ) : 2*reserve m + m + 1 ≤ 4^m := by
  induction m with
  | zero => simp [reserve]
  | succ m ih => rw [reserve_succ,pow_succ]; omega

/-- Zero stands for an unused slot. A root or a scheduled window
starts a fresh block of old calls with J units of depth. -/
inductive Block : ℕ → ℕ → Prop
  | skip (m) : Block m 0
  | node (m : ℕ) (n : ℕ → ℕ → ℕ)
      (sub : ∀ i < m, ∀ j < i+1, Block (m-(i+1)) (n i j)) :
      Block m (1 + ∑ i ∈ range m, ∑ j ∈ range (i+1), n i j)

theorem Block.bound {m n} (run : Block m n) : n ≤ 4^m := by
  induction run with
  | skip => exact Nat.zero_le _
  | node m n _ ih =>
    have b : (∑ i ∈ range m, ∑ j ∈ range (i+1), n i j) ≤ reserve m := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ _j ∈ range (i+1), 4^(m-(i+1)) :=
          sum_le_sum fun j hj => ih i (mem_range.mp hi) j (mem_range.mp hj)
        _ = _ := by simp
    have := reserve_le m
    omega

theorem calls {J e : ℕ} (size : ℕ → ℕ)
    (blocks : ∀ i < e+1, Block J (size i)) :
    ∑ i ∈ range (e+1), size i ≤ 4^J*(e+1) := by
  calc
    _ ≤ ∑ _i ∈ range (e+1), 4^J :=
      sum_le_sum fun i hi => (blocks i (mem_range.mp hi)).bound
    _ = _ := by simp [mul_comm]

end Polylog.Old
