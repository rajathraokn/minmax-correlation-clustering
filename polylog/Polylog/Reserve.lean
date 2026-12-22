import Polylog.Batch

/-! All old calls are funded before the first pivot. We only need
the sum of the immediate requests. No list of blocks or visit counts
is stored. -/
namespace Polylog.Fund
open Finset
variable {V I : Type} [DecidableEq V]

abbrev Slot := ℕ
def oldCost (m : ℕ) (X : Slot → Finset V) (i : Slot) :=
  reserve (X i) (2^(m-(i+1)))

omit [DecidableEq V] in
theorem request_sum [DecidableEq I] (need : I → V → ℕ) {l : List I}
    (nodup : l.Nodup) (u : V) :
    requests need l u = ∑ i ∈ l.toFinset, need i u := by
  induction l with
  | nil => simp [requests]
  | cons i l ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nodup
    simp [requests,ih tail,sum_insert,no]

/-- Exactly one slot at each level, including the current call. -/
theorem geometric (m : ℕ) :
    1 + ∑ i ∈ range m, 2^(m-(i+1)) = 2^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.sub_self, pow_zero]
    have eq : ∑ i ∈ range m, 2^(m+1-(i+1)) = (∑ i ∈ range m, 2^(m-(i+1)))*2 := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show m+1-(i+1) = m-(i+1)+1 by omega,pow_succ]
    rw [eq,pow_succ]
    omega

theorem allocation {m : ℕ} {l : List Slot} {U : Finset V} {X : Slot → Finset V}
    (nodup : l.Nodup) (index : ∀ i ∈ l, i < m)
    (sub : ∀ i ∈ l, X i ⊆ U) :
    reserve U 1 + requests (oldCost m X) l ≤ reserve U (2^m) := by
  intro u
  rw [Pi.add_apply,request_sum _ nodup]
  by_cases hu : u ∈ U
  · have le : l.toFinset ⊆ range m :=
      fun i hi => mem_range.mpr (index i (List.mem_toFinset.mp hi))
    have cap : ∑ i ∈ l.toFinset, oldCost m X i u ≤ ∑ i ∈ range m, 2^(m-(i+1)) := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg le fun _ _ _ => Nat.zero_le _)
      refine sum_le_sum fun i _ => ?_
      unfold oldCost reserve
      split
      · exact le_rfl
      · exact Nat.zero_le _
    simp only [reserve,hu,ite_true]
    exact (Nat.add_le_add_left cap 1).trans_eq (geometric m)
  · have zero : ∑ i ∈ l.toFinset, oldCost m X i u = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have no : u ∉ X i := fun mem => hu (sub i (List.mem_toFinset.mp hi) mem)
      simp [oldCost,reserve,no]
    simp [zero,reserve,hu]

end Polylog.Fund


