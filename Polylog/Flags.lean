import Polylog.Jumps

namespace Polylog.Motion
open Finset
variable {V A : Type} [DecidableEq V]
    (T : Finset V) (B : Finset A) (b : ℕ) (z : ℚ)

/-- Update the flags from the base row and the incoming row only. -/
def updateFlags (M : Finset V) (base now : V × A → ℚ) :=
  M ∪ T.filter fun v => (b:ℚ)*z^2/10000 < ∑ a ∈ B, (now (v,a)-base (v,a))^2

variable (f : ℕ → V × A → ℚ)

omit [DecidableEq V] in
theorem no_flags : marked T B f 0 b z = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  obtain ⟨_,i,hi,lt⟩ := mem_filter.mp hv
  have eq : i = 0 := by have := mem_range.mp hi; omega
  have nn : 0 ≤ (b:ℚ)*z^2/10000 := by positivity
  exact (not_lt_of_ge nn) (by simpa [eq] using lt)

theorem update_correct (n : ℕ) :
    updateFlags T B b z (marked T B f n b z) (f 0) (f (n+1)) =
      marked T B f (n+1) b z := by
  ext v
  constructor
  · intro h
    rcases mem_union.mp h with old|new
    · exact marked_grows (Nat.le_succ n) old
    · obtain ⟨mem,lt⟩ := mem_filter.mp new
      exact mem_filter.mpr ⟨mem,n+1,mem_range.mpr (Nat.lt_succ_self _),lt⟩
  · intro h
    obtain ⟨mem,i,hi,lt⟩ := mem_filter.mp h
    by_cases eq : i = n+1
    · subst i
      exact mem_union_right _ (mem_filter.mpr ⟨mem,lt⟩)
    · have l := mem_range.mp hi
      exact mem_union_left _ (mem_filter.mpr ⟨mem,i,mem_range.mpr (by omega),lt⟩)

def flagsAndTimes : ℕ → Finset V × Finset ℕ
  | 0 => (∅,∅)
  | n+1 =>
    let p := flagsAndTimes n
    let next := updateFlags T B b z p.1 (f 0) (f (n+1))
    (next,if p.1.card < next.card then insert (n+1) p.2 else p.2)

theorem online (n : ℕ) :
    flagsAndTimes T B b z f n = (marked T B f n b z, changes T B f b z n) := by
  induction n with
  | zero => rw [no_flags]; rfl
  | succ n ih =>
    simp only [flagsAndTimes,ih,update_correct,changes,jumps]

end Polylog.Motion
