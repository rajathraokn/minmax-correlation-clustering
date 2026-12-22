import Polylog.MovementCompact

/-! A hit by time j is equivalent to a first-hit index at most j. This recovers every earlier marked set from the same scan, even if a row later returns to its starting point. -/
namespace Polylog.Exact.MarkBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Motion
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open TrackBits (restrictVector restrictVector_eq restrictVector_machine number_range)
open WordList.Fold

def byTime (j : ℕ) : Option ℕ → Bool
  | none => false
  | some i => decide (i ≤ j)

variable {V A : Type} (T : Finset V) (B : Finset A) (f : ℕ → V × A → ℚ)
    (b : ℕ) (z : ℚ) {n j : ℕ} (hj : j ≤ n)
include hj

theorem byTime_iff (v : V) :
    byTime j (crossing B f b z n v) = true ↔ ∃ k ≤ j, hit B f b z v k = true := by
  cases e : crossing B f b z n v with
  | none =>
    constructor
    · intro h
      contradiction
    · rintro ⟨k,hk,h⟩
      have off := List.find?_eq_none.mp e k
        (List.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hj)))
      exact (off h).elim
  | some i =>
    obtain ⟨_,yes,before⟩ := (found_at _ _ _).mp e
    rw [byTime,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨i,h,yes⟩
    · rintro ⟨k,hk,h⟩
      by_contra no
      rw [before k (by omega)] at h
      contradiction

theorem prefix_set [LinearOrder V] :
    T.sort.filter (fun v => byTime j (crossing B f b z n v)) =
      (marked T B f j b z).sort := by
  let l := T.sort.filter (fun v => byTime j (crossing B f b z n v))
  have s : l.SortedLT := ((Finset.sortedLT_sort T).pairwise.filter _).sortedLT
  have e : l.toFinset = marked T B f j b z := by
    ext v
    simp only [l,List.mem_toFinset,List.mem_filter,Finset.mem_sort,byTime_iff B f b z hj,
      marked_iff]
  exact s.sort_toFinset.symm.trans (congrArg (fun t : Finset V => t.sort) e)

end Polylog.Exact.MarkBits
