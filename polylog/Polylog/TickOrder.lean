import Polylog.CrossingTimes

/-! Reading the sorted list by index gives exactly the sampling function, with an extra copy of the last record if the last time is itself a jump. -/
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

theorem ticks_inside (T : Finset ℕ) (n : ℕ) :
    (List.range T.card).map (fun i => Motion.tick T n (i+1)) = T.sort := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_range,Finset.length_sort]
  · intro i h _
    have hi : i < T.card := by simpa only [List.length_map,List.length_range] using h
    simp only [List.getElem_map,List.getElem_range,Motion.tick,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,dite_eq_left hi]
    rfl

theorem ticks (T : Finset ℕ) (n : ℕ) :
    (List.range (T.card+2)).map (Motion.tick T n) = [0] ++ T.sort ++ [n] := by
  have init : Motion.tick T n 0 = 0 := by simp [Motion.tick]
  have final : Motion.tick T n (T.card+1) = n := by simp [Motion.tick]
  rw [List.range_succ,List.map_append,List.range_succ_eq_map,List.map_cons,List.map_map,init]
  change 0 :: (List.range T.card).map (fun i => Motion.tick T n (i+1)) ++
    [Motion.tick T n (T.card+1)] = _
  rw [ticks_inside,final]
  rfl

theorem sorted_hits (T : Finset ℕ) (n : ℕ) (bounded : ∀ i ∈ T, i ≤ n) :
    (List.range (n+1)).filter (fun i => decide (i ∈ T)) = T.sort := by
  let l := (List.range (n+1)).filter (fun i => decide (i ∈ T))
  have s : l.SortedLT := ((List.sortedLT_range _).pairwise.filter _).sortedLT
  have e : l.toFinset = T := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le (bounded i h),h⟩⟩
  exact s.sort_toFinset.symm.trans (congrArg (fun t : Finset ℕ => t.sort) e)

end Polylog.Exact.MarkBits
