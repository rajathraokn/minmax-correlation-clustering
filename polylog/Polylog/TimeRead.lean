import Polylog.WordLookup

/-! Any nonempty row encoding distinguishes a missed lookup from a
successful one. On a miss, read the first row in reverse order.
Neither branch takes time proportional to the numerical index. -/
namespace Polylog.Fund.Packed.TimeRead
open Exact.UnitBox OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine

def last (x : Word) : Word :=
  WordList.Lookup.run (pairBits ((0:ℕ).bits,WordList.reverse (discardPrefix x)))

def read (x : Word) : Word :=
  let v := WordList.Lookup.run x
  if v = [] then last x else v

noncomputable def last_machine : PolyComputes last :=
  ((const_computes (0:ℕ).bits).pair
    (discardPrefix_computes.comp WordList.reverse_computes)).comp WordList.Lookup.run_computes

noncomputable def read_machine : PolyComputes read := by
  have lookup := WordList.Lookup.run_computes
  have h := (lookup.comp isEmpty_computes).cond last_machine lookup
  unfold read
  simpa only [Function.comp_def,decide_eq_true_eq] using h

theorem read_list (i n : ℕ) (rows : List Word) (size : rows.length = n+1)
    (ok : ∀ w ∈ rows, w ≠ []) :
    read (pairBits (i.bits,WordList.encode rows)) =
      rows[min i n]'(by rw [size]; exact Nat.lt_succ_of_le (min_le_right ..)) := by
  rw [read,WordList.Lookup.run_encode]
  by_cases le : i ≤ n
  · have hi : i < rows.length := by omega
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    simp only [ite_eq_right (ok _ (List.getElem_mem hi)),min_eq_left le]
  · have hi : rows.length ≤ i := by omega
    have nonempty : 0 < rows.reverse.length := by rw [List.length_reverse,size]; omega
    rw [List.getElem?_eq_none hi,Option.getD_none]
    dsimp only
    rw [ite_eq_left rfl,last,discardPrefix_pairBits,WordList.reverse_encode,
      WordList.Lookup.run_encode,List.getElem?_eq_getElem nonempty,Option.getD_some,
      List.getElem_reverse]
    simp only [size,Nat.add_sub_cancel,Nat.sub_zero,min_eq_right (Nat.le_of_not_ge le)]

theorem read_rows {α : Type} (f : α → Word) (ok : ∀ a, f a ≠ [])
    (i n : ℕ) (rows : Array α) (size : rows.size = n+1) :
    read (pairBits (i.bits,fields (rows.toList.map f))) =
      f (rows[min i n]'(by rw [size]; exact Nat.lt_succ_of_le (min_le_right ..))) := by
  have len : (rows.toList.map f).length = n+1 := by
    rw [List.length_map,Array.length_toList,size]
  have present (w) (m : w ∈ rows.toList.map f) : w ≠ [] := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact ok v
  rw [fields_eq,read_list i n _ len present,List.getElem_map,Array.getElem_toList]

end Polylog.Fund.Packed.TimeRead
