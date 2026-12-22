import Polylog.ShortFold

/-! Match List.dedup's order exactly by visiting the last occurrence
first. No sort and no external dictionary are needed. -/
namespace Polylog.Exact.KeepLast
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open WordList.Fold

noncomputable def add (x : Word) :=
  if Agree.absent (pairBits (context x,accum x)) then WordList.cons (context x) (accum x)
  else accum x

noncomputable def add_machine : PolyComputes add :=
  ((context_computes.pair accum_computes).comp Agree.absent_machine).cond
    (WordList.cons_computes context_computes accum_computes) accum_computes

theorem short : ShortFold.Short add := by
  intro a w
  change (add (pack [] w a)).length ≤ _
  rw [add,context_pack,accum_pack]
  split
  · rw [WordList.length_cons]; omega
  · omega

theorem folded (xs : List Word) :
    xs.reverse.foldl (operation add []) [] = WordList.encode xs.dedup := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    rw [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
    change add (pack [] w (WordList.encode xs.dedup)) = _
    rw [add,context_pack,accum_pack,Agree.absent_eq,List.dedup_cons]
    by_cases h : w ∈ xs <;> simp [h,WordList.encode]

noncomputable def run (w : Word) := ShortFold.run add (WordList.reverse w)

noncomputable def machine : PolyComputes run :=
  WordList.reverse_computes.comp (ShortFold.machine add_machine)

theorem eq (xs : List Word) : run (WordList.encode xs) = WordList.encode xs.dedup := by
  rw [run,WordList.reverse_encode,ShortFold.eq short,folded]

end Polylog.Exact.KeepLast
