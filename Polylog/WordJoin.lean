import Polylog.KeepLast

namespace Polylog.Exact.Join
open OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open WordList.Fold

def snoc (x : Word) := accum x ++ context x

noncomputable def snoc_machine : PolyComputes snoc :=
  accum_computes.append context_computes

theorem short : ShortFold.Short snoc := by
  intro a w
  change (snoc (pack [] w a)).length ≤ _
  rw [snoc,context_pack,accum_pack,List.length_append]
  omega

theorem folded (xs : List (List Word)) (a : Word) :
    (xs.map WordList.encode).foldl (operation snoc []) a = a ++ WordList.encode xs.flatten := by
  induction xs generalizing a with
  | nil => exact (List.append_nil _).symm
  | cons u xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,List.flatten_cons,WordList.encode_append,
      ← List.append_assoc]
    change snoc (pack [] (WordList.encode u) a) ++ _ = _
    rw [snoc,context_pack,accum_pack]

theorem eq (xs : List (List Word)) :
    ShortFold.run snoc (WordList.encode (xs.map WordList.encode)) = WordList.encode xs.flatten := by
  rw [ShortFold.eq short,folded,List.nil_append]

end Polylog.Exact.Join
