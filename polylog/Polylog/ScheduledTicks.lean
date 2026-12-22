import Polylog.JumpFilter

/-! A list of zero jumps still produces two endpoint observations, including two copies of the unique observation for a length-zero interval. -/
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

noncomputable def schedule (times marks : Word) :=
  let final := WordList.head (WordList.reverse times)
  WordList.cons (Nat.bits 0) (collect keepTime marks times ++ WordList.cons final [])

noncomputable def schedule_machine {a b : Word → Word} (times : PolyComputes a) (marks : PolyComputes b) :
    PolyComputes (fun x => schedule (a x) (b x)) :=
  let final := after (after times WordList.reverse_computes) WordList.head_computes
  let middle := collect_machine keepTime_machine marks times
  let last := WordList.cons_computes final (const_computes [])
  WordList.cons_computes (const_computes _) (middle.append last)

theorem final_index (n : ℕ) :
    WordList.head (WordList.reverse (listKey Nat.bits (List.range (n+1)))) = n.bits := by
  rw [listKey,List.range_succ,List.map_append,List.map_singleton,WordList.reverse_encode,
    List.reverse_append,List.reverse_singleton,List.singleton_append,WordList.encode,
    WordList.head_cons]

variable {V A : Type} [LinearOrder V] (T : Finset V) (B : Finset A)
    (f : ℕ → V × A → ℚ) (b : ℕ) (z : ℚ) (n : ℕ)

theorem schedule_eq :
    let E := changes T B f b z n
    schedule (listKey Nat.bits (List.range (n+1)))
      (setKey (fun v => timeWord (crossing B f b z n v)) T) =
      listKey Nat.bits ((List.range (E.card+2)).map (Motion.tick E n)) := by
  dsimp only
  rw [schedule,final_index,inside_eq,ticks,listKey,listKey,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,WordList.encode_append,WordList.encode_append]
  rfl

end Polylog.Exact.MarkBits
