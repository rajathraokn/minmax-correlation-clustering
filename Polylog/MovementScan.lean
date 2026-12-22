import Polylog.ScheduledTicks

/-! Read the parameters, timed vectors and active columns. The scan records one optional index per vertex and keeps the original data for sampling. -/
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

noncomputable def prepare (x : Word) :=
  let v := accum x
  let cfg := context x
  let bound := limit (extractPrefix cfg) (discardPrefix cfg)
  let marks := walk earliest (pairBits (bound,v)) (items x)
  let data := accum v
  pack (WordList.Indices.run data) marks data

noncomputable def prepare_machine : PolyComputes prepare :=
  let cfg := context_computes
  let bound := limit_machine (first cfg) (second cfg)
  let v := accum_computes
  let marks := walk_machine earliest_machine (bound.pair v) items_computes
  let data := after v accum_computes
  pack_computes (after data WordList.Indices.run_computes) marks data

variable {V A : Type} [LinearOrder V] {f : ℕ → V × A → ℚ} (r : Reader V A f)
    (T : Finset V) (cols : List A) (b : ℕ) (z : ℚ) (n : ℕ)

def Reader.input :=
  pack (setKey r.vertex T) (pairBits (BinaryRational.encode b,BinaryRational.encode z))
    (pack r.keys (listKey r.column cols) (listKey r.entries (List.range (n+1))))

variable [DecidableEq A] (unique : cols.Nodup)
include unique

theorem prepare_eq :
    prepare (r.input T cols b z n) =
      pack (listKey Nat.bits (List.range (n+1)))
        (setKey (fun v => timeWord (crossing cols.toFinset f b z n v)) T)
        (listKey r.entries (List.range (n+1))) := by
  have ids : WordList.Indices.run (listKey r.entries (List.range (n+1))) =
      listKey Nat.bits (List.range (n+1)) := by
    rw [listKey,WordList.Indices.run_encode,List.length_map,List.length_range,listKey]
  have e := earliest_list r cols b z n unique T
  unfold Reader.params at e
  simp only [prepare,Reader.input,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,limit_eq,ids,e]

end Polylog.Exact.MarkBits
