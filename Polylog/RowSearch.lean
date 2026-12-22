import Polylog.RowTest

/-! The reader interface isolates the two array layouts. For a fixed row the probe needs the entry at time zero and one current entry. -/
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

open JointBits (readPair)

structure Reader (V A : Type) (f : ℕ → V × A → ℚ) where
  vertex : V → Word
  column : A → Word
  keys : Word
  entries : ℕ → Word
  correct : ∀ i v a, readPair keys (entries i) (pairBits (vertex v,column a)) =
    BinaryRational.encode (f i (v,a))

noncomputable def probe (x : Word) :=
  let env := extractPrefix x
  let args := extractPrefix env
  let view := discardPrefix args
  let data := accum view
  let frames := pairBits (readTime (discardPrefix x) data,readTime (Nat.bits 0) data)
  above (extractPrefix args)
    (rowSum (discardPrefix env) (items view) frames (context view))

noncomputable def probe_machine : PolyComputes (fun x => [probe x]) :=
  let env := extractPrefix_computes
  let args := first env
  let view := second args
  let data := after view accum_computes
  let frames := (readTime_machine discardPrefix_computes data).pair
    (readTime_machine (const_computes (Nat.bits 0)) data)
  let amount := rowSum_machine (second env) (after view items_computes) frames
    (after view context_computes)
  above_machine (first args) amount

variable {V A : Type} {f : ℕ → V × A → ℚ} (r : Reader V A f)
    (cols : List A) (b : ℕ) (z : ℚ) (n : ℕ)

def Reader.params :=
  pairBits (BinaryRational.encode ((b:ℚ)*z^2/10000),
    pack r.keys (listKey r.column cols) (listKey r.entries (List.range (n+1))))

variable [DecidableEq A] (unique : cols.Nodup)
include unique

theorem probe_eq (v : V) {i : ℕ} (h : i ≤ n) :
    probe (pairBits (pairBits (r.params cols b z n,r.vertex v),i.bits)) =
      hit cols.toFinset f b z v i := by
  have e := rowSum_eq (r.vertex v) r.keys (r.entries i) (r.entries 0)
    r.column cols (fun a => f i (v,a)) (fun a => f 0 (v,a)) unique
    (fun a _ => r.correct i v a) (fun a _ => r.correct 0 v a)
  simp only [probe,Reader.params,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,readTime_eq _ h,readTime_eq _ (Nat.zero_le n),e,above_eq,hit]

end Polylog.Exact.MarkBits
