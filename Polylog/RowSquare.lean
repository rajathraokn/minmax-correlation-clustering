import Polylog.TickOrder

/-! The same squared-row computation works for an ordinary matrix or a joint vector by changing the column names. -/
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

open JointBits (readPair readPair_machine mul mul_eq mul_machine)
open Fund.Packed.Numeric (sub sub_machine sumWords sum_machine sum_correct scalars)

noncomputable def squareCell (x : Word) :=
  let env := extractPrefix x
  let key := pairBits (items env,discardPrefix x)
  let m := accum env
  let a := readPair (context env) (extractPrefix m) key
  let b := readPair (context env) (discardPrefix m) key
  let diff := sub (pairBits (a,b))
  mul diff diff

noncomputable def squareCell_machine : PolyComputes squareCell :=
  let env := extractPrefix_computes
  let key := (after env items_computes).pair discardPrefix_computes
  let ids := after env context_computes
  let m := after env accum_computes
  let a := readPair_machine ids (first m) key
  let b := readPair_machine ids (second m) key
  let diff := after (a.pair b) sub_machine
  mul_machine diff diff

noncomputable def rowSum (v ids data cols : Word) :=
  sumWords (walk squareCell (pack v ids data) cols)

noncomputable def rowSum_machine {a b d e : Word → Word}
    (v : PolyComputes a) (ids : PolyComputes b) (data : PolyComputes d) (cols : PolyComputes e) :
    PolyComputes (fun x => rowSum (a x) (b x) (d x) (e x)) :=
  let m := after (walk_machine squareCell_machine (pack_computes v ids data) cols) sum_machine
  m

variable {A : Type} [DecidableEq A] (v ids cur base : Word) (d : A → Word) (cols : List A) (f g : A → ℚ)

theorem rowSum_eq (unique : cols.Nodup)
    (now : ∀ a ∈ cols, readPair ids cur (pairBits (v,d a)) = BinaryRational.encode (f a))
    (old : ∀ a ∈ cols, readPair ids base (pairBits (v,d a)) = BinaryRational.encode (g a)) :
    rowSum v ids (pairBits (cur,base)) (listKey d cols) =
      BinaryRational.encode (∑ a ∈ cols.toFinset, (f a - g a)^2) := by
  let val (a : A) := (f a - g a)^2
  have eq : walk squareCell (pack v ids (pairBits (cur,base))) (listKey d cols) =
      scalars (cols.map val) := by
    rw [scalars,List.map_map]
    refine walk_eq cols d (Fund.Packed.rational ∘ val) ?_
    intro a ha
    simp only [squareCell,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
      context_pack,accum_pack,now a ha,old a ha,BinaryRational.subWords_pair,mul_eq,
      Function.comp_apply,Fund.Packed.rational_eq,val,sq]
  rw [rowSum,eq,sum_correct,Fund.Packed.rational_eq,List.sum_toFinset val unique]

end Polylog.Exact.MarkBits
