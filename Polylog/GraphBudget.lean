import Polylog.GraphMetric

namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold

noncomputable def costCell (x : Word) :=
  let p := extractPrefix x
  let v := discardPrefix x
  times (positive (items p) (accum p) v)
    (entry (context p) (pairBits (accum p,v)))

noncomputable def costCell_machine : PolyComputes costCell :=
  let g := after extractPrefix_computes items_computes
  let u := after extractPrefix_computes accum_computes
  let i := after extractPrefix_computes context_computes
  let v := discardPrefix_computes
  times_machine (positive_machine g u v) (entry_machine i (u.pair v))

noncomputable def costLine (x : Word) :=
  let p := extractPrefix x
  let i := extractPrefix (accum p)
  atMost (total costCell (pack (items p) i (discardPrefix x)) (discardPrefix (accum p)))
    (times (context p) (mass i))

noncomputable def costLine_machine : PolyComputes costLine :=
  let g := after extractPrefix_computes items_computes
  let b := after extractPrefix_computes context_computes
  let v := after extractPrefix_computes accum_computes
  let i := first v
  let a := pack_computes g i discardPrefix_computes
  atMost_machine (total_machine costCell_machine a (second v)) (times_machine b (mass_machine i))

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard] (hc : Function.Injective c) (full : G.verts = Finset.univ)
include hc full

theorem costCell_eq (i : ℕ) (u v : V) :
    costCell (pairBits (pack (graph c G) i.bits (c u),c v)) =
      row (varKey c) (Aff.times (G.pos u v) (Aff.entry i u v)) := by
  simp only [costCell,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,positive_eq c G hc full,entry_eq c,times_eq]

theorem costLine_eq (B : ℚ) (i : ℕ) (Y : Finset V) (u : V) :
    costLine (pairBits (pack (graph c G) (BinaryRational.encode B)
      (pairBits (i.bits,setKey c Y)),c u)) =
      rows (varKey c) (leRow (Aff.total Y fun v => Aff.times (G.pos u v) (Aff.entry i u v))
        (Aff.times B (Aff.mass i))) := by
  have t := total_eq (varKey c) (f := costCell) (ctx := pack (graph c G) i.bits (c u))
    Y c (fun v => Aff.times (G.pos u v) (Aff.entry i u v))
    (fun v _ => costCell_eq c G hc full i u v)
  simp only [costLine,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,context_pack,
    accum_pack,setKey,listKey,t,mass_eq c,times_eq,atMost_eq]

end Polylog.Exact.Compile
