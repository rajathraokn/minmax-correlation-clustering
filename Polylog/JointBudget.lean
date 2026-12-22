import Polylog.MetricRows

/-! The shared matrix is boxed over all vertices. Only current vertices pay for its positive edges. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

def unitCell (x : Word) :=
  let v := entry (Nat.bits 0) (discardPrefix x)
  atMost zeroRow v ++ atMost v oneRow

noncomputable def unitCell_machine : PolyComputes unitCell :=
  let v := entry_machine (const_computes (Nat.bits 0)) discardPrefix_computes
  (atMost_machine (const_computes zeroRow) v).append (atMost_machine v (const_computes oneRow))

noncomputable def payLine (x : Word) :=
  let p := extractPrefix x
  atMost (Compile.total costCell (pack (items p) (Nat.bits 0) (discardPrefix x)) (accum p))
    (literal (context p))

noncomputable def payLine_machine : PolyComputes payLine :=
  let g := after extractPrefix_computes items_computes
  let b := after extractPrefix_computes context_computes
  let y := after extractPrefix_computes accum_computes
  let a := pack_computes g (const_computes (Nat.bits 0)) discardPrefix_computes
  atMost_machine (total_machine costCell_machine a y) (literal_machine b)

variable {V J : Type} [LinearOrder V] [Fintype V] (c : V → Word) (A : Form V J)
    [DecidableRel A.G.hard] (Y : Finset V)

omit [LinearOrder V] [Fintype V] in
theorem unitCell_eq (u v : V) :
    unitCell (pairBits ([],pairBits (c u,c v))) = rows (varKey c)
      (leRow (Aff.lit 0) (Aff.entry 0 u v) ++ leRow (Aff.entry 0 u v) (Aff.lit 1)) := by
  simp only [unitCell,discardPrefix_pairBits,zeroRow,oneRow,entry_eq c,literal_eq (varKey c),
    atMost_eq,append_rows]

def environment := pack (graph c A.G) (BinaryRational.encode A.B) (setKey c Y)

variable (hc : Function.Injective c) (full : A.G.verts = Finset.univ)
include hc full

theorem payLine_eq (u : V) :
    payLine (pairBits (environment c A Y,c u)) =
      rows (varKey c) (leRow (Aff.total Y fun v => Aff.times (A.G.pos u v) (Aff.entry 0 u v))
        (Aff.lit A.B)) := by
  have t := total_eq (varKey c) (f := costCell) (ctx := pack (graph c A.G) (Nat.bits 0) (c u))
    Y c (fun v => Aff.times (A.G.pos u v) (Aff.entry 0 u v))
    (fun v _ => costCell_eq c A.G hc full 0 u v)
  simp only [payLine,environment,extractPrefix_pairBits,discardPrefix_pairBits,items_pack,
    context_pack,accum_pack,setKey,listKey,t,literal_eq (varKey c),atMost_eq]

theorem payment_eq :
    collect payLine (environment c A Y) (setKey c Y) = rows (varKey c)
      (each Y fun u =>
        leRow (Aff.total Y fun v => Aff.times (A.G.pos u v) (Aff.entry 0 u v)) (Aff.lit A.B)) :=
  each_eq (varKey c) Y c _ (fun u _ => payLine_eq c A Y hc full u)

end Polylog.Exact.JointBits
