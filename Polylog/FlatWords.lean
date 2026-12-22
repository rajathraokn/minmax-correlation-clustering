import Polylog.JointHistorySpec

/-! A retained network is its flat clause list. Only the leading base clause changes when the head domain grows. -/
namespace Polylog.Exact.FlatNet
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Net Query Clause)
open ScaleInput (add add_eq)
open BinaryArithmetic
open WordList.Fold

def baseWord (i s : Word) := pairBits ([true],pairBits (i,s))

def edgeWord (i j q : Word) := pairBits ([false],pairBits (pairBits (i,j),q))

noncomputable def baseWord_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => baseWord (f x) (g x)) :=
  (const_computes [true]).pair (a.pair b)

noncomputable def edgeWord_machine {f g h : Word → Word}
    (i : PolyComputes f) (j : PolyComputes g) (q : PolyComputes h) :
    PolyComputes (fun x => edgeWord (f x) (g x) (h x)) :=
  (const_computes [false]).pair ((i.pair j).pair q)

def shiftOne (x : Word) :=
  let d := extractPrefix x
  let r := discardPrefix x
  let a := extractPrefix (discardPrefix r)
  let b := discardPrefix (discardPrefix r)
  if (extractPrefix r).head?.getD false then baseWord (add a d) b
    else edgeWord (add (extractPrefix a) d) (add (discardPrefix a) d) b

noncomputable def shiftOne_machine : PolyComputes shiftOne :=
  let d := extractPrefix_computes
  let r := discardPrefix_computes
  let a := first (second r)
  let b := second (second r)
  let test := after (first r) head_computes
  test.cond (baseWord_machine (NatOps.add a d) b)
    (edgeWord_machine (NatOps.add (first a) d) (NatOps.add (second a) d) b)

def fresh (s : Word) := WordList.cons (baseWord (Nat.bits 0) s) []

noncomputable def fresh_machine : PolyComputes fresh :=
  WordList.cons_computes (baseWord_machine (const_computes (Nat.bits 0)) id_computes)
    (const_computes [])

def resize (s w : Word) := fresh s ++ WordList.tail w

noncomputable def resize_machine {f g : Word → Word} (s : PolyComputes f) (w : PolyComputes g) :
    PolyComputes (fun x => resize (f x) (g x)) :=
  (after s fresh_machine).append (after w WordList.tail_computes)

end Polylog.Exact.FlatNet
