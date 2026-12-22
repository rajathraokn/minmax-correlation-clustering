import Polylog.JointHeader

namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

def compareCell (x : Word) :=
  let p := extractPrefix x
  let v := discardPrefix x
  atMost (times (discardPrefix p) (entry (extractPrefix p) v)) (entry (Nat.bits 0) v)

noncomputable def compareCell_machine : PolyComputes compareCell :=
  let v := discardPrefix_computes
  let q := times_machine (second extractPrefix_computes)
    (entry_machine (first extractPrefix_computes) v)
  atMost_machine q (entry_machine (const_computes (Nat.bits 0)) v)

noncomputable def compareRows (all j e : Word) :=
  collect compareCell (pairBits (j,scale 128 e)) (cross all all)

noncomputable def compareRows_machine {a b k : Word → Word}
    (all : PolyComputes a) (j : PolyComputes b) (e : PolyComputes k) :
    PolyComputes (fun x => compareRows (a x) (b x) (k x)) :=
  collect_machine compareCell_machine (j.pair (scale_machine 128 e)) (cross_machine all all)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word)

theorem compareRows_eq (j : ℕ) (e : ℚ) :
    compareRows (setKey c Finset.univ) j.bits (BinaryRational.encode e) =
      rows (varKey c) (each Finset.univ fun u => each Finset.univ fun v =>
        leRow (Aff.times (128*e) (Aff.entry j u v)) (Aff.entry 0 u v)) := by
  rw [compareRows,scale_eq]
  refine span2 c (f := compareCell) (ctx := pairBits (j.bits,BinaryRational.encode (128*e)))
    Finset.univ Finset.univ
    (fun u v => leRow (Aff.times (128*e) (Aff.entry j u v)) (Aff.entry 0 u v)) ?_
  intro u v
  simp only [compareCell,extractPrefix_pairBits,discardPrefix_pairBits,entry_eq c,times_eq,atMost_eq]

end Polylog.Exact.JointBits
