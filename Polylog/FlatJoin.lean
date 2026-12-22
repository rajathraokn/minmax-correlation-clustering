import Polylog.FlatOffset

/-! The old list has length 2s + 1. Dropping its low binary digit yields s, so no extra subtree sizes or counters travel with the data. -/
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

noncomputable def nextBlock (w : Word) :=
  add (UnaryResources.lengthBits (Unary.count w)).tail (Nat.bits 1)

noncomputable def next_machine : PolyComputes nextBlock :=
  let n := after Unary.count_machine UnaryResources.lengthBits_computes
  NatOps.add (after n WordOperations.tail_computes) (const_computes (Nat.bits 1))

noncomputable def merge (w q z : Word) :=
  let j := nextBlock w
  w ++ WordList.cons (edgeWord (Nat.bits 0) j q) (walk shiftOne j z)

noncomputable def merge_machine {a b k : Word → Word}
    (w : PolyComputes a) (q : PolyComputes b) (z : PolyComputes k) :
    PolyComputes (fun x => merge (a x) (b x) (k x)) :=
  let j := after w next_machine
  let e := edgeWord_machine (const_computes (Nat.bits 0)) j q
  w.append (WordList.cons_computes e (walk_machine shiftOne_machine j z))

variable {V : Type} [LinearOrder V] (c : V → Word)

theorem next_eq (Y : Finset V) (T : Net V) :
    nextBlock (chunk c Y T) = (1 + T.size).bits := by
  rw [nextBlock,chunk,listKey,Unary.count_eq,UnaryResources.lengthBits_eq,List.length_replicate,
    List.length_map,Net.length,Nat.bit1_bits,List.tail_cons,add_eq,Nat.add_comm]

theorem merge_eq (Y Z : Finset V) (T : Net V) (q : Query V) (U : Net V) :
    merge (chunk c Y T) (JointBits.question c q) (chunk c Z U) =
      chunk c Y (.join T q Z U) := by
  simp only [merge,next_eq,walk_eq_shift]
  simp only [chunk,Net.emit,listKey,List.map_append,List.map_cons,WordList.encode_append,
    WordList.encode,clause,JointBits.question,edgeWord]

end Polylog.Exact.FlatNet
