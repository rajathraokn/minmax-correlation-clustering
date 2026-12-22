import Polylog.SlotAddress

namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith

def shiftTerm (x : Word) :=
  pairBits (relocate (extractPrefix x) (extractPrefix (discardPrefix x)),
    discardPrefix (discardPrefix x))

noncomputable def shiftTerm_machine : PolyComputes shiftTerm :=
  (relocate_machine extractPrefix_computes (first discardPrefix_computes)).pair
    (second discardPrefix_computes)

def shiftRow (x : Word) :=
  pairBits (walk shiftTerm (extractPrefix x) (extractPrefix (discardPrefix x)),
    discardPrefix (discardPrefix x))

noncomputable def shiftRow_machine : PolyComputes shiftRow :=
  (walk_machine shiftTerm_machine extractPrefix_computes (first discardPrefix_computes)).pair
    (second discardPrefix_computes)

variable {V : Type} (c : V → Word) (k : ℕ)

theorem shiftRow_eq (r : Aff V) :
    shiftRow (pairBits (k.bits,row (varKey c) r)) =
      row (varKey c) (r.move (slot k)) := by
  simp only [shiftRow,shiftTerm,walk,row,terms,term,extractPrefix_pairBits,discardPrefix_pairBits,
    WordList.mapWith_encode,List.map_map,Function.comp_def,relocate_eq,Aff.move]

theorem shiftRows_eq (rs : Rows V) :
    walk shiftRow k.bits (rows (varKey c) rs) =
      rows (varKey c) (move (slot k) rs) := by
  simp only [rows,move,walk,WordList.mapWith_encode,List.map_map,Function.comp_def,shiftRow_eq]

end Polylog.Exact.JointBits
