import Polylog.FlatSize

/-! Use the same query records for solving and retention. Reading them from right to left exactly implements the order of the semantic splice. -/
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

noncomputable def push (x : Word) :=
  let p := context x
  merge (accum x) (context p) (accum p)

noncomputable def push_machine : PolyComputes push :=
  merge_machine accum_computes (after context_computes context_computes)
    (after context_computes accum_computes)

variable {V I : Type} [LinearOrder V] (c : V → Word) (d : I → Word)
    (q : I → Query V) (Z : Finset V) (T : I → Net V)

def payload (i : I) := pack (d i) (JointBits.question c (q i)) (chunk c Z (T i))

theorem push_eq (w : Word) (Y : Finset V) (P : Net V) (i : I) :
    operation push w (chunk c Y P) (payload c d q Z T i) =
      chunk c Y (.join P (q i) Z (T i)) := by
  change push (pack w (payload c d q Z T i) (chunk c Y P)) = _
  simp only [push,payload,accum_pack,context_pack,merge_eq]

theorem fold_eq (w : Word) (Y : Finset V) (P : Net V) (l : List I) :
    (l.map (payload c d q Z T)).reverse.foldl (operation push w) (chunk c Y P) =
      chunk c Y (Net.splice q Z T P l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,
      push_eq,Net.splice]

theorem partial_eq (w : Word) (Y : Finset V) (P : Net V) (l : List I) (j : ℕ) :
    ((l.map (payload c d q Z T)).reverse.take j).foldl (operation push w) (chunk c Y P) =
      chunk c Y (Net.splice q Z T P (l.drop (l.length - j))) := by
  rw [List.take_reverse,List.length_map,← List.map_drop,fold_eq]

end Polylog.Exact.FlatNet
