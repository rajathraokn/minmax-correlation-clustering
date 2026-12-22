import Polylog.TrackOffset

/-! A stable suffix on arbitrary payloads uses one pass comparing each binary index with the common cutoff. It retains the cutoff itself. -/
namespace Polylog.Exact.TrackBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open Fund.Packed.Numeric (clockWords clock_machine clock_value)
open WordList.Fold

open BinaryArithmetic (value value_bits)

def sliceCell (x : Word) :=
  if decide (value (items x) ≤ value (accum x)) then WordList.cons (context x) [] else []

noncomputable def sliceCell_machine : PolyComputes sliceCell :=
  let keep := WordList.cons_computes context_computes (const_computes [])
  (NatOps.le items_computes accum_computes).cond keep (const_computes [])

noncomputable def slice (s xs : Word) := collect sliceCell s (JointBits.numbered xs)

noncomputable def slice_machine {a b : Word → Word} (s : PolyComputes a) (l : PolyComputes b) :
    PolyComputes (fun x => slice (a x) (b x)) :=
  collect_machine sliceCell_machine s (after l JointBits.numbered_machine)

theorem number_range (f : ℕ → Word) (n : ℕ) :
    JointBits.numbered (listKey f (List.range n)) =
      listKey (fun i => pairBits (f i,i.bits)) (List.range n) := by
  rw [JointBits.numbered,listKey,WordList.Indices.run_encode,List.length_map,List.length_range]
  exact zip_same (List.range n) f Nat.bits

def atLeast (s i : ℕ) := if s ≤ i then [i] else []

theorem atLeast_range (s n : ℕ) :
    (List.range n).flatMap (atLeast s) = (List.range (n-s)).map (s+·) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih]
    by_cases h : s ≤ n
    · rw [show n+1-s = n-s+1 by omega,List.range_succ,List.map_append]
      simp [atLeast,h,Nat.add_sub_of_le h]
    · rw [show n+1-s = 0 by omega,show n-s = 0 by omega]
      simp [atLeast,h]

theorem slice_eq (f : ℕ → Word) {s n : ℕ} (h : s ≤ n) :
    slice s.bits (listKey f (List.range (n+1))) =
      listKey (fun i => f (s+i)) (List.range (n-s+1)) := by
  rw [slice,number_range]
  have drop := collect_eq (f := sliceCell) (c := s.bits) (List.range (n+1))
    (fun i => pairBits (f i,i.bits)) f (atLeast s) (by
      intro i _
      change sliceCell (pack s.bits (f i) i.bits) = _
      simp only [sliceCell,items_pack,accum_pack,context_pack,value_bits,decide_eq_true_eq,atLeast]
      split <;> rfl)
  rw [atLeast_range,show n+1-s = n-s+1 by omega,List.map_map] at drop
  exact drop

end Polylog.Exact.TrackBits
