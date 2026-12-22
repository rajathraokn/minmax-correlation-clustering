import Polylog.EpochWord
import Polylog.BufferWord

/-! Read one raw membership bit per vertex. A selected vertex pays for its own word and the rest of the bit mask only shrinks. -/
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

def testHead (a w : Word) :=
  if (extractPrefix a).head?.getD false then WordList.cons w [] else []

def moveOne (x : Word) :=
  let a := accum x
  pairBits ((extractPrefix a).tail,discardPrefix a ++ testHead a (context x))

noncomputable def moveOne_machine : PolyComputes moveOne :=
  let a := accum_computes
  let bit := after (first a) head_computes
  let add := WordList.cons_computes context_computes (const_computes [])
  let out := (second a).append (bit.cond add (const_computes []))
  (after (first a) WordOperations.tail_computes).pair out

theorem step_eq (bs a w : Word) :
    operation moveOne [] (pairBits (bs,a)) w =
      pairBits (bs.tail,a ++ if bs.head?.getD false then WordList.cons w [] else []) := by
  change moveOne (pack [] w (pairBits (bs,a))) = _
  simp only [moveOne,testHead,accum_pack,context_pack,extractPrefix_pairBits,discardPrefix_pairBits]

theorem prefix_bound (l : List Word) (bs a : Word) :
    (l.foldl (operation moveOne []) (pairBits (bs,a))).length ≤
      (pairBits (bs,a)).length + (WordList.encode l).length := by
  induction l generalizing bs a with
  | nil => simp
  | cons w l ih =>
    rw [List.foldl_cons,step_eq,WordList.encode,WordList.length_cons]
    refine (ih _ _).trans ?_
    simp only [pairBits_length,List.length_append,List.length_tail]
    split <;> simp only [WordList.length_cons,List.length_nil] <;> omega

variable {V : Type} (c : V → Word) (p : V → Bool)

theorem filtered (l : List V) (a : Word) :
    (l.map c).foldl (operation moveOne []) (pairBits (l.map p,a)) =
      pairBits ([],a ++ listKey c (l.filter p)) := by
  induction l generalizing a with
  | nil => simp [listKey,WordList.encode]
  | cons v l ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons,step_eq,List.tail_cons,ih]
    by_cases h : p v = true
    · simp only [List.head?_cons,Option.getD_some,h,ite_true,List.filter_cons_of_pos h,
        List.append_assoc]
      have eq : WordList.cons (c v) [] ++ listKey c (l.filter p) =
          listKey c (v :: l.filter p) := by
        change WordList.encode [c v] ++ WordList.encode _ = _
        rw [← WordList.encode_append]
        rfl
      rw [eq]
    · simp only [List.head?_cons,Option.getD_some,h,Bool.false_eq_true,ite_false,List.append_nil,
        List.filter_cons_of_neg h]

end Polylog.Exact.TrackBits
