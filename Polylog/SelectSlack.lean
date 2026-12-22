import Polylog.BufferStart

/-! Read the requested coordinates of a stored vector in order. A clock sums only the specified distinct entries. -/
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

noncomputable def readAxis (x : Word) :=
  let env := extractPrefix x
  readPair (extractPrefix env) (discardPrefix env) (discardPrefix x)

noncomputable def readAxis_machine : PolyComputes readAxis :=
  let env := extractPrefix_computes
  readPair_machine (first env) (second env) discardPrefix_computes

noncomputable def restrictVector (all data keys : Word) :=
  walk readAxis (pairBits (axesWord all,data)) keys

noncomputable def restrictVector_machine {a b d : Word → Word}
    (all : PolyComputes a) (data : PolyComputes b) (keys : PolyComputes d) :
    PolyComputes (fun x => restrictVector (a x) (b x) (d x)) :=
  walk_machine readAxis_machine ((after all axesWord_machine).pair data) keys

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (hc : Function.Injective c)
    (x : Axis V → ℚ) (l : List (Axis V))
include hc

theorem restrictVector_eq :
    restrictVector (setKey c Finset.univ) (arrayWord (Fund.Packed.vector (axes V) x).data)
      (listKey (duo c (duo (duo c c) c)) l) =
      arrayWord (Fund.Packed.vector l x).data := by
  rw [restrictVector,vector_eq l x,RationalArray.encode,List.map_map]
  refine walk_eq l (duo c (duo (duo c c) c)) (BinaryRational.encode ∘ x) ?_
  intro p _
  simp only [readAxis,extractPrefix_pairBits,discardPrefix_pairBits,Function.comp_apply]
  exact axis_eq c hc x p

theorem restrictClock_eq (unique : l.Nodup) :
    clockWords (restrictVector (setKey c Finset.univ)
      (arrayWord (Fund.Packed.vector (axes V) x).data)
      (listKey (duo c (duo (duo c c) c)) l)) =
      BinaryRational.encode (Grid.value l.toFinset x) := by
  rw [restrictVector_eq c hc]
  exact clock_value l unique x

end Polylog.Exact.TrackBits
