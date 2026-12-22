import Polylog.GridRange

/-! Form every tangent by one nested pass over paired rows and slopes.
The raw term order is preserved, including all zero factors. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open BinaryRational (mulWords mulWords_pair mulWords_computes)

def single (x : Word) : Word :=
  let a := discardPrefix x
  let xy := extractPrefix x
  minus (minus (times (mulWords (pairBits (BinaryRational.encode 2,a))) (extractPrefix xy))
    (literal (mulWords (pairBits (a,a))))) (discardPrefix xy)

noncomputable def single_machine : PolyComputes single :=
  let a := discardPrefix_computes
  let twice := after ((const_computes (BinaryRational.encode 2)).pair a) mulWords_computes
  let sq := after (a.pair a) mulWords_computes
  let scaled := times_machine twice (first extractPrefix_computes)
  minus_machine (minus_machine scaled (literal_machine sq)) (second extractPrefix_computes)

variable {V I : Type} [DecidableEq I] (D : Model V I) (k : Var V → Word)

def couple (i : I) := pairBits (row k ((D.coord i).move (slot 0)),row k (D.q i))

theorem single_eq (i : I) (a : ℚ) :
    single (pairBits (couple D k i,BinaryRational.encode a)) =
    row k (((((D.coord i).move (slot 0)).times (2*a)).sub (Aff.lit (a^2))).sub (D.q i)) := by
  rw [single,couple]
  simp only [discardPrefix_pairBits,extractPrefix_pairBits,mulWords_pair,times_eq,
    literal_eq k,minus_eq,pow_two]

def batch (x : Word) := walk single (discardPrefix x) (extractPrefix x)

noncomputable def batch_machine : PolyComputes batch :=
  walk_machine single_machine discardPrefix_computes extractPrefix_computes

theorem batch_eq (m : ℕ) (i : I) :
    batch (pairBits (grid (List.replicate m true),couple D k i)) =
      rows k ((List.range (m+1)).flatMap (D.tangent m i)) := by
  rw [batch,extractPrefix_pairBits,discardPrefix_pairBits,grid_eq,rows]
  have t : D.tangent m i = fun j : ℕ =>
      [(((D.coord i).move (slot 0)).times (2*((j:ℚ)/m)) |>.sub (Aff.lit (((j:ℚ)/m)^2))).sub (D.q i)] := rfl
  simp only [walk,WordList.mapWith_encode,List.map_map,Function.comp_def,single_eq,
    t,← List.map_eq_flatMap]

noncomputable def tangents (u w : Word) := collect batch (grid u) w

noncomputable def tangents_machine {f g : Word → Word} (a : PolyComputes f) (b : PolyComputes g) :
    PolyComputes (fun x => tangents (f x) (g x)) :=
  collect_machine batch_machine (after a grid_machine) b

theorem tangents_eq (m : ℕ) :
    tangents (List.replicate m true) (WordList.encode (D.order.map (couple D k))) =
      rows k (D.order.flatMap fun i => (List.range (m+1)).flatMap (D.tangent m i)) :=
  collect_eq D.order (couple D k) (row k) (fun i => (List.range (m+1)).flatMap (D.tangent m i))
    (fun i _ => batch_eq D k m i)

end Polylog.Exact.Compile
