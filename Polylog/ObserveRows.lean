import Polylog.Observe

namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Polylog.Exact.Dense
attribute [local irreducible] WordList.mapWith

noncomputable def evaluate (u : Word) :=
  BinaryRational.addWords (pairBits (discardPrefix (discardPrefix u),
    RationalArray.dotListsWords (pairBits
      (expand (pairBits (extractPrefix (extractPrefix u),discardPrefix u)),
       discardPrefix (extractPrefix u)))))

noncomputable def evaluate_machine : PolyComputes evaluate :=
  let keys := after extractPrefix_computes extractPrefix_computes
  let rhs := after discardPrefix_computes discardPrefix_computes
  let coeff := after (keys.pair discardPrefix_computes) expand_machine
  let vec := after extractPrefix_computes discardPrefix_computes
  let dot := after (coeff.pair vec) RationalArray.dotListsWords_computes
  let result := after (rhs.pair dot) BinaryRational.addWords_computes
  result

variable (p : Instance) (k : Var p.V → Word) (inj : Function.Injective k)

def namesWord := WordList.encode ((vars p).map k)

include inj

theorem evaluate_eq (x : p.K → ℚ) (r : Aff p.V) :
    evaluate (pairBits (pairBits (namesWord p k,vector p.e x),row k r)) =
      BinaryRational.encode (Aff.eval (decode (p.D.dataRows p.m) x) r) := by
  simp only [evaluate,namesWord,extractPrefix_pairBits,discardPrefix_pairBits,price_eq p k inj,
    entries,dot_vector]
  rw [row,discardPrefix_pairBits,BinaryRational.addWords_pair,decoded_eval]

theorem evaluate_all (x : p.K → ℚ) (rs : Rows p.V) :
    WordList.mapWith evaluate (pairBits (pairBits (namesWord p k,vector p.e x),rows k rs)) =
      RationalArray.encode (rs.map (Aff.eval (decode (p.D.dataRows p.m) x))) := by
  rw [rows,WordList.mapWith_encode,RationalArray.encode]
  simp only [List.map_map,Function.comp_def,evaluate_eq p k inj]

end Polylog.Exact.SparseBits
