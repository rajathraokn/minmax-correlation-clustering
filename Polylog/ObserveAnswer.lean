import Polylog.ObserveRows

/-! The failure tag is tested before exposing any of the values.
A successful response to an empty request is the one-bit word [true]. -/
namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Polylog.Exact.Dense
attribute [local irreducible] WordList.mapWith
open WordList.Fold

noncomputable def answer (u : Word) :=
  if decide (items u = []) then [] else
    true :: WordList.mapWith evaluate (pairBits (pairBits (context u,(items u).tail),accum u))

noncomputable def answer_machine : PolyComputes answer :=
  let a := after items_computes isEmpty_computes
  let ctx := context_computes.pair (after items_computes WordOperations.tail_computes)
  let vals := after (ctx.pair accum_computes) (WordList.mapWith_computes evaluate_machine)
  a.cond (const_computes []) (after vals (WordOperations.prefix_computes true))

variable (p : Instance) (k : Var p.V → Word) (inj : Function.Injective k)
include inj

theorem answer_eq (rs : Rows p.V) (x : Option (p.K → ℚ)) :
    answer (pack (Model.vectorCode (x.map fun f => (orderKeys (p.D.dataRows p.m)).map f))
      (namesWord p k) (rows k rs)) =
    Model.vectorCode (x.map fun f => rs.map (Aff.eval (decode (p.D.dataRows p.m) f))) := by
  cases x with
  | none => simp [answer,items_pack,Model.vectorCode,WordList.Find.optionEncode]
  | some x =>
    simp only [answer,Model.vectorCode,Option.map_some,WordList.Find.optionEncode,items_pack,
      context_pack,accum_pack,List.tail_cons,encoded_vector p]
    simp [evaluate_all p k inj]

end Polylog.Exact.SparseBits
