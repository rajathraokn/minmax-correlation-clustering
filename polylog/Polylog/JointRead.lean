import Polylog.JointResult

/-! Evaluate both projections against the same optimizer output. This step never invokes an optimization machine. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open SparseBits (answer answer_machine namesWord)

noncomputable def readBoth (x : Word) :=
  let a := items x
  let k := context x
  let q := accum x
  combine (answer (pack a k (extractPrefix q))) (answer (pack a k (discardPrefix q)))

noncomputable def readBoth_machine : PolyComputes readBoth :=
  let ask := fun {f : Word → Word} (m : PolyComputes f) =>
    after (pack_computes items_computes context_computes m) answer_machine
  combine_machine (ask (first accum_computes)) (ask (second accum_computes))

variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)
    (k : Var V → Word)

def probes (l : List I) :=
  pairBits (rows k (l.map fun i => (D.coord i).move (slot 0)),rows k (l.map D.q))

theorem readBoth_eq (hk : Function.Injective k) (l : List I) :
    readBoth (pack (Model.vectorCode (Model.coordinates (D,m)))
      (namesWord (Model.packedProblem (D,m)) k) (probes D k l)) =
    Fund.Packed.answerWord (Fund.Packed.store l (D.run m)) := by
  let p := Model.packedProblem (D,m)
  have a := SparseBits.answer_eq p k hk (l.map fun i => (D.coord i).move (slot 0)) (D.primal m)
  have b := SparseBits.answer_eq p k hk (l.map D.q) (D.primal m)
  simp only [readBoth,items_pack,context_pack,accum_pack,probes,extractPrefix_pairBits,
    discardPrefix_pairBits,Model.coordinates]
  dsimp only [p,Model.packedProblem] at a b ⊢
  refine (congrArg₂ combine a b).trans ?_
  rw [← D.primal_run m,← combine_eq]
  simp only [Option.map_map,List.map_map,Function.comp_def,eval_move]
  rfl

end Polylog.Exact.JointBits
