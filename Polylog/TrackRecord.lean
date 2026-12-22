import Polylog.TrackClock

/-! Each forest record and its saved answer determine the exact clock and domain used by the epoch selector. -/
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

noncomputable def observe (x : Word) :=
  let env := context x
  let y := extractPrefix env
  let ids := identifiers (discardPrefix env)
  pairBits (score (items x) (cross y (cross ids y)) (accum x),y)

noncomputable def observe_machine : PolyComputes observe :=
  let y := first context_computes
  let ids := after (second context_computes) identifiers_machine
  let keys := cross_machine y (cross_machine ids y)
  (score_machine items_computes keys accum_computes).pair y

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

omit [DecidableRel G.hard] in
theorem observe_eq (i : ℕ) :
    observe (pack (setKey node (Finset.univ : Finset V))
      (changing S t p i) (answerWord (store (axes V) (S.allAnswers t p i)))) =
      EpochBits.observation node (S.run t p).stream.clock S.Y i := by
  have unique : (t.pairOrder F).Nodup := List.nodup_dedup _
  have e := activeScore_eq node node_injective (S.allAnswers t p i)
    (t.form p) (S.Y i) (t.pairOrder F) (S.nets t F i) (t.covers p) unique
  simp only [observe,items_pack,context_pack,accum_pack,changing,extractPrefix_pairBits,
    discardPrefix_pairBits]
  rw [JointBits.names_eq node (duo node node) (t.form p) (S.Y i) (t.pairOrder F)
    (S.nets t F i),e]
  rfl

end Polylog.Exact.TrackBits
