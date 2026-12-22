import Polylog.LevelEnds

/-! The first packet list supplies the identifiers throughout the level. The final saved answer supplies the success bit used by the semantic algorithm. -/
namespace Polylog.Exact.LevelBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open JointBits (axis_eq axesWord axesWord_eq axesWord_machine readPair readPair_machine vector_eq)
open Fund.Packed (Axis axes vector arrayWord answerWord store pairs mask entryWord bufferWord)
open JointBits (metric project project_machine project_eq)
open MarkBits (timeWord crossing columns)
open WordList.Fold

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

noncomputable def points (all answers : Word) :=
  walk firstPoint (axesWord all) answers

noncomputable def points_machine {a b : Word → Word} (all : PolyComputes a) (answers : PolyComputes b) :
    PolyComputes (fun x => points (a x) (b x)) :=
  walk_machine firstPoint_machine (after all axesWord_machine) answers

omit [DecidableRel G.hard] in
theorem points_eq :
    points (setKey node (Finset.univ : Finset V)) (batchWord (S.batch t p)) =
      pathWord (S.freeze t p) := by
  rw [points,axesWord_eq,Samples.batch,JointBits.batch_eq]
  exact walk_eq (List.range (S.N+1))
    (fun i => answerWord (store (axes V) (S.allAnswers t p i)))
    (fun i => vectorWord (axes V) (Shared.LP.result (S.allAnswers t p i)).1)
    (fun i _ => firstPoint_eq (axes V) (duo node (duo (duo node node) node)) _)

omit [DecidableRel G.hard] in
theorem live_eq :
    (finalWord (batchWord (S.batch t p))).head?.getD false = (S.answer t p).isSome := by
  rw [Samples.batch,JointBits.batch_eq,finalWord_eq,present]
  rfl

theorem keys_eq :
    identifiers (discardPrefix (initial (discardPrefix (sequenceInput S t p)))) =
      listKey (duo node node) ((t.pairOrder F).map Subtype.val) := by
  rw [sequenceInput,discardPrefix_pairBits,initial_eq,changing,discardPrefix_pairBits,
    JointBits.names_eq node (duo node node) (t.form p) (S.Y 0) (t.pairOrder F) (S.nets t F 0)]
  rfl

end Polylog.Exact.LevelBits
