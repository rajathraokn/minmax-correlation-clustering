import Polylog.LevelSeries

/-! Read the baseline domain and scale from the old frozen header. Use the query order already present in the first record. -/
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

def roster (seq : Word) :=
  let env := extractPrefix seq
  let all := vertices (items env)
  let ids := identifiers (discardPrefix (initial (discardPrefix seq)))
  pack all ids (context (accum env))

noncomputable def roster_machine : PolyComputes roster :=
  let env := extractPrefix_computes
  let all := after (after env items_computes) vertices_machine
  let ids := after (second (after discardPrefix_computes initial_machine)) identifiers_machine
  pack_computes all ids (after (after env accum_computes) context_computes)

def baseline (seq : Word) := items (accum (extractPrefix seq))

noncomputable def baseline_machine : PolyComputes baseline :=
  let m := after (after extractPrefix_computes accum_computes) items_computes
  m

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

def info :=
  pack (setKey node (Finset.univ : Finset V))
    (listKey (duo node node) ((t.pairOrder F).map Subtype.val))
    (BinaryRational.encode (t.form p).E)

theorem roster_eq (full : G.verts = Finset.univ) :
    roster (sequenceInput S t p) = info t p := by
  rw [roster,keys_eq]
  simp only [sequenceInput,extractPrefix_pairBits,common,items_pack,vertices_eq,
    full,accum_pack,JointBits.frozen,context_pack,info]

theorem baseline_eq :
    baseline (sequenceInput S t p) = setKey node F.Y₀ := by
  rw [baseline,sequenceInput,extractPrefix_pairBits,common,accum_pack,JointBits.frozen,items_pack]
  rfl

end Polylog.Exact.LevelBits
