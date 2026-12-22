import Polylog.LevelMetric

/-! Publish the compact table on success, and preserve the separate first-hit times and uncompressed path for prefix queries. -/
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

noncomputable def publish (x : Word) :=
  let r := items x
  let view := context x
  let data := accum (accum view)
  let report := MarkBits.run view
  let payload := snapshots r data (discardPrefix report)
  let out := if (accum x).head?.getD false then true :: payload else [false]
  pack out (extractPrefix report) data

noncomputable def publish_machine : PolyComputes publish :=
  let view := context_computes
  let data := after (after view accum_computes) accum_computes
  let report := after view MarkBits.run_machine
  let payload := snapshots_machine items_computes data (second report)
  let out := (after accum_computes head_computes).cond (prepend true payload) (const_computes [false])
  pack_computes out (first report) data

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

def hitWord :=
  let u := S.freeze t p
  let first := crossing (t.pairs F ×ˢ F.Y₀) u.path (Quota.threshold t.K) t.width u.N
  setKey (fun v => timeWord (first v)) F.Y₀

omit [DecidableRel G.hard] in
theorem movement_eq :
    MarkBits.run (movementInput S t p) =
      pairBits (hitWord S t p,pathWord ((S.freeze t p).compact F)) :=
  MarkBits.compact_eq (S.freeze t p) p node node_injective

omit [DecidableRel G.hard] in
theorem data_eq :
    accum (accum (movementInput S t p)) = pathWord (S.freeze t p) := by
  simp only [movementInput,MarkBits.Reader.input,accum_pack]
  rfl

omit [DecidableRel G.hard] in
theorem optional_eq :
    (if (S.answer t p).isSome then true :: body ((S.freeze t p).compact F) else [false]) =
      optional (S.build t p) := by
  rw [Samples.build]
  split <;> rfl

omit [DecidableRel G.hard] in
theorem publish_eq :
    publish (pack (info t p) (movementInput S t p) (finalWord (batchWord (S.batch t p)))) =
      pack (optional (S.build t p)) (hitWord S t p) (pathWord (S.freeze t p)) := by
  have e := snapshots_eq S t p
  simp only [publish,items_pack,context_pack,accum_pack,movement_eq,extractPrefix_pairBits,
    discardPrefix_pairBits,data_eq,live_eq,e,optional_eq]

end Polylog.Exact.LevelBits
