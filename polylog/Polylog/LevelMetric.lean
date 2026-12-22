import Polylog.LevelLayout

/-! The frozen metrics are projected from the two endpoints of the uncompressed sequence. Compaction replaces only the stored path. -/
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

noncomputable def shared (r data : Word) :=
  project (items r) data (accum r) (context r)

noncomputable def shared_machine {a b : Word → Word} (r : PolyComputes a) (data : PolyComputes b) :
    PolyComputes (fun x => shared (a x) (b x)) :=
  project_machine (after r items_computes) data (after r accum_computes)
    (after r context_computes)

noncomputable def snapshots (r path packed : Word) :=
  pack (shared r (initial path)) (shared r (finalWord path)) packed

noncomputable def snapshots_machine {a b d : Word → Word}
    (r : PolyComputes a) (path : PolyComputes b) (packed : PolyComputes d) :
    PolyComputes (fun x => snapshots (a x) (b x) (d x)) :=
  pack_computes (shared_machine r (after path initial_machine))
    (shared_machine r (after path finalWord_machine)) packed

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

omit [DecidableRel G.hard] in
theorem shared_eq (x : Axis V → ℚ) :
    shared (info t p) (vectorWord (axes V) x) = metric ((t.form p).shared x) := by
  rw [shared,info,items_pack,accum_pack,context_pack]
  exact project_eq node node_injective (t.form p) x (t.pairOrder F) (t.covers p)

omit [DecidableRel G.hard] in
theorem snapshots_eq :
    let u := S.freeze t p
    snapshots (info t p) (pathWord u) (pathWord (u.compact F)) = body (u.compact F) := by
  dsimp only
  rw [snapshots,pathWord,initial_eq,finalWord_eq,shared_eq,shared_eq]
  rfl

end Polylog.Exact.LevelBits
