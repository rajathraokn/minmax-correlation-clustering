import Polylog.TrackBatch

/-! The last stamp can occur more than once. Its first occurrence is exactly the start chosen by the level algorithm. -/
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

noncomputable def cutoff (q seq answers : Word) :=
  EpochBits.beginAt (pairBits (q,observations seq answers))

noncomputable def cutoff_machine {a b d : Word → Word}
    (q : PolyComputes a) (seq : PolyComputes b) (answers : PolyComputes d) :
    PolyComputes (fun x => cutoff (a x) (b x) (d x)) :=
  let m := after (q.pair (observations_machine seq answers)) EpochBits.beginAt_machine
  m

open Anchor Fund Work
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)
open JointBits (changing common sequenceInput)
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run Decision

variable {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V}
    [DecidableRel G.hard] {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B)

def params (t : Table V) (L : ℕ) := settings (Quota.threshold t.K) t.width L

theorem cutoff_eq (L : ℕ) (full : G.verts = Finset.univ) :
    cutoff (params t L) (sequenceInput S t p) (batchWord (S.batch t p)) =
      (S.offset t p L).bits := by
  rw [cutoff,observations_eq S t p full]
  exact EpochBits.beginAt_eq node (S.run t p).stream.clock S.Y (Quota.threshold t.K) t.width L S.N

end Polylog.Exact.TrackBits
