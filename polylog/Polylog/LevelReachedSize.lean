import Polylog.LevelReached

/-! The actual log length and the encoded graph length suffice for a uniform compact-path bound at any reached active level. The graph supplies its own rational height. -/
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

open Work Fund Fund.Sheet
open ScaleInput (node)
attribute [local irreducible] Model.run jointAnswer Samples.offset

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (valid : Compute.Good G b k L) (full : G.verts = Finset.univ) (budget : k ≤ Units.hi G)
    (path : Track G b k L x a r u) {j : ℕ} (live : u.data.active (chooseScale G.verts.card b) r j)
include valid full budget path live

theorem reached_length :
    let A := chooseScale G.verts.card b
    let bits := Compute.Good.outputBits A (Fintype.card V) (Units.endDigits G (graph node G).length)
    (pathWord (Sheet.full u.ready live)).length ≤
      3*pathLimit (Fintype.card V) bits L.length := by
  have ht := valid.selected_bits (graph_height node G) full budget path live
  have bound := published_length (selected u.ready j) (base u.ready j) (u.ready.scene j live) ht
  have len : (selected u.ready j).N ≤ L.length :=
    (finish_le u.ready live).trans path.supported.loaded.1
  exact bound.trans (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ len)))

end Polylog.Exact.LevelBits
