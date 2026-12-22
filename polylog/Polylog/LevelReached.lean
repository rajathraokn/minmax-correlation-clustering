import Polylog.GraphReadSize

/-! For a reached live level, the stored log invariant and route consistency supply every path hypothesis. The machine still expects the materialized level records. -/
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
attribute [local instance] FlatNet.formHard
attribute [local irreducible] Model.run jointAnswer Samples.offset Samples.trim Samples.batch

theorem reached_paths {V : Type} [LinearOrder V] [Fintype V] {G : Graph V}
    [DecidableRel G.hard] {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}
    (valid : Compute.Good G b k L) (path : Track G b k L x a r u) :
    Paths u.ready := by
  obtain ⟨_,S,mem⟩ := valid.memory
  exact path.paths (stable_routes G b k) (J := S) mem.2.2

theorem uniform_reached (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ j (live : u.data.active (chooseScale G.verts.card b) r j),
      let A := chooseScale G.verts.card b
      let S := u.data.raw A r j
      let t := base u.ready j
      let p : ((u.data.schedule A r).scene r j).Valid G (k / Units.den G) := u.ready.scene j live
      run (TrackBits.input S t p A.L) = saved S t p A.L := by
  obtain ⟨run,M,ok⟩ := uniform_level b hb
  refine ⟨run,M,?_⟩
  intro V ord ft G rel k L x a r u full valid path j live
  have families := u.ready.family (reached_paths valid path) j live
  exact ok (G := G) (u.data.raw (chooseScale G.verts.card b) r j) (base u.ready j) (u.ready.scene j live)
    (chooseScale G.verts.card b).L full rfl families

end Polylog.Exact.LevelBits
