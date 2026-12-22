import Polylog.JointSeries

/-! All N+1 optimizer results, including the final failure, are the exact array consumed by Samples.evaluate. The input supplies domain and forest records for every position. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Anchor Fund Work
attribute [local instance] FlatNet.formHard
open Fund.Packed (batchWord)
open ScaleInput (node node_injective)

attribute [local irreducible] Model.run Decision

theorem uniform_batch (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {F : Scene V} {G : Graph V} [DecidableRel G.hard]
      {B : ℚ} (S : Samples V) (t : Table V) (p : F.Valid G B), G.verts = Finset.univ →
      S.grid = (chooseScale G.verts.card b).meshSize →
      Family (t.form p) S.Y (S.nets t F) S.N →
      run (sequenceInput S t p) = batchWord (S.batch t p) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := history_spec b hb
  refine ⟨series g,⟨series_machine hg⟩,?_⟩
  intro V ord ft F G rel B S t p full grid path
  refine series_eq S t p (fun i hi => ?_)
  have nn : 0 ≤ (t.form p).E := by
    change 0 ≤ F.radius / 4096
    have := p.pos
    unfold Scene.radius
    positivity
  have a := (eq node node_injective (t.form p) full (S.Y i) (t.pairOrder F) (S.nets t F i)
    (t.covers p) nn (fun u => (path.path u).legal hi)).1
  unfold Samples.allAnswers jointAnswer
  rw [grid]
  exact a

end Polylog.Exact.JointBits
