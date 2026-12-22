import Polylog.EventInput

/-! The log invariant of a reached visit supplies both the horizon and the read equations. No materialized forest history is supplied to this machine. -/
namespace Polylog.Exact.EventBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open FlatNet (chunk fresh resize)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

open Anchor Fund.Sheet
attribute [local instance] FlatNet.formHard

variable {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
    {b k : ℕ} {L : EventLog V} {x : RootPoint V}
    {a : Address V} {r : Request V}
    {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r}

def reachedInput (L : EventLog V) (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :=
  let A := chooseScale G.verts.card b
  let epoch := (u.data.frame A).index A j (u.data.reading r j)
  input (G := G) (u.data.raw A r j) (base u.ready j) (u.ready.scene j live) u.data.route j epoch L A.L

theorem reached_eq (path : Track G b k L x a r u)
    (j : ℕ) (live : u.data.active (chooseScale G.verts.card b) r j) :
    expand (reachedInput (u := u) L j live) =
      TrackBits.input (G := G) (u.data.raw (chooseScale G.verts.card b) r j) (base u.ready j)
        (u.ready.scene j live) (chooseScale G.verts.card b).L := by
  have time := path.supported.loaded.1
  have eq : Sheet.reload u.ready L = u.data := by
    unfold Sheet.reload
    rw [← path.supported.replay]
  unfold reachedInput
  apply expand_eq (G := G)
  · exact (Nat.sub_le ..).trans time
  · intro i q
    have read := Sheet.raw_read u.ready L j time q i
    rw [eq] at read
    exact read

theorem uniform_logged (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ j (live : u.data.active (chooseScale G.verts.card b) r j),
      run (reachedInput (u := u) L j live) =
        LevelBits.saved (G := G) (u.data.raw (chooseScale G.verts.card b) r j)
          (base u.ready j) (u.ready.scene j live) (chooseScale G.verts.card b).L := by
  obtain ⟨run,⟨M⟩,ok⟩ := LevelBits.uniform_reached b hb
  refine ⟨run ∘ expand,⟨expand_machine.comp M⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path j live
  rw [Function.comp_apply,reached_eq path j live]
  exact ok full valid path j live

end Polylog.Exact.EventBits
