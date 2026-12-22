import Polylog.SupplyBuild

/-! One machine per positive accuracy parameter. Each call uses the original tape and journal without a materialized history of LP inputs. -/
namespace Polylog.Exact.SupplyBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Work Fund
open Shared (Net)
open WordList.Fold
open Fund.Packed (mask capture point entryWord arrayWord bufferWord)
open TrackBits (frame settings rawParams makeParams makeParams_machine)
open LevelBits (initial initial_eq initial_machine finalWord finalWord_eq finalWord_machine)
open EpochBits (delta delta_eq delta_machine mark mark_eq mark_machine ratio ratio_eq ratio_machine)
open JointBits (metric scale scale_eq scale_machine)
open ScaleInput (node node_injective)
attribute [local irreducible] Model.run jointAnswer Samples.offset

open Fund.Sheet

theorem uniform_supplied (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
    ∀ {V : Type} [LinearOrder V] [Fintype V] {G : Graph V} [DecidableRel G.hard]
      {k : ℕ} {L : EventLog V} {x : RootPoint V} {a : Address V} {r : Request V}
      {u : Visit (chooseScale G.verts.card b) (Machine.plan G b k) r},
      G.verts = Finset.univ → Compute.Good G b k L → Track G b k L x a r u →
      ∀ j (live : u.data.active (chooseScale G.verts.card b) r j),
      run (input (u := u) L j live) =
        LevelBits.saved (G := G) (u.data.raw (chooseScale G.verts.card b) r j)
          (base u.ready j) (u.ready.scene j live) (chooseScale G.verts.card b).L := by
  obtain ⟨run,⟨M⟩,ok⟩ := EventBits.uniform_logged b hb
  refine ⟨run ∘ prepare,⟨prepare_machine.comp M⟩,?_⟩
  intro V ord ft G rel k L x a r u full valid path j live
  rw [Function.comp_apply,prepare_eq (u := u) full L j live]
  exact ok full valid path j live

end Polylog.Exact.SupplyBits
