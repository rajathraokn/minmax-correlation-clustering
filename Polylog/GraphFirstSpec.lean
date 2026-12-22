import Polylog.GraphBitSize

/-! The first root call, with its decision specification, on the graph
alone. Every explicit bound uses the input height and the vertex count,
even though the ticks of the search endpoint can be very large. -/
namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith
open Shared (Net Root)
attribute [local irreducible] Model.run Decision

theorem first_spec (b : ℕ) (hb : 0 < b) :
    ∃ (run : Word → Word) (M : PolyComputes run),
    ∀ {V : Type} [LinearOrder V] [Fintype V] (G : Graph V) [DecidableRel G.hard],
    G.verts = Finset.univ →
    let k := Units.hi G
    let B := (k:ℚ) / Units.den G
    let m := (chooseScale G.verts.card b).meshSize
    let D := mainModel G B Net.empty
    run (graph node G) = pairBits (k.bits,Model.vectorCode ((D.run m).map (Model.values D.order))) ∧
    Decision (G.verts ×ˢ G.verts) m
      {x | Root G B (Net.empty.model G B G.verts) (fun u v => x (u,v))} (D.run m) ∧
    ∀ q, Units.InputHeight G q →
      M.time.eval (graph node G).length ≤ M.time.eval (graphBound G.verts.card q) := by
  obtain ⟨g,⟨M⟩,eq⟩ := uniform_first b hb
  refine ⟨g,M,?_⟩
  intro V ord ft G rel full
  exact ⟨eq node node_injective G full,main_decision G _ Net.empty _,
    fun _ input => polynomial_monotone _ (graph_size G input full)⟩

end Polylog.Exact.ScaleInput
