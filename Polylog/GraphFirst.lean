import Polylog.GraphTrial

/-! The very first LP call of the graph algorithm now has the graph
as its sole input. Return the upper endpoint as well as that answer. -/
namespace Polylog.Exact.ScaleInput
open Shared.LP Work
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open Compile
open SparseBits (after)
open BinaryArithmetic
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Shared (Net)

noncomputable def start (w : Word) :=
  let head := pairBits ([true],pairBits (Nat.bits 0,vertices w))
  pack w (high w) (WordList.cons head [])

noncomputable def start_machine : PolyComputes start :=
  let h := (const_computes [true]).pair ((const_computes (Nat.bits 0)).pair vertices_machine)
  pack_computes id_computes high_machine (WordList.cons_computes h (const_computes []))

variable {V : Type} [LinearOrder V] (c : V → Word) (G : Graph V) [DecidableRel G.hard]

theorem start_eq : start (graph c G) = trialInput c G (Units.hi G) Net.empty := by
  simp only [start,vertices_eq,high_eq_graph]
  rfl

theorem uniform_first (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V : Type} [LinearOrder V] [Fintype V] (c : V → Word), Function.Injective c →
      ∀ (G : Graph V) [DecidableRel G.hard], G.verts = Finset.univ →
        run (graph c G) = pairBits ((Units.hi G).bits,
          Model.vectorCode (trialValues G b (Units.hi G) Net.empty)) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform_trial b hb
  refine ⟨_,⟨high_machine.pair (after start_machine hg)⟩,?_⟩
  intro V ord ft c hc G rel full
  rw [high_eq_graph,start_eq,eq c hc G full]

end Polylog.Exact.ScaleInput
