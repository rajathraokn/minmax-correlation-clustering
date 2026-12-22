import Polylog.GraphClauses

/-! No matrix, LP rows, price, coordinates or dimension bounds are
supplied. An instance consists of the graph, rational budget, flat
list of retained clauses and unary resolution. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Shared (Net)

variable {V : Type} [LinearOrder V] [Fintype V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard] (B : ℚ) (T : Net V) (m : ℕ)

def problem :=
  pack (graph c G) (BinaryRational.encode B)
    (pairBits (listKey (clause c) (T.emit G.verts 0 1),List.replicate m true))

noncomputable def prepare (x : Word) :=
  pack (items x) (context x)
    (pairBits (emitMany (items x) (context x) (extractPrefix (accum x)),discardPrefix (accum x)))

noncomputable def prepare_machine : PolyComputes prepare :=
  let emit := emitMany_machine items_computes context_computes (first accum_computes)
  pack_computes items_computes context_computes (emit.pair (second accum_computes))

theorem prepare_eq (hc : Function.Injective c) (full : G.verts = Finset.univ) :
    prepare (problem c G B T m) = starter c G B T m := by
  rw [prepare,problem,items_pack,context_pack,accum_pack,extractPrefix_pairBits,
    discardPrefix_pairBits,emitMany_eq c G hc full,starter]

theorem uniform_decision :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V : Type} [LinearOrder V] [Fintype V] (c : V → Word), Function.Injective c →
      ∀ (G : Graph V) [DecidableRel G.hard], G.verts = Finset.univ →
      ∀ (B : ℚ) (T : Net V) (m : ℕ),
      run (problem c G B T m) = Model.vectorCode (result (mainModel G B T) m) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform_root
  refine ⟨g ∘ prepare,⟨prepare_machine.comp hg⟩,?_⟩
  intro V ord ft c hc G rel full B T m
  rw [Function.comp_apply,prepare_eq c G B T m hc full,eq c hc]

end Polylog.Exact.Compile
