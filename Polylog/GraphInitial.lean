import Polylog.GraphDecision

/-! With no prior history the sole base clause is generated directly
from the graph. The additional correctness statement concerns the
root relaxation for the given budget and grid. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open WordList.Fold
open Shared (Net)

variable {V : Type} [LinearOrder V] (c : V → Word) (G : Graph V)
    [DecidableRel G.hard] (B : ℚ) (m : ℕ)

def initial := pack (graph c G) (BinaryRational.encode B) (List.replicate m true)

def fresh (x : Word) :=
  let head := pairBits ([true],pairBits (Nat.bits 0,vertices (items x)))
  pack (items x) (context x) (pairBits (WordList.cons head [],accum x))

noncomputable def fresh_machine : PolyComputes fresh :=
  let h := (const_computes [true]).pair ((const_computes (Nat.bits 0)).pair
    (after items_computes vertices_machine))
  pack_computes items_computes context_computes
    ((WordList.cons_computes h (const_computes [])).pair accum_computes)

theorem fresh_eq :
    fresh (initial c G B m) = problem c G B Net.empty m := by
  simp only [fresh,initial,items_pack,context_pack,accum_pack,vertices_eq]
  rfl

theorem uniform_initial :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V : Type} [LinearOrder V] [Fintype V] (c : V → Word), Function.Injective c →
      ∀ (G : Graph V) [DecidableRel G.hard], G.verts = Finset.univ →
      ∀ (B : ℚ) (m : ℕ),
      run (initial c G B m) = Model.vectorCode (result (mainModel G B Net.empty) m) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform_decision
  refine ⟨g ∘ fresh,⟨fresh_machine.comp hg⟩,?_⟩
  intro V ord ft c hc G rel full B m
  rw [Function.comp_apply,fresh_eq,eq c hc G full]

end Polylog.Exact.Compile

namespace Polylog.Shared.LP
open Exact Compile Turing
variable {V : Type} [LinearOrder V] [Fintype V] (c : V → UnitBox.Word)

abbrev FullGraph (V : Type) [Fintype V] := {G : Graph V // G.verts = Finset.univ}

noncomputable def startWord (p : FullGraph V × ℚ × ℕ) : UnitBox.Word := by
  classical
  exact initial c p.1.val p.2.1 p.2.2

noncomputable def initialValues (p : FullGraph V × ℚ × ℕ) : Option (List ℚ) := by
  classical
  exact Exact.Compile.result (mainModel p.1.val p.2.1 Net.empty) p.2.2

theorem initial_polynomial (hc : Function.Injective c) : Nonempty
    (TM2ComputableInPolyTime (startWord c) Model.vectorCode (initialValues (V := V))) := by
  classical
  obtain ⟨_,⟨hg⟩,eq⟩ := uniform_initial
  exact ⟨hg.reencode _ _ (fun p => eq c hc p.1.val p.1.property p.2.1 p.2.2)⟩

end Polylog.Shared.LP
