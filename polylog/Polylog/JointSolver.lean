import Polylog.JointProgram

/-! One polynomial-time machine for every joint LP at the fixed accuracy. The answer lists the active point and slack coordinates in the original order. -/
namespace Polylog.Exact.JointBits
open Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
open Shared (Form Net Query)
open WordList.Fold

open Work

theorem uniform_joint (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V J : Type} [LinearOrder V] [Fintype V] [DecidableEq J] (c : V → Word) (d : J → Word),
      Function.Injective c → Function.Injective d →
      ∀ (A : Form V J) [DecidableRel A.G.hard], A.G.verts = Finset.univ →
      ∀ (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V),
        run (source c d A Y order T) = Model.vectorCode (Compile.result (manyModel A Y order T)
          (chooseScale A.G.verts.card b).meshSize) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := Compile.uniform
  refine ⟨g ∘ make b,⟨(make_machine b hb).comp hg⟩,?_⟩
  intro V J ord ft dj c d hc hd A rel full Y order T
  rw [Function.comp_apply,make_eq c d A Y order T hc hd full b hb]
  exact eq _ _ (varKey_injection c hc) (duo_injection hc (duo_injection hd hc)) _ _

end Polylog.Exact.JointBits
