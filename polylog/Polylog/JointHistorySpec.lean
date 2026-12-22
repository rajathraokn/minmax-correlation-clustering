import Polylog.JointAxes

/-! A machine chosen before the graph and its query list returns exactly one entry of the history, with infeasibility or optimality certified by the semantic solver. -/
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
open Fund.Packed (axes store answerWord)
open Shared (Built)
attribute [local irreducible] Model.run Decision

theorem history_spec (b : ℕ) (hb : 0 < b) :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V : Type} [LinearOrder V] [Fintype V] (c : V → Word), Function.Injective c →
      ∀ (A : Form V (V × V)) [DecidableRel A.G.hard], A.G.verts = Finset.univ →
      ∀ (Y : Finset V) (order : List ↥A.I) (T : ↥A.I → Net V),
      (∀ i, i ∈ order) → 0 ≤ A.E →
      (∀ i, Built A.G A.B Y ((T i).model A.G A.B Y) (T i).size) →
      let m := (chooseScale A.G.verts.card b).meshSize
      let z := (manyModel A Y order T).run m
      run (source c (duo c c) A Y order T) = answerWord (store (axes V) z) ∧
        Decision (Y ×ˢ (A.I ×ˢ Y)) m (A.space Y (fun i => (T i).model A.G A.B Y)) z := by
  obtain ⟨g,⟨hg⟩,eq⟩ := uniform_saved
  refine ⟨g ∘ plan b,⟨(plan_machine b hb).comp hg⟩,?_⟩
  intro V ord ft c hc A rel full Y order T all nn ok
  refine ⟨?_,many_decision A Y order T _ all nn ok⟩
  rw [Function.comp_apply,plan_eq c A Y order T hc full all b hb]
  exact eq _ _ _ (tag_inj _ _ _ (varKey_injection c hc)
    (duo_injection hc (duo_injection (duo_injection hc hc) hc))) _

end Polylog.Exact.JointBits
