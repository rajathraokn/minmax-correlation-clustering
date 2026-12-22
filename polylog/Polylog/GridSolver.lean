import Polylog.QueryWord

/-! A single machine chosen before the model or any of its index types
and encodings. The grid parameter is supplied in unary. The result is
exactly the point and slack list of the solver used in clustering. -/
namespace Polylog.Exact.Compile
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
open SparseBits (term terms row rows after)
attribute [local irreducible] WordList.mapWith
def result {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ) :=
  (D.run m).map (Model.values D.order)

theorem uniform :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ {V I : Type} [DecidableEq V] [DecidableEq I] (k : Var V → Word) (d : I → Word),
      Function.Injective k → Function.Injective d → ∀ (D : Model V I) (m : ℕ),
      run (raw k d D m) = Model.vectorCode (result D m) := by
  obtain ⟨g,⟨hg⟩,eq⟩ := SparseBits.observe_uniform
  refine ⟨g ∘ request,⟨request_machine.comp hg⟩,?_⟩
  intro V I dv di k d hk hd D m
  rw [Function.comp_apply,request_eq D k d hd]
  have h := eq (Model.packedProblem (D,m)) (tag D k d) (tag_inj D k d hk hd) (D.forms D.order)
  exact h.trans (congrArg Model.vectorCode (Model.observed_eq D m D.order))

end Polylog.Exact.Compile

namespace Polylog.Shared.LP.Model
open Exact Turing
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    (k : Var V → UnitBox.Word) (d : I → UnitBox.Word)

def gridCode (p : Model V I × ℕ) := Compile.raw k d p.1 p.2
def gridValues (p : Model V I × ℕ) := Compile.result p.1 p.2

theorem grid_polynomial (hk : Function.Injective k) (hd : Function.Injective d) : Nonempty
    (TM2ComputableInPolyTime (gridCode k d) vectorCode (gridValues (V := V) (I := I))) := by
  obtain ⟨_,⟨hg⟩,eq⟩ := Compile.uniform
  exact ⟨hg.reencode _ _ (fun p => eq k d hk hd p.1 p.2)⟩

end Polylog.Shared.LP.Model
