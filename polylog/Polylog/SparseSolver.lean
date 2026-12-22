import Polylog.SparseTable

namespace Polylog.Exact.SparseBits
open Shared.LP
open OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Word)
attribute [local irreducible] WordList.mapWith WordList.Fold.run
open Polylog.Exact.Dense

theorem uniform :
    ∃ run : Word → Word, Nonempty (PolyComputes run) ∧
      ∀ (p : Instance) (k : Var p.V → Word), Function.Injective k →
        run (input p k) = Model.vectorCode p.coordinates := by
  obtain ⟨g,⟨hg⟩,eq⟩ := Instance.uniform
  exact ⟨g ∘ prepare,⟨prepare_machine.comp hg⟩,fun p k inj => by
    rw [Function.comp_apply,prepare_eq p k inj,eq]⟩

end Polylog.Exact.SparseBits

namespace Polylog.Shared.LP.Model
open Exact OAI.MetricKMedianRecovery.BitMachine Turing
variable {V I : Type} [DecidableEq V] [DecidableEq I]
    (k : Var V → UnitBox.Word) (inj : Function.Injective k)

def sparseCode (p : Model V I × ℕ) :=
  SparseBits.code k (p.1.build p.2) p.1.price

include inj

theorem sparse_polynomial : Nonempty
    (TM2ComputableInPolyTime (sparseCode k) vectorCode (coordinates (V := V) (I := I))) := by
  obtain ⟨_,⟨hg⟩,eq⟩ := SparseBits.uniform
  exact ⟨hg.reencode _ _ (fun p => eq (packedProblem p) k inj)⟩

theorem sparse_optimizer :
    ∃ g : UnitBox.Word → UnitBox.Word, Nonempty (PolyComputes g) ∧
      ∀ (D : Model V I) (m : ℕ),
      g (sparseCode k (D,m)) = vectorCode (coordinates (D,m)) ∧
      Result (D.build m) D.price ((D.primal m).map (decode (D.dataRows m))) ∧
      ((D.primal m).map (decode (D.dataRows m))).map D.output = D.run m := by
  obtain ⟨g,hg,h⟩ := SparseBits.uniform
  exact ⟨g,hg,fun D m =>
    ⟨h (packedProblem (D,m)) k inj,D.primal_result m,D.primal_run m⟩⟩

end Polylog.Shared.LP.Model
