import Polylog.SeedBuild

namespace Polylog.Shared.LP.Model
open Exact Turing OAI.MetricKMedianRecovery.BitMachine
open Exact.Dense (Instance)
variable {V I : Type} [DecidableEq V] [DecidableEq I]

def packedProblem (p : Model V I × ℕ) : Instance := ⟨V,I,p.1,p.2⟩

noncomputable def denseCode (p : Model V I × ℕ) := (packedProblem p).data

theorem dense_polynomial : Nonempty
    (TM2ComputableInPolyTime denseCode vectorCode (coordinates (V := V) (I := I))) := by
  exact Builds.toTM (Dense.Instance.optimizer.pull (packedProblem (V := V) (I := I)))

theorem dense_optimizer :
    ∃ g : UnitBox.Word → UnitBox.Word, Nonempty (PolyComputes g) ∧
      ∀ (D : Model V I) (m : ℕ),
      g (denseCode (D,m)) = vectorCode (coordinates (D,m)) ∧
      Result (D.build m) D.price ((D.primal m).map (decode (D.dataRows m))) ∧
      ((D.primal m).map (decode (D.dataRows m))).map D.output = D.run m := by
  obtain ⟨g,hg,h⟩ := Dense.Instance.uniform
  exact ⟨g,hg,fun D m =>
    ⟨h (packedProblem (D,m)),D.primal_result m,D.primal_run m⟩⟩

end Polylog.Shared.LP.Model
