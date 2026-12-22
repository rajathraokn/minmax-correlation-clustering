import Polylog.OptimizerSize

/-! The preparation stage supplies the fixed row templates. The
machine returns either infeasibility or all the primal coordinates
in column order. No certificate, scale or advice is supplied during
the adaptive computation. -/
namespace Polylog.Shared.LP.Model
open Exact Exact.Votes Exact.Faces
open Turing OAI.MetricKMedianRecovery.BitMachine
variable {V I : Type} [DecidableEq V] [DecidableEq I]

noncomputable def prepared (p : Model V I × ℕ) := (p.1.formTask p.2).encode

def coordinates (p : Model V I × ℕ) :=
  (p.1.primal p.2).map fun f => (orderKeys (p.1.dataRows p.2)).map f

def vectorCode (x : Option (List ℚ)) :=
  WordList.Find.optionEncode (x.map RationalArray.encode)

theorem coordinates_correct (p : Model V I × ℕ) :
    Votes.Task.optimize (prepared p) = vectorCode (coordinates p) := by
  rw [prepared,optimize_primal,primalCode,coordinates,vectorCode]
  cases p.1.primal p.2 with
  | none => rfl
  | some f =>
    simp only [Option.map_some,RationalMatrix.rowEncode,← Function.comp_def,
      ← List.map_ofFn,List.ofFn_get]
    rfl

noncomputable def preparedMachine :
    TM2ComputableInPolyTime prepared vectorCode (coordinates (V := V) (I := I)) :=
  Votes.Task.machine.reencode _ _ coordinates_correct

theorem prepared_polynomial : Nonempty
    (TM2ComputableInPolyTime prepared vectorCode (coordinates (V := V) (I := I))) :=
  ⟨preparedMachine⟩

theorem primal_correct (D : Model V I) (m : ℕ) :
    Correct (D.integral m).row (D.integral m).cost (D.primal m) := by
  rw [primal,oneScan_eq,recoverByBird_eq]
  exact (D.integral m).optimize_box
    (D.integral m).peak_small (D.flags m) (D.ask m UnitBox.decideBox) (D.integral_nn m)
    (D.covers m) (D.ask_correct m UnitBox.decideBox UnitBox.decideBox_correct)

end Polylog.Shared.LP.Model
