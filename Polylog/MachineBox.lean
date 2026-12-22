import Polylog.BitPadded
import Polylog.BeamModel

/-! The two encodings agree field for field, so the bit machine
returns precisely the answer of the executable feasibility test. -/
namespace Polylog.Exact.UnitBox
open Turing OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine

theorem scalar_eq (z : ℤ) : scalar z = BinaryRational.encode (z:ℚ) := by
  simp only [scalar,BinaryRational.encode,Signed.encode,Rat.num_intCast,Rat.den_intCast]
  rfl

theorem row_eq {n : ℕ} (a : Fin n → ℤ) (b : ℤ) :
    row a b = BinaryRow.encode (OAI.MetricKMedianRecovery.Ellipsoid.integerRow a b) := by
  simp only [row,Fund.Packed.fields_eq,scalar_eq,BinaryRow.encode,RationalMatrix.rowEncode_eq,
    OAI.MetricKMedianRecovery.Ellipsoid.integerRow]
  rfl

theorem pack_eq (q : Question) :
    encode q = BinaryBoundedDecision.pack q.coeff q.rhs 1 := by
  simp only [encode,Fund.Packed.fields_eq,row_eq,BinaryBoundedDecision.pack,
    BinaryRow.rowsEncode,List.map_ofFn]
  rfl

noncomputable def solveBits : Word → Word := BinaryBoundedDecision.run

noncomputable def solveMachine : PolyComputes solveBits :=
  BinaryBoundedDecision.run_computes

attribute [local irreducible] solveBits decideBox

theorem solve_eq (q : Question) : solveBits (encode q) = [decideBox q] := by
  rw [pack_eq,solveBits,BinaryBoundedDecision.run_pack,decideBox,Exact.Ellipsoid.checkBox_eq]

theorem solves : Decides solveBits := by
  intro q
  rw [solve_eq,List.cons.injEq,eq_self,and_true,decideBox_correct]

noncomputable def decisionMachine :
    TM2ComputableInPolyTime encode (fun b => [b]) decideBox :=
  solveMachine.reencode encode _ solve_eq

theorem polynomial_decision :
    Nonempty (TM2ComputableInPolyTime encode (fun b => [b]) decideBox) :=
  ⟨decisionMachine⟩

theorem decision_steps (q : Question) :
    Nonempty (TM2OutputsInTime solveMachine.program.machine (encode q)
      (some [decideBox q]) (solveMachine.time.eval (encode q).length)) := by
  rw [← solve_eq]
  exact ⟨solveMachine.outputs _⟩

end Polylog.Exact.UnitBox

namespace Polylog.Shared.LP.Model
open Exact
variable {V I : Type} [DecidableEq V] [DecidableEq I] (D : Model V I) (m : ℕ)

theorem reader_eq : reader UnitBox.solveBits = UnitBox.decideBox := by
  funext q
  rw [reader,UnitBox.solve_eq]
  cases UnitBox.decideBox q <;> rfl

theorem run_bits_eq : D.runBox m (reader UnitBox.solveBits) = D.ellipsoid m := by
  rw [reader_eq]
  rfl

theorem transcript_eq :
    D.transcript m (reader UnitBox.solveBits) = D.transcript m UnitBox.decideBox := by
  rw [reader_eq]

end Polylog.Shared.LP.Model
