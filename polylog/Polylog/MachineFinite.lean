import Polylog.MachineTrace

/-! A single pair of machines works across all dimensions. The
dimension is implicit in the row list. It does not index the program. -/
namespace Polylog.Exact.UnitBox
open Turing OAI.MetricKMedianRecovery
open OAI.MetricKMedianRecovery.BitMachine

abbrev Square := (n : ℕ) × Matrix (Fin n) (Fin n) ℚ
abbrev ProductInput := (n : ℕ) × Matrix (Fin n) (Fin n) ℚ × Matrix (Fin n) (Fin n) ℚ

def squareCode (x : Square) := RationalMatrix.encode x.2
def productCode (x : ProductInput) :=
  pairBits (RationalMatrix.encode x.2.1,RationalMatrix.encode x.2.2)

def transpose (x : Square) : Square := ⟨x.1,x.2.transpose⟩
def product (x : ProductInput) : Square := ⟨x.1,x.2.1*x.2.2⟩

noncomputable def transposeMachine : TM2ComputableInPolyTime squareCode squareCode transpose :=
  RationalMatrix.transposeWords_computes.reencode _ _
    (fun x => RationalMatrix.transposeWords_encode x.2)

noncomputable def productMachine : TM2ComputableInPolyTime productCode squareCode product :=
  RationalMatrix.mulWords_computes.reencode _ _
    (fun x => RationalMatrix.mulWords_encode x.2.1 x.2.2)

theorem matrices_uniform :
    Nonempty (TM2ComputableInPolyTime squareCode squareCode transpose) ∧
    Nonempty (TM2ComputableInPolyTime productCode squareCode product) :=
  ⟨⟨transposeMachine⟩,⟨productMachine⟩⟩

end Polylog.Exact.UnitBox
