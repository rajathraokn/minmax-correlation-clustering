import Polylog.FlightCramer
import Polylog.SavedBird

/-! The bit implementation may form determinants over the rationals.
The saved-array solver takes the very same determinants over the integers. -/
namespace Polylog.Exact.SavedBird
open Matrix Turing OAI.MetricKMedianRecovery.BitMachine
open UnitBox (Square squareCode)

def value (x : Square) := x.2.det

noncomputable def detMachine : TM2ComputableInPolyTime squareCode Fund.Packed.rational value :=
  RationalMatrix.determinantWords_computes.reencode _ _
    (fun p => RationalMatrix.determinantWords_encode p.2)

theorem det_polynomial :
    Nonempty (TM2ComputableInPolyTime squareCode Fund.Packed.rational value) := ⟨detMachine⟩

theorem det_matches {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    RationalMatrix.determinantWords
      (RationalMatrix.encode (M.map fun z => (z:ℚ))) =
        Fund.Packed.rational (det n M.toArray) := by
  rw [RationalMatrix.determinantWords_encode,det_correct,Int.cast_det]
  rfl

variable {K : Type} [Fintype K] [DecidableEq K] {n : ℕ}
    (e : Fin n ≃ K) (G : Matrix K K ℤ) (b : K → ℤ)

def overQ (G : Matrix K K ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  (G.map fun z => (z:ℚ)).submatrix e e

def colQ (b : K → ℤ) : Fin n → ℚ := fun i => b (e i)

theorem det_equiv : (overQ e G).det = (G.det:ℚ) := by
  rw [overQ,det_submatrix_equiv_self,Int.cast_det]

omit [Fintype K] in
theorem replace_eq (j : Fin n) :
    (overQ e G).updateCol j (colQ e b) = overQ e (G.updateCol (e j) b) := by
  ext i k
  by_cases h : k = j
  · subst k
    simp [overQ,colQ]
  · simp [overQ,h]

theorem rat_solve (j : Fin n) :
    ((overQ e G).det⁻¹ • (overQ e G).cramer (colQ e b)) j =
      (G.cramer b (e j) : ℚ) / (G.det:ℚ) := by
  rw [Pi.smul_apply,smul_eq_mul,cramer_apply,replace_eq,det_equiv,det_equiv,
    cramer_apply,div_eq_mul_inv,mul_comm]

end Polylog.Exact.SavedBird
