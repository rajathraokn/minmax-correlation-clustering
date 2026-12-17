import PGap
import CorrelationClustering.AstraBoxOpal

namespace CorrelationClustering.Astra.UnitBox

open OAI.MetricKMedianRecovery
open BitMachine WordOperations BinaryArithmetic
open Ellipsoid RationalLinearFeasibility

theorem opal_data (q : Question) :
    dataHeight (padMatrix q.coeff) q.rhs 1 = opalHeight q := by
  unfold dataHeight opalHeight
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_add]
  simp [padMatrix]

def opalRows (H : ℕ) (q : Question) :=
  relaxedRows (gapEpsilon q.rows (q.cols+2) H) (boundedRows (padMatrix q.coeff) q.rhs 1)

theorem opal_exact (q : Question) :
    (∃ x : Fin (q.cols+2) → ℚ, ∀ row ∈ opalRows (opalHeight q) q, row.Holds x) ↔
      answer q = true := by
  have b := dataHeight_bounds (padMatrix q.coeff) q.rhs 1
  rw [opal_data] at b
  rw [answer_spec,opalRows,opal_relaxed_correct _ _ _ _ b.1 b.2.1 b.2.2,pad_feasible]
  simp only [Feasible,Nat.cast_one]

theorem opal_signed (p : Policy) (h : List Bool) :
    (∃ x : Fin (p.base.cols+2) → ℚ, ∀ row ∈ opalRows (opalHeight p.base) (propose p h),
      row.Holds x) ↔ answer (propose p h) = true := by
  rw [← opal_height p h]
  exact opal_exact (propose p h)

def opalDecide (H : ℕ) (q : Question) :=
  (solve (q.cols+2) (opalRows H q)).isSome

theorem opal_decide (q : Question) : opalDecide (opalHeight q) q = answer q := by
  rw [Bool.eq_iff_iff,← opal_exact,opalDecide,Option.isSome_iff_exists]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,solve_sound _ _ _ hx⟩
  · intro h
    obtain ⟨x,hx⟩ := (rational_witness _ _).mpr h
    exact solve_complete _ _ _ hx

theorem opal_policy (p : Policy) (k : ℕ) (h : List Bool) :
    opalScan opalDecide p k h = decisions p k h :=
  opal_scan opalDecide opal_decide p k h

#guard opalDecide 2 ⟨0,0,fun _ _ => 0,fun _ => 0⟩
#guard !(opalDecide 3 ⟨1,0,fun _ _ => 0,fun _ => -1⟩)
#guard opalDecide 4 ⟨1,1,fun _ _ => 1,fun _ => -1⟩
#guard !(opalDecide 5 ⟨1,1,fun _ _ => 1,fun _ => -2⟩)

#print axioms opal_data
#print axioms opalRows
#print axioms opal_exact
#print axioms opal_signed
#print axioms opalDecide
#print axioms opal_decide
#print axioms opal_policy
end CorrelationClustering.Astra.UnitBox
