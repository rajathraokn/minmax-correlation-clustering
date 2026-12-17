import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- This interface is checked with both the Astra pin and the k-means pin. -/
namespace CorrelationClustering.Astra.UnitBox

structure Question where
  rows : ℕ
  cols : ℕ
  coeff : Matrix (Fin rows) (Fin cols) ℤ
  rhs : Fin rows → ℤ

def Feasible (q : Question) : Prop :=
  ∃ x : Fin q.cols → ℝ,
    (∀ i, (∑ j, (q.coeff i j : ℝ) * x j) ≤ (q.rhs i : ℝ)) ∧ ∀ j, |x j| ≤ 1

/-- A specification of one bit. The separate decision machine computes it. -/
noncomputable def answer (q : Question) : Bool := by
  classical
  exact decide (Feasible q)

theorem answer_spec (q : Question) : answer q = true ↔ Feasible q := by
  classical
  exact decide_eq_true_iff

def Small (q : Question) (L : ℕ) :=
  (∀ i j, (q.coeff i j).natAbs ≤ 2^L) ∧ (∀ i, (q.rhs i).natAbs ≤ 2^L)

def sizeCap (m n L : ℕ) :=
  let field := 3*L+6
  let row := 2*(n*(2*field+2))+1+field
  2*n+1 + (2*m+1 + (3 + m*(2*row+2)))

#print axioms answer_spec
end CorrelationClustering.Astra.UnitBox
