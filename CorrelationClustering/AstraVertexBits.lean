import CorrelationClustering.AstraCramerReads
import CorrelationClustering.AstraSolveReads

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {n : ℕ}

def vertexFee (n : ℕ) := n.size + n.size + 3

def vertexTest (u v : Fin n) :=
  compareLE n.size u.val v.val 0 && compareLE n.size v.val u.val 0

theorem vertexTest_spec (u v : Fin n) : vertexTest u v = true ↔ u = v := by
  have fit (i : Fin n) : i.val < 2^n.size :=
    i.isLt.trans (Nat.size_le.mp le_rfl)
  simp only [vertexTest,compare_spec _ _ _ 0 (fit u) (fit v) (by decide),
    compare_spec _ _ _ 0 (fit v) (fit u) (by decide),add_zero,Bool.and_eq_true,decide_eq_true_eq]
  omega

def binaryEq (n : ℕ) : DecidableEq (Fin n) := fun u v =>
  decidable_of_iff (vertexTest u v = true) (vertexTest_spec u v)

theorem vertexFee_le (n : ℕ) : vertexFee n ≤ (n+524288)^2 := by
  have len : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold vertexFee
  nlinarith

/-- Represent each history cell by a continuation bit and two vertex fields.
A column ends in a stop bit followed by four ordered vertex fields. -/
def colWidth (n r : ℕ) := r*(1+2*n.size)+1+4*n.size

theorem colWidth_le (n r : ℕ) : colWidth n r ≤ (5*r+6)*vertexFee n := by
  unfold colWidth vertexFee
  nlinarith

theorem hist_positions (x y : History (Fin n)) :
    (@histTest _ (binaryEq n) x y).1 = decide (x=y) ∧
    (@histTest _ (binaryEq n) x y).2 * vertexFee n ≤ (5*x.length+1)*vertexFee n := by
  rw [Subsingleton.elim (binaryEq n) (inferInstance : DecidableEq (Fin n))]
  exact ⟨(hist_spec x y).1,Nat.mul_le_mul_right _ (hist_spec x y).2⟩

def vertexKey (xs : List (Fin n)) (r : ℕ) (u v : Vars xs r) :=
  let t := @colTest _ (binaryEq n) u.val v.val
  (t.1,t.2 * vertexFee n)

theorem vertexKey_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (r : ℕ) :
    KeyCost (vertexKey xs r) ((5*r+6)*vertexFee n) := by
  intro u v
  have h := keyTest_spec all r u v
  unfold vertexKey
  rw [Subsingleton.elim (binaryEq n) (inferInstance : DecidableEq (Fin n))]
  exact ⟨h.1,Nat.mul_le_mul_right _ h.2⟩

#print axioms vertexTest_spec
#print axioms vertexKey_spec
end CorrelationClustering.Astra.Exec.Bits
