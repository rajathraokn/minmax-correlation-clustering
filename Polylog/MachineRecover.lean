import Polylog.MachineNormal
import Polylog.BirdSolve

namespace Polylog.Exact.SavedBird
open UnitBox (Word)
open Matrix OAI.MetricKMedianRecovery OAI.MetricKMedianRecovery.BitMachine
open RationalMatrix

attribute [local irreducible] pairBits encode rowEncode normal solveWords

noncomputable def reconstruct : Word → Word := solveWords ∘ normal

noncomputable def reconstruct_machine : PolyComputes reconstruct :=
  normal_machine.comp solveWords_computes

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] {m n : ℕ}
    (d : Fin m ≃ I) (e : Fin n ≃ K) (T : Matrix I K ℤ) (c : I → ℤ)

def byCol (j : Fin n) (i : Fin m) : ℚ := T (d i) (e j)
def rhsQ (i : Fin m) : ℚ := c (d i)
def equations := pairBits (columns (byCol d e T),rowEncode (rhsQ d c))

omit [Fintype K] [DecidableEq K] in
theorem normal_eq :
    normal (equations d e T c) =
      pairBits (encode (overQ e (Tᵀ * T)),rowEncode (colQ e (Tᵀ *ᵥ c))) := by
  rw [equations,normal_result,normalPair]
  congr 3
  · ext j k
    simp only [overQ,byCol,Matrix.of_apply,Matrix.submatrix_apply,Matrix.map_apply,
      Matrix.mul_apply,Matrix.transpose_apply,Int.cast_sum,Int.cast_mul]
    exact d.sum_comp (fun i => (T i (e j):ℚ) * T i (e k))
  · funext j
    simp only [colQ,byCol,rhsQ,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Int.cast_sum,Int.cast_mul]
    simp_rw [mul_comm (c _ : ℚ)]
    exact d.sum_comp (fun i => (T i (e j):ℚ) * c i)

theorem reconstruct_eq :
    reconstruct (equations d e T c) = rowEncode (fun j => Gram.recover T c (e j)) := by
  rw [reconstruct,Function.comp_apply,normal_eq,solveWords_encode]
  exact congrArg rowEncode (funext (rat_solve e (Tᵀ * T) (Tᵀ *ᵥ c)))

end Polylog.Exact.SavedBird
