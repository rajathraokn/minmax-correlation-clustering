import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace CorrelationClustering.Astra.UnitBox

open Matrix
open scoped Matrix
variable {V : Type*}

theorem iris_herm {M : Matrix V V ℝ} (h : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_smul,star_trivial,h.eq]

theorem iris_positive [Fintype V] {M : Matrix V V ℝ} (h : M.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • M).PosDef := by
  refine ⟨iris_herm h.1 c,fun x hx => ?_⟩
  rw [smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
  exact mul_pos hc (h.2 x hx)

theorem iris_semi [Fintype V] {M : Matrix V V ℝ} (h : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • M).PosSemidef := by
  refine ⟨iris_herm h.1 c,fun x => ?_⟩
  rw [smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
  exact mul_nonneg hc (h.2 x)

theorem iris_action [Fintype V] (u v w : V → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem iris_outer [Fintype V] (u : V → ℝ) : (vecMulVec u u).PosSemidef := by
  constructor
  · ext i j
    simp [vecMulVec_apply,mul_comm]
  · intro x
    rw [star_trivial,iris_action,dotProduct_smul,smul_eq_mul,dotProduct_comm x u]
    exact mul_self_nonneg _

theorem iris_cut [Fintype V] {M : Matrix V V ℝ} (h : M.PosDef)
    (u : V → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a • M + b • vecMulVec u u).PosDef := by
  exact (iris_positive h ha).add_posSemidef (iris_semi (iris_outer u) hb)

theorem iris_left (c : ℝ) (u v : V → ℝ) :
    vecMulVec (c • u) v = c • vecMulVec u v := by
  ext i j
  simp [vecMulVec_apply,mul_assoc]

theorem iris_right (c : ℝ) (u v : V → ℝ) :
    vecMulVec u (c • v) = c • vecMulVec u v := by
  ext i j
  simp [vecMulVec_apply,mul_left_comm]

theorem iris_mul [Fintype V] (M : Matrix V V ℝ) (u v : V → ℝ) :
    M * vecMulVec u v = vecMulVec (M *ᵥ u) v := by
  ext i j
  simp only [mul_apply,vecMulVec_apply,mulVec,dotProduct,Finset.sum_mul,mul_assoc]

theorem iris_post [Fintype V] (u v : V → ℝ) (M : Matrix V V ℝ) :
    vecMulVec u v * M = vecMulVec u (v ᵥ* M) := by
  ext i j
  simp only [mul_apply,vecMulVec_apply,vecMul,dotProduct,Finset.mul_sum,mul_assoc]

theorem iris_cross [Fintype V] (u v w x : V → ℝ) :
    vecMulVec u v * vecMulVec w x = vecMulVec u ((v ⬝ᵥ w) • x) := by
  rw [iris_mul,iris_action,iris_left,iris_right]

theorem iris_transpose {M : Matrix V V ℝ} (h : M.IsHermitian) : Mᵀ = M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.eq

theorem iris_det [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (hM : M.PosDef)
    (u : V → ℝ) (hu : u ⬝ᵥ (M *ᵥ u) = 1) (c : ℝ) :
    (M + c • vecMulVec (M *ᵥ u) (M *ᵥ u)).det = M.det * (1+c) := by
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have inv : M⁻¹ *ᵥ (M *ᵥ u) = u := by
    rw [mulVec_mulVec,nonsing_inv_mul _ unit,one_mulVec]
  rw [← iris_left,vecMulVec_eq Unit,det_add_replicateCol_mul_replicateRow unit]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply,one_apply_eq]
  rw [Matrix.mul_assoc,← replicateCol_mulVec,mulVec_smul,inv,
    replicateRow_mul_replicateCol_apply,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (M *ᵥ u) u,hu,mul_one]

end CorrelationClustering.Astra.UnitBox
