import CorrelationClustering.AstraStep
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp

namespace CorrelationClustering.Astra

/-- A is the square root of the approximation scale. Using natural powers
keeps the depth induction independent of fractional-power arithmetic. -/
def Fits (N B D A : ℝ) (r : ℕ) : Prop :=
  1 ≤ A ∧ 0 < D ∧ D ≤ 1 ∧ 1 ≤ D * A^2 ∧ N ≤ B * D * A^(r+2)

section
variable {N B D A k : ℝ} {r : ℕ}

theorem residual_size (fits : Fits N B D A (r+1)) (hk : 1 ≤ k) (hb : 0 < B) :
    64 * k * (1/(128*A^2)) * N / D ≤ k * B * A^(r+1) := by
  obtain ⟨ha,hd,_,_,n⟩ := fits
  have ha' : 0 < A := by linarith
  have hk' : 0 < k := by linarith
  calc
    _ ≤ 64 * k * (1/(128*A^2)) * (B * D * A^(r+1+2)) / D := by gcongr
    _ = k * B * A^(r+1) / 2 := by rw [pow_add A (r+1) 2]; field_simp; ring
    _ ≤ _ := half_le_self (by positivity)

theorem light_scale (ha : 1 ≤ A) (hk : 1 ≤ k) (hb : 0 < B) (n : N ≤ B*A^r) :
    Fits N B (1/(524288*k*A^2)) (Real.sqrt (524288*k*A^2)) r := by
  have ha' : 0 < A := by linarith
  have hk' : 0 < k := by linarith
  let z := 524288*k*A^2
  have hz : 0 < z := by unfold z; positivity
  have inc : A ≤ Real.sqrt z := by
    apply (Real.le_sqrt (by positivity) hz.le).mpr
    unfold z
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg A)]
  have lo : 1 ≤ z := by nlinarith [Real.sq_sqrt hz.le]
  refine ⟨ha.trans inc,one_div_pos.mpr hz,(div_le_iff₀ hz).mpr (by simpa using lo),?_,?_⟩
  · rw [Real.sq_sqrt hz.le,div_mul_cancel₀ _ hz.ne']
  · calc
      _ ≤ B * (Real.sqrt z)^r := n.trans (by gcongr)
      _ = B * (1/z) * (Real.sqrt z)^(r+2) := by
        rw [pow_add,Real.sq_sqrt hz.le]
        field_simp; ring

theorem heavy_scale {H K M : ℝ} (ha : 1 ≤ A) (hk : 1 ≤ k) (hb : 0 < B)
    (many : 1 < K) (threshold : B*A^r ≤ M)
    (h : H ≤ k * B * A^(r+1)) (pack : K*M ≤ k * B * A^(r+1)) :
    Fits H B (1/K) (k*A) r := by
  have ha' : 0 < A := by linarith
  have hk' : 0 < k := by linarith
  have hK : 0 < K := by linarith
  have bound : K ≤ k*A := by
    apply le_of_mul_le_mul_right _ (show 0 < B*A^r by positivity)
    calc
      _ ≤ K*M := by gcongr
      _ ≤ _ := pack
      _ = k*A*(B*A^r) := by ring
  have one : 1 ≤ k*A := many.le.trans bound
  refine ⟨one,one_div_pos.mpr hK,(div_le_iff₀ hK).mpr (by linarith),?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hK]
    nlinarith
  · rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hK]
    calc
      _ ≤ k * B * A^(r+1) * (k*A) := by gcongr
      _ = B * A^(r+2) * k^2 := by ring
      _ ≤ B * A^(r+2) * k^(r+2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by omega)) (by positivity)
      _ = _ := by ring

/-- The extra 512 pays for outer extension, and the light calls incur
a factor of k for common refinement. -/
theorem step_cost {F : ℝ} (hf : 1 ≤ F) (hk : 1 ≤ k) (ha : 1 ≤ A) (hb : 0 < B) :
    k * (F * B * Real.sqrt (524288*k*A^2)^2 + 2 * B / (1/(524288*k*A^2))) +
      F * B * (k*A)^2 + 4 * B / (1/(128*A^2)) ≤
      2097152 * k^2 * F * B * A^2 := by
  have hk' : 0 < k := by linarith
  rw [Real.sq_sqrt (by positivity)]
  simp only [one_div, div_inv_eq_mul]
  have h : 0 ≤ B * A^2 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hf (mul_nonneg (sq_nonneg k) h)
  have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ k^2 by nlinarith) h
  nlinarith only [h1,h2,h]

end
#print axioms residual_size
#print axioms light_scale
#print axioms heavy_scale
#print axioms step_cost
end CorrelationClustering.Astra
