import Polylog.Fund

namespace Polylog.Fund.Plan
variable {V : Type} (P : Plan V)

def C := (2:ℚ)^24
def denom := (4800:ℚ) * P.L * P.R
def Scaled (m : ℕ) (τ : ℚ) := m ≤ P.J ∧ 1 ≤ P.denom * (4*C^(P.J-m)*τ)

theorem denom_le (hL : 1 ≤ P.L) : 2048 ≤ P.denom := by
  have a : (1:ℚ) ≤ P.L := by exact_mod_cast hL
  have b : (1:ℚ) ≤ P.R := by exact_mod_cast P.pos
  unfold denom
  nlinarith only [a,mul_le_mul_of_nonneg_right a
    (Nat.cast_nonneg (α := ℚ) P.R),b]

theorem root_scale (hL : 1 ≤ P.L) : P.Scaled P.J (1/2) := by
  refine ⟨le_rfl,?_⟩
  rw [Nat.sub_self,pow_zero]
  linarith only [P.denom_le hL]

theorem window_scale {w : ℚ} (width : P.denom*w = 1) : P.Scaled P.J (w/4) := by
  refine ⟨le_rfl,?_⟩
  rw [Nat.sub_self,pow_zero]
  linarith only [width]

variable {P} {m i j : ℕ} {τ r w : ℚ}
theorem Scaled.old (h : P.Scaled m τ) (lt : i < m) (le : j ≤ i)
    (rad : r*C^j = τ) (pos : 0 ≤ r) :
    P.Scaled (m-(i+1)) (r/65536) := by
  obtain ⟨mj,low⟩ := h
  refine ⟨by omega,low.trans ?_⟩
  rw [← rad,show P.J-(m-(i+1)) = P.J-m+(i+1) by omega,pow_add]
  have growth : C^j*65536 ≤ C^(i+1) := by
    rw [pow_succ]
    have big : 65536 ≤ C := by norm_num [C]
    have nn : 0 < C := by norm_num [C]
    exact mul_le_mul (pow_le_pow_right₀ (by linarith : 1 ≤ C) le)
      big (by norm_num) (by positivity)
  have nn : 0 ≤ C := by norm_num [C]
  have den : 0 ≤ P.denom := by unfold denom; positivity
  apply mul_le_mul_of_nonneg_left _ den
  linarith only [mul_le_mul_of_nonneg_left growth
    (show 0 ≤ C^(P.J-m)*r by positivity)]

theorem Scaled.radial (h : P.Scaled m τ) (le : j ≤ m) (rad : r*C^j = τ)
    (pos : 0 ≤ r) : 1 ≤ P.denom*(4*C^P.J*r) := by
  obtain ⟨mj,low⟩ := h
  rw [← rad] at low
  have e : C^(P.J-m)*C^j ≤ C^P.J := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num [C]) (by omega)
  apply low.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold denom; positivity)
  linarith only [mul_le_mul_of_nonneg_right e pos]

theorem price_test (hL : 1 ≤ P.L) (low : 1 ≤ P.denom*(4*C^P.J*r))
    (width : P.denom*w = 1) :
    1 ≤ P.rate*(r/65536) ∧ 1 ≤ P.rate*(r/32*w) := by
  have eq : (P.rate:ℚ) = 128*C^P.J*P.denom^2 := by
    unfold rate C denom R
    push_cast
    rfl
  rw [eq]
  have big := P.denom_le hL
  constructor
  · linarith only [mul_le_mul_of_nonneg_left low (show 0 ≤ P.denom by linarith),big]
  · have key : 128*C^P.J*P.denom^2*(r/32*w) =
        P.denom*(4*C^P.J*r)*(P.denom*w) := by ring
    rwa [key,width,mul_one]

end Polylog.Fund.Plan

