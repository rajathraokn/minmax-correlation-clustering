import CorrelationClustering.AstraExponent
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-! The integer parameters used by the algorithm. Only the analysis takes
real square roots. The algorithm stores Z = A² and the integer threshold. -/
namespace CorrelationClustering.Astra

def rounds (n : ℕ) := n.log2 + 1
def rootA (n r : ℕ) : ℕ := 2 ^ (n.log2 / (r+2) + 1)
def lightZ (k Z : ℕ) := 524288*k*Z
def heavyZ (k Z : ℕ) := k^2*Z
def threshold (B Z r : ℕ) := Nat.sqrt (B^2 * Z^r)

theorem rounds_spec (n : ℕ) (hn : 0 < n) :
    0 < rounds n ∧ Real.log n ≤ rounds n ∧ n < 2 ^ rounds n ∧
    (rounds n : ℝ) ≤ 2 * Real.log n + 1 := by
  have enough : n < 2 ^ rounds n := by
    rw [rounds,Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have low : (2 : ℝ)^n.log2 ≤ n := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have high : (n : ℝ) < (2 : ℝ)^rounds n := by exact_mod_cast enough
  refine ⟨Nat.succ_pos _,?_,enough,?_⟩
  · have h := Real.log_le_log (by positivity) high.le
    rw [Real.log_pow] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]))
  · have h := Real.log_le_log (by positivity) low
    rw [Real.log_pow] at h
    have half : 1/2 ≤ Real.log 2 := by
      have t := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
      rw [Real.log_inv] at t
      linarith
    unfold rounds
    push_cast
    linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) n.log2)]

theorem root_fits (n r : ℕ) (hn : 0 < n) {B : ℝ} (hb : 1 ≤ B) :
    Fits n B 1 (rootA n r) r := by
  have ha : 1 ≤ (rootA n r : ℝ) := by
    exact_mod_cast (show 1 ≤ rootA n r from Nat.one_le_pow _ _ (by decide))
  refine ⟨ha,zero_lt_one,le_rfl,by nlinarith,?_⟩
  have step : rounds n ≤ (n.log2 / (r+2) + 1) * (r+2) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < r+2)).mp (Nat.lt_succ_self _)
  have bound : n ≤ rootA n r ^ (r+2) := by
    rw [rootA,← pow_mul]
    exact (rounds_spec n hn).2.2.1.le.trans (Nat.pow_le_pow_right (by decide) step)
  rw [mul_one]
  exact le_trans (by exact_mod_cast bound) (le_mul_of_one_le_left (by positivity) hb)

theorem root_bound (n r : ℕ) (hn : 0 < n) {ε : ℝ} (he : 0 < ε) (depth : 4 / ε ≤ r) :
    (rootA n r : ℝ)^2 ≤ 4 * (n : ℝ)^(ε/2) := by
  let a := (2 : ℝ) ^ (n.log2 / (r+2))
  have small : a^(r+2) ≤ (n : ℝ) := by
    unfold a
    rw [← pow_mul]
    apply le_trans (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (Nat.div_mul_le_self n.log2 (r+2)))
    rw [Nat.log2_eq_log_two]
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have exponent : 1 ≤ ε/4 * ↑(r+2 : ℕ) := by
    push_cast
    linarith [(div_le_iff₀ he).mp depth]
  have low : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have le : a ≤ (n : ℝ)^(ε/4) := by
    apply le_of_pow_le_pow_left₀ (n := r+2) (by omega) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ))]
    have h := Real.rpow_le_rpow_of_exponent_le low exponent
    rw [Real.rpow_one] at h
    exact small.trans h
  have e : (rootA n r : ℝ) = 2*a := by simp [rootA,a,pow_succ',Nat.cast_pow]
  rw [e,mul_pow,show (2 : ℝ)^2 = 4 by norm_num]
  have h := pow_le_pow_left₀ (by unfold a; positivity) le 2
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ)),
    show ε/4 * (↑(2 : ℕ) : ℝ) = ε/2 by push_cast; ring] at h
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem threshold_eq (B Z r : ℕ) :
    threshold B Z r = ⌊(B : ℝ) * (Real.sqrt Z)^r⌋₊ := by
  have e : ((B : ℝ) * Real.sqrt Z ^ r)^2 = ↑(B^2 * Z^r : ℕ) := by
    rw [mul_pow,← pow_mul,mul_comm r, pow_mul,Real.sq_sqrt (by positivity)]
    push_cast; rfl
  apply eq_of_forall_le_iff
  intro m
  rw [threshold,Nat.le_sqrt',Nat.le_floor_iff (by positivity)]
  have iff : (m : ℝ)^2 ≤ ((B : ℝ) * Real.sqrt Z ^ r)^2 ↔
      (m : ℝ) ≤ B * Real.sqrt Z ^ r := sq_le_sq₀ (by positivity) (by positivity)
  rw [← iff,e]
  norm_cast

theorem child_scales (k Z : ℕ) :
    Real.sqrt (lightZ k Z) = Real.sqrt (524288 * k * (Real.sqrt Z)^2) ∧
    Real.sqrt (heavyZ k Z) = k * Real.sqrt Z := by
  simp [lightZ,heavyZ,Real.sq_sqrt,Real.sqrt_mul,Real.sqrt_sq]

def dyadicLoss (n B r : ℕ) := (2097152 * (rounds n)^2)^r * B * (rootA n r)^2

/-- Feed the integer scales into the actual depth induction. -/
theorem dyadic_rounding {V : Type*} [DecidableEq V] (S : Finset V) (pos : V → Finset V)
    (B r : ℕ) (hb : 0 < B) (hn : 0 < S.card) (J : Moments V) (ok : Valid J pos B r) :
    Rounded J S pos 1 (dyadicLoss S.card B r) := by
  obtain ⟨hk,size,enough,_⟩ := rounds_spec S.card hn
  have fits := root_fits S.card r hn (B := B) (by exact_mod_cast hb)
  refine (depth_rounding pos B (by positivity) _ hk r S 1 _ size enough fits J ok).mono ?_
  apply Nat.floor_le_of_le
  unfold dyadicLoss
  push_cast
  exact le_rfl

theorem dyadic_cost (n B r : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) (depth : 4/ε ≤ r) :
    (dyadicLoss n B r : ℝ) + 2 * B ≤
      (4 * (2097152 * (2 / (ε / (4*r)) + 1)^2)^r + 2) * (n : ℝ)^ε * B := by
  have hr : 0 < r := by
    exact_mod_cast (show (0 : ℝ) < r from lt_of_lt_of_le (by positivity) depth)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hf := absorb_rounds n ε hn' he _ r hr (rounds_spec n hn).2.2.2
  have hh := root_bound n r hn he depth
  let C := (2097152 * (2 / (ε / (4*r)) + 1)^2)^r
  have prod : (n : ℝ)^(ε/2) * (n : ℝ)^(ε/2) = (n : ℝ)^ε := by
    rw [← Real.rpow_add (by positivity : 0 < (n : ℝ))]; congr 1; ring
  unfold dyadicLoss
  push_cast
  calc
    _ ≤ C * (n : ℝ)^(ε/2) * B * (4 * (n : ℝ)^(ε/2)) + 2 * (n : ℝ)^ε * B := by
      have hc : 0 ≤ C := by unfold C; positivity
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hf (by positivity))
        hh (by positivity) (by change 0 ≤ C * _ * _; positivity))
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
          (Real.one_le_rpow hn' he.le)) (by positivity))
    _ = (4*C + 2) * (n : ℝ)^ε * B := by linear_combination 4*C*B*prod

#print axioms dyadic_rounding
#print axioms dyadic_cost
#print axioms threshold_eq
#print axioms child_scales
end CorrelationClustering.Astra
