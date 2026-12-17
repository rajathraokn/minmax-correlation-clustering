import CorrelationClustering.AstraDepth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CorrelationClustering.Astra

/-- A logarithmic number of rounds suffices, including for N = 1. -/
theorem round_count (N : ℕ) (hn : 1 ≤ N) :
    ∃ k : ℕ, 0 < k ∧ Real.log N ≤ k ∧ N < 2 ^ k ∧ (k : ℝ) ≤ 2 * Real.log N + 1 := by
  let k := ⌊2 * Real.log N⌋₊ + 1
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have nonneg := Real.log_nonneg hn'
  have strict : 2 * Real.log N < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (2 * Real.log N)
  refine ⟨k,by unfold k; omega,by linarith,?_,?_⟩
  · have half : 1/2 ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
      rw [Real.log_inv] at h
      linarith
    have le : (N : ℝ) < (2 : ℝ)^k := by
      apply (Real.log_lt_log_iff (by linarith) (by positivity)).mp
      rw [Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) k)]
    exact_mod_cast le
  · unfold k
    push_cast
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl

/-- Absorb the logarithms into half the target exponent. -/
theorem absorb_rounds (n ε : ℝ) (hn : 1 ≤ n) (he : 0 < ε) (k r : ℕ) (hr : 0 < r)
    (bound : (k : ℝ) ≤ 2 * Real.log n + 1) :
    (2097152 * (k : ℝ)^2)^r ≤
      (2097152 * (2 / (ε / (4*r)) + 1)^2)^r * n^(ε/2) := by
  let σ := ε / (4*r)
  have hs : 0 < σ := by unfold σ; positivity
  have hn' : 0 < n := by linarith
  have lg := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn' σ)
  rw [Real.log_rpow hn'] at lg
  have hk : (k : ℝ) ≤ (2/σ + 1) * n^σ := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    rw [add_comm _ (n^σ)]
    apply le_add_of_sub_left_le
    rw [le_div_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right bound hs.le,Real.one_le_rpow hn hs.le,
      mul_le_mul_of_nonneg_right (Real.one_le_rpow hn hs.le) hs.le]
  calc
    _ ≤ (2097152 * ((2/σ+1)*n^σ)^2)^r := by gcongr
    _ = (2097152 * (2/σ+1)^2)^r * n^(ε/2) := by
      rw [mul_pow (2/σ+1), ← mul_assoc, mul_pow, ← pow_mul,
        ← Real.rpow_mul_natCast hn'.le]
      have eq : σ * ↑(2*r : ℕ) = ε/2 := by
        unfold σ; push_cast; field_simp; ring
      rw [eq]

/-- At the root, depth ceil(4/ε) allows A² = n^(ε/2). -/
theorem epsilon_scale (n B ε : ℝ) (hn : 1 ≤ n) (hb : 1 ≤ B) (he : 0 < ε) :
    Fits n B 1 (n^(ε/4)) ⌈4/ε⌉₊ := by
  have ha := Real.one_le_rpow hn (show 0 ≤ ε/4 by positivity)
  refine ⟨ha,zero_lt_one,le_rfl,by nlinarith,?_⟩
  rw [mul_one,← Real.rpow_mul_natCast (by linarith : 0 ≤ n)]
  have exponent : 1 ≤ ε/4 * ↑(⌈4/ε⌉₊ + 2 : ℕ) := by
    push_cast
    linarith [(div_le_iff₀ he).mp (Nat.le_ceil (4/ε))]
  have h := Real.rpow_le_rpow_of_exponent_le hn exponent
  rw [Real.rpow_one] at h
  exact h.trans (le_mul_of_one_le_left (by linarith) hb)

#print axioms round_count
#print axioms absorb_rounds
#print axioms epsilon_scale
end CorrelationClustering.Astra
