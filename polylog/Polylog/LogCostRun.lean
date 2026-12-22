import Polylog.FocusRun

/-! Bound the integer level by a fixed multiple of the natural logarithm. The empty graph uses Lean's total logarithm at zero. -/

namespace Polylog.Exact.Induced
open Polylog.Units

section
theorem log_nonneg (n : ℕ) : 0 ≤ Real.log (2 * (n:ℝ)) := by
  by_cases hn : n = 0
  · simp [hn]
  have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact Real.log_nonneg (by linarith only [h])

theorem level_log (n : ℕ) :
    (Graph.level n : ℝ) ≤ (2 / Real.log 2) * Real.log (2 * (n:ℝ)) := by
  by_cases zero : n = 0
  · subst n
    rw [show Graph.level 0 = 0 by decide]
    simp
  have large : 1 < 2*n := by omega
  let k := Graph.level n
  have pred : 2^(k-1) < 2*n := by
    simpa only [k,Graph.level,Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self 2 large
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero
  have p : (2:ℝ)^(k-1) < 2*(n:ℝ) := by exact_mod_cast pred
  have l : ((k-1 : ℕ):ℝ)*Real.log 2 < Real.log (2*(n:ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by positivity) p
  have base : Real.log 2 ≤ Real.log (2*(n:ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith only [hn])
  have step : (k:ℝ) ≤ ((k-1 : ℕ):ℝ)+1 := by
    exact_mod_cast (show k ≤ k-1+1 by omega)
  change (k:ℝ) ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ pos]
  linarith only [mul_le_mul_of_nonneg_right step pos.le,l,base]
end

/-! The constant is uniform over all inputs, including zero-cost instances. The proof never divides by the optimum. -/

section
noncomputable def factor (ε : ℝ) : ℝ := 2^98 * (2 / Real.log 2)^(3+ε)

theorem factor_pos (ε : ℝ) : 0 < factor ε := by
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold factor
  positivity

theorem natural_log_bound {ε : ℝ} (he : 0 < ε) (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    2^98 * (Graph.level n : ℝ)^(3+ε) * z ≤
      factor ε * Real.log (2*(n:ℝ))^(3+ε) * z := by
  have zero : 0 ≤ 2 / Real.log 2 := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have lift := Real.rpow_le_rpow (Nat.cast_nonneg _) (level_log n) (show 0 ≤ 3+ε by linarith)
  rw [Real.mul_rpow zero (log_nonneg n)] at lift
  unfold factor
  rw [mul_assoc ((2:ℝ)^98) ((2 / Real.log 2)^(3+ε))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lift (by positivity)) hz
end

/-! State the exact approximation with the natural logarithm and the scale parameter chosen before any graph. This is a semantic guarantee for the existing solver. -/

section
theorem natural_approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, ∃ hb : 0 < b, ∀ (V : Type) [LinearOrder V] (G : Graph V)
      [DecidableRel G.hard], (∃ h, G.feasible h) →
      ∃ f g, solveOn G b hb = some f ∧ G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ factor ε * Real.log (2*(G.verts.card:ℝ))^(3+ε) *
          (worst G g : ℝ) := by
  obtain ⟨b,hb,correct⟩ := arbitrary_vertices ε he
  refine ⟨b,hb,?_⟩
  intro V ord G rel feasible
  obtain ⟨f,g,answer,ok,opt,le⟩ := correct V G feasible
  refine ⟨f,g,answer,ok,opt,le.trans (natural_log_bound he _ ?_)⟩
  have cost : 0 ≤ worst G g := by unfold worst; positivity
  exact_mod_cast cost
end

end Polylog.Exact.Induced
