import CorrelationClustering.AstraScale

namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V]

theorem Rounded.mono {J : Moments V} {S : Finset V} {pos : V → Finset V}
    {D : ℝ} {a b : ℕ} (h : Rounded J S pos D a) (le : a ≤ b) : Rounded J S pos D b := by
  obtain ⟨g,d,c⟩ := h
  exact ⟨g,d,fun v hv => (c v hv).trans le⟩

omit [DecidableEq V] in
theorem log_subset {S U : Finset V} (sub : U ⊆ S) {k : ℕ}
    (size : Real.log S.card ≤ k) : Real.log U.card ≤ k := by
  by_cases e : U = ∅
  · simp [e]
  have hp : (0 : ℝ) < U.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e)
  exact (Real.log_le_log hp (by exact_mod_cast Finset.card_le_card sub)).trans size

/-- Fixed-depth rounding at scale A². The light and heavy recursive calls
use different scales so that each depth costs only two powers of k. -/
theorem depth_rounding (pos : V → Finset V) (B : ℝ) (hb : 0 < B) (k : ℕ) (hk : 0 < k)
    (r : ℕ) (S : Finset V) (D A : ℝ) (size : Real.log S.card ≤ k) (enough : S.card < 2 ^ k)
    (fits : Fits S.card B D A r) (J : Moments V) (ok : Valid J pos B r) :
    Rounded J S pos D ⌊(2097152 * (k : ℝ)^2)^r * B * A^2⌋₊ := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  induction r generalizing S D A J with
  | zero =>
    apply (rounded_base J S pos D fits.2.1).mono
    apply Nat.le_floor
    rw [pow_zero,one_mul]
    exact fits.2.2.2.2.trans (by
      simp only [zero_add]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb.le fits.2.2.1) (sq_nonneg _))
  | succ r ih =>
    have ha := fits.1
    have ha' : 0 < A := by linarith
    let F := (2097152 * (k : ℝ)^2)^r
    let μ := 1/(128*A^2)
    let R := μ / 256
    let t := 1/(524288*k*A^2)
    let M := ⌊B * A^r⌋₊
    let X := Real.sqrt (524288*k*A^2)
    let L := ⌊F * B * X^2⌋₊
    let C := ⌊F * B * (k*A)^2⌋₊
    have hf : 1 ≤ F := one_le_pow₀ (by nlinarith [show 1 ≤ (k : ℝ)^2 by nlinarith])
    have ht : 0 < t := by unfold t; positivity
    have hμ : 0 < μ := by unfold μ; positivity
    have room : 128 * μ ≤ D := by
      unfold μ
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith [fits.2.2.2.1]
    have scale : R = 8 * (↑(2*k : ℕ) : ℝ) * t := by
      unfold R μ t
      push_cast
      field_simp
      ring
    have radius : μ = 256 * R := by unfold R; ring
    refine (valid_step S pos D μ R t B k M L C r hk ht hb.le scale radius room size enough J ok
      ?_ ?_).mono ?_
    · intro P sub small W good
      have n : (P.card : ℝ) ≤ B*A^r :=
        le_trans (by exact_mod_cast small) (Nat.floor_le (by positivity))
      exact ih P t X (log_subset sub size) (lt_of_le_of_lt (Finset.card_le_card sub) enough)
        (light_scale ha hk1 hb n) W good
    · intro H sub K many n pack W good
      have upper := residual_size fits hk1 hb
      have m : B * A^r ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
      exact ih H (1/K) (k*A) (log_subset sub size) (lt_of_le_of_lt (Finset.card_le_card sub) enough)
        (heavy_scale ha hk1 hb (by exact_mod_cast many) m (n.trans upper) (pack.trans upper)) W good
    · apply Nat.le_floor
      rw [pow_succ']
      push_cast
      apply le_trans _ (step_cost hf hk1 ha hb)
      have hf' : 0 < F := by linarith
      have l : (L : ℝ) ≤ F * B * X^2 := Nat.floor_le (by positivity)
      have c : (C : ℝ) ≤ F * B * (k*A)^2 := Nat.floor_le (by positivity)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add l (Nat.floor_le (by positivity))) (by positivity)) c) (Nat.floor_le (by positivity))

#print axioms depth_rounding
end CorrelationClustering.Astra
