import CorrelationClustering.AstraDeviceBottomSplit

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Strict comparison even when the denominator parameter vanishes. -/
theorem strict_order (x : ℚ) (d : ℕ) :
    x < (1 : ℚ)/d ↔ x.num < 0 ∨ (0 < d ∧ x.num.natAbs*d < x.den) := by
  have dn : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  conv_lhs => lhs; rw [← Rat.num_div_den x]
  by_cases hd : d = 0
  · subst d
    simp [div_lt_iff₀ dn]
  have pos : (0 : ℚ) < d := by positivity
  rw [div_lt_div_iff₀ dn pos,one_mul]
  have e : (x.num : ℚ)*d < x.den ↔ x.num*(d : ℤ) < x.den := by norm_cast
  rw [e]
  by_cases hn : x.num < 0
  · exact iff_of_true ((mul_neg_of_neg_of_pos hn (by positivity : 0 < (d : ℤ))).trans
      (by positivity)) (Or.inl hn)
  · rw [or_iff_right hn,and_iff_right (Nat.pos_of_ne_zero hd)]
    have eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
    rw [← eq]
    norm_cast

#print axioms strict_order
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def strictAnswer (x : ℚ) (d : ℕ) :=
  decide (x.num < 0) || (decide (0 < d) && decide (x.num.natAbs*d < x.den))

theorem strict_probe (x : ℚ) (d : ℕ) :
    strictAnswer x d = (test x 1 d).1.2 := by
  rw [test_eq,Bool.eq_iff_iff]
  simp only [strictAnswer,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Int.cast_one,strict_order]

#print axioms strict_probe
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
