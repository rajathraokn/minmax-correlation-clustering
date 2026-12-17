import CorrelationClustering.AstraDeviceDepthSerial

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/- The stored radius numerator is signed. A negative radius uses the
   complement of a strict test. Zero scale follows Lean's division by zero. -/
theorem radius_nonneg (x : ℚ) (j d : ℕ) :
    x ≤ (j : ℚ)/d ↔ x.num ≤ 0 ∨ (0 < d ∧ x.num.natAbs*d ≤ j*x.den) := by
  have dn : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  conv_lhs => lhs; rw [← Rat.num_div_den x]
  by_cases hd : d = 0
  · subst d
    simp [div_le_iff₀ dn]
  rw [div_le_div_iff₀ dn (by positivity)]
  have e : (x.num : ℚ)*d ≤ (j : ℚ)*x.den ↔ x.num*(d : ℤ) ≤ (j : ℤ)*x.den := by norm_cast
  rw [e]
  by_cases hn : x.num ≤ 0
  · exact iff_of_true ((mul_nonpos_of_nonpos_of_nonneg hn (by positivity : 0 ≤ (d : ℤ))).trans
      (by positivity)) (Or.inl hn)
  · rw [or_iff_right hn,and_iff_right (Nat.pos_of_ne_zero hd)]
    have eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
    rw [← eq]
    norm_cast

theorem radius_negative (x : ℚ) (k d : ℕ) :
    x ≤ -((k+1 : ℕ) : ℚ)/d ↔
      ¬ (0 < x.num ∨ (0 < d ∧ x.num.natAbs*d ≤ (k+1)*x.den-1)) := by
  have dn : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  conv_lhs => lhs; rw [← Rat.num_div_den x]
  by_cases hd : d = 0
  · subst d
    simp [div_le_iff₀ dn]
  rw [div_le_div_iff₀ dn (by positivity)]
  have e : (x.num : ℚ)*d ≤ -((k+1 : ℕ) : ℚ)*x.den ↔
      x.num*(d : ℤ) ≤ -((k+1 : ℕ) : ℤ)*x.den := by norm_cast
  rw [e,and_iff_right (Nat.pos_of_ne_zero hd)]
  by_cases hn : 0 < x.num
  · have pos := mul_pos hn (by positivity : 0 < (d : ℤ))
    have nonpos : -((k+1 : ℕ) : ℤ)*(x.den : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
    exact iff_of_false (not_le_of_gt (nonpos.trans_lt pos)) (fun h => h (.inl hn))
  · have eq : (x.num.natAbs : ℤ) = -x.num := by omega
    have pos : 0 < (k+1)*x.den := Nat.mul_pos (by omega) x.den_pos
    rw [or_iff_right hn,neg_mul,le_neg,← neg_mul,← eq]
    norm_cast
    omega

abbrev RadiusQuery := ℚ × ℤ

def radiusSign (q : RadiusQuery) := decide (q.2 < 0)

def radiusFree (q : RadiusQuery) :=
  if radiusSign q then decide (0 < q.1.num) else decide (q.1.num ≤ 0)

def radiusLimit (q : RadiusQuery) :=
  q.2.natAbs*q.1.den - (radiusSign q).toNat

def radiusRaw (q : RadiusQuery) (d : ℕ) :=
  radiusFree q || (decide (0 < d) && decide (q.1.num.natAbs*d ≤ radiusLimit q))

theorem radius_answer (q : RadiusQuery) (d : ℕ) :
    (radiusSign q ^^ radiusRaw q d) = (test q.1 q.2 d).1.1 := by
  obtain ⟨x,j⟩ := q
  rw [test_eq,Bool.eq_iff_iff]
  cases j with
  | ofNat j =>
    have e : radiusSign (x,Int.ofNat j) = false := by
      unfold radiusSign
      exact decide_eq_false (not_lt_of_ge (Int.ofNat_nonneg j))
    simp only [radiusRaw,radiusFree,radiusLimit,e]
    simpa using (radius_nonneg x j d).symm
  | negSucc k =>
    have e : radiusSign (x,Int.negSucc k) = true := by
      unfold radiusSign
      exact decide_eq_true (by omega)
    simp only [radiusRaw,radiusFree,radiusLimit,e,show (Int.negSucc k).natAbs = k+1 from rfl]
    simpa [Int.negSucc_eq,imp_iff_not_or] using (radius_negative x k d).symm

#print axioms radius_nonneg
#print axioms radius_negative
#print axioms radius_answer
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
