import CorrelationClustering.AstraCross

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def test (x : ℚ) (j : ℤ) (d : ℕ) :=
  let z := if emptyFuel d.size d then cross x 0 1 else cross x j d
  (z.1,z.2+2*d.size+1)

theorem test_eq (x : ℚ) (j : ℤ) (d : ℕ) :
    (test x j d).1 = (decide (x ≤ (j : ℚ)/d),decide (x < (j : ℚ)/d)) := by
  have t := emptyFuel_spec (Nat.size_le.mp (le_refl d.size))
  by_cases h : d = 0
  · simp [test,t,h,(cross_spec x 0 1 (by decide)).1,emptyFuel_spec]
  · simp [test,t,h,(cross_spec x j d (Nat.pos_of_ne_zero h)).1]

def digits (x : ℚ) := max x.num.natAbs.size x.den.size

theorem digits_le {x : ℚ} {b : ℕ} (h : Width b x) : digits x ≤ b+1 := by
  have lt : 2^b < 2^(b+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact max_le (Nat.size_le.mpr (h.1.trans_lt lt)) (Nat.size_le.mpr (h.2.trans_lt lt))

theorem test_cost {x : ℚ} {j : ℤ} {d H : ℕ} (big : 16 ≤ H)
    (a : digits x ≤ H) (b : j.natAbs ≤ H) (c : d ≤ H) : (test x j d).2 ≤ H^4 := by
  have size {m : ℕ} (h : m ≤ H) : m.size ≤ H := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  have aux (i : ℤ) (l : ℕ) (u : i.natAbs ≤ H) (v : l ≤ H) (p : 0 < l) :
      (cross x i l).2 ≤ cmpFee H := by
    have le : span x i l ≤ H := max_le a (max_le (size u) (size v))
    apply (cross_spec x i l p).2.trans
    unfold cmpFee mulFee
    gcongr
  have high : cmpFee H + 2*d.size + 1 ≤ H^4 := by
    have := size c
    have h := Nat.mul_le_mul_right (H^2) big
    have k := Nat.mul_le_mul_right (H^3) big
    unfold cmpFee mulFee
    nlinarith
  simp only [test,emptyFuel_spec (Nat.size_le.mp (le_refl d.size)),decide_eq_true_eq]
  apply le_trans _ high
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  split
  · exact aux 0 1 (by simp) (by omega) (by decide)
  · exact aux j d b c (by omega)

#print axioms test_eq
#print axioms test_cost
end CorrelationClustering.Astra.Exec.Bits.Radial
