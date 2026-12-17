import CorrelationClustering.AstraRatioBound

namespace CorrelationClustering.Astra.Exec.Bits.Radial

def span (x : ℚ) (j : ℤ) (d : ℕ) :=
  max (max x.num.natAbs.size x.den.size) (max j.natAbs.size d.size)

/-- Both boundary conventions from one signed cross product difference. -/
def cross (x : ℚ) (j : ℤ) (d : ℕ) :=
  let w := span x j d
  let a := product w x.num d
  let b := product w j x.den
  let z := combine (w+w) a.1 (-b.1)
  ((!polarity (-z.1),polarity z.1),a.2+b.2+z.2+4*w+4)

def cmpFee (w : ℕ) := mulFee w+mulFee w+(w+w+(w+w)+1)+4*w+4

theorem signs (x : ℚ) (j : ℤ) (d : ℕ) (hd : 0 < d) :
    let a := x.num*(d : ℤ) + -(j*x.den)
    (!polarity (-a),polarity a) = (decide (x ≤ (j : ℚ)/d),decide (x < (j : ℚ)/d)) := by
  have n : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have m : (0 : ℚ) < d := by exact_mod_cast hd
  have le : x ≤ (j : ℚ)/d ↔ x.num*(d : ℤ) ≤ j*x.den := by
    conv_lhs => lhs; rw [← Rat.num_div_den x]
    rw [div_le_div_iff₀ n m]
    norm_cast
  have lt : x < (j : ℚ)/d ↔ x.num*(d : ℤ) < j*x.den := by
    conv_lhs => lhs; rw [← Rat.num_div_den x]
    rw [div_lt_div_iff₀ n m]
    norm_cast
  dsimp only
  apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;> simp [polarity,le,lt]

theorem cross_spec (x : ℚ) (j : ℤ) (d : ℕ) (hd : 0 < d) :
    (cross x j d).1 = (decide (x ≤ (j : ℚ)/d),decide (x < (j : ℚ)/d)) ∧
    (cross x j d).2 ≤ cmpFee (span x j d) := by
  let w := span x j d
  have a : x.num.natAbs < 2^w := Nat.size_le.mp (by unfold w span; omega)
  have b : x.den < 2^w := Nat.size_le.mp (by unfold w span; omega)
  have c : j.natAbs < 2^w := Nat.size_le.mp (by unfold w span; omega)
  have e : d < 2^w := Nat.size_le.mp (by unfold w span; omega)
  obtain ⟨p,hp⟩ := product_spec w _ d a e
  obtain ⟨q,hq⟩ := product_spec w _ x.den c b
  obtain ⟨z,hz⟩ := combine_spec (w+w) (x.num*d) (-(j*x.den))
    (by rw [pow_add,Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_lt_mul'' a e)
    (by rw [pow_add,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_lt_mul'' c b)
  unfold w at *
  simp only [cross,p,q,z,cmpFee]
  exact ⟨signs x j d hd,by omega⟩

#print axioms cross_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
