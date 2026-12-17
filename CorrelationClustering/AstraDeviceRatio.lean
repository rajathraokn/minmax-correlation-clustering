import CorrelationClustering.AstraDeviceBorrow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def pairColumns : ℕ → ℕ → ℕ → Columns
  | 0, _, _ => []
  | w+1, x, y => (decide (x%2 = 1),decide (y%2 = 1)) :: pairColumns w (x/2) (y/2)

theorem ratio_columns (w x y : ℕ) (hx : x < 2^w) (hy : y < 2^w) :
    let a := pairColumns w x y
    a.length = w ∧ columnValue Prod.fst a = x ∧ columnValue Prod.snd a = y := by
  induction w generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    simp [pairColumns,columnValue,show x = 0 by omega,show y = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at hx hy
    obtain ⟨l,a,b⟩ := ih (x/2) (y/2) (by omega) (by omega)
    have digit (k : ℕ) : (decide (k%2 = 1)).toNat + 2*(k/2) = k := by
      by_cases h : k%2 = 1 <;> simp [h] <;> omega
    simp only [pairColumns,List.length_cons,columnValue,l,a,b,digit,and_self]

#print axioms ratio_columns
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def ratioColumns (x : ℚ) := pairColumns (digits x) x.num.natAbs x.den

theorem ratio_digits (x : ℚ) :
    (ratioColumns x).length = digits x ∧ columnValue Prod.fst (ratioColumns x) = x.num.natAbs ∧
    columnValue Prod.snd (ratioColumns x) = x.den := by
  exact ratio_columns _ _ _ (Nat.size_le.mp (le_max_left _ _)) (Nat.size_le.mp (le_max_right _ _))

#print axioms ratio_digits
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ratio_order (x : ℚ) (u : ℕ) :
    x ≤ (2 : ℚ)/(256*u) ↔ x.num ≤ 0 ∨ (0 < 128*u ∧ x.num.natAbs*(128*u) ≤ x.den) := by
  have dn : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  conv_lhs => lhs; rw [← Rat.num_div_den x]
  by_cases hu : u = 0
  · subst u
    simp [div_le_iff₀ dn]
  have pos : (0 : ℚ) < 256*u := by positivity
  rw [div_le_div_iff₀ dn pos]
  have e : (x.num : ℚ) * (256*u) ≤ 2*x.den ↔ x.num * (256*(u : ℤ)) ≤ 2*x.den := by
    norm_cast
  rw [e]
  have hp : (0 : ℤ) ≤ 256*u := by positivity
  by_cases hn : x.num ≤ 0
  · exact iff_of_true ((mul_nonpos_of_nonpos_of_nonneg hn hp).trans (by positivity)) (Or.inl hn)
  · have eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
    have g : x.num.natAbs*(128*u) ≤ x.den ↔ x.num * (128*(u : ℤ)) ≤ x.den := by
      rw [← eq]
      norm_cast
    rw [g,or_iff_right hn,and_iff_right (by positivity : 0 < 128*u)]
    constructor <;> intro h <;> linarith

#print axioms ratio_order
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def ratioAnswer (x : ℚ) (d : ℕ) :=
  decide (x.num ≤ 0) || (decide (0 < d) && decide (x.num.natAbs*d ≤ x.den))

theorem ratio_probe (x : ℚ) (u : ℕ) :
    ratioAnswer x (128*u) = (test x 2 (256*u)).1.1 := by
  rw [test_eq,Bool.eq_iff_iff]
  simp only [ratioAnswer,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Nat.cast_mul,Nat.cast_ofNat,Int.cast_ofNat,ratio_order]

#print axioms ratio_probe
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
