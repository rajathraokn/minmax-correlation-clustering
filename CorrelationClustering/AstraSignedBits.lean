import CorrelationClustering.AstraDivide
import CorrelationClustering.AstraWidths

namespace CorrelationClustering.Astra.Exec.Bits

def polarity (x : ℤ) := decide (x < 0)

def signed (s : Bool) (x : ℕ) : ℤ := if s then -(x : ℤ) else x

theorem signed_abs (x : ℤ) : signed (polarity x) x.natAbs = x := by
  simp only [signed,polarity,decide_eq_true_eq]
  split <;> omega

theorem signed_mul (x y : ℤ) :
    signed (polarity x != polarity y) (x.natAbs * y.natAbs) = x*y := by
  conv_rhs => rw [← signed_abs x,← signed_abs y]
  cases polarity x <;> cases polarity y <;> simp [signed]

def product (w : ℕ) (x y : ℤ) : ℤ × ℕ :=
  let z := mul w y.natAbs w x.natAbs
  (signed (polarity x != polarity y) z.1,z.2+1)

def mulFee (w : ℕ) := w*(w+w+1)+1

theorem product_spec (w : ℕ) (x y : ℤ) (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (product w x y).1 = x*y ∧ (product w x y).2 ≤ mulFee w := by
  obtain ⟨eq,le⟩ := mul_spec w _ hy w _ hx
  simp only [product,eq,signed_mul,mulFee]
  exact ⟨trivial,Nat.add_le_add_right le _⟩

def combine (w : ℕ) (x y : ℤ) : ℤ × ℕ :=
  let u := x.natAbs
  let v := y.natAbs
  if polarity x = polarity y then
    (signed (polarity x) (adc w u v 0).1,w+1)
  else if compareLE w u v 0 then
    (signed (polarity y) (subBits w v u 0),w+w+1)
  else (signed (polarity x) (subBits w u v 0),w+w+1)

theorem combine_spec (w : ℕ) (x y : ℤ) (hx : x.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    (combine w x y).1 = x+y ∧ (combine w x y).2 ≤ w+w+1 := by
  simp only [combine,adc_spec w _ _ 0 hx hy (by decide),compare_spec w _ _ 0 hx hy (by decide),
    add_zero,decide_eq_true_eq]
  split
  · next eq =>
      have ex := signed_abs x
      have ey := signed_abs y
      rw [← eq] at ey
      cases h : polarity x <;> simp only [h,signed,Bool.false_eq_true,if_false,if_true] at ex ey ⊢ <;> constructor <;> omega
  next diff =>
    have ex := signed_abs x
    have ey := signed_abs y
    split
    next le =>
      rw [subBits_spec _ _ _ _ hy (by decide) (by omega)]
      have hl : x.natAbs ≤ y.natAbs := by omega
      cases h : polarity x <;> cases g : polarity y
      · exact (diff (h.trans g.symm)).elim
      · simp only [h,g,signed,Bool.false_eq_true,if_false,if_true,add_zero,
          Int.natCast_sub hl] at ex ey ⊢
        constructor <;> omega
      · simp only [h,g,signed,Bool.false_eq_true,if_false,if_true,add_zero,
          Int.natCast_sub hl] at ex ey ⊢
        constructor <;> omega
      · exact (diff (h.trans g.symm)).elim
    next le =>
      rw [subBits_spec _ _ _ _ hx (by decide) (by omega)]
      have hl : y.natAbs ≤ x.natAbs := by omega
      cases h : polarity x <;> cases g : polarity y
      · exact (diff (h.trans g.symm)).elim
      · simp only [h,g,signed,Bool.false_eq_true,if_false,if_true,add_zero,
          Int.natCast_sub hl] at ex ey ⊢
        constructor <;> omega
      · simp only [h,g,signed,Bool.false_eq_true,if_false,if_true,add_zero,
          Int.natCast_sub hl] at ex ey ⊢
        constructor <;> omega
      · exact (diff (h.trans g.symm)).elim

/-- Canonical signed numerator and positive denominator, including the
total division convention at zero. -/
def canonical (w : ℕ) (u d : ℤ) : (ℤ × ℕ) × ℕ :=
  if compareLE w d.natAbs 0 0 then ((0,1),w) else
  let z := reducePair w u.natAbs d.natAbs
  ((signed (polarity u != polarity d) z.1,z.2.1),w+1+z.2.2)

def word (x : ℚ) := (x.num,x.den)

theorem canonical_spec (w : ℕ) (u d : ℤ) (hu : u.natAbs < 2^w) (hd : d.natAbs < 2^w) :
    (canonical w u d).1 = word (Rat.divInt u d) ∧
    (canonical w u d).2 ≤ w+1+reduceFee w := by
  rw [canonical,compare_spec w _ 0 0 hd (by positivity) (by decide)]
  by_cases zero : d = 0
  · subst d
    simp [word,Rat.divInt_eq_div]
    omega
  let x := Rat.divInt u d
  obtain ⟨a,b,c⟩ := reducePair_spec w u d x zero hu hd rfl
  have pos : 0 < d.natAbs := Int.natAbs_pos.mpr zero
  have sign : signed (polarity u != polarity d) x.num.natAbs = x.num := by
    obtain ⟨k,ku,kd⟩ := Rat.num_den_mk zero (show x = Rat.divInt u d from rfl)
    have nz : k ≠ 0 := by intro e; rw [e,zero_mul] at kd; exact zero kd
    have den : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
    rw [ku,kd]
    simp only [signed,polarity,mul_neg_iff,bne_iff_ne,ne_eq,decide_eq_decide]
    split <;> omega
  rw [if_neg (by simp [pos.ne'])]
  simp only [a,b,sign]
  exact ⟨rfl,Nat.add_le_add_left c _⟩

#print axioms product_spec
#print axioms combine_spec
#print axioms canonical_spec
end CorrelationClustering.Astra.Exec.Bits
