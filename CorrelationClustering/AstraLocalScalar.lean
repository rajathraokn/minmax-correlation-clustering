import CorrelationClustering.AstraTreeCompare

namespace CorrelationClustering.Astra.Exec.Bits.Radial

/-- The arithmetic routine already reduced its output. Only its two data fields survive. -/
def asRat (p : Fraction) (h : ∃ x, p = word x) : ℚ :=
  ⟨p.1,p.2,by rw [h.choose_spec]; exact h.choose.den_nz,
    by rw [h.choose_spec]; exact h.choose.reduced⟩

theorem asRat_eq (p : Fraction) {x : ℚ} (h : p = word x) : asRat p ⟨x,h⟩ = x := by
  subst p
  rfl

theorem fits_digits (x : ℚ) : Width (digits x) x :=
  ⟨(Nat.size_le.mp (le_max_left _ _)).le,(Nat.size_le.mp (le_max_right _ _)).le⟩

def field (div : Bool) (x y : ℚ) : ℚ × ℕ :=
  let b := max (digits x) (digits y)
  have a := (fits_digits x).mono (le_max_left (digits x) (digits y))
  have c := (fits_digits y).mono (le_max_right (digits x) (digits y))
  if div then
    let z := ratio (b+1) (word x) (word y)
    (asRat z.1 ⟨x/y,(ratio_spec a c).1⟩,z.2)
  else
    let z := plus (b+1) (word x) (word y)
    (asRat z.1 ⟨x+y,(plus_spec a c).1⟩,z.2)

theorem field_eq (div : Bool) (x y : ℚ) :
    (field div x y).1 = if div then x/y else x+y := by
  have a := (fits_digits x).mono (le_max_left (digits x) (digits y))
  have c := (fits_digits y).mono (le_max_right (digits x) (digits y))
  cases div
  · exact asRat_eq _ (plus_spec a c).1
  · exact asRat_eq _ (ratio_spec a c).1

theorem field_cost (div : Bool) {x y : ℚ} {b : ℕ} (a : Width b x) (c : Width b y) :
    (field div x y).2 ≤ scalarFee (b+1) := by
  have t := scalar_cost ((fits_digits x).mono (le_max_left (digits x) (digits y)))
    ((fits_digits y).mono (le_max_right (digits x) (digits y)))
  have le : max (digits x) (digits y) ≤ b+1 := max_le (digits_le a) (digits_le c)
  apply le_trans (b := scalarFee (max (digits x) (digits y)))
  · cases div
    · exact t.2.2.1
    · exact t.2.1
  unfold scalarFee
  gcongr

#print axioms field_eq
#print axioms field_cost
end CorrelationClustering.Astra.Exec.Bits.Radial
