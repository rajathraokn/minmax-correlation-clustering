import CorrelationClustering.AstraFractions

namespace CorrelationClustering.Astra.Exec.Bits

def minus (w : ℕ) (x y : Fraction) : Output :=
  let z := plus w x (-y.1,y.2)
  (z.1,z.2+1)

def leWord (w : ℕ) (x y : Fraction) : Bool × ℕ :=
  let z := minus w y x
  (!polarity z.1.1,z.2+1)

variable {b : ℕ} {x y : ℚ}

theorem minus_spec (hx : Width b x) (hy : Width b y) :
    (minus (b+1) (word x) (word y)).1 = word (x-y) ∧
    (minus (b+1) (word x) (word y)).2 ≤ plusFee (b+1)+1 := by
  have neg : Width b (-y) := by simpa [Width] using hy
  obtain ⟨eq,le⟩ := plus_spec hx neg
  rw [sub_eq_add_neg]
  exact ⟨eq,Nat.add_le_add_right le _⟩

theorem leWord_spec (hx : Width b x) (hy : Width b y) :
    (leWord (b+1) (word x) (word y)).1 = decide (x ≤ y) ∧
    (leWord (b+1) (word x) (word y)).2 ≤ plusFee (b+1)+2 := by
  obtain ⟨eq,le⟩ := minus_spec hy hx
  simp only [leWord,eq]
  refine ⟨?_,Nat.add_le_add_right le _⟩
  simp [polarity,word,Rat.num_nonneg,sub_nonneg]
  by_cases h : x ≤ y
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

/-- At most this many bit positions per operation for reduced inputs
with numerator magnitudes and denominators at most 2^b. -/
def scalarFee (b : ℕ) := 512*(b+1)^3

theorem scalar_fees (b : ℕ) :
    productFee (b+1) ≤ scalarFee b ∧ plusFee (b+1)+2 ≤ scalarFee b := by
  unfold productFee plusFee mulFee reduceFee passFee scalarFee
  constructor <;> nlinarith [Nat.zero_le (b^3)]

theorem scalar_cost (hx : Width b x) (hy : Width b y) :
    let w := b+1
    let a := word x
    let c := word y
    (times w a c).2 ≤ scalarFee b ∧ (ratio w a c).2 ≤ scalarFee b ∧
    (plus w a c).2 ≤ scalarFee b ∧ (minus w a c).2 ≤ scalarFee b ∧
    (leWord w a c).2 ≤ scalarFee b := by
  obtain ⟨p,q⟩ := scalar_fees b
  exact ⟨(times_spec hx hy).2.trans p,(ratio_spec hx hy).2.trans p,
    (plus_spec hx hy).2.trans ((Nat.le_add_right _ _).trans q),
    (minus_spec hx hy).2.trans ((Nat.le_succ _).trans q),(leWord_spec hx hy).2.trans q⟩

#print axioms minus_spec
#print axioms leWord_spec
#print axioms scalar_cost
#guard (minus 4 (-1,3) (5,6)).1 == (-7,6)
#guard (leWord 4 (-5,6) (-2,3)).1
#guard (leWord 4 (3,4) (3,4)).1
#guard !(leWord 4 (7,8) (5,6)).1
end CorrelationClustering.Astra.Exec.Bits
