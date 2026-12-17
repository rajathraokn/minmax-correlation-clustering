import CorrelationClustering.AstraDevicePackDriver

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

abbrev Columns := List (Bool × Bool)

def columnValue (p : Bool × Bool → Bool) : Columns → ℕ
  | [] => 0
  | x::xs => (p x).toNat + 2 * columnValue p xs

/-- Subtract x and the incoming borrow c from y. -/
def takeDigit (x y c : Bool) : Bool × Bool :=
  ((x != y) != c, (x && c) || (!y && (x || c)))

theorem borrow_digit (x y c : Bool) :
    (takeDigit x y c).1.toNat + x.toNat + c.toNat =
      y.toNat + 2*(takeDigit x y c).2.toNat := by
  cases x <;> cases y <;> cases c <;> decide

#print axioms borrow_digit
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem column_bound (p : Bool × Bool → Bool) (xs : Columns) :
    columnValue p xs < 2^xs.length := by
  induction xs with
  | nil => simp [columnValue]
  | cons x xs ih =>
    rw [columnValue,List.length_cons,pow_succ]
    cases h : p x <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

#print axioms column_bound
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def subtractColumns : Bool → Columns → Columns × Bool
  | c, [] => ([],c)
  | c, (x,y)::xs =>
    let d := takeDigit x y c
    let r := subtractColumns d.2 xs
    ((x,d.1)::r.1,r.2)

theorem borrow_columns (xs : Columns) (c : Bool) :
    let r := subtractColumns c xs
    r.1.length = xs.length ∧ columnValue Prod.fst r.1 = columnValue Prod.fst xs ∧
    columnValue Prod.snd r.1 + columnValue Prod.fst xs + c.toNat =
      columnValue Prod.snd xs + 2^xs.length * r.2.toNat := by
  induction xs generalizing c with
  | nil => simp [subtractColumns,columnValue]
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    have d := borrow_digit x y c
    obtain ⟨l,e,h⟩ := ih (takeDigit x y c).2
    simp only [subtractColumns,List.length_cons,columnValue,l,e,pow_succ,true_and]
    rw [mul_right_comm (2^xs.length)]
    omega

#print axioms borrow_columns
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem borrow_test (xs : Columns) :
    let r := subtractColumns false xs
    (r.2 = false ↔ columnValue Prod.fst xs ≤ columnValue Prod.snd xs) ∧
    (r.2 = false → columnValue Prod.snd r.1 + columnValue Prod.fst xs = columnValue Prod.snd xs) := by
  intro r
  obtain ⟨l,_,h⟩ := borrow_columns xs false
  have b := column_bound Prod.snd r.1
  change r.1.length = _ at l
  rw [l] at b
  change columnValue Prod.snd r.1 + columnValue Prod.fst xs + false.toNat =
    columnValue Prod.snd xs + 2^xs.length * r.2.toNat at h
  cases e : r.2 <;> simp only [e,Bool.toNat_true,Bool.toNat_false,mul_zero,mul_one] at h <;> simp <;> omega

#print axioms borrow_test
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
