import CorrelationClustering.AstraDeviceStrictProbe

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Decrement the denominator without changing the numerator or width.
A positive denominator makes the final borrow zero. -/
def lowerColumns : Bool → Columns → Columns
  | _, [] => []
  | c,(x,y)::xs => (x,y != c)::lowerColumns (c && !y) xs

theorem lower_columns (xs : Columns) (c : Bool) :
    (lowerColumns c xs).length = xs.length ∧
    columnValue Prod.fst (lowerColumns c xs) = columnValue Prod.fst xs ∧
    (c.toNat ≤ columnValue Prod.snd xs →
      columnValue Prod.snd (lowerColumns c xs) + c.toNat = columnValue Prod.snd xs) := by
  induction xs generalizing c with
  | nil => cases c <;> simp [lowerColumns,columnValue]
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨l,e,h⟩ := ih (c && !y)
    simp only [lowerColumns,List.length_cons,l,columnValue,e,true_and]
    cases c <;> cases y <;> simp at h ⊢ <;> omega

#print axioms lower_columns
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

def strictRecord (x : ℚ) (a : Tape) :=
  true::decide (x.num < 0)::columnTape (lowerColumns true (ratioColumns x)) a

theorem strict_record (x : ℚ) (d : ℕ) (a t z v : Tape) :
    let s := unary d ++ (false::t)
    drive subTable (subtractCost d (digits x)) (.next,strictRecord x a,s,z,v) =
      some (.next,a,s,z,strictAnswer x d::v) := by
  have h := subtract_run d (lowerColumns true (ratioColumns x)) (decide (x.num < 0)) a t z v
  obtain ⟨l,num,den⟩ := ratio_digits x
  obtain ⟨len,eq,k⟩ := lower_columns (ratioColumns x) true
  rw [den,Bool.toNat_true] at k
  have cmp : withinColumns (lowerColumns true (ratioColumns x)) d =
      decide (x.num.natAbs*d < x.den) := by
    rw [withinColumns,eq,num,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    have := k x.den_pos
    omega
  simp only [len,l,cmp] at h
  exact h

#print axioms strict_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
