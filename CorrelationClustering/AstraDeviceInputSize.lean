import CorrelationClustering.AstraDeviceCountClass
import CorrelationClustering.AstraDeviceSpace

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem input_cap (n w : ℕ) (hw : w ≤ n+1) :
    n + (2*(n*(2*w+1)+1+w)+1) + w + n ≤ 6*(n+2)^2 := by
  nlinarith [Nat.mul_le_mul_left n hw, sq_nonneg n, sq_nonneg w]

#print axioms input_cap
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open Words
variable {n : ℕ}

def tapeSize {Q : Type} (a : Config Q) :=
  a.2.1.length + a.2.2.1.length + a.2.2.2.1.length + a.2.2.2.2.length

/-- Size of all four input stacks without a caller suffix. -/
theorem counted_input_size (get : Fin n → Fin n → ℚ × ℕ) (cs : List (Fin n)) (j L : ℕ)
    (c : Fin n) (U : Finset (Fin n)) :
    let src := (sourceLabels (List.finRange n) get cs j L).1.val
    let t := rowInput id none src.rows []
    tapeSize (countedStart c t (packedMask U).reverse) ≤ 6*(n+2)^2 := by
  intro src t
  have len : src.rows.length = n :=
    (sourceLabels (List.finRange n) get cs j L).1.property.trans List.length_finRange
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [tapeSize,countedStart,unary,List.length_replicate,protect_length,List.length_nil,
    Nat.add_zero,t,rowInput,List.length_append,wire_length,len,wireSize,List.length_reverse,
    wordBits,field_length,packedMask,List.length_map,List.length_finRange]
  exact input_cap n _ w

#print axioms counted_input_size
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
