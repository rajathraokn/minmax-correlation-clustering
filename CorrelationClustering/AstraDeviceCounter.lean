import CorrelationClustering.AstraDeviceSingle

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- Update a little-endian bit field modulo its width. Carry propagates
over ones on increment, and over zeroes on decrement.
Bits.field (w+1) x = decide (x%2 = 1) :: Bits.field w (x/2). -/
def ripple (up : Bool) : Bool → Tape → Tape
  | _, [] => []
  | carry, b::xs => (b ^^ carry) :: ripple up (carry && (b == up)) xs

theorem ripple_inc (w x : ℕ) :
    ripple true true (Bits.field w x) = Bits.field w (x+1) := by
  have idle (xs : Tape) : ripple true false xs = xs := by
    induction xs <;> simp [ripple, *]
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    by_cases h : x%2 = 1
    · have a : (x+1)%2 ≠ 1 := by omega
      have b : (x+1)/2 = x/2+1 := by omega
      simp [Bits.field,h,a,b,ripple,ih]
    · have a : (x+1)%2 = 1 := by omega
      have b : (x+1)/2 = x/2 := by omega
      simp [Bits.field,h,a,b,ripple,idle]

#print axioms ripple_inc
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem ripple_dec (w x : ℕ) :
    ripple false true (Bits.field w (x+1)) = Bits.field w x := by
  have idle (xs : Tape) : ripple false false xs = xs := by
    induction xs <;> simp [ripple, *]
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    by_cases h : x%2 = 1
    · have a : (x+1)%2 ≠ 1 := by omega
      have b : (x+1)/2 = x/2+1 := by omega
      simp [Bits.field,h,a,b,ripple,ih]
    · have a : (x+1)%2 = 1 := by omega
      have b : (x+1)/2 = x/2 := by omega
      simp [Bits.field,h,a,b,ripple,idle]

#print axioms ripple_dec
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
