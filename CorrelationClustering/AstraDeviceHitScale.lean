import CorrelationClustering.AstraDeviceStrictMatrix

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

/-- For attachment the denominator is four times u, or 512 times Z. -/
def hitScaleTime (Z : ℕ) :=
  10+(2*Z.size+1)+digitTime Z.size Z+3*(2^9*Z-Z+9)+1

theorem hit_pad (a t z : Tape) :
    drive scaleTable 10 (.pad 9,a,t,z,[]) =
      some (.scan,a,t,z,List.replicate 9 false) := by
  rfl

#print axioms hit_pad
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_scale (Z k : ℕ) (a z : Tape) :
    Stops scaleTable (.pad 9,a,scaleTape Z,z,[])
      (.done,a,unary (4*(scaleWord k Z).1.1) ++ [false],z,[]) (hitScaleTime Z) := by
  rw [scaleWord_eq]
  have e : 4*(128*Z) = 2^9*Z := by ring
  change Stops scaleTable _ (.done,a,unary (4*(128*Z)) ++ [false],z,[]) _
  rw [e]
  have g := scale_scan (Bits.field Z.size Z) a z (List.replicate 9 false)
  rw [field_length] at g
  have d := scale_digits Z.size Z (Nat.size_le.mp le_rfl) a z (List.replicate 9 false)
  refine ⟨?_,rfl⟩
  unfold hitScaleTime scaleTape
  rw [Nat.add_assoc 10,Nat.add_assoc 10,Nat.add_assoc 10,
    drive_join _ (hit_pad _ _ _),Nat.add_assoc,Nat.add_assoc,drive_join _ g,
    drive_join _ d,
    drive_join _ (scale_shift 9 Z a z)]
  rfl

#print axioms hit_scale
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem hit_scale_time (Z : ℕ) : hitScaleTime Z ≤ scaleTime Z := by
  unfold hitScaleTime scaleTime
  norm_num
  omega

#print axioms hit_scale_time
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
