import CorrelationClustering.AstraDeviceMaskFrameRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def sharedMaskStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) : Four Tape :=
  (protect (passRaw ps).reverse [],protect (packedMask U).reverse (protect w (scaleTape Z)),
    [],matrixInput read)

def pairMaskStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) : Four Tape :=
  (protect (passRaw ps).reverse [],scaleTape Z,protect (optionFeed p z) [],
    maskFeed S U ++ matrixInput read)

theorem mask_frame_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) :
    Stops maskFrameCopy (.inl .start,pairMaskStart read Z ps S U p z)
      (.inr .halt,sharedMaskStart read Z ps U (layerSuffix S U p z))
      (maskFrameCost n (optionFeed p z)) := by
  exact mask_frame_copy S U (optionFeed p z) _ _ [] _

#print axioms mask_frame_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem mask_frame_charge (hn : 0 < n) (S : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (prev : RetainTable n) (z : Tape) (len : prev.length ≤ n) :
    maskFrameCost n (optionFeed p (childTail S prev z))+1 ≤ 4*passBudget n + 3*z.length := by
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have c := child_tail_size S prev z len hn
  have e := layer_suffix S S p (childTail S prev z)
  rw [layerSuffix,hit_suffix_length] at e
  have q : 8*n+7+3*(n*(2*labelWidth n+1)+n+2*labelWidth n+2) ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  unfold maskFrameCost
  omega

#print axioms mask_frame_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
