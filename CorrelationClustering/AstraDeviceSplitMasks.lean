import CorrelationClustering.AstraDeviceZipMasks

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def splitMaskStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) : Four Tape :=
  (protect (packedMask S) (protect (passRaw ps).reverse []),
    protect (packedMask U) (scaleTape Z),protect (optionFeed p z) [],matrixInput read)

def splitMasks := seqTable zipMasks maskFrameCopy (fun _ => .inl MaskFramePC.start)

def splitTime (n : ℕ) (w : Tape) := 4*n+2+1+maskFrameCost n w

theorem split_mask_start (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (S U : Finset (Fin n)) (p : Fin n → Option (Fin n)) (z : Tape) :
    Stops splitMasks (.inl .start,splitMaskStart read Z ps S U p z)
      (.inr (.inr .halt),sharedMaskStart read Z ps U (layerSuffix S U p z))
      (splitTime n (optionFeed p z)) := by
  exact seq_stops (q := maskFrameCopy) (fun _ => .inl MaskFramePC.start)
    (zip_masks_run S U (protect (passRaw ps).reverse []) (scaleTape Z)
      (protect (optionFeed p z) []) (matrixInput read))
    (mask_frame_start read Z ps S U p z)

#print axioms split_mask_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem split_mask_charge (hn : 0 < n) (S : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (prev : RetainTable n) (z : Tape) (len : prev.length ≤ n) :
    splitTime n (optionFeed p (childTail S prev z))+1 ≤ 5*passBudget n + 3*z.length := by
  have f := mask_frame_charge hn S p prev z len
  have b := mask_twin_charge hn
  unfold splitTime
  omega

#print axioms split_mask_charge
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
