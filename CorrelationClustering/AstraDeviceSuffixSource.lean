import CorrelationClustering.AstraDeviceDepthMatrixFeed

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def suffixInput (S U : Finset (Fin n)) (x t z v : Tape) : Four Tape :=
  (protect (packedMask S) [],protect (packedMask U) t,z,protect x v)

def suffixLabels := seqTable arrayPrep optPack (fun _ => .s0)

theorem suffix_labels (hn : 0 < n) (S U : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (t z v : Tape) :
    ∃ i ≤ 2*z.length+passBudget n+packTime n z,
      Stops suffixLabels (.inl (.inl (.inl .start)),suffixInput S U (rawLabels p) t z v)
        (.inr .fin,protect (packedMask S) [],protect (packedMask U) t,protect (optionFeed p z) [],v) i := by
  let a := protect (packedMask S) []
  obtain ⟨i,hi,h⟩ := array_head U a t z (protect (rawLabels p) v)
  have g := array_body p (protect z.reverse a) (protect (packedMask U) t) v
  have r := seq_stops (q := arrayBody) (fun _ => .inl .start) h g
  have run := seq_stops (q := optPack) (fun _ => .s0) r
    (option_pack hn p z a (protect (packedMask U) t) v)
  have le := array_charge hn
  exact ⟨_,by omega,run⟩

def suffixSource := seqTable suffixLabels (seqTable zipMasks maskFrame (fun _ => .start))
  (fun _ => .inl .start)

theorem suffix_source (hn : 0 < n) (S U : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (t z v : Tape) :
    let w := layerSuffix S U p z
    ∃ i ≤ 2*z.length+passBudget n+packTime n z+10*n+3*(optionFeed p z).length+8,
      Stops suffixSource (.inl (.inl (.inl (.inl .start))),suffixInput S U (rawLabels p) t z v)
        (.inr (.inr .done),protect (packedMask U) [],protect w t,[],v) i := by
  intro w
  obtain ⟨i,hi,h⟩ := suffix_labels hn S U p t z v
  have g := seq_stops (q := maskFrame) (fun _ => .start)
    (zip_masks_run S U [] t (protect (optionFeed p z) []) v)
    (mask_frame_run S U (optionFeed p z) [] t [] v)
  have run := seq_stops (q := seqTable zipMasks maskFrame (fun _ => .start))
    (fun _ => .inl .start) h g
  exact ⟨_,by omega,run⟩

#print axioms suffix_labels
#print axioms suffix_source
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
