import CorrelationClustering.AstraDeviceHalves

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def setWidth := seqTable centreSize halves (fun _ => .start)

theorem set_width (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (w : Tape) :
    ∃ i ≤ 6*n+3+1+12*(n+2),
      Stops setWidth (.inl .start,sharedMaskStart read Z ps U w)
        (.inr .done,sizedMaskStart read Z ps U w) i := by
  let a := protect (passRaw ps).reverse []
  let t := protect w (scaleTape Z)
  obtain ⟨i,hi,h⟩ := halves_correct n a (protect (packedMask U).reverse t) [] (matrixInput read)
  rw [width_word,List.append_nil] at h
  exact ⟨6*n+3+1+i,by omega,seq_stops (q := halves) (fun _ => .start)
    (width_count U a t (matrixInput read)) h⟩

#print axioms set_width
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
