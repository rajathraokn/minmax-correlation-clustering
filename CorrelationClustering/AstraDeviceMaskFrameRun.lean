import CorrelationClustering.AstraDeviceMaskFrame

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem mask_frame_run (S U : Finset (Fin n)) (w a t z v : Tape) :
    Stops maskFrame (.start,a,t,protect w z,maskFeed S U ++ v)
      (.done,protect (packedMask U) a,protect (hitSuffix S U w) t,z,v)
      (1+(6*n+2+(3*w.length+1))) := by
  have h := mask_frame_rows (maskBit S) (maskBit U) (List.finRange n).reverse
    [] [] a t (protect w z) v
  rw [List.reverse_reverse,List.append_nil,List.append_nil,List.length_reverse,
    List.length_finRange] at h
  have g := mask_frame_tail w (maskFeed S U).reverse (protect (packedMask U) a) t z v
  rw [hitSuffix,List.reverse_append,Nat.add_comm 1]
  exact ⟨(stops_after h g).1,rfl⟩

#print axioms mask_frame_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def maskFrameCopy := seqTable maskFrame relayTransfer (fun _ => RelayPC.wfst)
def maskFrameCost (n : ℕ) (w : Tape) := 1+(6*n+2+(3*w.length+1))+1+(2*n+1)

theorem mask_frame_copy (S U : Finset (Fin n)) (w a t z v : Tape) :
    Stops maskFrameCopy (.inl .start,a,t,protect w z,maskFeed S U ++ v)
      (.inr .halt,a,protect (packedMask U).reverse (protect (hitSuffix S U w) t),z,v)
      (maskFrameCost n w) := by
  have h := relay_transfer (packedMask U).reverse a (protect (hitSuffix S U w) t) z v
  rw [List.reverse_reverse,List.length_reverse,show (packedMask U).length = n by
    simp [packedMask]] at h
  exact seq_stops (fun _ => RelayPC.wfst) (mask_frame_run S U w a t z v) h

#print axioms mask_frame_copy
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
