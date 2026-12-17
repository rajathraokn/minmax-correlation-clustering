import CorrelationClustering.AstraDeviceCentreSelect

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centrePrefix := seqTable centreSize sift (fun _ => SiftPC.start)

theorem centre_prefix (p : GridPass n) (a t z v : Tape) :
    ∃ i ≤ 6*n+3+1+30*(1+n+n*labelWidth n),
      Stops centrePrefix (.inl .start,a,centreEnc p t,z,centreAux p v)
        (.inr .done,a,protect (centreRow p) t,z,parcelIn (centreItems p) v) i := by
  have h := centre_size (packedMask p.2) a (protect (centreRow p) t) z (centreAux p v)
  rw [show (packedMask p.2).length = n by simp [packedMask]] at h
  obtain ⟨i,hi,g⟩ := centre_select p a t z v
  exact ⟨_,Nat.add_le_add_left hi _,seq_stops (q := sift) (fun _ => .start) h g⟩

#print axioms centre_prefix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def centrePass := seqTable centrePrefix centreParcel (fun _ => Sum.inl ParcelPC.next)

/-- From a selection mask, one row table and the candidate stream,
prepend exactly the calls for the selected centres in this pass. -/
theorem centre_pass (p : GridPass n) (a t z v : Tape) :
    ∃ i ≤ centreBill p, ∃ q,
      Stops centrePass (.inl (.inl .start),a,centreEnc p t,z,centreAux p v)
        (q,unary (centreCount p) ++ a,t,centreOut p z,v) i := by
  obtain ⟨i,hi,g⟩ := centre_prefix p a t z v
  have r := centre_parcel p a t z v
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_right hi 1) (centreParcelCost p),.inr (.inr .done),
    seq_stops (q := centreParcel) (fun _ => .inl .next) g r⟩

#print axioms centre_pass
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
