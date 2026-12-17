import CorrelationClustering.AstraDeviceHitSet

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def hitMachine := seqTable seedHits scanHits (fun _ => .next)
def hitTime (n : ℕ) := 5*n+2+1+(n*(8*n+4)+1)
def hitMask (U hit : Finset (Fin n)) := bitPairs (maskBit U) (maskBit hit) (List.finRange n)

theorem hit_machine (get : Fin n → Fin n → ℚ × ℕ) (S U : Finset (Fin n)) (u : ℕ) (z : Tape) :
    Stops hitMachine (.inl .start,hitBits get u,[],maskFeed S U ++ z,[])
      (.inr .done,[],hitMask U (hitSet get S U u),z,[]) (hitTime n) := by
  let xs := List.finRange n
  have p := hit_seed S U (hitBits get u) z
  have q := hit_sweep (maskBit S) (maskBit U) (hitTest get u) xs xs (fun _ => false) z
  unfold xs at q
  rw [← hit_flat,hit_set,List.length_finRange] at q
  exact seq_stops (q := scanHits) (fun _ => .next) p q

#print axioms hit_machine
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def savedHits := seqTable hitCompare hitMachine (fun _ => .inl .start)
def hitSuffix (S U : Finset (Fin n)) (w : Tape) := (maskFeed S U ++ w).reverse

theorem hit_saved (read : Query (Fin n)) (S U : Finset (Fin n)) (Z k : ℕ) (w v : Tape) :
    let get := (meterMatrix (List.finRange n) read).1
    let u := (scaleWord k Z).1.1
    let z := hitSuffix S U w
    ∃ i ≤ stageTime read Z+z.length+v.length+1+4*matrixCost get u+1+hitTime n,
      Stops savedHits (.inl (.inl (.inl (.inl .labels))),[],savedTapes read Z z,[],v)
        (.inr (.inr .done),[],hitMask U (hitSet get S U u),w ++ v.reverse,[]) i := by
  intro get u z
  obtain ⟨i,hi,h⟩ := hit_compare read Z k z v
  have q := hit_machine get S U u (w ++ v.reverse)
  rw [show z.reverse = maskFeed S U ++ w from List.reverse_reverse _,List.append_assoc] at h
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_right hi 1) _,
    seq_stops (q := hitMachine) (fun _ => .inl .start) h q⟩

#print axioms hit_saved
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
