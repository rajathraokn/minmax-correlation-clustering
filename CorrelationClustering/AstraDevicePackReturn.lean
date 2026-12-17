import CorrelationClustering.AstraDeviceFlagStops

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def packReturn := seqTable (flagTable returnSplit) attachParent
  (fun _ => .inl (.inl (.inl (.inl (.inl .labels)))))

def sealTapes (x : Four Tape) (tail : Tape := []) : Four Tape :=
  zip4 protect x ([],[],[],tail)

theorem pack_return (hn : 0 < n) (read : Query (Fin n)) (Z k K : ℕ)
    (Q H S U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n)))
    (g : Fin n → Fin n) (p : Fitted n (Option (Fin n))) (lab : Fitted n (Fin n))
    (z : Tape) (cap : passBudget n ≤ K)
    (post : ReturnSplitBound Q H U f b g ((List.finRange n).map (sourceValue lab.val)) K) :
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let w := layerSuffix S U (sourceValue p.val) z
    let state := savedTapes read Z w
    let flag := decide (1 < Q.card)
    let out := (retainFinal (List.nodup_finRange n) get S U u p lab).1
    let start := decisionOut Q H U f b state (returned flag g xs [])
    ∃ i ≤ returnCost (4*K+6*state.length)+235*nodeCost read Z u K w,
      Stops packReturn (.inl (flag,.inl (.inl (.inl (.inl (.inl .start))))),start)
        (.inr (.inr (.inr .done)),[],z,[],writtenIds (xs.map (sourceValue out.val)) []) i := by
  intro xs get u w state flag out start
  obtain ⟨i,hi,h,_⟩ := post state
  obtain ⟨j,hj,t⟩ := attach_parent hn read Z k K S U p lab z cap
  exact ⟨i+1+j,by rw [Nat.add_assoc]; exact Nat.add_le_add hi hj,
    seq_stops (q := attachParent) (fun _ => .inl (.inl (.inl (.inl (.inl .labels)))))
      (flag_stops returnSplit flag h) t⟩

#print axioms pack_return
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
