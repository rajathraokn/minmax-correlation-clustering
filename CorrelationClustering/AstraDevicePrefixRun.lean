import CorrelationClustering.AstraDeviceCounterStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

/-- Compose a preparatory controller with a bounded run. Charge the
jump to the same allowance and recover initial space from the second run. -/
theorem prefix_run {p : Table Q} {q : Table R} (next : Q → R)
    {a b : Config Q} {c : Config R} {i j T k r s : ℕ}
    (prep : Stops p a b j) (bill : j+1+r ≤ s)
    (run : Stops q (next b.1,b.2) c i) (time : i+s ≤ T)
    (space : ∀ l d, drive q l (next b.1,b.2) = some d → l ≤ i ∧ tapeSize d ≤ k*T) :
    ∃ m, m+r ≤ T ∧ Stops (seqTable p q next) (liftCfg Sum.inl a) (liftCfg Sum.inr c) m ∧
      ∀ l d, drive (seqTable p q next) l (liftCfg Sum.inl a) = some d →
        l ≤ m ∧ tapeSize d ≤ (k+8)*T := by
  have init : tapeSize b ≤ k*T := (space 0 _ rfl).2
  have bound : j+1+i ≤ T := by omega
  refine ⟨j+1+i,by omega,seq_stops next prep run,fun l d e => ?_⟩
  rw [Nat.add_mul]
  exact job_space next prep run init bound l d e

#print axioms prefix_run
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
