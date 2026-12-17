import CorrelationClustering.AstraDeviceMaskFrameStart

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

/-- Add an explicit charge for a variable suffix traversed by a new
controller. The remaining reserve still pays for future fixed work. -/
theorem prefix_suffix {p : Table Q} {q : Table R} (next : Q → R)
    {a b : Config Q} {c : Config R} {i j T k r s extra : ℕ}
    (prep : Stops p a b j) (bill : j+1+r ≤ s+extra)
    (run : Stops q (next b.1,b.2) c i) (time : i+s ≤ T)
    (space : ∀ l d, drive q l (next b.1,b.2) = some d → l ≤ i ∧ tapeSize d ≤ k*T) :
    ∃ m, m+r ≤ T+extra ∧ Stops (seqTable p q next) (liftCfg Sum.inl a) (liftCfg Sum.inr c) m ∧
      ∀ l d, drive (seqTable p q next) l (liftCfg Sum.inl a) = some d →
        l ≤ m ∧ tapeSize d ≤ (k+8)*(T+extra) := by
  apply prefix_run next prep bill run (by omega)
  intro l d e
  obtain ⟨hl,hd⟩ := space l d e
  exact ⟨hl,hd.trans (Nat.mul_le_mul_left k (Nat.le_add_right _ _))⟩

#print axioms prefix_suffix
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
