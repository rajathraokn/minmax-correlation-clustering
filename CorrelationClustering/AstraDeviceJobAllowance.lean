import CorrelationClustering.AstraDeviceJobGrid

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Reserve a full pass for processing the raw jobs without increasing
the numerical allowance of child_rate. -/
theorem job_allowance (read : Query (Fin n)) (S U : Finset (Fin n)) (p : Fin n → Option (Fin n))
    (Z u K : ℕ) (prev : RetainTable n) (z : Tape) (len : prev.length ≤ n)
    (hn : 0 < n) (cap : passBudget n ≤ K) :
    passBudget n + 280*nodeCost read Z u K (layerSuffix S U p (childTail S prev z)) ≤
      560*nodeCost read Z u K []+2240*z.length := by
  have h := child_tail_size S prev z len hn
  have w : labelWidth n ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have b : 2*(63*(n+2)^3) ≤ passBudget n := Nat.le_mul_of_pos_left _ hn
  have l : 3*n+1+(n*(2*labelWidth n+1)+(n+(2*labelWidth n+2))) ≤ passBudget n := by
    nlinarith [Nat.mul_le_mul_left n w,Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have k : K ≤ (5*n+16)*K := Nat.le_mul_of_pos_left _ (by omega)
  simp only [nodeCost,layer_suffix,List.length_nil]
  omega

#print axioms job_allowance
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

variable {Q R : Type} [Fintype Q] [Fintype R]

theorem job_space {p : Table Q} {q : Table R} (next : Q → R)
    {a b : Config Q} {c : Config R} {i j T k : ℕ}
    (h : Stops p a b i) (g : Stops q (next b.1,b.2) c j)
    (init : tapeSize b ≤ k) (time : i+1+j ≤ T) :
    ∀ l d, drive (seqTable p q next) l (liftCfg Sum.inl a) = some d →
      l ≤ i+1+j ∧ tapeSize d ≤ k+8*T := by
  intro l d e
  obtain ⟨le,peak⟩ := stops_space (seq_stops next h g) e
  have delta := drive_shrink h.1
  change tapeSize d ≤ tapeSize a+4*(i+1+j) at peak
  exact ⟨le,by omega⟩

#print axioms job_space
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
