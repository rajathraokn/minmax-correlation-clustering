import CorrelationClustering.AstraRadialRoom

namespace CorrelationClustering.Astra.Exec.Bits.Radial

theorem window_cost (m i : ℕ) {H : ℕ} (size : 4*m+1 ≤ H) (hi : i < m) :
    let a := midpoint m i
    a.1+1 ≤ H ∧ a.2+(neighbors a.1).2 ≤ 16*H := by
  have t := (neighbors_spec (midpoint m i).1).2
  have w (j : ℕ) : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
  have x := w (midpoint m i).1
  have u := w i
  have v := w m
  rw [midpoint_spec] at x t ⊢
  dsimp only at x t ⊢
  omega

theorem end_cost (j : ℕ) {H : ℕ} (size : j+1 ≤ H) :
    (neighbors j).2 ≤ 16*H ∧ (neighbors j).1.1.natAbs ≤ H ∧ (neighbors j).1.2.natAbs ≤ H := by
  obtain ⟨eq,le⟩ := neighbors_spec j
  have : j.size ≤ j := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [eq]
  dsimp only
  omega

/-- Include the selected window even when a search has no valid tick.
Reserve a scan of all matrix widths and setup for the scale factors. -/
def setup (n k m K Z H : ℕ) :=
  (count K Z).2+(m+1+k*(2*k+1))*(16*H)+(n*n+8)*(16*H)

theorem setup_le {K Z H n k m : ℕ} (a : 16*(n+1) ≤ H) (b : 16*(m+1) ≤ H)
    (c : 16*(k+1) ≤ H) (d : K+Z ≤ H) : setup n k m K Z H ≤ H^6 := by
  have x : (count K Z).2 ≤ countFee H :=
    (count_spec K Z).2.trans (by unfold countFee; gcongr)
  have p : H*H^2 ≥ 16*H^2 := Nat.mul_le_mul_right _ (by omega)
  have q : H*H^3 ≥ 16*H^3 := Nat.mul_le_mul_right _ (by omega)
  have r : H*H^4 ≥ 16*H^4 := Nat.mul_le_mul_right _ (by omega)
  have s : H*H^5 ≥ 16*H^5 := Nat.mul_le_mul_right _ (by omega)
  apply le_trans (b := countFee H+(H+H*H)*(16*H)+(H*H+8)*(16*H))
  · unfold setup
    gcongr <;> omega
  unfold countFee
  nlinarith

#print axioms window_cost
#print axioms setup_le
end CorrelationClustering.Astra.Exec.Bits.Radial
