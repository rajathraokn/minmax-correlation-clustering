import CorrelationClustering.AstraDeviceCloseNode

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable {C : Type} [Fintype C]

theorem closed_mono (p : Table C) (entry : C) (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (labels : List (Fin n)) (A : Tape → ℕ)
    (B : Tape → ℕ) (h : ClosedNode p entry read Z ps U tab labels A)
    (cap : ∀ z, A z ≤ B z) : ClosedNode p entry read Z ps U tab labels B := by
  intro z
  obtain ⟨i,hi,run,space⟩ := h z
  refine ⟨i,hi.trans (cap z),run,fun j d e => ?_⟩
  obtain ⟨le,peak⟩ := space j d e
  exact ⟨le,peak.trans (Nat.mul_le_mul_left _ (cap z))⟩

#print axioms closed_mono
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem bottom_cost (read : Query (Fin n)) (Z u K : ℕ) (h : passBudget n ≤ K) (z : Tape) :
    closeCost (nodeCost read Z u K z) (passBudget n+4*(savedTapes read Z z).length) ≤
      44*nodeCost read Z u K z := by
  have pos : 2 ≤ nodeCost read Z u K z := by dsimp only [nodeCost]; omega
  have cap : 4*K+6*(savedTapes read Z z).length ≤ nodeCost read Z u K z :=
    (Nat.le_add_left _ _).trans (node_cost read Z u K z)
  unfold closeCost returnCost
  omega

#print axioms bottom_cost
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
