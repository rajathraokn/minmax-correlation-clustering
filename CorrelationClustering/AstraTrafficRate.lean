import CorrelationClustering.AstraTrafficRun
import CorrelationClustering.AstraRoundingAudit

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem trafficSeed (n r : ℕ) :
    1 + n^2 * (2*vertexFee n) + zeroControl n + 12 ≤ seedFee n r := by
  have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have cap : n ≤ cellCap n r := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (n^2+1)^r))
  apply le_trans (b := (n+1)*(16*(n+11)^3))
  · have h := Nat.mul_le_mul_left (n^2) (show 2*vertexFee n ≤ 4*n+6 by unfold vertexFee; omega)
    unfold zeroControl
    nlinarith
  · unfold seedFee
    gcongr

#print axioms trafficSeed
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

/-- A bound for the specified charges only. The driver counter also covers some
of the explicit audits, so it is safe to count those allowances twice. -/
def combinedAudit (G : SignedGraph (Fin n)) (r : ℕ) :=
  (indexedRun G r).2 + roundingAudit G r + runTraffic G r + runControl G r

theorem combinedAudit_le (G : SignedGraph (Fin n)) (r : ℕ) :
    combinedAudit G r ≤ (binaryWork G r)^2 := by
  have a := roundingAudit_le G r
  have b := runTraffic_le G r
  have c := runControl_le G r
  have t : trafficFactor n n + zeroControl n + 12 ≤ seedFee n r := trafficSeed n r
  have s : trafficFactor n n ≤ seedFee n r := by omega
  have d := b.trans (Nat.mul_le_mul_right _ s)
  have f : 1 ≤ seedFee n r := by omega
  have g : 4*((indexedRun G r).2 + seedFee n r) ≤ binaryWork G r := by
    rw [indexedRun_eq]
    unfold binaryWork
    omega
  apply le_trans _ (Nat.pow_le_pow_left g 2)
  unfold combinedAudit
  generalize (indexedRun G r).2 = x at a c d ⊢
  generalize seedFee n r = y at t f d ⊢
  have z : zeroControl n + 12 ≤ y := by omega
  nlinarith [Nat.mul_le_mul_left x f, Nat.mul_le_mul_left y f]

#print axioms combinedAudit_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix
variable {n : ℕ}

theorem traffic_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := indexedRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → (combinedAudit G r : ℝ) ≤ ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  refine ⟨(rounding_rate G ε he q).1,fun hn => ?_⟩
  have h := binary_rate G hn δ (lt_min he one_pos) (min_le_right _ _)
  apply (Nat.cast_le.mpr (combinedAudit_le G r)).trans
  push_cast
  exact pow_le_pow_left₀ (by positivity) h 2

#print axioms traffic_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
