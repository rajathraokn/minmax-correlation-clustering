import CorrelationClustering.AstraMeterRun
import CorrelationClustering.AstraMaskLayer
import CorrelationClustering.AstraPayloadRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem meterSeed (ops : LayerMeter n) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) : ops.cap n ≤ seedFee n r := by
  have cap : n^12 ≤ cellCap n r := by
    calc n^12 = (n^2)^4 * n^4 := by ring
      _ ≤ (n^2+1)^r * n^4 := Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_left (Nat.le_succ _) 4).trans (Nat.pow_le_pow_right (by omega) hr))
  calc ops.cap n ≤ (n+2)^14 := ops.small _
    _ ≤ (n^2)^14 := Nat.pow_le_pow_left (by nlinarith) _
    _ = n^28 := by ring
    _ ≤ n^36 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = (n^12)^3 := by ring
    _ ≤ (cellCap n r+11)^3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ seedFee n r := by
      unfold seedFee
      exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
        (Nat.le_mul_of_pos_left _ (by omega))

#print axioms meterSeed
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem meterDriver_le (ops : LayerMeter n) (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    (meterDriver ops G r).2 ≤ (binaryWork G r)^2 := by
  apply (meterDriver_spec ops G r).2.trans
  rw [indexedRun_eq,sq]
  apply Nat.mul_le_mul
  · apply (meterSeed ops hn hr).trans
    unfold binaryWork
    omega
  · unfold binaryWork
    omega

#print axioms meterDriver_le
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem meter_rate (ops : LayerMeter n) (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := meterDriver ops G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((combinedAudit G r + runPayload G r + a.2 : ℕ) : ℝ) ≤
      3 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨approx,base⟩ := payload_rate G ε he q
  have eq : a.1 = (indexedRun G r).1 := (meterDriver_spec ops G r).1
  refine ⟨by rw [eq]; exact approx,fun hn => ?_⟩
  have hd : 0 < δ := lt_min he one_pos
  have upper : δ ≤ 1 := min_le_right _ _
  have hr : 4 ≤ r := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_trans _ (Nat.le_ceil (4/δ))
    rw [le_div_iff₀ hd]
    norm_num
    linarith
  have b : (a.2 : ℝ) ≤ ((n : ℝ)^(1600720/δ))^2 := by
    apply (Nat.cast_le.mpr (meterDriver_le ops G hn hr)).trans
    push_cast
    exact pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd upper) 2
  rw [Nat.cast_add]
  have z : ((combinedAudit G r + runPayload G r : ℕ) : ℝ) ≤ 2*((n : ℝ)^(1600720/δ))^2 := base hn
  linarith only [z,b]

#print axioms meter_rate
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def maskMeter (n : ℕ) : LayerMeter n :=
  ⟨maskLayerCap,maskLayerCap_le,maskLayer,maskLayer_spec⟩

/-- Child-table keys, marks, and representatives along the indexed recursion.
This charge still excludes controller work and other memory. -/
theorem mask_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := meterDriver (maskMeter n) G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((combinedAudit G r + runPayload G r + a.2 : ℕ) : ℝ) ≤
      3 * ((n : ℝ)^(1600720/δ))^2) := by
  exact meter_rate (maskMeter n) G ε he q

#print axioms mask_rate
end CorrelationClustering.Astra.Exec.Bits.Radial
