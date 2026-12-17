import CorrelationClustering.AstraDeviceCodeGrid
import CorrelationClustering.AstraDeviceCodeCap

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def codeBudget (G : SignedGraph (Fin n)) (r : ℕ) := (5*n+16)*runBudget G r

/-- Charging one execution of writeCodes per centre, even with repeated
table construction, fits the same quadratic reservation in binaryWork. -/
theorem code_budget (G : SignedGraph (Fin n)) {r : ℕ} (hn : 2 ≤ n) (hr : 4 ≤ r) :
    codeBudget G r ≤ (binaryWork G r)^2 := by
  have h : runBudget G r ≤ passBudget n * (indexedRun G r).2 := by
    apply (@dispatch_budget n (binaryEq n) (reload G r).1 r (reload_aligned G r)).trans
    apply Nat.mul_le_mul_left
    dsimp only [indexedRun]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by unfold vertexFee; omega))
  have cap : (5*n+16)*passBudget n ≤ seedFee n r := by
    apply (code_cap n).trans
    apply le_trans _ (meterSeed (flagMeter n) hn hr)
    change _ ≤ flagLayerCap n
    unfold flagLayerCap flagWork
    dsimp only
    omega
  apply (Nat.mul_le_mul_left (5*n+16) h).trans
  rw [indexedRun_eq,sq,← Nat.mul_assoc]
  apply Nat.mul_le_mul
  · apply cap.trans
    unfold binaryWork
    omega
  · unfold binaryWork
    omega

#print axioms code_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for writing the vertex codes. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem code_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 61776 * codeBudget G r : ℕ) : ℝ) ≤
      61785 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 61776 * codeBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 61776 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 61776 (code_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 61776 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 61776 * codeBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+61776 = 61785 by norm_num] at steps
  exact steps hn

#print axioms code_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
