import CorrelationClustering.AstraDriverWalk
import CorrelationClustering.AstraSourceEmit

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The modeled execution, including both levels of light selection and the
dispatch walk. Based on the reserve argument in Claude Code's proposal j. -/
theorem walkReserve (G : SignedGraph (Fin n)) (r : ℕ) :
    auditedRunControl G r ≤ 4 * (binaryWork G r)^2 := by
  have c := auditedRunControl_le G r
  rw [indexedRun_eq] at c
  have s : 64*(n+1) ≤ binaryWork G r := by
    unfold binaryWork seedFee
    have : 1 ≤ 16*(cellCap n r+11)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 16*(n+1) ≤ (n+1)*(16*(cellCap n r+11)^3) := by
      have : 16 ≤ 16*(cellCap n r+11)^3 := by
        have := Nat.one_le_pow 3 (cellCap n r+11) (by omega)
        omega
      nlinarith
    omega
  have b : (binaryRun G r).2 ≤ binaryWork G r := by unfold binaryWork; omega
  have b2 := Nat.pow_le_pow_left b 2
  have s2 := Nat.pow_le_pow_left s 2
  have z : zeroControl n + 16 ≤ (64*(n+1))^2 := by unfold zeroControl; nlinarith
  omega

#print axioms walkReserve
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Keep both control accounts as a conservative allowance for overlapping events.
Memory and implementation costs still require a coverage argument. -/
def walkedAudit (G : SignedGraph (Fin n)) (r : ℕ) :=
  combinedAudit G r + auditedRunControl G r

theorem walked_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := sourceOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((walkedAudit G r + runPayload G r + a.2 : ℕ) : ℝ) ≤
      8 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  obtain ⟨len,eq,approx,base⟩ := source_rate G ε he q
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have hd : 0 < δ := lt_min he one_pos
  have up : δ ≤ 1 := min_le_right _ _
  have bound : ((auditedRunControl G r : ℕ) : ℝ) ≤ 4 * ((n : ℝ)^(1600720/δ))^2 := by
    apply (Nat.cast_le.mpr (walkReserve G r)).trans
    push_cast
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd up) 2) (by norm_num)
  have pay : walkedAudit G r + runPayload G r + a.2 =
      combinedAudit G r + runPayload G r + a.2 + auditedRunControl G r := by
    unfold walkedAudit
    ac_rfl
  rw [pay,Nat.cast_add]
  exact (add_le_add (base hn) bound).trans (by linarith)

#print axioms walked_rate
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Sufficient residual-cost contract for this output vector. A full bit bound
also needs the implementation coverage argument and a proof of the premise. -/
theorem walked_shape (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) (extra : ℕ → ℕ) (A e : ℕ) (two : 2 ≤ e)
    (cap : ∀ r, 2 ≤ n → extra r ≤ A * (binaryWork G r)^e) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := sourceOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((walkedAudit G r + runPayload G r + a.2 + extra r : ℕ) : ℝ) ≤
      (8 + A) * ((n : ℝ)^(1600720/δ))^e) := by
  intro δ r a
  obtain ⟨len,eq,approx,base⟩ := walked_rate G ε he q
  refine ⟨len,eq,approx,fun hn => ?_⟩
  have hd : 0 < δ := lt_min he one_pos
  have up : δ ≤ 1 := min_le_right _ _
  have one : 1 ≤ (n : ℝ)^(1600720/δ) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  rw [Nat.cast_add,add_mul]
  refine add_le_add ((base hn).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one two) (by norm_num))) ((Nat.cast_le.mpr (cap r hn)).trans ?_)
  push_cast
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (binary_rate G hn δ hd up) e) (by positivity)

#print axioms walked_shape
end CorrelationClustering.Astra.Exec.Bits.Radial
