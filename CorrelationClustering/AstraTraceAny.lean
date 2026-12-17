import CorrelationClustering.AstraTraceExecute

namespace CorrelationClustering.Astra.Exec.Bits.Radial

/-- Every ε > 0: run at δ = min ε 1. For ε > 1 this is the ε = 1 algorithm. -/
theorem trace_any {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := traceRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → (a.2 : ℝ) ≤ (n : ℝ)^(1600720/δ)) := by
  intro δ r a
  have hd : 0 < δ := lt_min he one_pos
  have h1 : δ ≤ 1 := min_le_right _ _
  have h2 : δ ≤ ε := min_le_left _ _
  obtain ⟨approx,work⟩ := trace_fin G δ hd q
  have pow : (n : ℝ)^δ ≤ (n : ℝ)^ε := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h,Real.zero_rpow hd.ne',Real.zero_rpow he.ne']
    · exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr h) h2
  have m : 0 ≤ multiplier δ r := by unfold multiplier; positivity
  refine ⟨approx.trans ?_,fun hn => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow m) (Nat.cast_nonneg _)
  · exact (Nat.cast_le.mpr (work hn).1).trans (binary_rate G hn δ hd h1)

#print axioms trace_any
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial

/-- Interface for FullBitRuntime: memory and control costs at most A·binaryWork^e
(e ≥ 1) keep the approximation and a runtime of (A+1)·(n^(1600720/min ε 1))^e. -/
theorem full_bit_shape {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε)
    (q : Fin n → Fin n) (extra : ℕ → ℕ) (A e : ℕ) (one : 1 ≤ e)
    (hA : ∀ r, extra r ≤ A * (binaryWork G r)^e) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := traceRun G r
    (G.maxCost a.1 : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((a.2 + extra r : ℕ) : ℝ) ≤ (A+1) * ((n : ℝ)^(1600720/δ))^e) := by
  intro δ r a
  have hd : 0 < δ := lt_min he one_pos
  have h1 : δ ≤ 1 := min_le_right _ _
  refine ⟨(trace_any G ε he q).1,fun hn => ?_⟩
  have w := ((trace_fin G δ hd q).2 hn).1
  have self : binaryWork G r ≤ (binaryWork G r)^e := Nat.le_self_pow (by omega) _
  have t : a.2 + extra r ≤ (A+1) * (binaryWork G r)^e := by
    have := hA r
    change (traceRun G r).2 + extra r ≤ _
    nlinarith
  have rate := binary_rate G hn δ hd h1
  calc ((a.2 + extra r : ℕ) : ℝ) ≤ ((A+1) * (binaryWork G r)^e : ℕ) := Nat.cast_le.mpr t
    _ = (A+1) * (binaryWork G r : ℝ)^e := by push_cast; ring
    _ ≤ (A+1) * ((n : ℝ)^(1600720/δ))^e := by gcongr

#print axioms full_bit_shape
end CorrelationClustering.Astra.Exec.Bits.Radial
