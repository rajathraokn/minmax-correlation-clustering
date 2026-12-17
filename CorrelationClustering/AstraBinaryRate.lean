import CorrelationClustering.AstraBinaryDriver

namespace CorrelationClustering.Astra.Exec
open Bits.Counter
variable {n : ℕ}

theorem binaryCount (G : SignedGraph (Fin n)) (r : ℕ) :
    let k := (binaryRun G r).2
    let z := count k []
    value z.1 = k ∧ k+z.2+z.1.length ≤ binaryWork G r := by
  obtain ⟨eq,le⟩ := count_bound (binaryRun G r).2
  unfold binaryWork
  exact ⟨eq,by omega⟩

theorem binary_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := binaryRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ binaryWork G r ∧ binaryWork G r ≤ n^(800360*⌈1/ε⌉₊)) := by
  intro r z
  refine ⟨?_,fun hn => ⟨?_,(binaryWork_le G r).trans (remove_offset hn ε he 4445 22238)⟩⟩
  · unfold z
    rw [(binaryRun_spec G r).1]
    exact (read_fin G ε he q).1
  · unfold z binaryWork
    omega

/-- Ceiling-free bound for the measured charge in the standard epsilon range. -/
theorem binary_rate (G : SignedGraph (Fin n)) (hn : 2 ≤ n)
    (ε : ℝ) (he : 0 < ε) (small : ε ≤ 1) :
    (binaryWork G ⌈4/ε⌉₊ : ℝ) ≤ (n : ℝ)^(1600720/ε) := by
  have bound := ((binary_fin G ε he id).2 hn).2
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have e : (⌈1/ε⌉₊ : ℝ) < 1/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have t : 1 ≤ 1/ε := (le_div_iff₀ he).mpr (by simpa using small)
  apply le_trans (Nat.cast_le.mpr bound)
  rw [Nat.cast_pow,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le h
  push_cast
  rw [show 1600720/ε = 1600720*(1/ε) by ring]
  linarith

#print axioms binaryCount
#print axioms binary_fin
#print axioms binary_rate
end CorrelationClustering.Astra.Exec
