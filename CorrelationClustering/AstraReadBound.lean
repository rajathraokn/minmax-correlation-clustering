import CorrelationClustering.AstraReadRun

namespace CorrelationClustering.Astra.Exec
open Bits.Counter
variable {n : ℕ}

theorem readExtra_le (G : SignedGraph (Fin n)) (r : ℕ) :
    readExtra G r ≤ (n+524288)^(2304*r+11553) := by
  have cap : Bits.vertexFee n + 2*n.size ≤ (n+524288)^2 := by
    have le : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Bits.vertexFee
    nlinarith
  have t := Rate.plus (by omega : 2 ≤ n+524288) (trialFee_cost n) (reload_spec G r).2
  exact (Rate.times t cap).trans (Nat.pow_le_pow_right (by omega) (by omega))

def readPhase (G : SignedGraph (Fin n)) (r : ℕ) :=
  (readRun G r).2 + pivotTransfers G r + allStates G r

theorem readPhase_le (G : SignedGraph (Fin n)) (r : ℕ) :
    readPhase G r ≤ (n+524288)^(4445*r+22236) := by
  have t := Rate.plus (by omega : 2 ≤ n+524288) (phaseWork_le G r) (readExtra_le G r)
  apply le_trans _ (t.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have a := (readRun_spec G r).2
  unfold readPhase phaseWork
  omega

def readWork (G : SignedGraph (Fin n)) (r : ℕ) := readPhase G r*4

theorem readWork_le (G : SignedGraph (Fin n)) (r : ℕ) :
    readWork G r ≤ (n+524288)^(4445*r+22237) := by
  rw [show 4445*r+22237 = 4445*r+22236+1 by omega,pow_succ]
  exact Nat.mul_le_mul (readPhase_le G r) (by omega)

theorem readCount (G : SignedGraph (Fin n)) (r : ℕ) :
    let k := (readRun G r).2
    let z := count k []
    value z.1 = k ∧ k+z.2+z.1.length ≤ readWork G r := by
  obtain ⟨eq,le⟩ := count_bound (readRun G r).2
  unfold readWork readPhase
  exact ⟨eq,by omega⟩

theorem read_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := readRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ readWork G r ∧ readWork G r ≤ n^(800340*⌈1/ε⌉₊)) := by
  intro r z
  refine ⟨?_,fun hn => ⟨?_,(readWork_le G r).trans (remove_offset hn ε he 4445 22237)⟩⟩
  · unfold z
    rw [(readRun_spec G r).1]
    exact (vertexRun_fin G ε he q).1
  · unfold z readWork readPhase
    omega

#print axioms readCount
#print axioms read_fin
end CorrelationClustering.Astra.Exec
