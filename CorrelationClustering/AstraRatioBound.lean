import CorrelationClustering.AstraRatioRun

namespace CorrelationClustering.Astra.Exec
open Bits.Counter
variable {n : ℕ}

theorem ratioExtra_le (n r : ℕ) :
    ratioExtra n r * 4 ≤ (n+524288)^(101*r+142) := by
  have cap : Bits.vertexFee n + 2*n.size ≤ (n+524288)^2 := by
    have le : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Bits.vertexFee
    nlinarith
  have a := scaleCap_power n r
  have b := Rate.plus (by omega : 2 ≤ n+524288) a a
  unfold ratioExtra ratioFee
  rw [add_mul]
  have z := Rate.times (Rate.times b cap) (Rate.small (show 4 ≤ n+524288 by omega))
  exact z.trans (Nat.pow_le_pow_right (by omega) (by omega))

def ratioWork (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((ratioRun G r).2 + pivotTransfers G r + allStates G r)*4

theorem ratioWork_le (G : SignedGraph (Fin n)) (r : ℕ) :
    ratioWork G r ≤ (n+524288)^(4445*r+22238) := by
  have t := Rate.plus (by omega : 2 ≤ n+524288) (readWork_le G r) (ratioExtra_le n r)
  apply le_trans _ (t.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have a := (ratioRun_spec G r).2
  unfold ratioWork readWork readPhase
  omega

theorem ratioCount (G : SignedGraph (Fin n)) (r : ℕ) :
    let k := (ratioRun G r).2
    let z := count k []
    value z.1 = k ∧ k+z.2+z.1.length ≤ ratioWork G r := by
  obtain ⟨eq,le⟩ := count_bound (ratioRun G r).2
  unfold ratioWork
  exact ⟨eq,by omega⟩

theorem ratio_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := ratioRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ ratioWork G r ∧ ratioWork G r ≤ n^(800360*⌈1/ε⌉₊)) := by
  intro r z
  refine ⟨?_,fun hn => ⟨?_,(ratioWork_le G r).trans (remove_offset hn ε he 4445 22238)⟩⟩
  · unfold z
    rw [(ratioRun_spec G r).1]
    exact (read_fin G ε he q).1
  · unfold z ratioWork
    omega

#print axioms ratioWork_le
#print axioms ratioCount
#print axioms ratio_fin
end CorrelationClustering.Astra.Exec
