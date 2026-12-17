import CorrelationClustering.AstraScaleRun

namespace CorrelationClustering.Astra.Exec
open LP

/-- Use binary vertex equality throughout the polymorphic evaluator.
Reserve two width scans as well as the comparisons for every old unit. -/
def vertexRun {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :=
  let z := @scaleRun (Fin n) (Bits.binaryEq n) (List.finRange n) G.pos G.neg r
  (z.1,z.2 * (Bits.vertexFee n + 2*n.size))

theorem vertexRun_spec {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    let z := vertexRun G r
    z.1 = (rootRun (List.finRange n) G.pos G.neg r).1 ∧
    z.2 ≤ (n+524288)^(4444*r+22223) := by
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  have nd := List.nodup_finRange n
  have eq := (scaleRun_spec all nd G.pos G.neg r).1
  have h := scaleRun_power all nd G.pos G.neg r
  rw [List.length_finRange] at h
  have cap : Bits.vertexFee n + 2*n.size ≤ (n+524288)^2 := by
    have le : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Bits.vertexFee
    nlinarith
  simp only [vertexRun,Subsingleton.elim (Bits.binaryEq n) (inferInstance : DecidableEq (Fin n))]
  have out := Rate.times h cap
  rw [show 4444*r+22221+2 = 4444*r+22223 by omega] at out
  exact ⟨eq,out⟩

theorem vertexRun_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := vertexRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ n^(799980*⌈1/ε⌉₊)) := by
  intro r z
  have h := vertexRun_spec G r
  refine ⟨?_,fun hn => h.2.trans (remove_offset hn ε he 4444 22223)⟩
  unfold z
  rw [h.1]
  exact (rootRun_fin G ε he q).1

#print axioms vertexRun_spec
#print axioms vertexRun_fin
end CorrelationClustering.Astra.Exec
