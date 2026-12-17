import CorrelationClustering.AstraIndexPass

namespace CorrelationClustering.Astra.Exec
variable {n : ℕ}

/-- An analysis cost. The vertex evaluator need not repeat the unsuccessful
budget searches to compute the bounds on pivot and index transfers. -/
def storeWork (G : SignedGraph (Fin n)) (r : ℕ) :=
  (vertexRun G r).2 + pivotTransfers G r + (copyIndices G r).2

theorem storeWork_le (G : SignedGraph (Fin n)) (r : ℕ) :
    storeWork G r ≤ (n+524288)^(4445*r+22233) := by
  have v := volume_le G r
  have base : (vertexRun G r).2 + pivotTransfers G r ≤ (n+524288)^(4444*r+22224) := by
    exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans v
  have indices := (copyIndices_spec G r).2.trans (addressWork_le n r)
  have both := Rate.plus (by omega : 2 ≤ n+524288) base indices
  exact both.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem storage_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := vertexRun G r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → storeWork G r ≤ n^(800260*⌈1/ε⌉₊)) := by
  intro r z
  exact ⟨(vertexRun_fin G ε he q).1,fun hn =>
    (storeWork_le G r).trans (remove_offset hn ε he 4445 22233)⟩

#print axioms storeWork_le
#print axioms storage_fin
end CorrelationClustering.Astra.Exec
