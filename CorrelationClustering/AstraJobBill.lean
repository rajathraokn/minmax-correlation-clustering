import CorrelationClustering.AstraIndexedLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {V : Type*} [DecidableEq V]

theorem jobBill (xs : List V) (U : Finset V) (ps : List (Pass V))
    (child : Finset V → Result V) (bill : Finset V → ℕ)
    (le : ∀ P, bill P ≤ 2*(child P).2) :
    ((distinctCount (jobs xs U ps)).1.map bill).sum ≤ 2*(runJobs xs U ps child).2.1 := by
  simp only [runJobs,List.map_map,Function.comp_def]
  induction (distinctCount (jobs xs U ps)).1 with
  | nil => simp
  | cons P rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (le P) ih

#print axioms jobBill
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
variable {n : ℕ}

theorem branchBill (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (S Q : Finset (Fin n)) (next audit : Resume (Fin n))
    (le : ∀ A qs tree, (audit A qs tree).2 ≤ 2*(next A qs tree).2) :
    (indexedBranch xs get S Q audit).1.1.2 ≤ 2*(indexedBranch xs get S Q next).1.1.2 := by
  unfold indexedBranch
  split
  · exact le _ _ _
  · exact le_rfl

#print axioms branchBill
end CorrelationClustering.Astra.Exec.Bits.Radial
