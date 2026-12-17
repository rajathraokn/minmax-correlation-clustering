import CorrelationClustering.AstraBoxPick

namespace CorrelationClustering.Astra.UnitBox

def numberJobs (xs : List KeyInput) : List BudgetJob :=
  (List.range xs.length).zip xs

theorem number_jobs (k : ℕ) (f : ℕ → KeyInput) :
    numberJobs ((List.range k).map f) = (List.range k).map (fun i => (i,f i)) := by
  apply List.ext_getElem
  · simp [numberJobs]
  · intro i h₁ h₂
    simp [numberJobs]

def pointAt {n : ℕ} (x : Fin n → ℚ) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else 0

/-- Missing coordinates default to zero, including on an empty row. -/
theorem point_at {n : ℕ} (x : Fin n → ℚ) (i : ℕ) :
    pointAt x i = (List.ofFn x)[i]?.getD 0 := by
  rw [pointAt,List.getElem?_ofFn]
  split <;> rfl

#print axioms number_jobs
#print axioms point_at
end CorrelationClustering.Astra.UnitBox
