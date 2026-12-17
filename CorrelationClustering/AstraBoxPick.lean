import CorrelationClustering.AstraBoxKeys

namespace CorrelationClustering.Astra.UnitBox

abbrev BudgetJob := ℕ × KeyInput

noncomputable def jobFace (q : KeyInput) :=
  propose q.plan (decisions q.plan q.data.length [])

noncomputable def selectJob (xs : List BudgetJob) :=
  xs.find? fun a => answer (jobFace a.2)

def JobBound (a : BudgetJob) (K T L : ℕ) :=
  a.1 ≤ K ∧ a.2.data.length ≤ T ∧ a.2.plan.base.cols ≤ T ∧
    Small a.2.plan.base L ∧ ∀ x ∈ a.2.data, x.1 < a.2.data.length

theorem select_job_cons (a : BudgetJob) (xs : List BudgetJob) :
    selectJob (a::xs) = if answer (jobFace a.2) then some a else selectJob xs := by
  cases h : answer (jobFace a.2) <;> simp [selectJob,h]

#print axioms select_job_cons
end CorrelationClustering.Astra.UnitBox
