import CorrelationClustering.AstraBoxAddresses

namespace CorrelationClustering.Astra.UnitBox

theorem lumen_find (enc : BudgetJob → List Bool) (test : List Bool → Bool)
    (ok : ∀ a, test (enc a) = answer (jobFace a.2)) (xs : List BudgetJob) :
    (xs.map enc).find? test = (selectJob xs).map enc := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.find?_cons,ok,select_job_cons]
    cases answer (jobFace a.2) <;> simp [ih]

theorem lumen_none (xs : List BudgetJob) :
    selectJob xs = none ↔ ∀ a ∈ xs, ¬ Feasible (jobFace a.2) := by
  induction xs with
  | nil => simp [selectJob]
  | cons a xs ih =>
    rw [select_job_cons,List.forall_mem_cons,← answer_spec,← ih]
    cases answer (jobFace a.2) <;> simp

theorem lumen_first (xs : List BudgetJob) (a : BudgetJob) :
    selectJob xs = some a ↔ Feasible (jobFace a.2) ∧
      ∃ l r, xs = l ++ a::r ∧ selectJob l = none := by
  constructor
  · induction xs with
    | nil => simp [selectJob]
    | cons b xs ih =>
      rw [select_job_cons]
      split
      · rename_i h
        rintro hba
        cases hba
        exact ⟨(answer_spec _).mp h,[],xs,rfl,rfl⟩
      · rename_i h
        intro hit
        obtain ⟨ok,l,r,e,no⟩ := ih hit
        exact ⟨ok,b::l,r,by simp [e],by rw [select_job_cons,if_neg h,no]⟩
  · rintro ⟨ok,l,r,rfl,no⟩
    have e : selectJob (a::r) = some a := by
      rw [select_job_cons,if_pos ((answer_spec _).mpr ok)]
    unfold selectJob at *
    rw [List.find?_append,no,e]
    rfl

theorem lumen_prefix (xs : List BudgetJob) (a : BudgetJob) :
    selectJob xs = some a ↔ Feasible (jobFace a.2) ∧
      ∃ l r, xs = l ++ a::r ∧ ∀ b ∈ l, ¬ Feasible (jobFace b.2) := by
  simp only [lumen_first,lumen_none]

end CorrelationClustering.Astra.UnitBox
