import CorrelationClustering.AstraBoxAccepts

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

def budgetJob (vs : List V) (pos neg : V → Finset V) (r B : ℕ) : BudgetJob :=
  (B,graphKey vs pos neg r B)

def graphJobs (vs : List V) (pos neg : V → Finset V) (r k : ℕ) :=
  (List.range (k+1)).map (budgetJob vs pos neg r)

theorem graph_jobs_bound (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (hk : k ≤ vs.length) :
    let xs := graphJobs vs pos neg r k
    xs.length = k+1 ∧ ∀ a ∈ xs, JobBound a k (boxScale vs.length r) (height vs.length).size := by
  intro xs
  refine ⟨by simp [xs,graphJobs],fun a ha => ?_⟩
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (show a ∈ graphJobs vs pos neg r k from ha)
  have le : B ≤ k := Nat.le_of_lt_succ (List.mem_range.mp hB)
  obtain ⟨small,keys,hm,hn,_⟩ := key_graph all nd pos neg B r (le.trans hk)
  exact ⟨le,hm,hn,small,keys⟩

theorem graph_select (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (hk : k ≤ vs.length) :
    selectJob (graphJobs vs pos neg r k) =
      (scan (accepted (asSolver (boxRoutine vs r)) vs pos neg r) k).map (budgetJob vs pos neg r) := by
  let test := accepted (asSolver (boxRoutine vs r)) vs pos neg r
  induction k with
  | zero =>
    change selectJob [budgetJob vs pos neg r 0] = (scan test 0).map _
    rw [select_job_cons,scan]
    have eq : answer (jobFace (budgetJob vs pos neg r 0).2) = test 0 :=
      graph_accepts all nd pos neg 0 r hk
    rw [eq]
    cases test 0 <;> rfl
  | succ k ih =>
    have step : graphJobs vs pos neg r (k+1) =
        graphJobs vs pos neg r k ++ [budgetJob vs pos neg r (k+1)] := by
      unfold graphJobs
      rw [List.range_succ,List.map_append,List.map_singleton]
    have eq : answer (jobFace (budgetJob vs pos neg r (k+1)).2) = test (k+1) :=
      graph_accepts all nd pos neg _ r hk
    rw [step,selectJob,List.find?_append]
    change (selectJob (graphJobs vs pos neg r k)).or
      (selectJob [budgetJob vs pos neg r (k+1)]) = (scan test (k+1)).map _
    rw [ih (by omega),select_job_cons,eq,scan]
    unfold test
    cases scan (accepted (asSolver (boxRoutine vs r)) vs pos neg r) k <;>
      cases accepted (asSolver (boxRoutine vs r)) vs pos neg r (k+1) <;> rfl

theorem graph_route (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (hk : k ≤ vs.length) :
    let pick := selectJob (graphJobs vs pos neg r k)
    let proc := boxRoutine vs r
    let table := fun a : BudgetJob => (a.1,asSolver proc (rows vs pos neg a.1 r))
    pick.map table = (trials proc pos neg k).1 ∧
      pick.map table = (bitTrials proc pos neg k).1 := by
  intro pick proc table
  have eq : pick.map table = (trials proc pos neg k).1 := by
    unfold pick
    rw [graph_select all nd pos neg r k hk,(trials_spec all nd proc pos neg k hk).1,
      Option.map_map]
    rfl
  exact ⟨eq,eq.trans (bitTrials_spec all nd proc pos neg k hk).1.symm⟩

#print axioms graph_jobs_bound
#print axioms graph_select
#print axioms graph_route
end CorrelationClustering.Astra.UnitBox
