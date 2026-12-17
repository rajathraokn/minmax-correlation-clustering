import CorrelationClustering.AstraBoxSelect
import CorrelationClustering.AstraBoxTable
import CorrelationClustering.AstraBoxGraph

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem route_none (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r : ℕ) (empty : selectJob (graphJobs vs pos neg r vs.length) = none) :
    (checked (boxRoutine vs r) pos neg).1 = id := by
  have eq := (graph_route all nd pos neg r vs.length le_rfl).2
  rw [empty,Option.map_none] at eq
  rw [← (bitRun_spec all nd (boxRoutine vs r) pos neg).1]
  unfold bitRun
  simp only [← eq]

theorem route_some (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (pick : selectJob (graphJobs vs pos neg r vs.length) =
      some (budgetJob vs pos neg r B)) :
    let q := jobFace (graphKey vs pos neg r B)
    ∀ x : Fin q.cols → ℚ,
      (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) →
      roundArray vs (pointTable vs r x) B r = (checked (boxRoutine vs r) pos neg).1 := by
  intro q x rows
  have h := pick
  unfold selectJob at h
  have ok := List.find?_some h
  have mem := List.mem_of_find?_eq_some h
  have bound := (graph_jobs_bound all nd pos neg r vs.length le_rfl).2 _ mem
  have same := point_table all nd pos neg B r bound.1 ((answer_spec _).mp ok) x rows
  have eq := (graph_route all nd pos neg r vs.length le_rfl).2
  rw [pick,Option.map_some] at eq
  rw [same,← (bitRun_spec all nd (boxRoutine vs r) pos neg).1]
  unfold bitRun
  simp only [← eq,budgetJob]

/-- A returned vector can feed rounding directly. The labels agree
with the original algorithm on both exits, including budget zero. -/
theorem route_graph {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    let vs := List.finRange n
    let pick := selectJob (graphJobs vs G.pos G.neg r n)
    (pick = none ∧ cluster G r = id) ∨
    ∃ B ≤ n, pick = some (budgetJob vs G.pos G.neg r B) ∧
      let q := jobFace (graphKey vs G.pos G.neg r B)
      ∀ x : Fin q.cols → ℚ,
        (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) →
        roundArray vs (pointTable vs r x) B r = cluster G r := by
  intro vs pick
  have all : ∀ i, i ∈ vs := fun i => List.mem_finRange i
  have nd := List.nodup_finRange n
  have len : vs.length = n := List.length_finRange
  rw [← box_cluster_eq]
  cases h : pick with
  | none =>
    refine Or.inl ⟨rfl,route_none all nd G.pos G.neg r ?_⟩
    rw [len]
    exact h
  | some a =>
    have mem := List.mem_of_find?_eq_some (show List.find?
      (fun j : BudgetJob => answer (jobFace j.2)) (graphJobs vs G.pos G.neg r n) = some a from h)
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (show a ∈ graphJobs vs G.pos G.neg r n from mem)
    refine Or.inr ⟨B,Nat.le_of_lt_succ (List.mem_range.mp hB),rfl,
      route_some all nd G.pos G.neg B r ?_⟩
    rw [len]
    exact h

#print axioms route_none
#print axioms route_some
#print axioms route_graph
end CorrelationClustering.Astra.UnitBox
