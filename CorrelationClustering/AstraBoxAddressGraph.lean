import CorrelationClustering.AstraBoxAddresses
import CorrelationClustering.AstraBoxRoute

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

def colAddress (vs : List V) (r : ℕ) (c : Col V) :=
  if h : c ∈ (columns vs r).toFinset then
    @List.idxOf _ instBEqOfDecidableEq (⟨c,h⟩ : Vars vs r) (boxCols vs r)
  else (boxCols vs r).length

theorem col_address (r : ℕ) (c : Col V) :
    colAddress vs r c ≤ (boxCols vs r).length := by
  unfold colAddress
  split
  · exact (List.idxOf_lt_length_iff.mpr (box_cols_all vs r _)).le
  · exact le_rfl

theorem point_address (r : ℕ) (x : Fin (boxCols vs r).length → ℚ) :
    (fun c => pointAt x (colAddress vs r c)) = pointTable vs r x := by
  funext c
  unfold colAddress pointTable
  split
  · rename_i h
    let j : Vars vs r := ⟨c,h⟩
    have le : @List.idxOf _ instBEqOfDecidableEq j (boxCols vs r) < (boxCols vs r).length :=
      List.idxOf_lt_length_iff.mpr (box_cols_all vs r j)
    exact dif_pos le
  · exact dif_neg (Nat.lt_irrefl _)

def graphKeys (vs : List V) (pos neg : V → Finset V) (r k : ℕ) :=
  (List.range (k+1)).map (graphKey vs pos neg r)

theorem graph_number (pos neg : V → Finset V) (r k : ℕ) :
    numberJobs (graphKeys vs pos neg r k) = graphJobs vs pos neg r k := by
  exact number_jobs (k+1) (graphKey vs pos neg r)

theorem graph_addresses (all : ∀ i, i ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (hk : k ≤ vs.length) :
    let keys := graphKeys vs pos neg r k
    let T := boxScale vs.length r
    keys.length = k+1 ∧
    (∀ a ∈ numberJobs keys, JobBound a k T (height vs.length).size) ∧
    ∀ c, colAddress vs r c ≤ T := by
  intro keys T
  have cap := (key_graph all nd pos neg 0 r (Nat.zero_le _)).2.2.2.1
  refine ⟨by simp [keys,graphKeys],?_,fun c => (col_address r c).trans cap⟩
  rw [show numberJobs keys = graphJobs vs pos neg r k from graph_number pos neg r k]
  exact (graph_jobs_bound all nd pos neg r k hk).2

theorem addressed_graph {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    let vs := List.finRange n
    let pick := selectJob (numberJobs (graphKeys vs G.pos G.neg r n))
    (pick = none ∧ cluster G r = id) ∨
    ∃ B ≤ n, pick = some (budgetJob vs G.pos G.neg r B) ∧
      let q := jobFace (graphKey vs G.pos G.neg r B)
      ∀ x : Fin q.cols → ℚ,
        (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) →
        roundArray vs (fun c => pointAt x (colAddress vs r c)) B r = cluster G r := by
  intro vs pick
  have h := route_graph G r
  unfold pick
  rw [graph_number]
  rcases h with no | ⟨B,hB,sel,hx⟩
  · exact Or.inl no
  · refine Or.inr ⟨B,hB,sel,?_⟩
    intro q x rows
    rw [point_address]
    exact hx x rows

#print axioms col_address
#print axioms point_address
#print axioms graph_number
#print axioms graph_addresses
#print axioms addressed_graph
end CorrelationClustering.Astra.UnitBox
