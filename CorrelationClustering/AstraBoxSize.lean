import CorrelationClustering.AstraBoxGraph

namespace CorrelationClustering.Astra.Exec

theorem batch_cap {m n L T : ℕ} (hm : m ≤ T) (hn : n ≤ T) (hl : L ≤ T) :
    m * UnitBox.sizeCap (2*m) n L ≤ 256 * (T+1)^4 := by
  calc
    _ ≤ T * UnitBox.sizeCap (2*T) T T := by
      unfold UnitBox.sizeCap
      dsimp only
      gcongr
    _ ≤ _ := by unfold UnitBox.sizeCap; dsimp only; ring_nf; omega

#print axioms batch_cap
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def graphQuestion (xs : List V) (r : ℕ) (rs : List (Row V)) (s : Finset (Ids rs)) :=
  boxRows (dense xs r rs) (right rs) (indices rs) (boxCols xs r) s

theorem box_small {r : ℕ} (rs : List (Row V)) (sm : LP.Small vs.length r rs)
    (s : Finset (Ids rs)) :
    UnitBox.Small (graphQuestion vs r rs s) (height vs.length).size := by
  have cap : height vs.length ≤ 2^(height vs.length).size := (Nat.size_le.mp le_rfl).le
  let ids := [false,true].product (indices rs)
  constructor
  · intro i j
    have le := paired_bound _ s _ (dense_bound vs rs sm) (ids.get i) ((boxCols vs r).get j)
    rw [← Int.natCast_natAbs] at le
    exact (Int.ofNat_le.mp le).trans cap
  · intro i
    let a := ids.get i
    have h := (sm a.2.1 (List.mem_toFinset.mp a.2.2)).2.1
    have le : vs.length+1 ≤ height vs.length := by unfold height; nlinarith
    change (sign s a * a.2.1.bound).natAbs ≤ _
    unfold sign
    split <;> simpa using h.trans (le.trans cap)

#print axioms box_small
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem box_dims (xs : List V) (r : ℕ) (rs : List (Row V)) (s : Finset (Ids rs)) :
    let q := graphQuestion xs r rs s
    q.rows = 2*rs.length ∧ q.cols = (boxCols xs r).length ∧
      q.cols ≤ (xs.length^2+1)^r * xs.length^4 := by
  refine ⟨?_,rfl,?_⟩
  · exact (List.length_product [false,true] (indices rs)).trans (by rw [indices_size]; rfl)
  · apply le_trans _ (columns_bound xs r)
    unfold graphQuestion boxRows
    change (boxCols xs r).length ≤ _
    unfold boxCols
    exact (List.dedup_sublist _).length_le.trans (by simp)

#print axioms box_dims
end CorrelationClustering.Astra.Exec
