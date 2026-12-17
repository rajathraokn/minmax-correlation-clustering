import CorrelationClustering.AstraBoxSize

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Record the actual questions in order, including unsuccessful tests. -/
noncomputable def boxRun {ι : Type*} [DecidableEq ι] (ask : Finset ι → UnitBox.Question) :
    List ι → Finset ι → Finset ι × List UnitBox.Question
  | [], s => (s, [])
  | i::is, s =>
    let q := ask (insert i s)
    let rest := boxRun ask is (if UnitBox.answer q then insert i s else s)
    (rest.1, q::rest.2)

theorem box_run {ι : Type*} [DecidableEq ι] (ask : Finset ι → UnitBox.Question)
    (is : List ι) (s : Finset ι) :
    let z := boxRun ask is s
    z.1 = grow (fun t => UnitBox.answer (ask t)) is s ∧ z.2.length = is.length ∧
      ∀ q ∈ z.2, ∃ t, q = ask t := by
  induction is generalizing s with
  | nil => simp [boxRun,grow]
  | cons i is ih =>
    obtain ⟨eq,len,mem⟩ := ih (if UnitBox.answer (ask (insert i s)) then insert i s else s)
    refine ⟨eq,congrArg Nat.succ len,?_⟩
    intro q h
    rcases List.mem_cons.mp h with e|h
    · exact ⟨_,e⟩
    · exact mem q h

#print axioms box_run
end CorrelationClustering.Astra.Exec

namespace CorrelationClustering.Astra.Exec

open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def boxScale (n r : ℕ) :=
  n * (n+2) + (n^2+1)^r * (n^4 * (n+8)) + (n^2+1)^r * n^4 + (height n).size

/-- One complete tight-row scan at budget B. The charge is encoded input
length, excluding construction time, machine execution and point recovery. -/
theorem box_budget (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    let z := boxRun (graphQuestion vs r rs) (indices rs) ∅
    let L := (height vs.length).size
    packPoint vs r (normal (mask (dense vs r rs) z.1) (rhs (right rs) z.1)) =
      boxRoutine vs r rs ∧
    z.2.length = rs.length ∧ (∀ q ∈ z.2, UnitBox.Small q L) ∧
    (z.2.map fun q => UnitBox.sizeCap q.rows q.cols L).sum ≤
      256 * (boxScale vs.length r + 1)^4 := by
  intro rs z L
  obtain ⟨eq,len,mem⟩ := box_run (graphQuestion vs r rs) (indices rs) ∅
  have count : z.2.length = rs.length := len.trans (indices_size rs)
  refine ⟨?_,count,?_,?_⟩
  · change z.1 = _ at eq
    rw [eq]
    rfl
  · intro q h
    obtain ⟨t,rfl⟩ := mem q h
    exact box_small rs (rows_small all nd pos neg B r hb) t
  · let w := UnitBox.sizeCap (2*rs.length) (boxCols vs r).length L
    have same : (z.2.map fun q => UnitBox.sizeCap q.rows q.cols L) = z.2.map (fun _ => w) := by
      apply List.map_congr_left
      intro q h
      obtain ⟨t,rfl⟩ := mem q h
      rw [(box_dims vs r rs t).1,(box_dims vs r rs t).2.1]
    rw [same,List.map_const',List.sum_replicate,count,smul_eq_mul]
    have hm : rs.length ≤ boxScale vs.length r := by
      apply le_trans (rows_bound vs pos neg B r)
      unfold boxScale
      omega
    have hn : (boxCols vs r).length ≤ boxScale vs.length r := by
      apply le_trans (box_dims vs r rs ∅).2.2
      unfold boxScale
      omega
    exact batch_cap hm hn (show L ≤ boxScale vs.length r by unfold boxScale L; omega)

#print axioms box_budget
end CorrelationClustering.Astra.Exec
