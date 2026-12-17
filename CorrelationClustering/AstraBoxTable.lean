import CorrelationClustering.AstraBoxAccepts

namespace CorrelationClustering.Astra.UnitBox

open LP LP.Face Exec
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem packet_outside (r : ℕ) (p : Packet vs r) (c : Col V)
    (miss : c ∉ (columns vs r).toFinset) :
    decode (bitBound vs.length r) (unpack p) c = 0 := by
  have none (cs : List (Col V)) (ns : List ℕ) (h : c ∉ cs) :
      (lookupCount 0 c (cs.zip ns)).1 = 0 := by
    induction cs generalizing ns with
    | nil => simp [lookupCount]
    | cons a cs ih =>
      have ne : a ≠ c := fun eq => h (by simp [eq])
      have tail : c ∉ cs := fun t => h (List.mem_cons_of_mem _ t)
      cases ns with
      | nil => rfl
      | cons j ns => simpa [lookupCount,ne] using ih ns tail
  have eq : (getNum p c).1 = 0 := none _ _ (by simpa using miss)
  simp [decode,unpack,eq]

def pointTable (vs : List V) (r : ℕ) (x : Fin (boxCols vs r).length → ℚ) (c : Col V) : ℚ :=
  if h : c ∈ (columns vs r).toFinset then
    let j : Vars vs r := ⟨c,h⟩
    x ⟨@List.idxOf _ instBEqOfDecidableEq j (boxCols vs r),List.idxOf_lt_length_iff.mpr (box_cols_all vs r j)⟩
  else 0

theorem point_table (all : ∀ x, x ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (B r : ℕ) (hb : B ≤ vs.length) :
    let q := jobFace (graphKey vs pos neg r B)
    Feasible q → ∀ x : Fin q.cols → ℚ,
      (∀ i, (∑ j, (q.coeff i j : ℚ)*x j) ≤ (q.rhs i : ℚ)) →
      pointTable vs r x = asSolver (boxRoutine vs r) (rows vs pos neg B r) := by
  intro q ok x hx
  funext c
  unfold pointTable
  split
  · rename_i h
    let j : Vars vs r := ⟨c,h⟩
    let i : Fin (boxCols vs r).length := ⟨@List.idxOf _ instBEqOfDecidableEq j (boxCols vs r),
      List.idxOf_lt_length_iff.mpr (box_cols_all vs r j)⟩
    have eq : (boxCols vs r).get i = j := List.getElem_idxOf (l := boxCols vs r) (a := j) i.isLt
    have e := graph_values all nd pos neg B r hb ok x hx i i rfl
    rw [eq] at e
    exact e
  · rename_i miss
    exact (packet_outside r (boxRoutine vs r (rows vs pos neg B r)) c miss).symm

#print axioms packet_outside
#print axioms point_table
end CorrelationClustering.Astra.UnitBox
