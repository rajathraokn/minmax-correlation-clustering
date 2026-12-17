import CorrelationClustering.AstraTapeWriter
import CorrelationClustering.AstraIndexTape

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {n : ℕ}

def writeVertex : Writer (Fin n) := fun i => writeField n.size i.val

theorem writes_vertex : Writes (vertexTape (n := n)) writeVertex := by
  intro i s
  simp [writeVertex,writeField_eq,vertexTape,field_length]
  omega

def orderBits (i j : Fin n) :=
  if compareLE n.size i.val j.val 0 then (i,j) else (j,i)

theorem orderBits_eq (i j : Fin n) : orderBits i j = (min i j,max i j) := by
  have fit (x : Fin n) := x.isLt.trans (Nat.size_le.mp (le_refl n.size))
  simp only [orderBits,compare_spec _ _ _ 0 (fit i) (fit j) (by decide),add_zero,
    decide_eq_true_eq,← Fin.le_def]
  split
  · next h => rw [min_eq_left h,max_eq_right h]
  · next h => rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]

def sortBits : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨orderBits,by intro i j; rw [orderBits_eq,orderBits_eq,min_comm,max_comm]⟩

def writeEdge : Writer (Sym2 (Fin n)) := fun x s =>
  let z := writePair writeVertex writeVertex (sortBits x) s
  (z.1,z.2+n.size)

theorem writeEdge_eq (x : Sym2 (Fin n)) (s : Tape) :
    writeEdge x s = (pairTape x ++ s,3*n.size) := by
  have eq : sortBits x = orderedPair x := by
    refine Sym2.inductionOn x (fun i j => ?_)
    simp only [sortBits,orderedPair,Sym2.lift_mk,orderBits_eq]
  simp only [writeEdge,eq,writePair,writeVertex,writeField_eq,pairTape,joinFields,
    vertexTape,List.append_assoc]
  congr 1
  omega

theorem writes_edge : Writes (pairTape (n := n)) writeEdge := by
  intro x s
  rw [writeEdge_eq]
  simp only [pairTape,joinFields,vertexTape,List.length_append,field_length]
  exact ⟨trivial,by omega⟩

def writeCol : Writer (Col (Fin n)) :=
  writePair (writeList writeEdge)
    (writePair writeVertex (writePair writeVertex (writePair writeVertex writeVertex)))

theorem writes_col : Writes (colTape (n := n)) writeCol :=
  writes_edge.list.pair (writes_vertex.pair (writes_vertex.pair (writes_vertex.pair writes_vertex)))

#print axioms writeEdge_eq
#print axioms writes_col
end CorrelationClustering.Astra.Exec.Bits
