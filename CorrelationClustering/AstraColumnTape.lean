import CorrelationClustering.AstraBitFrame

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {n : ℕ}

def vertexTape (i : Fin n) := field n.size i.val

theorem vertex_prefix : Prefix (vertexTape (n := n)) (fun _ => True) := by
  intro i j _ _ u v h
  have fit (l : Fin n) := l.isLt.trans (Nat.size_le.mp (le_refl n.size))
  obtain ⟨eq,t⟩ := field_prefix n.size _ _ (fit i) (fit j) u v h
  exact ⟨Fin.ext eq,t⟩

def orderedPair : Sym2 (Fin n) → Fin n × Fin n :=
  Sym2.lift ⟨fun i j => (min i j,max i j),fun i j => Prod.ext (min_comm i j) (max_comm i j)⟩

theorem orderedPair_eq (x : Sym2 (Fin n)) : s((orderedPair x).1,(orderedPair x).2) = x := by
  refine Sym2.inductionOn x (fun i j => ?_)
  simp only [orderedPair,Sym2.lift_mk]
  rcases le_total i j with h|h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,Sym2.eq_swap]

def pairTape (x : Sym2 (Fin n)) := joinFields vertexTape vertexTape (orderedPair x)

theorem pair_prefix : Prefix (pairTape (n := n)) (fun _ => True) := by
  intro i j _ _ u v h
  obtain ⟨eq,t⟩ := join_prefix vertex_prefix vertex_prefix (orderedPair i) (orderedPair j)
    ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ u v h
  exact ⟨by rw [← orderedPair_eq i,← orderedPair_eq j,eq],t⟩

def colTape : Col (Fin n) → Tape :=
  joinFields (framed pairTape)
    (joinFields vertexTape (joinFields vertexTape (joinFields vertexTape vertexTape)))

theorem col_prefix : Prefix (colTape (n := n)) (fun _ => True) := by
  intro i j _ _ u v h
  exact join_prefix (framed_prefix pair_prefix)
    (join_prefix vertex_prefix (join_prefix vertex_prefix (join_prefix vertex_prefix vertex_prefix)))
    i j (by simp) (by simp) u v h

theorem colTape_length (x : Col (Fin n)) :
    (colTape x).length ≤ colWidth n x.1.length := by
  have h := framed_length pairTape x.1 (2*n.size)
    (by intro i _; simp [pairTape,joinFields,vertexTape,field_length,two_mul])
  simp only [colTape,joinFields,List.length_append,vertexTape,field_length,colWidth]
  omega

theorem colTape_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs) (r : ℕ) (u v : Vars xs r) :
    (colTape u.val = colTape v.val ↔ u = v) ∧
    (colTape u.val).length ≤ (5*r+6)*vertexFee n := by
  refine ⟨⟨fun h => ?_,by rintro rfl; rfl⟩,(colTape_length u.val).trans (keyStorage all r u)⟩
  exact Subtype.ext (col_prefix u.val v.val trivial trivial [] [] (by rw [h])).1

#print axioms col_prefix
#print axioms colTape_spec
end CorrelationClustering.Astra.Exec.Bits
