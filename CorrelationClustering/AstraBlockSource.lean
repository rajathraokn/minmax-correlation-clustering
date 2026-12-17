import CorrelationClustering.AstraReadKeys
import CorrelationClustering.AstraIndexPass

namespace CorrelationClustering.Astra.Exec
open LP Face Bits
variable {n : ℕ}

theorem framed_subtype {α : Type*} {P : α → Prop} (f : α → Tape) (xs : List (Subtype P)) :
    framed (fun i => f i.val) xs = framed f (xs.map Subtype.val) := by
  induction xs <;> simp [framed, *]

theorem encode_index (rs : List (Row (Fin n))) (xs : List (Fin n)) (r : ℕ) :
    indexTape rs xs r (indices rs,keys xs r) = Read.encode (rs,columns xs r) := by
  simp [indexTape,joinFields,framed_subtype,indices,keys,Read.encode,Function.comp_def]
  exact congrArg (framed colTape) (List.attach_map_subtype_val (columns xs r))

def sources (G : SignedGraph (Fin n)) (r : ℕ) : List (Read.Block n) :=
  let xs := List.finRange n
  (List.range (n+1)).map fun B => (rows xs G.pos G.neg B r,columns xs r)

theorem input_eq (G : SignedGraph (Fin n)) (r : ℕ) :
    inputTapes G r = (sources G r).map Read.encode := by
  simp [inputTapes,sources,List.map_map,Function.comp_def,encode_index]

theorem sources_valid (G : SignedGraph (Fin n)) (r : ℕ) :
    ∀ z ∈ sources G r, ∀ x ∈ z.1, Read.valid x := by
  intro z hz x hx
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hz
  have sm := rows_small (by simp : ∀ i : Fin n, i ∈ List.finRange n) (List.nodup_finRange n)
    G.pos G.neg B r (by simpa using Nat.le_of_lt_succ (List.mem_range.mp hB))
  rw [List.length_finRange] at sm
  obtain ⟨_,b,t⟩ := sm x hx
  exact ⟨b,fun i hi => (t i hi).1⟩

#print axioms encode_index
#print axioms input_eq
#print axioms sources_valid
end CorrelationClustering.Astra.Exec
