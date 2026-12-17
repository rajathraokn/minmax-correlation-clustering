import CorrelationClustering.AstraIndexWriter
import CorrelationClustering.AstraIndexPass

namespace CorrelationClustering.Astra.Exec
open LP Face Bits
variable {n : ℕ}

def writeBudgets (G : SignedGraph (Fin n)) (r : ℕ) : List ℕ → List Tape × ℕ
  | [] => ([],0)
  | B::bs =>
    let xs := List.finRange n
    let rs := rows xs G.pos G.neg B r
    let z := writeIndex rs xs r (indices rs,keys xs r) []
    let t := writeBudgets G r bs
    (z.1::t.1,z.2+1+t.2)

theorem writeBudgets_spec (G : SignedGraph (Fin n)) (r : ℕ) (bs : List ℕ) :
    let xs := List.finRange n
    let ss := bs.map fun B =>
      let rs := rows xs G.pos G.neg B r
      indexTape rs xs r (indices rs,keys xs r)
    (writeBudgets G r bs).1 = ss ∧ (writeBudgets G r bs).2 ≤ 2*massBits ss + ss.length := by
  induction bs with
  | nil => simp [writeBudgets,massBits]
  | cons B bs ih =>
    let xs := List.finRange n
    let rs := rows xs G.pos G.neg B r
    obtain ⟨eq,le⟩ := writes_index rs xs r (indices rs,keys xs r) []
    have mass (s : Tape) (ss : List Tape) : massBits (s::ss) = s.length + massBits ss := by
      simp [massBits]
    unfold rs xs at eq le
    dsimp only at ih ⊢
    simp only [writeBudgets,eq,List.append_nil,ih.1,List.map_cons,mass,List.length_cons]
    exact ⟨trivial,by have := ih.2; omega⟩

def buildIndices (G : SignedGraph (Fin n)) (r : ℕ) := writeBudgets G r (List.range (n+1))

theorem buildIndices_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (buildIndices G r).1 = inputTapes G r ∧
    (buildIndices G r).2 ≤ (n+524288)^(384*r+1923) := by
  obtain ⟨eq,le⟩ := writeBudgets_spec G r (List.range (n+1))
  have cap := Rate.times (inputTapes_le G r) (Rate.small (show 2 ≤ n+524288 by omega))
  change (buildIndices G r).2 ≤ 2*massBits (inputTapes G r)+(inputTapes G r).length at le
  exact ⟨eq,le.trans (le_trans (by omega) cap)⟩

def transferIndices (G : SignedGraph (Fin n)) (r : ℕ) :=
  let z := buildIndices G r
  let t := dynamicPass z.1
  (t.1,z.2+t.2)

theorem transferIndices_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    transferIndices G r = ((inputTapes G r).map some,(buildIndices G r).2+(copyIndices G r).2) := by
  simp only [transferIndices,(buildIndices_spec G r).1]
  exact Prod.ext (copyIndices_spec G r).1 rfl

#print axioms buildIndices_spec
#print axioms transferIndices_spec
end CorrelationClustering.Astra.Exec
