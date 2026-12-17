import CorrelationClustering.AstraKeyWriter

namespace CorrelationClustering.Astra.Exec
open LP Face Bits
variable {n : ℕ}

def writeSigned (w : ℕ) : Writer ℤ := fun x s =>
  let z := writeField w x.natAbs s
  (polarity x::z.1,z.2+1)

theorem writes_signed (w : ℕ) : Writes (signedTape w) (writeSigned w) := by
  intro x s
  simp only [writeSigned,writeField_eq,signedTape,List.cons_append,List.length_cons,field_length]
  exact ⟨trivial,by omega⟩

def writeRow : Writer (Row (Fin n)) := fun x =>
  writePair (writeList (writePair (writeSigned (n+1)) writeCol)) (writeSigned (n+1))
    (x.terms,x.bound)

theorem writes_row : Writes (rowTape (n := n)) writeRow :=
  (((writes_signed _).pair writes_col).list.pair (writes_signed _)).pre
    (fun x : Row (Fin n) => (x.terms,x.bound))

def writeIndex (rs : List (Row (Fin n))) (xs : List (Fin n)) (r : ℕ) :
    Writer (List (Ids rs) × List (Vars xs r)) :=
  writePair (writeList fun i => writeRow i.val) (writeList fun j => writeCol j.val)

theorem writes_index (rs : List (Row (Fin n))) (xs : List (Fin n)) (r : ℕ) :
    Writes (indexTape rs xs r) (writeIndex rs xs r) :=
  (writes_row.pre (fun i : Ids rs => i.val)).list.pair
    (writes_col.pre (fun j : Vars xs r => j.val)).list

#print axioms writes_row
#print axioms writes_index
end CorrelationClustering.Astra.Exec
