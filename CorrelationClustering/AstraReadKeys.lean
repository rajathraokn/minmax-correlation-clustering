import CorrelationClustering.AstraReadField

namespace CorrelationClustering.Astra.Exec.Bits.Read
open LP Face
variable {n : ℕ}

def edge (n : ℕ) : Reader (Sym2 (Fin n)) :=
  both (vertex n) (vertex n) fun i j => s(i,j)

theorem reads_edge (n : ℕ) : Reads pairTape (fun _ => True) (edge n) := by
  apply (reads_vertex n).combine (reads_vertex n)
  exact fun z _ => ⟨(orderedPair z).1,(orderedPair z).2,trivial,trivial,orderedPair_eq z,rfl⟩

def col (n : ℕ) : Reader (Col (Fin n)) :=
  let v := vertex n
  both (many (edge n)) (both v (both v (both v v Prod.mk) Prod.mk) Prod.mk) Prod.mk

theorem reads_col (n : ℕ) : Reads colTape (fun _ => True) (col n) := by
  have v := reads_vertex n
  have a := (reads_edge n).many.pair (v.pair (v.pair (v.pair v)))
  exact fun z _ => a z (by simp)

def valid (x : Row (Fin n)) :=
  x.bound.natAbs ≤ n+1 ∧ ∀ t ∈ x.terms, t.1.natAbs ≤ n+1

def row (n : ℕ) : Reader (Row (Fin n)) :=
  let a := integer (n+1)
  both (many (both a (col n) Prod.mk)) a Row.mk

theorem reads_row (n : ℕ) : Reads rowTape valid (row n) := by
  have a := reads_integer (n+1)
  apply (a.pair (reads_col n)).many.combine a
  exact fun z hz => ⟨z.terms,z.bound,fun t ht => ⟨hz.2 t ht,trivial⟩,hz.1,rfl,rfl⟩

abbrev Block (n : ℕ) := List (Row (Fin n)) × List (Col (Fin n))

def encode : Block n → Tape := joinFields (framed rowTape) (framed colTape)

def index (n : ℕ) : Reader (Block n) := both (many (row n)) (many (col n)) Prod.mk

theorem reads_index (n : ℕ) : Reads encode (fun z => ∀ x ∈ z.1, valid x) (index n) :=
  fun z hz => ((reads_row n).many.pair (reads_col n).many) z ⟨hz,by simp⟩

#print axioms reads_edge
#print axioms reads_row
#print axioms reads_index
end CorrelationClustering.Astra.Exec.Bits.Read
