import CorrelationClustering.AstraScanCuts

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] [Fintype κ] [Fintype ι]

/-- Use one list of distinct row IDs in all dot products. The pivot order
still uses the original column list, including any repeated indices. -/
def indexGram (ks : List κ) (us : List ι) (w : ℕ) (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let dot := fun u v : ι → ℤ =>
    ((accumulate w (fun j => word (u j)) (fun j => word (v j)) us).1.1 : ℚ)
  let col := fun j l => T l j
  ((Elim.table ks (Matrix.of fun i j => dot (col i) (col j))).1,
    (Elim.store ks 0 fun j => dot (col j) c).1)

def indexRecover (cmp : κ → κ → Bool × ℕ) (ks js : List κ) (us : List ι) (M : ℕ)
    (T : Matrix ι κ ℤ) (c : ι → ℤ) :=
  let w := (gramCode us.length M).run
  let d := (recoverCode us.length js.length M).run
  let z := indexGram ks us w.1 T c
  let t := priced ks cmp d.1 z.1 z.2
  ((t.1.1.1.natAbs,fun j => (t.1.2 j).1.natAbs),t.2 + gramFee us.length ks.length M + (w.2+d.2))

theorem indexRecover_eq {ks : List κ} {ids : List ι}
    (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks) (key : κ → κ → Bool × ℕ)
    (M : ℕ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (s : Finset ι) :
    let g := fun i => decide (i ∈ s)
    indexRecover key ks ks.dedup ids.dedup M (keepTable g A) (keepRhs g b) =
      liveRecover key ks ids M (mask A s) (rhs b s) := by
  obtain ⟨_,_,u,v⟩ := flag_tables s A b
  dsimp only
  rw [u,v,indexRecover,unique_card ri,unique_card kj]
  rfl

#print axioms indexRecover_eq
end CorrelationClustering.Astra.Exec.Bits
