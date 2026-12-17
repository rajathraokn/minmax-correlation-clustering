import CorrelationClustering.AstraDeviceHuskLayer

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem shell_rows (rs : List Tape) (a b : Tape) :
    rawRows rs (a ++ b) = rawRows rs a ++ b := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [rawRows,rawRows,← ih]
    simp only [protect,List.cons_append,List.append_assoc]

theorem shell_blocks (bs : List RowBlock) (a b : Tape) :
    blocksFeed bs (a ++ b) = blocksFeed bs a ++ b := by
  induction bs generalizing a with
  | nil => rfl
  | cons p ps ih =>
    rw [blocksFeed,blocksFeed,← ih]
    have eq : blockFeed p (a ++ b) = blockFeed p a ++ b := by
      rw [blockFeed,blockFeed,List.cons_append,← shell_rows]
      simp only [protect,List.cons_append,List.append_assoc]
    rw [eq]

def shellTable (ms : List Tape) :=
  ms.reverse.flatMap fun bs => true :: false :: protect bs.reverse []

theorem shell_table (ds : List (Finset (Fin n))) (f : Finset (Fin n) → Retained n)
    (h : ∀ P, (f P).1.val.rows = []) (z : Tape) :
    blocksFeed (childBlocks (ds.map fun P => (P,f P))) z =
      shellTable (ds.map packedMask) ++ z := by
  induction ds generalizing z with
  | nil => rfl
  | cons P ds ih =>
    simp only [List.map_cons,childBlocks,blocksFeed,blockFeed,h,List.map_nil,rawRows] at *
    rw [ih]
    simp [shellTable,List.flatMap_append,protect,List.append_assoc]

theorem shell_record (ps : List (GridPass n)) (U : Finset (Fin n))
    (ds : List (Finset (Fin n))) (f : Finset (Fin n) → Retained n)
    (h : ∀ P, (f P).1.val.rows = []) (z : Tape) :
    recordStream ps U (ds.map fun P => (P,f P)) z =
      passRaw ps ++ (shellTable (ds.map packedMask) ++ (false :: protect (packedMask U) z)) := by
  rw [recordStream,shell_table ds f h,passRaw,← shell_blocks]
  rfl

#print axioms shell_rows
#print axioms shell_blocks
#print axioms shell_table
#print axioms shell_record
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
