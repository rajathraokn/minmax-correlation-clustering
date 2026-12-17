import CorrelationClustering.AstraDeviceArrayHead

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def rawTable (s : LabelSource n (Option (Fin n))) : Tape :=
  (s.rows.map fun entry => (wordBits entry.2.1).reverse).flatten

theorem raw_table (f : Fin n → Option (Fin n) × ℕ) (g : Fin n → Option (Fin n)) :
    let s := (sourceTab (List.finRange n) f g).1
    rawTable s = rawLabels (sourceValue s) := by
  intro s
  have h : sourceValue s = fun x => (f x).1 := by
    funext x
    exact congrArg Prod.fst (fetch_map (g x,0) f _ x (List.mem_finRange x))
  rw [h]
  simp only [s,sourceTab,rawTable,rawLabels,optionWords,List.map_map,Function.comp_def]

theorem raw_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    rawTable grid.1.1.val = rawLabels (sourceValue grid.1.1.val) := by
  intro grid
  simp only [grid,sourceGrid,sourcePartition,sourceLabels]
  exact raw_table _ _

def tableStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (S U : Finset (Fin n))
    (s : LabelSource n (Option (Fin n))) (z : Tape) : Four Tape :=
  (protect (packedMask S) (protect (passRaw ps).reverse []),
    protect (packedMask U) (scaleTape Z),z,protect (rawTable s) (matrixInput read))

theorem table_start (read : Query (Fin n)) (Z : ℕ) (get : Fin n → Fin n → ℚ × ℕ)
    (S : Finset (Fin n)) (m u L k M : ℕ) (z : Tape) :
    let grid := (sourceGrid (List.finRange n) get S m u L k M).1.1.1
    tableStart read Z grid.2 S grid.1.2 grid.1.1.val z =
      arrayStart read Z grid.2 S grid.1.2 (sourceValue grid.1.1.val) z := by
  intro grid
  unfold tableStart arrayStart
  rw [show rawTable grid.1.1.val = rawLabels (sourceValue grid.1.1.val) from raw_grid get S m u L k M]

#print axioms raw_table
#print axioms raw_grid
#print axioms table_start
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
