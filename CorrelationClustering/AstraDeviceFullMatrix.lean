import CorrelationClustering.AstraDeviceDimension

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

def matrixValues (cs : List (Fin n)) :=
  (cs.product cs).map fun p => (get p.1 p.2).1

theorem matrix_answers (cs : List (Fin n)) :
    ((matrixValues get cs).map fun x => ratioAnswer x (128*u)) = fullTests get u cs cs := by
  unfold matrixValues fullTests
  rw [List.map_map]
  simp only [Function.comp_def,ratio_probe]
  generalize cs = cols
  suffices h : ∀ rows : List (Fin n),
      ((rows.product cols).map fun p => (test (get p.1 p.2).1 2 (256*u)).1.1) =
        rows.flatMap (fun x => cols.map (packBit get u x)) from h cols
  intro rows
  induction rows with
  | nil => rfl
  | cons x rows ih =>
    rw [show (x::rows).product cols = cols.map (Prod.mk x) ++ rows.product cols by rfl,
      List.map_append,List.map_map,ih,List.flatMap_cons]
    rfl

#print axioms matrix_answers
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

def matrixData (a : Tape) :=
  ratioRecords (matrixValues get (List.finRange n)).reverse (false::a)

def matrixCost := ratioCost (128*u) (matrixValues get (List.finRange n)).reverse

theorem matrix_sub (a z : Tape) :
    let cs := List.finRange n
    Stops subTable (.next,matrixData get a,unary (128*u) ++ [false],z,[])
      (.done,a,[],z,(fullTests get u cs cs).reverse) (matrixCost get u) := by
  have h := ratio_batch (matrixValues get (List.finRange n)).reverse (128*u) a [] z []
  rw [List.append_nil,List.map_reverse,matrix_answers] at h
  exact h

#print axioms matrix_sub
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

variable (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ)

def matrixCount := seqTable subTable dimensionTable (fun _ => DimPC.start)
def prepareTriangle := seqTable matrixCount selectTriangle (fun _ => TrianglePC.load)
def matrixTime :=
  matrixCost get u+1+(4*labelWidth n+4*n+6)+1+(4*n^2+4*n+3)

/-- One row-major matrix, one scale counter and the existing source records.
No comparison answers are part of the input. -/
theorem matrix_prepare (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n) (z : Tape) :
    let a := sourceRecords ps U tab
    Stops prepareTriangle (.inl (.inl .next),matrixData get a,unary (128*u) ++ [false],z,[])
      (.inr .done,a,[],z,triangleTape get u (List.finRange n)) (matrixTime get u) := by
  intro a
  let v := (fullTests get u (List.finRange n) (List.finRange n)).reverse
  have g := dimension_run (wordBits (n := n) none) (packedMask U).reverse
    (childRecords tab (passRecords ps)) z v
  dsimp only at g
  rw [List.length_reverse,show (packedMask U).length = n by simp [packedMask],
    show (wordBits (n := n) none).length = labelWidth n by exact field_length _ _] at g
  have h := seq_stops (q := dimensionTable) (fun _ => DimPC.start) (matrix_sub get u a z) g
  exact seq_stops (p := matrixCount) (q := selectTriangle) (fun _ => TrianglePC.load) h
    (select_triangle get u a z)

#print axioms matrix_prepare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
