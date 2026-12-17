import CorrelationClustering.AstraDeviceMatrixBill

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def matrixGrid := seqTable prepareTriangle packGrid
  (fun _ => Sum.inl (Sum.inl (Sum.inl HeaderPC.start)))

def MatrixBound (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (x : Tape)
    (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (k : ℕ) :=
  let cs := List.finRange n
  let H := (heavyScan cs U f b).1
  let Q := (indexedPack cs get u (enumerate cs H)).1.1
  ∃ i ≤ matrixTime get u+1+6177617*k, ∀ z : Tape,
    Stops matrixGrid (.inl (.inl (.inl .next)),matrixData get x,unary (128*u) ++ [false],z,[])
      (.inr (.inr (.inr (.done (decide (1 < Q.card))))),(packedMask Q).reverse,gridTape f,
        protect (packedMask H) (splitFlags U f b ++ heavyWidth n z),[]) i ∧
    ∀ j d, drive matrixGrid j (.inl (.inl (.inl .next)),matrixData get x,unary (128*u) ++ [false],z,[]) = some d →
      j ≤ i ∧ tapeSize d ≤ z.length+5*(matrixTime get u+1+6177617*k)

theorem matrix_pack (get : Fin n → Fin n → ℚ × ℕ) (u : ℕ) (ps : List (GridPass n))
    (U : Finset (Fin n)) (tab : RetainTable n) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (k : ℕ)
    (len : (sourceRecords ps U tab).length ≤ k)
    (h : PackBound get u (sourceRecords ps U tab) U f b k) :
    MatrixBound get u (sourceRecords ps U tab) U f b k := by
  obtain ⟨i,hi,run⟩ := h
  let x := sourceRecords ps U tab
  refine ⟨matrixTime get u+1+i,by omega,?_⟩
  intro z
  have g := (run z []).1
  simp only [List.append_nil] at g
  have r := seq_stops (q := packGrid) (fun _ => Sum.inl (Sum.inl (Sum.inl HeaderPC.start)))
    (matrix_prepare get u ps U tab z) g
  refine ⟨r,fun j d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space r e
  change tapeSize d ≤ (matrixData get x).length + (unary (128*u) ++ [false]).length +
    z.length + 0 + 4*(matrixTime get u+1+i) at size
  have hlen := matrix_length get u x
  change x.length ≤ k at len
  have m : matrixCost get u ≤ matrixTime get u := by unfold matrixTime; omega
  exact ⟨le,by omega⟩

#print axioms matrix_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Execute the retained layer through the branch decision given the rational matrix, scale and source records. -/
theorem matrix_driver (hn : 0 < n) (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    MatrixBound get u (sourceRecords grid.2 grid.1.2 tab) grid.1.2
      (retainCache (List.nodup_finRange n) grid.1.2 grid.2 f).1 (blank (grid.2.map viewPass))
      ((5*n+16)*layerBudget xs get S m u L k M) := by
  intro k xs grid raw tab
  obtain ⟨eq,h⟩ := pack_driver hn get S m u L r M f
  have short := (source_driver hn get S m u L r M f).2.1
  exact ⟨eq,matrix_pack get u grid.2 grid.1.2 tab _ _ _ short h⟩

#print axioms matrix_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
