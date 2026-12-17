import CorrelationClustering.AstraDeviceStoredStage

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

attribute [local instance] recordFinite

def stagedGrid := seqTable stageRows matrixGrid
  (fun _ => Sum.inl (Sum.inl (Sum.inl SubPC.next)))

def StagedBound (read : Query (Fin n)) (Z u : ℕ) (x : Tape)
    (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (k : ℕ) :=
  let cs := List.finRange n
  let get := (meterMatrix cs read).1
  let H := (heavyScan cs U f b).1
  let Q := (indexedPack cs get u (enumerate cs H)).1.1
  ∃ i ≤ stageTime read Z+1+(matrixTime get u+1)+6177617*k, ∀ z : Tape,
    Stops stagedGrid (.inl (.inl (.inl (.inl .start))),x,scaleTape Z,z,matrixInput read)
      (.inr (.inr (.inr (.inr (.done (decide (1 < Q.card)))))),(packedMask Q).reverse,gridTape f,
        protect (packedMask H) (splitFlags U f b ++ heavyWidth n (savedTapes read Z z)),[]) i ∧
    ∀ j d, drive stagedGrid j (.inl (.inl (.inl (.inl .start))),x,scaleTape Z,z,matrixInput read) = some d →
      j ≤ i ∧ tapeSize d ≤ z.length+5*(stageTime read Z+1+(matrixTime get u+1)+6177617*k)

theorem staged_pack (read : Query (Fin n)) (Z j : ℕ) (x : Tape)
    (U : Finset (Fin n)) (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (k : ℕ)
    (len : x.length ≤ k)
    (h : MatrixBound (meterMatrix (List.finRange n) read).1 (scaleWord j Z).1.1 x U f b k) :
    StagedBound read Z (scaleWord j Z).1.1 x U f b k := by
  obtain ⟨i,hi,run⟩ := h
  refine ⟨stageTime read Z+1+i,by omega,?_⟩
  intro z
  have r := seq_stops (q := matrixGrid) (fun _ => Sum.inl (Sum.inl (Sum.inl SubPC.next)))
    (stored_stage read Z j x z) (run (savedTapes read Z z)).1
  refine ⟨r,fun l d e => ?_⟩
  obtain ⟨le,size⟩ := stops_space r e
  change tapeSize d ≤ x.length+(scaleTape Z).length+z.length+(matrixInput read).length+
    4*(stageTime read Z+1+i) at size
  have len2 : (scaleTape Z).length+(matrixInput read).length ≤ stageTime read Z := by
    unfold stageTime
    omega
  exact ⟨le,by omega⟩

#print axioms staged_pack
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Execute the retained layer through the branch decision from separate fields, binary Z and source records. -/
theorem staged_driver (hn : 0 < n) (read : Query (Fin n)) (S : Finset (Fin n)) (m Z L r M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let k := (startWord n r).1.1
    let xs := List.finRange n
    let get := (meterMatrix xs read).1
    let u := (scaleWord k Z).1.1
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    (retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 =
      (codeTable xs grid.1.2 (grid.2.map viewPass) (childView (projectChildren tab))).1 ∧
    StagedBound read Z u (sourceRecords grid.2 grid.1.2 tab) grid.1.2
      (retainCache (List.nodup_finRange n) grid.1.2 grid.2 f).1 (blank (grid.2.map viewPass))
      ((5*n+16)*layerBudget xs get S m u L k M) := by
  intro k xs get u grid raw tab
  obtain ⟨eq,h⟩ := matrix_driver hn get S m u L r M f
  have short := (source_driver hn get S m u L r M f).2.1
  exact ⟨eq,staged_pack read Z k _ _ _ _ _ short h⟩

#print axioms staged_driver
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
