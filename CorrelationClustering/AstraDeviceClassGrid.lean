import CorrelationClustering.AstraDeviceClassStream

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

theorem class_budget (n m : ℕ) (hn : 0 < n) (len : m ≤ n) :
    m*(400*(n+2)^3)+4+1 ≤ 4*passBudget n := by
  have le := Nat.mul_le_mul_right (400*(n+2)^3) len
  have b : 1 ≤ n*(n+2)^3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold passBudget
  nlinarith

#print axioms class_budget
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classStart (read : Query (Fin n)) (Z : ℕ) (ps : List (GridPass n)) (U : Finset (Fin n))
    (w : Tape) :=
  classInput U (classTasks ps) (unary n) (false::protect (maskRemainder U w) (scaleTape Z))
    (wordBits (n := n) none) (protect (blocksFeed (passBlocks ps) [false]).reverse (matrixInput read))

theorem class_grid (hn : 0 < n) (read : Query (Fin n)) (Z : ℕ)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) (w : Tape) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    ∃ i, i+1 ≤ 4*passBudget n ∧
      Stops classStream (.inl (.inr .next),classStart read Z grid.2 grid.1.2 w)
        (.inr true,jobInput read Z grid.2 grid.1.2 raw.1 w) i := by
  intro xs grid raw
  obtain ⟨i,hi,g⟩ := class_stream grid.1.2 (classTasks grid.2) (class_traces get S m u L k M)
    (unary n) (false::protect (maskRemainder grid.1.2 w) (scaleTape Z)) (wordBits (n := n) none)
    (protect (blocksFeed (passBlocks grid.2) [false]).reverse (matrixInput read))
  rw [class_tasks] at g
  exact ⟨i,(Nat.add_le_add_right hi 1).trans
    (class_budget n _ hn (class_length get S m u L k M)),g⟩

#print axioms class_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

def classPrep := seqTable classStream jobMachine (fun _ => JobPC.start)

/-- Generate the masks, remove duplicates and orient them for maskChild.
The allowance includes the handoff to the next control state. -/
theorem class_prepare (hn : 0 < n) (read : Query (Fin n)) (Z : ℕ)
    (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) (w : Tape) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    ∃ i, i+1 ≤ 5*passBudget n ∧
      Stops classPrep (.inl (.inl (.inr .next)),classStart read Z grid.2 grid.1.2 w)
        (.inr .done,maskStart read Z grid.2 grid.1.2 (packedDistinct raw.1).1 w) i := by
  intro xs grid raw
  obtain ⟨i,hi,r⟩ := class_grid hn read Z get S m u L k M w
  have len := job_grid get S m u L k M
  have b := job_budget hn raw.1 len
  have g := job_input read Z grid.2 grid.1.2 raw.1 w len
  exact ⟨i+1+jobTime raw.1,by omega,seq_stops (q := jobMachine) (fun _ => .start) r g⟩

#print axioms class_prepare
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
