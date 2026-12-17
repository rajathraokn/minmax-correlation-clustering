import CorrelationClustering.AstraRetainChild
import CorrelationClustering.AstraWireRead

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- Place fallback rows after the primary entries, preserving first-match semantics. -/
def closedRows (s : Fitted n (Fin n)) :=
  s.val.rows ++ (List.finRange n).map (fun i => (i,s.val.fallback i,0))

theorem closedRows_fetch (s : Fitted n (Fin n)) (x : Fin n) :
    fetch (x,0) x (closedRows s) = fetch (s.val.fallback x,0) x s.val.rows := by
  unfold closedRows
  generalize s.val.rows = rows
  induction rows with
  | nil => exact fetch_map (x,0) (fun i => (s.val.fallback i,0)) _ _ (List.mem_finRange x)
  | cons p tail ih =>
    obtain ⟨i,v⟩ := p
    simp only [List.cons_append,fetch,ih]

#print axioms closedRows_fetch
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def packedWidth (n : ℕ) := wireSize n (2*n)

theorem closedRows_bound (s : Fitted n (Fin n)) :
    (closedRows s).length ≤ 2*n ∧ wireSize n (closedRows s).length ≤ packedWidth n := by
  have h := s.property
  have b : (closedRows s).length ≤ 2*n := by
    simp only [closedRows,List.length_append,List.length_map,List.length_finRange]
    omega
  exact ⟨b,by unfold packedWidth wireSize; gcongr⟩

#print axioms closedRows_bound
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def packedPad (s : Fitted n (Fin n)) :=
  List.replicate (packedWidth n - wireSize n (closedRows s).length) false

def packedWrite (s : Fitted n (Fin n)) (tail : Tape) :=
  wireWrite some (closedRows s) (packedPad s ++ tail)

theorem packedWrite_spec (s : Fitted n (Fin n)) (tail : Tape) :
    (packedWrite s tail).1.length = packedWidth n + tail.length ∧
    (packedWrite s tail).1.drop (packedWidth n) = tail := by
  have h := (closedRows_bound s).2
  have e : (framed (wireRow some) (closedRows s) ++ packedPad s).length = packedWidth n := by
    rw [List.length_append,wire_length,packedPad,List.length_replicate]
    omega
  rw [packedWrite,wireWrite_eq]
  dsimp only
  rw [← List.append_assoc]
  constructor
  · rw [List.length_append,e]
  · exact e ▸ List.drop_left

#print axioms packedWrite_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem packedRead_spec (s : Fitted n (Fin n)) (tail : Tape) (x : Fin n) :
    let z := wireScan (some x) x (2*n) (packedWrite s tail).1
    z.1 = some (sourceValue s.val x) ∧ z.2 ≤ 2*n*wireStep n+1 := by
  have b := (closedRows_bound s).1
  obtain ⟨e,c⟩ := wireScan_spec some x x (closedRows s) _ b (packedPad s ++ tail)
  rw [closedRows_fetch] at e
  simp only [packedWrite,wireWrite_eq]
  exact ⟨e,c.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _)⟩

#print axioms packedRead_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
