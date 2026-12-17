import CorrelationClustering.AstraFlagOutput
import CorrelationClustering.AstraFlagCache

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem firstSplit (xs : List (Fin n)) (key : Fin n → SplitCode n) (v : Fin n) :
    let rows := xs.map fun x => (x,key x)
    let hit := fun t : Fin n × SplitCode n => decide (t.2 = key v)
    ((firstCenter hit rows).map Prod.fst).getD v = rep xs key v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : key x = key v
    · simp [firstCenter,rep,h]
    · simp [rep,firstCenter,h] at ih ⊢
      exact ih

#print axioms firstSplit
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def splitProbe (rows : List (Fin n × SplitCode n)) (read : Fin n → SplitCode n × ℕ)
    (v : Fin n) :=
  let target := read v
  let z := meterFirst (fun t => splitCompare t.2 target.1) rows
  ((z.1.map Prod.fst).getD v,target.2+z.2)

theorem splitProbe_spec (xs : List (Fin n)) (read : Fin n → SplitCode n × ℕ)
    (key : Fin n → SplitCode n) (k C : ℕ) (h : ∀ v, (read v).1 = key v ∧ (read v).2 ≤ C)
    (len : ∀ v, (key v).1.length = k) (v : Fin n) :
    let rows := xs.map fun x => (x,(read x).1)
    (splitProbe rows read v).1 = rep xs key v ∧
    (splitProbe rows read v).2 ≤ C + xs.length*(codeFee n k + vertexFee n) := by
  intro rows
  let cost := codeFee n k + vertexFee n
  let test := fun t : Fin n × SplitCode n => splitCompare t.2 (key v)
  have spec (t : Fin n × SplitCode n) : (test t).1 = decide (t.2 = key v) ∧ (test t).2 ≤ cost := by
    obtain ⟨eq,b⟩ := splitCompare_spec t.2 (key v)
    rw [len] at b
    exact ⟨Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact eq),b⟩
  have er : rows = xs.map (fun x => (x,key x)) := by simp only [rows,fun x => (h x).1]
  obtain ⟨a,b⟩ := probe_first test (fun t => decide (t.2 = key v)) rows cost spec
  rw [show rows.length = xs.length from List.length_map _] at b
  simp only [splitProbe,(h v).1]
  refine ⟨?_,Nat.add_le_add (h v).2 b⟩
  simp only [test] at a
  rw [a,er]
  exact firstSplit xs key v

#print axioms splitProbe_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def splitTable (xs : List (Fin n)) (f : Fin n → List (Mark (Fin n)))
    (b : List (Mark (Fin n))) (g : Fin n → Fin n) :=
  let read := splitRead f b g
  let rows := xs.map fun x => (x,(read x).1)
  let t := tabulate xs (splitProbe rows read) id
  (t.1,(xs.map fun x => (read x).2).sum + t.2)

def splitFee (m n k : ℕ) :=
  let C := codeFee n k + (n+2)^8
  m*C + m*(C + m*(codeFee n k + vertexFee n))

theorem splitTable_spec {xs : List (Fin n)} (all : ∀ i, i ∈ xs)
    (f : Fin n → List (Mark (Fin n))) (b : List (Mark (Fin n))) (g : Fin n → Fin n)
    (len : ∀ v, (f v).length = b.length) :
    (splitTable xs f b g).1 = (labelTable xs (splitKey f b g)).1 ∧
    (splitTable xs f b g).2 ≤ splitFee xs.length n b.length := by
  let read := splitRead f b g
  let rows := xs.map fun x => (x,(read x).1)
  have step := splitProbe_spec xs read (splitKey f b g) b.length _ (splitRead_spec f b g) len
  have c := Words.sum_le_length xs (fun x => (read x).2) _
    (fun x _ => (splitRead_spec f b g x).2)
  obtain ⟨eq,d⟩ := tabulate_spec all (splitProbe rows read) id _ _ step
  exact ⟨eq.trans (labelTable_spec all _).1.symm,Nat.add_le_add c d⟩

#print axioms splitTable_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

theorem flagCache_length (xs : List (Fin n)) (U : Finset (Fin n)) (ps : List (Pass (Fin n)))
    (f : Finset (Fin n) → Result (Fin n)) (v : Fin n) :
    ((flagCache xs U ps f).1 v).length = (blank ps).length := by
  simp only [flagCache,flagCodes,flagRow,blank,List.length_map]

#print axioms flagCache_length
end CorrelationClustering.Astra.Exec.Bits.Radial
