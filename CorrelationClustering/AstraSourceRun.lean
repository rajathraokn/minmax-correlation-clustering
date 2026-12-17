import CorrelationClustering.AstraSourceStep

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceZero (xs : List (Fin n)) (read : Query (Fin n)) :=
  let tab := readMatrix xs read
  let z := sourceTab xs (fun x => Mix.first xs tab.1 x xs) id
  (z.1,tab.2+z.2)

theorem sourceZero_spec (xs : List (Fin n)) (w : Query (Fin n)) :
    sourceView (sourceZero xs w) = Mix.zero xs w ∧
    (sourceZero xs w).1.rows.length = xs.length := by
  exact ⟨rfl,by simp only [sourceZero,sourceTab,List.length_map]⟩

#print axioms sourceZero_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceFinish (B r : ℕ) (read : Query (Fin n)) :=
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  sourceExecute xs B p.1 r xs.toFinset 1 p.2 read

theorem sourceFinish_spec (B r : ℕ) (w : Query (Fin n)) :
    sourceView (sourceFinish B r w) = meterFinish (flagMeter n) B r w ∧
    (sourceFinish B r w).1.rows.length ≤ n := by
  let xs := List.finRange n
  let p := (startWord xs.length r).1
  have t := sourceExecute_spec xs B p.1 r xs.toFinset 1 p.2 w
  exact ⟨t.1,t.2.trans (List.length_finRange.le)⟩

#print axioms sourceFinish_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceEq (n : ℕ) : DecidableEq (Fin n) := inferInstance

def sourceDispatch [DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) : LabelSource n (Fin n) × ℕ :=
  match (searchDB db r h n le_rfl).1 with
  | none => (⟨[],id⟩,0)
  | some a =>
    if n = 0 then (⟨[],id⟩,0)
    else if a.B = 0 then ((sourceZero (List.finRange n) a.read).1,0)
    else sourceFinish a.B r a.read

theorem sourceDispatch_spec [inst : DecidableEq (Fin n)] (db : List (Read.Block n)) (r : ℕ)
    (h : aligned db r) :
    sourceView (sourceDispatch db r h) = meterDispatch (flagMeter n) db r h ∧
    (sourceDispatch db r h).1.rows.length ≤ n := by
  have e : inst = sourceEq n := Subsingleton.elim _ _
  subst inst
  dsimp only [sourceDispatch,meterDispatch]
  cases (searchDB db r h n le_rfl).1 with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some a =>
    by_cases hn : n = 0
    · simp only [hn,if_true]; exact ⟨rfl,Nat.zero_le _⟩
    simp only [hn,if_false]
    by_cases hz : a.B = 0
    · simp only [hz,if_true]
      exact ⟨rfl,((sourceZero_spec (List.finRange n) a.read).2.trans List.length_finRange).le⟩
    simpa only [hz,if_false] using sourceFinish_spec a.B r a.read

#print axioms sourceDispatch_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def sourceDriver (G : SignedGraph (Fin n)) (r : ℕ) :=
  @sourceDispatch n (binaryEq n) (reload G r).1 r (reload_aligned G r)

theorem sourceDriver_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    sourceView (sourceDriver G r) = meterDriver (flagMeter n) G r ∧
    (sourceDriver G r).1.rows.length ≤ n := by
  exact @sourceDispatch_spec n (binaryEq n) (reload G r).1 r (reload_aligned G r)

#print axioms sourceDriver_spec
end CorrelationClustering.Astra.Exec.Bits.Radial
