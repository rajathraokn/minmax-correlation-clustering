import CorrelationClustering.AstraSourceCost
import CorrelationClustering.AstraTapeWriter
import CorrelationClustering.AstraReadField

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

/-- The numeric billing annotations on rows are ghost data. -/
def wireRow {A : Type} (code : A → Option (Fin n)) (p : Fin n × A × ℕ) :=
  Bits.field (labelWidth n) (labelCode (some p.1)) ++
  Bits.field (labelWidth n) (labelCode (code p.2.1))

def wireSize (n m : ℕ) := m * (2 * labelWidth n + 1) + 1

theorem wire_length {A : Type} (code : A → Option (Fin n)) (rows : List (Fin n × A × ℕ)) :
    (framed (wireRow code) rows).length = wireSize n rows.length := by
  unfold wireSize
  induction rows with
  | nil => simp [framed]
  | cons p tail ih =>
    simp only [framed,wireRow,List.length_append,field_length,List.length_cons,Nat.succ_mul] at *
    omega

#print axioms wire_length
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def wireWrite {A : Type} (code : A → Option (Fin n)) : Writer (List (Fin n × A × ℕ)) :=
  writeList (fun p t =>
    let b := writeField (labelWidth n) (labelCode (code p.2.1)) t
    let a := writeField (labelWidth n) (labelCode (some p.1)) b.1
    (a.1,a.2+b.2))

theorem wireWrite_eq {A : Type} (code : A → Option (Fin n))
    (rows : List (Fin n × A × ℕ)) (s : Tape) :
    wireWrite code rows s = (framed (wireRow code) rows ++ s,wireSize n rows.length) := by
  unfold wireWrite wireSize
  induction rows with
  | nil => simp [framed,writeList]
  | cons p tail ih =>
    rw [writeList,ih]
    simp only [writeField_eq,framed,wireRow,List.cons_append,List.append_assoc,
      List.length_cons,Nat.succ_mul,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

#print axioms wireWrite_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
