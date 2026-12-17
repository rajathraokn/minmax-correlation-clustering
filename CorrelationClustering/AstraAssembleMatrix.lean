import CorrelationClustering.AstraEmit

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

abbrev MatrixEntries (n : ℕ) := List ((Fin n × Fin n) × ℚ × ℕ)

def matrixItem (read : Query (Fin n)) (p : Fin n × Fin n) :=
  (p,read ([],p.1,p.2,p.1,p.2))

/-- One frame, one table cell and one bill addition per column.
Build directly onto the tail, without an intermediate list of pairs. -/
def assembleLine (read : Query (Fin n)) (i : Fin n) (tail : MatrixEntries n × ℕ) :
    List (Fin n) → (MatrixEntries n × ℕ) × ℕ
  | [] => (tail,1)
  | j::js =>
    let z := assembleLine read i tail js
    let a := matrixItem read (i,j)
    ((a::z.1.1,a.2.2+z.1.2),3+z.2)

theorem assembleLine_spec (read : Query (Fin n)) (i : Fin n)
    (tail : MatrixEntries n × ℕ) (js : List (Fin n)) :
    let row := js.map (fun j => matrixItem read (i,j))
    assembleLine read i tail js =
      ((row ++ tail.1,(row.map (fun p => p.2.2)).sum + tail.2),3*js.length+1) := by
  induction js with
  | nil => simp [assembleLine]
  | cons j js ih =>
    simp only [assembleLine,ih,List.map_cons,List.sum_cons,List.cons_append,
      List.length_cons,Prod.mk.injEq]
    exact ⟨⟨trivial,by omega⟩,by omega⟩

#print axioms assembleLine_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def assembleRows (read : Query (Fin n)) (js : List (Fin n)) :
    List (Fin n) → (MatrixEntries n × ℕ) × ℕ
  | [] => (([],0),1)
  | i::is' =>
    let z := assembleRows read js is'
    let a := assembleLine read i z.1 js
    (a.1,1+a.2+z.2)

theorem assembleRows_spec (read : Query (Fin n)) (js is' : List (Fin n)) :
    let tab := (is'.product js).map (matrixItem read)
    assembleRows read js is' =
      ((tab,(tab.map (fun p => p.2.2)).sum),is'.length*(3*js.length+2)+1) := by
  induction is' with
  | nil => simp [assembleRows,List.product]
  | cons i is' ih =>
    have e : (i::is').product js = js.map (Prod.mk i) ++ is'.product js :=
      List.product_cons i is' js
    simp only [assembleRows,ih,assembleLine_spec,e,List.map_append,List.map_map,
      Function.comp_def,List.sum_append,List.length_cons,Nat.succ_mul,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

#print axioms assembleRows_spec
end CorrelationClustering.Astra.Exec.Bits.Radial

namespace CorrelationClustering.Astra.Exec.Bits.Radial
open LP Mix Words History
variable {n : ℕ}

def matrixFrames (m : ℕ) := m*(3*m+2)+1

def assembledMatrix (xs : List (Fin n)) (read : Query (Fin n)) :=
  let t := assembleRows read xs xs
  let get := fun i j =>
    let z := pairRead (i,j) t.1.1
    (z.1.1,z.2)
  ((get,t.1.2),t.2)

theorem assembledMatrix_eq (xs : List (Fin n)) (read : Query (Fin n)) :
    assembledMatrix xs read = (meterMatrix xs read,matrixFrames xs.length) := by
  simp only [assembledMatrix,assembleRows_spec]
  rfl

#print axioms assembledMatrix_eq
end CorrelationClustering.Astra.Exec.Bits.Radial
