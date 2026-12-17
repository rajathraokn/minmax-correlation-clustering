import CorrelationClustering.AstraIndexSolve

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {xs : List V} {rs : List (Row V)} {r : ℕ}

def indexedRows (xs : List V) (r : ℕ) (rs : List (Row V)) (w : ℕ) :=
  Bits.cacheRows (Bits.rowKey xs.length) (Bits.keyTest xs r) (indices rs) (keys xs r)
    (fun i j => Bits.entryWord w j.1 i.1.terms)

theorem indexedRows_spec (all : ∀ j, j ∈ xs) (sm : Small xs.length r rs) (w : ℕ) :
    let t := indexedRows xs r rs w
    (Matrix.of fun i j => (t.1 i j).1) = (Bits.fillDense xs r rs w).1 ∧
    t.2 = (Bits.fillDense xs r rs w).2 ∧
    ∀ i j, (t.1 i j).2 ≤ ((indices rs).length * Bits.rowFeeKey xs.length r+1) +
      ((keys xs r).length*(5*r+6)+1) := by
  obtain ⟨eq,cost⟩ := Bits.cacheRows_spec (Bits.rowKey_spec sm) (Bits.keyTest_spec all r)
    (indices_all rs) (keys_all xs r) (fun i j => Bits.entryWord w j.1 i.1.terms)
  refine ⟨?_,cost,fun i j => (eq i j).2⟩
  simp only [Bits.fillDense,Bits.charged_eq (indices_all rs),Bits.charged_eq (keys_all xs r)]
  exact Matrix.ext fun i j => (eq i j).1

theorem indexed_load (all : ∀ j, j ∈ xs) (sm : Small xs.length r rs) (w : ℕ)
    (s : List (Ids rs)) (len : s.length ≤ (indices rs).length) (i : Ids rs) (j : Vars xs r) :
    let a := Bits.rowFeeKey xs.length r
    let mask := Bits.cacheMask (Bits.rowKey xs.length) (indices rs) s
    (mask.1 i).2 + ((indexedRows xs r rs w).1 i j).2 + 3 ≤
      Bits.loadFee (indices rs).length (keys xs r).length a (5*r+6) := by
  have m := (Bits.cacheMask_spec (Bits.rowKey_spec sm) (indices_all rs) s len).2.1 i
  have d := (indexedRows_spec all sm w).2.2 i j
  dsimp only [Bits.loadFee]
  omega

def indexPacket (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ :=
  let h := (heightCode xs.length).run
  let t := indexedRows xs r rs h.1
  let A := Matrix.of fun i j => (t.1 i j).1
  let z := Bits.indexSolve (Bits.rowKey xs.length) (Bits.keyTest xs r)
    (Bits.rowFeeKey xs.length r) (5*r+6) (indices rs) (keys xs r) A (right rs) h.1
  (packPoint xs r z.1,z.2+h.2+t.2)

def indexExtra (xs : List V) (r : ℕ) (rs : List (Row V)) :=
  Bits.indexFee (indices rs).length (keys xs r).length (Bits.rowFeeKey xs.length r)
    (5*r+6) (height xs.length) (Bits.steps (Ids rs) (Vars xs r) (height xs.length))

theorem indexPacket_spec (all : ∀ j, j ∈ xs) (sm : Small xs.length r rs) :
    (indexPacket xs r rs).1 = (densePacket xs r rs).1 ∧
    (indexPacket xs r rs).2 ≤ (densePacket xs r rs).2 + indexExtra xs r rs := by
  have ht : (heightCode xs.length).run.1 = height xs.length := Bits.Code.run_val _
  have fit : 1 ≤ height xs.length := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨eq,le⟩ := Bits.indexSolve_spec (Bits.rowKey_spec sm) (Bits.keyTest_spec all r)
    (indices_all rs) (keys_all xs r) (dense xs r rs) (right rs) (height xs.length) fit
    (dense_bound xs rs sm)
  obtain ⟨tab,fee,_⟩ := indexedRows_spec all sm (height xs.length)
  simp only [indexPacket,densePacket,ht,tab,fee,(Bits.fillDense_spec r rs sm).1,eq,indexExtra]
  exact ⟨trivial,by omega⟩

#print axioms indexed_load
#print axioms indexPacket_spec
end CorrelationClustering.Astra.Exec
