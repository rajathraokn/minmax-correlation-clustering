import CorrelationClustering.AstraMaskedRead

namespace CorrelationClustering.Astra.Exec
open LP Face
namespace Bits
variable {κ ι : Type*}

theorem proposals_le (ask : List ι → Bool × ℕ) (is s : List ι) :
    (listMeter ask is s).1.length ≤ is.length+s.length := by
  induction is generalizing s with
  | nil => simp [listMeter]
  | cons i is ih =>
    rw [listMeter,List.length_cons]
    refine (ih _).trans ?_
    split <;> first | omega | (rw [List.length_cons]; omega)

variable [DecidableEq κ] [DecidableEq ι] [Fintype κ]
  {ids : List ι} {ks : List κ} {row : ι → ι → Bool × ℕ} {a : ℕ}
  {key : κ → κ → Bool × ℕ} {b : ℕ}

def solveReads (row : ι → ι → Bool × ℕ) (key : κ → κ → Bool × ℕ) (a b : ℕ)
    (ls : List ι) (xs : List κ) (T : ι → κ → ℤ × ℕ) (c : ι → ℤ) (M : ℕ) :=
  let i := uniqueKeys row ls
  let j := uniqueKeys key xs
  let A := Matrix.of fun u v => (T u v).1
  let z := indexMeter row key a b xs j.1 ls (2*i.1.length) A c M
  let out := finishReads row key ls i.1 xs j.1 T c M z.1
  (out.1,i.2+j.2+z.2+out.2)

theorem solveReads_spec (ok : KeyCost row a) (keyOk : KeyCost key b)
    (ri : ∀ i, i ∈ ids) (kj : ∀ j, j ∈ ks)
    (T : ι → κ → ℤ × ℕ) (c : ι → ℤ) (M : ℕ)
    (bound : ∀ i j, (T i j).2 ≤ (ids.length*a+1)+(ks.length*b+1)) :
    let z := solveReads row key a b ids ks T c M
    let y := indexSolve row key a b ids ks (Matrix.of fun i j => (T i j).1) c M
    z.1 = y.1 ∧ z.2 ≤ y.2 := by
  let A := Matrix.of fun i j => (T i j).1
  let t := indexMeter row key a b ks ks.dedup ids (2*ids.dedup.length) A c M
  have len : t.1.length ≤ ids.length := by
    unfold t indexMeter
    exact (proposals_le _ ids []).trans (by simp)
  have f := finishReads_spec ok ri kj key b T c M t.1 len bound
  simp only [solveReads,indexSolve,(uniqueKeys_spec ok ids).1,(uniqueKeys_spec keyOk ks).1]
  exact ⟨f.1,Nat.add_le_add_left f.2 _⟩
end Bits

variable {V : Type*} [DecidableEq V] {xs : List V} {rs : List (Row V)} {r : ℕ}

theorem graphReads (all : ∀ j, j ∈ xs) (sm : Small xs.length r rs) :
    let h := (heightCode xs.length).run
    let t := indexedRows xs r rs h.1
    let z := Bits.solveReads (Bits.rowKey xs.length) (Bits.keyTest xs r)
      (Bits.rowFeeKey xs.length r) (5*r+6) (indices rs) (keys xs r) t.1 (right rs) h.1
    packPoint xs r z.1 = (indexPacket xs r rs).1 ∧ z.2+h.2+t.2 ≤ (indexPacket xs r rs).2 := by
  have f := Bits.solveReads_spec (Bits.rowKey_spec sm) (Bits.keyTest_spec all r)
    (indices_all rs) (keys_all xs r) _ (right rs) (heightCode xs.length).run.1
    (indexedRows_spec all sm (heightCode xs.length).run.1).2.2
  exact ⟨congrArg (packPoint xs r) f.1,Nat.add_le_add_right (Nat.add_le_add_right f.2 _) _⟩

#print axioms Bits.solveReads_spec
#print axioms graphReads
end CorrelationClustering.Astra.Exec
