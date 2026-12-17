import CorrelationClustering.AstraStreamCost
import CorrelationClustering.AstraCramerReads

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k w : ℕ}

def streamBatch (ks : List κ) (cmp : κ → κ → Bool × ℕ) (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  let t := rowsOf ks (encodeMat A)
  let v := ks.map fun i => (i,word (a i))
  (streamRun ks cmp w ks t).2 +
    (ks.map fun j => (streamRun ks cmp w ks (replaceGrid ks cmp t v j).1).2).sum

variable [Fintype κ] {A : Elim.Mat κ} {a : κ → ℚ}

omit [Fintype κ] in
theorem streamBatch_le (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (h : Elim.Systems ks w A a) :
    streamBatch ks cmp w A a ≤ (priced ks cmp w A a).2 := by
  let t := rowsOf ks (encodeMat A)
  let v := ks.map fun i => (i,word (a i))
  have base := h.1
  rw [Elim.table_eq all] at base
  have col (j : κ) : (streamRun ks cmp w ks (replaceGrid ks cmp t v j).1).2 ≤
      (columnDet ks cmp w t v j).2 * fee w := by
    have path := h.2 j
    rw [Elim.table_eq all] at path
    unfold t v columnDet
    simp only [(replaceGrid_spec all ok A a j).1]
    exact streamRun_cost all ok _ _ _ path
  have cols (is : List κ) :
      (is.map fun j => (streamRun ks cmp w ks (replaceGrid ks cmp t v j).1).2).sum ≤
        (is.map fun j => (columnDet ks cmp w t v j).2).sum * fee w := by
    induction is with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (col j) ih
  simp only [streamBatch,priced,jointCramer,storedCramer,collectWords_eq all]
  rw [add_mul]
  exact Nat.add_le_add (streamRun_cost all ok _ _ _ base) (cols ks)

theorem combined_batch (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (h : Elim.Systems ks w A a) :
    let z := priced ks cmp w A a
    z.1 = (word A.det,fun j => word (A.updateCol j a).det) ∧
    streamBatch ks cmp w A a + (inputProbes ks cmp k w A a + z.2) ≤
      2 * (z.2 * (1+probeFee ks.length k)) := by
  have u := streamBatch_le all ok h
  have v := inputProbes_priced all ok w A a
  refine ⟨(jointCramer_spec all ok h).1,?_⟩
  rw [two_mul]
  exact Nat.add_le_add (u.trans ((Nat.le_add_left _ _).trans v)) v

#print axioms streamBatch_le
#print axioms combined_batch
end CorrelationClustering.Astra.Exec.Bits
