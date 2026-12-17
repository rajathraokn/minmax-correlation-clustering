import CorrelationClustering.AstraJointCramer

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k : ℕ}

def inputProbes (ks : List κ) (cmp : κ → κ → Bool × ℕ)
    (k w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  let t := rowsOf ks (encodeMat A)
  let v := ks.map fun i => (i,word (a i))
  (addressRun ks cmp k w ks t).2 + startFee ks.length k +
    (ks.map (columnAddress ks cmp k w t v)).sum

theorem inputProbes_bound (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :
    inputProbes ks cmp k w A a ≤ (jointCramer ks cmp w A a).2 * probeFee ks.length k := by
  let t := rowsOf ks (encodeMat A)
  let v := ks.map fun i => (i,word (a i))
  have cols (is : List κ) :
      (is.map (columnAddress ks cmp k w t v)).sum ≤
        (is.map fun j => (columnDet ks cmp w t v j).2).sum * probeFee ks.length k := by
    induction is with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (columnAddress_bound all ok w A a j) ih
  simp only [inputProbes,jointCramer,storedCramer,collectWords_eq all,add_mul]
  exact Nat.add_le_add (Nat.add_le_add (jointRun_spec all ok w ks (encodeMat A)).2.2
    (startFee_bound _ _)) (cols ks)

theorem inputProbes_priced (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :
    inputProbes ks cmp k w A a + (priced ks cmp w A a).2 ≤
      (priced ks cmp w A a).2 * (1 + probeFee ks.length k) := by
  have pos : 0 < fee w := by unfold fee; omega
  rw [Nat.mul_add,Nat.mul_one,add_comm]
  exact Nat.add_le_add_left ((inputProbes_bound all ok w A a).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos))) _

#print axioms inputProbes_bound
#print axioms inputProbes_priced
end CorrelationClustering.Astra.Exec.Bits
