import CorrelationClustering.AstraReadGrid

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k : ℕ}

def columnDet (ks : List κ) (cmp : κ → κ → Bool × ℕ) (w : ℕ)
    (t : GridWords κ) (v : List (κ × Fraction)) (j : κ) : Output :=
  let copy := replaceGrid ks cmp t v j
  let d := jointRun ks cmp w ks copy.1
  (d.1,d.2+ks.length^2)

def storedCramer (ks : List κ) (cmp : κ → κ → Bool × ℕ)
    (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  let t := rowsOf ks (encodeMat A)
  let v := ks.map fun i => (i,word (a i))
  let d := jointRun ks cmp w ks t
  let c := collectWords ks (columnDet ks cmp w t v)
  ((d.1,c.1),d.2+ks.length^2+c.2)

theorem columnDet_eq (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) (j : κ) :
    columnDet ks cmp w (rowsOf ks (encodeMat A)) (ks.map fun i => (i,word (a i))) j =
      jointDet ks cmp w (encodeMat (A.updateCol j a)) := by
  simp only [columnDet,(replaceGrid_spec all ok A a j).1,jointDet]

theorem storedCramer_eq (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :
    storedCramer ks cmp w A a =
      (let d := jointDet ks cmp w (encodeMat A)
       let t := collectWords ks fun j => jointDet ks cmp w (encodeMat (A.updateCol j a))
       ((d.1,t.1),d.2+t.2)) := by
  have eq := funext (columnDet_eq all ok w A a)
  simp only [storedCramer,eq,jointDet]

/-- Initial scans of the two tables. Each read reserves the full list
search cost and a charge for the stored entry. -/
def startFee (p k : ℕ) := p^2*(readFee p k + 1) + p*(p*k+1+1)

theorem startFee_bound (p k : ℕ) : startFee p k ≤ p^2 * probeFee p k := by
  have h : p ≤ p^2 := by rw [sq]; nlinarith
  unfold startFee
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold probeFee readFee
  omega

def columnAddress (ks : List κ) (cmp : κ → κ → Bool × ℕ) (k w : ℕ)
    (t : GridWords κ) (v : List (κ × Fraction)) (j : κ) :=
  let copy := replaceGrid ks cmp t v j
  copy.2 + (addressRun ks cmp k w ks copy.1).2

theorem columnAddress_bound (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) (j : κ) :
    let t := rowsOf ks (encodeMat A)
    let v := ks.map fun i => (i,word (a i))
    columnAddress ks cmp k w t v j ≤
      (columnDet ks cmp w t v j).2 * probeFee ks.length k := by
  obtain ⟨eq,le⟩ := replaceGrid_spec all ok A a j
  have h := (jointRun_spec all ok w ks (encodeMat (A.updateCol j a))).2.2
  simp only [columnAddress,columnDet,eq,add_mul]
  rw [add_comm]
  exact Nat.add_le_add h (le.trans (Nat.mul_le_mul_left _ (by unfold probeFee; omega)))

#print axioms storedCramer_eq
#print axioms columnAddress_bound
end CorrelationClustering.Astra.Exec.Bits
