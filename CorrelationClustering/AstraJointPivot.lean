import CorrelationClustering.AstraBlockStream

namespace CorrelationClustering.Astra.Exec.Bits
open LP
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {test : κ → κ → Bool × ℕ} {k : ℕ}

/-- The second count charges writing, sizing and reading the flat bit
stream and traversing both lists of cells and row headers. -/
def streamRun (ks : List κ) (cmp : κ → κ → Bool × ℕ) (w : ℕ) :
    List κ → GridWords κ → Output × ℕ
  | [], _ => (((1,1),0),0)
  | i::is, input =>
    let saved := shuttle ks input
    let t := saved.1
    match (probeScan cmp w t i ks).1 with
    | none => (((0,1),ks.length+1),saved.2)
    | some j =>
      let next := rowsOf ks fun u v => (cellProbe cmp w t i j u v).1
      let z := streamRun ks cmp w is next
      let q := swapped cmp t i j i i
      let y := times (w+1) q.1 z.1.1
      ((if (cmp i j).1 then y.1 else flipWord y.1,z.1.2+(ks.length^2+ks.length+1)),
        saved.2+z.2)

def jointRun (ks : List κ) (cmp : κ → κ → Bool × ℕ) (w : ℕ) (is : List κ)
    (t : GridWords κ) : Output := (streamRun ks cmp w is t).1

theorem jointRun_spec (all : ∀ i, i ∈ ks) (ok : KeyCost test k) (w : ℕ)
    (is : List κ) (A : Words κ) :
    let z := jointRun ks test w is (rowsOf ks A)
    let t := addressRun ks test k w is (rowsOf ks A)
    (z.1,z.2*fee w) = eliminate ks w is A ∧
    z.1 = t.1 ∧ t.2 ≤ z.2*probeFee ks.length k := by
  induction is generalizing A with
  | nil => simp [jointRun,streamRun,addressRun,eliminate]
  | cons i is ih =>
    obtain ⟨eq,le⟩ := probeScan_spec all ok A w i ks
    have cap := le.trans (Nat.mul_le_mul_left ks.length
      (show readFee ks.length k ≤ probeFee ks.length k by unfold probeFee; omega))
    dsimp only
    rw [jointRun,streamRun,shuttle_eq,addressRun,eq,eliminate]
    cases hit : ks.find? (fun j => nonzero w (A j i)) with
    | none => exact ⟨rfl,rfl,cap.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
    | some j =>
      let B := fun u => A (Equiv.swap i j u)
      let C := fun u v => (pivotCell w B i u v).1
      have cells : (fun u v => (cellProbe test w (rowsOf ks A) i j u v).1) = C :=
        funext fun u => funext fun v => (cellProbe_spec all ok A w i j u v).1
      obtain ⟨val,same,cost⟩ := ih C
      unfold jointRun at same cost
      obtain ⟨p,q⟩ := swapped_spec all ok A i j i i
      obtain ⟨sign,sg⟩ := ok i j
      have overhead : (swapped test (rowsOf ks A) i j i i).2 +
          (test i j).2 ≤ probeFee ks.length k := by unfold probeFee; omega
      simp only [cells,fill_eq all,fill_size,p,sign,decide_eq_true_eq]
      constructor
      · unfold C B jointRun at val
        rw [← val,add_mul]
      · constructor
        · rw [same]
        · rw [add_mul,Nat.succ_mul,add_mul]
          exact Nat.add_le_add cost (Nat.add_le_add (Nat.add_le_add_left cap _) overhead)

def jointDet (ks : List κ) (cmp : κ → κ → Bool × ℕ) (w : ℕ) (A : Words κ) : Output :=
  let z := jointRun ks cmp w ks (rowsOf ks A)
  (z.1,z.2+ks.length^2)

theorem jointDet_eq (all : ∀ i, i ∈ ks) (ok : KeyCost test k) (w : ℕ) (A : Words κ) :
    let z := jointDet ks test w A
    (z.1,z.2*fee w) = binaryDet ks w A := by
  simp only [jointDet,binaryDet,fill_eq all,fill_size,← (jointRun_spec all ok w ks A).1,add_mul]

#print axioms jointRun_spec
#print axioms jointDet_eq
end CorrelationClustering.Astra.Exec.Bits
