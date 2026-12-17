import CorrelationClustering.AstraCramerCluster
import CorrelationClustering.AstraRoundCost

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [DecidableEq ι] [Fintype ι]
  {xs : List κ}

omit [Fintype ι] in
theorem meter_add (a b : Finset ι → Bool × ℕ) (u : ℕ)
    (ok : ∀ t, (a t).1 = (b t).1 ∧ (a t).2 ≤ (b t).2 + u)
    (is : List ι) (s : Finset ι) :
    (meter a is s).1 = (meter b is s).1 ∧
    (meter a is s).2 ≤ (meter b is s).2 + is.length*u := by
  induction is generalizing s with
  | nil => simp [meter]
  | cons j js ih =>
    obtain ⟨eq,le⟩ := ok (insert j s)
    obtain ⟨out,cost⟩ := ih (if (b (insert j s)).1 then insert j s else s)
    simp only [meter,eq,out,List.length_cons,Nat.succ_mul]
    exact ⟨trivial,by omega⟩

def wordQuestion (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) (s : Finset ι) :=
  let z := wordCuts ks (-(paired A s)) (-(target b s)) M ([false,true].product is)
    (steps ι κ M) 0 (Cut.start κ)
  (z.1.1.isSome,z.1.2+z.2)

def RoundLimit (ks : List κ) (is : List ι) (M u : ℕ) :=
  ∀ i ≤ steps ι κ M, roundFee ks.length ([false,true].product is).length
    (Fintype.card (Bool × ι)) (Fintype.card κ) M i ≤ u

theorem wordQuestion_spec (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) (s : Finset ι) (u : ℕ) (pos : 1 ≤ M)
    (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M)
    (path : Queries xs A b M is) (cap : RoundLimit xs is M u) :
    (wordQuestion xs A b M is s).1 = (question xs A b M is s).1 ∧
    (wordQuestion xs A b M is s).2 ≤ (question xs A b M is s).2 + steps ι κ M * u := by
  have sm (l j) : |(-(paired A s)) l j| ≤ M := by simpa using paired_bound A s M small l j
  have bd (l) : |(-(target b s)) l| ≤ M := by
    simp only [Pi.neg_apply,abs_neg,target,Face.sign]
    split <;> simpa using bound l.2
  obtain ⟨eq,le⟩ := wordCuts_spec all _ _ M ([false,true].product is) (steps ι κ M)
    0 u (Cut.start κ) pos sm bd (path s) (fun i hi => cap i (by rwa [zero_add] at hi))
  simp only [wordQuestion,question,filterRows,eq]
  exact ⟨trivial,Nat.add_le_add_left le _⟩

def solveWords (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :=
  let z := meter (wordQuestion ks A b M is) is ∅
  let w := Elim.detBits (Fintype.card κ) (Fintype.card ι * M^2)
  let r := recover ks w (mask A z.1) (rhs b z.1)
  (r.1,z.2+r.2)

theorem solveWords_spec (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) (u : ℕ) (pos : 1 ≤ M)
    (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M)
    (path : Queries xs A b M is) (cap : RoundLimit xs is M u) :
    (solveWords xs A b M is).1 = (solveBinary xs A b M is).1 ∧
    (solveWords xs A b M is).2 ≤ (solveBinary xs A b M is).2 + is.length * steps ι κ M * u := by
  obtain ⟨eq,le⟩ := meter_add _ _ _ (fun s =>
    wordQuestion_spec all A b M is s u pos small bound path cap) is ∅
  simp only [solveWords,solveBinary,commits,eq]
  rw [mul_assoc is.length,add_right_comm _ _ (is.length * _)]
  exact ⟨trivial,Nat.add_le_add_right le _⟩

#print axioms wordQuestion_spec
#print axioms solveWords_spec
end CorrelationClustering.Astra.Exec.Bits
