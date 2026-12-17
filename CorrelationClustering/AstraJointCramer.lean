import CorrelationClustering.AstraColumnRead

namespace CorrelationClustering.Astra.Exec.Bits
open LP Matrix
variable {κ : Type*} [DecidableEq κ] {ks : List κ}
  {cmp : κ → κ → Bool × ℕ} {k : ℕ}

def jointCramer (ks : List κ) (test : κ → κ → Bool × ℕ) (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  storedCramer ks test w A a

def priced (ks : List κ) (test : κ → κ → Bool × ℕ) (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :=
  let z := jointCramer ks test w A a
  (z.1,z.2 * fee w)

theorem priced_eq (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k) (w : ℕ) (A : Elim.Mat κ) (a : κ → ℚ) :
    priced ks cmp w A a = cramerWords ks w A a := by
  have eq (B : Elim.Mat κ) := (jointDet_eq all ok w (encodeMat B)).symm
  simp only [priced,jointCramer,storedCramer_eq all ok,cramerWords,collectWords_eq all,eq,add_mul]
  congr 1
  have dist (ys : List κ) :
      (ys.map fun j => (jointDet ks cmp w (encodeMat (A.updateCol j a))).2).sum * fee w =
        (ys.map fun j => (jointDet ks cmp w (encodeMat (A.updateCol j a))).2 * fee w).sum := by
    induction ys with
    | nil => simp
    | cons j js ih => rw [List.map_cons,List.sum_cons,add_mul,ih,List.map_cons,List.sum_cons]
  rw [dist]

variable [Fintype κ]

theorem jointCramer_spec (all : ∀ i, i ∈ ks) (ok : KeyCost cmp k)
    {w : ℕ} {A : Elim.Mat κ} {a : κ → ℚ} (h : Elim.Systems ks w A a) :
    let z := jointCramer ks cmp w A a
    z.1 = (word A.det,fun j => word (A.updateCol j a).det) ∧ z.2 = Elim.batch ks A a ∧
    z.2 * probeFee ks.length k ≤ (priced ks cmp w A a).2 * probeFee ks.length k := by
  have e := (priced_eq all ok w A a).trans (cramerWords_eq all h)
  have pos : 0 < fee w := by unfold fee; omega
  refine ⟨congrArg Prod.fst e, Nat.eq_of_mul_eq_mul_right pos (congrArg Prod.snd e),?_⟩
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ pos)

#print axioms priced_eq
#print axioms jointCramer_spec
end CorrelationClustering.Astra.Exec.Bits
