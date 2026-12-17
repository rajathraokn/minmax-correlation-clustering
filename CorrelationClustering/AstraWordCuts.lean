import CorrelationClustering.AstraMoveBits
import CorrelationClustering.AstraCramerSolve

namespace CorrelationClustering.Astra.Exec.Bits
open LP Face
variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [Fintype ι] {xs : List κ}

def roundFee (l t m p M i : ℕ) :=
  t * rowFee p (rowBits m p M i) + moveFee l p M i

/-- Count tests even when the current center is accepted or the
violated row has a zero normal. Fuel exhaustion makes no further test. -/
def wordCuts (ks : List κ) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ) (is : List ι) :
    ℕ → ℕ → Cut.State κ → (Option (Cut.Vec κ) × ℕ) × ℕ
  | 0, _, _ => ((none,0),0)
  | k+1, i, S =>
    let ans := separateWords ks A b M i is S.c
    match ans.1 with
    | none => ((some S.c,0),ans.2)
    | some a => if a = 0 then ((none,0),ans.2) else
        let z := wordMove ks M i S a
        let next := wordCuts ks A b M is k (i+1) z.1.1
        ((next.1.1,z.1.2+next.1.2),next.2+(ans.2+z.2))

theorem wordCuts_spec (all : ∀ j, j ∈ xs) (A : Matrix ι κ ℤ) (b : ι → ℤ) (M : ℕ)
    (is : List ι) (k i u : ℕ) (S : Cut.State κ) (pos : 1 ≤ M)
    (small : ∀ l j, |A l j| ≤ M) (bound : ∀ l, |b l| ≤ M)
    (path : Elim.Stages xs M (Cut.separate A b (weakPrecision (Fintype.card ι)
      (Fintype.card κ) M) is) k i S)
    (cap : ∀ l ≤ i+k, roundFee xs.length is.length (Fintype.card ι) (Fintype.card κ) M l ≤ u) :
    let sep := Cut.separate A b (weakPrecision (Fintype.card ι) (Fintype.card κ) M) is
    (wordCuts xs A b M is k i S).1 = runCuts xs M sep k i S ∧
    (wordCuts xs A b M is k i S).2 ≤ k*u := by
  intro sep
  induction k generalizing i S with
  | zero => simp [wordCuts,runCuts]
  | succ k ih =>
    rw [Elim.Stages] at path
    obtain ⟨eq,cost⟩ := separateWords_spec all A b M i is S pos small bound path.1
    change (separateWords xs A b M i is S.c).1 = sep S.c at eq
    have pay := cap i (by omega)
    have enough := cost.trans ((Nat.le_add_right _ _).trans pay)
    rw [wordCuts,runCuts,Nat.succ_mul]
    simp only [eq]
    cases hit : sep S.c with
    | none => exact ⟨rfl,enough.trans (Nat.le_add_left _ _)⟩
    | some a =>
      by_cases ne : a = 0
      · simp only [if_pos ne]
        exact ⟨trivial,enough.trans (Nat.le_add_left _ _)⟩
      have ha : ∀ j, Width M (a j) := by
        unfold sep Cut.separate at hit
        obtain ⟨l,_,rfl⟩ := Option.map_eq_some_iff.mp hit
        exact fun j => Width.int (small l j)
      obtain ⟨step,tail⟩ := path.2 a hit ne
      obtain ⟨val,fee⟩ := wordMove_spec all M i S a path.1 step ha
      let w := Cut.dirBits (Fintype.card κ) M i
      have same : (move xs w S a).1 = Elim.advance xs S a := by
        have h : Elim.Systems xs w S.P a := step.1
        simp only [move,vector_eq all h,Elim.advance]
      unfold w at same
      obtain ⟨ans,le⟩ := ih (i+1) _ tail (fun l hl => cap l (by omega))
      simp only [if_neg ne,val,same,ans]
      exact ⟨trivial,Nat.add_le_add le ((Nat.add_le_add cost fee).trans pay)⟩

#print axioms wordCuts_spec
end CorrelationClustering.Astra.Exec.Bits
