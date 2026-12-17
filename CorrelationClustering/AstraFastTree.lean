import CorrelationClustering.AstraSort
import CorrelationClustering.AstraCache

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V}

/-- Count representative queries, allowing three per vertex on a merge.
Each new representative table reads only the immediately preceding table. -/
def sweep (xs : List V) : List (V × V) → Finset (Sym2 V) → (V → V) → Finset (Sym2 V) × ℕ
  | [], F, _ => (F,0)
  | (a,b) :: ps, F, rep =>
    if rep a = rep b then
      let out := sweep xs ps F rep
      (out.1,2+out.2)
    else
      let table := memo xs (mergeRep rep a b) id
      let out := sweep xs ps (insert s(a,b) F) table
      (out.1,2+3*xs.length+out.2)

theorem sweep_spec (all : ∀ x, x ∈ vs) (ps : List (V × V)) (F : Finset (Sym2 V))
    (rep : V → V) :
    (sweep vs ps F rep).1 = (kruskal ps F rep).1 ∧
    (sweep vs ps F rep).2 ≤ ps.length * (2+3*vs.length) := by
  induction ps generalizing F rep with
  | nil => simp [sweep,kruskal]
  | cons q ps ih =>
    obtain ⟨a,b⟩ := q
    rw [sweep,kruskal,List.length_cons,Nat.succ_mul ps.length,add_comm (ps.length * _)]
    simp only [memo_eq all]
    split
    · exact ⟨(ih _ _).1,Nat.add_le_add (Nat.le_add_right 2 _) (ih F rep).2⟩
    · exact ⟨(ih _ _).1,Nat.add_le_add le_rfl (ih _ _).2⟩

def fastTree (xs : List V) (d : V → V → ℚ) (qs : List V) :=
  let ps := qs.product qs
  let sorted := sortCount (fun a b : V × V => decide (d a.1 a.2 ≤ d b.1 b.2)) ps.length ps
  let out := sweep xs sorted.1 ∅ id
  (out.1,sorted.2 + out.2)

def treeCap (n : ℕ) := 4*(n^2)^2 + n^2 * (2+3*n)

theorem fastTree_eq (all : ∀ x, x ∈ vs) (w : Col V → ℚ) (qs : List V) :
    (fastTree vs (distance w) qs).1 = tree w qs := by
  simp only [fastTree,fun le ps => (sortCount_spec le _ ps le_rfl).1]
  exact (sweep_spec all _ _ _).1

theorem fastTree_count (all : ∀ x, x ∈ vs) (d : V → V → ℚ) (qs : List V)
    (len : qs.length ≤ vs.length) :
    (fastTree vs d qs).2 ≤ treeCap vs.length := by
  let ps := qs.product qs
  let le := fun a b : V × V => decide (d a.1 a.2 ≤ d b.1 b.2)
  have size : ps.length ≤ vs.length^2 := by
    rw [show ps.length = qs.length*qs.length from List.length_product qs qs,sq]
    exact Nat.mul_le_mul len len
  obtain ⟨eq,bound⟩ := sortCount_spec le ps.length ps le_rfl
  apply Nat.add_le_add (bound.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left size 2)))
  apply le_trans (sweep_spec all (sortCount le ps.length ps).1 ∅ id).2
  rw [eq,List.length_mergeSort]
  exact Nat.mul_le_mul_right _ size

#print axioms fastTree_eq
#print axioms fastTree_count
end CorrelationClustering.Astra.Exec
