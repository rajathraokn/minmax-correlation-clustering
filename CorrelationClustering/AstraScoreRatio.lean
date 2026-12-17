import CorrelationClustering.AstraCenterRatio

namespace CorrelationClustering.Astra.Exec.Bits.Ratio
variable {V : Type*} [DecidableEq V] {xs : List V}

def ringTerm (d : V → V → ℚ) (U : Finset V) (r t : ℚ) (x : V) : Term :=
  (1,(Grid.ball d U (r-t) x).card,(Grid.ball d U (r+t) x).card)

/-- Subtract one copy of the proposed rate per test. -/
def score (xs : List V) (d : V → V → ℚ) (U T : Finset V) (r t : ℚ) (p q : ℕ) :=
  let tests := enumerate xs T
  check (tests.map (ringTerm d U r t) ++ tests.map (fun _ => (0,p,q)))

theorem score_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (d : V → V → ℚ) (U T : Finset V)
    (r t : ℚ) (p q : ℕ) :
    (score xs d U T r t p q).1 = decide (Grid.score d U T r t ≤ T.card*((p : ℚ)/q)) := by
  simp only [score,check_eq,List.map_append,List.sum_append,term_sum all nd,Finset.sum_const,
    nsmul_eq_mul,value,ringTerm,Grid.score,Nat.cast_one,Nat.cast_zero,zero_sub,mul_neg,
    ← sub_eq_add_neg,sub_nonpos]

theorem score_cost (all : ∀ i, i ∈ xs) (d : V → V → ℚ) (U T : Finset V)
    (r t : ℚ) (p q : ℕ) {H : ℕ} (big : 16 ≤ H) (size : 2*xs.length ≤ H)
    (hp : p ≤ H) (hq : q ≤ H) : (score xs d U T r t p q).2 ≤ H^27 := by
  apply check_cost big
  · have len : (enumerate xs T).length ≤ xs.length := List.length_filter_le _ _
    simp only [List.length_append,List.length_map]
    omega
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    have a := size_bound all (Grid.ball d U (r-t) x)
    have b := size_bound all (Grid.ball d U (r+t) x)
    simp only [Small,ringTerm]
    omega
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.zero_le _,hp,hq⟩

def passes (xs : List V) (d : V → V → ℚ) (U T : Finset V) (D t : ℚ) (p q : ℕ) (r : ℚ) :=
  let z := score xs d U T r t p q
  (decide (D/4 ≤ r ∧ r ≤ D/2) && z.1,z.2)

theorem passes_eq (all : ∀ i, i ∈ xs) (nd : xs.Nodup) (d : V → V → ℚ) (U T : Finset V)
    (D t : ℚ) (p q : ℕ) (r : ℚ) :
    (passes xs d U T D t p q r).1 = Grid.passes d U T D t ((p : ℚ)/q) r := by
  simp [passes,score_eq all nd,Grid.passes,Bool.and_assoc]

#print axioms score_eq
#print axioms score_cost
#print axioms passes_eq
end CorrelationClustering.Astra.Exec.Bits.Ratio
