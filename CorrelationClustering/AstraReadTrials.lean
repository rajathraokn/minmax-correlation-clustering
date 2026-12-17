import CorrelationClustering.AstraLoadedTrial

namespace CorrelationClustering.Astra.Exec
variable {n : ℕ}

/-- A successful prefix is returned intact. Reserve dispatch and
budget-index work even for the outer frames that skip the LP. -/
def readTrials [DecidableEq (Fin n)] (db : List (Bits.Read.Block n)) (r : ℕ)
    (h : aligned db r) : (k : ℕ) → k ≤ n → Attempt (Fin n)
  | 0, hk =>
    let z := readTrial db r h 0 hk
    (z.1,z.2+(4*n+8))
  | k+1, hk =>
    let a := readTrials db r h k (Nat.le_of_succ_le hk)
    match a.1 with
    | some _ => (a.1,a.2+(4*n+8))
    | none =>
      let z := readTrial db r h (k+1) hk
      (z.1,a.2+z.2+(4*n+8))

def trialFee (n : ℕ) := slotFee n+(4*n+8)

theorem readTrials_spec (G : SignedGraph (Fin n)) (r k : ℕ) (hk : k ≤ n) :
    let a := readTrials (reload G r).1 r (reload_aligned G r) k hk
    let b := measuredTrials (List.finRange n) G.pos G.neg r k
    a.1 = b.1 ∧ a.2 ≤ b.2+(k+1)*trialFee n := by
  induction k with
  | zero =>
    obtain ⟨eq,le⟩ := readTrial_spec G r 0 hk
    simp only [readTrials,measuredTrials,eq,one_mul,trialFee]
    exact ⟨trivial,by omega⟩
  | succ k ih =>
    obtain ⟨eq,le⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨same,cap⟩ := readTrial_spec G r (k+1) hk
    simp only [readTrials,measuredTrials,eq,Nat.succ_mul (k+1)]
    cases e : (measuredTrials (List.finRange n) G.pos G.neg r k).1 with
    | some z =>
      simp only [trialFee] at le ⊢
      exact ⟨e.symm,by omega⟩
    | none =>
      simp only [same,trialFee] at le ⊢
      exact ⟨trivial,by omega⟩

theorem trialFee_cost (n : ℕ) : (n+1)*trialFee n ≤ (n+524288)^4 := by
  unfold trialFee slotFee
  nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^4)]

#print axioms readTrials_spec
#print axioms trialFee_cost
end CorrelationClustering.Astra.Exec
