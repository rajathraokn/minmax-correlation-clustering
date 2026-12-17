import CorrelationClustering.AstraSeedPacket

namespace CorrelationClustering.Astra.Exec
open LP Face Rate

def seedFee (n r : ℕ) := (n+1)*(16*(cellCap n r+11)^3)

/-- Reuse one initial diagonal across all questions at a fixed budget. -/
theorem seed_paid {V : Type*} [DecidableEq V] {xs : List V} (all : ∀ i, i ∈ xs) (r : ℕ)
    (ks : List (Vars xs r)) (hk : ks = keys xs r) :
    let js := (Bits.uniqueKeys (Bits.keyTest xs r) ks).1
    (Bits.diagonal js.length).2 ≤ 16*(cellCap xs.length r+11)^3 := by
  subst ks
  dsimp only
  rw [(Bits.uniqueKeys_spec (Bits.keyTest_spec all r) _).1]
  apply le_trans (Bits.diagonal_cost _)
  have size : (keys xs r).length ≤ cellCap xs.length r := by
    simpa [keys,cellCap] using columns_bound xs r
  have h := (List.dedup_sublist (keys xs r)).length_le.trans size
  gcongr

theorem seedFee_le (n r : ℕ) : seedFee n r ≤ (n+524288)^(18*r+42) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have p : cellCap n r ≤ bitBound n r := by
    unfold bitBound cellCap
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have a := Rate.plus two (p.trans (bits_power n r)) (small (show 11 ≤ M by unfold M; omega))
  have b := times (small (show n+1 ≤ M by unfold M; omega))
    (times (small (show 16 ≤ M by unfold M; omega)) (raise a 3))
  exact b.trans (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms seed_paid
#print axioms seedFee_le
end CorrelationClustering.Astra.Exec
