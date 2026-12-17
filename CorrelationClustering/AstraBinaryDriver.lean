import CorrelationClustering.AstraRootDispatch

namespace CorrelationClustering.Astra.Exec
open Mix
variable {n : ℕ}

def binaryRun (G : SignedGraph (Fin n)) (r : ℕ) : Result (Fin n) :=
  let db := reload G r
  let z := @dispatch n (Bits.binaryEq n) db.1 r (reload_aligned G r)
  (z.1,(z.2+db.2)*(Bits.vertexFee n+2*n.size))

theorem binaryRun_spec (G : SignedGraph (Fin n)) (r : ℕ) :
    (binaryRun G r).1 = (readRun G r).1 ∧
    (binaryRun G r).2 ≤ (readRun G r).2 + roundFee n r*(Bits.vertexFee n+2*n.size) := by
  obtain ⟨eq,le⟩ := dispatch_spec G r
  simp only [binaryRun,readRun]
  rw [Subsingleton.elim (Bits.binaryEq n) (inferInstance : DecidableEq (Fin n)),
    ← add_mul,add_right_comm _ _ (roundFee n r)]
  exact ⟨eq,Nat.mul_le_mul_right _ (Nat.add_le_add_right le _)⟩

theorem roundFee_le (n r : ℕ) : roundFee n r ≤ (n+524288)^(101*r+141) := by
  have two : 2 ≤ n+524288 := by omega
  have mat := (Nat.le_add_right _ _).trans (matrix_power n r)
  have read : unitCost (mixBits n r) ≤ allowance n r r :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have m : n*(n*unitCost (mixBits n r)) ≤ thresholdCap n r := by
    rw [← Nat.mul_assoc,← sq]
    exact (Nat.mul_le_mul_left _ read).trans mat
  unfold thresholdCap at mat m
  have z := Rate.plus two mat (Rate.times (Rate.small (show n ≤ n+524288 by omega)) m)
  have a : scaleCap n r ≤ (n+524288)^(101*r+138) :=
    (Nat.le_mul_of_pos_right _ (by unfold accessCap; omega : 0 < accessCap n r)).trans
      (scaleCap_power n r)
  have b := Rate.plus two a a
  exact (Rate.plus two z (Rate.plus two b b)).trans (Nat.pow_le_pow_right (by omega) (by omega))

def binaryWork (G : SignedGraph (Fin n)) (r : ℕ) :=
  ((binaryRun G r).2 + pivotTransfers G r + allStates G r + seedFee n r)*4

theorem binaryWork_le (G : SignedGraph (Fin n)) (r : ℕ) :
    binaryWork G r ≤ (n+524288)^(4445*r+22238) := by
  have cap : Bits.vertexFee n + 2*n.size ≤ (n+524288)^2 := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
    unfold Bits.vertexFee
    nlinarith
  have a := (binaryRun_spec G r).2
  have b := Rate.times (Rate.times (roundFee_le n r) cap) (Rate.small (show 4 ≤ n+524288 by omega))
  have extra := Rate.times (seedFee_le n r) (Rate.small (show 4 ≤ n+524288 by omega))
  have two : 2 ≤ n+524288 := by omega
  have t := Rate.plus two (readWork_le G r) (Rate.plus two b extra)
  apply le_trans _ (t.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold binaryWork readWork readPhase
  omega

#print axioms binaryRun_spec
#print axioms binaryWork_le
end CorrelationClustering.Astra.Exec
