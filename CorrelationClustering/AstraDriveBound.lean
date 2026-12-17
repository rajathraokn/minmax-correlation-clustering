import CorrelationClustering.AstraRoundDriver

namespace CorrelationClustering.Astra.Exec
open Bits.Counter
variable {n : ℕ}

def driveWork (G : SignedGraph (Fin n)) (r : ℕ) (f : RoundProc n) :=
  ((drive G r f).2 + pivotTransfers G r + allStates G r)*4

theorem driveCount (G : SignedGraph (Fin n)) (r : ℕ) (f : RoundProc n) :
    let k := (drive G r f).2
    let z := count k []
    value z.1 = k ∧ k+z.2+z.1.length ≤ driveWork G r f := by
  obtain ⟨eq,le⟩ := count_bound (drive G r f).2
  unfold driveWork
  exact ⟨eq,by omega⟩

theorem driveWork_le (G : SignedGraph (Fin n)) (r : ℕ) (f : RoundProc n)
    {C : ℕ} (ok : RoundSpec r f C) (le : C ≤ (n+524288)^(4000*r+20000)) :
    driveWork G r f ≤ (n+524288)^(4445*r+22238) := by
  have cap : Bits.vertexFee n + 2*n.size ≤ (n+524288)^2 := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := n))
    unfold Bits.vertexFee
    nlinarith
  have a := (drive_spec G r f ok).2
  have b := Rate.times (Rate.times le cap) (Rate.small (show 4 ≤ n+524288 by omega))
  have t := Rate.plus (by omega : 2 ≤ n+524288) (readWork_le G r) b
  rw [max_eq_left (show 4000*r+20000+2+1 ≤ 4445*r+22237 by omega),Nat.add_assoc] at t
  apply le_trans _ t
  unfold driveWork readWork readPhase
  omega

theorem drive_fin (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n)
    (f : RoundProc n) {C : ℕ} (ok : RoundSpec ⌈4/ε⌉₊ f C)
    (le : C ≤ (n+524288)^(4000*⌈4/ε⌉₊+20000)) :
    let r := ⌈4/ε⌉₊
    let z := drive G r f
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ driveWork G r f ∧ driveWork G r f ≤ n^(800360*⌈1/ε⌉₊)) := by
  intro r z
  refine ⟨?_,fun hn => ⟨?_,(driveWork_le G r f ok le).trans (remove_offset hn ε he 4445 22238)⟩⟩
  · unfold z
    rw [(drive_spec G r f ok).1]
    exact (read_fin G ε he q).1
  · unfold z driveWork
    omega

#print axioms driveWork_le
#print axioms drive_fin
end CorrelationClustering.Astra.Exec
