import CorrelationClustering.AstraLiveCluster

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

theorem joint_batch (all : ∀ j, j ∈ vs) (r w : ℕ) (A : Elim.Mat (Vars vs r)) (a : Vars vs r → ℚ)
    (h : Elim.Systems (keys vs r) w A a) :
    let ks := keys vs r
    let t := Bits.jointCramer ks (Bits.keyTest vs r) w A a
    t.1 = (Bits.word A.det,fun j => Bits.word (A.updateCol j a).det) ∧
    t.2 * (Bits.fee w + Bits.probeFee ks.length (5*r+6)) =
      Elim.batch ks A a * Bits.fee w + Elim.batch ks A a * Bits.probeFee ks.length (5*r+6) := by
  obtain ⟨eq,count,_⟩ := Bits.jointCramer_spec (keys_all vs r) (Bits.keyTest_spec all r) h
  exact ⟨eq,by rw [count,mul_add]⟩

/-- Add the probe allowance for the inner elimination tables on all paths.
The counters do not include building the LP lists or the rounding phase. -/
def jointWork (xs : List V) (pos neg : V → Finset V) (r : ℕ) :=
  liveWork xs pos neg r +
    (∑ b ∈ Finset.range (xs.length+1), pivotCost xs r (rows xs pos neg b r)) *
      Bits.probeFee (keys xs r).length (5*r+6)

theorem joint_all (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    jointWork vs pos neg r ≤ (vs.length+524288)^(4440*r+22203) := by
  have two : 2 ≤ vs.length+524288 := by omega
  exact (Rate.plus two (live_all all nd pos neg r) (all_probes vs pos neg r)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem joint_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (liveCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → jointWork (List.finRange n) G.pos G.neg r ≤ n^(799260*⌈1/ε⌉₊)) := by
  intro r
  refine ⟨(live_fin G ε he q).1,fun hn => ?_⟩
  have h := joint_all (by simp : ∀ j : Fin n, j ∈ List.finRange n)
    (List.nodup_finRange n) G.pos G.neg r
  rw [List.length_finRange] at h
  exact h.trans (remove_offset hn ε he 4440 22203)

#print axioms joint_batch
#print axioms joint_all
#print axioms joint_fin
end CorrelationClustering.Astra.Exec
