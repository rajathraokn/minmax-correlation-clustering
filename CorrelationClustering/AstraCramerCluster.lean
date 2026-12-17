import CorrelationClustering.AstraCramerSolve

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def cramerPacket (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ :=
  let z := Bits.solveBinary (keys xs r) (dense xs r rs) (right rs) (height xs.length) (indices rs)
  (packPoint xs r z.1,z.2)

def cramerRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  fun rs => (cramerPacket xs r rs).1

def maxBits (n r : ℕ) := (n+524288)^(720*r+3600)

theorem cramerPacket_spec (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    cramerRoutine vs r rs = pivotRoutine vs r rs ∧
    (cramerPacket vs r rs).2 ≤ pivotCost vs r rs * Bits.price (maxBits vs.length r) := by
  intro rs
  have widths : PivotWidths vs r rs := budget_width all nd pos neg r B hb
  have paths : Bits.Queries (keys vs r) (dense vs r rs) (right rs) (height vs.length) (indices rs) := by
    intro s
    exact (widths s).1
  obtain ⟨eq,le⟩ := Bits.solveBinary_spec (keys_all vs r) (dense vs r rs) (right rs)
    (height vs.length) (indices rs) (maxBits vs.length r) paths
    (fun s => (widths s).2) (fun i => solverBits_power vs pos neg r B i)
  exact ⟨congrArg (packPoint vs r) eq,le⟩

theorem cramer_trials (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r k : ℕ) (le : k ≤ vs.length) :
    trials (cramerRoutine vs r) pos neg k = trials (pivotRoutine vs r) pos neg k := by
  have one (B : ℕ) (hb : B ≤ vs.length) :
      trial (cramerRoutine vs r) pos neg B = trial (pivotRoutine vs r) pos neg B := by
    simp only [trial,(generate_spec vs pos neg B r).1,(cramerPacket_spec all nd pos neg r B hb).1]
  induction k with
  | zero => exact one _ le
  | succ k ih => simp only [trials,ih (by omega),one _ le]

/-- End-to-end labels with binary determinants for all Cramer systems. -/
def cramerCluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  (checked (cramerRoutine (List.finRange n) r) G.pos G.neg).1

theorem cramerCluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    cramerCluster G r = cluster G r := by
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  rw [← pivotCluster_eq]
  simp only [cramerCluster,pivotCluster,checked,
    cramer_trials all (List.nodup_finRange n) G.pos G.neg r _ le_rfl]

theorem cramer_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (cramerCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q := by
  simp only [cramerCluster_eq]
  exact deterministic_fin G ε he q

/-- All determinant and direction-quotient charges, including every
budget even when the program terminates early. -/
theorem cramer_all (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    ∑ B ∈ Finset.range (vs.length+1), (cramerPacket vs r (rows vs pos neg B r)).2 ≤
      (vs.length+524288)^(2200*r+10973) := by
  refine le_trans (Finset.sum_le_sum (fun B h =>
    (cramerPacket_spec all nd pos neg r B (Nat.le_of_lt_succ (Finset.mem_range.mp h))).2)) ?_
  rw [← Finset.sum_mul,Bits.price,mul_add]
  have low (b : ℕ) : Bits.scalarFee b ≤ Bits.fee b := by
    have := Bits.scalar_mono (by omega : b ≤ 3*b)
    unfold Bits.fee
    omega
  have le := pivot_arithmetic vs pos neg r
  have other := (Nat.mul_le_mul_left (∑ B ∈ Finset.range (vs.length+1), pivotCost vs r (rows vs pos neg B r)) (low (maxBits vs.length r))).trans le
  exact (Rate.plus (by omega : 2 ≤ vs.length+524288) le other).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms cramerPacket_spec
#print axioms cramerCluster_eq
#print axioms cramer_fin
#print axioms cramer_all
end CorrelationClustering.Astra.Exec
