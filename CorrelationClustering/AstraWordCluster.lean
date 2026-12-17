import CorrelationClustering.AstraWordPacket

namespace CorrelationClustering.Astra.Exec
open LP Face
variable {V : Type*} [DecidableEq V] {vs : List V}

def wordPacket (xs : List V) (r : ℕ) (rs : List (Row V)) : Packet xs r × ℕ :=
  let z := Bits.solveWords (keys xs r) (dense xs r rs) (right rs) (height xs.length) (indices rs)
  (packPoint xs r z.1,z.2)

def wordRoutine (xs : List V) (r : ℕ) : Routine xs r :=
  fun rs => (wordPacket xs r rs).1

theorem wordPacket_spec (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V)
    (r B : ℕ) (hb : B ≤ vs.length) :
    let rs := rows vs pos neg B r
    wordRoutine vs r rs = cramerRoutine vs r rs ∧
    (wordPacket vs r rs).2 ≤ (cramerPacket vs r rs).2 +
      Cut.allowance vs r rs * roundCap vs.length r := by
  intro rs
  have sm : Small vs.length r rs := rows_small all nd pos neg B r hb
  have rb (i : Ids rs) : |right rs i| ≤ height vs.length := by
    have le := (sm i.1 (List.mem_toFinset.mp i.2)).2.1
    rw [← Int.natCast_natAbs]
    exact_mod_cast le.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < vs.length+3))
  have paths : Bits.Queries (keys vs r) (dense vs r rs) (right rs) (height vs.length) (indices rs) :=
    fun s => (budget_width all nd pos neg r B hb s).1
  obtain ⟨eq,le⟩ := Bits.solveWords_spec (keys_all vs r) (dense vs r rs) (right rs)
    (height vs.length) (indices rs) (roundCap vs.length r)
    (by unfold height; exact Nat.mul_pos (by omega) (by omega))
    (dense_bound vs rs sm) rb paths (fun i => budget_round vs pos neg r B i)
  exact ⟨congrArg (packPoint vs r) eq,le⟩

theorem checked_congr {r : ℕ} (a b : Routine vs r) (pos neg : V → Finset V)
    (same : ∀ B ≤ vs.length, a (rows vs pos neg B r) = b (rows vs pos neg B r)) :
    checked a pos neg = checked b pos neg := by
  have one (B : ℕ) (hb : B ≤ vs.length) : trial a pos neg B = trial b pos neg B := by
    simp only [trial,(generate_spec vs pos neg B r).1,same B hb]
  have loop (k : ℕ) (le : k ≤ vs.length) : trials a pos neg k = trials b pos neg k := by
    induction k with
    | zero => exact one _ le
    | succ k ih => simp only [trials,ih (by omega),one _ le]
  simp only [checked,loop _ le_rfl]

def wordCluster {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) : Fin n → Fin n :=
  (checked (wordRoutine (List.finRange n) r) G.pos G.neg).1

theorem wordCluster_eq {n : ℕ} (G : SignedGraph (Fin n)) (r : ℕ) :
    wordCluster G r = cluster G r := by
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  rw [← cramerCluster_eq,wordCluster,cramerCluster,checked_congr _ (cramerRoutine _ r) _ _
    (fun B hb => (wordPacket_spec all (List.nodup_finRange n) G.pos G.neg r B hb).1)]

theorem word_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ)
    (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    (G.maxCost (wordCluster G r) : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q := by
  simp only [wordCluster_eq]
  exact deterministic_fin G ε he q

/-- Scalar charges for the rational ellipsoid operations and Cramer
batches across all budgets. This excludes the input preprocessing, Gram
construction, memory access, conversions, packet encoding and rounding. -/
theorem word_all (all : ∀ j, j ∈ vs) (nd : vs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    ∑ B ∈ Finset.range (vs.length+1), (wordPacket vs r (rows vs pos neg B r)).2 ≤
      (vs.length+524288)^(3388*r+16937) := by
  refine le_trans (Finset.sum_le_sum (fun B h =>
    (wordPacket_spec all nd pos neg r B (Nat.le_of_lt_succ (Finset.mem_range.mp h))).2)) ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have cap : roundCap vs.length r ≤ (vs.length+524288)^(3360*r+16800) := le_rfl
  have steps := Rate.times (Cut.all_budgets vs pos neg r) cap
  exact (Rate.plus (by omega : 2 ≤ vs.length+524288) (cramer_all all nd pos neg r) steps).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms wordCluster_eq
#print axioms word_fin
#print axioms word_all
end CorrelationClustering.Astra.Exec
