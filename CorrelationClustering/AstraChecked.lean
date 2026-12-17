import CorrelationClustering.AstraTrial

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {vs : List V} {r : ℕ}

/-- An integer check at each budget, then a single cached rounding.
Weight every rounding unit by the worst-case price of a prepared read,
including nodes that use fewer reads. -/
def checked (proc : Routine vs r) (pos neg : V → Finset V) : Result V :=
  let n := vs.length
  let z := trials proc pos neg n
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable vs w
        else evaluate vs B (slots n) r vs.toFinset 1 ((rootA n r)^2) w
      (out.1,z.2 + out.2*accessCap n r)

def checkedCap (n r : ℕ) :=
  (n+1)*trialCap n r + (zeroCap n + (n+2)^r * perNode n r)*accessCap n r

theorem checked_spec (all : ∀ x, x ∈ vs) (nd : vs.Nodup)
    (proc : Routine vs r) (pos neg : V → Finset V) :
    (checked proc pos neg).1 = run (asSolver proc) vs pos neg r ∧
    (checked proc pos neg).2 ≤ checkedCap vs.length r := by
  obtain ⟨eq,le⟩ := trials_spec all nd proc pos neg _ le_rfl
  unfold checked run search checkedCap
  simp only [eq]
  cases scan (accepted (asSolver proc) vs pos neg r) vs.length with
  | none => exact ⟨rfl,le.trans (Nat.le_add_right _ _)⟩
  | some B =>
    simp only [Option.map_some]
    split
    next empty =>
      refine ⟨funext fun x => ?_,le.trans (Nat.le_add_right _ _)⟩
      have h := all x
      simp [List.length_eq_zero_iff.mp empty] at h
    next ne =>
      let w := asSolver proc (rows vs pos neg B r)
      rw [roundArray]
      split
      · obtain ⟨same,bound⟩ := zeroTable_spec all w
        exact ⟨same,Nat.add_le_add le (Nat.mul_le_mul_right _ (bound.trans (Nat.le_add_right _ _)))⟩
      · obtain ⟨same,bound⟩ := root_eval all nd B r w (slots vs.length) _
          (slots_bound _ _ _ (by omega))
        exact ⟨same,Nat.add_le_add le (Nat.mul_le_mul_right _ (bound.trans (Nat.le_add_left _ _)))⟩

open Rate in
theorem overhead_power (n r : ℕ) :
    accessCap n r + 2 ≤ (n+524288)^(4*r+7) ∧ buildCap n r ≤ (n+524288)^(4*r+8) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have base : n ≤ M^1 := small (by unfold M; omega)
  have one : 1 ≤ M^0 := by simp
  have next : n+1 ≤ M^1 := small (by unfold M; omega)
  have size : r+1 ≤ M^r := (Nat.lt_two_pow_self (n := r)).trans_le
    (Nat.pow_le_pow_left two r)
  have key : 5*r+6 ≤ M^(1+r) :=
    (show 5*r+6 ≤ 6*(r+1) by omega).trans
      (times (small (show 6 ≤ M by unfold M; omega)) size)
  have words := raise (plus two (raise base 2) one) r
  rw [show max (1*2 : ℕ) 0 + 1 = 3 by decide] at words
  have cells := times words (raise base 4)
  have read := plus two (times cells key) (small (show 5 ≤ M by unfold M; omega))
  have build := plus two (plus two (plus two (times size words) (times words (raise next 4)))
    (times (small two) cells)) one
  unfold accessCap cellCap
  rw [Nat.add_assoc _ 3 2]
  exact ⟨read.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    build.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

open Rate in
theorem checked_power (n r : ℕ) : checkedCap n r ≤ (n+524288)^(8*r+30) := by
  let M := n+524288
  have two : 2 ≤ M := by unfold M; omega
  have next : n+1 ≤ M^1 := small (by unfold M; omega)
  have raw : genCap n r + checkCap n r ≤ M^(4*r+16) :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans
      ((Nat.le_add_right _ _).trans (scan_power n r))
  have roundCost : zeroCap n + (n+2)^r * perNode n r ≤ M^(4*r+20) := by
    refine le_trans ?_ (slots_power n r)
    unfold slotCap
    omega
  obtain ⟨fee,build⟩ := overhead_power n r
  have trialCost := plus two (plus two ((Nat.le_add_right _ _).trans raw) build)
    (times ((Nat.le_add_left _ _).trans raw) fee)
  have out := plus two (times next trialCost)
    (times roundCost ((Nat.le_add_right _ 2).trans fee))
  exact out.trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem checked_fin {n r : ℕ} (G : SignedGraph (Fin n)) (proc : Routine (List.finRange n) r)
    (ok : Succeeds proc G.pos G.neg) (ε : ℝ) (he : 0 < ε) (depth : 4/ε ≤ r)
    (q : Fin n → Fin n) :
    let out := checked proc G.pos G.neg
    (G.maxCost out.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    out.2 ≤ (n+524288)^(8*r+30) := by
  have all : ∀ x : Fin n, x ∈ List.finRange n := by simp
  have nd := List.nodup_finRange n
  have good := routine_finds all nd proc G.pos G.neg ok
  have complete := limited_complete all nd G.pos G.neg r _ good
  obtain ⟨eq,le⟩ := checked_spec all nd proc G.pos G.neg
  rw [List.length_finRange] at le
  refine ⟨?_,le.trans (checked_power n r)⟩
  rw [eq]
  simpa only [Fintype.card_fin] using run_spec G all nd (asSolver proc) complete ε he depth q

#print axioms checked_spec
#print axioms checked_power
#print axioms checked_fin
end CorrelationClustering.Astra.Exec
