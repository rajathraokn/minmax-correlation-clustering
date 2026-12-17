import CorrelationClustering.AstraMeasuredTrials

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

/-- One execution returns the labels and the modeled cost. Rounding still
uses the earlier operation count, weighted by prepared-table access. -/
def measuredRun (xs : List V) (pos neg : V → Finset V) (r : ℕ) : Result V :=
  let n := xs.length
  let z := measuredTrials xs pos neg r n
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable xs w
        else evaluate xs B (slots n) r xs.toFinset 1 ((rootA n r)^2) w
      (out.1,z.2 + out.2*accessCap n r)

theorem measuredRun_spec (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    let z := measuredRun xs pos neg r
    let y := checked (denseRoutine xs r) pos neg
    z.1 = y.1 ∧ z.2 ≤ (measuredTrials xs pos neg r xs.length).2 + y.2 := by
  have eq := (measuredTrials_spec all nd pos neg r xs.length le_rfl).1
  simp only [measuredRun,checked,eq]
  cases (trials (denseRoutine xs r) pos neg xs.length).1 with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some p =>
    obtain ⟨B,w⟩ := p
    dsimp only
    split
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    · exact ⟨rfl,Nat.add_le_add_left (Nat.le_add_left _ _) _⟩

theorem extraTrial_power (n r : ℕ) :
    (n+1)*extraTrial n r ≤ (n+524288)^(16*r+51) := by
  have a := arithmetic_power n r
  have b : (n+1)*trialCap n r ≤ (n+524288)^(8*r+30) :=
    (Nat.le_add_right _ _).trans (checked_power n r)
  have two : 2 ≤ n+524288 := by omega
  rw [extraTrial,Nat.mul_add,Nat.mul_add]
  exact (Rate.plus two b (Rate.plus two a a)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem measuredRun_power (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    (measuredRun xs pos neg r).2 ≤ (xs.length+524288)^(4444*r+22219) := by
  have two : 2 ≤ xs.length+524288 := by omega
  have trialsLe := (measuredTrials_spec all nd pos neg r xs.length le_rfl).2
  have cost := trialsLe.trans (Rate.plus two (packetWork_le all nd pos neg r) (extraTrial_power _ _))
  have rest := (checked_spec all nd (denseRoutine xs r) pos neg).2.trans (checked_power _ _)
  exact (measuredRun_spec all nd pos neg r).2.trans
    ((Rate.plus two cost rest).trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem measured_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := measuredRun (List.finRange n) G.pos G.neg r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ n^(799900*⌈1/ε⌉₊)) := by
  intro r z
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  have nd := List.nodup_finRange n
  have eq : z.1 = denseCluster G r := (measuredRun_spec all nd G.pos G.neg r).1
  rw [eq,denseCluster_eq]
  refine ⟨deterministic_fin G ε he q,fun hn => ?_⟩
  have h := measuredRun_power all nd G.pos G.neg r
  rw [List.length_finRange] at h
  exact h.trans (remove_offset hn ε he 4444 22219)

#print axioms measuredRun_spec
#print axioms measuredRun_power
#print axioms measured_fin
end CorrelationClustering.Astra.Exec
