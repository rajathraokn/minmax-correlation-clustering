import CorrelationClustering.AstraRootScan
import CorrelationClustering.AstraMeasuredRun

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

theorem chosen_le (pos neg : V → Finset V) (r k B : ℕ) (w : Col V → ℚ)
    (h : (measuredTrials xs pos neg r k).1 = some (B,w)) : B ≤ k := by
  have one (j : ℕ) (e : (measuredTrial xs pos neg r j).1 = some (B,w)) : B ≤ j := by
    simp only [measuredTrial] at e
    split at e
    · exact (congrArg Prod.fst (Option.some.inj e)).symm.le
    · contradiction
  induction k with
  | zero => exact one 0 h
  | succ k ih =>
    rw [measuredTrials] at h
    cases t : (measuredTrials xs pos neg r k).1 with
    | none => simp only [t] at h; exact one _ h
    | some p => simp only [t] at h; exact Nat.le_succ_of_le (ih (t.trans h))

def rootRun (xs : List V) (pos neg : V → Finset V) (r : ℕ) : Result V :=
  let n := xs.length
  let z := measuredTrials xs pos neg r n
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable xs w
        else evalRoots xs B r xs.toFinset 1 ((rootA n r)^2) (fun c => (w c,1))
      (out.1,z.2 + out.2*accessCap n r)

def scanCap (n r : ℕ) := (n+2)^r * (perNode n r + thresholdCap n r) * accessCap n r

theorem rootRun_spec (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    let z := rootRun xs pos neg r
    let y := measuredRun xs pos neg r
    z.1 = y.1 ∧ z.2 ≤ y.2 + scanCap xs.length r := by
  simp only [rootRun,measuredRun]
  cases h : (measuredTrials xs pos neg r xs.length).1 with
  | none => exact ⟨rfl,Nat.le_add_right _ _⟩
  | some p =>
    obtain ⟨B,w⟩ := p
    dsimp only
    split
    · exact ⟨rfl,Nat.le_add_right _ _⟩
    next hn =>
      split
      · exact ⟨rfl,Nat.le_add_right _ _⟩
      · have hb := chosen_le pos neg r _ B w h
        have a := root_scan all nd B r w (Nat.pos_of_ne_zero hn) hb
        have b := root_eval all nd B r w _ _ (slots_bound _ _ w (Nat.pos_of_ne_zero hn))
        exact ⟨a.1.trans b.1.symm,Nat.add_le_add (Nat.le_add_right _ _)
          (Nat.mul_le_mul_right _ a.2)⟩

theorem scanCap_power (n r : ℕ) : scanCap n r ≤ (n+524288)^(101*r+136) := by
  have two : 2 ≤ n+524288 := by omega
  have a : (n+2)^r * perNode n r * accessCap n r ≤ (n+524288)^(8*r+30) :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ (zeroCap n))).trans
      ((Nat.le_add_left _ _).trans (checked_power n r))
  have fee := (Nat.le_add_right _ 2).trans (overhead_power n r).1
  have b := Rate.times (Rate.times (Rate.raise
    (Rate.small (show n+2 ≤ n+524288 by omega)) r) (le_refl ((n+524288)^(96*r+128)))) fee
  rw [scanCap,Nat.mul_add,Nat.add_mul]
  exact (Rate.plus two a b).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem rootRun_power (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    (rootRun xs pos neg r).2 ≤ (xs.length+524288)^(4444*r+22220) := by
  have two : 2 ≤ xs.length+524288 := by omega
  exact (rootRun_spec all nd pos neg r).2.trans
    ((Rate.plus two (measuredRun_power all nd pos neg r) (scanCap_power _ _)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))

theorem rootRun_fin {n : ℕ} (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let r := ⌈4/ε⌉₊
    let z := rootRun (List.finRange n) G.pos G.neg r
    (G.maxCost z.1 : ℝ) ≤ multiplier ε r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → z.2 ≤ n^(799920*⌈1/ε⌉₊)) := by
  intro r z
  have all : ∀ j : Fin n, j ∈ List.finRange n := by simp
  have nd := List.nodup_finRange n
  have eq := (rootRun_spec all nd G.pos G.neg r).1
  refine ⟨?_,fun hn => ?_⟩
  · unfold z
    rw [eq]
    exact (measured_fin G ε he q).1
  · have h := rootRun_power all nd G.pos G.neg r
    rw [List.length_finRange] at h
    exact h.trans (remove_offset hn ε he 4444 22220)

#print axioms chosen_le
#print axioms rootRun_spec
#print axioms rootRun_power
#print axioms rootRun_fin
end CorrelationClustering.Astra.Exec
