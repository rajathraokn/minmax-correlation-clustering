import CorrelationClustering.AstraScaleScan

namespace CorrelationClustering.Astra.Exec
open LP
variable {V : Type*} [DecidableEq V] {xs : List V}

def scaleRun (xs : List V) (pos neg : V → Finset V) (r : ℕ) : Result V :=
  let n := xs.length
  let z := measuredTrials xs pos neg r n
  match z.1 with
  | none => (id,z.2)
  | some (B,w) =>
    if n = 0 then (id,z.2)
    else
      let out := if B = 0 then zeroTable xs w
        else scaleScan xs B r w
      (out.1,z.2 + out.2*accessCap n r)

theorem scaleRun_spec (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    let z := scaleRun xs pos neg r
    let y := rootRun xs pos neg r
    z.1 = y.1 ∧ z.2 ≤ y.2 + scaleCap xs.length r * accessCap xs.length r := by
  simp only [scaleRun,rootRun]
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
        have a := scaleScan_spec all nd B r w (Nat.pos_of_ne_zero hn) hb
        exact ⟨a.1,Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ a.2)⟩

theorem scaleCap_power (n r : ℕ) :
    scaleCap n r * accessCap n r ≤ (n+524288)^(101*r+138) := by
  have two : 2 ≤ n+524288 := by omega
  have fee := (Nat.le_add_right _ 2).trans (overhead_power n r).1
  have init := Rate.times (le_refl ((n+524288)^(40*r+40))) fee
  have a := scanCap_power n r
  have b : (n+2)^r * thresholdCap n r * accessCap n r ≤ (n+524288)^(101*r+136) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))).trans a
  rw [scaleCap,Nat.add_mul,Nat.mul_add,Nat.add_mul]
  exact (Rate.plus two (Rate.plus two a b) init).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem scaleRun_power (all : ∀ j, j ∈ xs) (nd : xs.Nodup) (pos neg : V → Finset V) (r : ℕ) :
    (scaleRun xs pos neg r).2 ≤ (xs.length+524288)^(4444*r+22221) := by
  have two : 2 ≤ xs.length+524288 := by omega
  exact (scaleRun_spec all nd pos neg r).2.trans
    ((Rate.plus two (rootRun_power all nd pos neg r) (scaleCap_power _ _)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms scaleRun_spec
#print axioms scaleRun_power
end CorrelationClustering.Astra.Exec
