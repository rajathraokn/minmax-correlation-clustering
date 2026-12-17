import CorrelationClustering.AstraDeviceCleanEntry
import CorrelationClustering.AstraDeviceQueryRate

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem clean_bill (ps : List (GridPass n)) (a b : GridPass n → Fin n → ℕ)
    (bound : ∀ p c, b p c ≤ (6*(n+2)^2+5) + 9*a p c) :
    (ps.map fun p => ∑ c, b p c).sum ≤
      passBudget n * ps.length + 9*(ps.map fun p => ∑ c, a p c).sum := by
  have cap : 6*(n+2)^2+5 ≤ 2*(63*(n+2)^3) := by
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have row (p : GridPass n) : (∑ c, b p c) ≤ passBudget n + 9*(∑ c, a p c) := by
    calc
      _ ≤ ∑ c, (2*(63*(n+2)^3)+9*a p c) :=
        Finset.sum_le_sum fun c _ => (bound p c).trans (Nat.add_le_add_right cap _)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp [passBudget]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    have h := row p
    omega

#print axioms clean_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Total transition count including input duplication, centre lookup,
the conditional scans and removal of the temporary tapes. -/
theorem clean_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    ∃ b : GridPass n → Fin n → ℕ,
      (∀ p ∈ grid.2, ∀ c, CleanTrace grid.1.2 p c (b p c)) ∧
      (grid.2.map fun p => ∑ c, b p c).sum ≤ 190 * layerBudget xs get S m u L k M := by
  intro xs grid
  classical
  obtain ⟨a,scan,bill⟩ := query_grid get S m u L k M
  have one (p : GridPass n) (c : Fin n) : ∃ i ≤ (6*(n+2)^2+5) + 9*a p c,
      p ∈ grid.2 → CleanTrace grid.1.2 p c i := by
    by_cases h : p ∈ grid.2
    · obtain ⟨i,le,run⟩ := clean_entry p grid.1.2 c (scan p h c)
      exact ⟨i,by omega,fun _ => run⟩
    · exact ⟨0,Nat.zero_le _,fun r => (h r).elim⟩
  choose b bound run using one
  refine ⟨b,fun p h c => run p c h,?_⟩
  apply (clean_bill grid.2 a b bound).trans
  change (grid.2.map fun p => ∑ c, a p c).sum ≤ 21 * (passBudget n * grid.2.length) at bill
  change _ ≤ 190 * (passBudget n * grid.2.length)
  omega

#print axioms clean_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for cleaned entry runs. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem clean_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 190 * runBudget G r : ℕ) : ℝ) ≤
      199 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 190 * runBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 190 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 190 (run_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 190 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 190 * runBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+190 = 199 by norm_num] at steps
  exact steps hn

#print axioms clean_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
