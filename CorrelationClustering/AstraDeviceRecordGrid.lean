import CorrelationClustering.AstraDeviceRecordRun

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem record_bill (ps : List (GridPass n)) (a b : GridPass n → Fin n → ℕ)
    (bound : ∀ p c, b p c ≤ 65*a p c+630*(n+2)^3) :
    (ps.map fun p => ∑ c, b p c).sum ≤
      65*(ps.map fun p => ∑ c, a p c).sum + 5*(passBudget n * ps.length) := by
  have row (p : GridPass n) : (∑ c, b p c) ≤ 65*(∑ c, a p c) + 5*passBudget n := by
    calc
      _ ≤ ∑ c, (65*a p c+630*(n+2)^3) := Finset.sum_le_sum fun c _ => bound p c
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.mul_sum]
        simp [passBudget]
        ring
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    have h := row p
    omega

#print axioms record_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem record_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (tab : RetainTable n) (len : tab.length ≤ n) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    ∃ b : GridPass n → Fin n → ℕ,
      (∀ p ∈ grid.2, ∀ c, RecordTrace p grid.1.2 c tab (b p c)) ∧
      (grid.2.map fun p => ∑ c, b p c).sum ≤ 12355 * layerBudget xs get S m u L k M := by
  intro xs grid
  classical
  obtain ⟨a,scan,bill⟩ := clean_grid get S m u L k M
  have one (p : GridPass n) (c : Fin n) : ∃ i ≤ 65*a p c+630*(n+2)^3,
      p ∈ grid.2 → RecordTrace p grid.1.2 c tab i := by
    by_cases h : p ∈ grid.2
    · obtain ⟨i,le,run⟩ := record_run p grid.1.2 c tab len (scan p h c)
      exact ⟨i,le,fun _ => run⟩
    · exact ⟨0,Nat.zero_le _,fun r => (h r).elim⟩
  choose b bound run using one
  refine ⟨b,fun p h c => run p c h,?_⟩
  apply (record_bill grid.2 a b bound).trans
  change (grid.2.map fun p => ∑ c, a p c).sum ≤ 190 * (passBudget n * grid.2.length) at bill
  change _ ≤ 12355 * (passBudget n * grid.2.length)
  omega

#print axioms record_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- Instantiate the physical entry machine on the exact child list
used by retainCache, with one run per centre and cover pass. -/
theorem cache_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    ∃ b : GridPass n → Fin n → ℕ,
      (∀ p ∈ grid.2, ∀ c, RecordTrace p grid.1.2 c tab (b p c)) ∧
      (grid.2.map fun p => ∑ c, b p c).sum ≤ 12355 * layerBudget xs get S m u L k M := by
  intro xs grid raw tab
  have all : ∀ i, i ∈ xs := fun i => List.mem_finRange i
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n) get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  have same := (packedDistinct_spec all raw.1 len).1.trans (distinct_spec raw.1).1
  apply record_grid get S m u L k M tab
  rw [List.length_map]
  exact (congrArg List.length same).le.trans
    ((List.dedup_sublist _).length_le.trans (len.trans List.length_finRange.le))

#print axioms cache_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- The indexed driver plus the reservations for complete retained-entry runs. This inequality
does not assert that the driver is itself executed by a finite table. -/
theorem record_rate (G : SignedGraph (Fin n)) (ε : ℝ) (he : 0 < ε) (q : Fin n → Fin n) :
    let δ := min ε 1
    let r := ⌈4/δ⌉₊
    let a := zOutput G r
    a.1.length = n ∧ vectorLabels a.1 = (indexedRun G r).1 ∧
    (G.maxCost (vectorLabels a.1) : ℝ) ≤ multiplier δ r * (n : ℝ)^ε * G.maxCost q ∧
    (2 ≤ n → ((zTotal G r + 12355 * runBudget G r : ℕ) : ℝ) ≤
      12364 * ((n : ℝ)^(1600720/δ))^2) := by
  intro δ r a
  have hr : 4 ≤ r := by
    have d : δ ≤ 1 := min_le_right _ _
    have pos : 0 < δ := lt_min he zero_lt_one
    have b : (4 : ℝ) ≤ 4/δ := (le_div_iff₀ pos).mpr (by linarith)
    exact_mod_cast b.trans (Nat.le_ceil (4/δ))
  let cost := fun j => if 4 ≤ j then 12355 * runBudget G j else 0
  have cap (j : ℕ) (hn : 2 ≤ n) : cost j ≤ 12355 * (binaryWork G j)^2 := by
    unfold cost
    split
    · exact Nat.mul_le_mul_left 12355 (run_budget G hn ‹4 ≤ j›)
    · exact Nat.zero_le _
  obtain ⟨len,eq,bound,steps⟩ := zBranch_shape G ε he q cost 12355 2 le_rfl cap
  refine ⟨len,eq,bound,fun hn => ?_⟩
  have e : cost r = 12355 * runBudget G r := if_pos hr
  rw [← e]
  norm_num only [Nat.cast_ofNat,show (9:ℝ)+12355 = 12364 by norm_num] at steps
  exact steps hn

#print axioms record_rate
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
