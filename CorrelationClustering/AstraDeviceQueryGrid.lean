import CorrelationClustering.AstraDeviceQueryEntry

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem query_bill (ps : List (GridPass n)) (a b : GridPass n → Fin n → ℕ)
    (bound : ∀ p c, b p c ≤ 128*(n+2)^2 + 5*a p c) :
    (ps.map fun p => ∑ c, b p c).sum ≤
      passBudget n * ps.length + 5*(ps.map fun p => ∑ c, a p c).sum := by
  have cap : 128*(n+2)^2 ≤ 2*(63*(n+2)^3) := by
    nlinarith [Nat.zero_le (n^3),Nat.zero_le (n^2)]
  have row (p : GridPass n) : (∑ c, b p c) ≤ passBudget n + 5*(∑ c, a p c) := by
    calc
      _ ≤ ∑ c, (2*(63*(n+2)^3)+5*a p c) :=
        Finset.sum_le_sum fun c _ => (bound p c).trans (Nat.add_le_add_right cap _)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.mul_sum]; simp [passBudget]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.mul_add]
    have h := row p
    omega

#print axioms query_bill
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- All cover passes of the generated grid. Each centre now has one
physical run including its lookup, input preparation and conditional scan. -/
theorem query_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    ∃ b : GridPass n → Fin n → ℕ,
      (∀ p ∈ grid.2, ∀ c, QueryTrace grid.1.2 p c (b p c)) ∧
      (grid.2.map fun p => ∑ c, b p c).sum ≤ 21 * layerBudget xs get S m u L k M := by
  intro xs grid
  classical
  obtain ⟨a,scan,bill⟩ := grid_runs get S m u L k M
  have one (p : GridPass n) (c : Fin n) : ∃ i ≤ 128*(n+2)^2 + 5*a p c,
      p ∈ grid.2 → QueryTrace grid.1.2 p c i := by
    by_cases h : p ∈ grid.2
    · obtain ⟨cs,j,hp⟩ := cover_rows xs get grid.1.2 L k k
        (indexedLight xs get grid.1.2 (256*u) M).1 p h
      have fb : p.1.val.fallback c = none := by rw [hp]; rfl
      obtain ⟨i,le,run⟩ := query_entry p grid.1.2 c fb (scan p h c)
      exact ⟨i,le,fun _ => run⟩
    · exact ⟨0,Nat.zero_le _,fun r => (h r).elim⟩
  choose b bound run using one
  refine ⟨b,fun p h c => run p c h,?_⟩
  apply (query_bill grid.2 a b bound).trans
  change (grid.2.map fun p => ∑ c, a p c).sum ≤ 4 * (passBudget n * grid.2.length) at bill
  change _ ≤ 21 * (passBudget n * grid.2.length)
  omega

#print axioms query_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
