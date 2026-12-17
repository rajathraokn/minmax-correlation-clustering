import CorrelationClustering.AstraDevicePrepareRow

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prep_extra (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (j : GridPass n → Fin n → ℕ) :
    (∑ c, (ps.map fun p => prepTime p U tab c (j p c)).sum) ≤
      (∑ c, (ps.map fun p => sealTime p U tab c (j p c)).sum) +
      n*(11*(passBudget n*ps.length)) := by
  have row (c : Fin n) : (ps.map fun p => prepTime p U tab c (j p c)).sum ≤
      (ps.map fun p => sealTime p U tab c (j p c)).sum + 11*(passBudget n*ps.length) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h := prep_charge p U tab len c (j p c)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have g := Finset.sum_le_sum (s := Finset.univ) (fun c _ => row c)
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using g

#print axioms prep_extra
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prep_calls (ps : List (GridPass n)) (U : Finset (Fin n)) (tab : RetainTable n)
    (len : tab.length ≤ n) (i : GridPass n → Fin n → ℕ)
    (h : ∀ p ∈ ps, ∀ c, RecordTrace p U c tab (i p c)) :
    ∃ b : Fin n → ℕ,
      (∀ c, PrepWritten (compactRow ps U tab c)
        ((retainCodes (List.nodup_finRange n) U ps tab).1 c) (b c)) ∧
      (∑ c, b c) ≤ 4*(5*n+16)*(5*(ps.map fun p => ∑ c, i p c).sum + passBudget n * ps.length) := by
  classical
  have one (p : GridPass n) : ∃ j : Fin n → ℕ, p ∈ ps →
      (∀ c, SealedTrace p U c tab (j c)) ∧
      codeSlice p U tab j ≤ (5*n+16)*(5*(∑ c, i p c)+passBudget n) := by
    by_cases hp : p ∈ ps
    · obtain ⟨j,a,_,b⟩ := code_pass p U tab len (i p) (h p hp)
      exact ⟨j,fun _ => ⟨a,b⟩⟩
    · exact ⟨fun _ => 0,fun r => (hp r).elim⟩
  choose j run using one
  refine ⟨fun c => (ps.map fun p => prepTime p U tab c (j p c)).sum,
    fun c => prep_row ps U tab c (fun p => j p c) (fun p hp => (run p hp).1 c),?_⟩
  apply (prep_extra ps U tab len j).trans
  apply (Nat.add_le_add_right (code_sum ps U tab i j (fun p hp => (run p hp).2)) _).trans
  ring_nf
  omega

#print axioms prep_calls
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem prep_grid (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ)
    (f : Finset (Fin n) → Retained n) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    let raw := sourceJobs xs grid.1.2 grid.2
    let tab := (packedDistinct raw.1).1.map fun P => (P,f P)
    ∃ b : Fin n → ℕ,
      (∀ c, PrepWritten (compactRow grid.2 grid.1.2 tab c)
        ((retainCodes (List.nodup_finRange n) grid.1.2 grid.2 tab).1 c) (b c)) ∧
      (∑ c, b c) ≤ 4*(5*n+16)*(61776 * layerBudget xs get S m u L k M) := by
  intro xs grid raw tab
  have all : ∀ i, i ∈ xs := fun i => List.mem_finRange i
  obtain ⟨eq,_,jl,_⟩ := retainJobs_spec all (List.nodup_finRange n) get S m u L k M
  have len : raw.1.length ≤ xs.length := (congrArg List.length eq).le.trans jl
  have same := (packedDistinct_spec all raw.1 len).1.trans (distinct_spec raw.1).1
  have tl : tab.length ≤ n := by
    unfold tab
    rw [List.length_map]
    exact (congrArg List.length same).le.trans
      ((List.dedup_sublist _).length_le.trans (len.trans List.length_finRange.le))
  obtain ⟨i,r,bill⟩ := cache_grid get S m u L k M f
  obtain ⟨b,run,cost⟩ := prep_calls grid.2 grid.1.2 tab tl i r
  refine ⟨b,run,cost.trans (Nat.mul_le_mul_left _ ?_)⟩
  change (grid.2.map fun p => ∑ c, i p c).sum ≤ 12355 * (passBudget n * grid.2.length) at bill
  change _ ≤ 61776 * (passBudget n * grid.2.length)
  omega

#print axioms prep_grid
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
