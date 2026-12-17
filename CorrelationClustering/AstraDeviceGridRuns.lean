import CorrelationClustering.AstraDeviceEntry

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

theorem cover_rows (xs : List (Fin n)) (get : Fin n → Fin n → ℚ × ℕ)
    (U : Finset (Fin n)) (L k j : ℕ) (T : Finset (Fin n)) :
    ∀ p ∈ (sourceCover xs get U L k j T).1.1.1, ∃ cs i, p.1 = (sourceLabels xs get cs i L).1 := by
  induction j generalizing T with
  | zero => simp [sourceCover]
  | succ j ih =>
    rw [sourceCover]
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · unfold sourcePartition
      dsimp only
      exact ⟨_,_,rfl⟩
    · exact ih _ _ hm

#print axioms cover_rows
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

abbrev GridPass (n : ℕ) := SourcePass n (List.finRange n).length

def EntryTrace (U : Finset (Fin n)) (p : GridPass n) (c : Fin n) (k : ℕ) :=
  let t := rowInput id none p.1.val.rows []
  ∃ d, Stops branchClass (entryStart c t p.2 U) d k ∧
    ∀ tab : RetainTable n, ((wireLabel p.1.val id c).1,childFromRun tab c d) =
      (retainEntry (List.finRange n) U p tab c).1

theorem pass_entry (get : Fin n → Fin n → ℚ × ℕ) (U : Finset (Fin n)) (p : GridPass n)
    (L : ℕ) (h : ∃ cs i, p.1 = (sourceLabels (List.finRange n) get cs i L).1) :
    ∃ k : Fin n → ℕ, (∀ c, EntryTrace U p c (k c)) ∧ (∑ c, k c) ≤ 4 * passBudget n := by
  obtain ⟨cs,i,h⟩ := h
  obtain ⟨src,P⟩ := p
  change src = _ at h
  subst src
  choose k b g using fun c => entry_runs get cs i L P U c
  refine ⟨k,g,?_⟩
  calc
    _ ≤ ∑ _c : Fin n, 400*(n+2)^3 := Finset.sum_le_sum fun c _ => b c
    _ = n * (400*(n+2)^3) := by simp
    _ ≤ _ := by unfold passBudget; ring_nf; omega

#print axioms pass_entry
end CorrelationClustering.Astra.Exec.Bits.Radial.Device

namespace CorrelationClustering.Astra.Exec.Bits.Radial.Device

open LP Mix Words History
variable {n : ℕ}

/-- One complete list of pass scans at a retained layer, including the
conditional controller. Repeated passes contribute repeatedly to the sum. -/
theorem grid_runs (get : Fin n → Fin n → ℚ × ℕ) (S : Finset (Fin n)) (m u L k M : ℕ) :
    let xs := List.finRange n
    let grid := (sourceGrid xs get S m u L k M).1.1.1
    ∃ a : GridPass n → Fin n → ℕ,
      (∀ p ∈ grid.2, ∀ c, EntryTrace grid.1.2 p c (a p c)) ∧
      (grid.2.map fun p => ∑ c, a p c).sum ≤ 4 * layerBudget xs get S m u L k M := by
  intro xs grid
  classical
  have one (p : GridPass n) : ∃ b : Fin n → ℕ,
      p ∈ grid.2 → (∀ c, EntryTrace grid.1.2 p c (b c)) ∧ (∑ c, b c) ≤ 4 * passBudget n := by
    by_cases h : p ∈ grid.2
    · have hp : ∃ cs i, p.1 = (sourceLabels xs get cs i L).1 :=
        cover_rows xs get grid.1.2 L k k (indexedLight xs get grid.1.2 (256*u) M).1 p h
      obtain ⟨b,hb⟩ := pass_entry get grid.1.2 p L hp
      exact ⟨b,fun _ => hb⟩
    · exact ⟨fun _ => 0,fun r => (h r).elim⟩
  choose a ha using one
  refine ⟨a,fun p h => (ha p h).1,?_⟩
  apply (sum_le_length grid.2 (fun p => ∑ c, a p c) (4*passBudget n) (fun p h => (ha p h).2)).trans
  change grid.2.length * (4*passBudget n) ≤ 4 * (passBudget n * grid.2.length)
  exact le_of_eq (by ring)

#print axioms grid_runs
end CorrelationClustering.Astra.Exec.Bits.Radial.Device
