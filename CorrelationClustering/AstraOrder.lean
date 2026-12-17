import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp

/-! Exact rational conditional-expectation increments for center ordering. -/
namespace CorrelationClustering.Astra
variable {V T : Type*} [DecidableEq V]

/-- Selecting a bad center fixes failure at one. Selecting any outer center
removes the unresolved score. Other choices leave this test unchanged. -/
def revealDelta (bad outer : Finset V) (c : V) : ℚ :=
  (if c ∈ bad then 1 else 0) -
    (if c ∈ outer then (bad.card : ℚ) / outer.card else 0)

theorem sum_revealDelta (rest bad outer : Finset V) (hb : bad ⊆ outer)
    (ho : outer ⊆ rest) (hne : outer.Nonempty) :
    ∑ c ∈ rest, revealDelta bad outer c = 0 := by
  have hn : (outer.card : ℚ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  simp [revealDelta, Finset.sum_sub_distrib, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (hb.trans ho), Finset.inter_eq_right.mpr ho,
    ← mul_div_assoc]
  field_simp

/-- Some remaining center has nonpositive total increment over all live tests. -/
theorem exists_nonincreasing_center (rest : Finset V) (live : Finset T)
    (bad outer : T → Finset V) (hr : rest.Nonempty)
    (h : ∀ v ∈ live, bad v ⊆ outer v ∧ outer v ⊆ rest ∧ (outer v).Nonempty) :
    ∃ c ∈ rest, ∑ v ∈ live, revealDelta (bad v) (outer v) c ≤ 0 := by
  apply Finset.exists_le_of_sum_le hr
  rw [Finset.sum_comm]
  simp [Finset.sum_eq_zero (fun v hv => sum_revealDelta rest (bad v) (outer v)
    (h v hv).1 (h v hv).2.1 (h v hv).2.2)]

/-- Scan the supplied enumeration for a center that does not increase the score. -/
def nextCenter (rest : List V) (live : Finset T) (bad outer : T → Finset V) : Option V :=
  rest.find? (fun c => decide (∑ v ∈ live, revealDelta (bad v) (outer v) c ≤ 0))

theorem nextCenter_spec (rest : List V) (live : Finset T) (bad outer : T → Finset V)
    (hr : rest.toFinset.Nonempty)
    (h : ∀ v ∈ live, bad v ⊆ outer v ∧ outer v ⊆ rest.toFinset ∧ (outer v).Nonempty) :
    ∃ c ∈ rest, nextCenter rest live bad outer = some c ∧
      ∑ v ∈ live, revealDelta (bad v) (outer v) c ≤ 0 := by
  obtain ⟨w, hw, hscore⟩ := exists_nonincreasing_center _ _ _ _ hr h
  cases result : nextCenter rest live bad outer with
  | none =>
    have miss := List.find?_eq_none.mp result w (List.mem_toFinset.mp hw)
    simp [hscore] at miss
  | some c =>
    unfold nextCenter at result
    exact ⟨c, List.mem_of_find?_eq_some result, rfl, by simpa using List.find?_some result⟩

/-- Revealing one center adds exactly its total increment to the potential:
newly failed tests cost one and still-unresolved tests retain their old score. -/
theorem reveal_accounting (live : Finset T) (bad outer : T → Finset V) (c : V) :
    ((live.filter (fun v => c ∈ bad v)).card : ℚ) +
      (∑ v ∈ live.filter (fun v => c ∉ outer v), (bad v).card / ((outer v).card : ℚ)) =
    (∑ v ∈ live, (bad v).card / ((outer v).card : ℚ)) +
      ∑ v ∈ live, revealDelta (bad v) (outer v) c := by
  rw [← Finset.sum_boole, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases ho : c ∈ outer v <;> simp [revealDelta, ho, add_comm]

#print axioms reveal_accounting
#print axioms nextCenter_spec
#print axioms exists_nonincreasing_center
end CorrelationClustering.Astra
