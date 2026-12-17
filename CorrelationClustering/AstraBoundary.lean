import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Boundary charging for the light-vertex step of Astra's recursive rounding. -/
namespace CorrelationClustering.Astra

variable {V I : Type*} [PseudoMetricSpace V]

/-- Every selected vertex is close to a center padded inside its outer part. -/
def Protected (part : V → I) (t : ℝ) (u : V) : Prop :=
  ∃ c, dist c u < t / 2 ∧ ∀ w, dist c w ≤ t → part w = part u

theorem long_of_protected {part : V → I} {t : ℝ} {u w : V}
    (hu : Protected part t u) (cross : part w ≠ part u) : t / 2 < dist u w := by
  obtain ⟨c, close, padded⟩ := hu
  have far : ¬ dist c w ≤ t := fun h => cross (padded w h)
  linarith [dist_triangle c u w]

/-- Charges all positive neighbors across parts when either endpoint is selected. -/
theorem boundary_budget (part : V → I) (t B : ℝ) (v : V)
    (positive boundary : Finset V) (sub : boundary ⊆ positive)
    (cross : ∀ w ∈ boundary, part w ≠ part v)
    (selected : ∀ w ∈ boundary, Protected part t v ∨ Protected part t w)
    (budget : ∑ w ∈ positive, dist v w ≤ B) :
    (boundary.card : ℝ) * (t / 2) ≤ B := by
  calc
    _ = ∑ _w ∈ boundary, t / 2 := by simp
    _ ≤ ∑ w ∈ boundary, dist v w := by
      apply Finset.sum_le_sum
      intro w hw
      rcases selected w hw with hv | hw'
      · exact (long_of_protected hv (cross w hw)).le
      · simpa only [dist_comm w v] using (long_of_protected hw' (cross w hw).symm).le
    _ ≤ ∑ w ∈ positive, dist v w :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => dist_nonneg)
    _ ≤ B := budget

omit [PseudoMetricSpace V] in
/-- Common refinement cuts a positive edge exactly when some round separates it. -/
theorem refinement_budget {R L : Type*} [DecidableEq L] (rounds : Finset R) (part : R → V → L)
    (v : V) (positive : Finset V) (limit : ℕ)
    (perRound : ∀ i ∈ rounds, (positive.filter
      (fun w => part i w ≠ part i v)).card ≤ limit) :
    (positive.filter (fun w => ∃ i ∈ rounds, part i w ≠ part i v)).card ≤ rounds.card * limit := by
  classical
  let cuts (i : R) := positive.filter (fun w => part i w ≠ part i v)
  apply le_trans _ (Finset.card_biUnion_le_card_mul rounds cuts limit perRound)
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw, i, hi, hdiff⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hw, hdiff⟩⟩

#print axioms refinement_budget
#print axioms boundary_budget
end CorrelationClustering.Astra
