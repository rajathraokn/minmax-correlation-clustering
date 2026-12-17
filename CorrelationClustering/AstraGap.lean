import CorrelationClustering.AstraApprox
import CorrelationClustering.AstraFinite

namespace CorrelationClustering.Astra
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Search over integer budgets. Every partition supplies a feasible upper
endpoint. Entries beyond the finite list of histories may be set to zero. -/
theorem least_budget (G : SignedGraph V) (r : ℕ) :
    ∃ B : ℕ, (∃ J, Relaxation G (truncate J r) B r) ∧
      (∀ b J, Relaxation G J b r → B ≤ b) ∧
      (∀ q : V → V, B ≤ G.maxCost q) := by
  classical
  have feasible (q : V → V) : ∃ J, Relaxation G J (G.maxCost q) r :=
    ⟨integral q,integral_feasible G q _ r ((G.budget_iff_maxCost_le q _).mpr le_rfl)⟩
  have any : ∃ b : ℕ, ∃ J, Relaxation G J b r := ⟨_,feasible id⟩
  obtain ⟨J,ok⟩ := Nat.find_spec any
  refine ⟨Nat.find any,⟨J,ok.valid.truncate_valid,?_,?_⟩,?_,?_⟩
  · simpa [truncate] using ok.upper
  · simpa [truncate] using ok.negative
  · exact fun b W h => Nat.find_min' any ⟨W,h⟩
  · exact fun q => Nat.find_min' any (feasible q)

/-- The guarantee applies to every feasible solution at the least integer
budget. The comparator ranges over all vertex labelings. -/
theorem approximation_gap (G : SignedGraph V) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, (∃ J, Relaxation G J B ⌈4/ε⌉₊) ∧
      (∀ b J, Relaxation G J b ⌈4/ε⌉₊ → B ≤ b) ∧
      (∀ J, Relaxation G J B ⌈4/ε⌉₊ → ∃ g : V → V, ∀ q : V → V,
        (G.maxCost g : ℝ) ≤ factor ε * (Fintype.card V : ℝ)^ε * G.maxCost q) := by
  obtain ⟨B,⟨J,hJ⟩,minimal,lower⟩ := least_budget G ⌈4/ε⌉₊
  refine ⟨B,⟨_,hJ⟩,minimal,?_⟩
  intro W ok
  obtain ⟨g,bound⟩ := round_relaxation G ε he W B ok
  refine ⟨g,fun q => bound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lower q))
  unfold factor
  dsimp
  positivity

#print axioms least_budget
#print axioms approximation_gap
end CorrelationClustering.Astra
