import Polylog.Provider

namespace Polylog.Fund.Provider
open Work Shared Polylog.Units
variable {V S : Type} [LinearOrder V] [Fintype V]

/-- The state invariant concerns the forest history and the transfer
of a genuine failed joint search. The provider has no final-answer,
child-program, solver or budget-verdict field. -/
theorem approximation (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (G : Graph V) [DecidableRel G.hard]
      (d : ∀ k, Provider S (Machine.plan G b k)),
      (0 < G.verts.card → ∀ k, Valid G b k (d k)) → (∃ g, G.feasible g) →
      ∃ f g, Store.solve G b (fun k => atBudget G b k (d k)) = some f ∧
        G.feasible f ∧ optimum G g ∧
        (worst G f : ℝ) ≤ 2^98 * (Graph.level G.verts.card : ℝ)^(3+ε) * (worst G g : ℝ) := by
  obtain ⟨b,hb,claim⟩ :=
    Store.approximation (V := V) (S := Journal × S) (E := Option ℕ) ε he
  exact ⟨b,hb,fun G _ d h => claim G _ (fun hn k => checked G b k (d k) (h hn k))⟩

end Polylog.Fund.Provider
